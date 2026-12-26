import Control.Concurrent
  (MVar, forkOn, getNumCapabilities, newEmptyMVar, newMVar, putMVar, takeMVar, threadDelay, withMVar)
import Control.DeepSeq (force)
import Control.Exception (SomeException, evaluate, throwIO, try)
import Debug.Trace (traceMarkerIO)
import GHC.Conc (labelThread)
import Control.Monad (forM, forM_, when)
import qualified Data.Array as A
import Data.Array.Unboxed (UArray, listArray, (!))
import Data.Bits (shiftR, (.&.), (.|.))
import qualified Data.ByteString.Builder as B
-- deepseq build dependency wasnt working so i guess i have to implement this, i asked gippity what to do:
{- cabal:
build-depends: base, random >= 1.2, deepseq, bytestring, array
ghc-options: -O2 -threaded -rtsopts "-with-rtsopts=-N"
-}
{-# LANGUAGE BangPatterns #-}
-- Polyphonic Stochastic melodies: one voice per thread.
--
-- Each voice is a separate thread running its own copy of the Markov chain
-- with its own independent RNG stream. All voices should generally exhibit the same "period" in one way or another via our
-- limiting probability distribution function
-- Then I'll have to cook up some shit which outputs MIDI in eighth-note ticks, so their notes line up in time w/ each other
import Control.Concurrent
  (MVar, forkOn, getNumCapabilities, newEmptyMVar, newMVar, putMVar, takeMVar, threadDelay, withMVar)
import Control.DeepSeq (force)
import Control.Exception (SomeException, evaluate, throwIO, try)
import Control.Monad (forM, forM_, when)
import qualified Data.Array as A
import Data.Array.Unboxed (UArray, listArray, (!))
import Data.Bits (shiftR, (.&.), (.|.))
import qualified Data.ByteString.Builder as B
import qualified Data.ByteString.Lazy as BL
import Data.List (unfoldr)
import Data.Word (Word64, Word8)
import GHC.Clock (getMonotonicTimeNSec)
import System.Environment (getArgs)
import System.IO (BufferMode (LineBuffering), hSetBuffering, stdout)
import System.Random (StdGen, mkStdGen, split, uniformR)
import Text.Printf (printf)

---------------------------------------------------------------------------
-- The Stochastic Matrix

nStates :: Int
nStates = 12

stateNames :: A.Array Int String
stateNames = A.listArray (0, nStates - 1)
  ["E4", "E2", "G4", "C3", "D8", "E", "F4", "F3", "F8", "E8", "D4", "C"]

transition :: [[Double]]
transition =
  [ [3/7, 2/7, 1/7, 0, 0, 0, 0, 0, 0, 1/7, 0, 0]       -- E4
  , [1,   0,   0,   0, 0, 0, 0, 0, 0, 0,   0, 0]       -- E2
  , [0,   0,   0.5, 0.5, 0, 0, 0, 0, 0, 0, 0, 0]       -- G4
  , [0,   0,   0,   0, 1, 0, 0, 0, 0, 0,   0, 0]       -- C3
  , [0,   0,   0,   0, 0, 1, 0, 0, 0, 0,   0, 0]       -- D8
  , [0,   0,   0,   0, 0, 0, 1, 0, 0, 0,   0, 0]       -- E
  , [0.25, 0,  0,   0, 0, 0, 0.25, 0.25, 0, 0, 0.25, 0] -- F4
  , [0,   0,   0,   0, 0, 0, 0, 0, 1, 0,   0, 0]       -- F3
  , [0,   0,   0,   0, 0, 0, 1, 0, 0, 0,   0, 0]       -- F8
  , [0,   0,   0.5, 0, 0, 0, 0, 0, 0, 0.5, 0, 0]       -- E8
  , [0,   0,   0,   0, 0, 0, 0, 0, 0, 0,   0, 1]       -- D4
  , [1,   0,   0,   0, 0, 0, 0, 0, 0, 0,   0, 0]       -- C
  ]

-- Cumulative rows, flattened; shared read-only by all voice threads.
cumTable :: UArray Int Double
cumTable = listArray (0, nStates * nStates - 1) (concatMap (tail . scanl (+) 0) transition)

step :: Int -> StdGen -> (Int, StdGen)
step !cur g = (search 0 (nStates - 1), g')
  where
    (u, g') = uniformR (0, 1) g :: (Double, StdGen)
    base = cur * nStates
    search lo hi
      | lo >= hi  = lo
      | otherwise =
          let mid = (lo + hi) `div` 2
          in if u < cumTable ! (base + mid) then search lo mid else search (mid + 1) hi

---------------------------------------------------------------------------
-- Rhythm and pitch
--
-- Time is measured in eighth-note ticks (8 per 4/4 bar). The digit in each
-- state name is read as a note value. ASSUMPTIONS (change them here):
--   2 = half, 4 = quarter, 8 = eighth, 3 = dotted quarter,
--   no digit ("E", "C") = quarter.

ticksPerBar :: Int
ticksPerBar = 8

noteTicks :: Int -> Int
noteTicks s = case drop 1 (stateNames A.! s) of
  "2" -> 4
  "3" -> 3
  "8" -> 1
  _   -> 2

pitchLetter :: Int -> Char
pitchLetter s = head (stateNames A.! s)

semitone :: Char -> Int
semitone c = case c of
  'C' -> 0; 'D' -> 2; 'E' -> 4; 'F' -> 5; 'G' -> 7; 'A' -> 9; _ -> 11

-- Each voice gets its own register and instrument (General MIDI program).
data Voice = Voice { vName :: String, vOctave :: Int, vProgram :: Int }

ensemble :: [Voice]
ensemble = cycle
  [ Voice "Flute" 5 73, Voice "Violin" 4 40, Voice "Cello" 3 42
  , Voice "Bass" 2 32, Voice "Clarinet" 4 71 ]

midiPitch :: Voice -> Int -> Int
midiPitch v s = 12 * (vOctave v + 1) + semitone (pitchLetter s)   -- C4 = 60

pitchName :: Voice -> Int -> String
pitchName v s = pitchLetter s : show (vOctave v)

-- (start tick, length in ticks, chain state)
type Event = (Int, Int, Int)

---------------------------------------------------------------------------
-- One voice = one thread

data Live = Live { lvLock :: MVar (), lvStart :: Word64, lvTickNs :: Word64 }

-- Sleep until an absolute time. Scheduling against a shared start time
-- (not "sleep for this note's length") keeps the threads from drifting apart.
waitUntil :: Word64 -> IO ()
waitUntil target = do
  now <- getMonotonicTimeNSec
  when (target > now) $ threadDelay (fromIntegral ((target - now) `div` 1000))

runVoice :: Maybe Live -> Int -> Voice -> Int -> StdGen -> IO [Event]
runVoice live vi v totalTicks g0 = go 0 start g1 []
  where
    -- Like the Python script's second run: start on E4, G4 or F4.
    (k, g1) = uniformR (0, 2 :: Int) g0
    start   = [0, 2, 6] !! k

    go !t !s g acc
      | t >= totalTicks = pure (reverse acc)
      | otherwise = do
          let len = min (noteTicks s) (totalTicks - t)   -- trim the last note
          forM_ live $ \lv -> do
            waitUntil (lvStart lv + fromIntegral t * lvTickNs lv)
            let (bar, r) = t `divMod` ticksPerBar
                beat     = show (r `div` 2 + 1) ++ (if odd r then "+" else "")
            withMVar (lvLock lv) $ \_ ->       -- one writer at a time on stdout
              printf "bar %2d beat %-3s  voice %d %-9s %s\n"
                (bar + 1) beat (vi + 1) (vName v) (pitchName v s)
          let (s', g') = step s g
          go (t + len) s' g' ((t, len, s) : acc)

---------------------------------------------------------------------------
-- Output: text score and a Standard MIDI File

chunksOf :: Int -> [a] -> [[a]]
chunksOf _ [] = []
chunksOf n xs = take n xs : chunksOf n (drop n xs)

padTo :: Int -> String -> String
padTo n s = take n (s ++ repeat ' ')

printScore :: [Voice] -> Int -> [[Event]] -> IO ()
printScore voices bars scores =
  forM_ (chunksOf 4 [0 .. bars - 1]) $ \bs -> do
    putStrLn ""
    putStrLn (padTo 12 "" ++ concatMap (\b -> "|" ++ padTo 24 (" bar " ++ show (b + 1))) bs ++ "|")
    forM_ (zip3 [1 :: Int ..] voices cells) $ \(i, v, cs) ->
      putStrLn $ padTo 12 (show i ++ " " ++ vName v)
        ++ concatMap (\b -> "|" ++ concat (take ticksPerBar (drop (b * ticksPerBar) cs))) bs ++ "|"
  where
    -- 3 characters per eighth: note name at its onset, "-" while it is held
    cells = [ concat [ padTo 3 (pitchName v s) : replicate (len - 1) "-  " | (_, len, s) <- evs ]
            | (v, evs) <- zip voices scores ]

vlq :: Int -> B.Builder
-- MIDI variable-length quantity: 7 bits per byte, high bit set on all but the last.
vlq n = go (n `shiftR` 7) (B.word8 (fromIntegral (n .&. 0x7f)))
  where
    go 0 acc = acc
    go k acc = go (k `shiftR` 7) (B.word8 (fromIntegral (k .&. 0x7f) .|. 0x80) <> acc)

writeMidi :: FilePath -> Int -> [Voice] -> [[Event]] -> IO ()
writeMidi path bpm voices scores = BL.writeFile path . B.toLazyByteString $
     B.string7 "MThd" <> B.word32BE 6 <> B.word16BE 1
  <> B.word16BE (fromIntegral (length scores + 1)) <> B.word16BE 480
  <> chunk tempoTrack
  <> mconcat (zipWith3 voiceTrack [0 ..] voices scores)
  where
    tickLen = 240 :: Int    -- 480 per quarter, so 240 per eighth
    chunk body = let bs = B.toLazyByteString body
                 in B.string7 "MTrk" <> B.word32BE (fromIntegral (BL.length bs)) <> B.lazyByteString bs
    meta :: Word8 -> [Word8] -> B.Builder
    meta ty bytes = vlq 0 <> B.word8 0xFF <> B.word8 ty <> vlq (length bytes) <> mconcat (map B.word8 bytes)
    endTrack = meta 0x2F []

    usPerQuarter = 60000000 `div` bpm
    tempoTrack = meta 0x51 [ fromIntegral (usPerQuarter `shiftR` 16)
                           , fromIntegral (usPerQuarter `shiftR` 8)
                           , fromIntegral usPerQuarter ]
              <> meta 0x58 [4, 2, 24, 8]                     -- 4/4 time
              <> endTrack

    voiceTrack :: Int -> Voice -> [Event] -> B.Builder
    voiceTrack i v evs = chunk $
         meta 0x03 (map (fromIntegral . fromEnum) (vName v))  -- track name
      <> vlq 0 <> B.word8 (0xC0 .|. ch) <> B.word8 (fromIntegral (vProgram v))
      <> mconcat (concatMap note evs)
      <> endTrack
      where
        ch = fromIntegral (let c = i `mod` 15 in if c >= 9 then c + 1 else c)  -- skip drums (ch 10)
        note (_, len, s) =
          let p = fromIntegral (midiPitch v s)
          in [ vlq 0              <> B.word8 (0x90 .|. ch) <> B.word8 p <> B.word8 80   -- note on
             , vlq (len * tickLen) <> B.word8 (0x80 .|. ch) <> B.word8 p <> B.word8 0 ] -- note off

---------------------------------------------------------------------------

main :: IO ()
main = do
  args <- getArgs
  let live = "--live" `elem` args
      nums = map read (filter (/= "--live") args) :: [Int]
      arg i d = if length nums > i then nums !! i else d
      nVoices = arg 0 4
      bars    = arg 1 8
      seed    = arg 2 2026
      bpm     = arg 3 120
      voices  = take nVoices ensemble
      gens    = take nVoices (unfoldr (Just . split) (mkStdGen seed))  -- one RNG per voice

  hSetBuffering stdout LineBuffering
  caps <- getNumCapabilities
  printf "%d voices, %d bars, seed %d, %d bpm, %d core(s)\n" nVoices bars seed bpm caps

  lock  <- newMVar ()
  start <- (+ 200000000) <$> getMonotonicTimeNSec   -- 0.2 s lead-in so all voices start together
  let lv = if live then Just (Live lock start (30000000000 `div` fromIntegral bpm)) else Nothing

  -- Fork one thread per voice, pinned round-robin to the cores (forkOn).
  -- `evaluate . force` makes the thread do the work itself instead of
  -- handing an unevaluated thunk back to the main thread.
  boxes <- forM (zip3 [0 ..] voices gens) $ \(i, v, g) -> do
    box <- newEmptyMVar
    _ <- forkOn i (try (runVoice lv i v (bars * ticksPerBar) g >>= evaluate . force) >>= putMVar box)
    pure box

  -- Wait for every voice; re-raise an error from any voice thread.
  scores <- forM boxes $ \b -> takeMVar b >>= either (throwIO :: SomeException -> IO a) pure

  printScore voices bars scores
  writeMidi "polyphony.mid" bpm voices scores
  putStrLn "\nWrote polyphony.mid"mport qualified Data.ByteString.Lazy as BL
import Data.List (unfoldr)
import Data.Word (Word64, Word8)
import GHC.Clock (getMonotonicTimeNSec)
import System.Environment (getArgs)
import System.IO (BufferMode (LineBuffering), hSetBuffering, stdout)
import System.Random (StdGen, mkStdGen, split, uniformR)
import Text.Printf (printf)

-- The Markov chain 

nStates :: Int
nStates = 12

stateNames :: A.Array Int String
stateNames = A.listArray (0, nStates - 1)
  ["E4", "E2", "G4", "C3", "D8", "E", "F4", "F3", "F8", "E8", "D4", "C"]

transition :: [[Double]]
transition =
  [ [3/7, 2/7, 1/7, 0, 0, 0, 0, 0, 0, 1/7, 0, 0]       -- E4
  , [1,   0,   0,   0, 0, 0, 0, 0, 0, 0,   0, 0]       -- E2
  , [0,   0,   0.5, 0.5, 0, 0, 0, 0, 0, 0, 0, 0]       -- G4
  , [0,   0,   0,   0, 1, 0, 0, 0, 0, 0,   0, 0]       -- C3
  , [0,   0,   0,   0, 0, 1, 0, 0, 0, 0,   0, 0]       -- D8
  , [0,   0,   0,   0, 0, 0, 1, 0, 0, 0,   0, 0]       -- E
  , [0.25, 0,  0,   0, 0, 0, 0.25, 0.25, 0, 0, 0.25, 0] -- F4
  , [0,   0,   0,   0, 0, 0, 0, 0, 1, 0,   0, 0]       -- F3
  , [0,   0,   0,   0, 0, 0, 1, 0, 0, 0,   0, 0]       -- F8
  , [0,   0,   0.5, 0, 0, 0, 0, 0, 0, 0.5, 0, 0]       -- E8
  , [0,   0,   0,   0, 0, 0, 0, 0, 0, 0,   0, 1]       -- D4
  , [1,   0,   0,   0, 0, 0, 0, 0, 0, 0,   0, 0]       -- C
  ]

-- Cumulative rows, these guys are gonna be `read-only' between all of the threads 
cTable :: UArray Int Double
cTable = listArray (0, nStates * nStates - 1) (concatMap (tail . scanl (+) 0) transition)


step :: Int -> StdGen -> (Int, StdGen)
step !cur g = (search 0 (nStates - 1), g')
  where
    (u, g') = uniformR (0, 1) g :: (Double, StdGen)
    base = cur * nStates
    search lo hi
      | lo >= hi  = lo
      | otherwise =
          let mid = (lo + hi) `div` 2
          in if u < cTable ! (base + mid) then search lo mid else search (mid + 1) hi

-- Oke we need a bunch of junk to measure pitch and rhythm
-- Maybe I would've been better served by using Brownian motion or something

-- Time is measured in eighth-note ticks (8 per 4/4 bar). The digit in each
-- state name is read as a note value. My initial assumptions are j gonna be:
--   2 = half, 4 = quarter, 8 = eighth, 3 = dotted quarter,
--   no digit ("E", "C") = quarter.

ticksPerBar :: Int
ticksPerBar = 8

noteTicks :: Int -> Int
noteTicks s = case drop 1 (stateNames A.! s) of
  "2" -> 4
  "3" -> 3
  "8" -> 1
  "4"  -> 2

-- First character of the name = P.L 
pitchLetter :: Int -> Char
pitchLetter s = head (stateNames A.! s)

-- The letter's position in the octave for the MIDI file to register
semitone :: Char -> Int
semitone c = case c of
  'C' -> 0; 'D' -> 2; 'E' -> 4; 'F' -> 5; 'G' -> 7; 'A' -> 9; _ -> 11

-- Make a voice data type 
data Voice = Voice { vName :: String, vOctave :: Int, vProgram :: Int }


-- Allowing an "ensemble" of these voices by cycling through them
-- Heres actual instrument names for them
ensemble :: [Voice]
ensemble = cycle
  [ Voice "Flute" 5 73, Voice "Violin" 4 40, Voice "Cello" 3 42
  , Voice "Bass" 2 32, Voice "Clarinet" 4 71 ]

-- b/c C4 = 60
midiPitch :: Voice -> Int -> Int
midiPitch v s = 12 * (vOctave v + 1) + semitone (pitchLetter s)   

pitchName :: Voice -> Int -> String
pitchName v s = pitchLetter s : show (vOctave v)

-- start tick & length in ticks & chain state 
type Event = (Int, Int, Int)


-- Ok lets focus on each voice per thread 

data Live = Live { lvLock :: MVar (), lvStart :: Word64, lvTickNs :: Word64 }

-- Sleep until an absolute time. we should mark these guys against a shared start time
-- Function allows "sleep for this note's length" otherwise each notes will start phasing
waitUntil :: Word64 -> IO ()
waitUntil target = do
  now <- getMonotonicTimeNSec
  when (target > now) $ threadDelay (fromIntegral ((target - now) `div` 1000))

-- 
runVoice :: Maybe Live -> Int -> Voice -> Int -> StdGen -> IO [Event]
runVoice live vi v totalTicks g0 = go 0 start g1 []
  where
    -- Start on E4, G4 or F4.
    (k, g1) = uniformR (0, 2 :: Int) g0
    start   = [0, 2, 6] !! k
	-- This code SUCKS. Hopefully I'll learn a cleaner way to do this if i get time in the future.
    go !t !s g acc
      | t >= totalTicks = pure (reverse acc)
      | otherwise = do
          let len = min (noteTicks s) (totalTicks - t)   -- trim the last note
          forM_ live $ \lv -> do
            waitUntil (lvStart lv + fromIntegral t * lvTickNs lv)
            let (bar, r) = t `divMod` ticksPerBar
                beat     = show (r `div` 2 + 1) ++ (if odd r then "+" else "")
            withMVar (lvLock lv) $ \_ ->       -- one writer at a time on stdout
              printf "bar %2d beat %-3s  voice %d %-9s %s\n"
                (bar + 1) beat (vi + 1) (vName v) (pitchName v s)
          let (s', g') = step s g
          go (t + len) s' g' ((t, len, s) : acc)

-- Now to output a text score and a Standard MIDI File


chunksOf :: Int -> [a] -> [[a]]
chunksOf _ [] = []
chunksOf n xs = take n xs : chunksOf n (drop n xs)

padTo :: Int -> String -> String
padTo n s = take n (s ++ repeat ' ')

-- Here's something to print the score
printScore :: [Voice] -> Int -> [[Event]] -> IO ()
printScore voices bars scores =
  forM_ (chunksOf 4 [0 .. bars - 1]) $ \bs -> do
    putStrLn ""
    putStrLn (padTo 12 "" ++ concatMap (\b -> "|" ++ padTo 24 (" bar " ++ show (b + 1))) bs ++ "|")
    forM_ (zip3 [1 :: Int ..] voices cells) $ \(i, v, cs) ->
      putStrLn $ padTo 12 (show i ++ " " ++ vName v)
        ++ concatMap (\b -> "|" ++ concat (take ticksPerBar (drop (b * ticksPerBar) cs))) bs ++ "|"
  where
    -- 3 characters per 8th note
    cells = [ concat [ padTo 3 (pitchName v s) : replicate (len - 1) "-  " | (_, len, s) <- evs ]
            | (v, evs) <- zip voices scores ]

-- HCodecs package has depreciated, so now I have to deal with manipulating bit-data for midi to control spaces between
-- beats in the markov chain fml
-- 
vlq :: Int -> B.Builder
-- MIDI variable length quantity has 7 bits per byte
-- n = (...1 111 0000) (240), 0x7f = 0111 1111, so n .&. 0x7f
-- should be 0111 0000 which is actually the lowest 7 bits in 0111 0000
-- ok this vlq fct should have it so (n .&. 0x7f) takes the lowest 7 bits to make them the last byte
vlq n = go (n `shiftR` 7) (B.word8 (fromIntegral (n .&. 0x7f)))
  where
    go 0 acc = acc
    go k acc = go (k `shiftR` 7) (B.word8 (fromIntegral (k .&. 0x7f) .|. 0x80) <> acc)



-- I had to ask gippity how I should write this writeMidi fct.

-- Ok, to control tempo, we need to work to make a one minute is roughly 60*10^7 = 60000000 microseconds
-- at x bpm, this means each guy is 60000000/x ms

-- For the meantime, I'll fix it at 120 bpm

ppq, midiPerTick :: Int
ppq = 480
midiPerTick = ppq `div` 2

-- (ticks, BPM) with the first entry at tick 0.
type TempoMap = [(Int, Double)]

-- Microseconds per quarter note, as the tempo meta event wants it.
tempoMicros :: Double -> Int
tempoMicros bpm = round (60e6 / bpm)

-- Now for chunks and events management

chunk :: String -> B.Builder -> B.Builder
chunk tag body = B.string7 tag <> B.word32BE (fromIntegral (BL.length bs)) <> B.lazyByteString bs
  where bs = B.toLazyByteString body

-- Events are (absolute MIDI tick, priority, bytes). 
-- The priority puts note-off before note-ons at the same tick, so a repeated pitch isn't cut short.
trackBody :: [(Int, Int, B.Builder)] -> B.Builder
trackBody = go 0 . sortOn (\(t, p, _) -> (t, p))
  where
    go _    []                = vlq 0 <> B.word8 0xFF <> B.word8 0x2F <> B.word8 0x00  -- end of track
    go prev ((t, _, m) : es)  = vlq (t - prev) <> m <> go t es

tempoEvent :: Int -> B.Builder
tempoEvent us = B.word8 0xFF <> B.word8 0x51 <> B.word8 0x03
             <> B.word8 (fromIntegral (us `shiftR` 16))
             <> B.word8 (fromIntegral (us `shiftR` 8))
             <> B.word8 (fromIntegral us)

timeSig44 :: B.Builder   -- 4/4, 24 clocks per click, 8 32nds per quarter
timeSig44 = B.word8 0xFF <> B.word8 0x58 <> B.word8 0x04
         <> B.word8 4 <> B.word8 2 <> B.word8 24 <> B.word8 8

trackName :: String -> B.Builder
trackName s = B.word8 0xFF <> B.word8 0x03 <> vlq (length s) <> B.string8 s


-- Tracks

conductorTrack :: TempoMap -> B.Builder
conductorTrack tm = trackBody $
  (0, 0, timeSig44) : [ (t * midiPerTick, 1, tempoEvent (tempoMicros bpm)) | (t, bpm) <- tm ]


voiceTrack :: Int -> Voice -> [Event] -> B.Builder
voiceTrack vi v evs = trackBody ((0, 0, trackName (vName v)) : concatMap note evs)
  where
    ch = fromIntegral (if vi >= 9 then vi + 1 else vi)   -- skip channel 10 (drums)
    note (t, len, s) =
      [ ((t + len) * midiPerTick, 1, B.word8 (0x80 .|. ch) <> B.word8 p <> B.word8 0)
      , ( t        * midiPerTick, 2, B.word8 (0x90 .|. ch) <> B.word8 p <> B.word8 80) ]
      where p = fromIntegral (midiPitch v s)


writeMidi :: FilePath -> TempoMap -> [Voice] -> [[Event]] -> IO ()
writeMidi path tm voices scores = BL.writeFile path . B.toLazyByteString $
     chunk "MThd" (  B.word16BE 1                                   -- format 1
                  <> B.word16BE (fromIntegral (length voices + 1))  -- conductor + voices
                  <> B.word16BE (fromIntegral ppq))
  <> chunk "MTrk" (conductorTrack tm)
  <> mconcat [ chunk "MTrk" (voiceTrack i v evs) | (i, v, evs) <- zip3 [0 ..] voices scores ]


-- Ok, for the tempo map, we should be building it from the command line, and following it in time

-- Time from the start of the piece to a given tick in microseconds
-- Each tempo segment contributes (ticks spent in it) x (ns per eighth at its BPM).
tickToNs :: TempoMap -> Int -> Word64
tickToNs tm t = round (sum [ fromIntegral (min t end - from) * nsPerTick bpm
                           | ((from, bpm), end) <- zip tm (map fst (drop 1 tm) ++ [maxBound])
                           , from < t ])
  where nsPerTick bpm = 30e9 / bpm :: Double   -- an eighth is half a beat

-- "tempo=1:120,5:90,7:140" means bar 1 at 120 BPM, bar 5 at 90, bar 7 at 140.
-- We allow a change at bar 1
parseTempo :: Double -> String -> Either String TempoMap
parseTempo def spec = do
  changes <- mapM item (splitOn ',' spec)
  let sorted = sortOn fst changes
  pure (if null sorted || fst (head sorted) > 0 then (0, def) : sorted else sorted)
  where
    item s = case break (== ':') s of
      (b, ':' : r) | [(bar, "")] <- reads b, [(bpm, "")] <- reads r, bar >= 1, bpm > 0
                   -> Right ((bar - 1) * ticksPerBar, bpm)
      _ -> Left ("bad tempo change " ++ show s ++ " (expected BAR:BPM, e.g. 5:90)")
    splitOn c str = case break (== c) str of
      (a, _ : rest) -> a : splitOn c rest
      (a, [])       -> [a]

describeTempo :: TempoMap -> String
describeTempo tm = intercalate ", " [ "bar " ++ show (t `div` ticksPerBar + 1) ++ " = " ++ showBpm b ++ " bpm" | (t, b) <- tm ]
  where showBpm b = if b == fromIntegral (round b :: Int) then show (round b :: Int) else show b


main :: IO ()
main = do
  args <- getArgs
  let live  = "--live" `elem` args
      quiet = "--quiet" `elem` args          -- skip the text score
      timing = "--timing" `elem` args        -- print phase times to stderr
      nums  = map read (filter ((/= "--") . take 2) args) :: [Int]
      arg i d = if length nums > i then nums !! i else d
      nVoices = arg 0 4
      bars    = arg 1 8
      seed    = arg 2 2026
      bpm     = arg 3 120
      tempoArg = [ drop 8 a | a <- args, take 8 a == "--tempo=" ]
      voices  = take nVoices ensemble
      gens    = take nVoices (unfoldr (Just . split) (mkStdGen seed))  -- one RNG per voice

  tm <- case tempoArg of
    []       -> pure [(0, fromIntegral bpm)]
    (spec:_) -> either (ioError . userError) pure (parseTempo (fromIntegral bpm) spec)

  hSetBuffering stdout LineBuffering
  caps <- getNumCapabilities
  printf "%d voices, %d bars, seed %d, %d core(s)\ntempo: %s\n" nVoices bars seed caps (describeTempo tm)

  tGen0 <- getMonotonicTimeNSec
  lock  <- newMVar ()
  start <- (+ 200000000) <$> getMonotonicTimeNSec   -- 0.2 s lead-in so all voices start together
  let lv = if live then Just (Live lock start tm) else Nothing


  -- Fork one thread per voice + pinned to the cores (forkOn).
  boxes <- forM (zip3 [0 ..] voices gens) $ \(i, v, g) -> do
    box <- newEmptyMVar
    tid <- forkOn i (try (runVoice lv i v (bars * ticksPerBar) g >>= evaluate . force) >>= putMVar box)
    labelThread tid ("voice " ++ show (i + 1) ++ " " ++ vName v)   
    pure box
  traceMarkerIO "voices started"     -- markers on threadscope

  -- Wait for every voice; re-raise an error from any voice thread.
  scores <- forM boxes $ \b -> takeMVar b >>= either (throwIO :: SomeException -> IO a) pure

  traceMarkerIO "all voices finished"
  tGen1 <- getMonotonicTimeNSec
  if quiet then putStrLn "(score not printed: --quiet)" else printScore voices bars scores
  writeMidi "polyphony.mid" tm voices scores
  traceMarkerIO "MIDI written"
  tEnd <- getMonotonicTimeNSec
  let secs a b = fromIntegral (b - a) / 1e9 :: Double
  when timing $ hPutStrLn stderr $
    printf "timing generate=%.6f output=%.6f total=%.6f" (secs tGen0 tGen1) (secs tGen1 tEnd) (secs tGen0 tEnd)
  putStrLn "\nWrote polyphony.mid"
