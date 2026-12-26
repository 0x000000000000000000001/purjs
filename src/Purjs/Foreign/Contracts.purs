-- | Contractual SHA-256 verification of standard PureScript Registry `foreign.js` files.
-- | Contractual intrinsics (monomorphic call-site array loops, array pipeline fusion,
-- | specialized traversals, primitive string ops) are enabled for a module ONLY when
-- | its resolved `foreign.js` matches a verified Registry SHA-256 digest. If a user
-- | patches or replaces `foreign.js`, purjs automatically falls back to calling it.
-- |
-- | Pure PureScript SHA-256 (FIPS 180-4) with zero host FFI for exact JS/Rust/Go parity.
module Purjs.Foreign.Contracts
  ( sha256Hex
  , matchesContract
  , verifyContracts
  , knownRegistryContracts
  ) where

import Prelude

import Data.Array as Array
import Data.Char (toCharCode)
import Data.Foldable (foldl)
import Data.Int.Bits (and, complement, or, shl, xor, zshr)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Set (Set)
import Data.Set as Set
import Data.String as String
import Data.String.CodeUnits as SCU
import Data.Tuple (Tuple(..))
import PureScript.Backend.Optimizer.CoreFn (ModuleName(..))

-- | Check whether a single module's `foreign.js` source matches its verified
-- | Registry SHA-256 allowlist.
matchesContract :: ModuleName -> String -> Boolean
matchesContract mn src = case Map.lookup mn knownRegistryContracts of
  Nothing -> false
  Just digests -> hasDigest (sha256Hex src) digests

-- | Verify all discovered `foreign.js` sources against known Registry SHA-256 digests.
verifyContracts :: Map ModuleName String -> Set ModuleName
verifyContracts foreignMap =
  foldl check Set.empty
    (Map.toUnfoldable knownRegistryContracts :: Array (Tuple ModuleName (Array String)))
  where
  check acc (Tuple mn digests) = case Map.lookup mn foreignMap of
    Nothing -> acc
    Just src ->
      if hasDigest (sha256Hex src) digests then Set.insert mn acc
      else acc

hasDigest :: String -> Array String -> Boolean
hasDigest target digests = go 0
  where
  go i = case Array.index digests i of
    Nothing -> false
    Just d -> if d == target then true else go (i + 1)

-- | Official PureScript Registry `foreign.js` SHA-256 allowlist.
-- | Multiple digests per module allow supporting several Registry releases cleanly.
knownRegistryContracts :: Map ModuleName (Array String)
knownRegistryContracts = Map.fromFoldable
  [ Tuple (ModuleName "Data.Functor")
      [ "0150580296d7cc25833ba91f7df6986306fec5dfe170aacf77807aac00c0ebf0" ]
  , Tuple (ModuleName "Data.Foldable")
      [ "8bb5b064b2991c3b2afd81e66f059be55c3f1620c11e65543ca2ed5c3a9db720" ]
  , Tuple (ModuleName "Data.FunctorWithIndex")
      [ "a7069bbad5101e33d72f07c7ef54ed9f422d738c3f0765555fe90612b96c839c" ]
  , Tuple (ModuleName "Data.Array")
      [ "8c3cb15941ee42024e5d9bd3724f644ce84f0bdc7a73931b9415bea08249b10f" ]
  , Tuple (ModuleName "Data.Traversable")
      [ "a44742a21e8869acf6f2077f68f2f148c1b2b373dd93d96abe45ce97c22f03f9" ]
  , Tuple (ModuleName "Control.Bind")
      [ "007135a8719432572e647c34f9cce8c7dd770df384be16c5d87f81f21167c798" ]
  , Tuple (ModuleName "Data.Eq")
      [ "0a322f9252ba18de27c1dbb8fec560b44dfd4f2b4c82b3a51fde82af4d871ffe" ]
  , Tuple (ModuleName "Data.String.CodeUnits")
      [ "c19c602f07920658402ab23e6d09caf92b7f8e465778084f99cb6cc8c0fba6f6" ]
  , Tuple (ModuleName "Data.String.Common")
      [ "8642e41f114dcc08a0cad67827bd920b20de96e90854a8f842a5ef0532ef5946" ]
  , Tuple (ModuleName "Data.Enum")
      [ "b1504decaed9618857cc33cffd7ac72b369e5757c1460f46199bd0a922adf5dc" ]
  , Tuple (ModuleName "Foreign.Object")
      [ "0b493c0a7acb66198981a65b0c61229dddfb8717eb041c68110350604f15fb85" ]
  , Tuple (ModuleName "Data.Ord")
      [ "67333cefe4084b8056f769170efd79ffc7309a191ab2a420afef902f1719d803" ]
  , Tuple (ModuleName "Effect.Exception")
      [ "bd6f8421985647e75ae66318feaaf474b2faac8b08708d6861195c75db867ec7" ]
  , Tuple (ModuleName "Data.Argonaut.Core")
      [ "3674fb00f5bb7b6af5406bb00cd6f2a6b7ced279c05c034f2f7d8fdcb525233c" ]
  , Tuple (ModuleName "Data.Int")
      [ "35ff31f29f669c4c5d2ab3baee06b74a30b8cf5fcad77d25390158593ab9ac26" ]
  , Tuple (ModuleName "Data.String.CodePoints")
      [ "979d8e4776301991aa4a60535df2620779f0287ffb60dc54ec58b830dbb87c01" ]
  , Tuple (ModuleName "Data.Show")
      [ "aa21cf7b67f9756c987b04ad0bb5b8d81709fa1c922ea4f7c7a53489ff3e4f4a" ]
  , Tuple (ModuleName "Record.Builder")
      [ "f2d03a70ee6d6c238cc508519d37cd23f14270d5aa5efee5a40a3a7c707c12d9" ]
  , Tuple (ModuleName "Record.Unsafe.Union")
      [ "d5e6f7c0dd7764dda8bb9bbb8d182467519169c55cee5ee00cbb94eab77a0a23" ]
  , Tuple (ModuleName "Data.Array.ST.Partial")
      [ "bde7b65aadefe4738a9bdeecf9dfc64599844560c6e84e645f541730bd68b816" ]
  ]

-- | Compute lowercase hex SHA-256 of a UTF-8 encoded string (FIPS 180-4).
sha256Hex :: String -> String
sha256Hex str =
  let
    bytes = utf8Bytes str
    bitLen = Array.length bytes * 8
    padded = padBytes bytes bitLen
    blockCount = Array.length padded / 64
    finalState = processBlocks 0 blockCount padded initH
  in
    String.joinWith "" (map wordToHex finalState)

utf8Bytes :: String -> Array Int
utf8Bytes s = go 0 (SCU.length s) []
  where
  go i len acc
    | i >= len = acc
    | otherwise =
        let
          cu = maybeCodeAt i s
        in
          if cu < 0x80 then
            go (i + 1) len (Array.snoc acc cu)
          else if cu < 0x800 then
            go (i + 1) len
              (acc <> [ or 0xC0 (zshr cu 6), or 0x80 (and cu 0x3F) ])
          else if cu >= 0xD800 && cu <= 0xDBFF && i + 1 < len then
            let
              lo = maybeCodeAt (i + 1) s
            in
              if lo >= 0xDC00 && lo <= 0xDFFF then
                let
                  cp = 0x10000 + shl (cu - 0xD800) 10 + (lo - 0xDC00)
                in
                  go (i + 2) len
                    ( acc <>
                        [ or 0xF0 (zshr cp 18)
                        , or 0x80 (and (zshr cp 12) 0x3F)
                        , or 0x80 (and (zshr cp 6) 0x3F)
                        , or 0x80 (and cp 0x3F)
                        ]
                    )
              else
                go (i + 1) len
                  ( acc <>
                      [ or 0xE0 (zshr cu 12)
                      , or 0x80 (and (zshr cu 6) 0x3F)
                      , or 0x80 (and cu 0x3F)
                      ]
                  )
          else
            go (i + 1) len
              ( acc <>
                  [ or 0xE0 (zshr cu 12)
                  , or 0x80 (and (zshr cu 6) 0x3F)
                  , or 0x80 (and cu 0x3F)
                  ]
              )

maybeCodeAt :: Int -> String -> Int
maybeCodeAt i s = case SCU.charAt i s of
  Just c -> toCharCode c
  Nothing -> 0

padBytes :: Array Int -> Int -> Array Int
padBytes bytes bitLen =
  let
    withOne = Array.snoc bytes 0x80
    remLen = mod (Array.length withOne) 64
    zeroCount = if remLen <= 56 then 56 - remLen else 120 - remLen
    zeros = Array.replicate zeroCount 0
    lenBytes =
      [ 0
      , 0
      , 0
      , 0
      , and (zshr bitLen 24) 0xFF
      , and (zshr bitLen 16) 0xFF
      , and (zshr bitLen 8) 0xFF
      , and bitLen 0xFF
      ]
  in
    withOne <> zeros <> lenBytes

processBlocks :: Int -> Int -> Array Int -> Array Int -> Array Int
processBlocks bi count bytes h
  | bi >= count = h
  | otherwise =
      let
        base = bi * 64
        w0 = map
          ( \i ->
              let
                o = base + i * 4
                b0 = getByte o bytes
                b1 = getByte (o + 1) bytes
                b2 = getByte (o + 2) bytes
                b3 = getByte (o + 3) bytes
              in
                or (shl b0 24) (or (shl b1 16) (or (shl b2 8) b3))
          )
          (Array.range 0 15)
        w = expandSchedule 16 w0
        h' = compress 0 w h h
      in
        processBlocks (bi + 1) count bytes h'

getByte :: Int -> Array Int -> Int
getByte i arr = fromMaybe 0 (Array.index arr i)

expandSchedule :: Int -> Array Int -> Array Int
expandSchedule i w
  | i >= 64 = w
  | otherwise =
      let
        w15 = getByte (i - 15) w
        w2 = getByte (i - 2) w
        s0 = xor (rotr 7 w15) (xor (rotr 18 w15) (zshr w15 3))
        s1 = xor (rotr 17 w2) (xor (rotr 19 w2) (zshr w2 10))
        next = add32 (add32 (getByte (i - 16) w) s0) (add32 (getByte (i - 7) w) s1)
      in
        expandSchedule (i + 1) (Array.snoc w next)

compress :: Int -> Array Int -> Array Int -> Array Int -> Array Int
compress i w orig s
  | i >= 64 = Array.zipWith add32 orig s
  | otherwise =
      let
        a = getByte 0 s
        b = getByte 1 s
        c = getByte 2 s
        d = getByte 3 s
        e = getByte 4 s
        f = getByte 5 s
        g = getByte 6 s
        h = getByte 7 s
        s1 = xor (rotr 6 e) (xor (rotr 11 e) (rotr 25 e))
        ch = xor (and e f) (and (complement e) g)
        t1 = add32 (add32 (add32 h s1) ch) (add32 (getByte i sha256K) (getByte i w))
        s0 = xor (rotr 2 a) (xor (rotr 13 a) (rotr 22 a))
        maj = xor (and a b) (xor (and a c) (and b c))
        t2 = add32 s0 maj
        s' = [ add32 t1 t2, a, b, c, add32 d t1, e, f, g ]
      in
        compress (i + 1) w orig s'

rotr :: Int -> Int -> Int
rotr n x = or (zshr x n) (shl x (32 - n))

add32 :: Int -> Int -> Int
add32 x y = or (x + y) 0

wordToHex :: Int -> String
wordToHex w =
  String.joinWith "" (map (\s -> hexDigit (and (zshr w s) 0xF)) [ 28, 24, 20, 16, 12, 8, 4, 0 ])

hexDigit :: Int -> String
hexDigit n = fromMaybe "0" (Array.index hexChars n)

hexChars :: Array String
hexChars = [ "0", "1", "2", "3", "4", "5", "6", "7", "8", "9", "a", "b", "c", "d", "e", "f" ]

initH :: Array Int
initH =
  [ 0x6a09e667
  , -0x4498517b
  , 0x3c6ef372
  , -0x5ab00ac6
  , 0x510e527f
  , -0x64fa9774
  , 0x1f83d9ab
  , 0x5be0cd19
  ]

sha256K :: Array Int
sha256K =
  [ 0x428a2f98
  , 0x71374491
  , -0x4a3f0431
  , -0x164a245b
  , 0x3956c25b
  , 0x59f111f1
  , -0x6dc07d5c
  , -0x54e3a12b
  , -0x27f85568
  , 0x12835b01
  , 0x243185be
  , 0x550c7dc3
  , 0x72be5d74
  , -0x7f214e02
  , -0x6423f959
  , -0x3e640e8c
  , -0x1b64963f
  , -0x1041b87a
  , 0x0fc19dc6
  , 0x240ca1cc
  , 0x2de92c6f
  , 0x4a7484aa
  , 0x5cb0a9dc
  , 0x76f988da
  , -0x67c1aeae
  , -0x57ce3993
  , -0x4ffcd838
  , -0x40a68039
  , -0x391ff40d
  , -0x2a586eb9
  , 0x06ca6351
  , 0x14292967
  , 0x27b70a85
  , 0x2e1b2138
  , 0x4d2c6dfc
  , 0x53380d13
  , 0x650a7354
  , 0x766a0abb
  , -0x7e3d36d2
  , -0x6d8dd37b
  , -0x5d40175f
  , -0x57e599b5
  , -0x3db47490
  , -0x3893ae5d
  , -0x2e6d17e7
  , -0x2966f9dc
  , -0x0bf1ca7b
  , 0x106aa070
  , 0x19a4c116
  , 0x1e376c08
  , 0x2748774c
  , 0x34b0bcb5
  , 0x391c0cb3
  , 0x4ed8aa4a
  , 0x5b9cca4f
  , 0x682e6ff3
  , 0x748f82ee
  , 0x78a5636f
  , -0x7b3787ec
  , -0x7338fdf8
  , -0x6f410006
  , -0x5baf9315
  , -0x41065c09
  , -0x398e870e
  ]
