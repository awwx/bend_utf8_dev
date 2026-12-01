-- UTF-8 specification in core Lean. Laws are definitions of type `Prop`.
-- Bytes are `UInt8` values. Byte shapes operate on `UInt32` values,
-- including values outside the Unicode scalar range.

-- ## Bits to bytes helper

-- A bit is a one-bit vector. A byte shape uses eight bits.
abbrev Bit := BitVec 1

abbrev Bit8 : Type :=
  Bit × Bit × Bit × Bit × Bit × Bit × Bit × Bit

-- Join eight bits, most significant first, into a byte.
def bit8_value (bit8 : Bit8) : UInt8 :=
  match bit8 with
  | (b7, b6, b5, b4, b3, b2, b1, b0) =>
    UInt8.ofBitVec (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)

-- The byte value is the weighted sum of its bits, most significant first.

def bit8_value_sum : Prop :=
  ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bit),
    bit8_value (b7, b6, b5, b4, b3, b2, b1, b0) =
      (UInt8.ofNat b7.toNat * 128 +
       UInt8.ofNat b6.toNat * 64 +
       UInt8.ofNat b5.toNat * 32 +
       UInt8.ofNat b4.toNat * 16 +
       UInt8.ofNat b3.toNat * 8 +
       UInt8.ofNat b2.toNat * 4 +
       UInt8.ofNat b1.toNat * 2 +
       UInt8.ofNat b0.toNat * 1 : UInt8)

-- Provide an independent check of `bit8_value`: build a `BitVec 8`
-- from the bits in least-significant-first order and convert via `Nat`.

def bit8_value_word : Prop :=
  ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bit),
    -- `BitVec.ofBoolListLE` takes the least significant bit first.
    let word : BitVec 8 := BitVec.ofBoolListLE
      ([b0, b1, b2, b3, b4, b5, b6, b7].map (fun b => b.getLsbD 0))
    bit8_value (b7, b6, b5, b4, b3, b2, b1, b0) =
      UInt8.ofNat word.toNat


-- ## U32 to four bytes helper

-- Bits are grouped into bytes, most significant byte and bit first.
abbrev Byte4 : Type :=
  Bit8 × Bit8 × Bit8 × Bit8

-- Split a UInt32 into its four bytes, most significant byte first, each
-- as eight bits, most significant bit first.
--
-- `getLsbD i` is bit `i`, counting from the least significant bit 0.
def u32_byte4 (value : UInt32) : Byte4 :=
  let bit i := BitVec.ofBool (value.toBitVec.getLsbD i)
  ((bit 31, bit 30, bit 29, bit 28,
    bit 27, bit 26, bit 25, bit 24),
   (bit 23, bit 22, bit 21, bit 20,
    bit 19, bit 18, bit 17, bit 16),
   (bit 15, bit 14, bit 13, bit 12,
    bit 11, bit 10, bit 9, bit 8),
   (bit 7, bit 6, bit 5, bit 4,
    bit 3, bit 2, bit 1, bit 0))

-- Bit 31 is the first bit of the first byte, and bit 0 the last bit
-- of the last byte.
--
-- The UInt32 is built from its 32 bits, least significant bit first.

def u32_byte4_bits : Prop :=
  ∀ (b31 b30 b29 b28 b27 b26 b25 b24
     b23 b22 b21 b20 b19 b18 b17 b16
     b15 b14 b13 b12 b11 b10 b9 b8
     b7 b6 b5 b4 b3 b2 b1 b0 : Bit),
    u32_byte4 (UInt32.ofBitVec (BitVec.ofBoolListLE
      ([b0, b1, b2, b3, b4, b5, b6, b7,
        b8, b9, b10, b11, b12, b13, b14, b15,
        b16, b17, b18, b19, b20, b21, b22, b23,
        b24, b25, b26, b27, b28, b29, b30, b31].map (fun b => b.getLsbD 0)))) =
      ((b31, b30, b29, b28, b27, b26, b25, b24),
       (b23, b22, b21, b20, b19, b18, b17, b16),
       (b15, b14, b13, b12, b11, b10, b9, b8),
       (b7, b6, b5, b4, b3, b2, b1, b0))


-- ### UTF-8 encoding specification

-- ## Surrogate code points

-- Surrogate code points are U+D800..U+DFFF.

def is_surrogate_code_point (cp : UInt32) : Bool :=
  decide (cp ≥ 0xD800) &&
  decide (cp ≤ 0xDFFF)

def is_surrogate_code_point_examples : Prop :=
  is_surrogate_code_point 0x0000 = false ∧
  is_surrogate_code_point 0xD7FF = false ∧
  is_surrogate_code_point 0xD800 = true ∧
  is_surrogate_code_point 0xDC00 = true ∧
  is_surrogate_code_point 0xDFFF = true ∧
  is_surrogate_code_point 0xE000 = false


-- ## Unicode scalars

-- A Unicode scalar is any code point from U+0000 to U+10FFFF excluding
-- surrogate code points.
--
-- This is what *we* think a Unicode scalar is.  After this we'll
-- check that our definition matches Lean's own definition for valid
-- Lean `Char` values.

def is_unicode_scalar (cp : UInt32) : Bool :=
  decide (cp ≥ 0x000000) &&
  decide (cp ≤ 0x10FFFF) &&
  !(is_surrogate_code_point cp)

-- The scalar test accepts exactly the values that can inhabit Lean's
-- `Char`.

def is_unicode_scalar_matches_char : Prop :=
  ∀ cp : UInt32, is_unicode_scalar cp = true ↔ cp.isValidChar

-- We'll use `Char` now.

-- Lean strings are UTF-8, which kind of defeats the purpose of having
-- our own independent spec, so we'll use a list of Char values.

abbrev Text : Type := List Char


-- ## Byte shapes

-- By a "byte shape" we mean a series of bytes that has the correct bit
-- pattern for a UTF-8 encoding.  This includes invalid UTF-8 encodings
-- such as overlong encodings, encodings of surrogate code points, and
-- encodings of code point values above U+10FFFF.

-- UTF-8 one-byte shape
--
-- 00000000 00000000 00000000 0yyyzzzz -> 0yyyzzzz
--
-- Returns some byte if the shape matches, or none if the shape doesn't
-- match.

def one_byte_shape (cp : UInt32) : Option UInt8 :=
  match u32_byte4 cp with
  | (( 0,  0,  0,  0,  0,  0,  0,  0),
     ( 0,  0,  0,  0,  0,  0,  0,  0),
     ( 0,  0,  0,  0,  0,  0,  0,  0),
     ( 0, y1, y2, y3, z1, z2, z3, z4)) =>
    some (bit8_value (0, y1, y2, y3, z1, z2, z3, z4))
  | _ =>
    none

-- UTF-8 two-byte shape
--
-- 00000000 00000000 00000xxx yyyyzzzz -> 110xxxyy 10yyzzzz
--
-- Returns the two bytes if the shape matches, or none if the shape
-- doesn't match.
--
-- Capacity includes overlong encodings of 0..127; shortest-form
-- validity is separate.

def two_byte_shape (cp : UInt32) : Option (UInt8 × UInt8) :=
  match u32_byte4 cp with
  | (( 0,  0,  0,  0,  0,  0,  0,  0),
     ( 0,  0,  0,  0,  0,  0,  0,  0),
     ( 0,  0,  0,  0,  0, x1, x2, x3),
     (y1, y2, y3, y4, z1, z2, z3, z4)) =>
    some (bit8_value (1, 1,  0, x1, x2, x3, y1, y2),
          bit8_value (1, 0, y3, y4, z1, z2, z3, z4))
  | _ =>
    none

-- UTF-8 three-byte shape
--
-- 00000000 00000000 wwwwxxxx yyyyzzzz -> 1110wwww 10xxxxyy 10yyzzzz
--
-- Returns the three bytes if the shape matches, or none if the shape
-- doesn't match.
--
-- Capacity includes overlong encodings of 0..2047 and encodings of
-- surrogate code points; validity is separate.

def three_byte_shape (cp : UInt32) : Option (UInt8 × UInt8 × UInt8) :=
  match u32_byte4 cp with
  | (( 0,  0,  0,  0,  0,  0,  0,  0),
     ( 0,  0,  0,  0,  0,  0,  0,  0),
     (w1, w2, w3, w4, x1, x2, x3, x4),
     (y1, y2, y3, y4, z1, z2, z3, z4)) =>
    some (bit8_value (1, 1,  1,  0, w1, w2, w3, w4),
          bit8_value (1, 0, x1, x2, x3, x4, y1, y2),
          bit8_value (1, 0, y3, y4, z1, z2, z3, z4))
  | _ =>
    none

-- UTF-8 four-byte shape
--
-- 00000000 000uvvvv wwwwxxxx yyyyzzzz -> 11110uvv 10vvwwww 10xxxxyy 10yyzzzz
--
-- Returns the four bytes if the shape matches, or none if the shape
-- doesn't match.
--
-- Capacity includes overlong encodings of 0..65535 and encodings of
-- code point values above U+10FFFF; validity is separate.

def four_byte_shape (cp : UInt32) : Option (UInt8 × UInt8 × UInt8 × UInt8) :=
  match u32_byte4 cp with
  | (( 0,  0,  0,  0,  0,  0,  0,  0),
     ( 0,  0,  0,  u, v1, v2, v3, v4),
     (w1, w2, w3, w4, x1, x2, x3, x4),
     (y1, y2, y3, y4, z1, z2, z3, z4)) =>
    some (bit8_value (1, 1,  1,  1,  0,  u, v1, v2),
          bit8_value (1, 0, v3, v4, w1, w2, w3, w4),
          bit8_value (1, 0, x1, x2, x3, x4, y1, y2),
          bit8_value (1, 0, y3, y4, z1, z2, z3, z4))
  | _ =>
    none


-- ## Encoding

-- The UTF-8 encoding of `cp` is its shortest byte shape: one byte when
-- `cp` has a one-byte shape, otherwise two, three or four.  (A longer
-- encoding of a code point that has a shorter shape would be overlong.)
-- Code points above U+1FFFFF have no encoding.

def encoding.four (shape : Option (UInt8 × UInt8 × UInt8 × UInt8)) : Option (List UInt8) :=
  match shape with
  | none =>
    none
  | some (b1, b2, b3, b4) =>
    some [b1, b2, b3, b4]

def encoding.three (cp : UInt32) (shape : Option (UInt8 × UInt8 × UInt8)) : Option (List UInt8) :=
  match shape with
  | none =>
    encoding.four (four_byte_shape cp)
  | some (b1, b2, b3) =>
    some [b1, b2, b3]

def encoding.two (cp : UInt32) (shape : Option (UInt8 × UInt8)) : Option (List UInt8) :=
  match shape with
  | none =>
    encoding.three cp (three_byte_shape cp)
  | some (b1, b2) =>
    some [b1, b2]

def encoding (cp : UInt32) : Option (List UInt8) :=
  match one_byte_shape cp with
  | some b1 =>
    some [b1]
  | none =>
    encoding.two cp (two_byte_shape cp)

-- `seq` is the UTF-8 encoding of the Unicode scalar `cp`.

def encodes (seq : List UInt8) (cp : UInt32) : Prop :=
  is_unicode_scalar cp = true ∧
  encoding cp = some seq


-- ## Valid sequences

-- A "valid sequence" is a sequence of bytes that is the UTF-8 encoding
-- of a Unicode scalar.  Since the encoding of a code point is its
-- shortest byte shape, an overlong encoding is not a valid sequence;
-- nor is the encoding of a surrogate code point or of a value above
-- U+10FFFF, since neither is a Unicode scalar.

def is_valid_sequence (seq : List UInt8) : Prop :=
  ∃ cp : UInt32, encodes seq cp


-- ## A valid sequence at the front of a buffer

-- `bytes` begins with a valid sequence that encodes `cp`, and `rest` is
-- the bytes after it.

def begins_with_scalar (bytes : List UInt8) (cp : UInt32) (rest : List UInt8) : Prop :=
  ∃ seq : List UInt8,
    encodes seq cp ∧
    seq ++ rest = bytes

-- `bytes` does not begin with a valid sequence.

def no_valid_sequence (bytes : List UInt8) : Prop :=
  ∀ (cp : UInt32) (rest : List UInt8), ¬ begins_with_scalar bytes cp rest

-- No valid sequence is a proper prefix of another, so a buffer begins
-- with at most one valid sequence: the scalar and the bytes after it
-- are unique.

def begins_with_scalar_unique : Prop :=
  ∀ (bytes : List UInt8)
    (cp1 : UInt32) (rest1 : List UInt8)
    (cp2 : UInt32) (rest2 : List UInt8),
    begins_with_scalar bytes cp1 rest1 →
    begins_with_scalar bytes cp2 rest2 →
    cp1 = cp2 ∧ rest1 = rest2


-- ## Valid sequence prefix

-- A "valid sequence prefix" is one or more bytes that begin a valid
-- sequence (or could begin a valid sequence): there exists zero or
-- more bytes which when added to them make a valid sequence.
--
-- The empty list is not a valid sequence prefix; a valid sequence is
-- also a valid sequence prefix.
--
-- Later we may find out that the actual input doesn't describe a valid
-- sequence, so this says that if we've only seen these bytes so far,
-- they *could* be the start of a legal encoding (including being
-- themselves a complete valid sequence).

def is_valid_sequence_prefix : List UInt8 → Prop
  | [] =>
    False
  | b1 :: more =>
    ∃ rest : List UInt8,
      is_valid_sequence ((b1 :: more) ++ rest)

-- While a non-valid sequence can sometimes become a valid sequence by
-- adding more bytes (i.e. to complete the sequence), a non-empty
-- sequence of bytes that is not a valid sequence *prefix* cannot
-- become a valid prefix by adding more bytes.
--
-- That is, a non-empty prefix which is not a valid sequence prefix
-- stays as an invalid prefix no matter what bytes might be added to
-- it.

def not_valid_sequence_prefix_extended : Prop :=
  ∀ (b1 : UInt8) (more extra : List UInt8),
    ¬ is_valid_sequence_prefix (b1 :: more) →
    ¬ is_valid_sequence_prefix ((b1 :: more) ++ extra)


-- ## Byte prefix

-- We define a "prefix" to mean that the buffer begins with the bytes
-- of the prefix.

def is_prefix (pre : List UInt8) (bytes : List UInt8) : Prop :=
  ∃ rest : List UInt8,
    pre ++ rest = bytes


-- ## Maximal subparts

-- Where the bytes being decoded do not begin with a valid sequence,
-- the "maximal subpart" at their front is the run of bytes replaced by
-- one U+FFFD.  The Unicode Standard (§3.9) defines it as the longest
-- prefix that is either a valid sequence prefix or a single byte.
--
-- So it is either:
--
-- * the first byte alone, when it is not a valid sequence prefix (by
--   `not_valid_sequence_prefix_extended`, no longer prefix is one
--   either); or,
--
-- * when the first byte is a valid sequence prefix, the longest run of
--   bytes at the front that is also a valid sequence prefix.
--
-- In the second case the prefix stops short of a whole sequence:
-- either the input ends after it, or the next byte cannot extend it.

-- Consider an example where we have input bytes F0 9F 98 41.
--
-- First we see F0.  By itself it is not a valid sequence, but it
-- is a valid sequence prefix, so we can't tell yet whether the input
-- begins with a valid sequence or not.
--
-- The same holds when we see F0 9F and then F0 9F 98: each is a valid
-- sequence prefix (F0 9F 98 80 would be U+1F600), but not yet a whole
-- sequence.
--
-- The next byte, 41, cannot continue F0 9F 98, so only when we see the
-- 41 do we know that the input does not begin with a valid sequence.
--
-- And yet because we don't know how the bad bytes came about, it's
-- possible that the 41 is valid input in its own right.  Thus Unicode
-- defines the "maximal subpart" to be *only* the longest valid sequence
-- prefix (when the first byte is a valid sequence prefix), not
-- including the byte that showed the prefix could not be completed.
-- The next byte, 41 in our example, is decoded fresh.
--
-- This means that the result of our example is U+FFFD followed by "A"
-- (41).

-- `longer_not_valid_prefix` is a relation that states that if
-- `subpart` is a prefix of `bytes`, adding one or more of the following
-- bytes from `bytes` to the subpart will not produce a valid sequence
-- prefix.
--
-- By itself this relation doesn't say anything about whether `subpart`
-- itself is a valid prefix, only that no longer prefix of `bytes` is a
-- valid prefix.

def maximal_subpart.longer_not_valid_prefix (subpart : List UInt8) (bytes : List UInt8) : Prop :=
  ∀ (c : UInt8) (extra : List UInt8),
    is_prefix (subpart ++ c :: extra) bytes →
    ¬ is_valid_sequence_prefix (subpart ++ c :: extra)

-- `subpart` is the maximal subpart at the front of the non-empty bytes
-- `b1 :: more`: a prefix of them that is either a valid sequence prefix
-- or the first byte alone, such that no longer prefix is a valid
-- sequence prefix.  Meant for bytes that do not begin with a valid
-- sequence.

def maximal_subpart (b1 : UInt8) (more : List UInt8)
    (subpart : List UInt8) : Prop :=
  is_prefix subpart (b1 :: more) ∧
  (is_valid_sequence_prefix subpart ∨ subpart = [b1]) ∧
  maximal_subpart.longer_not_valid_prefix subpart (b1 :: more)

-- Now we check our definition of "maximal subpart".
--
-- Given a non-empty buffer that doesn't begin with a valid sequence, a
-- maximal subpart both exists and is unique.

def maximal_subpart_exists : Prop :=
  ∀ (b1 : UInt8) (more : List UInt8),
    no_valid_sequence (b1 :: more) →
    ∃ subpart : List UInt8, maximal_subpart b1 more subpart

def maximal_subpart_unique : Prop :=
  ∀ (b1 : UInt8) (more : List UInt8) (s1 s2 : List UInt8),
    maximal_subpart b1 more s1 →
    maximal_subpart b1 more s2 →
    s1 = s2


-- ### Decoding a complete buffer.

-- We start by specifying how a complete buffer is decoded, and later
-- we'll require that stream decoding must have the same result.


-- ## Unicode replacement character

-- Ill-formed input is replaced as the Unicode Standard recommends (§3.9,
-- "U+FFFD Substitution of Maximal Subparts"): each maximal subpart, the
-- longest run of bytes that is a valid sequence prefix or else a single
-- byte, becomes one U+FFFD.

-- U+FFFD REPLACEMENT CHARACTER.

def replacement_char : Char :=
  '\uFFFD'

-- U+FFFD REPLACEMENT CHARACTER, as a one-character text.

def replacement_char_string : Text :=
  [replacement_char]


-- ## Decoding the first code point of a complete buffer

-- These relations are on complete buffers: an incomplete sequence at
-- the end of the buffer results in a replacement character.

-- For use with a non-empty buffer (the first byte `b1` and the
-- remaining bytes `more`) that doesn't begin with a valid sequence,
-- `decodes_first.replaced` is a relation which states that, for some
-- `subpart` and `rest`:
--
-- * `subpart` is the maximal subpart at the front of the buffer;
--
-- * the buffer is `subpart` followed by `rest`; and
--
-- * `result` is the Unicode replacement character and `rest`.

def decodes_first.replaced (b1 : UInt8) (more : List UInt8)
    (result : Option (Char × List UInt8)) : Prop :=
  ∃ subpart : List UInt8, ∃ rest : List UInt8,
    maximal_subpart b1 more subpart ∧
    subpart ++ rest = b1 :: more ∧
    result = some (replacement_char, rest)

-- `bytes` begins with a valid sequence, and `result` is the scalar that
-- it encodes and the bytes after it.

def decodes_first.scalar (bytes : List UInt8)
    (result : Option (Char × List UInt8)) : Prop :=
  ∃ c : Char, ∃ rest : List UInt8,
    begins_with_scalar bytes c.val rest ∧
    result = some (c, rest)

-- Decoding the first code point of the non-empty buffer `b1 :: more`
-- gives `result`: the scalar of the valid sequence at the front of the
-- buffer and the bytes after it, or, when the buffer doesn't begin with
-- a valid sequence, the replaced result.

def decodes_first.nonempty (b1 : UInt8) (more : List UInt8)
    (result : Option (Char × List UInt8)) : Prop :=
  decodes_first.scalar (b1 :: more) result ∨
    (no_valid_sequence (b1 :: more) ∧ decodes_first.replaced b1 more result)

-- Decoding the first code point of the complete buffer `bytes` gives
-- `result`: none if `bytes` is empty, otherwise the code point and the
-- bytes that follow it.

def decodes_first : List UInt8 → Option (Char × List UInt8) → Prop
  | [], result =>
    result = none
  | b1 :: more, result =>
    decodes_first.nonempty b1 more result

-- Now we add some checks for our definition.

-- We check that for any buffer, decodes_first implies that a result
-- exists. (That is, we haven't created a definition for which there is
-- some buffer that no `result` value at all satisfies the definition.)
-- The result itself can be none or some, we just require that there is
-- one.

def decodes_first_exists : Prop :=
  ∀ bytes : List UInt8,
    ∃ result : Option (Char × List UInt8), decodes_first bytes result

-- We also check for uniqueness: for any buffer, there is only one
-- `result` value which satisfies our definition.

def decodes_first_unique : Prop :=
  ∀ (bytes : List UInt8) (r1 r2 : Option (Char × List UInt8)),
    decodes_first bytes r1 →
    decodes_first bytes r2 →
    r1 = r2

-- Check that decoding the first code point of an empty buffer gives
-- none.  This is trivial given our decodes_first def above, but we
-- include for completeness.

def decodes_first_empty : Prop :=
  ∀ result : Option (Char × List UInt8),
    decodes_first [] result →
    result = none

-- Check that decoding the first code point of any non-empty buffer
-- always gives some.

def decodes_first_nonempty : Prop :=
  ∀ (b1 : UInt8) (more : List UInt8) (result : Option (Char × List UInt8)),
    decodes_first (b1 :: more) result →
    result.isSome = true

-- Decoding the complete buffer `bytes` gives the text `text`: empty if
-- there is nothing to decode, otherwise the code point that
-- `decodes_first` gives followed by the text from decoding the bytes
-- after it.
--
-- The recursion is on `text`, which shrinks at each step.

def decodes (bytes : List UInt8) : Text → Prop
  | [] =>
    decodes_first bytes none
  | c :: more =>
    ∃ rest : List UInt8,
      decodes_first bytes (some (c, rest)) ∧ decodes rest more

-- Decoding the first characters of `bytes` gives `text` and leaves
-- `remaining` bytes. Decode each character with the following bytes
-- still present, so they can determine where a maximal subpart ends.

def decodes_prefix (bytes : List UInt8) : Text → List UInt8 → Prop
  | [], remaining => bytes = remaining
  | c :: more, remaining =>
    ∃ rest : List UInt8,
      decodes_first bytes (some (c, rest)) ∧ decodes_prefix rest more remaining

-- Every buffer decodes to some text.

def decodes_exists : Prop :=
  ∀ bytes : List UInt8,
    ∃ text : Text, decodes bytes text

-- A buffer decodes to only one text.

def decodes_unique : Prop :=
  ∀ (bytes : List UInt8) (t1 t2 : Text),
    decodes bytes t1 →
    decodes bytes t2 →
    t1 = t2

-- Bytes in hex: 65 = 0x41 "A", 66 = 0x42 "B", 72 = 0x48 "H",
-- 128 = 0x80, 130 = 0x82, 144 = 0x90, 152 = 0x98, 159 = 0x9F,
-- 160 = 0xA0, 169 = 0xA9, 172 = 0xAC, 192 = 0xC0, 194 = 0xC2,
-- 224 = 0xE0, 226 = 0xE2, 237 = 0xED, 240 = 0xF0, 244 = 0xF4,
-- 255 = 0xFF.

def decodes_examples : Prop :=
  -- Nothing to decode.
  decodes [] [] ∧
  -- One-byte sequences.
  decodes [65, 66] ['A', 'B'] ∧
  -- A two-byte sequence: C2 A9 is U+00A9.
  decodes [194, 169] ['©'] ∧
  -- A lead byte followed by a byte that cannot continue it: the lead
  -- byte is replaced, and "A" decodes afresh.
  decodes [194, 65] (replacement_char_string ++ ['A']) ∧
  -- C0 is not a valid sequence prefix (it would be overlong), nor is
  -- a lone continuation byte: each is replaced separately.
  decodes [192, 128] (replacement_char_string ++ replacement_char_string) ∧
  -- A sequence left unfinished at the end of the buffer is replaced.
  decodes [194] replacement_char_string ∧
  -- The second C2 cannot continue the first; it then begins C2 A9.
  decodes [194, 194, 169] (replacement_char_string ++ ['©']) ∧
  -- Valid sequences around a byte that never appears in UTF-8.
  decodes [72, 194, 169, 255]
    (['H', '©'] ++ replacement_char_string) ∧
  -- A three-byte sequence: E2 82 AC is U+20AC.
  decodes [226, 130, 172] ['€'] ∧
  -- A four-byte sequence: F0 9F 98 80 is U+1F600.
  decodes [240, 159, 152, 128] ['😀'] ∧
  -- The two bytes of an unfinished three-byte sequence are one maximal
  -- subpart, so they give one replacement character.
  decodes [226, 130] replacement_char_string ∧
  -- The same subpart when the next byte cannot continue it.
  decodes [226, 130, 65] (replacement_char_string ++ ['A']) ∧
  -- Three bytes of an unfinished four-byte sequence are also one
  -- maximal subpart.
  decodes [240, 159, 152] replacement_char_string ∧
  -- The same subpart when the next byte cannot continue it.
  decodes [240, 159, 152, 65] (replacement_char_string ++ ['A']) ∧
  -- E0 80 would be overlong: E0 must be followed by A0..BF.
  decodes [224, 128, 128]
    (replacement_char_string ++ replacement_char_string ++ replacement_char_string) ∧
  -- ED A0 would begin a surrogate: ED must be followed by 80..9F.
  decodes [237, 160, 128]
    (replacement_char_string ++ replacement_char_string ++ replacement_char_string) ∧
  -- F4 90 would exceed U+10FFFF: F4 must be followed by 80..8F.
  decodes [244, 144, 128, 128]
    (replacement_char_string ++ replacement_char_string ++
     replacement_char_string ++ replacement_char_string)


-- ## Lean's UTF-8 decoder

-- Lean has a UTF-8 decoder!  Does Lean's implementation agree with
-- our spec?
--
-- Lean's `String.fromUTF8Lossy` handles invalid sequences but doesn't
-- follow Unicode's maximal-subpart recommendation for generating
-- replacement characters.
--
-- We can however show that our spec agrees with Lean's implementation
-- for valid buffers.

-- A complete, valid encoding consists of one valid byte sequence per
-- character, in order, with no bytes left over.

def encodes_text (bytes : List UInt8) : Text → Prop
  | [] => bytes = []
  | c :: more =>
    ∃ seq rest : List UInt8,
      encodes seq c.val ∧ seq ++ rest = bytes ∧ encodes_text rest more

-- Lean's decoder and our specification agree on complete, valid buffers.

def decodes_matches_lean : Prop :=
  ∀ (bytes : List UInt8) (text : Text),
    encodes_text bytes text →
    decodes bytes text ∧ (bytes.toByteArray.utf8Decode?).map Array.toList = some text


-- ### From text to strings

-- These conversions preserve the sequence of Unicode scalar values, including
-- when two strings are joined.

def text_string_interop : Prop :=
  (∀ text : Text, (String.ofList text).toList = text) ∧
  (∀ text : String, String.ofList text.toList = text) ∧
  (∀ left right : String, (left ++ right).toList = left.toList ++ right.toList)

-- The streaming laws use strings with the same byte-level decoding rules.

def decodes_string (bytes : List UInt8) (text : String) : Prop :=
  decodes bytes text.toList

def decodes_string_prefix (bytes : List UInt8) (text : String) (remaining : List UInt8) : Prop :=
  decodes_prefix bytes text.toList remaining


-- ### Stream decoding

-- `D.start` is the decoder state before any input.
--
-- `D.decode_buffer state buffer` takes the next buffer of bytes and
-- returns the new state and the text that is now fully resolved.
--
-- `D.decode_done state` returns the remaining text at the end of input.
--
-- The implementation chooses `D.State`. The laws describe the text
-- returned by the decoder.

structure Decoder where
  State : Type
  start : State
  decode_buffer : State → List UInt8 → State × String
  decode_done : State → String

-- We'll show that regardless of how the input is split into buffers,
-- the result of the stream decoding (all of the text returned by
-- `decode_buffer` and `decode_done`, concatenated together)
-- satisfies our specification for decoding a complete input (all the
-- buffers concatenated together).

-- We'll also show that each call to `decode_buffer` returns all of the
-- text that *can* be returned based on the input buffers seen so far.
-- (Otherwise, for example, an implementation could keep all the input
-- buffers in the state and then deliver the entire decoded text from
-- the call to `decode_done`.)

-- ## Running the decoder

-- We define a function `decoded`:
--
-- `decoded D (buffers : List (List UInt8)) : String`
--
-- It takes a list of buffers, where each buffer is a list of bytes.  It
-- returns the output text, the concatenation of the text returned by
-- the calls to `decode_buffer` and the final call to `decode_done`.

-- To keep track of our state running the decoder, we use a pair of the
-- decoder state that we need to pass to the decoder functions and the
-- concatenated text returned so far.

def feed.prepend (D : Decoder) (text : String) (result : D.State × String) :
    D.State × String :=
  match result with
  | (state, more) => (state, text ++ more)

def feed.then (D : Decoder) (result : D.State × String)
    (rest : D.State → D.State × String) :
    D.State × String :=
  match result with
  | (state, text) => feed.prepend D text (rest state)

-- Give `buffers` to `D.decode_buffer` in order, starting from `state`,
-- and join the text that the calls return.

def feed (D : Decoder) : List (List UInt8) → D.State → D.State × String
  | [], state =>
    (state, "")
  | buffer :: rest, state =>
    feed.then D (D.decode_buffer state buffer)
      (fun s => feed D rest s)

-- The text returned for `buffers`, without calling `D.decode_done`.

def decoded_so_far.text (D : Decoder) (fed : D.State × String) : String :=
  match fed with
  | (_state, text) => text

def decoded_so_far (D : Decoder) (buffers : List (List UInt8)) : String :=
  decoded_so_far.text D (feed D buffers D.start)

-- The text returned for `buffers`, including calling `D.decode_done`.

def decoded.text (D : Decoder) (fed : D.State × String) : String :=
  match fed with
  | (state, text) => text ++ D.decode_done state

def decoded (D : Decoder) (buffers : List (List UInt8)) : String :=
  decoded.text D (feed D buffers D.start)


-- ## Running the decoder satisfies `decodes_string`

-- In whatever way the input is split into buffers, giving them in
-- order to `D.decode_buffer` and then calling `D.decode_done`
-- gives what their concatenation decodes to.

def utf8_decodes (D : Decoder) : Prop :=
  ∀ buffers : List (List UInt8),
    decodes_string (List.flatten buffers) (decoded D buffers)

-- `pre` is a prefix of `text`.

def is_text_prefix (pre : String) (text : String) : Prop :=
  ∃ more : String, pre ++ more = text

-- After each buffer, the decoder has returned the longest text that
-- every continuation of the input agrees on.  This has two halves.

-- Safe: whatever bytes follow, the whole input decodes to text that
-- begins with the text returned so far.  Later bytes cannot change
-- anything already returned.

def utf8_decode_buffer_safe (D : Decoder) : Prop :=
  ∀ (buffers : List (List UInt8)) (rest : List UInt8) (full : String),
    decodes_string (List.flatten buffers ++ rest) full →
    is_text_prefix (decoded_so_far D buffers) full

-- ## Strictly prompt

-- We start with a strict definition of promptness: the decoder always
-- immediately returns a character as soon as it's settled, both for
-- valid input sequences and for generating replacement chars for
-- invalid sequences.

-- For the bytes `bytes` followed by `rest`, every complete decoding
-- agrees that `c` comes immediately after the text returned so far.
--
-- (For UTF-8, every complete input has exactly one decoding, as we
-- stated by `decodes_exists` and `decodes_unique` above. Our
-- definition of "promptness" doesn't depend on this, so our
-- promptness law will quantify over all possible decodings.)

def next_char_to_be_decoded_is (bytes rest : List UInt8)
    (returned : String) (c : Char) : Prop :=
  ∀ (full : { text : String // decodes_string (bytes ++ rest) text }),
    is_text_prefix (returned ++ String.singleton c) full.val

-- Suppose every complete decoding of every possible continuation has
-- `c` immediately after the text returned so far.  This means that the
-- decoder could have returned `c` already!  We describe the decoder as being
-- "prompt" when there is no such character: the decoder immediately
-- returns all characters as soon as they are fixed and future input
-- can't change them.

def utf8_decode_buffer_prompt (D : Decoder) : Prop :=
  ∀ buffers : List (List UInt8),
    ¬ (∃ c : Char,
      ∀ rest : List UInt8,
        next_char_to_be_decoded_is (List.flatten buffers) rest (decoded_so_far D buffers) c)


-- ## Promptness with a bounded delay

-- Here's a looser definition of promptness: a character will have
-- been delivered after at most N additional bytes have been seen, or
-- the end of input.
--
-- Note that this doesn't require that delivery be delayed!  It simply
-- states that there is a maximum delay.

def utf8_decode_buffer_prompt_with_delay (D : Decoder) (delay : Nat) : Prop :=
  ∀ buffers : List (List UInt8),
    let bytes := List.flatten buffers
    let earlier := bytes.take (bytes.length - delay)
    ¬ (∃ c : Char,
      ∀ rest : List UInt8,
        next_char_to_be_decoded_is earlier rest (decoded_so_far D buffers) c)

-- Here we check that a delay of zero gives the original promptness law.

def utf8_decode_buffer_prompt_with_delay_zero : Prop :=
  ∀ D : Decoder,
    utf8_decode_buffer_prompt D ↔ utf8_decode_buffer_prompt_with_delay D 0


-- ## Promptness for the next valid sequence

-- Here we specify that after the previous character has been
-- delivered, the next character will be delivered promptly if it
-- will be generated from a valid sequence.
--
-- The way we write that is that after accounting for the characters
-- already returned, the remaining bytes cannot begin with a complete
-- valid sequence (because if it did, it should have been returned
-- already).
--
-- This applies at the start of the stream and after a replacement has
-- been returned.  For example, with F5 41 the decoder may delay the
-- replacement and 'A' together. Once it returns the replacement, it
-- must also return 'A'.

def utf8_decode_buffer_prompt_for_next_valid_sequence (D : Decoder) : Prop :=
  ∀ (buffers : List (List UInt8)) (remaining : List UInt8),
    decodes_string_prefix (List.flatten buffers) (decoded_so_far D buffers) remaining →
    no_valid_sequence remaining


-- ## Characterizing Node's promptness

-- From inspection, it looks like Node v26.13.1 promptly emits a
-- character from a valid sequence once all preceding characters have
-- been emitted.  It emits any determined character within three more
-- input bytes, or at EOF if that comes first.
--
-- Note that Node is actually more prompt than this in various corner
-- cases, here we're saying "Node is at least this prompt", not that
-- we're completely characterizing Node's promptness.
--
-- And also note that nothing has been proved!  This characterizes
-- that I think Node is at least this prompt, not a proof that Node
-- actually is always this prompt.


def node_characterization (D : Decoder) : Prop :=
  utf8_decodes D ∧
  utf8_decode_buffer_safe D ∧
  utf8_decode_buffer_prompt_for_next_valid_sequence D ∧
  utf8_decode_buffer_prompt_with_delay D 3


-- ## Correct implementation

-- For our decoder implementation, a correct decoder satisfies all
-- three streaming laws.

def Decoder.Correct (D : Decoder) : Prop :=
  utf8_decodes D ∧
  utf8_decode_buffer_safe D ∧
  utf8_decode_buffer_prompt D
