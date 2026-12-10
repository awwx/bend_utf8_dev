import Mathlib.Basic.ExistsUnique
import at_most_one

/-!
# A declarative specification of UTF-8 decoding
-/

open scoped AtMostOne

/-!
## Surrogate code points
-/

/-- Surrogate code points are U+D800..U+DFFF. These are invalid in
UTF-8. -/

def is_surrogate_code_point (cp : UInt32) : Bool :=
  decide (cp ≥ 0xD800) &&
  decide (cp ≤ 0xDFFF)

/-- *_LAW_*: Some examples of code points which are and are not
surrogates. -/

def is_surrogate_code_point_examples : Prop :=
  is_surrogate_code_point 0x0000 = false ∧
  is_surrogate_code_point 0xD7FF = false ∧
  is_surrogate_code_point 0xD800 = true ∧
  is_surrogate_code_point 0xDC00 = true ∧
  is_surrogate_code_point 0xDFFF = true ∧
  is_surrogate_code_point 0xE000 = false


/-!
# Unicode scalars

## {lit}`is_unicode_scalar`
-/

/-- A Unicode scalar is a code point from {lit}`U+0000` to
{lit}`U+10FFFF`, excluding surrogate code points. -/

def is_unicode_scalar (cp : UInt32) : Bool :=
  decide (cp ≥ 0x000000) &&
  decide (cp ≤ 0x10FFFF) &&
  !(is_surrogate_code_point cp)


/-!
## Lean's Char equivalence with our Unicode scalar

Lean has a {name}`Char` type which encapsulates Unicode scalars
... do the values that can inhabit a Lean {name}`Char` exactly
match those allowed by our own {name}`is_unicode_scalar` definition?
-/

/-- *_LAW_*: Lean's {lit}`isValidChar` agrees with our
specification. -/

def is_unicode_scalar_matches_char : Prop :=
  ∀ cp : UInt32, is_unicode_scalar cp = true ↔ cp.isValidChar

/-!
Why yes!

We'll use {name}`Char` now that we've demonstrated that Lean agrees
with us.
-/

/-!
## Byte shapes

A "byte shape" is a series of bytes that has the correct bit
pattern for a UTF-8 encoding.

Note that this includes _invalid_ UTF-8 encodings such as overlong
encodings, encodings of surrogate code points, and encodings of code
point values above {lit}`U+10FFFF`.
-/

section

/-- For our bit patterns below, allow us to use "0" for False -/

local instance boolOfNatZero : OfNat Bool 0 := ⟨false⟩

/-- and "1" for True -/

local instance boolOfNatOne : OfNat Bool 1 := ⟨true⟩

/-- Pack eight bits, most significant first, into a {name}`UInt8`
byte. -/

def byte (b7 b6 b5 b4 b3 b2 b1 b0 : Bool) : UInt8 :=
  UInt8.ofBitVec (BitVec.ofBoolListBE [b7, b6, b5, b4, b3, b2, b1, b0])

/-- Unpack a code point into four bytes (most significant byte first),
each with eight bits (most significant bit first). -/

def codepoint_bits (cp : UInt32) : List (List Bool) :=
  List.ofFn fun byte : Fin 4 =>
    List.ofFn fun bit : Fin 8 =>
      cp.toBitVec.getMsbD (8 * byte.val + bit.val)

/-- *_LAW_*: Some examples of {name}`codepoint_bits`. -/

def codepoint_bits_examples : Prop :=
  codepoint_bits 0x80000000 =
    [[1, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 0]] ∧
  codepoint_bits 0x01000000 =
    [[0, 0, 0, 0, 0, 0, 0, 1],
     [0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 0]] ∧
  codepoint_bits 0x00000001 =
    [[0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 1]]

/-!
### UTF-8 one-byte shape

{lit}`00000000 00000000 00000000 0yyyzzzz -> 0yyyzzzz`
-/

/-- Return a one-byte list if the shape matches, or none otherwise. -/

def one_byte_shape (cp : UInt32) : Option (List UInt8) :=
  match codepoint_bits cp with
  | [[0,  0,  0,  0,  0,  0,  0,  0],
     [0,  0,  0,  0,  0,  0,  0,  0],
     [0,  0,  0,  0,  0,  0,  0,  0],
     [0, y1, y2, y3, z1, z2, z3, z4]] =>
    some [byte 0 y1 y2 y3 z1 z2 z3 z4]
  | _ =>
    none

/-!
### UTF-8 two-byte shape

{lit}`00000000 00000000 00000xxx yyyyzzzz -> 110xxxyy 10yyzzzz`

Note that this includes overlong encodings of code points {lit}`U+0000`
through {lit}`U+007F`.
-/

/-- Return a two-byte list if the shape matches, or none otherwise. -/

def two_byte_shape (cp : UInt32) : Option (List UInt8) :=
  match codepoint_bits cp with
  | [[0,  0,  0,  0,  0,  0,  0,  0],
     [0,  0,  0,  0,  0,  0,  0,  0],
     [0,  0,  0,  0,  0, x1, x2, x3],
     [y1, y2, y3, y4, z1, z2, z3, z4]] =>
    some [byte  1  1  0 x1 x2 x3 y1 y2,
          byte  1  0 y3 y4 z1 z2 z3 z4]
  | _ =>
    none

/-!
### UTF-8 three-byte shape

{lit}`00000000 00000000 wwwwxxxx yyyyzzzz -> 1110wwww 10xxxxyy 10yyzzzz`

Note that this includes overlong encodings of code points {lit}`U+0000`
through {lit}`U+07FF` and encodings of surrogate code points.
-/

/-- Return a three-byte list if the shape matches, or none otherwise. -/

def three_byte_shape (cp : UInt32) : Option (List UInt8) :=
  match codepoint_bits cp with
  | [[0,  0,  0,  0,  0,  0,  0,  0],
     [0,  0,  0,  0,  0,  0,  0,  0],
     [w1, w2, w3, w4, x1, x2, x3, x4],
     [y1, y2, y3, y4, z1, z2, z3, z4]] =>
    some [byte  1  1  1  0 w1 w2 w3 w4,
          byte  1  0 x1 x2 x3 x4 y1 y2,
          byte  1  0 y3 y4 z1 z2 z3 z4]
  | _ =>
    none

/-!
### UTF-8 four-byte shape

{lit}`00000000 000uvvvv wwwwxxxx yyyyzzzz -> 11110uvv 10vvwwww 10xxxxyy 10yyzzzz`

Note that this includes overlong encodings of code points
{lit}`U+0000` through {lit}`U+FFFF` and encodings of code point values
above {lit}`U+10FFFF`.
-/

/-- Return a four-byte list if the shape matches, or none otherwise. -/

def four_byte_shape (cp : UInt32) : Option (List UInt8) :=
  match codepoint_bits cp with
  | [[0,  0,  0,  0,  0,  0,  0,  0],
     [0,  0,  0, u1, v1, v2, v3, v4],
     [w1, w2, w3, w4, x1, x2, x3, x4],
     [y1, y2, y3, y4, z1, z2, z3, z4]] =>
    some [byte  1  1  1  1  0 u1 v1 v2,
          byte  1  0 v3 v4 w1 w2 w3 w4,
          byte  1  0 x1 x2 x3 x4 y1 y2,
          byte  1  0 y3 y4 z1 z2 z3 z4]
  | _ =>
    none


end

/-!
# UTF-8 Encoding
-/

/--
The UTF-8 encoding of a code point {name}`cp` is its shortest byte
shape: one byte when {name}`cp` has a one-byte shape, otherwise two,
three or four.  (A longer encoding of a code point that has a shorter
shape would be overlong.)
-/

def encoding (cp : UInt32) : Option (List UInt8) :=
  one_byte_shape cp <|>
  two_byte_shape cp <|>
  three_byte_shape cp <|>
  four_byte_shape cp

/-- True when {name}`seq` is the UTF-8 encoding of the Unicode scalar
{name}`cp`. -/

def encodes (seq : List UInt8) (cp : UInt32) : Prop :=
  is_unicode_scalar cp = true ∧
  encoding cp = some seq


/-!
## Valid sequences

A "valid sequence" is a sequence of bytes that is the UTF-8 encoding
of a Unicode scalar.

Since the encoding of a code point is its shortest byte shape, an
overlong encoding is not a valid sequence; nor is the encoding of a
surrogate code point or of a value above U+10FFFF, since neither is a
Unicode scalar.
-/

/-- True when {name}`seq` is the encoding of some valid scalar. -/

def is_valid_sequence (seq : List UInt8) : Prop :=
  ∃ scalar : UInt32, encodes seq scalar

/-!
## Byte prefix
-/

/-- A "prefix" of a buffer is a sequence of bytes at the beginning of
the buffer. -/

def is_prefix (pre : List UInt8) (buffer : List UInt8) : Prop :=
  ∃ rest : List UInt8,
    pre ++ rest = buffer

/-!
## A valid sequence at the front of a buffer
-/

/-- True when {name}`buffer` begins with a valid sequence that encodes
{name}`scalar`, and {name}`rest` is the bytes after it. -/

def begins_with_encoding_of_scalar
    (buffer : List UInt8) (scalar : UInt32) (rest : List UInt8) : Prop :=
  ∃ seq : List UInt8,
    encodes seq scalar ∧
    seq ++ rest = buffer

/-- *_LAW_*: A buffer begins with at most one valid sequence. -/

def begins_with_encoding_of_scalar_unique : Prop :=
  ∀ buffer : List UInt8,
    ∃≤1 (scalar, rest) : UInt32 × List UInt8,
      begins_with_encoding_of_scalar buffer scalar rest

/-- True when {name}`buffer` begins with the encoding of a valid scalar. -/

def begins_with_valid_sequence (buffer : List UInt8) : Prop :=
  ∃ (scalar : UInt32) (rest : List UInt8),
    begins_with_encoding_of_scalar buffer scalar rest

/-!
# Incomplete sequence

An incomplete sequence is one or more bytes that is not a valid
sequence itself, but can be completed to a valid UTF-8 sequence by
appending one or more bytes. For example, {lit}`C2` is incomplete
because {lit}`C2 A9` encodes {lit}`U+00A9`.  -/

/-- True when the bytes form a nonempty, proper prefix of a valid
UTF-8 sequence. -/

def is_incomplete_sequence (seq : List UInt8) : Prop :=
  seq ≠ [] ∧
  ∃ rest : List UInt8,
    rest ≠ [] ∧
    is_valid_sequence (seq ++ rest)

/-- *_LAW_*: If appending bytes to a nonempty sequence gives an
incomplete sequence, the original sequence was already incomplete. -/

def not_incomplete_sequence_extended : Prop :=
  ∀ (b1 : UInt8) (more extra : List UInt8),
    ¬ is_incomplete_sequence (b1 :: more) →
    ¬ is_incomplete_sequence ((b1 :: more) ++ extra)

/-!
# Maximal subpart of an ill-formed subsequence

When the input to a UTF-8 decoder is not a valid UTF-8 sequence, the
Unicode standard recommends (but doesn't require) that implementation
use the "maximal subpart" method of converting the invalid sequence to
the U+FFFD replacement character.

Not all implementations follow the recommendation.  For example,
Lean's {lit}`String.fromUTF8Lossy` replaces invalid sequences with
U+FFFD, but doesn't follow the maximal subpart approach.

Where the bytes being decoded do not begin with a valid sequence, the
"maximal subpart" at their front is the run of bytes replaced by one
U+FFFD.  The Unicode Standard (§3.9) defines it as the longest prefix
that is either an incomplete sequence or a single byte.

So it is either:

* the first byte alone, when it cannot start a multi-byte sequence;
  or,

* when the first byte can start a multi-byte sequence, the longest
  incomplete sequence at the front of the buffer

Consider an example where we have input bytes {lit}`F0 9F 98 41`.

First we see {lit}`F0`, an incomplete sequence. We need more bytes
to tell whether the input begins with a valid sequence.

The same holds when we see {lit}`F0 9F` and then {lit}`F0 9F 98`: each
is an incomplete sequence ({lit}`F0 9F 98 80` would encode
{lit}`U+1F600`).

The next byte, {lit}`41`, cannot continue {lit}`F0 9F 98`, so only
when we see {lit}`41` do we know that the input does not begin with a
valid sequence.

And yet because we don't know how the bad bytes came about, it's
possible that {lit}`41` is valid input in its own right. The maximal
subpart ends after {lit}`F0 9F 98`, and {lit}`41` is decoded fresh.

This means that the result of our example is {lit}`U+FFFD` followed by
{lit}`"A"` ({lit}`41`).
-/

/-- The first case for a maximal subpart: the buffer is nonempty and
doesn't begin with a valid sequence, and its first byte cannot start
a multi-byte sequence. The maximal subpart is the first byte alone. -/

def maximal_subpart_single_byte (subpart buffer : List UInt8) : Prop :=
  match buffer with
  | [] => False
  | b1 :: _ =>
    ¬ begins_with_valid_sequence buffer ∧
    ¬ is_incomplete_sequence [b1] ∧
    subpart = [b1]

/-- The second case for a maximal subpart: the buffer doesn't begin
with a valid sequence. We take the longest incomplete sequence at
the front of the buffer as the maximal subpart. -/

def maximal_subpart_incomplete_sequence (subpart buffer : List UInt8) :
    Prop :=
  ¬ begins_with_valid_sequence buffer ∧
  is_prefix subpart buffer ∧
  is_incomplete_sequence subpart ∧
  ∀ (another_subpart_byte : UInt8) (more_subpart_bytes : List UInt8),
    let longer_subpart :=
      subpart ++ (another_subpart_byte :: more_subpart_bytes)
    is_prefix longer_subpart buffer →
    ¬ is_incomplete_sequence longer_subpart

/-- The maximal subpart at the front of a non-empty buffer that does
not begin with a valid sequence. -/

def maximal_subpart (subpart buffer : List UInt8) : Prop :=
  maximal_subpart_single_byte subpart buffer ∨
  maximal_subpart_incomplete_sequence subpart buffer

/-!
Now we'll check our definition of "maximal subpart".

Given a non-empty buffer that doesn't begin with a valid sequence, a
maximal subpart both exists and is unique.
-/

/-- *_LAW_*: For any non-empty buffer that doesn't begin with a valid
sequence, there is exactly one maximal subpart. -/

def exactly_one_maximal_subpart : Prop :=
  ∀ (buffer : List UInt8),
    (buffer ≠ [] ∧ ¬ begins_with_valid_sequence buffer) →
    ∃! subpart : List UInt8, maximal_subpart subpart buffer

/-- *_LAW_*: Example. -/

def maximal_subpart_example : Prop :=
  -- `F0 9F 98 80` is a valid sequence.
  is_valid_sequence [0xF0, 0x9F, 0x98, 0x80] ∧

  -- Therefore `F0 9F 98` is an incomplete sequence.
  is_incomplete_sequence [0xF0, 0x9F, 0x98] ∧

  -- `F0 9F 98 41` is an invalid sequence.
  ¬ is_valid_sequence [0xF0, 0x9F, 0x98, 0x41] ∧

  -- This makes `F0 9F 98` the maximal subpart.
  maximal_subpart [0xF0, 0x9F, 0x98] [0xF0, 0x9F, 0x98, 0x41]

/-!
# Decoding the first character of a complete buffer

These relations are on complete buffers: an incomplete sequence at
the end of the buffer results in a replacement character.
-/

/-- The output decodes the first character from the input
{name}`buffer`: the decoded character and the remainder of the buffer
following the sequence encoding the character. --/

def decodes_first_scalar (buffer : List UInt8)
    (output : Char × List UInt8) : Prop :=
  ∃ c : Char, ∃ rest : List UInt8,
    begins_with_encoding_of_scalar buffer c.val rest ∧
    output = (c, rest)

/-- The Unicode replacement character. -/

def replacement_char : Char := '\uFFFD'

/-- The output decodes an invalid sequence at the beginning of the
buffer: resulting in the Unicode replacement character, and the
remainder of the buffer following the maximal subpart of the invalid
sequence. -/

def decodes_first_replaced (buffer : List UInt8)
    (output : Char × List UInt8) : Prop :=
  ∃ subpart : List UInt8, ∃ rest : List UInt8,
    maximal_subpart subpart buffer ∧
    subpart ++ rest = buffer ∧
    output = (replacement_char, rest)

/-- The output decodes the first character of the input {name}`buffer`: either the Unicode scalar for a valid sequence or the replacement character for an invalid sequence. -/

def decodes_first_character (buffer : List UInt8)
    (output : Char × List UInt8) : Prop :=
  decodes_first_scalar buffer output ∨
  decodes_first_replaced buffer output

/-- Our result is {lit}`none` when no output satisfies the relation for
decoding the first character for this buffer. -/

def decodes_first_none (buffer : List UInt8)
    (result : Option (Char × List UInt8)) : Prop :=
  (¬ ∃ output : Char × List UInt8,
    decodes_first_character buffer output) ∧
  result = none

/-- Our {name}`result` is {lit}`some output` for an output which does
decode the first character of our input {name}`buffer`. -/

def decodes_first_some (buffer : List UInt8)
    (result : Option (Char × List UInt8)) : Prop :=
  ∃ output : Char × List UInt8,
    decodes_first_character buffer output ∧
    result = some output

/-- Decoding the first character of a complete buffer gives either
{lit}`none` or the character and the remaining bytes. -/

def decodes_first (buffer : List UInt8)
    (result : Option (Char × List UInt8)) : Prop :=
  decodes_first_none buffer result ∨
  decodes_first_some buffer result

/-!
Now we add some checks for our definition.
-/

/-- *_LAW_*: Every buffer produces exactly one result for
{name}`decodes_first`. -/

def exactly_one_first_decoding : Prop :=
  ∀ bytes : List UInt8,
    ∃! result : Option (Char × List UInt8), decodes_first bytes result

/-- *_LAW_*: The result of {name}`decodes_first` is {lit}`none` exactly
when the buffer is empty. -/

def decodes_first_none_iff_empty : Prop :=
  ∀ (buffer : List UInt8) (result : Option (Char × List UInt8)),
    decodes_first buffer result →
    (result = none ↔ buffer = [])

/-- Decoding the first characters of {name}`buffer` gives {name}`text`
and leaves {name}`remaining` bytes. -/

def decodes_prefix (buffer : List UInt8) (text : List Char)
    (remaining : List UInt8) : Prop :=
  match text with
  | [] => buffer = remaining
  | c :: more =>
    ∃ rest : List UInt8,
      decodes_first buffer (some (c, rest)) ∧
      decodes_prefix rest more remaining

/-- Decoding the complete buffer gives the text and leaves no
remaining bytes. -/

def decodes (bytes : List UInt8) (text : List Char) : Prop :=
  decodes_prefix bytes text []

/-- *_LAW_*: Every buffer decodes to exactly one text. -/

def exactly_one_decoding : Prop :=
  ∀ bytes : List UInt8,
    ∃! text : List Char, decodes bytes text

/-- *_LAW_*: The decoder gives the expected text for these examples. -/

def decodes_examples : Prop :=
  -- Nothing to decode.
  decodes [] [] ∧
  -- One-byte sequences.
  decodes [0x41, 0x42] ['A', 'B'] ∧
  -- A two-byte sequence: C2 A9 is U+00A9.
  decodes [0xC2, 0xA9] ['©'] ∧
  -- A lead byte followed by a byte that cannot continue it: the lead
  -- byte is replaced, and "A" decodes afresh.
  decodes [0xC2, 0x41] [replacement_char, 'A'] ∧
  -- C0 cannot start a valid sequence (it would be overlong), nor can
  -- a lone continuation byte: each is replaced separately.
  decodes [0xC0, 0x80] [replacement_char, replacement_char] ∧
  -- A sequence left unfinished at the end of the buffer is replaced.
  decodes [0xC2] [replacement_char] ∧
  -- The second C2 cannot continue the first; it then begins C2 A9.
  decodes [0xC2, 0xC2, 0xA9] [replacement_char, '©'] ∧
  -- Valid sequences around a byte that never appears in UTF-8.
  decodes [0x48, 0xC2, 0xA9, 0xFF] ['H', '©', replacement_char] ∧
  -- A three-byte sequence: E2 82 AC is U+20AC.
  decodes [0xE2, 0x82, 0xAC] ['€'] ∧
  -- A four-byte sequence: F0 9F 98 80 is U+1F600.
  decodes [0xF0, 0x9F, 0x98, 0x80] ['😀'] ∧
  -- The two bytes of an unfinished three-byte sequence are one maximal
  -- subpart, so they give one replacement character.
  decodes [0xE2, 0x82] [replacement_char] ∧
  -- The same subpart when the next byte cannot continue it.
  decodes [0xE2, 0x82, 0x41] [replacement_char, 'A'] ∧
  -- Three bytes of an unfinished four-byte sequence are also one
  -- maximal subpart.
  decodes [0xF0, 0x9F, 0x98] [replacement_char] ∧
  -- The same subpart when the next byte cannot continue it.
  decodes [0xF0, 0x9F, 0x98, 0x41] [replacement_char, 'A'] ∧
  -- E0 80 would be overlong: E0 must be followed by A0..BF.
  decodes [0xE0, 0x80, 0x80]
    [replacement_char, replacement_char, replacement_char] ∧
  -- ED A0 would begin a surrogate: ED must be followed by 80..9F.
  decodes [0xED, 0xA0, 0x80]
    [replacement_char, replacement_char, replacement_char] ∧
  -- F4 90 would exceed U+10FFFF: F4 must be followed by 80..8F.
  decodes [0xF4, 0x90, 0x80, 0x80]
    [replacement_char, replacement_char, replacement_char, replacement_char]


/-!
# Lean's UTF-8 decoder

Lean has a UTF-8 decoder!  Does Lean's implementation agree with
our spec?

Lean's {lit}`String.fromUTF8Lossy` handles invalid sequences but doesn't
follow Unicode's maximal-subpart recommendation for generating
replacement characters.

We can however show that our spec agrees with Lean's implementation
for valid buffers.
-/

/-- {name}`buffer` encodes {name}`text`. -/

def encodes_text (text : List Char) (buffer : List UInt8) : Prop :=
  match text with
  | [] => buffer = []
  | c :: more =>
    ∃ seq rest : List UInt8,
      buffer = seq ++ rest ∧
      encodes seq c.val ∧
      encodes_text more rest

/-- *_LAW_*: Lean's decoder and our specification agree on complete,
valid buffers. -/

def decodes_matches_lean : Prop :=
  ∀ (text : List Char) (buffer : List UInt8),
    encodes_text text buffer →
    decodes buffer text ∧
    (buffer.toByteArray.utf8Decode?).map Array.toList = some text

/-! Decoding to strings

Using {lit}`List Char` was convenient for our specification for
decoding character by character, but as we move on to stream decoding
it will be more helpful to decode straight to strings.
-/

/-- {name}`buffer` decodes to {name}`text` followed by the
{name}`remaining` bytes in the buffer. -/

def decodes_string_prefix (buffer : List UInt8) (text : String)
    (remaining : List UInt8) : Prop :=
  decodes_prefix buffer text.toList remaining

/-- The complete {name}`buffer` decodes to {name}`text`. -/

def decodes_utf8 (buffer : List UInt8) (text : String) : Prop :=
  decodes buffer text.toList


/-!
# Stream decoding

We specify the requirements for a streaming decoder:

* Regardless of how the input is split into buffers, concatenating the
  result of decoding each buffer gives the same result as decoding the
  complete input.

* We can require partial or complete promptness: decoded characters
  should be delivered as soon as sufficient input has been provided to
  complete them.

We model a decoder as having an internal state, a {lit}`decode_buffer`
function which is fed each input buffer as it becomes available, and a
{lit}`decode_done` function which is called at the end when the
complete input has been provided.
-/

/-- The UTF8_Streaming_Decoder interface: -/

structure UTF8_Streaming_Decoder where
  /-- {lit}`State` is the internal state type chosen by the implementation. -/
  State : Type

  /-- {lit}`start_state` is the decoder state before any input has been read. -/
  start_state : State

  /-- {lit}`decode_buffer` takes the decoder's current state and the
  next buffer to decode, and returns the fully resolved text followed
  by the new state. -/
  decode_buffer : State → ByteArray → String × State

  /-- {lit}`decode_done` takes the decoder's state and returns the
  remaining text at the end of input. -/

  decode_done : State → String


/-!
## Running the decoder

Since the decoder state is opaque to us, this is a perfect time to use
a state monad!  The monad will take care of passing the state along
for us.
-/

/-- Decode one buffer, return the resolved text, and carry the updated
state to the next action. -/

def UTF8_Streaming_Decoder.feed_buffer (D : UTF8_Streaming_Decoder)
    (buffer : ByteArray) : StateM D.State String :=
  StateT.modifyGet fun state => D.decode_buffer state buffer

/-- Return the remaining text at the end of input. -/

def UTF8_Streaming_Decoder.finish (D : UTF8_Streaming_Decoder) :
    StateM D.State String := do
  return D.decode_done (← get)

/-- Decode the buffers in order and concatenate the text they
return. Note this doesn't call {lit}`decode_done`. -/

def feed (D : UTF8_Streaming_Decoder) (buffers : List ByteArray) :
    StateM D.State String := do
  let texts ← buffers.mapM D.feed_buffer
  return String.join texts

/-- Return the text emitted while feeding the buffers, without yet
calling {lit}`decode_done`. -/

def decoded_so_far (D : UTF8_Streaming_Decoder)
    (buffers : List ByteArray) : String :=
  (feed D buffers).run' D.start_state

/-- A complete decode run: return the text emitted while feeding the
buffers, followed by the final text emitted at end of input. -/

def run_decoder (D : UTF8_Streaming_Decoder) (buffers : List ByteArray) :
    String :=
  let decode : StateM D.State String := do
    let text ← feed D buffers
    let finalText ← D.finish
    return text ++ finalText
  decode.run' D.start_state


/-!
## Running a decoder satisfies {name}`decodes_utf8`
-/

/-- Concatenate the bytes of the buffers in order. -/

def concat_buffer_bytes (buffers : List ByteArray) : List UInt8 :=
  (buffers.map ByteArray.toList).flatten

/-- For every input and every partition of that input into buffers,
running the decoder on those buffers gives the decoding of the input. -/

def utf8_streaming_decoder_decodes_correctly
    (D : UTF8_Streaming_Decoder) : Prop :=
  ∀ (input : ByteArray) (buffers : List ByteArray),
    input.toList = concat_buffer_bytes buffers →
    decodes_utf8 input.toList (run_decoder D buffers)

/-- {name}`pre` is a prefix of {name}`text`. -/

def is_text_prefix (pre : String) (text : String) : Prop :=
  ∃ more : String, pre ++ more = text

/-- Whatever text is returned by calls to {lit}`decode_buffer` will be
the prefix of decoding the complete input, regardless of whatever
bytes might follow the buffers processed so far.  That is, later bytes
cannot change any text already returned. -/

def utf8_streaming_decoder_buffer_safe
    (D : UTF8_Streaming_Decoder) : Prop :=
  ∀ (buffers : List ByteArray) (rest : List UInt8) (full : String),
    decodes_utf8 (concat_buffer_bytes buffers ++ rest) full →
    is_text_prefix (decoded_so_far D buffers) full

/-- *_LAW_*: Any decoder that satisfies
{name}`utf8_streaming_decoder_decodes_correctly` will also satisfy
{name}`utf8_streaming_decoder_buffer_safe`. -/

def utf8_streaming_decoder_decodes_correctly_implies_buffer_safe : Prop :=
  ∀ D : UTF8_Streaming_Decoder,
    utf8_streaming_decoder_decodes_correctly D →
    utf8_streaming_decoder_buffer_safe D

/-!
# Promptness

So far we haven't said anything about how _promptly_ a decoder returns
resolved text.  A conforming and safe decoder would still be free, for
example, to return nothing from calls to {lit}`decode_buffer` and then
return the entire decoded text from {lit}`decode_done`.

Different implementations can have different degrees of promptness.

## Strictly prompt

We start with a strict definition of promptness: the decoder always
immediately returns a character as soon as it's settled, both for
valid input sequences and for generating replacement chars for
invalid sequences.

Suppose every complete decoding of every possible continuation of the
buffers processed so far has {lit}`c` immediately after the text
returned up to this point. This means that the decoder could have
returned {lit}`c` already!  We describe the decoder as being "prompt"
when there is no such character: the decoder immediately returns all
characters as soon as they are fixed and future input can't change
them.
-/

/-- For the bytes {name}`bytes` followed by {name}`rest`, every
complete decoding agrees that {name}`c` comes immediately after the
text returned so far.

(For UTF-8, every complete input has exactly one decoding, as we
stated by {name}`exactly_one_decoding` above. Our definition of
promptness doesn't depend on this, so our promptness law will
quantify over all possible decodings.) -/

def next_char_to_be_decoded_is (bytes rest : List UInt8)
    (returned : String) (c : Char) : Prop :=
  ∀ (full : { text : String // decodes_utf8 (bytes ++ rest) text }),
    is_text_prefix (returned ++ String.singleton c) full.val

def utf8_streaming_decoder_strictly_prompt
    (D : UTF8_Streaming_Decoder) : Prop :=
  ∀ buffers : List ByteArray,
    ¬ (∃ c : Char,
      ∀ rest : List UInt8,
        next_char_to_be_decoded_is (concat_buffer_bytes buffers) rest
          (decoded_so_far D buffers) c)

/-!
## Promptness with a bounded delay

Here's a looser definition of promptness: a character will have
been delivered after at most N additional bytes have been seen, or
the end of input.

Note that this doesn't require that delivery be delayed!  It simply
states that there is a _maximum_ delay.
-/

def utf8_streaming_decoder_prompt_with_delay
    (D : UTF8_Streaming_Decoder) (delay : Nat) : Prop :=
  ∀ buffers : List ByteArray,
    let bytes := concat_buffer_bytes buffers
    let earlier := bytes.take (bytes.length - delay)
    ¬ (∃ c : Char,
      ∀ rest : List UInt8,
        next_char_to_be_decoded_is
          earlier rest (decoded_so_far D buffers) c)

/-- *_LAW_*: Promptness with a delay of zero is equivalent to strict
promptness. -/

def utf8_streaming_decoder_prompt_with_delay_zero : Prop :=
  ∀ D : UTF8_Streaming_Decoder,
    utf8_streaming_decoder_strictly_prompt D ↔
    utf8_streaming_decoder_prompt_with_delay D 0

/-!
## Promptness for the next valid sequence

We can also have an implementation that promptly delivers characters
for valid encoding, but might delay delivery of the Unicode
replacement character for invalid encodings.

Here we specify that after the previous character has been
delivered, the next character will be delivered promptly if it
will be generated from a valid sequence.

The way we write that is that after accounting for the characters
already returned, the remaining bytes cannot begin with a complete
valid sequence (because if it did, it should have been returned
already).

This applies at the start of the stream and after a replacement has
been returned.  For example, with F5 41 the decoder may delay the
replacement and 'A' together. Once it returns the replacement, it
must also return 'A'.
-/

def utf8_streaming_decoder_prompt_for_next_valid_sequence
    (D : UTF8_Streaming_Decoder) : Prop :=
  ∀ (buffers : List ByteArray) (remaining : List UInt8),
    decodes_string_prefix (concat_buffer_bytes buffers)
      (decoded_so_far D buffers) remaining →
    ¬ begins_with_valid_sequence remaining

/-!
# Characterizing UTF-8 Streaming Decoders

## Perfect decoding
-/

/-- A perfect decoder: correct and strictly prompt. -/

def perfect_utf8_streaming_decoder (D : UTF8_Streaming_Decoder) : Prop :=
  utf8_streaming_decoder_decodes_correctly D ∧
  utf8_streaming_decoder_strictly_prompt D

/-!
## Node UTF-8 Streaming Decoder

From inspection, it looks like Node v26.13.1 promptly emits a
character from a valid sequence once all preceding characters have
been emitted.  It emits any determined character within three more
input bytes, or at end of input if that comes first.

Note that Node is actually more prompt than this in various corner
cases, here we're saying "Node is at least this prompt", not that
we're completely characterizing Node's promptness.

And also note that nothing has been proved!  This characterizes
that we think Node is at least this prompt, not a proof that Node
actually is always this prompt.
-/

def node_v26_utf8_streaming_decoder (D : UTF8_Streaming_Decoder) : Prop :=
  utf8_streaming_decoder_decodes_correctly D ∧
  utf8_streaming_decoder_prompt_for_next_valid_sequence D ∧
  utf8_streaming_decoder_prompt_with_delay D 3
