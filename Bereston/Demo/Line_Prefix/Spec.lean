module

public import Mathlib.Basic.ExistsUnique
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace Bereston.Demo.Line_Prefix.Spec

/-!
# Character position

A position is a location where new characters can be inserted.  For
example, for {lit}`"ABC"`, there are four positions: before the "A",
between the "A" and "B", between the "B" and "C", and after the "C":

```
 A B C
0 1 2 3
```
-/

/-- A valid position for an input. -/

structure Position (input : List Char) where
  index : Nat
  valid : index ≤ input.length

/-- *_LAW_*: Every input has exactly one more valid position than it
has characters. -/

def position_count_matches_input_length : Prop :=
  ∀ input : List Char, Nat.card (Position input) = input.length + 1

/-- True when there's a character immediately after this position. -/

def has_more_input (input : List Char) (pos : Position input) : Prop :=
  pos.index < input.length

/-- True when the character immediately before this position exists
and is LF. -/

def previous_char_newline
    (input : List Char) (pos : Position input) : Prop :=
  let ⟨index, valid⟩ := pos
  if not_at_beginning : index > 0 then
    input[index - 1] = '\n'
  else
    False

/-- True when the position is at the beginning of a line: either at
the start of input or immediately after LF. -/

def begins_line (input : List Char) (pos : Position input) : Prop :=
  pos.index = 0 ∨ previous_char_newline input pos

/-- True when a prefix needs to be inserted at this position. -/

def should_insert_prefix
    (input : List Char) (pos : Position input) : Prop :=
  begins_line input pos ∧ has_more_input input pos

/-! Lean needs a little help. -/

variable
  [∀ (input : List Char) (pos : Position input),
     Decidable (has_more_input input pos)]
  [∀ (input : List Char) (pos : Position input),
     Decidable (should_insert_prefix input pos)]

/-- Each input character can be transformed into one or more output
characters: either just the character itself if we're not inserted a
prefix at this position, or with the prefix inserted. -/

def transform_at_position
    (input : List Char) (pos : Position input) : List Char :=
  if more : has_more_input input pos then
    let c := input[pos.index]
    if should_insert_prefix input pos then ['>', ' ', c] else [c]
  else
    []

/-- The output consists of one piece per input character, in input
order.  Each piece contains its character and exactly the prefix
required at that position. -/

def prefix_lines (input output : List Char) : Prop :=
  ∃ pieces : List (List Char),
    pieces.length = input.length ∧
    output = pieces.flatten ∧
    ∀ pos : Position input, has_more_input input pos →
      pieces[pos.index]? = some (transform_at_position input pos)

/-- Every input has exactly one output satisfying the line prefix
rules. -/

def exactly_one_prefix_lines : Prop :=
  ∀ input : List Char, ∃! output : List Char, prefix_lines input output

/-- Every output satisfying the line prefix rules preserves the input
characters in order. -/

def prefix_lines_inserts_only : Prop :=
  ∀ input output : List Char,
    prefix_lines input output → List.Sublist input output

/-- True when the output is a correct prefix lines of input as
strings. -/

def prefix_lines_strings (input output : String) : Prop :=
  prefix_lines input.toList output.toList

end Bereston.Demo.Line_Prefix.Spec
