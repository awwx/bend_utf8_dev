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
  ∀ input : List Char, ∃ positions : List (Position input),
    positions.Nodup ∧
    (∀ pos : Position input, pos ∈ positions) ∧
    positions.length = input.length + 1

/-- True when there's a character immediately after this position. -/

def has_more_input (input : List Char) (pos : Position input) : Prop :=
  pos.index < input.length

/-- True when the character immediately before this position exists
and is LF. -/

def previous_char_newline (input : List Char) (pos : Position input) : Prop :=
  let ⟨index, valid⟩ := pos
  if not_at_beginning : index > 0 then
    input[index - 1] = '\n'
  else
    False

/-- True when the position is at the beginning of a line: either at
the start of input or immediately after LF. -/

def begins_line (input : List Char) (pos : Position input) : Prop :=
  pos.index = 0 ∨ previous_char_newline input pos

def prefix_needed (input : List Char) (pos : Position input) : Prop :=
  begins_line input pos ∧ has_more_input input pos

variable
  [∀ (input : List Char) (pos : Position input), Decidable (has_more_input input pos)]
  [∀ (input : List Char) (pos : Position input), Decidable (prefix_needed input pos)]

def transform_at_position (input : List Char) (pos : Position input) : List Char :=
  if more : has_more_input input pos then
    let c := input[pos.index]
    if prefix_needed input pos then ['>', ' ', c] else [c]
  else
    []

/-- The output consists of one piece per input character, in input order.
    Each piece contains its character and exactly the prefix required at
    that position. -/
def prefix_lines_chars (input output : List Char) : Prop :=
  ∃ pieces : List (List Char),
    pieces.length = input.length ∧
    output = pieces.flatten ∧
    ∀ pos : Position input, has_more_input input pos →
      pieces[pos.index]? = some (transform_at_position input pos)

/-- Apply the positional rules to the Unicode scalars of the input and output. -/
def prefix_lines (input output : String) : Prop :=
  prefix_lines_chars input.toList output.toList

/-- Every input has exactly one output satisfying the line prefix rules. -/
def prefixLines_exists_unique : Prop :=
  ∀ input : String, ∃ output : String,
    prefix_lines input output ∧
    ∀ other : String, prefix_lines input other → other = output

end Bereston.Demo.Line_Prefix.Spec
