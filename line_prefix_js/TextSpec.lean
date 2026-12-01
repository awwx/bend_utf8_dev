import Utf8Laws

namespace LinePrefixJS

/-- A gap after `index` characters, including the gap at the end of input. -/
structure Position (input : Text) where
  index : Nat
  valid : index ≤ input.length

/-- The character immediately before this position exists and is LF. -/
def previous_char_newline (input : Text) (pos : Position input) : Prop :=
  let ⟨index, valid⟩ := pos
  if not_at_beginning : index > 0 then
    input[index - 1] = '\n'
  else
    False

/-- A line begins at the start of input or immediately after LF. -/
def begins_line (input : Text) (pos : Position input) : Prop :=
  pos.index = 0 ∨ previous_char_newline input pos

/-- There is a character immediately after this position. -/
def has_more_input (input : Text) (pos : Position input) : Prop :=
  pos.index < input.length

def prefix_needed (input : Text) (pos : Position input) : Prop :=
  begins_line input pos ∧ has_more_input input pos

section

variable
  [∀ (input : Text) (pos : Position input), Decidable (has_more_input input pos)]
  [∀ (input : Text) (pos : Position input), Decidable (prefix_needed input pos)]

def transform_at_position (input : Text) (pos : Position input) : Text :=
  if more : has_more_input input pos then
    let c := input[pos.index]
    if prefix_needed input pos then ['>', ' ', c] else [c]
  else
    []

/-- The output consists of one piece per input character, in input order.
    Each piece contains its character and exactly the prefix required at
    that position. -/
def prefix_lines (input output : Text) : Prop :=
  ∃ pieces : List Text,
    pieces.length = input.length ∧
    output = pieces.flatten ∧
    ∀ pos : Position input, has_more_input input pos →
      pieces[pos.index]? = some (transform_at_position input pos)

/-- Every input has exactly one output satisfying the line prefix rules. -/
def prefixLines_exists_unique : Prop :=
  ∀ input : Text, ∃ output : Text,
    prefix_lines input output ∧
    ∀ other : Text, prefix_lines input other → other = output

end

end LinePrefixJS
