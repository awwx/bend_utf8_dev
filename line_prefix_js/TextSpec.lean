import Utf8Laws

namespace LinePrefixJS

/-- A gap after `index` characters, including the gap at the end of input. -/
structure Position (length : Nat) where
  index : Nat
  valid : index ≤ length

def valid_position (input : Text) : Type :=
  Position input.length

/-- The character immediately before this position exists and is LF. -/
def previous_char_newline (input : Text) (pos : valid_position input) : Prop :=
  let ⟨index, valid⟩ := pos
  if not_at_beginning : index > 0 then
    input[index - 1] = '\n'
  else
    False

/-- A line begins at the start of input or immediately after LF. -/
def begins_line (input : Text) (pos : valid_position input) : Prop :=
  pos.index = 0 ∨ previous_char_newline input pos

/-- There is a character immediately after this position. -/
def has_more_input (input : Text) (pos : valid_position input) : Prop :=
  pos.index < input.length

def prefix_needed (input : Text) (pos : valid_position input) : Prop :=
  begins_line input pos ∧ has_more_input input pos

/-- The output consists of one piece per input character, in input order.
    Each piece contains its character and exactly the prefix required at
    that position. -/
def prefix_lines (input output : Text) : Prop :=
  ∃ pieces : List Text,
    pieces.length = input.length ∧
    output = pieces.flatten ∧
    ∀ (pos : valid_position input) (c : Char), input[pos.index]? = some c →
      (prefix_needed input pos → pieces[pos.index]? = some ['>', ' ', c]) ∧
      (¬ prefix_needed input pos → pieces[pos.index]? = some [c])

/-- Every input has exactly one output satisfying the line prefix rules. -/
def prefixLines_exists_unique : Prop :=
  ∀ input : Text, ∃ output : Text,
    prefix_lines input output ∧
    ∀ other : Text, prefix_lines input other → other = output

end LinePrefixJS
