import Utf8Laws

namespace LinePrefixJS

/-- The character immediately before this position exists and is LF. -/
def previous_char_newline (input : Text) : Nat → Prop
  | 0 => False
  | previous + 1 =>
    if inBounds : previous < input.length then
      input[previous]'inBounds = '\n'
    else
      False

/-- A position is the gap after `pos` input characters. A line begins
    at the start of input or immediately after LF. -/
def begins_line (input : Text) (pos : Nat) : Prop :=
  pos = 0 ∨ previous_char_newline input pos

/-- There is a character immediately after this position. -/
def has_more_input (input : Text) (pos : Nat) : Prop :=
  pos < input.length

def prefix_needed (input : Text) (pos : Nat) : Prop :=
  begins_line input pos ∧ has_more_input input pos

/-- The output consists of one piece per input character, in input order.
    Each piece contains its character and exactly the prefix required at
    that position. -/
def prefix_lines (input output : Text) : Prop :=
  ∃ pieces : List Text,
    pieces.length = input.length ∧
    output = pieces.flatten ∧
    ∀ (pos : Nat) (c : Char), input[pos]? = some c →
      (prefix_needed input pos → pieces[pos]? = some ['>', ' ', c]) ∧
      (¬ prefix_needed input pos → pieces[pos]? = some [c])

/-- Every input has exactly one output satisfying the line prefix rules. -/
def prefixLines_exists_unique : Prop :=
  ∀ input : Text, ∃ output : Text,
    prefix_lines input output ∧
    ∀ other : Text, prefix_lines input other → other = output

end LinePrefixJS
