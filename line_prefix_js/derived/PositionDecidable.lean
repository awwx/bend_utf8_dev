import PrefixLaws

namespace LinePrefixJS

instance decide_has_more_input (input : List Char) (pos : Position input) :
    Decidable (has_more_input input pos) :=
  inferInstanceAs (Decidable (pos.index < input.length))

instance decide_prefix_needed (input : List Char) (pos : Position input) :
    Decidable (prefix_needed input pos) := by
  cases pos
  unfold prefix_needed begins_line has_more_input previous_char_newline
  split <;> infer_instance

end LinePrefixJS
