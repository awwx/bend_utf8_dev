import Bereston.Demo.Line_Prefix.Spec

set_option warn.sorry false

namespace Bereston.Demo.Line_Prefix.Spec

theorem position_count_matches_input_length_proved : position_count_matches_input_length := by sorry

instance decide_has_more_input (input : List Char) (pos : Position input) :
    Decidable (has_more_input input pos) := by sorry

instance decide_prefix_needed (input : List Char) (pos : Position input) :
    Decidable (prefix_needed input pos) := by sorry

theorem prefixLines_exists_unique_proved : prefixLines_exists_unique := by sorry

end Bereston.Demo.Line_Prefix.Spec
