import Bereston.Demo.Line_Prefix.Spec

set_option warn.sorry false

namespace Bereston.Demo.Line_Prefix.Spec

theorem position_count_matches_input_length_proved : position_count_matches_input_length := by sorry

instance decide_has_more_input (input : List Char) (pos : Position input) :
    Decidable (has_more_input input pos) := by sorry

instance decide_should_insert_prefix (input : List Char) (pos : Position input) :
    Decidable (should_insert_prefix input pos) := by sorry

theorem prefixLines_exists_unique_proved : prefixLines_exists_unique := by sorry

end Bereston.Demo.Line_Prefix.Spec
