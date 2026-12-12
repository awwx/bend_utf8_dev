/- Trusted challenge: review this file together with ../Spec.lean and the
comparator configurations. The holes are intentional: comparator requires the
untrusted solution to fill them, preserving the statements and all spec definitions.
This module must never import the solution or its proofs. -/
import Bereston.UTF8.Spec

set_option warn.sorry false

namespace Bereston.UTF8.Spec

theorem is_surrogate_code_point_examples_proved : is_surrogate_code_point_examples := by sorry
theorem is_unicode_scalar_matches_char_proved : is_unicode_scalar_matches_char := by sorry
theorem begins_with_encoding_of_scalar_unique_proved :
    begins_with_encoding_of_scalar_unique := by sorry
theorem not_incomplete_sequence_extended_proved : not_incomplete_sequence_extended := by sorry
theorem exactly_one_maximal_subpart_proved :
    exactly_one_maximal_subpart := by sorry
theorem is_maximal_subpart_example_proved : is_maximal_subpart_example := by sorry
theorem exactly_one_first_decoding_proved : exactly_one_first_decoding := by sorry
theorem exactly_one_decoding_proved : exactly_one_decoding := by sorry
theorem decodes_first_none_iff_empty_proved :
    decodes_first_none_iff_empty := by sorry
theorem decodes_matches_lean_proved : decodes_matches_lean := by sorry

theorem decodes_examples_proved : decodes_examples := by sorry
theorem utf8_streaming_decoder_decodes_correctly_implies_buffer_safe_proved :
    utf8_streaming_decoder_decodes_correctly_implies_buffer_safe := by sorry
theorem utf8_streaming_decoder_prompt_with_delay_zero_proved :
    utf8_streaming_decoder_prompt_with_delay_zero := by sorry

end Bereston.UTF8.Spec
