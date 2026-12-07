/- Trusted challenge: review this file together with Utf8Laws.lean and the
comparator configurations. The holes are intentional: comparator requires the
untrusted solution to fill them, preserving the statements and all spec definitions.
This module must never import the solution or its proofs. -/
import Utf8Laws

set_option warn.sorry false

namespace Utf8Pure

theorem is_surrogate_code_point_examples_proved : is_surrogate_code_point_examples := by sorry
theorem is_unicode_scalar_matches_char_proved : is_unicode_scalar_matches_char := by sorry
theorem begins_with_encoding_of_scalar_unique_proved :
    begins_with_encoding_of_scalar_unique := by sorry
theorem not_valid_sequence_prefix_extended_proved : not_valid_sequence_prefix_extended := by sorry
theorem exactly_one_maximal_subpart_proved :
    exactly_one_maximal_subpart := by sorry
theorem exactly_one_first_decoding_proved : exactly_one_first_decoding := by sorry
theorem exactly_one_decoding_proved : exactly_one_decoding := by sorry
theorem decodes_first_empty_proved : decodes_first_empty := by sorry
theorem decodes_first_nonempty_is_some_proved :
    decodes_first_nonempty_is_some := by sorry
theorem decodes_matches_lean_proved : decodes_matches_lean := by sorry
theorem text_string_interop_proved : text_string_interop := by sorry

theorem decodes_examples_proved : decodes_examples := by sorry
theorem utf8_decode_buffer_prompt_with_delay_zero_proved :
    utf8_decode_buffer_prompt_with_delay_zero := by sorry

-- The solution supplies this definition; no implementation is trusted here.
def RefDecoder : Decoder := by sorry

theorem RefDecoder_correct : Decoder.Correct RefDecoder := by sorry

end Utf8Pure
