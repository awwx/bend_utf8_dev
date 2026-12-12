import Bereston.Demo.Line_Prefix.Spec

namespace Bereston.Demo.Line_Prefix.Spec

theorem position_count_matches_input_length_proved : position_count_matches_input_length := by
  intro input
  let positions : Position input ≃ Fin (input.length + 1) := {
    toFun := fun pos => ⟨pos.index, Nat.lt_succ_of_le pos.valid⟩
    invFun := fun i => ⟨i.val, Nat.le_of_lt_succ i.isLt⟩
    left_inv := fun ⟨_, _⟩ => rfl
    right_inv := fun ⟨_, _⟩ => rfl }
  simpa only [Nat.card_fin] using Nat.card_congr positions

instance decide_has_more_input (input : List Char) (pos : Position input) :
    Decidable (has_more_input input pos) :=
  inferInstanceAs (Decidable (pos.index < input.length))

instance decide_should_insert_prefix (input : List Char) (pos : Position input) :
    Decidable (should_insert_prefix input pos) := by
  cases pos
  unfold should_insert_prefix begins_line has_more_input previous_char_newline
  split <;> infer_instance

def prefixPieces (previous : Option Char) (input : List Char) : List (List Char) :=
  ((previous :: input.map some).zip input).map fun (p, c) =>
    (if p = none ∨ p = some '\n' then ['>', ' '] else []) ++ [c]

def prefixAfter (previous : Option Char) (input : List Char) : List Char :=
  (prefixPieces previous input).flatten

theorem prefixAfter_spec (input : String) :
    prefix_lines input (String.ofList (prefixAfter none input.toList)) := by
  unfold prefix_lines
  rw [String.toList_ofList]
  refine ⟨prefixPieces none input.toList, ?_, rfl, ?_⟩
  · simp [prefixPieces]
  intro position more
  obtain ⟨pos, valid⟩ := position
  change pos < input.toList.length at more
  cases pos with
  | zero =>
    simp [prefixPieces, transform_at_position, should_insert_prefix, begins_line, has_more_input, more]
    rfl
  | succ pos =>
    by_cases lf : input.toList[pos] = '\n' <;>
      simp [prefixPieces, transform_at_position, should_insert_prefix, begins_line,
        previous_char_newline, has_more_input, more, lf] <;> rfl

/-- The per-position rules determine the entire output. -/
theorem prefixLines_unique {input left right : String}
    (hLeft : prefix_lines input left) (hRight : prefix_lines input right) : left = right := by
  apply String.toList_injective
  obtain ⟨leftPieces, leftLength, leftOutput, leftAt⟩ := hLeft
  obtain ⟨rightPieces, rightLength, rightOutput, rightAt⟩ := hRight
  have same : leftPieces = rightPieces := by
    apply List.ext_getElem?
    intro pos
    by_cases inBounds : pos < input.toList.length
    · let position : Position input.toList := ⟨pos, Nat.le_of_lt inBounds⟩
      exact (leftAt position inBounds).trans (rightAt position inBounds).symm
    · have leftOutside : leftPieces.length ≤ pos := leftLength ▸ Nat.le_of_not_gt inBounds
      have rightOutside : rightPieces.length ≤ pos := rightLength ▸ Nat.le_of_not_gt inBounds
      rw [List.getElem?_eq_none leftOutside, List.getElem?_eq_none rightOutside]
  rw [leftOutput, rightOutput, same]

theorem prefixLines_exists_unique_proved : prefixLines_exists_unique := by
  intro input
  have correct := prefixAfter_spec input
  exact ⟨String.ofList (prefixAfter none input.toList), correct, fun _ otherCorrect => prefixLines_unique otherCorrect correct⟩

end Bereston.Demo.Line_Prefix.Spec
