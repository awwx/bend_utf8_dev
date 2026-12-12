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

theorem prefix_lines_inserts_only_proved : prefix_lines_inserts_only := by
  intro input output correct
  obtain ⟨pieces, _, rfl, pieceAt⟩ := correct
  apply List.sublist_flatten_iff.mpr
  refine ⟨input.map (fun c => [c]), (List.flatMap_singleton' input).symm, ?_⟩
  intro i hi
  have inBounds : i < input.length := by simpa using hi
  let pos : Position input := ⟨i, Nat.le_of_lt inBounds⟩
  have more : has_more_input input pos := inBounds
  have piece : pieces[i]? = some (transform_at_position input pos) := pieceAt pos more
  rw [List.getElem_map, piece, Option.getD_some, transform_at_position, dite_eq_left more]
  split
  · exact ((List.Sublist.refl [input[i]]).cons ' ').cons '>'
  · exact List.Sublist.refl _

def prefixPieces (previous : Option Char) (input : List Char) : List (List Char) :=
  ((previous :: input.map some).zip input).map fun (p, c) =>
    (if p = none ∨ p = some '\n' then ['>', ' '] else []) ++ [c]

def prefixAfter (previous : Option Char) (input : List Char) : List Char :=
  (prefixPieces previous input).flatten

private theorem prefixAfter_list_spec (input : List Char) :
    prefix_lines input (prefixAfter none input) := by
  refine ⟨prefixPieces none input, ?_, rfl, ?_⟩
  · simp [prefixPieces]
  intro position more
  obtain ⟨pos, valid⟩ := position
  change pos < input.length at more
  cases pos with
  | zero =>
    simp [prefixPieces, transform_at_position, should_insert_prefix, begins_line, has_more_input, more]
    rfl
  | succ pos =>
    by_cases lf : input[pos] = '\n' <;>
      simp [prefixPieces, transform_at_position, should_insert_prefix, begins_line,
        previous_char_newline, has_more_input, more, lf] <;> rfl

theorem prefixAfter_spec (input : String) :
    prefix_lines_strings input (String.ofList (prefixAfter none input.toList)) := by
  unfold prefix_lines_strings
  rw [String.toList_ofList]
  exact prefixAfter_list_spec input.toList

private theorem prefix_lines_unique {input left right : List Char}
    (hLeft : prefix_lines input left) (hRight : prefix_lines input right) : left = right := by
  obtain ⟨leftPieces, leftLength, leftOutput, leftAt⟩ := hLeft
  obtain ⟨rightPieces, rightLength, rightOutput, rightAt⟩ := hRight
  have same : leftPieces = rightPieces := by
    apply List.ext_getElem?
    intro pos
    by_cases inBounds : pos < input.length
    · let position : Position input := ⟨pos, Nat.le_of_lt inBounds⟩
      exact (leftAt position inBounds).trans (rightAt position inBounds).symm
    · have leftOutside : leftPieces.length ≤ pos := leftLength ▸ Nat.le_of_not_gt inBounds
      have rightOutside : rightPieces.length ≤ pos := rightLength ▸ Nat.le_of_not_gt inBounds
      rw [List.getElem?_eq_none leftOutside, List.getElem?_eq_none rightOutside]
  rw [leftOutput, rightOutput, same]

/-- The per-position rules determine the entire output. -/
theorem prefixLines_unique {input left right : String}
    (hLeft : prefix_lines_strings input left) (hRight : prefix_lines_strings input right) :
    left = right :=
  String.toList_injective (prefix_lines_unique hLeft hRight)

theorem exactly_one_prefix_lines_proved : exactly_one_prefix_lines := by
  intro input
  have correct := prefixAfter_list_spec input
  exact ⟨prefixAfter none input, correct, fun _ otherCorrect => prefix_lines_unique otherCorrect correct⟩

end Bereston.Demo.Line_Prefix.Spec
