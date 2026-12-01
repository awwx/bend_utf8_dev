import Init.Data.String.Lemmas.Intercalate
import derived.Handler
import derived.PositionDecidable
import PrefixModel
import derived.Utf8Check

namespace LinePrefixJS

private def atLineStart (previous : Option Char) : Bool :=
  decide (previous = none ∨ previous = some '\n')

private def lastAfter (previous : Option Char) : List Char → Option Char
  | [] => previous
  | c :: more => lastAfter (some c) more

private def prefixPieces (previous : Option Char) (input : List Char) : List (List Char) :=
  ((previous :: input.map some).zip input).map fun (p, c) =>
    (if p = none ∨ p = some '\n' then ['>', ' '] else []) ++ [c]

private def prefixAfter (previous : Option Char) (input : List Char) : List Char :=
  (prefixPieces previous input).flatten

private theorem prefixAfter_spec (input : String) :
    prefix_lines input (String.ofList (prefixAfter none input.toList)) := by
  unfold prefix_lines
  rw [String.toList_ofList]
  refine ⟨prefixPieces none input.toList, ?_, rfl, ?_⟩
  · simp [prefixPieces, Nat.min_eq_right]
  intro position more
  obtain ⟨pos, valid⟩ := position
  change pos < input.toList.length at more
  cases pos with
  | zero =>
    simp [prefixPieces, transform_at_position, prefix_needed, begins_line, has_more_input, more]
    rfl
  | succ pos =>
    by_cases lf : input.toList[pos] = '\n' <;>
      simp [prefixPieces, transform_at_position, prefix_needed, begins_line,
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

private theorem prefixAfter_cons (p : Option Char) (c : Char) (more : List Char) :
    prefixAfter p (c :: more) =
      (if p = none ∨ p = some '\n' then ['>', ' '] else []) ++ [c] ++
        prefixAfter (some c) more := by
  simp [prefixAfter, prefixPieces, List.append_assoc]

private theorem step_text (out : String) (p : Option Char) (c : Char) :
    ((cond (atLineStart p) (String.append out "> ") out).push c).toList =
      out.toList ++ (if p = none ∨ p = some '\n' then ['>', ' '] else []) ++ [c] := by
  by_cases h : p = none ∨ p = some '\n'
  · simp only [atLineStart, h, decide_true, Bool.cond_true, ↓reduceIte, String.toList_push]
    rw [show String.append out "> " = out ++ "> " from rfl, String.toList_append]
    rfl
  · simp [atLineStart, h, String.toList_push]

private theorem fold_correct (p : Option Char) (out : String) (text : List Char) :
    let result := text.foldl step (atLineStart p, out)
    result.1 = atLineStart (lastAfter p text) ∧
      result.2.toList = out.toList ++ prefixAfter p text := by
  induction text generalizing p out with
  | nil => simp [prefixAfter, prefixPieces, lastAfter]
  | cons c more ih =>
    have next : (c == '\n') = atLineStart (some c) := by
      apply Bool.eq_iff_iff.mpr
      simp [atLineStart]
    simp only [List.foldl_cons, step, next]
    simpa only [lastAfter, prefixAfter_cons, step_text, List.append_assoc] using
      ih (some c) ((cond (atLineStart p) (String.append out "> ") out).push c)

private theorem handle_correct (p : Option Char) (chunk : String) :
    (handle (atLineStart p) chunk).1 = atLineStart (lastAfter p chunk.toList) ∧
      (handle (atLineStart p) chunk).2.toList = prefixAfter p chunk.toList := by
  simpa [handle, String.foldl_eq_foldl_toList] using fold_correct p "" chunk.toList

private theorem prefixAfter_append (p : Option Char) (a b : List Char) :
    prefixAfter p (a ++ b) = prefixAfter p a ++ prefixAfter (lastAfter p a) b := by
  induction a generalizing p with
  | nil => simp [prefixAfter, prefixPieces, lastAfter]
  | cons c more ih =>
    simp [prefixAfter_cons, lastAfter, ih, List.append_assoc]

private theorem submitted_join (text : String) : String.join (submitted text) = text := by
  by_cases empty : text = "" <;> simp [submitted, empty]

private theorem writes_correct_from (p : Option Char) (chunks : List String) :
    (String.join (writes handle (atLineStart p) chunks)).toList =
      prefixAfter p (String.join chunks).toList := by
  induction chunks generalizing p with
  | nil => simp [writes, prefixAfter, prefixPieces]
  | cons chunk more ih =>
    have ⟨state, text⟩ := handle_correct p chunk
    simp only [writes, String.join_append, submitted_join, String.join_cons,
      String.toList_append, prefixAfter_append]
    rw [state, text, ih]

theorem writes_correct (chunks : List String) :
    prefix_lines (String.join chunks) (String.join (writes handle initial chunks)) := by
  have output := writes_correct_from none chunks
  have equal : String.join (writes handle initial chunks) =
      String.ofList (prefixAfter none (String.join chunks).toList) := by
    apply String.toList_injective
    simpa [show initial = atLineStart none from rfl] using output
  rw [equal]
  exact prefixAfter_spec _

private theorem emissions_join (D : Decoder) (state : D.State)
    (buffers : List (List UInt8)) :
    String.join (emissions D state buffers) = decoded.text D (feed D buffers state) := by
  induction buffers generalizing state with
  | nil => simp [emissions, decoded.text, feed]
  | cons buffer more ih =>
    cases h : D.decode_buffer state buffer with
    | mk next text =>
      simp only [emissions, h, String.join_cons, ih, feed, feed.then]
      cases feed D more next
      simp [decoded.text, feed.prepend, String.append_assoc]

private theorem encodes_char (c : Char) : encodes ((encoding c.val).getD []) c.val := by
  refine ⟨(Utf8Pure.is_unicode_scalar_matches_char_proved c.val).2 c.valid, ?_⟩
  have h : c.toNat < 0x200000 := by
    have valid := c.valid
    simp only [UInt32.isValidChar] at valid
    change c.val.toNat < _
    omega
  by_cases one : c.toNat < 0x80
  · simp [encoding, Utf8SpecCheck.one_shape, one]
  by_cases two : c.toNat < 0x800
  · simp [encoding, Utf8SpecCheck.one_shape, one, encoding.two, Utf8SpecCheck.two_shape, two]
  by_cases three : c.toNat < 0x10000
  · simp [encoding, Utf8SpecCheck.one_shape, one, encoding.two, Utf8SpecCheck.two_shape, two,
      encoding.three, Utf8SpecCheck.three_shape, three]
  · simp [encoding, Utf8SpecCheck.one_shape, one, encoding.two, Utf8SpecCheck.two_shape, two,
      encoding.three, Utf8SpecCheck.three_shape, three, encoding.four, Utf8SpecCheck.four_shape, h]

theorem encodeText_valid (text : String) : encodes_text (encodeText text) text.toList := by
  unfold encodeText
  induction text.toList with
  | nil => rfl
  | cons c more ih =>
    exact ⟨_, _, encodes_char c, rfl, ih⟩

private theorem encodeText_chunks (chunks : List String) :
    (chunks.map encodeText).flatten = encodeText (String.join chunks) := by
  induction chunks with
  | nil => rfl
  | cons chunk more ih =>
    simp only [List.map_cons, List.flatten_cons, String.join_cons, encodeText,
      String.toList_append, List.flatMap_append] at ih ⊢
    rw [ih]

/-- At the output close request, the submitted text obeys the whole-text
    rule and the bytes of the submitted writes form its valid UTF-8 encoding. -/
theorem correct_at_close (D : Decoder) (node : node_characterization D)
    (bytes : List UInt8) (buffers : List (List UInt8)) (chunks : List String)
    (partition : buffers.flatten = bytes)
    (delivery : String.join chunks = String.join (emissions D D.start buffers)) :
    ∃ submittedWrites : List String,
      outputTrace handle initial chunks = submittedWrites.map OutputEvent.write ++ [.close] ∧
      (∃ decodedText : String, decodes_string bytes decodedText) ∧
      ∀ decodedText : String, decodes_string bytes decodedText →
        prefix_lines decodedText (String.join submittedWrites) ∧
        (submittedWrites.map encodeText).flatten = encodeText (String.join submittedWrites) ∧
        encodes_text (submittedWrites.map encodeText).flatten (String.join submittedWrites).toList := by
  have decodedByNode : decodes_string bytes (String.join (emissions D D.start buffers)) := by
    rw [emissions_join, ← partition]
    exact node.1 buffers
  refine ⟨writes handle initial chunks, rfl, ⟨_, decodedByNode⟩, ?_⟩
  intro decodedText inputDecodes
  have sameText : String.join (emissions D D.start buffers) = decodedText :=
    String.toList_injective (Utf8Pure.decodes_unique_proved _ _ _ decodedByNode inputDecodes)
  have correct := writes_correct chunks
  rw [delivery, sameText] at correct
  have outputBytes := encodeText_chunks (writes handle initial chunks)
  exact ⟨correct, outputBytes, outputBytes ▸ encodeText_valid _⟩

end LinePrefixJS
