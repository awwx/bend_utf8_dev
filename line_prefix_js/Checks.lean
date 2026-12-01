import Emitter
import derived.Proof

open Lean LinePrefixJS

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for theoremName in [``prefixLines_exists_unique_proved, ``writes_correct, ``correct_at_close] do
    for axiomName in ← collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "`{theoremName}` depends on unexpected axiom `{axiomName}`"

#print axioms LinePrefixJS.correct_at_close

def usesList (state : Bool) (chunk : String) : Bool × String :=
  (state, String.ofList chunk.toList.reverse)

/-- error: cannot translate `usesList`: unsupported type for `String.ofList`: List Char → String -/
#guard_msgs in
#emitJS "unsupported.mjs" LinePrefixJS.initial usesList

@[instance_reducible] def alwaysEqual : BEq Char := ⟨fun _ _ => true⟩

def customEquality (_ : Bool) (chunk : String) : Bool × String :=
  (@BEq.beq Char alwaysEqual 'a' 'b', chunk)

/-- error: cannot translate `customEquality`: unsupported BEq instance alwaysEqual -/
#guard_msgs in
#emitJS "unsupported.mjs" LinePrefixJS.initial customEquality
