import Emitter
import derived.Proof

open Lean LinePrefixJS LinePrefixJS.NodeModel

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for theoremName in [``prefixLines_exists_unique_proved, ``correct_at_close,
      ``correct_at_exit, ``can_finish] do
    for axiomName in ← collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "`{theoremName}` depends on unexpected axiom `{axiomName}`"

#print axioms LinePrefixJS.correct_at_close

def usesList : Action Bool Unit :=
  write (String.ofList ("abc".toList.reverse))

/-- error: cannot translate `usesList`: unsupported type for `String.ofList`: List Char → String -/
#guard_msgs in
#emitJS "unsupported.mjs" usesList

@[instance_reducible] def alwaysEqual : BEq Char := ⟨fun _ _ => true⟩

def customEquality : Action Bool Unit :=
  write (cond (@BEq.beq Char alwaysEqual 'a' 'b') "yes" "no")

/-- error: cannot translate `customEquality`: unsupported BEq instance alwaysEqual -/
#guard_msgs in
#emitJS "unsupported.mjs" customEquality
