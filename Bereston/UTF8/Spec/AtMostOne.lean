module

public import Mathlib.Data.Set.Subsingleton

@[expose] public section

namespace Bereston.UTF8.Spec

/-- {lit}`∃≤1 x : T, p` means that at most one value of type {lit}`T`
satisfies {lit}`p`. The form {lit}`∃≤1 (x, y) : A × B, p` names the
components of the pair and says that at most one pair satisfies {lit}`p`. -/

scoped syntax "∃≤1 " ident (" : " term)? ", " term : term
scoped syntax "∃≤1 " "(" ident ", " ident ")" " : " term ", " term : term

macro_rules
  | `(∃≤1 $x:ident : $type, $p) =>
    `(Set.Subsingleton (Set.ofPred (fun ($x : $type) => $p)))
  | `(∃≤1 $x:ident, $p) =>
    `(Set.Subsingleton (Set.ofPred (fun $x => $p)))
  | `(∃≤1 ($x:ident, $y:ident) : $type, $p) =>
    `(Set.Subsingleton (Set.ofPred ((fun ($x, $y) => $p) : $type → Prop)))

end Bereston.UTF8.Spec
