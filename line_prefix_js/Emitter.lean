import Lean

namespace LinePrefixJS
open Lean Elab Command

private def pairType : Expr :=
  mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Bool) (mkConst ``String)

private def isValueType (type : Expr) : Bool :=
  type.isConstOf ``Bool || type.isConstOf ``Char || type.isConstOf ``String || type == pairType

private def isDefinitionType : Expr → Bool
  | .forallE _ domain body .default => isValueType domain && isDefinitionType body
  | type => isValueType type

private def isHandlerType : Expr → Bool
  | .forallE _ state (.forallE _ chunk result .default) .default =>
    state.isConstOf ``Bool && chunk.isConstOf ``String && result == pairType
  | _ => false

private def charEqualityInstance : Expr :=
  mkApp2 (mkConst ``instBEqOfDecidableEq [.zero]) (mkConst ``Char)
    (mkConst ``instDecidableEqChar)

private structure Binding where
  leanName : Name
  jsName : String
  value : String

private structure EmitState where
  active : List Name := []
  bindings : Array Binding := #[]
  usesFold : Bool := false

private abbrev EmitM := StateT EmitState CommandElabM

private def reject (reason : MessageData) : EmitM α := do
  let some name := (← get).active.head? | throwError "{reason}"
  throwError "cannot translate `{name}`: {reason}"

private def jsString (s : String) : String :=
  (Json.str s).compress

mutual

private partial def emitDefinition (name : Name) : EmitM String := do
  let state ← get
  if let some binding := state.bindings.find? (·.leanName == name) then
    return binding.jsName
  if state.active.contains name then
    reject m!"recursive reference to `{name}`"
  unless (← getEnv).isSafeDefinition name do
    reject m!"expected a safe definition, got `{name}`"
  let info ← getConstInfoDefn name
  unless info.levelParams.isEmpty && isDefinitionType info.type do
    reject m!"unsupported type for `{name}`: {info.type}"
  modify fun s => { s with active := name :: s.active }
  let value ← emitExpr [] info.value
  -- Emit dependencies before their callers, including dependencies of constants.
  let jsName := s!"def{(← get).bindings.size}"
  modify fun s => { s with active := state.active, bindings := s.bindings.push ⟨name, jsName, value⟩ }
  return jsName

private partial def emitExpr (locals : List String) (expr : Expr) : EmitM String := do
  match expr with
  | .mdata _ body => emitExpr locals body
  | .bvar index =>
    let some name := locals[index]? | reject "unbound variable"
    return name
  | .lit (.strVal s) => return jsString s
  | .lam _ domain body .default =>
    unless isValueType domain do
      reject m!"unsupported parameter type {domain}"
    let arg := s!"arg{locals.length}"
    return s!"({arg} => {← emitExpr (arg :: locals) body})"
  | _ =>
    let .const name levels := expr.getAppFn | reject m!"unsupported expression {expr}"
    emitApplication locals name levels expr.getAppArgs.toList

private partial def emitApplication (locals : List String) (name : Name) (levels : List Level)
    (args : List Expr) : EmitM String := do
  let emit := emitExpr locals
  let badShape {α : Type} : EmitM α := reject m!"unsupported application of `{name}`"
  match name with
  | ``Bool.true => if args.isEmpty then return "true" else badShape
  | ``Bool.false => if args.isEmpty then return "false" else badShape
  | ``Char.ofNat =>
    let [.lit (.natVal n)] := args | badShape
    unless n ≤ 0x10FFFF && (n < 0xD800 || 0xDFFF < n) do
      reject m!"not a Unicode scalar literal: {n}"
    return jsString (String.singleton (Char.ofNat n))
  | ``Prod.mk =>
    let [a, b, left, right] := args | badShape
    unless a.isConstOf ``Bool && b.isConstOf ``String do badShape
    return s!"[{← emit left}, {← emit right}]"
  | ``Prod.fst | ``Prod.snd =>
    let [a, b, pair] := args | badShape
    unless a.isConstOf ``Bool && b.isConstOf ``String do badShape
    let index := if name == ``Prod.fst then "0" else "1"
    return s!"{← emit pair}[{index}]"
  | ``cond =>
    let [type, test, yes, no] := args | badShape
    unless type.isConstOf ``String do badShape
    return s!"({← emit test} ? {← emit yes} : {← emit no})"
  | ``BEq.beq =>
    let [type, instanceExpr, left, right] := args | badShape
    unless type.isConstOf ``Char && instanceExpr == charEqualityInstance do
      reject m!"unsupported BEq instance {instanceExpr}"
    return s!"({← emit left} === {← emit right})"
  | ``String.append | ``String.push =>
    let [left, right] := args | badShape
    return s!"({← emit left} + {← emit right})"
  | ``String.foldl =>
    let [type, .const step [], initial, chunk] := args | badShape
    unless type == pairType do badShape
    let fn ← emitDefinition step
    modify fun s => { s with usesFold := true }
    return s!"foldScalars({fn}, {← emit initial}, {← emit chunk})"
  | _ =>
    unless levels.isEmpty do
      reject m!"unsupported constant `{name}` with universe arguments"
    let fn ← emitDefinition name
    args.foldlM (fun call arg => return s!"{call}({← emit arg})") fn

end

private def foldSource : String := String.intercalate "\n" [
  "function foldScalars(step, acc, text) {",
  "  for (const scalar of text) {",
  "    acc = step(acc)(scalar);",
  "  }",
  "  return acc;",
  "}",
  ""
]

private def emitModule (initial handle : Name) : EmitM String := do
  unless (← getConstInfo initial).type.isConstOf ``Bool do
    reject m!"expected `{initial}` to have type Bool"
  unless isHandlerType (← getConstInfo handle).type do
    reject m!"expected `{handle}` to have type Bool → String → Bool × String"
  let initialJS ← emitDefinition initial
  let handleJS ← emitDefinition handle
  let state ← get
  let header := ["// Generated from elaborated Lean definitions by #emitJS."]
  let prelude := if state.usesFold then [foldSource] else []
  let definitions := state.bindings.toList.map fun b => s!"const {b.jsName} = {b.value};"
  let exports := s!"export \{ {initialJS} as initial, {handleJS} as handle };"
  return String.intercalate "\n" (header ++ prelude ++ definitions ++ [exports, ""])

/-- Resolve the two Lean entry points and emit a JavaScript module with fixed export names. -/
elab "#emitJS " path:str initial:ident handle:ident : command => do
  let initialName ← liftCoreM <| realizeGlobalConstNoOverload initial
  let handleName ← liftCoreM <| realizeGlobalConstNoOverload handle
  let (source, _) ← (emitModule initialName handleName).run {}
  liftIO <| IO.FS.writeFile path.getString source

end LinePrefixJS
