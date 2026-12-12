import VersoLiterateCode

open Lean Verso Verso.Code Verso.Doc Verso.Doc.Html Verso.Output Verso.Output.Html
open VersoLiterate VersoLiterateCode

namespace Bereston.UTF8.Spec.DocFragments

private def isModuleDoc : Code → Bool
  | .modDoc _ | .markdownModDoc _ => true
  | _ => false

private def isDeclarationDoc : Code → Bool
  | .verso .. | .markdown .. => true
  | _ => false

private def keepDocstring (config : ResolvedConfig) : Code → Bool
  | .verso _ (some decl) _ | .markdown _ (some decl) _ =>
    if config.showDocstrings then !config.hideDocstringsFor.contains decl
    else config.showDocstringsFor.contains decl
  | _ => true

private def isImport (item : ModuleItem') : Bool :=
  item.kind == ``Lean.Parser.Module.header

private def codeBox (html : Html) : Html :=
  if html == .empty then .empty else {{<div class="code-box">{{html}}</div>}}

private def renderCommand (config : ResolvedConfig) (index : Nat) (item : ModuleItem') :
    HtmlT Literate IO Html := do
  let (code, _, _) ← renderCode index item
  let ctx ← read
  let highlightCtx : HighlightHtmlM.Context Literate := { ctx with options := ctx.codeOptions }
  let output ← (extractItemOutput item config.showOutput).mapM fun msg =>
    msg.blockHtml (g := Literate) (summarize := false) |>.run highlightCtx
  return code ++ Html.seq output

-- Match the literate page's center column, using the public item renderers.
private def renderBody (mod : LitMod) (config : ResolvedConfig) : HtmlT Literate IO Html := do
  let mut imports := Html.empty
  let mut body := Html.empty
  let mut pendingCode := Html.empty
  let mut usedIds := (← read).traverseState.usedHtmlIds
  for (item, index) in mod.contents.zipIdx do
    if isImport item then
      if config.showImports then
        let (html, _, _) ← renderCode index item
        imports := imports ++ html
    else if !matchesAnyCommandPattern item config.hideCommands then
      let item := { item with code := item.code.filter (keepDocstring config) }
      if item.code.any isModuleDoc then
        let (prose, _, ids) ← renderCode index item (usedHtmlIds := usedIds)
        usedIds := ids
        body := body ++ codeBox pendingCode ++ prose
        pendingCode := .empty
      else if config.docstringsAsText && item.code.any isDeclarationDoc then
        let docItem := { item with code := item.code.filter isDeclarationDoc }
        let (prose, _, _) ← renderCode index docItem (docstringsAsText := true)
        let command := (item.code.filter (!isDeclarationDoc ·)).toList.dropWhile fun
          | .highlighted hl => newlinesOnly hl
          | _ => false
        let code ← renderCommand config index { item with code := command.toArray }
        body := body ++ codeBox pendingCode ++ prose ++ codeBox code
        pendingCode := .empty
      else
        pendingCode := pendingCode ++ (← renderCommand config index item)
  let importsHtml := if imports == .empty then .empty else {{
    <details class="imports-list">
      <summary>"Imports"</summary>
      <div class="imports-code">{{imports}}</div>
    </details>
  }}
  return importsHtml ++ body ++ codeBox pendingCode

-- Links are relative to the page wrapping the fragment, with the landing module at the root.
private def route (config : LiterateConfig) (name : Name) : String :=
  if config.landingPage == some name then "" else (moduleContext name config).href

private def fragmentLinks (config : LiterateConfig) (state : Literate.TraverseState)
    (current : Name) : LinkTargets Literate.TraverseContext where
  const name _ := match state.constLink name with
    | some link => #[.mk "def" s!"Definition of `{name}`" (href link)]
    | none => #[]
  moduleName name _ := match state.moduleLink name with
    | some link => #[.mk "mod" s!"Module `{name}`" (href link)]
    | none => #[]
where
  href (link : Verso.Multi.Link) : String := Id.run do
    let target := (String.intercalate "." link.path.toList).toName
    if current == target then return s!"#{link.htmlId}"
    let fromRoot := if config.landingPage == some current then "" else
      (moduleContext current config).siteRoot
    return s!"{fromRoot}{route config target}#{link.htmlId}"

private def writeFragment (output : System.FilePath) (config : LiterateConfig)
    (state : Literate.TraverseState) (mod : LitMod) : IO Unit := do
  let ctx : HtmlT.Context Literate := {
    options := {}
    traverseContext := { currentModule := mod.name }
    traverseState := state
    definitionIds := state.definitionIds
    linkTargets := fragmentLinks config state mod.name
    codeOptions := {}
  }
  let (body, _) ← renderBody mod (config.resolveForModule mod.name) |>.run ctx |>.run {}
  let attrs := (state.moduleIds.find? mod.name).map ("id", ·) |>.toArray
  let fragment := {{<section class="code-content" {{attrs}}>{{body}}</section>}}
  let dir := output / route config mod.name
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "content.html") (fragment.asString ++ "\n")

def run (paths : List String) : IO Unit := do
  let config ← loadLiterateConfig "literate.toml"
  let modules ← paths.mapM fun path => VersoLiterate.load ⟨path⟩
  let (tree, state) ← traverse (modules.foldl (fun dir mod => dir.insert mod) ({} : Dir))
  let output := (← IO.currentDir) / ".lake" / "build" / "literate-fragments"
  for mod in modules do
    let some mod := (tree.get? mod.name).bind (·.mod)
      | throw <| IO.userError s!"Missing module after traversal: {mod.name}"
    writeFragment output config state mod
  IO.println output

end Bereston.UTF8.Spec.DocFragments

def main (paths : List String) : IO Unit := Bereston.UTF8.Spec.DocFragments.run paths
