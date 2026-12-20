import Lean
open Lean
def cfg : Options := ({} : Options)
    |>.setBool `autoImplicit false
    |>.setBool `Elab.async false
    |>.setBool `linter.unusedVariables false
    |>.set `maxHeartbeats 450000
    |>.set `maxRecDepth 2000

def verifyBlock (base : Environment) (src : String) : IO Environment := do
  let (e, ms) ← Elab.process src base cfg
  if ms.hasErrors then
    for m in ms.toList do
      if m.severity == .error then
        throw <| IO.userError ((← m.toString).take 500).toString
    throw <| IO.userError "anonymous error"
  return e

partial def extractHeader : Expr → Option Expr
  | .forallE n tp body bi => (extractHeader body).map (fun b => .forallE n tp b bi)
  | .app (.app (.const n _) lhs) rhs =>
    if n == `Iff && lhs == rhs then some lhs else none
  | _ => none

structure KnowledgeInput where
  tag : String
  scope : String
  binders : String
  goals : Array String
  deriving FromJson

partial def symmetricVariant : Expr → Expr
  | .forallE n t b bi => .forallE n t (symmetricVariant b) bi
  | e@(.app (.app f a) b) =>
    if e.getAppFn.isConst && [`Eq, `Iff, `And, `Or].contains e.getAppFn.constName! then .app (.app f b) a else e
  | other => other

def groupGoals (base : Environment) (c : KnowledgeInput) : IO Json := do
  let mut code := c.scope
  let mut ns : Array Name := #[]
  for i in [0:c.goals.size] do
    let name := "SemanticHeader" ++ toString i
    let q := "(" ++ c.goals[i]! ++ ")"
    code := code ++ "theorem " ++ name ++ " " ++ c.binders ++ " : " ++ q ++ " ↔ " ++ q ++ " := Iff.rfl\n"
    ns := ns.push name.toName
  let checked ← verifyBlock base code
  let mut ids : Array Nat := #[]
  let mut forms : Array Expr := #[]
  let mut hashes : Array String := #[]
  for n in ns do
    let some (.thmInfo thm) := checked.find? n | throw (IO.userError "lost statement")
    let some tp := extractHeader thm.type | throw (IO.userError "cannot extract header")
    let sym := symmetricVariant tp
    let mut first := forms.size
    for i in [0:forms.size] do
      if Kernel.isDefEqGuarded checked {} tp forms[i]! ||
          (sym != tp && Kernel.isDefEqGuarded checked {} sym forms[i]!) then
        first := i
        break
    if first == forms.size then forms := forms.push tp
    ids := ids.push first
    hashes := hashes.push (toString (hash tp))
  return Json.mkObj [("ok",true),("tag",toJson c.tag),("groups",toJson ids),("hashes",toJson hashes)]
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{module := `Mathlib}] cfg (loadExts := true)
  let stream ← IO.getStdin
  let out ← IO.getStdout
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    match Json.parse line >>= (fromJson? (α := KnowledgeInput)) with
    | .error e => throw <| IO.userError e
    | .ok c =>
      try out.putStrLn (← groupGoals env c).compress
      catch ex => out.putStrLn (Json.mkObj [("tag",toJson c.tag),("ok",false),("reason",toJson ex.toString)]).compress
      out.flush
