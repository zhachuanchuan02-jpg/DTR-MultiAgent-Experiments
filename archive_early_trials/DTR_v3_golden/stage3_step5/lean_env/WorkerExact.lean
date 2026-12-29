import Lean
open Lean
/- Each request starts with the same imported environment. No request inherits
   a declaration, parser state, message log or namespace from its predecessor.
   The client only supplies a checked header, validated tactic bodies and a
   topologically ordered, closed list of dependency proofs. -/
structure Item where
  name : String
  binders : String
  goal : String
  body : String
  deriving FromJson
structure Job where
  items : Array Item
  mode : String
  extra : String
  deriving FromJson
def baseOptions : Options := ({} : Options)
  |>.setBool `autoImplicit false
  |>.setBool `Elab.async false
  |>.setBool `warningAsError false
  |>.setBool `linter.unusedVariables false
  |>.set `maxHeartbeats 450000
  |>.set `maxRecDepth 2000
def opens : String := "open scoped Real Nat Topology Polynomial BigOperators\n"
def failJson (s : String) : Json :=
  Json.mkObj [("ok",false),("error",toJson (s.take 1200).toString)]
def firstErr (msgs : MessageLog) : IO String := do
  for m in msgs.toList do
    if m.severity == .error then return ← m.toString
  return ""
def axList (e : Environment) (n : Name) : IO (Array Name) := do
  let (ax, _) ← (collectAxioms n : CoreM (Array Name)).toIO
    { fileName := "check", fileMap := default, options := baseOptions } { env := e }
  return ax
-- Drop only the final, identity-check premise. Bound variable indices are
-- those of the domain of the final implication, not those of its codomain.
partial def targetOf (e : Expr) : Expr :=
  match e with
  | .forallE n t b bi =>
    if b == t.liftLooseBVars 0 1 then t else .forallE n t (targetOf b) bi
  | _ => e
-- Traverse compiler-generated declarations local to the proof. Stop at
-- previously submitted named lemmas. Names like DtrLemma22._proof_1
-- are internal proof components, never stand-alone board references.
partial def localUses (env : Environment) (allowed : Array Name)
    (todo : List Name) (seen : NameSet := {}) (hits : NameSet := {}) : NameSet :=
  match todo with
  | [] => hits
  | n :: ns =>
    if seen.contains n then localUses env allowed ns seen hits
    else
      let seen' := seen.insert n
      if allowed.contains n then localUses env allowed ns seen' (hits.insert n)
      else if (env.getModuleIdxFor? n).isSome then localUses env allowed ns seen' hits
      else
        let extra := (((env.find? n).bind fun c => c.value? (allowOpaque := true)).map
                      fun b => b.getUsedConstants.toList).getD []
        localUses env allowed (extra ++ ns) seen' hits
-- Never compare an Expr hash across environments that intern different matchers.
-- The specification and binder checks are identical for both environments.
def checkedType (curr : Environment) (scope : String) (a : Item) : IO (Except String Expr) := do
  let n := a.name.toName
  let header := "theorem " ++ a.name ++ " " ++ a.binders ++ " : "
  -- Independent declaration check, no sorry or additional axiom for static validation.
  let sigCode := scope ++ header ++ "(" ++ a.goal ++ ") → (" ++ a.goal ++ ") := fun x => x\n"
  let (se, sm) ← Elab.process sigCode curr baseOptions
  if sm.hasErrors then return .error ("statement: " ++ (← firstErr sm))
  let some si := se.find? n | return .error "no reference declaration"
  let expected := targetOf si.type
  if expected.hasSorry || expected.hasMVar || expected.hasFVar || expected.hasLooseBVars then
    return .error "unclean specification"
  -- Keep generated pattern matchers from the signature in scope for the independent ∀.
  let spec := if a.binders.isEmpty then a.goal else "∀ " ++ a.binders ++ ", " ++ a.goal
  let (se', sm') ← Elab.process (scope ++ "def DtrCheckSpec : Prop := " ++ spec ++ "\n") se baseOptions
  if sm'.hasErrors then return .error ("forall: " ++ (← firstErr sm'))
  let some (.defnInfo target) := se'.find? `DtrCheckSpec | return .error "no forall specification"
  unless Kernel.isDefEqGuarded se' {} expected target.value do return .error "kernel mismatch"
  return .ok expected

def checkJob (env : Environment) (j : Job) : IO Json := do
  if j.items.isEmpty then return failJson "no statement"
  let scope := opens ++ j.extra ++ "\n"
  let mut curr := env
  let mut reports := #[]
  for a in j.items do
    let n := a.name.toName
    if (curr.find? n).isSome then return failJson "name collision"
    let header := "theorem " ++ a.name ++ " " ++ a.binders ++ " : "
    let expected ← match ← checkedType curr scope a with
      | .ok t => pure t
      | .error m => return failJson m
    if j.mode == "static" then
      return Json.mkObj [("ok",true),("type_hash",toJson (toString (hash expected))),("forallKernel",true)]
    let body := "by\n" ++ a.body ++ "\n"
    -- The complete right-hand side must parse as ONE term before elaboration.
    match Parser.runParserCategory curr `term body with
    | .error m => return failJson ("body: " ++ m)
    | .ok stx => if !stx.isOfKind ``Lean.Parser.Term.byTactic then return failJson "not a by proof"
    let (e, msgs) ← Elab.process (scope ++ header ++ a.goal ++ " := " ++ body) curr baseOptions
    if msgs.hasErrors then return failJson (← firstErr msgs)
    let some ci := e.find? n | return failJson "missing target"
    unless ci.type == expected do return failJson "target type changed"
    let .thmInfo ti := ci | return failJson "not a theorem"
    let v := ti.value
    if v.hasSorry || ci.type.hasSorry || v.hasMVar || v.hasFVar || v.hasLooseBVars then
      return failJson "untrusted placeholder"
    let ax ← axList e n
    unless ax.all (fun x => #[`propext, `Classical.choice, `Quot.sound].contains x) do
      return failJson ("unapproved axioms " ++ toString ax)
    let refs := j.items.map fun t => t.name.toName
    let allowed := refs.filter (fun x => x != n && (curr.find? x).isSome)
    let used := localUses e allowed v.getUsedConstants.toList
    let deps := allowed.filter (fun x => used.contains x)
    let mut fields := [("name", toJson a.name),
      ("type_hash",toJson (toString (hash ci.type))), ("axioms",toJson (ax.map toString)),
      ("deps",toJson (deps.map toString)),("forallKernel",true)]
    if n == `DtrGoal then
      let clean ← match ← checkedType env scope a with
        | .ok t => pure t
        | .error msg => return failJson msg
      fields := ("base_type_hash", toJson (toString (hash clean))) :: fields
    reports := reports.push <| Json.mkObj fields
    curr := e
  return Json.mkObj [("ok",true),("proofs",toJson reports)]
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules ((if args.isEmpty then ["Mathlib"] else args).toArray.map fun a => {module := a.toName}) baseOptions (loadExts := true)
  let input ← IO.getStdin
  let out ← IO.getStdout
  out.putStrLn "DTR_READY"
  out.flush
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    try
      match (Json.parse line >>= fromJson? (α := Job)) with
      | .error _ => out.putStrLn "DTR_RESULT {\"ok\":false,\"error\":\"bad input\"}"
      | .ok j =>
        let r ← checkJob env j
        out.putStrLn ("DTR_RESULT " ++ r.compress)
    catch _ =>
      out.putStrLn "DTR_RESULT {\"ok\":false,\"error\":\"worker exception\"}"
    out.flush
