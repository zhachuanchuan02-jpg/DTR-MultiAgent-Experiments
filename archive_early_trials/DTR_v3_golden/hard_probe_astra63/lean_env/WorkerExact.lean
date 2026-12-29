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
def checkJob (env : Environment) (j : Job) : IO Json := do
  if j.items.isEmpty then return failJson "no statement"
  let scope := opens ++ j.extra ++ "\n"
  let mut curr := env
  let mut reports := #[]
  for a in j.items do
    let n := a.name.toName
    if (curr.find? n).isSome then return failJson "name collision"
    let header := "theorem " ++ a.name ++ " " ++ a.binders ++ " : "
    -- Independent declaration check, no sorry or additional axiom for static validation.
    let sigCode := scope ++ header ++ "(" ++ a.goal ++ ") → (" ++ a.goal ++ ") := fun x => x\n"
    let (se, sm) ← Elab.process sigCode curr baseOptions
    if sm.hasErrors then return failJson ("statement: " ++ (← firstErr sm))
    let some si := se.find? n | return failJson "no reference declaration"
    let expected := targetOf si.type
    if j.mode == "static" then
      return Json.mkObj [("ok",true),("type_hash",toJson (toString (hash expected)))]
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
    if v.hasSorry || ci.type.hasSorry || v.hasMVar || v.hasLooseBVars then
      return failJson "untrusted placeholder"
    let ax ← axList e n
    unless ax.all (fun x => #[`propext, `Classical.choice, `Quot.sound].contains x) do
      return failJson ("unapproved axioms " ++ toString ax)
    let refs := j.items.map fun t => t.name.toName
    let allowed := refs.filter (fun x => x != n && (curr.find? x).isSome)
    let used := localUses e allowed v.getUsedConstants.toList
    let deps := allowed.filter (fun x => used.contains x)
    reports := reports.push <| Json.mkObj [("name", toJson a.name),
      ("type_hash",toJson (toString (hash ci.type))), ("axioms",toJson (ax.map toString)),
      ("deps",toJson (deps.map toString))]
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
