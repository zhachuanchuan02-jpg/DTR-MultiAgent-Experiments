import Lean
open Lean

/- Checked input comes only from scripts/verify.py. The main process imports Mathlib once.
   Elaboration of every job and every attempt starts again at baseEnv. -/
structure Job where
  op : String
  binders : String
  goal : String
  opens : String := ""
  proof : String := ""
  deriving FromJson
def opts : Options := ({} : Options)
  |>.setBool `autoImplicit false |>.setBool `Elab.async false
  |>.setBool `warningAsError false |>.setBool `linter.unusedVariables false
  |>.set `maxHeartbeats 450000 |>.set `maxRecDepth 2000
def standard : Array Name := #[`propext,`Classical.choice,`Quot.sound]
def tactics : Array String := #["simp","omega","linarith","ring","norm_num","nlinarith","positivity","rfl"]
def failRes (kind text : String) : Json :=
  Json.mkObj [("ok",false),("kind",kind),("error",toJson (text.take 600).toString)]
def axOf (e : Environment) (n : Name) : IO (Array Name) := do
  let (ax, _) ← (collectAxioms n : CoreM (Array Name)).toIO
    { fileName := "check", fileMap := default, options := opts } { env := e }
  return ax
def diagnostic (m : MessageLog) (stage : String) : IO Json := do
  let mut first := ""
  for err in m.toList do
    if err.severity == .error then
      let msg ← err.toString
      if first.isEmpty then first := msg
      if ["heartbeat", "timeout", "timed out", "maximum recursion", "deep recursion",
          "interrupted", "stack overflow", "out of memory", "internal exception",
          "kernel exception", "maximum number of heartbeats"].any (msg.toLower.contains ·) then
        return failRes "limit" msg
  return failRes stage first
-- Recover P from a checked theorem with type ∀ binders, P → P.
partial def unwrap (e : Expr) : Option Expr :=
  match e with
  | .forallE n t b bi =>
    if b == t.liftLooseBVars 0 1 then some t else
      (unwrap b).map (fun x => Expr.forallE n t x bi)
  | _ => none
def closedExpr (e : Expr) : Bool :=
  !(e.hasSorry || e.hasMVar || e.hasLooseBVars || e.hasFVar)
partial def eraseNames (e : Expr) (digits : Bool) : Expr :=
  match e with
  | .forallE _ t b _ => .forallE .anonymous (eraseNames t digits) (eraseNames b digits) .default
  | .lam _ t b _ => .lam .anonymous (eraseNames t digits) (eraseNames b digits) .default
  | .letE _ t v b nd => .letE .anonymous (eraseNames t digits) (eraseNames v digits) (eraseNames b digits) nd
  | .app f x => .app (eraseNames f digits) (eraseNames x digits)
  | .lit (.natVal _) => if digits then .lit (.natVal 0) else e
  | .mdata _ b => eraseNames b digits
  | .proj s i t => .proj s i (eraseNames t digits)
  | _ => e
def ident (t : Expr) : List (String × Json) :=
  [("type_hash", toJson (toString (hash t))),
   ("type_alpha", toJson (toString (hash (eraseNames t false)))),
   ("type_shape", toJson (toString (hash (eraseNames t true))))]
def attempt (env : Environment) (prefixCode rhs : String) (t : Expr) : IO Json := do
  let (e,m) ← Elab.process (prefixCode ++ " := " ++ rhs ++ "\n") env opts
  if m.hasErrors then return ← diagnostic m "fail"
  let some (.thmInfo ti) := e.find? `DtrGoal | return failRes "invalid" "not theorem"
  unless ti.type == t && closedExpr ti.type && closedExpr ti.value do
    return failRes "invalid" "type mismatch or placeholder"
  let ax ← axOf e `DtrGoal
  unless ax.all (standard.contains ·) do
    return failRes "invalid" ("unapproved axioms " ++ toString ax)
  return Json.mkObj [("ok",true),("kind","pass"),("axioms",toJson (ax.map toString))]
def checkJob (env : Environment) (j : Job) : IO Json := do
  let op := "open scoped Real Nat Topology Polynomial BigOperators\n" ++ j.opens ++ "\n"
  let head := op ++ "theorem DtrGoal " ++ j.binders ++ " : "
  let goal := "(" ++ j.goal ++ ")"
  let (es,ms) ← Elab.process (head ++ goal ++ " → " ++ goal ++ " := fun h => h\n") env opts
  if ms.hasErrors then return ← diagnostic ms "statement"
  let some (.thmInfo si) := es.find? `DtrGoal | return failRes "invalid" "missing identity"
  let some t := unwrap si.type | return failRes "invalid" "identity shape"
  unless closedExpr t && closedExpr si.value do return failRes "invalid" "open term"
  let sax ← axOf es `DtrGoal
  unless sax.all (standard.contains ·) do return failRes "invalid" "statement axiom"
  let base := [("ok",Json.bool true),("statement_axioms",toJson (sax.map toString))] ++ ident t
  if j.op == "type" then return Json.mkObj base
  if j.op == "proof" then
    match Parser.runParserCategory env `term j.proof with
    | .error m => return failRes "parse" m
    | .ok stx => if !stx.isOfKind ``Lean.Parser.Term.byTactic then return failRes "parse" "expected one by proof"
    let ans ← attempt env (head ++ goal) j.proof t
    return Json.mkObj (base ++ [("result",ans)])
  unless j.op == "screen" do return failRes "invalid" "unknown job"
  let mut tests := []
  for tactic in tactics do
    let r ← attempt env (head ++ goal) ("by\n  " ++ tactic) t
    tests := (tactic,r) :: tests
    if (r.getObjVal? "kind").toOption != some (toJson "fail") then break
  return Json.mkObj (base ++ [("tests",Json.mkObj tests)])
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let baseEnv ← importModules #[{module := `Mathlib}] opts (loadExts := true)
  let inp ← IO.getStdin
  let out ← IO.getStdout
  out.putStrLn "DTR_READY"
  out.flush
  repeat
    let s ← inp.getLine
    if s.isEmpty then break
    try
      match (Json.parse s >>= fromJson? (α := Job)) with
      | .error _ => out.putStrLn "DTR_RESULT {\"ok\":false,\"kind\":\"input\"}"
      | .ok j =>
        let r ← checkJob baseEnv j
        out.putStrLn ("DTR_RESULT " ++ r.compress)
    catch _ =>
      out.putStrLn "DTR_RESULT {\"ok\":false,\"kind\":\"exception\"}"
    out.flush
