import Lean
open Lean

/- Clean-room audit. The client supplies a candidate theorem block assembled from
the original response and a separate ∀-specification elaborated as a Prop.
Every item starts again from the imported libraries. -/
structure CaseFile where
  tag : String
  scope : String
  spec : String
  header : String
  code : String
  names : Array String
  deriving FromJson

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

partial def footprint (e : Environment) (candidates : NameSet)
    (todo : List Name) (visited : NameSet := {}) (found : NameSet := {}) : NameSet :=
  match todo with
  | [] => found
  | a :: rest =>
    if visited.contains a then footprint e candidates rest visited found else
    let seen := visited.insert a
    if candidates.contains a then footprint e candidates rest seen (found.insert a)
    else if (e.getModuleIdxFor? a).isSome then footprint e candidates rest seen found
    else
      let more := ((e.find? a).bind fun ci => ci.value? (allowOpaque := true)).map
        (fun val => val.getUsedConstants.toList)
      footprint e candidates (rest ++ more.getD []) seen found


/- Unlike a definition body, an actual theorem signature preserves the inline
numeral-instance proofs. Require literal Expr equality at this level. -/
partial def extractHeader : Expr → Option Expr
  | .forallE n tp body bi => (extractHeader body).map (fun b => .forallE n tp b bi)
  | .app (.app (.const n _) lhs) rhs =>
    if n == `Iff && lhs == rhs then some lhs else none
  | _ => none

def certify (base : Environment) (c : CaseFile) : IO Json := do
  let done ← verifyBlock base (c.scope ++ c.code)
  let spec ← verifyBlock done (c.scope ++ "def DtrAuditSpec : Prop := " ++ c.spec ++ "\n")
  let some (.defnInfo target) := spec.find? `DtrAuditSpec | throw (IO.userError "spec missing")
  let mut seen : NameSet := {}
  let mut proofs : Array Json := #[]
  let mut last : Expr := .bvar 0
  for name in c.names do
    let n := name.toName
    let some (.thmInfo ci) := done.find? n | throw (IO.userError "not a theorem")
    if seen.contains n || (base.find? n).isSome then throw (IO.userError "collision")
    for expr in [ci.type,ci.value] do
      if expr.hasMVar || expr.hasSorry || expr.hasFVar || expr.hasLooseBVars then
        throw (IO.userError "unclean theorem")
    let (ax, _) ← (collectAxioms n : CoreM (Array Name)).toIO
      { fileName := "independent", fileMap := default, options := cfg } { env := done }
    for a in ax do
      unless a == `propext || a == `Classical.choice || a == `Quot.sound do
        throw (IO.userError "nonstandard axiom")
    let hits := footprint done seen ci.value.getUsedConstants.toList
    let dep := c.names.filter (fun s => hits.contains s.toName)
    proofs := proofs.push (Json.mkObj [("name",toJson name),("deps",toJson dep),
      ("axioms",toJson (ax.map toString)),("type_hash",toJson (toString (hash ci.type)))])
    seen := seen.insert n
    last := ci.type
  let checked ← verifyBlock done (c.scope ++ c.header)
  let some (.thmInfo hdr) := checked.find? `DtrAuditHeader | throw (IO.userError "header missing")
  let some raw := extractHeader hdr.type | throw (IO.userError "header extraction failed")
  unless last == raw do throw (IO.userError "exact theorem header mismatch")
  -- Independent test, through Lean's kernel and a separately elaborated ∀.
  -- The extension retains the theorem's generated matcher definitions.
  -- The specification itself contains only the locked proposition and its binders.
  unless Kernel.isDefEqGuarded spec {} last target.value do
    throw (IO.userError "independent forall not kernel definitionally equal")
  let mut fields := [("ok",toJson true),("tag",toJson c.tag),("reports",toJson proofs),("literalHeader",toJson true),("forallKernel",toJson true),("forallRaw",toJson (last == target.value))]
  if c.names.back? == some "DtrGoal" then
    -- An isolated declaration must also use the original target name, because
    -- generated matcher names participate in the locked expression fingerprint.
    let introText := "theorem DtrAuditHeader "
    unless c.header.startsWith introText do throw (IO.userError "invalid base header")
    let header := "theorem DtrGoal " ++ (c.header.drop introText.length).toString
    let clean ← verifyBlock base (c.scope ++ header)
    let some (.thmInfo cleanHdr) := clean.find? `DtrGoal | throw (IO.userError "base header missing")
    let some rawBase := extractHeader cleanHdr.type | throw (IO.userError "base extraction failed")
    let cleanSpec ← verifyBlock clean (c.scope ++ "def DtrAuditBase : Prop := " ++ c.spec ++ "\n")
    let some (.defnInfo ref) := cleanSpec.find? `DtrAuditBase | throw (IO.userError "base spec missing")
    if rawBase.hasSorry || rawBase.hasMVar || rawBase.hasFVar || rawBase.hasLooseBVars then
      throw (IO.userError "unclean base header")
    unless Kernel.isDefEqGuarded cleanSpec {} rawBase ref.value do
      throw (IO.userError "base type mismatch")
    fields := ("base_type_hash", toJson (toString (hash rawBase))) :: fields
  return Json.mkObj fields

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{module := `Mathlib}] cfg (loadExts := true)
  let stream ← IO.getStdin
  let out ← IO.getStdout
  out.putStrLn "DTR_READY"
  out.flush
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    match Json.parse line >>= (fromJson? (α := CaseFile)) with
    | .error e => throw <| IO.userError e
    | .ok c =>
      try out.putStrLn ("DTR_RESULT " ++ (← certify env c).compress)
      catch ex => out.putStrLn ("DTR_RESULT " ++ (Json.mkObj [("tag",toJson c.tag),("ok",false),("reason",toJson ex.toString)]).compress)
      out.flush
