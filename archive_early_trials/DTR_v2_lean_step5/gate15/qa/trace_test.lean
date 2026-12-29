import Lean
open Lean in
def auditDirect (env : Environment) (goal : Name) (named : Array Name) : Array Name := Id.run do
  let mut checked : NameSet := {}
  let mut queue := #[goal]
  let mut found := #[]
  for _ in [:50000] do
    if queue.isEmpty then return found
    let n := queue.back!
    queue := queue.pop
    if checked.contains n then continue
    checked := checked.insert n
    if named.contains n then
      found := found.push n
    else if (env.getModuleIdxFor? n).isNone then
      if let some decl := env.find? n then
        if let some b := decl.value? (allowOpaque := true) then
          queue := queue ++ b.getUsedConstants
  return #[`AuditOverflow]
namespace TestProbe
theorem DtrLemma31 (p : Prop) (hp : p) : p := hp
theorem DtrGoal (p : Prop) (hp : p) : p := DtrLemma31 p hp
end TestProbe
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TestProbe.DtrGoal".toName #["TestProbe.DtrLemma31".toName]
  logInfo ("CHECKED/sample/:" ++ String.intercalate "," (used.toList.map toString))
