import Lean
open Lean Meta

def dump (path : String) : MetaM Unit := do
  let env ← getEnv
  let mut wanted : Std.HashSet String := {}
  for line in (← IO.FS.lines path) do
    wanted := wanted.insert line
  for (n, ci) in env.constants do
    let .thmInfo th := ci | continue
    let .str _ tail := n | continue
    unless wanted.contains tail do continue
    let some i := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[i.toNat]!
    unless wanted.contains mod.toString do continue
    if isPrivateName n then continue
    let t := th.type.instantiateLevelParams th.levelParams (th.levelParams.map fun _ => Level.zero)
    try
      let s ← ppExpr t
      IO.println (Json.mkObj [("name",toJson n.toString), ("module",toJson mod.toString), ("type",toJson s.pretty)]).compress
    catch _ => pure ()

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{module := `Mathlib}] {} (leakEnv := true) (loadExts := true)
  let _ ← ((dump args.head!).run').toIO
    {fileName := "catalog", fileMap := default, options := ({} : Options).set `maxHeartbeats (0 : Nat)} {env := env}
