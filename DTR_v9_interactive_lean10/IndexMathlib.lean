import Lean
open Lean Meta

def dumpTypes : MetaM Unit := do
  let env ← getEnv
  let out ← IO.getStdout
  for (n, ci) in env.constants do
    if n.isInternal || n.isAnonymous || n.hasMacroScopes then continue
    let some idx := env.getModuleIdxFor? n | continue
    unless (`Mathlib).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    let kind ← match ci with
      | .thmInfo _ => pure "theorem"
      | .defnInfo d => pure (if d.hints matches .abbrev then "abbrev" else "def")
      | .inductInfo _ => if isStructure env n then pure "structure" else continue
      | _ => continue
    try
      let ty := (← ppExpr ci.type).pretty 10000
      out.putStrLn (toJson #[n.toString, kind, ty, toString (hash ci.type)]).compress
    catch _ => continue

unsafe def main (_args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let opts := ({} : Options).set `maxHeartbeats (0 : Nat)
  let env ← importModules #[{module := `Mathlib}] opts (leakEnv := true) (loadExts := true)
  let _ ← dumpTypes.toIO { fileName := "index", fileMap := default, options := opts } { env := env }
