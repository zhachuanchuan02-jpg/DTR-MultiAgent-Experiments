import Mathlib
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 2000
set_option linter.unusedVariables false
open scoped Real Nat Topology Polynomial BigOperators

section
open Lean Elab Command
/- Restore the initial environment after each declaration. Matchers generated
   from tuple patterns may refer to the containing theorem by its name.
   Keep the same stable name for the tested theorem, with no cross-item imports. -/
elab "#dtr_static " n:ident " in " c:command : command => do
  let saved ← getEnv
  try
    elabCommand c
    let env ← getEnv
    let some (.thmInfo target) := env.find? `DtrGoal | throwError "missing theorem"
    let .forallE _ t rhs _ := target.type | throwError "missing domain"
    unless rhs == t do throwError "domain/codomain mismatch"
    for e in [target.type, target.value, t] do
      if e.hasMVar || e.hasLooseBVars || e.hasFVar || e.hasSorry then
        throwError "not a clean closed target"
    let ax ← liftCoreM (collectAxioms `DtrGoal)
    unless ax.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms {ax}"
    logInfo m!"DTR_STATIC {n.getId} {hash t} {ax}"
  finally
    setEnv saved
end
