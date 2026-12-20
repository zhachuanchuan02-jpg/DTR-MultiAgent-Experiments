import Mathlib
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedVariables false
set_option maxHeartbeats 450000
set_option maxRecDepth 2000
open scoped Real Nat Topology Polynomial BigOperators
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

namespace S2Run_M044_roff2_5_1_lemma
theorem DtrLemma51 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 = 1 / 2 → Real.cos (2 * x) = 0 := by
  intro x h
  rw [Real.cos_two_mul]
  nlinarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 = 1 / 2 → Real.cos (2 * x) = 0) := @DtrLemma51 S h₀
#print axioms DtrLemma51
end S2Run_M044_roff2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_roff2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_roff2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_roff2_6_1_lemma
theorem DtrLemma61 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 = 3 / 4 → Real.cos (2 * x) = 1 / 2 := by
  intro x h
  rw [Real.cos_two_mul]
  nlinarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 = 3 / 4 → Real.cos (2 * x) = 1 / 2) := @DtrLemma61 S h₀
#print axioms DtrLemma61
end S2Run_M044_roff2_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_roff2_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_roff2_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_roff2_6_2_lemma
theorem DtrLemma62 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 0 → Real.cos x ^ 2 = 1 / 2 := by
  intro x h
  rw [Real.cos_two_mul x] at h
  nlinarith [sq_nonneg (Real.cos x)]
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos (2 * x) = 0 → Real.cos x ^ 2 = 1 / 2) := @DtrLemma62 S h₀
#print axioms DtrLemma62
end S2Run_M044_roff2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_roff2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_roff2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_roff2_6_4_lemma
theorem DtrLemma21 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  intro x
  rw [Real.cos_two_mul, Real.cos_three_mul]
  constructor <;> intro h <;> nlinarith [h]
theorem DtrLemma64 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  exact (@DtrLemma21 S h₀)
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0) := @DtrLemma64 S h₀
#print axioms DtrLemma64
end S2Run_M044_roff2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_roff2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M044_roff2_6_4_lemma.DtrLemma21".toName]
  logInfo ("S2PASS/M044_roff2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_roff4_4_3_lemma
theorem DtrLemma43 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 = 1 / 2 ↔ Real.cos (2 * x) = 0 := by
  intro x
  rw [Real.cos_two_mul]
  constructor <;> intro h <;> nlinarith [sq_nonneg (Real.cos x)]
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 = 1 / 2 ↔ Real.cos (2 * x) = 0) := @DtrLemma43 S h₀
#print axioms DtrLemma43
end S2Run_M044_roff4_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_roff4_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_roff4_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_roff4_4_4_lemma
theorem DtrLemma44 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x = 0 ↔ ∃ m : ℤ, x = π / 2 + m * π := by
  intro x
  rw [Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    ring
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast
    ring
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x = 0 ↔ ∃ m : ℤ, x = π / 2 + m * π) := @DtrLemma44 S h₀
#print axioms DtrLemma44
end S2Run_M044_roff4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_roff4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_roff4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_roff4_5_3_lemma
theorem DtrLemma21 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  intro x
  rw [Real.cos_two_mul, Real.cos_three_mul]
  constructor <;> intro h <;> nlinarith [h]
theorem DtrLemma53 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  exact (@DtrLemma21 S h₀)
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0) := @DtrLemma53 S h₀
#print axioms DtrLemma53
end S2Run_M044_roff4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_roff4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M044_roff4_5_3_lemma.DtrLemma21".toName]
  logInfo ("S2PASS/M044_roff4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_roff4_6_3_lemma
theorem DtrLemma63 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 = 0 → Real.cos x = 0 := by
  intro x h
  nlinarith [sq_nonneg (Real.cos x)]
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 = 0 → Real.cos x = 0) := @DtrLemma63 S h₀
#print axioms DtrLemma63
end S2Run_M044_roff4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_roff4_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_roff4_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_roff4_6_4_lemma
theorem DtrLemma64 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 1 / 2 → Real.cos x ^ 2 = 3 / 4 := by
  intro x h
  rw [Real.cos_two_mul] at h
  nlinarith [sq_nonneg (Real.cos x)]
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos (2 * x) = 1 / 2 → Real.cos x ^ 2 = 3 / 4) := @DtrLemma64 S h₀
#print axioms DtrLemma64
end S2Run_M044_roff4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_roff4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_roff4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron2_4_1_lemma
theorem DtrLemma21 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  intro x
  rw [Real.cos_two_mul, Real.cos_three_mul]
  constructor <;> intro h <;> nlinarith [h]
theorem DtrLemma41 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 → 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  intro x hx
  exact ((@DtrLemma21 S h₀) x).mp hx
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 → 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0) := @DtrLemma41 S h₀
#print axioms DtrLemma41
end S2Run_M044_ron2_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron2_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M044_ron2_4_1_lemma.DtrLemma21".toName]
  logInfo ("S2PASS/M044_ron2_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron2_4_2_lemma
theorem DtrLemma42 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 0 → Real.cos x ^ 2 = 1 / 2 := by
  intro x h
  have h2 := Real.cos_two_mul x
  nlinarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos (2 * x) = 0 → Real.cos x ^ 2 = 1 / 2) := @DtrLemma42 S h₀
#print axioms DtrLemma42
end S2Run_M044_ron2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_ron2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron2_6_2_lemma
theorem DtrLemma62 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 0 → Real.cos x ^ 2 = 1 / 2 := by
  intro x h
  rw [Real.cos_two_mul] at h
  nlinarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos (2 * x) = 0 → Real.cos x ^ 2 = 1 / 2) := @DtrLemma62 S h₀
#print axioms DtrLemma62
end S2Run_M044_ron2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_ron2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron4_4_1_lemma
theorem DtrLemma41 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x = 0 ↔ ∃ m : ℤ, x = π / 2 + m * π := by
  intro x
  rw [Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    ring
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    ring
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x = 0 ↔ ∃ m : ℤ, x = π / 2 + m * π) := @DtrLemma41 S h₀
#print axioms DtrLemma41
end S2Run_M044_ron4_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron4_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_ron4_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron4_4_2_lemma
theorem DtrLemma21 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  intro x
  rw [Real.cos_two_mul, Real.cos_three_mul]
  constructor <;> intro h <;> nlinarith [h]
theorem DtrLemma42 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  exact (@DtrLemma21 S h₀)
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0) := @DtrLemma42 S h₀
#print axioms DtrLemma42
end S2Run_M044_ron4_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron4_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M044_ron4_4_2_lemma.DtrLemma21".toName]
  logInfo ("S2PASS/M044_ron4_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron4_4_3_lemma
theorem DtrLemma43 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := by
  intro x
  exact Real.cos_two_mul x
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1) := @DtrLemma43 S h₀
#print axioms DtrLemma43
end S2Run_M044_ron4_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron4_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_ron4_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron4_4_4_lemma
theorem DtrLemma44 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := by
  intro x
  exact Real.cos_two_mul x
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1) := @DtrLemma44 S h₀
#print axioms DtrLemma44
end S2Run_M044_ron4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_ron4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron4_5_1_lemma
theorem DtrLemma43 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := by
  intro x
  exact Real.cos_two_mul x
theorem DtrLemma51 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 = 3 / 4 → Real.cos (2 * x) = 1 / 2 := by
  intro x h
  rw [(@DtrLemma43 S h₀)]
  nlinarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 = 3 / 4 → Real.cos (2 * x) = 1 / 2) := @DtrLemma51 S h₀
#print axioms DtrLemma51
end S2Run_M044_ron4_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron4_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M044_ron4_5_1_lemma.DtrLemma43".toName]
  logInfo ("S2PASS/M044_ron4_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron4_5_3_lemma
theorem DtrLemma53 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 = 0 → Real.cos x = 0 := by
  intro x h
  nlinarith [sq_nonneg (Real.cos x)]
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 = 0 → Real.cos x = 0) := @DtrLemma53 S h₀
#print axioms DtrLemma53
end S2Run_M044_ron4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_ron4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron4_5_4_lemma
theorem DtrLemma54 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := by
  intro x
  exact Real.cos_two_mul x
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1) := @DtrLemma54 S h₀
#print axioms DtrLemma54
end S2Run_M044_ron4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_ron4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron4_6_1_lemma
theorem DtrLemma61 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 = 0 → Real.cos x = 0 := by
  intro x h
  exact sq_eq_zero_iff.mp h
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 = 0 → Real.cos x = 0) := @DtrLemma61 S h₀
#print axioms DtrLemma61
end S2Run_M044_ron4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_ron4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron4_6_2_lemma
theorem DtrLemma62 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 = 0 → Real.cos x = 0 := by
  intro x h
  exact sq_eq_zero_iff.mp h
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 = 0 → Real.cos x = 0) := @DtrLemma62 S h₀
#print axioms DtrLemma62
end S2Run_M044_ron4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_ron4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron4_6_3_lemma
theorem DtrLemma63 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 = 0 → Real.cos x = 0 := by
  intro x h
  nlinarith [sq_nonneg (Real.cos x)]
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 = 0 → Real.cos x = 0) := @DtrLemma63 S h₀
#print axioms DtrLemma63
end S2Run_M044_ron4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron4_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_ron4_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron4_6_4_lemma
theorem DtrLemma54 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := by
  intro x
  exact Real.cos_two_mul x
theorem DtrLemma64 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := by
  exact (@DtrLemma54 S h₀)
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1) := @DtrLemma64 S h₀
#print axioms DtrLemma64
end S2Run_M044_ron4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M044_ron4_6_4_lemma.DtrLemma54".toName]
  logInfo ("S2PASS/M044_ron4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_roff0_4_4_lemma
theorem DtrLemma21 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  intro x
  rw [Real.cos_two_mul, Real.cos_three_mul]
  constructor <;> intro h <;> nlinarith [h]
theorem DtrLemma44 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  exact (@DtrLemma21 S h₀)
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0) := @DtrLemma44 S h₀
#print axioms DtrLemma44
end S2Run_M044_roff0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_roff0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M044_roff0_4_4_lemma.DtrLemma21".toName]
  logInfo ("S2PASS/M044_roff0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_roff0_5_2_lemma
theorem DtrLemma21 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  intro x
  rw [Real.cos_two_mul, Real.cos_three_mul]
  constructor <;> intro h <;> nlinarith [h]
theorem DtrLemma52 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x = 0 → Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 := by
  intro x h
  apply ((@DtrLemma21 S h₀) x).mpr
  have hz : Real.cos x ^ 2 = 0 := by nlinarith [h]
  rw [hz]
  ring
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x = 0 → Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1) := @DtrLemma52 S h₀
#print axioms DtrLemma52
end S2Run_M044_roff0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_roff0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M044_roff0_5_2_lemma.DtrLemma21".toName]
  logInfo ("S2PASS/M044_roff0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_roff0_5_3_lemma
theorem DtrLemma53 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 = 1 / 2 → ∃ m : ℤ, x = π / 4 + m * π / 2 := by
  intro x h
  have hx : Real.cos (2 * x) = 0 := by
    rw [Real.cos_two_mul]
    nlinarith
  rw [Real.cos_eq_zero_iff] at hx
  rcases hx with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  linarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 = 1 / 2 → ∃ m : ℤ, x = π / 4 + m * π / 2) := @DtrLemma53 S h₀
#print axioms DtrLemma53
end S2Run_M044_roff0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_roff0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_roff0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_roff0_6_1_lemma
theorem DtrLemma21 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  intro x
  rw [Real.cos_two_mul, Real.cos_three_mul]
  constructor <;> intro h <;> nlinarith [h]
theorem DtrLemma61 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  exact (@DtrLemma21 S h₀)
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0) := @DtrLemma61 S h₀
#print axioms DtrLemma61
end S2Run_M044_roff0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_roff0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M044_roff0_6_1_lemma.DtrLemma21".toName]
  logInfo ("S2PASS/M044_roff0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_roff0_6_3_lemma
theorem DtrLemma53 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 = 1 / 2 → ∃ m : ℤ, x = π / 4 + m * π / 2 := by
  intro x h
  have hx : Real.cos (2 * x) = 0 := by
    rw [Real.cos_two_mul]
    nlinarith
  rw [Real.cos_eq_zero_iff] at hx
  rcases hx with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  linarith
theorem DtrLemma63 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 = 1 / 2 → ∃ m : ℤ, x = π / 4 + m * π / 2 := by
  exact (@DtrLemma53 S h₀)
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 = 1 / 2 → ∃ m : ℤ, x = π / 4 + m * π / 2) := @DtrLemma63 S h₀
#print axioms DtrLemma63
end S2Run_M044_roff0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_roff0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M044_roff0_6_3_lemma.DtrLemma53".toName]
  logInfo ("S2PASS/M044_roff0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron3_4_1_lemma
theorem DtrLemma41 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 = 0 ∨ Real.cos x ^ 2 = 1 / 2 ∨ Real.cos x ^ 2 = 3 / 4 → Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  intro x h
  rcases h with h | h | h
  · rw [h]; ring
  · rw [h]; ring
  · rw [h]; ring
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 = 0 ∨ Real.cos x ^ 2 = 1 / 2 ∨ Real.cos x ^ 2 = 3 / 4 → Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0) := @DtrLemma41 S h₀
#print axioms DtrLemma41
end S2Run_M044_ron3_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron3_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_ron3_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron3_4_2_lemma
theorem DtrLemma12 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 - 1 = 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) := by
  intro x
  have h2 : Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := Real.cos_two_mul x
  have h3 : Real.cos (3 * x) = 4 * Real.cos x ^ 3 - 3 * Real.cos x := Real.cos_three_mul x
  rw [h2, h3]
  ring
theorem DtrLemma42 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  intro x
  have h := (@DtrLemma12 S h₀) x
  constructor <;> intro hx <;> nlinarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0) := @DtrLemma42 S h₀
#print axioms DtrLemma42
end S2Run_M044_ron3_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron3_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M044_ron3_4_2_lemma.DtrLemma12".toName]
  logInfo ("S2PASS/M044_ron3_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron3_4_4_lemma
theorem DtrLemma44 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x = 0 ↔ ∃ m : ℤ, x = Real.pi / 2 + m * Real.pi := by
  intro x
  rw [Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    ring
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast
    ring
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x = 0 ↔ ∃ m : ℤ, x = Real.pi / 2 + m * Real.pi) := @DtrLemma44 S h₀
#print axioms DtrLemma44
end S2Run_M044_ron3_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron3_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_ron3_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron3_5_2_lemma
theorem DtrLemma52 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (3 * x) = 0 → Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  intro x h
  have hc : Real.cos x * (4 * Real.cos x ^ 2 - 3) = 0 := by
    have ht := Real.cos_three_mul x
    rw [h] at ht
    nlinarith [ht]
  rcases mul_eq_zero.mp hc with hc | hc
  · rw [hc]
    ring
  · rw [hc]
    ring
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos (3 * x) = 0 → Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0) := @DtrLemma52 S h₀
#print axioms DtrLemma52
end S2Run_M044_ron3_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron3_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_ron3_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron3_6_3_lemma
theorem DtrLemma63 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 0 ↔ ∃ m : ℤ, x = Real.pi / 4 + m * Real.pi / 2 := by
  intro x
  rw [Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    linarith
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [hm]
    ring
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos (2 * x) = 0 ↔ ∃ m : ℤ, x = Real.pi / 4 + m * Real.pi / 2) := @DtrLemma63 S h₀
#print axioms DtrLemma63
end S2Run_M044_ron3_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron3_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_ron3_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on1_4_2_lemma
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma42 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = (-4 : ℝ) ^ 501 := by
  convert (@DtrLemma22 a h₁ h₂ h₃) 500 using 1 <;> norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = (-4 : ℝ) ^ 501) := @DtrLemma42 a h₁ h₂ h₃
#print axioms DtrLemma42
end S2Run_F3576_on1_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on1_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on1_4_2_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_on1_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on1_4_3_lemma
theorem DtrLemma43 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ n ≥ 1, a (n + 2) = 2 * a (n + 1) - 2 * a n := by
  intro n hn
  have h := h₃ n hn
  linarith
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (∀ n ≥ 1, a (n + 2) = 2 * a (n + 1) - 2 * a n) := @DtrLemma43 a h₁ h₂ h₃
#print axioms DtrLemma43
end S2Run_F3576_on1_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on1_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_on1_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on1_4_4_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  have h := (@DtrLemma22 a h₁ h₂ h₃) 500
  rw [show (2004 : ℕ) = 4 * 500 + 4 by norm_num, h]
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on1_4_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on1_4_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on1_4_4_full.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_on1_4_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on1_5_1_lemma
theorem DtrLemma51 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -2 ^ 1002 := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ((-4 : ℝ) ^ 501 = -2 ^ 1002) := @DtrLemma51 a h₁ h₂ h₃
#print axioms DtrLemma51
end S2Run_F3576_on1_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on1_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_on1_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on1_5_1_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma31 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = (-4 : ℝ) ^ 501 := by
  rw [show 2004 = 4 * 500 + 4 by norm_num, (@DtrLemma22 a h₁ h₂ h₃)]
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  rw [(@DtrLemma31 a h₁ h₂ h₃)]
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on1_5_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on1_5_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on1_5_1_full.DtrLemma22".toName,"S2Run_F3576_on1_5_1_full.DtrLemma31".toName]
  logInfo ("S2PASS/F3576_on1_5_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on1_5_3_lemma
theorem DtrLemma53 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -2 ^ 1002 := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ((-4 : ℝ) ^ 501 = -2 ^ 1002) := @DtrLemma53 a h₁ h₂ h₃
#print axioms DtrLemma53
end S2Run_F3576_on1_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on1_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_on1_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on1_5_3_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma42 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = (-4 : ℝ) ^ 501 := by
  convert (@DtrLemma22 a h₁ h₂ h₃) 500 using 1 <;> norm_num
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  rw [(@DtrLemma42 a h₁ h₂ h₃), show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on1_5_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on1_5_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on1_5_3_full.DtrLemma22".toName,"S2Run_F3576_on1_5_3_full.DtrLemma42".toName]
  logInfo ("S2PASS/F3576_on1_5_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on1_5_4_lemma
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma54 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = (-4 : ℝ) ^ 501 := by
  have h := (@DtrLemma22 a h₁ h₂ h₃) 500
  rw [show (2004 : ℕ) = 4 * 500 + 4 by norm_num, h]
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = (-4 : ℝ) ^ 501) := @DtrLemma54 a h₁ h₂ h₃
#print axioms DtrLemma54
end S2Run_F3576_on1_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on1_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on1_5_4_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_on1_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on1_5_4_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  have h := (@DtrLemma22 a h₁ h₂ h₃) 500
  rw [show (2004 : ℕ) = 4 * 500 + 4 by norm_num, h]
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on1_5_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on1_5_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on1_5_4_full.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_on1_5_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on1_6_1_lemma
theorem DtrLemma61 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -2 ^ 1002 := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ((-4 : ℝ) ^ 501 = -2 ^ 1002) := @DtrLemma61 a h₁ h₂ h₃
#print axioms DtrLemma61
end S2Run_F3576_on1_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on1_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_on1_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on1_6_1_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma31 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = (-4 : ℝ) ^ 501 := by
  rw [show 2004 = 4 * 500 + 4 by norm_num, (@DtrLemma22 a h₁ h₂ h₃)]
theorem DtrLemma51 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -2 ^ 1002 := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  rw [(@DtrLemma31 a h₁ h₂ h₃), (@DtrLemma51 a h₁ h₂ h₃)]
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on1_6_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on1_6_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on1_6_1_full.DtrLemma22".toName,"S2Run_F3576_on1_6_1_full.DtrLemma31".toName,"S2Run_F3576_on1_6_1_full.DtrLemma51".toName]
  logInfo ("S2PASS/F3576_on1_6_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on1_6_3_lemma
theorem DtrLemma63 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 4 = (-4 : ℝ) := by
  have h4 := h₃ 1 (by norm_num)
  have h5 := h₃ 2 (by norm_num)
  norm_num [h₁, h₂] at h4 h5 ⊢
  linarith
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 4 = (-4 : ℝ)) := @DtrLemma63 a h₁ h₂ h₃
#print axioms DtrLemma63
end S2Run_F3576_on1_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on1_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_on1_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on1_6_3_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma42 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = (-4 : ℝ) ^ 501 := by
  convert (@DtrLemma22 a h₁ h₂ h₃) 500 using 1 <;> norm_num
theorem DtrLemma53 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -2 ^ 1002 := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  rw [(@DtrLemma42 a h₁ h₂ h₃), (@DtrLemma53 a h₁ h₂ h₃)]
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on1_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on1_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on1_6_3_full.DtrLemma22".toName,"S2Run_F3576_on1_6_3_full.DtrLemma42".toName,"S2Run_F3576_on1_6_3_full.DtrLemma53".toName]
  logInfo ("S2PASS/F3576_on1_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on1_6_4_lemma
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma64 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = (-4 : ℝ) ^ 501 := by
  have h := (@DtrLemma22 a h₁ h₂ h₃) 500
  rw [show (2004 : ℕ) = 4 * 500 + 4 by norm_num, h]
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = (-4 : ℝ) ^ 501) := @DtrLemma64 a h₁ h₂ h₃
#print axioms DtrLemma64
end S2Run_F3576_on1_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on1_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on1_6_4_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_on1_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on1_6_4_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  have h := (@DtrLemma22 a h₁ h₂ h₃) 500
  rw [show (2004 : ℕ) = 4 * 500 + 4 by norm_num, h]
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on1_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on1_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on1_6_4_full.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_on1_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_off4_4_4_lemma
theorem DtrLemma44 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 4 = (-4 : ℝ) := by
  have h := h₃ 1 (by norm_num)
  rw [h₁, h₂] at h
  have h' := h₃ 2 (by norm_num)
  rw [h₂, h] at h'
  linarith
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 4 = (-4 : ℝ)) := @DtrLemma44 a h₁ h₂ h₃
#print axioms DtrLemma44
end S2Run_F3576_off4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_off4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_off4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_off4_4_4_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  calc
    a 2004 = (-4 : ℝ) ^ 501 := by
      convert (@DtrLemma22 a h₁ h₂ h₃) 500 using 1 <;> norm_num
    _ = -2 ^ 1002 := by
      rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow]
      have ho : (-1 : ℝ) ^ 501 = -1 := by norm_num
      rw [ho]
      congr 1
      rw [← pow_mul]
      norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_off4_4_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_off4_4_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_off4_4_4_full.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_off4_4_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_off4_5_1_lemma
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma51 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = (-4 : ℝ) ^ 501 := by
  have h := (@DtrLemma22 a h₁ h₂ h₃) 500
  convert h using 1 <;> norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = (-4 : ℝ) ^ 501) := @DtrLemma51 a h₁ h₂ h₃
#print axioms DtrLemma51
end S2Run_F3576_off4_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_off4_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_off4_5_1_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_off4_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_off4_5_4_lemma
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma54 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  exact (@DtrLemma22 a h₁ h₂ h₃)
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1)) := @DtrLemma54 a h₁ h₂ h₃
#print axioms DtrLemma54
end S2Run_F3576_off4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_off4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_off4_5_4_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_off4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_off4_5_4_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  calc
    a 2004 = (-4 : ℝ) ^ 501 := by
      convert (@DtrLemma22 a h₁ h₂ h₃) 500 using 1 <;> norm_num
    _ = -2 ^ 1002 := by
      rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow]
      have ho : (-1 : ℝ) ^ 501 = -1 := by norm_num
      rw [ho]
      congr 1
      rw [← pow_mul]
      norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_off4_5_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_off4_5_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_off4_5_4_full.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_off4_5_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_off4_6_4_lemma
theorem DtrLemma64 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -2 ^ 1002 := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow]
  have ho : (-1 : ℝ) ^ 501 = -1 := by norm_num
  rw [ho]
  congr 1
  rw [← pow_mul]
  norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ((-4 : ℝ) ^ 501 = -2 ^ 1002) := @DtrLemma64 a h₁ h₂ h₃
#print axioms DtrLemma64
end S2Run_F3576_off4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_off4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_off4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_off4_6_4_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  calc
    a 2004 = (-4 : ℝ) ^ 501 := by
      convert (@DtrLemma22 a h₁ h₂ h₃) 500 using 1 <;> norm_num
    _ = -2 ^ 1002 := by
      rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow]
      have ho : (-1 : ℝ) ^ 501 = -1 := by norm_num
      rw [ho]
      congr 1
      rw [← pow_mul]
      norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_off4_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_off4_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_off4_6_4_full.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_off4_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on2_4_2_lemma
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma42 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = (-4 : ℝ) ^ 501 := by
  have h := (@DtrLemma22 a h₁ h₂ h₃) 500
  convert h using 1 <;> norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = (-4 : ℝ) ^ 501) := @DtrLemma42 a h₁ h₂ h₃
#print axioms DtrLemma42
end S2Run_F3576_on2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on2_4_2_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_on2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on2_5_2_lemma
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma52 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = (-4 : ℝ) ^ 501 := by
  have h := (@DtrLemma22 a h₁ h₂ h₃) 500
  convert h using 1 <;> norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = (-4 : ℝ) ^ 501) := @DtrLemma52 a h₁ h₂ h₃
#print axioms DtrLemma52
end S2Run_F3576_on2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on2_5_2_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_on2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on2_5_3_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma42 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = (-4 : ℝ) ^ 501 := by
  have h := (@DtrLemma22 a h₁ h₂ h₃) 500
  convert h using 1 <;> norm_num
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  rw [(@DtrLemma42 a h₁ h₂ h₃)]
  calc
    (-4 : ℝ) ^ 501 = -(4 : ℝ) ^ 501 := by
      rw [neg_pow]
      norm_num
    _ = -((2 : ℝ) ^ 2) ^ 501 := by norm_num
    _ = -(2 : ℝ) ^ (2 * 501) := by rw [← pow_mul]
    _ = -2 ^ 1002 := by norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on2_5_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on2_5_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on2_5_3_full.DtrLemma22".toName,"S2Run_F3576_on2_5_3_full.DtrLemma42".toName]
  logInfo ("S2PASS/F3576_on2_5_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on2_5_4_lemma
theorem DtrLemma54 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 4 = (-4 : ℝ) := by
  have h3' : a 3 = -2 := by
    have h := h₃ 1 (by norm_num)
    rw [h₁, h₂] at h
    linarith
  have h := h₃ 2 (by norm_num)
  rw [show 2 + 1 = 3 by norm_num, h3', h₂] at h
  linarith
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 4 = (-4 : ℝ)) := @DtrLemma54 a h₁ h₂ h₃
#print axioms DtrLemma54
end S2Run_F3576_on2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_on2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on2_6_1_lemma
theorem DtrLemma61 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -2 ^ 1002 := by
  rw [Odd.neg_pow (by norm_num : Odd (501 : ℕ)), show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ((-4 : ℝ) ^ 501 = -2 ^ 1002) := @DtrLemma61 a h₁ h₂ h₃
#print axioms DtrLemma61
end S2Run_F3576_on2_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on2_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_on2_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on2_6_1_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma31 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = (-4 : ℝ) ^ 501 := by
  rw [show 2004 = 4 * 500 + 4 by norm_num, (@DtrLemma22 a h₁ h₂ h₃)]
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  rw [(@DtrLemma31 a h₁ h₂ h₃), Odd.neg_pow (by norm_num : Odd (501 : ℕ)), show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on2_6_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on2_6_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on2_6_1_full.DtrLemma22".toName,"S2Run_F3576_on2_6_1_full.DtrLemma31".toName]
  logInfo ("S2PASS/F3576_on2_6_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on2_6_2_lemma
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma42 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = (-4 : ℝ) ^ 501 := by
  have h := (@DtrLemma22 a h₁ h₂ h₃) 500
  convert h using 1 <;> norm_num
theorem DtrLemma62 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -(4 : ℝ) ^ 501 := by
  rw [(@DtrLemma42 a h₁ h₂ h₃), Odd.neg_pow (by decide : Odd 501)]
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -(4 : ℝ) ^ 501) := @DtrLemma62 a h₁ h₂ h₃
#print axioms DtrLemma62
end S2Run_F3576_on2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on2_6_2_lemma.DtrLemma22".toName,"S2Run_F3576_on2_6_2_lemma.DtrLemma42".toName]
  logInfo ("S2PASS/F3576_on2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_off0_6_1_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma31 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = (-4 : ℝ) ^ 501 := by
  rw [show 2004 = 4 * 500 + 4 by norm_num, (@DtrLemma22 a h₁ h₂ h₃)]
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  rw [(@DtrLemma31 a h₁ h₂ h₃), show (-4 : ℝ) = -(2 : ℝ) ^ 2 by norm_num, neg_pow,
    Odd.neg_pow (show Odd 501 by decide), ← pow_mul]
  norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_off0_6_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_off0_6_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_off0_6_1_full.DtrLemma22".toName,"S2Run_F3576_off0_6_1_full.DtrLemma31".toName]
  logInfo ("S2PASS/F3576_off0_6_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_off0_6_2_lemma
theorem DtrLemma62 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 : ℝ) ^ 1002 := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by ring, neg_pow]
  have h : (-1 : ℝ) ^ 501 = -1 := by
    rw [show 501 = 2 * 250 + 1 by rfl, pow_add, pow_mul]
    norm_num
  rw [h, ← pow_mul]
  norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ((-4 : ℝ) ^ 501 = -(2 : ℝ) ^ 1002) := @DtrLemma62 a h₁ h₂ h₃
#print axioms DtrLemma62
end S2Run_F3576_off0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_off0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_off0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_off0_6_2_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  have hfinal := (@DtrLemma22 a h₁ h₂ h₃) 500
  rw [show 4 * 500 + 4 = 2004 by norm_num] at hfinal
  rw [show 500 + 1 = 501 by norm_num] at hfinal
  have hpow : (-4 : ℝ) ^ 501 = -(2 : ℝ) ^ 1002 := by
    rw [show (-4 : ℝ) = -(2 ^ 2) by ring, neg_pow]
    have h : (-1 : ℝ) ^ 501 = -1 := by
      rw [show 501 = 2 * 250 + 1 by rfl, pow_add, pow_mul]
      norm_num
    rw [h, ← pow_mul]
    norm_num
  rw [hpow] at hfinal
  exact hfinal
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_off0_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_off0_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_off0_6_2_full.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_off0_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_off0_6_4_lemma
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma64 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  exact (@DtrLemma22 a h₁ h₂ h₃)
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1)) := @DtrLemma64 a h₁ h₂ h₃
#print axioms DtrLemma64
end S2Run_F3576_off0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_off0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_off0_6_4_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_off0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on0_4_4_lemma
theorem DtrLemma44 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 ^ 1002) := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ((-4 : ℝ) ^ 501 = -(2 ^ 1002)) := @DtrLemma44 a h₁ h₂ h₃
#print axioms DtrLemma44
end S2Run_F3576_on0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_on0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on0_4_4_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  calc
    a 2004 = (-4 : ℝ) ^ 501 := by simpa using (@DtrLemma22 a h₁ h₂ h₃) 500
    _ = -(2 ^ 1002) := by
      rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
      norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on0_4_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on0_4_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on0_4_4_full.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_on0_4_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on0_5_1_lemma
theorem DtrLemma51 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 ^ 1002) := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ((-4 : ℝ) ^ 501 = -(2 ^ 1002)) := @DtrLemma51 a h₁ h₂ h₃
#print axioms DtrLemma51
end S2Run_F3576_on0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_on0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on0_5_1_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma31 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = (-4 : ℝ) ^ 501 := by
  rw [show 2004 = 4 * 500 + 4 by norm_num, (@DtrLemma22 a h₁ h₂ h₃)]
theorem DtrLemma44 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 ^ 1002) := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  rw [(@DtrLemma31 a h₁ h₂ h₃), (@DtrLemma44 a h₁ h₂ h₃)]
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on0_5_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on0_5_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on0_5_1_full.DtrLemma22".toName,"S2Run_F3576_on0_5_1_full.DtrLemma31".toName,"S2Run_F3576_on0_5_1_full.DtrLemma44".toName]
  logInfo ("S2PASS/F3576_on0_5_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on0_5_2_lemma
theorem DtrLemma44 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 ^ 1002) := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
theorem DtrLemma52 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 ^ 1002) := by
  exact (@DtrLemma44 a h₁ h₂ h₃)
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ((-4 : ℝ) ^ 501 = -(2 ^ 1002)) := @DtrLemma52 a h₁ h₂ h₃
#print axioms DtrLemma52
end S2Run_F3576_on0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on0_5_2_lemma.DtrLemma44".toName]
  logInfo ("S2PASS/F3576_on0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on0_5_2_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma44 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 ^ 1002) := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  have hfinal := (@DtrLemma22 a h₁ h₂ h₃) 500
  rw [show 4 * 500 + 4 = 2004 by norm_num] at hfinal
  rw [show 500 + 1 = 501 by norm_num] at hfinal
  rw [hfinal, (@DtrLemma44 a h₁ h₂ h₃)]
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on0_5_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on0_5_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on0_5_2_full.DtrLemma22".toName,"S2Run_F3576_on0_5_2_full.DtrLemma44".toName]
  logInfo ("S2PASS/F3576_on0_5_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on0_5_3_lemma
theorem DtrLemma44 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 ^ 1002) := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
theorem DtrLemma53 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 ^ 1002) := by
  exact (@DtrLemma44 a h₁ h₂ h₃)
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ((-4 : ℝ) ^ 501 = -(2 ^ 1002)) := @DtrLemma53 a h₁ h₂ h₃
#print axioms DtrLemma53
end S2Run_F3576_on0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on0_5_3_lemma.DtrLemma44".toName]
  logInfo ("S2PASS/F3576_on0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on0_5_3_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma44 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 ^ 1002) := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  have h := (@DtrLemma22 a h₁ h₂ h₃) 500
  have hi : 4 * 500 + 4 = 2004 := by norm_num
  rw [hi] at h
  have he : (500 : ℕ) + 1 = 501 := by norm_num
  rw [he, (@DtrLemma44 a h₁ h₂ h₃)] at h
  exact h
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on0_5_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on0_5_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on0_5_3_full.DtrLemma22".toName,"S2Run_F3576_on0_5_3_full.DtrLemma44".toName]
  logInfo ("S2PASS/F3576_on0_5_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on0_5_4_lemma
theorem DtrLemma54 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 ^ 1002) := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ((-4 : ℝ) ^ 501 = -(2 ^ 1002)) := @DtrLemma54 a h₁ h₂ h₃
#print axioms DtrLemma54
end S2Run_F3576_on0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_on0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on0_5_4_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma44 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 ^ 1002) := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  calc
    a 2004 = (-4 : ℝ) ^ 501 := by simpa using (@DtrLemma22 a h₁ h₂ h₃) 500
    _ = -(2 ^ 1002) := (@DtrLemma44 a h₁ h₂ h₃)
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on0_5_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on0_5_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on0_5_4_full.DtrLemma22".toName,"S2Run_F3576_on0_5_4_full.DtrLemma44".toName]
  logInfo ("S2PASS/F3576_on0_5_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on0_6_1_lemma
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma31 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = (-4 : ℝ) ^ 501 := by
  rw [show 2004 = 4 * 500 + 4 by norm_num, (@DtrLemma22 a h₁ h₂ h₃)]
theorem DtrLemma51 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 ^ 1002) := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
theorem DtrLemma61 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -(2 : ℝ) ^ 1002 := by
  rw [(@DtrLemma31 a h₁ h₂ h₃), (@DtrLemma51 a h₁ h₂ h₃)]
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -(2 : ℝ) ^ 1002) := @DtrLemma61 a h₁ h₂ h₃
#print axioms DtrLemma61
end S2Run_F3576_on0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on0_6_1_lemma.DtrLemma22".toName,"S2Run_F3576_on0_6_1_lemma.DtrLemma31".toName,"S2Run_F3576_on0_6_1_lemma.DtrLemma51".toName]
  logInfo ("S2PASS/F3576_on0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on0_6_1_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma31 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = (-4 : ℝ) ^ 501 := by
  rw [show 2004 = 4 * 500 + 4 by norm_num, (@DtrLemma22 a h₁ h₂ h₃)]
theorem DtrLemma51 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 ^ 1002) := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  rw [(@DtrLemma31 a h₁ h₂ h₃), (@DtrLemma51 a h₁ h₂ h₃)]
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on0_6_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on0_6_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on0_6_1_full.DtrLemma22".toName,"S2Run_F3576_on0_6_1_full.DtrLemma31".toName,"S2Run_F3576_on0_6_1_full.DtrLemma51".toName]
  logInfo ("S2PASS/F3576_on0_6_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on0_6_2_lemma
theorem DtrLemma44 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 ^ 1002) := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
theorem DtrLemma52 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 ^ 1002) := by
  exact (@DtrLemma44 a h₁ h₂ h₃)
theorem DtrLemma62 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 ^ 1002) := by
  exact (@DtrLemma52 a h₁ h₂ h₃)
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ((-4 : ℝ) ^ 501 = -(2 ^ 1002)) := @DtrLemma62 a h₁ h₂ h₃
#print axioms DtrLemma62
end S2Run_F3576_on0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on0_6_2_lemma.DtrLemma44".toName,"S2Run_F3576_on0_6_2_lemma.DtrLemma52".toName]
  logInfo ("S2PASS/F3576_on0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on0_6_2_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma44 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 ^ 1002) := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
theorem DtrLemma52 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 ^ 1002) := by
  exact (@DtrLemma44 a h₁ h₂ h₃)
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  have hfinal := (@DtrLemma22 a h₁ h₂ h₃) 500
  rw [show 4 * 500 + 4 = 2004 by norm_num] at hfinal
  rw [show 500 + 1 = 501 by norm_num] at hfinal
  rw [hfinal, (@DtrLemma52 a h₁ h₂ h₃)]
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on0_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on0_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on0_6_2_full.DtrLemma22".toName,"S2Run_F3576_on0_6_2_full.DtrLemma44".toName,"S2Run_F3576_on0_6_2_full.DtrLemma52".toName]
  logInfo ("S2PASS/F3576_on0_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on0_6_3_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma44 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 ^ 1002) := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
theorem DtrLemma53 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 ^ 1002) := by
  exact (@DtrLemma44 a h₁ h₂ h₃)
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  have h := (@DtrLemma22 a h₁ h₂ h₃) 500
  have hi : 4 * 500 + 4 = 2004 := by norm_num
  rw [hi] at h
  have he : (500 : ℕ) + 1 = 501 := by norm_num
  rw [he, (@DtrLemma53 a h₁ h₂ h₃)] at h
  exact h
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on0_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on0_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on0_6_3_full.DtrLemma22".toName,"S2Run_F3576_on0_6_3_full.DtrLemma44".toName,"S2Run_F3576_on0_6_3_full.DtrLemma53".toName]
  logInfo ("S2PASS/F3576_on0_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on0_6_4_lemma
theorem DtrLemma44 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 ^ 1002) := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
theorem DtrLemma64 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 ^ 1002) := by
  exact (@DtrLemma44 a h₁ h₂ h₃)
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ((-4 : ℝ) ^ 501 = -(2 ^ 1002)) := @DtrLemma64 a h₁ h₂ h₃
#print axioms DtrLemma64
end S2Run_F3576_on0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on0_6_4_lemma.DtrLemma44".toName]
  logInfo ("S2PASS/F3576_on0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on0_6_4_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma44 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 ^ 1002) := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  calc
    a 2004 = (-4 : ℝ) ^ 501 := by simpa using (@DtrLemma22 a h₁ h₂ h₃) 500
    _ = -(2 ^ 1002) := (@DtrLemma44 a h₁ h₂ h₃)
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on0_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on0_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on0_6_4_full.DtrLemma22".toName,"S2Run_F3576_on0_6_4_full.DtrLemma44".toName]
  logInfo ("S2PASS/F3576_on0_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_off2_4_2_lemma
theorem DtrLemma42 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 4 = -4 := by
  have h := h₃ 1 (by norm_num)
  have h' := h₃ 2 (by norm_num)
  norm_num [h₁, h₂] at h h'
  linarith
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 4 = -4) := @DtrLemma42 a h₁ h₂ h₃
#print axioms DtrLemma42
end S2Run_F3576_off2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_off2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_off2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_off2_4_3_lemma
theorem DtrLemma43 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 4 = -4 := by
  have h := h₃ 1 (by omega)
  have h' := h₃ 2 (by omega)
  norm_num [h₁, h₂] at h h'
  linarith
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 4 = -4) := @DtrLemma43 a h₁ h₂ h₃
#print axioms DtrLemma43
end S2Run_F3576_off2_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_off2_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_off2_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_off2_4_3_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  have hp (k : ℕ) : (-4 : ℝ) ^ (2 * k + 1) = -2 ^ (4 * k + 2) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, ih]
      rw [show 4 * (k + 1) + 2 = (4 * k + 2) + 4 by omega, pow_add]
      norm_num [pow_succ]
      ring
  calc
    a 2004 = (-4 : ℝ) ^ (500 + 1) := by
      convert (@DtrLemma22 a h₁ h₂ h₃) 500 using 1 <;> norm_num
    _ = (-4 : ℝ) ^ (2 * 250 + 1) := by norm_num
    _ = -2 ^ (4 * 250 + 2) := hp 250
    _ = -2 ^ 1002 := by norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_off2_4_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_off2_4_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_off2_4_3_full.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_off2_4_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_off2_4_4_lemma
theorem DtrLemma44 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 4 = (-4 : ℝ) := by
  have h3' : a 3 = -2 := by
    have h := h₃ 1 (by norm_num)
    rw [h₁, h₂] at h
    linarith
  have h := h₃ 2 (by norm_num)
  rw [h₂, h3'] at h
  linarith
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 4 = (-4 : ℝ)) := @DtrLemma44 a h₁ h₂ h₃
#print axioms DtrLemma44
end S2Run_F3576_off2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_off2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_off2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_off2_5_3_lemma
theorem DtrLemma53 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, (-4 : ℝ) ^ (2 * k + 1) = -2 ^ (4 * k + 2) := by
  intro k
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, ih]
    rw [show 4 * (k + 1) + 2 = (4 * k + 2) + 4 by omega, pow_add]
    norm_num [pow_succ]
    ring
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (∀ k : ℕ, (-4 : ℝ) ^ (2 * k + 1) = -2 ^ (4 * k + 2)) := @DtrLemma53 a h₁ h₂ h₃
#print axioms DtrLemma53
end S2Run_F3576_off2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_off2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_off2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_off2_5_3_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  have hp : ∀ k : ℕ, (-4 : ℝ) ^ (2 * k + 1) = -2 ^ (4 * k + 2) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, ih]
      rw [show 4 * (k + 1) + 2 = (4 * k + 2) + 4 by omega, pow_add]
      norm_num [pow_succ]
      ring
  calc
    a 2004 = (-4 : ℝ) ^ (500 + 1) := by
      convert (@DtrLemma22 a h₁ h₂ h₃) 500 using 1 <;> norm_num
    _ = (-4 : ℝ) ^ (2 * 250 + 1) := by norm_num
    _ = -2 ^ (4 * 250 + 2) := hp 250
    _ = -2 ^ 1002 := by norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_off2_5_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_off2_5_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_off2_5_3_full.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_off2_5_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_off2_6_3_lemma
theorem DtrLemma63 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, (-4 : ℝ) ^ (2 * k + 1) = -2 ^ (4 * k + 2) := by
  intro k
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, ih]
    rw [show 4 * (k + 1) + 2 = (4 * k + 2) + 4 by omega, pow_add]
    norm_num [pow_succ]
    ring
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (∀ k : ℕ, (-4 : ℝ) ^ (2 * k + 1) = -2 ^ (4 * k + 2)) := @DtrLemma63 a h₁ h₂ h₃
#print axioms DtrLemma63
end S2Run_F3576_off2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_off2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_off2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_off2_6_3_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  have hp : ∀ k : ℕ, (-4 : ℝ) ^ (2 * k + 1) = -2 ^ (4 * k + 2) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, ih]
      rw [show 4 * (k + 1) + 2 = (4 * k + 2) + 4 by omega, pow_add]
      norm_num [pow_succ]
      ring
  calc
    a 2004 = (-4 : ℝ) ^ (500 + 1) := by
      convert (@DtrLemma22 a h₁ h₂ h₃) 500 using 1 <;> norm_num
    _ = (-4 : ℝ) ^ (2 * 250 + 1) := by norm_num
    _ = -2 ^ (4 * 250 + 2) := hp 250
    _ = -2 ^ 1002 := by norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_off2_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_off2_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_off2_6_3_full.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_off2_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_off2_6_4_lemma
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma64 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = (-4 : ℝ) ^ 501 := by
  have h := (@DtrLemma22 a h₁ h₂ h₃) 500
  have hi : 4 * 500 + 4 = 2004 := by norm_num
  rw [hi] at h
  exact h
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = (-4 : ℝ) ^ 501) := @DtrLemma64 a h₁ h₂ h₃
#print axioms DtrLemma64
end S2Run_F3576_off2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_off2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_off2_6_4_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_off2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on4_4_1_lemma
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma41 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 4 = (-4 : ℝ) ^ (1 : ℕ) := by
  simpa using (@DtrLemma22 a h₁ h₂ h₃) 0
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 4 = (-4 : ℝ) ^ (1 : ℕ)) := @DtrLemma41 a h₁ h₂ h₃
#print axioms DtrLemma41
end S2Run_F3576_on4_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on4_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on4_4_1_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_on4_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on4_4_1_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  have h := (@DtrLemma22 a h₁ h₂ h₃) 500
  have he : 4 * 500 + 4 = 2004 := by norm_num
  rw [he] at h
  rw [h]
  have hp : (-4 : ℝ) ^ 501 = -(2 : ℝ) ^ 1002 := by
    rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num]
    rw [neg_pow, ← pow_mul]
    norm_num
  exact hp
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on4_4_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on4_4_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on4_4_1_full.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_on4_4_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on4_4_3_lemma
theorem DtrLemma43 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 4 = -4 := by
  have h := h₃ 1 (by norm_num)
  rw [h₁, h₂] at h
  have h' := h₃ 2 (by norm_num)
  rw [h₂] at h'
  nlinarith
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 4 = -4) := @DtrLemma43 a h₁ h₂ h₃
#print axioms DtrLemma43
end S2Run_F3576_on4_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on4_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_on4_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on4_4_3_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  have h := h₃ 1 (by norm_num)
  rw [h₁, h₂] at h
  have h' := h₃ 2 (by norm_num)
  rw [h₂] at h'
  have ha4 : a 4 = -4 := by nlinarith
  have H := (@DtrLemma22 a h₁ h₂ h₃) 500
  rw [show 4 * 500 + 4 = 2004 by norm_num] at H
  rw [H]
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on4_4_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on4_4_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on4_4_3_full.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_on4_4_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on4_4_4_lemma
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma44 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = (-4 : ℝ) ^ 501 := by
  have h := (@DtrLemma22 a h₁ h₂ h₃) 500
  norm_num at h ⊢
  exact h
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = (-4 : ℝ) ^ 501) := @DtrLemma44 a h₁ h₂ h₃
#print axioms DtrLemma44
end S2Run_F3576_on4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on4_4_4_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_on4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on4_5_1_lemma
theorem DtrLemma51 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 : ℝ) ^ 1002 := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num]
  rw [neg_pow, ← pow_mul]
  norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ((-4 : ℝ) ^ 501 = -(2 : ℝ) ^ 1002) := @DtrLemma51 a h₁ h₂ h₃
#print axioms DtrLemma51
end S2Run_F3576_on4_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on4_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_on4_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on4_5_1_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  have h := (@DtrLemma22 a h₁ h₂ h₃) 500
  have he : 4 * 500 + 4 = 2004 := by norm_num
  rw [he] at h
  rw [h]
  have hp : (-4 : ℝ) ^ 501 = -(2 : ℝ) ^ 1002 := by
    rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num]
    rw [neg_pow, ← pow_mul]
    norm_num
  exact hp
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on4_5_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on4_5_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on4_5_1_full.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_on4_5_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on4_5_3_lemma
theorem DtrLemma53 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 ^ 1002) := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ((-4 : ℝ) ^ 501 = -(2 ^ 1002)) := @DtrLemma53 a h₁ h₂ h₃
#print axioms DtrLemma53
end S2Run_F3576_on4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_on4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on4_5_3_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  have H := (@DtrLemma22 a h₁ h₂ h₃) 500
  rw [show 4 * 500 + 4 = 2004 by norm_num] at H
  rw [H]
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on4_5_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on4_5_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on4_5_3_full.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_on4_5_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on4_6_1_lemma
theorem DtrLemma61 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 : ℝ) ^ 1002 := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num]
  rw [neg_pow, ← pow_mul]
  norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ((-4 : ℝ) ^ 501 = -(2 : ℝ) ^ 1002) := @DtrLemma61 a h₁ h₂ h₃
#print axioms DtrLemma61
end S2Run_F3576_on4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_on4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on4_6_1_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  have h := (@DtrLemma22 a h₁ h₂ h₃) 500
  have he : 4 * 500 + 4 = 2004 := by norm_num
  rw [he] at h
  rw [h]
  have hp : (-4 : ℝ) ^ 501 = -(2 : ℝ) ^ 1002 := by
    rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num]
    rw [neg_pow, ← pow_mul]
    norm_num
  exact hp
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on4_6_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on4_6_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on4_6_1_full.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_on4_6_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on4_6_2_lemma
theorem DtrLemma62 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 4 = (-4 : ℝ) := by
  have h3' : a 2 = 1 + a 3 / 2 := by
    have h := h₃ 1 (by decide)
    norm_num [h₁] at h
    linarith
  have h4' : a 3 = a 2 + a 4 / 2 := by
    have h := h₃ 2 (by decide)
    norm_num at h
    exact h
  rw [h₂] at h3' h4'
  linarith
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 4 = (-4 : ℝ)) := @DtrLemma62 a h₁ h₂ h₃
#print axioms DtrLemma62
end S2Run_F3576_on4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_on4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on4_6_2_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma44 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = (-4 : ℝ) ^ 501 := by
  have h := (@DtrLemma22 a h₁ h₂ h₃) 500
  norm_num at h ⊢
  exact h
theorem DtrLemma51 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 : ℝ) ^ 1002 := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num]
  rw [neg_pow, ← pow_mul]
  norm_num
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  rw [(@DtrLemma44 a h₁ h₂ h₃), (@DtrLemma51 a h₁ h₂ h₃)]
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on4_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on4_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on4_6_2_full.DtrLemma22".toName,"S2Run_F3576_on4_6_2_full.DtrLemma44".toName,"S2Run_F3576_on4_6_2_full.DtrLemma51".toName]
  logInfo ("S2PASS/F3576_on4_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on4_6_3_lemma
theorem DtrLemma63 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 : ℝ) ^ 1002 := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ((-4 : ℝ) ^ 501 = -(2 : ℝ) ^ 1002) := @DtrLemma63 a h₁ h₂ h₃
#print axioms DtrLemma63
end S2Run_F3576_on4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on4_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_on4_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on4_6_3_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma44 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = (-4 : ℝ) ^ 501 := by
  have h := (@DtrLemma22 a h₁ h₂ h₃) 500
  norm_num at h ⊢
  exact h
theorem DtrLemma53 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 ^ 1002) := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  rw [(@DtrLemma44 a h₁ h₂ h₃), (@DtrLemma53 a h₁ h₂ h₃)]
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on4_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on4_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on4_6_3_full.DtrLemma22".toName,"S2Run_F3576_on4_6_3_full.DtrLemma44".toName,"S2Run_F3576_on4_6_3_full.DtrLemma53".toName]
  logInfo ("S2PASS/F3576_on4_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on4_6_4_lemma
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma44 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = (-4 : ℝ) ^ 501 := by
  have h := (@DtrLemma22 a h₁ h₂ h₃) 500
  norm_num at h ⊢
  exact h
theorem DtrLemma51 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 : ℝ) ^ 1002 := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num]
  rw [neg_pow, ← pow_mul]
  norm_num
theorem DtrLemma64 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -(2 : ℝ) ^ 1002 := by
  rw [(@DtrLemma44 a h₁ h₂ h₃), (@DtrLemma51 a h₁ h₂ h₃)]
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -(2 : ℝ) ^ 1002) := @DtrLemma64 a h₁ h₂ h₃
#print axioms DtrLemma64
end S2Run_F3576_on4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on4_6_4_lemma.DtrLemma22".toName,"S2Run_F3576_on4_6_4_lemma.DtrLemma44".toName,"S2Run_F3576_on4_6_4_lemma.DtrLemma51".toName]
  logInfo ("S2PASS/F3576_on4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on4_6_4_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma44 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = (-4 : ℝ) ^ 501 := by
  have h := (@DtrLemma22 a h₁ h₂ h₃) 500
  norm_num at h ⊢
  exact h
theorem DtrLemma51 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -(2 : ℝ) ^ 1002 := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num]
  rw [neg_pow, ← pow_mul]
  norm_num
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  rw [(@DtrLemma44 a h₁ h₂ h₃), (@DtrLemma51 a h₁ h₂ h₃)]
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on4_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on4_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on4_6_4_full.DtrLemma22".toName,"S2Run_F3576_on4_6_4_full.DtrLemma44".toName,"S2Run_F3576_on4_6_4_full.DtrLemma51".toName]
  logInfo ("S2PASS/F3576_on4_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on3_4_1_lemma
theorem DtrLemma41 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 4 = -4 := by
  have h4 := h₃ 1 (by norm_num)
  have h5 := h₃ 2 (by norm_num)
  norm_num [h₁, h₂] at h4 h5
  linarith
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 4 = -4) := @DtrLemma41 a h₁ h₂ h₃
#print axioms DtrLemma41
end S2Run_F3576_on3_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on3_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_on3_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on3_4_1_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  calc
    a 2004 = a (4 * 500 + 4) := by norm_num
    _ = (-4 : ℝ) ^ (500 + 1) := (@DtrLemma22 a h₁ h₂ h₃) 500
    _ = -2 ^ 1002 := by
      rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
      norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on3_4_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on3_4_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on3_4_1_full.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_on3_4_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on3_4_4_lemma
theorem DtrLemma44 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 4 = (-4 : ℝ) := by
  have h3' := h₃ 1 (by norm_num)
  have h4' := h₃ 2 (by norm_num)
  rw [h₁] at h3'
  rw [h₂] at h4'
  linarith
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 4 = (-4 : ℝ)) := @DtrLemma44 a h₁ h₂ h₃
#print axioms DtrLemma44
end S2Run_F3576_on3_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on3_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_on3_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on3_5_1_lemma
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma51 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  exact (@DtrLemma22 a h₁ h₂ h₃)
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1)) := @DtrLemma51 a h₁ h₂ h₃
#print axioms DtrLemma51
end S2Run_F3576_on3_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on3_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on3_5_1_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_on3_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on3_5_1_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  calc
    a 2004 = a (4 * 500 + 4) := by norm_num
    _ = (-4 : ℝ) ^ (500 + 1) := (@DtrLemma22 a h₁ h₂ h₃) 500
    _ = -2 ^ 1002 := by
      rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
      norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on3_5_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on3_5_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on3_5_1_full.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_on3_5_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on3_5_2_lemma
theorem DtrLemma52 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -2 ^ 1002 := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ((-4 : ℝ) ^ 501 = -2 ^ 1002) := @DtrLemma52 a h₁ h₂ h₃
#print axioms DtrLemma52
end S2Run_F3576_on3_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on3_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_on3_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on3_5_2_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  rw [show 2004 = 4 * 500 + 4 by norm_num, (@DtrLemma22 a h₁ h₂ h₃)]
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on3_5_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on3_5_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on3_5_2_full.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_on3_5_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on3_6_1_lemma
theorem DtrLemma61 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -2 ^ 1002 := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ((-4 : ℝ) ^ 501 = -2 ^ 1002) := @DtrLemma61 a h₁ h₂ h₃
#print axioms DtrLemma61
end S2Run_F3576_on3_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on3_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_on3_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on3_6_1_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma51 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  exact (@DtrLemma22 a h₁ h₂ h₃)
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  calc
    a 2004 = a (4 * 500 + 4) := by norm_num
    _ = (-4 : ℝ) ^ (500 + 1) := (@DtrLemma51 a h₁ h₂ h₃) 500
    _ = -2 ^ 1002 := by
      rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
      norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on3_6_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on3_6_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on3_6_1_full.DtrLemma22".toName,"S2Run_F3576_on3_6_1_full.DtrLemma51".toName]
  logInfo ("S2PASS/F3576_on3_6_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on3_6_2_lemma
theorem DtrLemma52 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -2 ^ 1002 := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
theorem DtrLemma62 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -2 ^ 1002 := by
  exact (@DtrLemma52 a h₁ h₂ h₃)
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ((-4 : ℝ) ^ 501 = -2 ^ 1002) := @DtrLemma62 a h₁ h₂ h₃
#print axioms DtrLemma62
end S2Run_F3576_on3_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on3_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on3_6_2_lemma.DtrLemma52".toName]
  logInfo ("S2PASS/F3576_on3_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on3_6_2_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma52 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -2 ^ 1002 := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  rw [show 2004 = 4 * 500 + 4 by norm_num, (@DtrLemma22 a h₁ h₂ h₃)]
  exact (@DtrLemma52 a h₁ h₂ h₃)
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on3_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on3_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on3_6_2_full.DtrLemma22".toName,"S2Run_F3576_on3_6_2_full.DtrLemma52".toName]
  logInfo ("S2PASS/F3576_on3_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on3_6_3_lemma
theorem DtrLemma52 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -2 ^ 1002 := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
theorem DtrLemma63 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -2 ^ 1002 := by
  exact (@DtrLemma52 a h₁ h₂ h₃)
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ((-4 : ℝ) ^ 501 = -2 ^ 1002) := @DtrLemma63 a h₁ h₂ h₃
#print axioms DtrLemma63
end S2Run_F3576_on3_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on3_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on3_6_3_lemma.DtrLemma52".toName]
  logInfo ("S2PASS/F3576_on3_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on3_6_3_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma51 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  exact (@DtrLemma22 a h₁ h₂ h₃)
theorem DtrLemma52 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -2 ^ 1002 := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  have h := (@DtrLemma51 a h₁ h₂ h₃) 500
  rw [show 2004 = 4 * 500 + 4 by norm_num] at *
  rw [h]
  convert (@DtrLemma52 a h₁ h₂ h₃) using 1 <;> norm_num
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on3_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on3_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on3_6_3_full.DtrLemma22".toName,"S2Run_F3576_on3_6_3_full.DtrLemma51".toName,"S2Run_F3576_on3_6_3_full.DtrLemma52".toName]
  logInfo ("S2PASS/F3576_on3_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on3_6_4_lemma
theorem DtrLemma52 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -2 ^ 1002 := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
theorem DtrLemma64 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -2 ^ 1002 := by
  exact (@DtrLemma52 a h₁ h₂ h₃)
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ((-4 : ℝ) ^ 501 = -2 ^ 1002) := @DtrLemma64 a h₁ h₂ h₃
#print axioms DtrLemma64
end S2Run_F3576_on3_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on3_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on3_6_4_lemma.DtrLemma52".toName]
  logInfo ("S2PASS/F3576_on3_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_on3_6_4_full
theorem DtrLemma22 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  have hblock : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
    intro n hn
    have hA := h₃ n hn
    have hB := h₃ (n + 1) (by omega)
    have hC := h₃ (n + 2) (by omega)
    have hD := h₃ (n + 3) (by omega)
    linarith
  intro k
  induction k with
  | zero =>
      have hA := h₃ 1 (by omega)
      have hB := h₃ 2 (by omega)
      have hC := h₃ 3 (by omega)
      norm_num [h₁, h₂] at hA hB hC ⊢
      linarith
  | succ k ih =>
      have h := hblock (4 * k + 4) (by omega)
      have heq : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
      rw [heq, h, ih]
      ring
theorem DtrLemma51 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1) := by
  exact (@DtrLemma22 a h₁ h₂ h₃)
theorem DtrLemma52 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (-4 : ℝ) ^ 501 = -2 ^ 1002 := by
  rw [show (-4 : ℝ) = -(2 ^ 2) by norm_num, neg_pow, ← pow_mul]
  norm_num
theorem DtrGoal (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : a 2004 = -2 ^ 1002 := by
  rw [show 2004 = 4 * 500 + 4 by norm_num, (@DtrLemma51 a h₁ h₂ h₃), (@DtrLemma52 a h₁ h₂ h₃)]
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = -2 ^ 1002) := @DtrGoal a h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_F3576_on3_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_on3_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_on3_6_4_full.DtrLemma22".toName,"S2Run_F3576_on3_6_4_full.DtrLemma51".toName,"S2Run_F3576_on3_6_4_full.DtrLemma52".toName]
  logInfo ("S2PASS/F3576_on3_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2339_on3_4_2_lemma
theorem DtrLemma42 (x y z : ℝ) : 2 * x ^ 2 + 1 > 0 := by
  positivity
example (x y z : ℝ) : (2 * x ^ 2 + 1 > 0) := @DtrLemma42 x y z
#print axioms DtrLemma42
end S2Run_F2339_on3_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2339_on3_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2339_on3_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2339_on1_5_4_lemma
theorem DtrLemma54 (x y z : ℝ) : (x ^ 2 - y ^ 2) / (2 * x ^ 2 + 1) = 1 / 2 - (1 + 2 * y ^ 2) / (2 * (2 * x ^ 2 + 1)) := by
  field_simp
  ring
example (x y z : ℝ) : ((x ^ 2 - y ^ 2) / (2 * x ^ 2 + 1) = 1 / 2 - (1 + 2 * y ^ 2) / (2 * (2 * x ^ 2 + 1))) := @DtrLemma54 x y z
#print axioms DtrLemma54
end S2Run_F2339_on1_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2339_on1_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2339_on1_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2339_on1_6_2_lemma
theorem DtrLemma62 (x y z : ℝ) : (y ^ 2 - z ^ 2) / (2 * y ^ 2 + 1) = 1 / 2 - (z ^ 2 + 1 / 2) / (2 * y ^ 2 + 1) := by
  have hy : 2 * y ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hy]
  ring
example (x y z : ℝ) : ((y ^ 2 - z ^ 2) / (2 * y ^ 2 + 1) = 1 / 2 - (z ^ 2 + 1 / 2) / (2 * y ^ 2 + 1)) := @DtrLemma62 x y z
#print axioms DtrLemma62
end S2Run_F2339_on1_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2339_on1_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2339_on1_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2339_on1_6_4_lemma
theorem DtrLemma64 (x y z : ℝ) : ∀ x y z : ℝ, (x^2 - y^2) / (2 * x^2 + 1) + (y^2 - z^2) / (2 * y^2 + 1) + (z^2 - x^2) / (2 * z^2 + 1) = 3 / 2 - ((1 + 2 * y^2) / (2 * (2 * x^2 + 1)) + (1 + 2 * z^2) / (2 * (2 * y^2 + 1)) + (1 + 2 * x^2) / (2 * (2 * z^2 + 1))) := by
  intro x y z
  have h1 : (x ^ 2 - y ^ 2) / (2 * x ^ 2 + 1) = 1 / 2 - (1 + 2 * y ^ 2) / (2 * (2 * x ^ 2 + 1)) := by
    field_simp
    ring
  have h2 : (y ^ 2 - z ^ 2) / (2 * y ^ 2 + 1) = 1 / 2 - (1 + 2 * z ^ 2) / (2 * (2 * y ^ 2 + 1)) := by
    field_simp
    ring
  have h3 : (z ^ 2 - x ^ 2) / (2 * z ^ 2 + 1) = 1 / 2 - (1 + 2 * x ^ 2) / (2 * (2 * z ^ 2 + 1)) := by
    field_simp
    ring
  rw [h1, h2, h3]
  ring
example (x y z : ℝ) : (∀ x y z : ℝ, (x^2 - y^2) / (2 * x^2 + 1) + (y^2 - z^2) / (2 * y^2 + 1) + (z^2 - x^2) / (2 * z^2 + 1) = 3 / 2 - ((1 + 2 * y^2) / (2 * (2 * x^2 + 1)) + (1 + 2 * z^2) / (2 * (2 * y^2 + 1)) + (1 + 2 * x^2) / (2 * (2 * z^2 + 1)))) := @DtrLemma64 x y z
#print axioms DtrLemma64
end S2Run_F2339_on1_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2339_on1_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2339_on1_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2339_off0_4_2_lemma
theorem DtrLemma42 (x y z : ℝ) : ∀ a b : ℝ, (a ^ 2 - b ^ 2) / (2 * a ^ 2 + 1) = 1 / 2 - (b ^ 2 + 1 / 2) / (2 * a ^ 2 + 1) := by
  intro a b
  have h : 0 < 2 * a ^ 2 + 1 := by positivity
  field_simp [ne_of_gt h]
  ring
example (x y z : ℝ) : (∀ a b : ℝ, (a ^ 2 - b ^ 2) / (2 * a ^ 2 + 1) = 1 / 2 - (b ^ 2 + 1 / 2) / (2 * a ^ 2 + 1)) := @DtrLemma42 x y z
#print axioms DtrLemma42
end S2Run_F2339_off0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2339_off0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2339_off0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2339_off0_5_3_lemma
theorem DtrLemma53 (x y z : ℝ) : (1 ^ 2 - 0 ^ 2) / (2 * 1 ^ 2 + 1) + (0 ^ 2 - 2 ^ 2) / (2 * 0 ^ 2 + 1) + (2 ^ 2 - 1 ^ 2) / (2 * 2 ^ 2 + 1) = 2 / 3 := by
  norm_num
example (x y z : ℝ) : ((1 ^ 2 - 0 ^ 2) / (2 * 1 ^ 2 + 1) + (0 ^ 2 - 2 ^ 2) / (2 * 0 ^ 2 + 1) + (2 ^ 2 - 1 ^ 2) / (2 * 2 ^ 2 + 1) = 2 / 3) := @DtrLemma53 x y z
#print axioms DtrLemma53
end S2Run_F2339_off0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2339_off0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2339_off0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2339_off0_6_3_lemma
theorem DtrLemma63 (x y z : ℝ) : (1 ^ 2 - 0 ^ 2) / (2 * 1 ^ 2 + 1) + (0 ^ 2 - 2 ^ 2) / (2 * 0 ^ 2 + 1) + (2 ^ 2 - 1 ^ 2) / (2 * 2 ^ 2 + 1) = 2 / 3 := by
  norm_num
example (x y z : ℝ) : ((1 ^ 2 - 0 ^ 2) / (2 * 1 ^ 2 + 1) + (0 ^ 2 - 2 ^ 2) / (2 * 0 ^ 2 + 1) + (2 ^ 2 - 1 ^ 2) / (2 * 2 ^ 2 + 1) = 2 / 3) := @DtrLemma63 x y z
#print axioms DtrLemma63
end S2Run_F2339_off0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2339_off0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2339_off0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2339_on2_4_1_lemma
theorem DtrLemma41 (x y z : ℝ) : ∀ x y : ℝ, (x ^ 2 - y ^ 2) / (2 * x ^ 2 + 1) = 1 / 2 - (2 * y ^ 2 + 1) / (2 * (2 * x ^ 2 + 1)) := by
  intro x y
  have hx : 2 * x ^ 2 + 1 ≠ 0 := ne_of_gt (by positivity)
  field_simp [hx]
  ring
example (x y z : ℝ) : (∀ x y : ℝ, (x ^ 2 - y ^ 2) / (2 * x ^ 2 + 1) = 1 / 2 - (2 * y ^ 2 + 1) / (2 * (2 * x ^ 2 + 1))) := @DtrLemma41 x y z
#print axioms DtrLemma41
end S2Run_F2339_on2_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2339_on2_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2339_on2_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2339_on2_6_3_lemma
theorem DtrLemma63 (x y z : ℝ) : ∀ x y z : ℝ, ((2 * y ^ 2 + 1) / (2 * x ^ 2 + 1)) * ((2 * z ^ 2 + 1) / (2 * y ^ 2 + 1)) * ((2 * x ^ 2 + 1) / (2 * z ^ 2 + 1)) = 1 := by
  intro x y z
  have hx : 2 * x ^ 2 + 1 ≠ 0 := by positivity
  have hy : 2 * y ^ 2 + 1 ≠ 0 := by positivity
  have hz : 2 * z ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  <;> ring
example (x y z : ℝ) : (∀ x y z : ℝ, ((2 * y ^ 2 + 1) / (2 * x ^ 2 + 1)) * ((2 * z ^ 2 + 1) / (2 * y ^ 2 + 1)) * ((2 * x ^ 2 + 1) / (2 * z ^ 2 + 1)) = 1) := @DtrLemma63 x y z
#print axioms DtrLemma63
end S2Run_F2339_on2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2339_on2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2339_on2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2339_off2_4_3_lemma
theorem DtrLemma43 (x y z : ℝ) : 0 ≤ (x ^ 2 - y ^ 2) ^ 2 + (y ^ 2 - z ^ 2) ^ 2 + (z ^ 2 - x ^ 2) ^ 2 := by
  positivity
example (x y z : ℝ) : (0 ≤ (x ^ 2 - y ^ 2) ^ 2 + (y ^ 2 - z ^ 2) ^ 2 + (z ^ 2 - x ^ 2) ^ 2) := @DtrLemma43 x y z
#print axioms DtrLemma43
end S2Run_F2339_off2_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2339_off2_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2339_off2_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2339_off2_4_4_lemma
theorem DtrLemma44 (x y z : ℝ) : 2 * x ^ 2 + 1 > 0 ∧ 2 * y ^ 2 + 1 > 0 ∧ 2 * z ^ 2 + 1 > 0 := by
  constructor
  · nlinarith [sq_nonneg x]
  constructor
  · nlinarith [sq_nonneg y]
  · nlinarith [sq_nonneg z]
example (x y z : ℝ) : (2 * x ^ 2 + 1 > 0 ∧ 2 * y ^ 2 + 1 > 0 ∧ 2 * z ^ 2 + 1 > 0) := @DtrLemma44 x y z
#print axioms DtrLemma44
end S2Run_F2339_off2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2339_off2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2339_off2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2339_off2_5_3_lemma
theorem DtrLemma53 (x y z : ℝ) : (1:ℝ) - 2 / 3 + (2 - 3) / 5 + (3 - 1) / 7 > 0 := by
  norm_num
example (x y z : ℝ) : ((1:ℝ) - 2 / 3 + (2 - 3) / 5 + (3 - 1) / 7 > 0) := @DtrLemma53 x y z
#print axioms DtrLemma53
end S2Run_F2339_off2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2339_off2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2339_off2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2339_off2_6_3_lemma
theorem DtrLemma63 (x y z : ℝ) : (1:ℝ) - 2 / 3 + (2 - 3) / 5 + (3 - 1) / 7 > 0 := by
  norm_num
example (x y z : ℝ) : ((1:ℝ) - 2 / 3 + (2 - 3) / 5 + (3 - 1) / 7 > 0) := @DtrLemma63 x y z
#print axioms DtrLemma63
end S2Run_F2339_off2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2339_off2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2339_off2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2339_off2_6_4_lemma
theorem DtrLemma64 (x y z : ℝ) : (x ^ 2 - y ^ 2) * (2 * y ^ 2 + 1) * (2 * z ^ 2 + 1) + (y ^ 2 - z ^ 2) * (2 * z ^ 2 + 1) * (2 * x ^ 2 + 1) + (z ^ 2 - x ^ 2) * (2 * x ^ 2 + 1) * (2 * y ^ 2 + 1) = 12 * x ^ 2 * y ^ 2 * z ^ 2 - 4 * (y ^ 4 * z ^ 2 + x ^ 2 * z ^ 4 + x ^ 4 * y ^ 2) + 2 * (x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2) - 2 * (x ^ 4 + y ^ 4 + z ^ 4) := by
  ring
example (x y z : ℝ) : ((x ^ 2 - y ^ 2) * (2 * y ^ 2 + 1) * (2 * z ^ 2 + 1) + (y ^ 2 - z ^ 2) * (2 * z ^ 2 + 1) * (2 * x ^ 2 + 1) + (z ^ 2 - x ^ 2) * (2 * x ^ 2 + 1) * (2 * y ^ 2 + 1) = 12 * x ^ 2 * y ^ 2 * z ^ 2 - 4 * (y ^ 4 * z ^ 2 + x ^ 2 * z ^ 4 + x ^ 4 * y ^ 2) + 2 * (x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2) - 2 * (x ^ 4 + y ^ 4 + z ^ 4)) := @DtrLemma64 x y z
#print axioms DtrLemma64
end S2Run_F2339_off2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2339_off2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2339_off2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2339_off4_6_1_lemma
theorem DtrLemma61 (x y z : ℝ) : ((x^2+y^2)*(y^2+z^2)*(z^2+x^2)+x^2*y^2*z^2+2*(x^2*y^2+y^2*z^2+z^2*x^2))/(2*(2*x^2+1)*(2*y^2+1)*(2*z^2+1)) ≥ 0 := by
  apply div_nonneg
  · positivity
  · positivity
example (x y z : ℝ) : (((x^2+y^2)*(y^2+z^2)*(z^2+x^2)+x^2*y^2*z^2+2*(x^2*y^2+y^2*z^2+z^2*x^2))/(2*(2*x^2+1)*(2*y^2+1)*(2*z^2+1)) ≥ 0) := @DtrLemma61 x y z
#print axioms DtrLemma61
end S2Run_F2339_off4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2339_off4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2339_off4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2339_off4_6_3_lemma
theorem DtrLemma63 (x y z : ℝ) : 2 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) ≤ x ^ 4 + y ^ 4 + z ^ 4 + (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) := by
  nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (y ^ 2 - z ^ 2), sq_nonneg (z ^ 2 - x ^ 2)]
example (x y z : ℝ) : (2 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) ≤ x ^ 4 + y ^ 4 + z ^ 4 + (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2)) := @DtrLemma63 x y z
#print axioms DtrLemma63
end S2Run_F2339_off4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2339_off4_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2339_off4_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5129_on2_4_4_lemma
theorem DtrLemma44 (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : ∀ (n k : ℕ), k ^ 2 = 2 * n + 1 → k % 2 = 1 := by
  intro n k hk
  have h := congrArg (fun x : ℕ => x % 2) hk
  simp [Nat.pow_mod] at h
  have hk2 : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hk2 with h0 | h1
  · simp [h0] at h
  · exact h1
example (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : (∀ (n k : ℕ), k ^ 2 = 2 * n + 1 → k % 2 = 1) := @DtrLemma44 n hn h1 h2
#print axioms DtrLemma44
end S2Run_F5129_on2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5129_on2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5129_on2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5129_on2_6_2_lemma
theorem DtrLemma44 (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : ∀ (n k : ℕ), k ^ 2 = 2 * n + 1 → k % 2 = 1 := by
  intro n k hk
  have h := congrArg (fun x : ℕ => x % 2) hk
  simp [Nat.pow_mod] at h
  have hk2 : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hk2 with h0 | h1
  · simp [h0] at h
  · exact h1
theorem DtrLemma62 (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : ∀ (n k : ℕ), k ^ 2 = 2 * n + 1 → k % 2 = 1 := by
  exact (@DtrLemma44 n hn h1 h2)
example (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : (∀ (n k : ℕ), k ^ 2 = 2 * n + 1 → k % 2 = 1) := @DtrLemma62 n hn h1 h2
#print axioms DtrLemma62
end S2Run_F5129_on2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5129_on2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F5129_on2_6_2_lemma.DtrLemma44".toName]
  logInfo ("S2PASS/F5129_on2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5129_off2_4_3_lemma
theorem DtrLemma43 (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : ∃ t, n = 4 * t := by
  obtain ⟨k, hk⟩ := h1
  have ho : Odd k := by
    rcases Nat.even_or_odd k with ⟨a, ha⟩ | h
    · rw [ha] at hk
      have h' : 4 * a ^ 2 = 2 * n + 1 := by nlinarith [hk]
      omega
    · exact h
  obtain ⟨a, ha⟩ := ho
  rw [ha] at hk
  have hn' : n = 2 * a * (a + 1) := by nlinarith [hk]
  rcases Nat.even_or_odd a with ⟨b, hb⟩ | ⟨b, hb⟩
  · refine ⟨b * (2 * b + 1), ?_⟩
    rw [hn', hb]
    ring
  · refine ⟨(b + 1) * (2 * b + 1), ?_⟩
    rw [hn', hb]
    ring
example (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : (∃ t, n = 4 * t) := @DtrLemma43 n hn h1 h2
#print axioms DtrLemma43
end S2Run_F5129_off2_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5129_off2_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5129_off2_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5129_off2_5_3_lemma
theorem DtrLemma53 (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : ∃ t, n = 4 * t := by
  obtain ⟨k, hk⟩ := h1
  have ho : Odd k := by
    rcases Nat.even_or_odd k with ⟨a, ha⟩ | h
    · rw [ha] at hk
      have h' : 4 * a ^ 2 = 2 * n + 1 := by nlinarith [hk]
      omega
    · exact h
  obtain ⟨a, ha⟩ := ho
  rw [ha] at hk
  have hn' : n = 2 * a * (a + 1) := by nlinarith [hk]
  rcases Nat.even_or_odd a with ⟨b, hb⟩ | ⟨b, hb⟩
  · refine ⟨b * (2 * b + 1), ?_⟩
    rw [hn', hb]
    ring
  · refine ⟨(b + 1) * (2 * b + 1), ?_⟩
    rw [hn', hb]
    ring
example (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : (∃ t, n = 4 * t) := @DtrLemma53 n hn h1 h2
#print axioms DtrLemma53
end S2Run_F5129_off2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5129_off2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5129_off2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5129_off2_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : n % 2 = 0 := by
  rcases h1 with ⟨k, hk⟩
  rcases h2 with ⟨m, hm⟩
  have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  have hm4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  have hkmod := congrArg (fun x : ℕ => x % 4) hk
  have hmmod := congrArg (fun x : ℕ => x % 4) hm
  rcases hk4 with h | h | h | h <;>
    rcases hm4 with g | g | g | g <;>
      simp [Nat.pow_mod, Nat.mul_mod, Nat.add_mod, h, g] at hkmod hmmod <;> omega
example (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : (n % 2 = 0) := @DtrLemma62 n hn h1 h2
#print axioms DtrLemma62
end S2Run_F5129_off2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5129_off2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5129_off2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5129_off2_6_3_lemma
theorem DtrLemma63 (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : ∃ t, n = 4 * t := by
  obtain ⟨k, hk⟩ := h1
  have ho : Odd k := by
    rcases Nat.even_or_odd k with ⟨a, ha⟩ | h
    · rw [ha] at hk
      have h' : 4 * a ^ 2 = 2 * n + 1 := by nlinarith [hk]
      omega
    · exact h
  obtain ⟨a, ha⟩ := ho
  rw [ha] at hk
  have hn' : n = 2 * a * (a + 1) := by nlinarith [hk]
  rcases Nat.even_or_odd a with ⟨b, hb⟩ | ⟨b, hb⟩
  · refine ⟨b * (2 * b + 1), ?_⟩
    rw [hn', hb]
    ring
  · refine ⟨(b + 1) * (2 * b + 1), ?_⟩
    rw [hn', hb]
    ring
example (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : (∃ t, n = 4 * t) := @DtrLemma63 n hn h1 h2
#print axioms DtrLemma63
end S2Run_F5129_off2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5129_off2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5129_off2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5129_off0_4_3_lemma
theorem DtrLemma43 (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : 2 ∣ n := by
  rcases h1 with ⟨k, hk⟩
  rcases Nat.even_or_odd k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · ring_nf at hk
    omega
  · refine ⟨a * (a + 1), ?_⟩
    nlinarith [hk]
example (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : (2 ∣ n) := @DtrLemma43 n hn h1 h2
#print axioms DtrLemma43
end S2Run_F5129_off0_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5129_off0_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5129_off0_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5129_off0_6_3_lemma
theorem DtrLemma63 (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : n ≠ 0 → 2 ∣ n → ∃ t, n = 2 * t := by
  intro hn h
  exact h
example (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : (n ≠ 0 → 2 ∣ n → ∃ t, n = 2 * t) := @DtrLemma63 n hn h1 h2
#print axioms DtrLemma63
end S2Run_F5129_off0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5129_off0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5129_off0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5129_on3_4_2_lemma
theorem DtrLemma42 (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : ∀ n : ℕ, (∃ k, k^2 = 2 * n + 1) → (∃ m, m^2 = 3 * n + 1) → Even n := by
  intro n h1 h2
  obtain ⟨k, hk⟩ := h1
  have hsq : k ^ 2 % 2 = 1 := by
    rw [hk]
    omega
  have hkmod : k % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [pow_two, Nat.mul_mod, h] at hsq
      norm_num at hsq
    · exact h
  obtain ⟨a, ha⟩ : ∃ a, k = 2 * a + 1 := ⟨k / 2, by omega⟩
  have heq : n = 2 * (a * (a + 1)) := by
    nlinarith [hk, ha]
  exact ⟨a * (a + 1), by omega⟩
example (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : (∀ n : ℕ, (∃ k, k^2 = 2 * n + 1) → (∃ m, m^2 = 3 * n + 1) → Even n) := @DtrLemma42 n hn h1 h2
#print axioms DtrLemma42
end S2Run_F5129_on3_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5129_on3_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5129_on3_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5129_on3_5_2_lemma
theorem DtrLemma52 (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : ∀ n : ℕ, (∃ k, k^2 = 2 * n + 1) → Even n := by
  intro n h1
  obtain ⟨k, hk⟩ := h1
  have hkmod : k % 2 = 1 := by
    have hsq : k ^ 2 % 2 = 1 := by rw [hk]; omega
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [pow_two, Nat.mul_mod, h] at hsq
      norm_num at hsq
    · exact h
  obtain ⟨a, ha⟩ : ∃ a, k = 2 * a + 1 := ⟨k / 2, by omega⟩
  have heq : n = 2 * (a * (a + 1)) := by nlinarith [hk, ha]
  exact ⟨a * (a + 1), by omega⟩
example (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : (∀ n : ℕ, (∃ k, k^2 = 2 * n + 1) → Even n) := @DtrLemma52 n hn h1 h2
#print axioms DtrLemma52
end S2Run_F5129_on3_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5129_on3_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5129_on3_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5129_on3_5_4_lemma
theorem DtrLemma54 (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : Nat.Prime 28603 := by
  norm_num [Nat.Prime]
example (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : (Nat.Prime 28603) := @DtrLemma54 n hn h1 h2
#print axioms DtrLemma54
end S2Run_F5129_on3_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5129_on3_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5129_on3_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5129_on3_6_1_lemma
theorem DtrLemma52 (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : ∀ n : ℕ, (∃ k, k^2 = 2 * n + 1) → Even n := by
  intro n h1
  obtain ⟨k, hk⟩ := h1
  have hkmod : k % 2 = 1 := by
    have hsq : k ^ 2 % 2 = 1 := by rw [hk]; omega
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [pow_two, Nat.mul_mod, h] at hsq
      norm_num at hsq
    · exact h
  obtain ⟨a, ha⟩ : ∃ a, k = 2 * a + 1 := ⟨k / 2, by omega⟩
  have heq : n = 2 * (a * (a + 1)) := by nlinarith [hk, ha]
  exact ⟨a * (a + 1), by omega⟩
theorem DtrLemma61 (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : Even n := by
  exact (@DtrLemma52 n hn h1 h2) n h1
example (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : (Even n) := @DtrLemma61 n hn h1 h2
#print axioms DtrLemma61
end S2Run_F5129_on3_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5129_on3_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F5129_on3_6_1_lemma.DtrLemma52".toName]
  logInfo ("S2PASS/F5129_on3_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5129_on3_6_2_lemma
theorem DtrLemma42 (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : ∀ n : ℕ, (∃ k, k^2 = 2 * n + 1) → (∃ m, m^2 = 3 * n + 1) → Even n := by
  intro n h1 h2
  obtain ⟨k, hk⟩ := h1
  have hsq : k ^ 2 % 2 = 1 := by
    rw [hk]
    omega
  have hkmod : k % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [pow_two, Nat.mul_mod, h] at hsq
      norm_num at hsq
    · exact h
  obtain ⟨a, ha⟩ : ∃ a, k = 2 * a + 1 := ⟨k / 2, by omega⟩
  have heq : n = 2 * (a * (a + 1)) := by
    nlinarith [hk, ha]
  exact ⟨a * (a + 1), by omega⟩
theorem DtrLemma62 (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : Even n := by
  exact (@DtrLemma42 n hn h1 h2) n h1 h2
example (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : (Even n) := @DtrLemma62 n hn h1 h2
#print axioms DtrLemma62
end S2Run_F5129_on3_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5129_on3_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F5129_on3_6_2_lemma.DtrLemma42".toName]
  logInfo ("S2PASS/F5129_on3_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5129_on3_6_3_lemma
theorem DtrLemma52 (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : ∀ n : ℕ, (∃ k, k^2 = 2 * n + 1) → Even n := by
  intro n h1
  obtain ⟨k, hk⟩ := h1
  have hkmod : k % 2 = 1 := by
    have hsq : k ^ 2 % 2 = 1 := by rw [hk]; omega
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [pow_two, Nat.mul_mod, h] at hsq
      norm_num at hsq
    · exact h
  obtain ⟨a, ha⟩ : ∃ a, k = 2 * a + 1 := ⟨k / 2, by omega⟩
  have heq : n = 2 * (a * (a + 1)) := by nlinarith [hk, ha]
  exact ⟨a * (a + 1), by omega⟩
theorem DtrLemma63 (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : Even n := by
  exact (@DtrLemma52 n hn h1 h2) n h1
example (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : (Even n) := @DtrLemma63 n hn h1 h2
#print axioms DtrLemma63
end S2Run_F5129_on3_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5129_on3_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F5129_on3_6_3_lemma.DtrLemma52".toName]
  logInfo ("S2PASS/F5129_on3_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5129_on3_6_4_lemma
theorem DtrLemma64 (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : Nat.Prime 28603 := by
  norm_num [Nat.Prime]
example (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : (Nat.Prime 28603) := @DtrLemma64 n hn h1 h2
#print axioms DtrLemma64
end S2Run_F5129_on3_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5129_on3_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5129_on3_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1517_off4_5_3_lemma
theorem DtrLemma53 (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : n.choose 6 = 6 * n.choose 3 := by
  simpa [Set.ncard_eq_toFinset_card', Set.toFinset_setOf, Finset.card_filter] using h
example (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : (n.choose 6 = 6 * n.choose 3) := @DtrLemma53 n hn h
#print axioms DtrLemma53
end S2Run_F1517_off4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1517_off4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1517_off4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1517_off4_6_1_lemma
theorem DtrLemma61 (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : (n : ℤ) - 5 ≥ 1 := by
  have hn' : (6 : ℤ) ≤ n := by exact_mod_cast hn
  linarith
example (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : ((n : ℤ) - 5 ≥ 1) := @DtrLemma61 n hn h
#print axioms DtrLemma61
end S2Run_F1517_off4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1517_off4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1517_off4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1517_off4_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : ∀ n : ℕ, n ≥ 6 → n.choose 6 = 6 * n.choose 3 → (n - 3) * (n - 4) * (n - 5) = 720 := by
  intro n hn hc
  have r5 : 6 * n.choose 6 = n.choose 5 * (n - 5) := by
    have h1 := Nat.choose_mul_succ_eq n 5
    have h2 := Nat.choose_succ_right_eq n 5
    nlinarith
  have r4 : 5 * n.choose 5 = n.choose 4 * (n - 4) := by
    have h1 := Nat.choose_mul_succ_eq n 4
    have h2 := Nat.choose_succ_right_eq n 4
    nlinarith
  have r3 : 4 * n.choose 4 = n.choose 3 * (n - 3) := by
    have h1 := Nat.choose_mul_succ_eq n 3
    have h2 := Nat.choose_succ_right_eq n 3
    nlinarith
  have e1 := congrArg (fun x : ℕ => 5 * x) r5
  have e2 := congrArg (fun x : ℕ => x * (n - 5)) r4
  have e3 : 30 * n.choose 6 = n.choose 4 * ((n - 4) * (n - 5)) := by
    nlinarith
  have e4 := congrArg (fun x : ℕ => 4 * x) e3
  have e5 := congrArg (fun x : ℕ => x * ((n - 4) * (n - 5))) r3
  have e6 : 120 * n.choose 6 = n.choose 3 * ((n - 3) * ((n - 4) * (n - 5))) := by
    nlinarith
  have hp : 0 < n.choose 3 := Nat.choose_pos (by omega)
  apply Nat.mul_left_cancel hp
  nlinarith
example (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : (∀ n : ℕ, n ≥ 6 → n.choose 6 = 6 * n.choose 3 → (n - 3) * (n - 4) * (n - 5) = 720) := @DtrLemma62 n hn h
#print axioms DtrLemma62
end S2Run_F1517_off4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1517_off4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1517_off4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1517_off4_6_3_lemma
theorem DtrLemma63 (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : n.choose 6 = 6 * n.choose 3 := by
  simpa [Set.ncard_eq_toFinset_card', Set.toFinset_setOf, Finset.card_filter] using h
example (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : (n.choose 6 = 6 * n.choose 3) := @DtrLemma63 n hn h
#print axioms DtrLemma63
end S2Run_F1517_off4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1517_off4_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1517_off4_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1517_off0_4_4_lemma
theorem DtrLemma44 (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : (n : ℤ) → n ≥ 6 → (n - 3) * (n - 4) * (n - 5) = 720 → n = 13 := by
  intro n hn hp
  have hq : 0 < n ^ 2 + n + 60 := by nlinarith [sq_nonneg (n + 1 / 2)]
  have hz : (n - 13) * (n ^ 2 + n + 60) = 0 := by nlinarith [hp]
  have h13 : n - 13 = 0 := (mul_eq_zero.mp hz).resolve_right (ne_of_gt hq)
  linarith
example (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : ((n : ℤ) → n ≥ 6 → (n - 3) * (n - 4) * (n - 5) = 720 → n = 13) := @DtrLemma44 n hn h
#print axioms DtrLemma44
end S2Run_F1517_off0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1517_off0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1517_off0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1517_off0_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : (m : ℤ) → ((m + 1) * (m + 2) * (m + 3) - 720) * (m + 4) * (m + 5) * (m + 6) = (m - 7) * (m * m + 13 * m + 102) * (m + 4) * (m + 5) * (m + 6) := by
  intro m
  ring
example (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : ((m : ℤ) → ((m + 1) * (m + 2) * (m + 3) - 720) * (m + 4) * (m + 5) * (m + 6) = (m - 7) * (m * m + 13 * m + 102) * (m + 4) * (m + 5) * (m + 6)) := @DtrLemma62 n hn h
#print axioms DtrLemma62
end S2Run_F1517_off0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1517_off0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1517_off0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1517_on1_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : (n : ℤ) ^ 3 - 12 * (n : ℤ) ^ 2 + 47 * (n : ℤ) - 780 = ((n : ℤ) - 13) * ((n : ℤ) ^ 2 + (n : ℤ) + 60) := by
  ring
example (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : ((n : ℤ) ^ 3 - 12 * (n : ℤ) ^ 2 + 47 * (n : ℤ) - 780 = ((n : ℤ) - 13) * ((n : ℤ) ^ 2 + (n : ℤ) + 60)) := @DtrLemma62 n hn h
#print axioms DtrLemma62
end S2Run_F1517_on1_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1517_on1_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1517_on1_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1517_on0_5_2_lemma
theorem DtrLemma52 (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : (n : ℕ) → n ≥ 6 → (n - 3) * (n - 4) * (n - 5) = 720 → n ≥ 13 := by
  intro n hn hp
  by_contra hlt
  have h1 : n - 3 ≤ 9 := by omega
  have h2 : n - 4 ≤ 8 := by omega
  have h3 : n - 5 ≤ 7 := by omega
  have h12 : (n - 3) * (n - 4) ≤ 9 * 8 := Nat.mul_le_mul h1 h2
  have h123 : (n - 3) * (n - 4) * (n - 5) ≤ 9 * 8 * 7 := Nat.mul_le_mul h12 h3
  omega
example (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : ((n : ℕ) → n ≥ 6 → (n - 3) * (n - 4) * (n - 5) = 720 → n ≥ 13) := @DtrLemma52 n hn h
#print axioms DtrLemma52
end S2Run_F1517_on0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1517_on0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1517_on0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1517_on2_4_1_lemma
theorem DtrLemma41 (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : {s : Finset (Fin n) | s.card = 6}.ncard = n.choose 6 ∧ {s : Finset (Fin n) | s.card = 3}.ncard = n.choose 3 := by
  constructor <;>
    simp [Set.ncard_eq_toFinset_card', Set.toFinset_setOf, Finset.card_powersetCard]
example (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : ({s : Finset (Fin n) | s.card = 6}.ncard = n.choose 6 ∧ {s : Finset (Fin n) | s.card = 3}.ncard = n.choose 3) := @DtrLemma41 n hn h
#print axioms DtrLemma41
end S2Run_F1517_on2_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1517_on2_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1517_on2_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1517_on2_5_2_lemma
theorem DtrLemma52 (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : n ≥ 6 := by
  exact hn
example (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : (n ≥ 6) := @DtrLemma52 n hn h
#print axioms DtrLemma52
end S2Run_F1517_on2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1517_on2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1517_on2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1517_on2_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : n ≥ 6 := by
  exact hn
example (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : (n ≥ 6) := @DtrLemma62 n hn h
#print axioms DtrLemma62
end S2Run_F1517_on2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1517_on2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1517_on2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1517_on4_5_4_lemma
theorem DtrLemma54 (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : n.choose 6 = 6 * n.choose 3 := by
  have heq6 : {s : Finset (Fin n) | s.card = 6} =
      (Finset.univ.powersetCard 6 : Finset (Finset (Fin n))) := by
    ext s
    simp
  have heq3 : {s : Finset (Fin n) | s.card = 3} =
      (Finset.univ.powersetCard 3 : Finset (Finset (Fin n))) := by
    ext s
    simp
  rw [heq6, heq3] at h
  simpa using h
example (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : (n.choose 6 = 6 * n.choose 3) := @DtrLemma54 n hn h
#print axioms DtrLemma54
end S2Run_F1517_on4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1517_on4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1517_on4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1517_on4_6_1_lemma
theorem DtrLemma54 (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : n.choose 6 = 6 * n.choose 3 := by
  have heq6 : {s : Finset (Fin n) | s.card = 6} =
      (Finset.univ.powersetCard 6 : Finset (Finset (Fin n))) := by
    ext s
    simp
  have heq3 : {s : Finset (Fin n) | s.card = 3} =
      (Finset.univ.powersetCard 3 : Finset (Finset (Fin n))) := by
    ext s
    simp
  rw [heq6, heq3] at h
  simpa using h
theorem DtrLemma61 (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : n.choose 6 = 6 * n.choose 3 := by
  exact (@DtrLemma54 n hn h)
example (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : (n.choose 6 = 6 * n.choose 3) := @DtrLemma61 n hn h
#print axioms DtrLemma61
end S2Run_F1517_on4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1517_on4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F1517_on4_6_1_lemma.DtrLemma54".toName]
  logInfo ("S2PASS/F1517_on4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1517_on4_6_4_lemma
theorem DtrLemma64 (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : (n : ℤ) ≥ 6 → ((n : ℤ) - 3) * ((n : ℤ) - 4) * ((n : ℤ) - 5) = 720 → n = 13 := by
  intro hn hp
  have hn' : (n : ℤ) ≥ 6 := by exact_mod_cast hn
  let k : ℤ := (n : ℤ) - 3
  have hk : k ≥ 3 := by dsimp [k]; linarith
  have hp' : k * (k - 1) * (k - 2) = 720 := by
    dsimp [k]
    convert hp using 1 <;> ring
  have hf : (k - 10) * (k ^ 2 + 7 * k + 72) = 0 := by
    nlinarith [hp']
  have hq : 0 < k ^ 2 + 7 * k + 72 := by
    nlinarith [sq_nonneg k]
  have hk10 : k = 10 := by
    rcases mul_eq_zero.mp hf with h | h
    · linarith
    · linarith
  dsimp [k] at hk10
  omega
example (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : ((n : ℤ) ≥ 6 → ((n : ℤ) - 3) * ((n : ℤ) - 4) * ((n : ℤ) - 5) = 720 → n = 13) := @DtrLemma64 n hn h
#print axioms DtrLemma64
end S2Run_F1517_on4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1517_on4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1517_on4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1517_off2_5_2_lemma
theorem DtrLemma52 (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : ∀ m : ℕ, 0 < m ^ 2 + 13 * m + 102 := by
  intro m
  nlinarith [sq_nonneg (m + 6)]
example (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : (∀ m : ℕ, 0 < m ^ 2 + 13 * m + 102) := @DtrLemma52 n hn h
#print axioms DtrLemma52
end S2Run_F1517_off2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1517_off2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1517_off2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1517_off2_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : ∀ m : ℕ, 0 < m ^ 2 + 13 * m + 102 := by
  intro m
  nlinarith [sq_nonneg (m + 6)]
example (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : (∀ m : ℕ, 0 < m ^ 2 + 13 * m + 102) := @DtrLemma62 n hn h
#print axioms DtrLemma62
end S2Run_F1517_off2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1517_off2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1517_off2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_on2_6_3_lemma
theorem DtrLemma63 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ c : ℝ, c * c + c = 0 → c = 0 ∨ c = -1 := by
  intro c hc
  have hf : (c + 1) * c = 0 := by nlinarith
  rcases mul_eq_zero.mp hf with h | h
  · right
    linarith
  · left
    linarith
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ c : ℝ, c * c + c = 0 → c = 0 ∨ c = -1) := @DtrLemma63 f h
#print axioms DtrLemma63
end S2Run_F2453_on2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_on2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_on2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_off4_5_1_lemma
theorem DtrLemma51 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) (y : ℝ), (y + 1) * f 0 + f (f y) = y := by
  intro f h y
  simpa using h 0 y
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) (y : ℝ), (y + 1) * f 0 + f (f y) = y) := @DtrLemma51 f h
#print axioms DtrLemma51
end S2Run_F2453_off4_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_off4_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_off4_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_off4_5_3_lemma
theorem DtrLemma53 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ (f : ℝ → ℝ), (∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) → ∀ y, (y + 1) * f 0 + f (f y) = y := by
  intro f h y
  simpa using h 0 y
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ (f : ℝ → ℝ), (∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) → ∀ y, (y + 1) * f 0 + f (f y) = y) := @DtrLemma53 f h
#print axioms DtrLemma53
end S2Run_F2453_off4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_off4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_off4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_off4_6_1_lemma
theorem DtrLemma61 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) (y : ℝ), (y + 1) * f 0 + f (f y) = y := by
  intro f h y
  simpa using h 0 y
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) (y : ℝ), (y + 1) * f 0 + f (f y) = y) := @DtrLemma61 f h
#print axioms DtrLemma61
end S2Run_F2453_off4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_off4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_off4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_off4_6_2_lemma
theorem DtrLemma62 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ a : ℝ, a * a = 1 → a * a = a → a = 1 := by
  intro a ha hb
  nlinarith
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ a : ℝ, a * a = 1 → a * a = a → a = 1) := @DtrLemma62 f h
#print axioms DtrLemma62
end S2Run_F2453_off4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_off4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_off4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_on4_4_4_lemma
theorem DtrLemma44 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ b : ℝ, b * b = 1 → (1 - b) * b = 0 → b = 1 := by
  intro b hb h
  nlinarith
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ b : ℝ, b * b = 1 → (1 - b) * b = 0 → b = 1) := @DtrLemma44 f h
#print axioms DtrLemma44
end S2Run_F2453_on4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_on4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_on4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_on4_6_2_lemma
theorem DtrLemma62 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ a : ℝ, a * a = 1 → a * a = a → a = 1 := by
  intro a ha hb
  nlinarith
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ a : ℝ, a * a = 1 → a * a = a → a = 1) := @DtrLemma62 f h
#print axioms DtrLemma62
end S2Run_F2453_on4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_on4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_on4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_on0_4_2_lemma
theorem DtrLemma42 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ a : ℝ, a * a = 1 → a * a = a → a = 1 := by
  intro a ha hb
  nlinarith
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ a : ℝ, a * a = 1 → a * a = a → a = 1) := @DtrLemma42 f h
#print axioms DtrLemma42
end S2Run_F2453_on0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_on0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_on0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_on0_4_4_lemma
theorem DtrLemma44 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ a : ℝ, a * a = 1 → a * a = a → a = 1 := by
  intro a h1 h2
  nlinarith
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ a : ℝ, a * a = 1 → a * a = a → a = 1) := @DtrLemma44 f h
#print axioms DtrLemma44
end S2Run_F2453_on0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_on0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_on0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_on0_5_2_lemma
theorem DtrLemma52 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ a : ℝ, a * a = 1 → a * a = a → a = 1 := by
  intro a ha hb
  nlinarith
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ a : ℝ, a * a = 1 → a * a = a → a = 1) := @DtrLemma52 f h
#print axioms DtrLemma52
end S2Run_F2453_on0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_on0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_on0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_on0_5_3_lemma
theorem DtrLemma53 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ a : ℝ, a * a = 1 → a * a = a → a = 1 := by
  intro a ha hb
  nlinarith
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ a : ℝ, a * a = 1 → a * a = a → a = 1) := @DtrLemma53 f h
#print axioms DtrLemma53
end S2Run_F2453_on0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_on0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_on0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_on0_5_4_lemma
theorem DtrLemma54 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ a : ℝ, a * a = 1 → a * a = a → a = 1 := by
  intro a ha hb
  nlinarith
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ a : ℝ, a * a = 1 → a * a = a → a = 1) := @DtrLemma54 f h
#print axioms DtrLemma54
end S2Run_F2453_on0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_on0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_on0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_on0_6_3_lemma
theorem DtrLemma63 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ a : ℝ, a * a = 1 → a * a = a → a = 1 := by
  intro a ha hb
  nlinarith
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ a : ℝ, a * a = 1 → a * a = a → a = 1) := @DtrLemma63 f h
#print axioms DtrLemma63
end S2Run_F2453_on0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_on0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_on0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_on0_6_4_lemma
theorem DtrLemma64 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ a : ℝ, a * a = 1 → a * a = a → a = 1 := by
  intro a ha hb
  nlinarith
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ a : ℝ, a * a = 1 → a * a = a → a = 1) := @DtrLemma64 f h
#print axioms DtrLemma64
end S2Run_F2453_on0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_on0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_on0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_on1_6_2_lemma
theorem DtrLemma62 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ a : ℝ, a * a = 1 → a * a = a → a = 1 := by
  intro a ha hb
  nlinarith
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ a : ℝ, a * a = 1 → a * a = a → a = 1) := @DtrLemma62 f h
#print axioms DtrLemma62
end S2Run_F2453_on1_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_on1_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_on1_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_off0_4_1_lemma
theorem DtrLemma41 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ y : ℝ, (y + 1) * f 0 + f (f y) = y := by
  intro y
  simpa using h 0 y
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ y : ℝ, (y + 1) * f 0 + f (f y) = y) := @DtrLemma41 f h
#print axioms DtrLemma41
end S2Run_F2453_off0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_off0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_off0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_off0_4_2_lemma
theorem DtrLemma42 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ a : ℝ, a * a = 1 → a * a = a → a = 1 := by
  intro a ha hb
  nlinarith
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ a : ℝ, a * a = 1 → a * a = a → a = 1) := @DtrLemma42 f h
#print axioms DtrLemma42
end S2Run_F2453_off0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_off0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_off0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_off0_4_3_lemma
theorem DtrLemma43 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ a : ℝ, a ≠ 1 → (∀ y : ℝ, (y + 1) * a + a = y) → a = 0 := by
  intro a ha hh
  have h0 := hh 0
  have h1 := hh 1
  have hm := hh (-1)
  norm_num at h0 h1 hm
  linarith
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ a : ℝ, a ≠ 1 → (∀ y : ℝ, (y + 1) * a + a = y) → a = 0) := @DtrLemma43 f h
#print axioms DtrLemma43
end S2Run_F2453_off0_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_off0_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_off0_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_off0_4_4_lemma
theorem DtrLemma44 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ x : ℝ, x + 0 = x := by
  intro x
  exact add_zero x
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ x : ℝ, x + 0 = x) := @DtrLemma44 f h
#print axioms DtrLemma44
end S2Run_F2453_off0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_off0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_off0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_off0_5_2_lemma
theorem DtrLemma52 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ a : ℝ, a * a = 1 → a * a = a → a = 1 := by
  intro a ha hb
  nlinarith
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ a : ℝ, a * a = 1 → a * a = a → a = 1) := @DtrLemma52 f h
#print axioms DtrLemma52
end S2Run_F2453_off0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_off0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_off0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_off0_5_4_lemma
theorem DtrLemma54 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ x : ℝ, x + 0 = x := by
  intro x
  exact add_zero x
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ x : ℝ, x + 0 = x) := @DtrLemma54 f h
#print axioms DtrLemma54
end S2Run_F2453_off0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_off0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_off0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_off0_6_1_lemma
theorem DtrLemma61 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ y : ℝ, (y + 1) * f 0 + f (f y) = y := by
  intro y
  simpa using h 0 y
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ y : ℝ, (y + 1) * f 0 + f (f y) = y) := @DtrLemma61 f h
#print axioms DtrLemma61
end S2Run_F2453_off0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_off0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_off0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_off0_6_3_lemma
theorem DtrLemma63 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ a : ℝ, a * a = 1 → a * a = a → a = 1 := by
  intro a ha hb
  nlinarith
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ a : ℝ, a * a = 1 → a * a = a → a = 1) := @DtrLemma63 f h
#print axioms DtrLemma63
end S2Run_F2453_off0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_off0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_off0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_off2_4_1_lemma
theorem DtrLemma41 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ a : ℝ, a * a = 1 → a ≠ 1 → a = -1 := by
  intro a ha hne
  have hp : (a - 1) * (a + 1) = 0 := by nlinarith [ha]
  rcases mul_eq_zero.mp hp with h | h
  · exact False.elim (hne (by linarith))
  · linarith
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ a : ℝ, a * a = 1 → a ≠ 1 → a = -1) := @DtrLemma41 f h
#print axioms DtrLemma41
end S2Run_F2453_off2_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_off2_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_off2_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_off2_4_4_lemma
theorem DtrLemma44 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ a : ℝ, a + 1 = a → False := by
  intro a ha
  linarith
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ a : ℝ, a + 1 = a → False) := @DtrLemma44 f h
#print axioms DtrLemma44
end S2Run_F2453_off2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_off2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_off2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_off2_5_1_lemma
theorem DtrLemma51 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ a : ℝ, a * a = 0 → a = 0 := by
  intro a ha
  nlinarith [sq_nonneg a]
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ a : ℝ, a * a = 0 → a = 0) := @DtrLemma51 f h
#print axioms DtrLemma51
end S2Run_F2453_off2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_off2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_off2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_off2_5_2_lemma
theorem DtrLemma52 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ a : ℝ, a * a = 1 → a * a = a → a = 1 := by
  intro a ha hb
  nlinarith
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ a : ℝ, a * a = 1 → a * a = a → a = 1) := @DtrLemma52 f h
#print axioms DtrLemma52
end S2Run_F2453_off2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_off2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_off2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_off2_5_4_lemma
theorem DtrLemma54 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ a : ℝ, a + 1 = a → False := by
  intro a ha
  linarith
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ a : ℝ, a + 1 = a → False) := @DtrLemma54 f h
#print axioms DtrLemma54
end S2Run_F2453_off2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_off2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_off2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_off2_6_1_lemma
theorem DtrLemma61 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ a : ℝ, a * a = 0 → a = 0 := by
  intro a ha
  exact mul_self_eq_zero.mp ha
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ a : ℝ, a * a = 0 → a = 0) := @DtrLemma61 f h
#print axioms DtrLemma61
end S2Run_F2453_off2_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_off2_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_off2_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_off2_6_4_lemma
theorem DtrLemma64 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ a : ℝ, a + 1 = a → False := by
  intro a ha
  linarith
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ a : ℝ, a + 1 = a → False) := @DtrLemma64 f h
#print axioms DtrLemma64
end S2Run_F2453_off2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_off2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_off2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_on3_4_4_lemma
theorem DtrLemma44 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ (f : ℝ → ℝ), (∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) → f 0 = 0 → ∀ x, f (f x) = x := by
  intro f h hz x
  have hx := h 0 x
  simpa [hz] using hx
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ (f : ℝ → ℝ), (∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) → f 0 = 0 → ∀ x, f (f x) = x) := @DtrLemma44 f h
#print axioms DtrLemma44
end S2Run_F2453_on3_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_on3_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_on3_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_on3_5_2_lemma
theorem DtrLemma52 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ a : ℝ, a * a = 1 → a * a = a → a = 1 := by
  intro a h1 h2
  nlinarith
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ a : ℝ, a * a = 1 → a * a = a → a = 1) := @DtrLemma52 f h
#print axioms DtrLemma52
end S2Run_F2453_on3_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_on3_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_on3_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_on3_6_2_lemma
theorem DtrLemma62 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ a : ℝ, a * a = 1 → a * a = a → a = 1 := by
  intro a ha hb
  nlinarith
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ a : ℝ, a * a = 1 → a * a = a → a = 1) := @DtrLemma62 f h
#print axioms DtrLemma62
end S2Run_F2453_on3_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_on3_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_on3_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_on3_6_3_lemma
theorem DtrLemma63 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ a : ℝ, a * a = 1 → a * a = a → a = 1 := by
  intro a h1 h2
  nlinarith
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ a : ℝ, a * a = 1 → a * a = a → a = 1) := @DtrLemma63 f h
#print axioms DtrLemma63
end S2Run_F2453_on3_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_on3_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_on3_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0738_off4_5_2_lemma
theorem DtrLemma52 (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : (x.1 * y.2 - x.2 * y.1) ^ 2 ≥ 0 := by
  exact sq_nonneg (x.1 * y.2 - x.2 * y.1)
example (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : ((x.1 * y.2 - x.2 * y.1) ^ 2 ≥ 0) := @DtrLemma52 x y h₀
#print axioms DtrLemma52
end S2Run_F0738_off4_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0738_off4_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0738_off4_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0738_off0_6_4_lemma
theorem DtrLemma64 (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : (x.1 * y.1 + x.2 * y.2 - 1) ^ 2 - (x.1 ^ 2 + x.2 ^ 2 - 1) * (y.1 ^ 2 + y.2 ^ 2 - 1) = (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 - (x.1 * y.2 - x.2 * y.1) ^ 2 := by
  ring
example (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : ((x.1 * y.1 + x.2 * y.2 - 1) ^ 2 - (x.1 ^ 2 + x.2 ^ 2 - 1) * (y.1 ^ 2 + y.2 ^ 2 - 1) = (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 - (x.1 * y.2 - x.2 * y.1) ^ 2) := @DtrLemma64 x y h₀
#print axioms DtrLemma64
end S2Run_F0738_off0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0738_off0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0738_off0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0738_on4_4_1_lemma
theorem DtrLemma41 (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : (x.1 * y.2 - x.2 * y.1) ^ 2 ≤ (y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2 := by
  have hc : (x.1 * (y.1 - x.1) + x.2 * (y.2 - x.2)) ^ 2 ≤
      (x.1 ^ 2 + x.2 ^ 2) * ((y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2) := by
    nlinarith [sq_nonneg (x.1 * (y.2 - x.2) - x.2 * (y.1 - x.1))]
  have hd : 0 ≤ (y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2 := by positivity
  have hm := mul_nonneg (sub_nonneg.mpr h₀) hd
  nlinarith
example (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : ((x.1 * y.2 - x.2 * y.1) ^ 2 ≤ (y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2) := @DtrLemma41 x y h₀
#print axioms DtrLemma41
end S2Run_F0738_on4_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0738_on4_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0738_on4_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0738_on4_4_1_full
theorem DtrGoal (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : (x.1 * y.1 + x.2 * y.2 - 1) ^ 2 ≥ (x.1 ^ 2 + x.2 ^ 2 - 1) * (y.1 ^ 2 + y.2 ^ 2 - 1) := by
  have hc : (x.1 * (y.1 - x.1) + x.2 * (y.2 - x.2)) ^ 2 ≤
      (x.1 ^ 2 + x.2 ^ 2) * ((y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2) := by
    nlinarith [sq_nonneg (x.1 * (y.2 - x.2) - x.2 * (y.1 - x.1))]
  have hd : 0 ≤ (y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2 := by positivity
  have hm := mul_nonneg (sub_nonneg.mpr h₀) hd
  nlinarith
example (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : ((x.1 * y.1 + x.2 * y.2 - 1) ^ 2 ≥ (x.1 ^ 2 + x.2 ^ 2 - 1) * (y.1 ^ 2 + y.2 ^ 2 - 1)) := @DtrGoal x y h₀
#print axioms DtrGoal
end S2Run_F0738_on4_4_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0738_on4_4_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0738_on4_4_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0738_on4_5_4_lemma
theorem DtrLemma54 (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : (x.1 * y.1 + x.2 * y.2 - 1) ^ 2 - (x.1 ^ 2 + x.2 ^ 2 - 1) * (y.1 ^ 2 + y.2 ^ 2 - 1) = (1 - (x.1 * y.1 + x.2 * y.2)) ^ 2 + (1 - (x.1 ^ 2 + x.2 ^ 2)) * (y.1 ^ 2 + y.2 ^ 2 - 1) := by
  ring
example (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : ((x.1 * y.1 + x.2 * y.2 - 1) ^ 2 - (x.1 ^ 2 + x.2 ^ 2 - 1) * (y.1 ^ 2 + y.2 ^ 2 - 1) = (1 - (x.1 * y.1 + x.2 * y.2)) ^ 2 + (1 - (x.1 ^ 2 + x.2 ^ 2)) * (y.1 ^ 2 + y.2 ^ 2 - 1)) := @DtrLemma54 x y h₀
#print axioms DtrLemma54
end S2Run_F0738_on4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0738_on4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0738_on4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0738_on3_5_3_lemma
theorem DtrLemma53 (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : (x.1 * y.1 + x.2 * y.2) ^ 2 ≤ (x.1 ^ 2 + x.2 ^ 2) * (y.1 ^ 2 + y.2 ^ 2) := by
  nlinarith [sq_nonneg (x.1 * y.2 - x.2 * y.1)]
example (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : ((x.1 * y.1 + x.2 * y.2) ^ 2 ≤ (x.1 ^ 2 + x.2 ^ 2) * (y.1 ^ 2 + y.2 ^ 2)) := @DtrLemma53 x y h₀
#print axioms DtrLemma53
end S2Run_F0738_on3_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0738_on3_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0738_on3_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0738_on0_5_1_lemma
theorem DtrLemma51 (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : (x.1 * y.1 + x.2 * y.2) ^ 2 + (x.1 * y.2 - x.2 * y.1) ^ 2 = (x.1 ^ 2 + x.2 ^ 2) * (y.1 ^ 2 + y.2 ^ 2) := by
  ring
example (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : ((x.1 * y.1 + x.2 * y.2) ^ 2 + (x.1 * y.2 - x.2 * y.1) ^ 2 = (x.1 ^ 2 + x.2 ^ 2) * (y.1 ^ 2 + y.2 ^ 2)) := @DtrLemma51 x y h₀
#print axioms DtrLemma51
end S2Run_F0738_on0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0738_on0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0738_on0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0738_on2_5_4_lemma
theorem DtrLemma54 (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : (x.1 * y.1 + x.2 * y.2) ^ 2 ≤ (x.1 ^ 2 + x.2 ^ 2) * (y.1 ^ 2 + y.2 ^ 2) := by
  nlinarith [sq_nonneg (x.1 * y.2 - x.2 * y.1)]
example (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : ((x.1 * y.1 + x.2 * y.2) ^ 2 ≤ (x.1 ^ 2 + x.2 ^ 2) * (y.1 ^ 2 + y.2 ^ 2)) := @DtrLemma54 x y h₀
#print axioms DtrLemma54
end S2Run_F0738_on2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0738_on2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0738_on2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0738_on1_4_1_lemma
theorem DtrLemma41 (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : (x.1 * y.1 + x.2 * y.2 - 1) ^ 2 - (x.1 ^ 2 + x.2 ^ 2 - 1) * (y.1 ^ 2 + y.2 ^ 2 - 1) = (1 - (x.1 ^ 2 + x.2 ^ 2)) * (y.1 ^ 2 + y.2 ^ 2 - 1) + (x.1 * y.1 + x.2 * y.2 - 1) ^ 2 := by
  ring
example (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : ((x.1 * y.1 + x.2 * y.2 - 1) ^ 2 - (x.1 ^ 2 + x.2 ^ 2 - 1) * (y.1 ^ 2 + y.2 ^ 2 - 1) = (1 - (x.1 ^ 2 + x.2 ^ 2)) * (y.1 ^ 2 + y.2 ^ 2 - 1) + (x.1 * y.1 + x.2 * y.2 - 1) ^ 2) := @DtrLemma41 x y h₀
#print axioms DtrLemma41
end S2Run_F0738_on1_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0738_on1_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0738_on1_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0738_on1_6_1_lemma
theorem DtrLemma61 (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : (x.1 * y.1 + x.2 * y.2) ^ 2 ≤ (x.1 ^ 2 + x.2 ^ 2) * (y.1 ^ 2 + y.2 ^ 2) := by
  nlinarith [sq_nonneg (x.1 * y.2 - x.2 * y.1)]
example (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : ((x.1 * y.1 + x.2 * y.2) ^ 2 ≤ (x.1 ^ 2 + x.2 ^ 2) * (y.1 ^ 2 + y.2 ^ 2)) := @DtrLemma61 x y h₀
#print axioms DtrLemma61
end S2Run_F0738_on1_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0738_on1_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0738_on1_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0153_off2_4_2_lemma
theorem DtrLemma42 (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : 3 ≤ m := by
  omega
example (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : (3 ≤ m) := @DtrLemma42 m n hmpos hnpos hmgt2
#print axioms DtrLemma42
end S2Run_F0153_off2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0153_off2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0153_off2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0153_on2_4_4_lemma
theorem DtrLemma44 (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : ¬ ((2 : ℕ) ^ 4 - 1 ∣ 2 ^ 2 + 1) := by
  norm_num
example (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : (¬ ((2 : ℕ) ^ 4 - 1 ∣ 2 ^ 2 + 1)) := @DtrLemma44 m n hmpos hnpos hmgt2
#print axioms DtrLemma44
end S2Run_F0153_on2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0153_on2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0153_on2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0153_on2_5_3_lemma
theorem DtrLemma53 (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : ∀ a b : ℕ, a ∣ a * b := by
  exact fun a b => dvd_mul_right a b
example (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : (∀ a b : ℕ, a ∣ a * b) := @DtrLemma53 m n hmpos hnpos hmgt2
#print axioms DtrLemma53
end S2Run_F0153_on2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0153_on2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0153_on2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0153_on0_5_2_lemma
theorem DtrLemma52 (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : ¬(2 ^ 4 - 1 ∣ 2 ^ 2 + 1) := by
  norm_num
example (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : (¬(2 ^ 4 - 1 ∣ 2 ^ 2 + 1)) := @DtrLemma52 m n hmpos hnpos hmgt2
#print axioms DtrLemma52
end S2Run_F0153_on0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0153_on0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0153_on0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0153_on0_5_3_lemma
theorem DtrLemma53 (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : ¬ (15 ∣ 5) := by
  norm_num
example (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : (¬ (15 ∣ 5)) := @DtrLemma53 m n hmpos hnpos hmgt2
#print axioms DtrLemma53
end S2Run_F0153_on0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0153_on0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0153_on0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0153_on0_6_1_lemma
theorem DtrLemma61 (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : 2 ^ 4 - 1 = 15 ∧ 2 ^ 2 + 1 = 5 := by
  norm_num
example (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : (2 ^ 4 - 1 = 15 ∧ 2 ^ 2 + 1 = 5) := @DtrLemma61 m n hmpos hnpos hmgt2
#print axioms DtrLemma61
end S2Run_F0153_on0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0153_on0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0153_on0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0153_on0_6_2_lemma
theorem DtrLemma62 (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : 2 ^ 4 - 1 = 15 ∧ 2 ^ 2 + 1 = 5 := by
  norm_num
example (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : (2 ^ 4 - 1 = 15 ∧ 2 ^ 2 + 1 = 5) := @DtrLemma62 m n hmpos hnpos hmgt2
#print axioms DtrLemma62
end S2Run_F0153_on0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0153_on0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0153_on0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0153_on0_6_4_lemma
theorem DtrLemma64 (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : (2 : ℕ) ^ 4 - 1 = 15 ∧ 2 ^ 2 + 1 = 5 := by
  norm_num
example (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : ((2 : ℕ) ^ 4 - 1 = 15 ∧ 2 ^ 2 + 1 = 5) := @DtrLemma64 m n hmpos hnpos hmgt2
#print axioms DtrLemma64
end S2Run_F0153_on0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0153_on0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0153_on0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0153_on4_6_2_lemma
theorem DtrLemma62 (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : ∀ m n : ℕ, 0 < m → 2 ^ (n % m) < 2 ^ m := by
  intro m n hm
  exact Nat.pow_lt_pow_right (by decide) (Nat.mod_lt n hm)
example (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : (∀ m n : ℕ, 0 < m → 2 ^ (n % m) < 2 ^ m) := @DtrLemma62 m n hmpos hnpos hmgt2
#print axioms DtrLemma62
end S2Run_F0153_on4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0153_on4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0153_on4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0153_on1_5_1_lemma
theorem DtrLemma51 (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : ∀ m : ℕ, 2 ^ m - 1 ∣ (2 ^ m) ^ 1 - 1 := by
  intro m
  simp
example (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : (∀ m : ℕ, 2 ^ m - 1 ∣ (2 ^ m) ^ 1 - 1) := @DtrLemma51 m n hmpos hnpos hmgt2
#print axioms DtrLemma51
end S2Run_F0153_on1_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0153_on1_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0153_on1_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0153_off0_4_1_lemma
theorem DtrLemma41 (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : ∀ m n : ℕ, 0 < m → n % m < m := by
  intro m n hm
  exact Nat.mod_lt n hm
example (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : (∀ m n : ℕ, 0 < m → n % m < m) := @DtrLemma41 m n hmpos hnpos hmgt2
#print axioms DtrLemma41
end S2Run_F0153_off0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0153_off0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0153_off0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0153_off0_4_2_lemma
theorem DtrLemma42 (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : (2 : ℕ) ^ 4 - 1 = 15 := by
  norm_num
example (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : ((2 : ℕ) ^ 4 - 1 = 15) := @DtrLemma42 m n hmpos hnpos hmgt2
#print axioms DtrLemma42
end S2Run_F0153_off0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0153_off0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0153_off0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0153_off0_4_3_lemma
theorem DtrLemma43 (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : ¬ ((4 : ℕ) > 2 ∧ 0 < 4 ∧ 0 < 2 ∧ 2 ^ 4 - 1 ∣ 2 ^ 2 + 1) := by
  norm_num
example (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : (¬ ((4 : ℕ) > 2 ∧ 0 < 4 ∧ 0 < 2 ∧ 2 ^ 4 - 1 ∣ 2 ^ 2 + 1)) := @DtrLemma43 m n hmpos hnpos hmgt2
#print axioms DtrLemma43
end S2Run_F0153_off0_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0153_off0_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0153_off0_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0153_off0_5_2_lemma
theorem DtrLemma52 (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : (2 : ℕ) ^ 4 - 1 = 15 := by
  norm_num
example (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : ((2 : ℕ) ^ 4 - 1 = 15) := @DtrLemma52 m n hmpos hnpos hmgt2
#print axioms DtrLemma52
end S2Run_F0153_off0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0153_off0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0153_off0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0153_off0_5_3_lemma
theorem DtrLemma53 (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : ¬ ((4 : ℕ) > 2 ∧ 0 < 4 ∧ 0 < 2 ∧ 2 ^ 4 - 1 ∣ 2 ^ 2 + 1) := by
  norm_num
example (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : (¬ ((4 : ℕ) > 2 ∧ 0 < 4 ∧ 0 < 2 ∧ 2 ^ 4 - 1 ∣ 2 ^ 2 + 1)) := @DtrLemma53 m n hmpos hnpos hmgt2
#print axioms DtrLemma53
end S2Run_F0153_off0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0153_off0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0153_off0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0153_off0_6_2_lemma
theorem DtrLemma62 (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : ¬ ((2 : ℕ) ^ 4 - 1 ∣ 2 ^ 2 + 1) := by
  norm_num
example (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : (¬ ((2 : ℕ) ^ 4 - 1 ∣ 2 ^ 2 + 1)) := @DtrLemma62 m n hmpos hnpos hmgt2
#print axioms DtrLemma62
end S2Run_F0153_off0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0153_off0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0153_off0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0153_off0_6_3_lemma
theorem DtrLemma63 (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : ∀ m n : ℕ, 0 < m → n % m < m := by
  intro m n hm
  exact Nat.mod_lt n hm
example (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : (∀ m n : ℕ, 0 < m → n % m < m) := @DtrLemma63 m n hmpos hnpos hmgt2
#print axioms DtrLemma63
end S2Run_F0153_off0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0153_off0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0153_off0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0153_off4_4_4_lemma
theorem DtrLemma44 (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : 2 < 2 ^ m - 1 := by
  have hm : 3 ≤ m := by omega
  have hp : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  omega
example (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : (2 < 2 ^ m - 1) := @DtrLemma44 m n hmpos hnpos hmgt2
#print axioms DtrLemma44
end S2Run_F0153_off4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0153_off4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0153_off4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0153_off4_5_4_lemma
theorem DtrLemma54 (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : ¬ ((2:ℕ)^4-1 ∣ 2^2+1) := by
  norm_num
example (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : (¬ ((2:ℕ)^4-1 ∣ 2^2+1)) := @DtrLemma54 m n hmpos hnpos hmgt2
#print axioms DtrLemma54
end S2Run_F0153_off4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0153_off4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0153_off4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0153_on3_5_2_lemma
theorem DtrLemma52 (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : ∀ m n : ℕ, 0 < m → n % m < m → 2 ^ (n % m) + 1 < 2 ^ m - 1 → ¬(2 ^ m - 1 ∣ 2 ^ (n % m) + 1) := by
  intro m n hm hr hlt hdvd
  have hpos : 0 < 2 ^ (n % m) + 1 := by positivity
  have hle := Nat.le_of_dvd hpos hdvd
  omega
example (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : (∀ m n : ℕ, 0 < m → n % m < m → 2 ^ (n % m) + 1 < 2 ^ m - 1 → ¬(2 ^ m - 1 ∣ 2 ^ (n % m) + 1)) := @DtrLemma52 m n hmpos hnpos hmgt2
#print axioms DtrLemma52
end S2Run_F0153_on3_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0153_on3_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0153_on3_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_off0_4_3_lemma
theorem DtrLemma21 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a) := by
  intro a ha h2a
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, one_div_div, one_div_div]
  field_simp [ha, h2a]
  have h := Real.sin_sub (2 * a) a
  rw [show 2 * a - a = a by ring] at h
  nlinarith [h]
theorem DtrLemma43 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a) := by
  exact (@DtrLemma21 n x h₀ h₁)
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a)) := @DtrLemma43 n x h₀ h₁
#print axioms DtrLemma43
end S2Run_M202_off0_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_off0_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M202_off0_4_3_lemma.DtrLemma21".toName]
  logInfo ("S2PASS/M202_off0_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_off0_5_1_lemma
theorem DtrLemma51 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → 0 < n → ∀ i : ℕ, i ≤ n → Real.sin (2 ^ i * x) ≠ 0 := by
  intro n x h₀ hn i hi hsin
  rw [Real.sin_eq_zero_iff] at hsin
  obtain ⟨k, hk⟩ := hsin
  apply h₀ i hi k
  have hp : (2 : ℝ) ^ i ≠ 0 := pow_ne_zero _ (by norm_num)
  have hk' : (2 : ℝ) ^ i * x = k * Real.pi := by
    simpa [mul_comm] using hk.symm
  field_simp [hp] at hk' ⊢
  nlinarith
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → 0 < n → ∀ i : ℕ, i ≤ n → Real.sin (2 ^ i * x) ≠ 0) := @DtrLemma51 n x h₀ h₁
#print axioms DtrLemma51
end S2Run_M202_off0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_off0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_off0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_off0_5_2_lemma
theorem DtrLemma12 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (a : ℝ), Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = Real.cot a - Real.cot (2 * a) := by
  intro a ha h2a
  have hc : Real.cos a ≠ 0 := by
    intro hc
    apply h2a
    rw [Real.sin_two_mul, hc, mul_zero]
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    Real.sin_two_mul, Real.cos_two_mul]
  field_simp [ha, hc]
  ring
theorem DtrLemma52 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (a : ℝ), Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = Real.cot a - Real.cot (2 * a) := by
  exact (@DtrLemma12 n x h₀ h₁)
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (a : ℝ), Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = Real.cot a - Real.cot (2 * a)) := @DtrLemma52 n x h₀ h₁
#print axioms DtrLemma52
end S2Run_M202_off0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_off0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M202_off0_5_2_lemma.DtrLemma12".toName]
  logInfo ("S2PASS/M202_off0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_off0_5_3_lemma
theorem DtrLemma53 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → ∀ t : ℕ, t ≤ n → Real.sin (2 ^ t * x) ≠ 0 := by
  intro n x h₀ t ht hs
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
  have hx : x = k * Real.pi / 2 ^ t := by
    apply (eq_div_iff (by positivity : (2 : ℝ) ^ t ≠ 0)).2
    simpa [mul_comm] using hk.symm
  exact h₀ t ht k hx
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → ∀ t : ℕ, t ≤ n → Real.sin (2 ^ t * x) ≠ 0) := @DtrLemma53 n x h₀ h₁
#print axioms DtrLemma53
end S2Run_M202_off0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_off0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_off0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_off0_5_4_lemma
theorem DtrLemma14 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (y : ℝ), Real.sin y ≠ 0 → Real.sin (2 * y) ≠ 0 → 1 / Real.tan y - 1 / Real.tan (2 * y) = 1 / Real.sin (2 * y) := by
  intro y hy h2
  simp only [one_div, Real.tan_eq_sin_div_cos, inv_div]
  rw [Real.sin_two_mul] at h2 ⊢
  rw [Real.cos_two_mul]
  field_simp
  ring
theorem DtrLemma54 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (y : ℝ), Real.sin y ≠ 0 → Real.sin (2 * y) ≠ 0 → 1 / Real.sin (2 * y) = 1 / Real.tan y - 1 / Real.tan (2 * y) := by
  intro y hs h2s
  exact ((@DtrLemma14 n x h₀ h₁) y hs h2s).symm
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (y : ℝ), Real.sin y ≠ 0 → Real.sin (2 * y) ≠ 0 → 1 / Real.sin (2 * y) = 1 / Real.tan y - 1 / Real.tan (2 * y)) := @DtrLemma54 n x h₀ h₁
#print axioms DtrLemma54
end S2Run_M202_off0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_off0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M202_off0_5_4_lemma.DtrLemma14".toName]
  logInfo ("S2PASS/M202_off0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_off0_6_2_lemma
theorem DtrLemma12 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (a : ℝ), Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = Real.cot a - Real.cot (2 * a) := by
  intro a ha h2a
  have hc : Real.cos a ≠ 0 := by
    intro hc
    apply h2a
    rw [Real.sin_two_mul, hc, mul_zero]
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    Real.sin_two_mul, Real.cos_two_mul]
  field_simp [ha, hc]
  ring
theorem DtrLemma62 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = Real.cot a - Real.cot (2 * a) := by
  exact (@DtrLemma12 n x h₀ h₁)
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = Real.cot a - Real.cot (2 * a)) := @DtrLemma62 n x h₀ h₁
#print axioms DtrLemma62
end S2Run_M202_off0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_off0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M202_off0_6_2_lemma.DtrLemma12".toName]
  logInfo ("S2PASS/M202_off0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_off0_6_3_lemma
theorem DtrLemma63 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → ∀ t : ℕ, t ≤ n → Real.sin (2 ^ t * x) ≠ 0 := by
  intro n x h₀ t ht hs
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
  have hx : x = k * Real.pi / 2 ^ t := by
    apply (eq_div_iff (by positivity : (2 : ℝ) ^ t ≠ 0)).2
    simpa [mul_comm] using hk.symm
  exact h₀ t ht k hx
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → ∀ t : ℕ, t ≤ n → Real.sin (2 ^ t * x) ≠ 0) := @DtrLemma63 n x h₀ h₁
#print axioms DtrLemma63
end S2Run_M202_off0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_off0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_off0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_off2_4_1_lemma
theorem DtrLemma41 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → ∀ t : ℕ, t ≤ n → Real.sin (2 ^ t * x) ≠ 0 := by
  intro n x h₀ t ht hs
  rw [Real.sin_eq_zero_iff] at hs
  rcases hs with ⟨k, hk⟩
  apply h₀ t ht k
  have hp : (2 : ℝ) ^ t ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [eq_div_iff hp]
  nlinarith [hk]
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → ∀ t : ℕ, t ≤ n → Real.sin (2 ^ t * x) ≠ 0) := @DtrLemma41 n x h₀ h₁
#print axioms DtrLemma41
end S2Run_M202_off2_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_off2_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_off2_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_off2_4_4_lemma
theorem DtrLemma44 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) → ∀ t : ℕ, t ≤ n → Real.sin (2 ^ t * x) ≠ 0 := by
  intro n x h₀ t ht hs
  rw [Real.sin_eq_zero_iff] at hs
  obtain ⟨k, hk⟩ := hs
  apply h₀ t ht k
  rw [hk]
  have hp : (2 : ℝ) ^ t ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) → ∀ t : ℕ, t ≤ n → Real.sin (2 ^ t * x) ≠ 0) := @DtrLemma44 n x h₀ h₁
#print axioms DtrLemma44
end S2Run_M202_off2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_off2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_off2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_off2_5_1_lemma
theorem DtrLemma51 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → ∀ t : ℕ, t ≤ n → Real.sin (2 ^ t * x) ≠ 0 := by
  intro n x h t ht hs
  rw [Real.sin_eq_zero_iff] at hs
  rcases hs with ⟨k, hk⟩
  apply h t ht k
  have hp : (2 : ℝ) ^ t ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [eq_div_iff hp]
  nlinarith [hk]
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → ∀ t : ℕ, t ≤ n → Real.sin (2 ^ t * x) ≠ 0) := @DtrLemma51 n x h₀ h₁
#print axioms DtrLemma51
end S2Run_M202_off2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_off2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_off2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_off2_5_3_lemma
theorem DtrLemma53 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (t : ℕ) (x : ℝ), Real.sin (2 ^ t * x) = 0 → ∃ k : ℤ, x = k * π / 2 ^ t := by
  intro t x h
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
  refine ⟨k, ?_⟩
  rw [hk]
  field_simp
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (t : ℕ) (x : ℝ), Real.sin (2 ^ t * x) = 0 → ∃ k : ℤ, x = k * π / 2 ^ t) := @DtrLemma53 n x h₀ h₁
#print axioms DtrLemma53
end S2Run_M202_off2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_off2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_off2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_off2_5_4_lemma
theorem DtrLemma54 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) → ∀ t : ℕ, t ≤ n → Real.sin (2 ^ t * x) ≠ 0 := by
  intro n x h t ht hs
  rw [Real.sin_eq_zero_iff] at hs
  obtain ⟨k, hk⟩ := hs
  apply h t ht k
  rw [hk]
  have hp : (2 : ℝ) ^ t ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) → ∀ t : ℕ, t ≤ n → Real.sin (2 ^ t * x) ≠ 0) := @DtrLemma54 n x h₀ h₁
#print axioms DtrLemma54
end S2Run_M202_off2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_off2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_off2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_off2_6_2_lemma
theorem DtrLemma62 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (a : ℝ), Real.sin a ≠ 0 → Real.cos a ≠ 0 → Real.cot a = 1 / Real.tan a := by
  intro a hs hc
  rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos]
  field_simp
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (a : ℝ), Real.sin a ≠ 0 → Real.cos a ≠ 0 → Real.cot a = 1 / Real.tan a) := @DtrLemma62 n x h₀ h₁
#print axioms DtrLemma62
end S2Run_M202_off2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_off2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_off2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_off2_6_3_lemma
theorem DtrLemma21 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a) := by
  intro a ha h2a
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, one_div_div, one_div_div]
  field_simp [ha, h2a]
  have h := Real.sin_sub (2 * a) a
  rw [show 2 * a - a = a by ring] at h
  nlinarith [h]
theorem DtrLemma63 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (a : ℝ), Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a) := by
  exact (@DtrLemma21 n x h₀ h₁)
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (a : ℝ), Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a)) := @DtrLemma63 n x h₀ h₁
#print axioms DtrLemma63
end S2Run_M202_off2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_off2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M202_off2_6_3_lemma.DtrLemma21".toName]
  logInfo ("S2PASS/M202_off2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_off2_6_4_lemma
theorem DtrLemma21 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a) := by
  intro a ha h2a
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, one_div_div, one_div_div]
  field_simp [ha, h2a]
  have h := Real.sin_sub (2 * a) a
  rw [show 2 * a - a = a by ring] at h
  nlinarith [h]
theorem DtrLemma64 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a) := by
  exact (@DtrLemma21 n x h₀ h₁)
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a)) := @DtrLemma64 n x h₀ h₁
#print axioms DtrLemma64
end S2Run_M202_off2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_off2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M202_off2_6_4_lemma.DtrLemma21".toName]
  logInfo ("S2PASS/M202_off2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_off2_6_4_full
theorem DtrLemma21 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a) := by
  intro a ha h2a
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, one_div_div, one_div_div]
  field_simp [ha, h2a]
  have h := Real.sin_sub (2 * a) a
  rw [show 2 * a - a = a by ring] at h
  nlinarith [h]
theorem DtrGoal (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∑ i ∈ Finset.Icc 1 n, 1 / Real.sin (2 ^ i * x) = 1 / Real.tan x - 1 / Real.tan (2 ^ n * x) := by
  have hnz : ∀ t : ℕ, t ≤ n → Real.sin (2 ^ t * x) ≠ 0 := by
    intro t ht hs
    rw [Real.sin_eq_zero_iff] at hs
    obtain ⟨k, hk⟩ := hs
    apply h₀ t ht k
    rw [hk]
    have hp : (2 : ℝ) ^ t ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
  have main : ∀ m : ℕ, m ≤ n →
      ∑ i ∈ Finset.Icc 1 m, 1 / Real.sin (2 ^ i * x) =
        1 / Real.tan x - 1 / Real.tan (2 ^ m * x) := by
    intro m
    induction m with
    | zero =>
        intro _
        simp
    | succ m ih =>
        intro hm
        rw [Finset.sum_Icc_succ_top (by omega)]
        rw [ih (by omega)]
        have hs : Real.sin (2 ^ m * x) ≠ 0 := hnz m (by omega)
        have hs2 : Real.sin (2 * (2 ^ m * x)) ≠ 0 := by
          simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hnz (m + 1) hm
        have hd := (@DtrLemma21 n x h₀ h₁) (2 ^ m * x) hs hs2
        have hd' : 1 / Real.sin (2 ^ (m + 1) * x) =
            1 / Real.tan (2 ^ m * x) - 1 / Real.tan (2 ^ (m + 1) * x) := by
          simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hd
        rw [hd']
        ring
  exact main n le_rfl
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∑ i ∈ Finset.Icc 1 n, 1 / Real.sin (2 ^ i * x) = 1 / Real.tan x - 1 / Real.tan (2 ^ n * x)) := @DtrGoal n x h₀ h₁
#print axioms DtrGoal
end S2Run_M202_off2_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_off2_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M202_off2_6_4_full.DtrLemma21".toName]
  logInfo ("S2PASS/M202_off2_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_on1_4_1_lemma
theorem DtrLemma41 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (m : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ m → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → ∀ i : ℕ, i ≤ m → Real.sin (2 ^ i * x) ≠ 0 := by
  intro m x h i hi hs
  rw [Real.sin_eq_zero_iff] at hs
  rcases hs with ⟨k, hk⟩
  apply h i hi k
  have hp : (2 : ℝ) ^ i ≠ 0 := pow_ne_zero _ (by norm_num)
  have hk' : (2 : ℝ) ^ i * x = k * Real.pi := by exact_mod_cast hk.symm
  field_simp [hp] at hk' ⊢
  nlinarith
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (m : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ m → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → ∀ i : ℕ, i ≤ m → Real.sin (2 ^ i * x) ≠ 0) := @DtrLemma41 n x h₀ h₁
#print axioms DtrLemma41
end S2Run_M202_on1_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_on1_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_on1_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_on1_5_1_lemma
theorem DtrLemma51 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (m : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ m → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → ∀ i : ℕ, i ≤ m → Real.sin (2 ^ i * x) ≠ 0 := by
  intro m x h i hi hs
  rw [Real.sin_eq_zero_iff] at hs
  rcases hs with ⟨k, hk⟩
  apply h i hi k
  have hp : (2 : ℝ) ^ i ≠ 0 := pow_ne_zero _ (by norm_num)
  have hk' : (2 : ℝ) ^ i * x = k * Real.pi := by exact_mod_cast hk.symm
  field_simp [hp] at hk' ⊢
  nlinarith
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (m : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ m → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → ∀ i : ℕ, i ≤ m → Real.sin (2 ^ i * x) ≠ 0) := @DtrLemma51 n x h₀ h₁
#print axioms DtrLemma51
end S2Run_M202_on1_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_on1_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_on1_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_on1_5_2_lemma
theorem DtrLemma12 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (a : ℝ), Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = Real.cot a - Real.cot (2 * a) := by
  intro a ha h2a
  have hc : Real.cos a ≠ 0 := by
    intro hc
    apply h2a
    rw [Real.sin_two_mul, hc, mul_zero]
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    Real.sin_two_mul, Real.cos_two_mul]
  field_simp [ha, hc]
  ring
theorem DtrLemma52 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (a : ℝ), Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = Real.cot a - Real.cot (2 * a) := by
  exact (@DtrLemma12 n x h₀ h₁)
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (a : ℝ), Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = Real.cot a - Real.cot (2 * a)) := @DtrLemma52 n x h₀ h₁
#print axioms DtrLemma52
end S2Run_M202_on1_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_on1_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M202_on1_5_2_lemma.DtrLemma12".toName]
  logInfo ("S2PASS/M202_on1_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_on1_5_4_lemma
theorem DtrLemma41 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (m : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ m → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → ∀ i : ℕ, i ≤ m → Real.sin (2 ^ i * x) ≠ 0 := by
  intro m x h i hi hs
  rw [Real.sin_eq_zero_iff] at hs
  rcases hs with ⟨k, hk⟩
  apply h i hi k
  have hp : (2 : ℝ) ^ i ≠ 0 := pow_ne_zero _ (by norm_num)
  have hk' : (2 : ℝ) ^ i * x = k * Real.pi := by exact_mod_cast hk.symm
  field_simp [hp] at hk' ⊢
  nlinarith
theorem DtrLemma54 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (m : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ m → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → ∀ i : ℕ, i ≤ m → Real.sin (2 ^ i * x) ≠ 0 := by
  exact (@DtrLemma41 n x h₀ h₁)
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (m : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ m → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → ∀ i : ℕ, i ≤ m → Real.sin (2 ^ i * x) ≠ 0) := @DtrLemma54 n x h₀ h₁
#print axioms DtrLemma54
end S2Run_M202_on1_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_on1_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M202_on1_5_4_lemma.DtrLemma41".toName]
  logInfo ("S2PASS/M202_on1_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_on1_6_1_lemma
theorem DtrLemma21 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a) := by
  intro a ha h2a
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, one_div_div, one_div_div]
  field_simp [ha, h2a]
  have h := Real.sin_sub (2 * a) a
  rw [show 2 * a - a = a by ring] at h
  nlinarith [h]
theorem DtrLemma61 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (a : ℝ), Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a) := by
  exact (@DtrLemma21 n x h₀ h₁)
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (a : ℝ), Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a)) := @DtrLemma61 n x h₀ h₁
#print axioms DtrLemma61
end S2Run_M202_on1_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_on1_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M202_on1_6_1_lemma.DtrLemma21".toName]
  logInfo ("S2PASS/M202_on1_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_on1_6_2_lemma
theorem DtrLemma12 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (a : ℝ), Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = Real.cot a - Real.cot (2 * a) := by
  intro a ha h2a
  have hc : Real.cos a ≠ 0 := by
    intro hc
    apply h2a
    rw [Real.sin_two_mul, hc, mul_zero]
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    Real.sin_two_mul, Real.cos_two_mul]
  field_simp [ha, hc]
  ring
theorem DtrLemma62 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (a : ℝ), Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = Real.cot a - Real.cot (2 * a) := by
  exact (@DtrLemma12 n x h₀ h₁)
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (a : ℝ), Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = Real.cot a - Real.cot (2 * a)) := @DtrLemma62 n x h₀ h₁
#print axioms DtrLemma62
end S2Run_M202_on1_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_on1_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M202_on1_6_2_lemma.DtrLemma12".toName]
  logInfo ("S2PASS/M202_on1_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_on1_6_3_lemma
theorem DtrLemma51 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (m : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ m → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → ∀ i : ℕ, i ≤ m → Real.sin (2 ^ i * x) ≠ 0 := by
  intro m x h i hi hs
  rw [Real.sin_eq_zero_iff] at hs
  rcases hs with ⟨k, hk⟩
  apply h i hi k
  have hp : (2 : ℝ) ^ i ≠ 0 := pow_ne_zero _ (by norm_num)
  have hk' : (2 : ℝ) ^ i * x = k * Real.pi := by exact_mod_cast hk.symm
  field_simp [hp] at hk' ⊢
  nlinarith
theorem DtrLemma63 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → ∀ i : ℕ, i ≤ n → Real.sin (2 ^ i * x) ≠ 0 := by
  exact (@DtrLemma51 n x h₀ h₁)
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → ∀ i : ℕ, i ≤ n → Real.sin (2 ^ i * x) ≠ 0) := @DtrLemma63 n x h₀ h₁
#print axioms DtrLemma63
end S2Run_M202_on1_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_on1_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M202_on1_6_3_lemma.DtrLemma51".toName]
  logInfo ("S2PASS/M202_on1_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_on3_4_4_lemma
theorem DtrLemma44 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ t : ℕ, t ≤ n → Real.sin (2 ^ t * x) ≠ 0 := by
  intro t ht hsin
  rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
  apply h₀ t ht k
  have hp : (2 : ℝ) ^ t ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hk]
  field_simp
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ t : ℕ, t ≤ n → Real.sin (2 ^ t * x) ≠ 0) := @DtrLemma44 n x h₀ h₁
#print axioms DtrLemma44
end S2Run_M202_on3_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_on3_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_on3_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_on3_5_1_lemma
theorem DtrLemma22 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (a : ℝ), Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = Real.cot a - Real.cot (2 * a) := by
  intro a ha h2a
  have hc : Real.cos a ≠ 0 := by
    intro hc
    apply h2a
    rw [Real.sin_two_mul, hc, mul_zero]
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    Real.sin_two_mul, Real.cos_two_mul]
  field_simp [ha, hc]
  ring
theorem DtrLemma51 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = Real.cot a - Real.cot (2 * a) := by
  exact (@DtrLemma22 n x h₀ h₁)
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = Real.cot a - Real.cot (2 * a)) := @DtrLemma51 n x h₀ h₁
#print axioms DtrLemma51
end S2Run_M202_on3_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_on3_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M202_on3_5_1_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/M202_on3_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_on3_5_2_lemma
theorem DtrLemma52 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) → 0 < n → Real.sin (2 ^ n * x) ≠ 0 := by
  intro n x h₀ hn hz
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hz
  apply h₀ n (le_refl n) k
  rw [hk]
  field_simp
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) → 0 < n → Real.sin (2 ^ n * x) ≠ 0) := @DtrLemma52 n x h₀ h₁
#print axioms DtrLemma52
end S2Run_M202_on3_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_on3_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_on3_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_on3_5_4_lemma
theorem DtrLemma44 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ t : ℕ, t ≤ n → Real.sin (2 ^ t * x) ≠ 0 := by
  intro t ht hsin
  rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
  apply h₀ t ht k
  have hp : (2 : ℝ) ^ t ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hk]
  field_simp
theorem DtrLemma54 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ t : ℕ, t ≤ n → Real.sin (2 ^ t * x) ≠ 0 := by
  exact (@DtrLemma44 n x h₀ h₁)
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ t : ℕ, t ≤ n → Real.sin (2 ^ t * x) ≠ 0) := @DtrLemma54 n x h₀ h₁
#print axioms DtrLemma54
end S2Run_M202_on3_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_on3_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M202_on3_5_4_lemma.DtrLemma44".toName]
  logInfo ("S2PASS/M202_on3_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_on3_6_1_lemma
theorem DtrLemma22 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (a : ℝ), Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = Real.cot a - Real.cot (2 * a) := by
  intro a ha h2a
  have hc : Real.cos a ≠ 0 := by
    intro hc
    apply h2a
    rw [Real.sin_two_mul, hc, mul_zero]
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    Real.sin_two_mul, Real.cos_two_mul]
  field_simp [ha, hc]
  ring
theorem DtrLemma51 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = Real.cot a - Real.cot (2 * a) := by
  exact (@DtrLemma22 n x h₀ h₁)
theorem DtrLemma61 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = Real.cot a - Real.cot (2 * a) := by
  exact (@DtrLemma51 n x h₀ h₁)
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = Real.cot a - Real.cot (2 * a)) := @DtrLemma61 n x h₀ h₁
#print axioms DtrLemma61
end S2Run_M202_on3_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_on3_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M202_on3_6_1_lemma.DtrLemma22".toName,"S2Run_M202_on3_6_1_lemma.DtrLemma51".toName]
  logInfo ("S2PASS/M202_on3_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_on3_6_4_lemma
theorem DtrLemma44 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ t : ℕ, t ≤ n → Real.sin (2 ^ t * x) ≠ 0 := by
  intro t ht hsin
  rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
  apply h₀ t ht k
  have hp : (2 : ℝ) ^ t ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hk]
  field_simp
theorem DtrLemma64 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ t : ℕ, t ≤ n → Real.sin (2 ^ t * x) ≠ 0 := by
  exact (@DtrLemma44 n x h₀ h₁)
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ t : ℕ, t ≤ n → Real.sin (2 ^ t * x) ≠ 0) := @DtrLemma64 n x h₀ h₁
#print axioms DtrLemma64
end S2Run_M202_on3_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_on3_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M202_on3_6_4_lemma.DtrLemma44".toName]
  logInfo ("S2PASS/M202_on3_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_on2_4_1_lemma
theorem DtrLemma41 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → ∀ i : ℕ, i ≤ n → Real.sin (2 ^ i * x) ≠ 0 := by
  intro n x h₀ i hi hs
  rw [Real.sin_eq_zero_iff] at hs
  rcases hs with ⟨k, hk⟩
  apply h₀ i hi k
  have hp : (2 : ℝ) ^ i ≠ 0 := pow_ne_zero _ (by norm_num)
  have hk' : (2 : ℝ) ^ i * x = k * Real.pi := by exact_mod_cast hk.symm
  field_simp [hp] at hk' ⊢
  nlinarith
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → ∀ i : ℕ, i ≤ n → Real.sin (2 ^ i * x) ≠ 0) := @DtrLemma41 n x h₀ h₁
#print axioms DtrLemma41
end S2Run_M202_on2_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_on2_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_on2_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_on2_4_2_lemma
theorem DtrLemma42 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (a : ℝ), Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → Real.cos a ≠ 0 := by
  intro a hs hd hc
  apply hd
  rw [Real.sin_two_mul, hc, mul_zero]
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (a : ℝ), Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → Real.cos a ≠ 0) := @DtrLemma42 n x h₀ h₁
#print axioms DtrLemma42
end S2Run_M202_on2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_on2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_on2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_on2_5_3_lemma
theorem DtrLemma41 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → ∀ i : ℕ, i ≤ n → Real.sin (2 ^ i * x) ≠ 0 := by
  intro n x h₀ i hi hs
  rw [Real.sin_eq_zero_iff] at hs
  rcases hs with ⟨k, hk⟩
  apply h₀ i hi k
  have hp : (2 : ℝ) ^ i ≠ 0 := pow_ne_zero _ (by norm_num)
  have hk' : (2 : ℝ) ^ i * x = k * Real.pi := by exact_mod_cast hk.symm
  field_simp [hp] at hk' ⊢
  nlinarith
theorem DtrLemma53 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → ∀ i : ℕ, i ≤ n → Real.sin (2 ^ i * x) ≠ 0 := by
  exact (@DtrLemma41 n x h₀ h₁)
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → ∀ i : ℕ, i ≤ n → Real.sin (2 ^ i * x) ≠ 0) := @DtrLemma53 n x h₀ h₁
#print axioms DtrLemma53
end S2Run_M202_on2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_on2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M202_on2_5_3_lemma.DtrLemma41".toName]
  logInfo ("S2PASS/M202_on2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_on2_5_4_lemma
theorem DtrLemma41 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → ∀ i : ℕ, i ≤ n → Real.sin (2 ^ i * x) ≠ 0 := by
  intro n x h₀ i hi hs
  rw [Real.sin_eq_zero_iff] at hs
  rcases hs with ⟨k, hk⟩
  apply h₀ i hi k
  have hp : (2 : ℝ) ^ i ≠ 0 := pow_ne_zero _ (by norm_num)
  have hk' : (2 : ℝ) ^ i * x = k * Real.pi := by exact_mod_cast hk.symm
  field_simp [hp] at hk' ⊢
  nlinarith
theorem DtrLemma54 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → ∀ i : ℕ, i ≤ n → Real.sin (2 ^ i * x) ≠ 0 := by
  exact (@DtrLemma41 n x h₀ h₁)
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → ∀ i : ℕ, i ≤ n → Real.sin (2 ^ i * x) ≠ 0) := @DtrLemma54 n x h₀ h₁
#print axioms DtrLemma54
end S2Run_M202_on2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_on2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M202_on2_5_4_lemma.DtrLemma41".toName]
  logInfo ("S2PASS/M202_on2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_on2_6_3_lemma
theorem DtrLemma21 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a) := by
  intro a ha h2a
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, one_div_div, one_div_div]
  field_simp [ha, h2a]
  have h := Real.sin_sub (2 * a) a
  rw [show 2 * a - a = a by ring] at h
  nlinarith [h]
theorem DtrLemma63 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (a : ℝ), Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a) := by
  exact (@DtrLemma21 n x h₀ h₁)
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (a : ℝ), Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a)) := @DtrLemma63 n x h₀ h₁
#print axioms DtrLemma63
end S2Run_M202_on2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_on2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M202_on2_6_3_lemma.DtrLemma21".toName]
  logInfo ("S2PASS/M202_on2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_on0_4_4_lemma
theorem DtrLemma21 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a) := by
  intro a ha h2a
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, one_div_div, one_div_div]
  field_simp [ha, h2a]
  have h := Real.sin_sub (2 * a) a
  rw [show 2 * a - a = a by ring] at h
  nlinarith [h]
theorem DtrLemma44 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (y : ℝ), Real.sin y ≠ 0 → Real.sin (2 * y) ≠ 0 → 1 / Real.sin (2 * y) = 1 / Real.tan y - 1 / Real.tan (2 * y) := by
  exact (@DtrLemma21 n x h₀ h₁)
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (y : ℝ), Real.sin y ≠ 0 → Real.sin (2 * y) ≠ 0 → 1 / Real.sin (2 * y) = 1 / Real.tan y - 1 / Real.tan (2 * y)) := @DtrLemma44 n x h₀ h₁
#print axioms DtrLemma44
end S2Run_M202_on0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_on0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M202_on0_4_4_lemma.DtrLemma21".toName]
  logInfo ("S2PASS/M202_on0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_on0_5_3_lemma
theorem DtrLemma21 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a) := by
  intro a ha h2a
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, one_div_div, one_div_div]
  field_simp [ha, h2a]
  have h := Real.sin_sub (2 * a) a
  rw [show 2 * a - a = a by ring] at h
  nlinarith [h]
theorem DtrLemma53 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a) := by
  exact (@DtrLemma21 n x h₀ h₁)
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a)) := @DtrLemma53 n x h₀ h₁
#print axioms DtrLemma53
end S2Run_M202_on0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_on0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M202_on0_5_3_lemma.DtrLemma21".toName]
  logInfo ("S2PASS/M202_on0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_on0_6_2_lemma
theorem DtrLemma12 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (a : ℝ), Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = Real.cot a - Real.cot (2 * a) := by
  intro a ha h2a
  have hc : Real.cos a ≠ 0 := by
    intro hc
    apply h2a
    rw [Real.sin_two_mul, hc, mul_zero]
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    Real.sin_two_mul, Real.cos_two_mul]
  field_simp [ha, hc]
  ring
theorem DtrLemma62 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (a : ℝ), Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = Real.cot a - Real.cot (2 * a) := by
  exact (@DtrLemma12 n x h₀ h₁)
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (a : ℝ), Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = Real.cot a - Real.cot (2 * a)) := @DtrLemma62 n x h₀ h₁
#print axioms DtrLemma62
end S2Run_M202_on0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_on0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M202_on0_6_2_lemma.DtrLemma12".toName]
  logInfo ("S2PASS/M202_on0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_on0_6_3_lemma
theorem DtrLemma21 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a) := by
  intro a ha h2a
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, one_div_div, one_div_div]
  field_simp [ha, h2a]
  have h := Real.sin_sub (2 * a) a
  rw [show 2 * a - a = a by ring] at h
  nlinarith [h]
theorem DtrLemma63 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a) := by
  exact (@DtrLemma21 n x h₀ h₁)
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a)) := @DtrLemma63 n x h₀ h₁
#print axioms DtrLemma63
end S2Run_M202_on0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_on0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M202_on0_6_3_lemma.DtrLemma21".toName]
  logInfo ("S2PASS/M202_on0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_on4_5_1_lemma
theorem DtrLemma51 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → ∀ t : ℕ, t ≤ n → Real.sin (2 ^ t * x) ≠ 0 := by
  intro n x h₀ t ht hsin
  rw [Real.sin_eq_zero_iff] at hsin
  obtain ⟨k, hk⟩ := hsin
  apply h₀ t ht k
  apply (eq_div_iff (ne_of_gt (pow_pos (by norm_num) t))).2
  nlinarith
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → ∀ t : ℕ, t ≤ n → Real.sin (2 ^ t * x) ≠ 0) := @DtrLemma51 n x h₀ h₁
#print axioms DtrLemma51
end S2Run_M202_on4_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_on4_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_on4_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_on4_5_2_lemma
theorem DtrLemma21 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a) := by
  intro a ha h2a
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, one_div_div, one_div_div]
  field_simp [ha, h2a]
  have h := Real.sin_sub (2 * a) a
  rw [show 2 * a - a = a by ring] at h
  nlinarith [h]
theorem DtrLemma52 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a) := by
  exact (@DtrLemma21 n x h₀ h₁)
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a)) := @DtrLemma52 n x h₀ h₁
#print axioms DtrLemma52
end S2Run_M202_on4_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_on4_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M202_on4_5_2_lemma.DtrLemma21".toName]
  logInfo ("S2PASS/M202_on4_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_on4_5_4_lemma
theorem DtrLemma54 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) → 0 < n → ∀ i : ℕ, i ≤ n → Real.sin (2 ^ i * x) ≠ 0 := by
  intro n x h hn i hi hz
  rcases Real.sin_eq_zero_iff.mp hz with ⟨k, hk⟩
  apply h i hi k
  rw [eq_div_iff (pow_ne_zero i (by norm_num : (2 : ℝ) ≠ 0))]
  nlinarith [hk]
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) → 0 < n → ∀ i : ℕ, i ≤ n → Real.sin (2 ^ i * x) ≠ 0) := @DtrLemma54 n x h₀ h₁
#print axioms DtrLemma54
end S2Run_M202_on4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_on4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_on4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_on4_6_2_lemma
theorem DtrLemma21 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a) := by
  intro a ha h2a
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, one_div_div, one_div_div]
  field_simp [ha, h2a]
  have h := Real.sin_sub (2 * a) a
  rw [show 2 * a - a = a by ring] at h
  nlinarith [h]
theorem DtrLemma62 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a) := by
  exact (@DtrLemma21 n x h₀ h₁)
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a)) := @DtrLemma62 n x h₀ h₁
#print axioms DtrLemma62
end S2Run_M202_on4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_on4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M202_on4_6_2_lemma.DtrLemma21".toName]
  logInfo ("S2PASS/M202_on4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_off4_4_1_lemma
theorem DtrLemma41 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → 0 < n → Real.sin (2 ^ n * x) ≠ 0 := by
  intro n x h₀ hn h
  rw [Real.sin_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  apply h₀ n le_rfl k
  calc
    x = (2 ^ n * x) / 2 ^ n := by field_simp
    _ = k * Real.pi / 2 ^ n := by rw [hk]
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * Real.pi / 2 ^ t) → 0 < n → Real.sin (2 ^ n * x) ≠ 0) := @DtrLemma41 n x h₀ h₁
#print axioms DtrLemma41
end S2Run_M202_off4_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_off4_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_off4_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_off4_4_4_lemma
theorem DtrLemma44 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ i : ℕ, i ≤ n → Real.sin (2 ^ i * x) ≠ 0 := by
  intro i hi hs
  rcases Real.sin_eq_zero_iff.mp hs with ⟨k, hk⟩
  apply h₀ i hi k
  rw [eq_div_iff (pow_ne_zero i (by norm_num : (2 : ℝ) ≠ 0))]
  nlinarith [hk]
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ i : ℕ, i ≤ n → Real.sin (2 ^ i * x) ≠ 0) := @DtrLemma44 n x h₀ h₁
#print axioms DtrLemma44
end S2Run_M202_off4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_off4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_off4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_off4_5_2_lemma
theorem DtrLemma52 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) → ∀ i : ℕ, i ≤ n → Real.sin (2 ^ i * x) ≠ 0 := by
  intro n x h₀ i hi hz
  rw [Real.sin_eq_zero_iff] at hz
  rcases hz with ⟨k, hk⟩
  apply h₀ i hi k
  have hp : (2 : ℝ) ^ i ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [eq_div_iff hp]
  nlinarith [hk]
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) → ∀ i : ℕ, i ≤ n → Real.sin (2 ^ i * x) ≠ 0) := @DtrLemma52 n x h₀ h₁
#print axioms DtrLemma52
end S2Run_M202_off4_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_off4_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_off4_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_off4_5_3_lemma
theorem DtrLemma53 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) → 0 < n → Real.sin (2 ^ n * x) ≠ 0 := by
  intro n x h₀ hn hz
  rw [Real.sin_eq_zero_iff] at hz
  obtain ⟨k, hk⟩ := hz
  apply h₀ n le_rfl k
  have hp : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  apply (eq_div_iff hp).2
  simpa [mul_comm] using hk.symm
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) → 0 < n → Real.sin (2 ^ n * x) ≠ 0) := @DtrLemma53 n x h₀ h₁
#print axioms DtrLemma53
end S2Run_M202_off4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_off4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_off4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_off4_5_4_lemma
theorem DtrLemma54 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ i : ℕ, i ≤ n → Real.sin (2 ^ i * x) ≠ 0 := by
  intro i hi hs
  rcases Real.sin_eq_zero_iff.mp hs with ⟨k, hk⟩
  apply h₀ i hi k
  rw [eq_div_iff (pow_ne_zero i (by norm_num : (2 : ℝ) ≠ 0))]
  nlinarith [hk]
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ i : ℕ, i ≤ n → Real.sin (2 ^ i * x) ≠ 0) := @DtrLemma54 n x h₀ h₁
#print axioms DtrLemma54
end S2Run_M202_off4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_off4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_off4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_off4_6_2_lemma
theorem DtrLemma21 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a) := by
  intro a ha h2a
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, one_div_div, one_div_div]
  field_simp [ha, h2a]
  have h := Real.sin_sub (2 * a) a
  rw [show 2 * a - a = a by ring] at h
  nlinarith [h]
theorem DtrLemma62 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (a : ℝ), Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a) := by
  exact (@DtrLemma21 n x h₀ h₁)
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (a : ℝ), Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a)) := @DtrLemma62 n x h₀ h₁
#print axioms DtrLemma62
end S2Run_M202_off4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_off4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M202_off4_6_2_lemma.DtrLemma21".toName]
  logInfo ("S2PASS/M202_off4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_off4_6_4_lemma
theorem DtrLemma64 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ i : ℕ, i ≤ n → Real.sin (2 ^ i * x) ≠ 0 := by
  intro i hi hs
  rcases Real.sin_eq_zero_iff.mp hs with ⟨k, hk⟩
  apply h₀ i hi k
  rw [eq_div_iff (pow_ne_zero i (by norm_num : (2 : ℝ) ≠ 0))]
  nlinarith [hk]
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ i : ℕ, i ≤ n → Real.sin (2 ^ i * x) ≠ 0) := @DtrLemma64 n x h₀ h₁
#print axioms DtrLemma64
end S2Run_M202_off4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_off4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_off4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_off4_4_1_lemma
theorem DtrLemma41 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma41 n hn p hp hnp hpn
#print axioms DtrLemma41
end S2Run_F3643_off4_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_off4_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_off4_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_off4_4_3_lemma
theorem DtrLemma43 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma43 n hn p hp hnp hpn
#print axioms DtrLemma43
end S2Run_F3643_off4_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_off4_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_off4_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_off4_5_1_lemma
theorem DtrLemma51 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma51 n hn p hp hnp hpn
#print axioms DtrLemma51
end S2Run_F3643_off4_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_off4_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_off4_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_off4_5_2_lemma
theorem DtrLemma52 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma52 n hn p hp hnp hpn
#print axioms DtrLemma52
end S2Run_F3643_off4_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_off4_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_off4_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_off4_6_1_lemma
theorem DtrLemma61 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma61 n hn p hp hnp hpn
#print axioms DtrLemma61
end S2Run_F3643_off4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_off4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_off4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_off4_6_3_lemma
theorem DtrLemma63 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma63 n hn p hp hnp hpn
#print axioms DtrLemma63
end S2Run_F3643_off4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_off4_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_off4_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_off4_6_4_lemma
theorem DtrLemma64 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma64 n hn p hp hnp hpn
#print axioms DtrLemma64
end S2Run_F3643_off4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_off4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_off4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_on0_4_4_lemma
theorem DtrLemma44 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma44 n hn p hp hnp hpn
#print axioms DtrLemma44
end S2Run_F3643_on0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_on0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_on0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_on0_5_2_lemma
theorem DtrLemma52 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma52 n hn p hp hnp hpn
#print axioms DtrLemma52
end S2Run_F3643_on0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_on0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_on0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_on0_5_3_lemma
theorem DtrLemma53 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma53 n hn p hp hnp hpn
#print axioms DtrLemma53
end S2Run_F3643_on0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_on0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_on0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_on0_5_4_lemma
theorem DtrLemma54 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma54 n hn p hp hnp hpn
#print axioms DtrLemma54
end S2Run_F3643_on0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_on0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_on0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_on0_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma62 n hn p hp hnp hpn
#print axioms DtrLemma62
end S2Run_F3643_on0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_on0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_on0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_on0_6_3_lemma
theorem DtrLemma63 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma63 n hn p hp hnp hpn
#print axioms DtrLemma63
end S2Run_F3643_on0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_on0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_on0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_on0_6_4_lemma
theorem DtrLemma64 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma64 n hn p hp hnp hpn
#print axioms DtrLemma64
end S2Run_F3643_on0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_on0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_on0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_on4_4_1_lemma
theorem DtrLemma41 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n < p := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpos : 0 < p - 1 := by omega
  have hle := Nat.le_of_dvd hpos hnp
  omega
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n < p) := @DtrLemma41 n hn p hp hnp hpn
#print axioms DtrLemma41
end S2Run_F3643_on4_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_on4_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_on4_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_on1_4_2_lemma
theorem DtrLemma42 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma42 n hn p hp hnp hpn
#print axioms DtrLemma42
end S2Run_F3643_on1_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_on1_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_on1_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_on1_5_4_lemma
theorem DtrLemma54 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma54 n hn p hp hnp hpn
#print axioms DtrLemma54
end S2Run_F3643_on1_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_on1_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_on1_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_on1_6_3_lemma
theorem DtrLemma63 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma63 n hn p hp hnp hpn
#print axioms DtrLemma63
end S2Run_F3643_on1_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_on1_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_on1_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_on1_6_4_lemma
theorem DtrLemma64 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma64 n hn p hp hnp hpn
#print axioms DtrLemma64
end S2Run_F3643_on1_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_on1_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_on1_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_on2_4_1_lemma
theorem DtrLemma41 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma41 n hn p hp hnp hpn
#print axioms DtrLemma41
end S2Run_F3643_on2_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_on2_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_on2_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_on2_5_3_lemma
theorem DtrLemma53 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma53 n hn p hp hnp hpn
#print axioms DtrLemma53
end S2Run_F3643_on2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_on2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_on2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_on2_5_4_lemma
theorem DtrLemma54 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma54 n hn p hp hnp hpn
#print axioms DtrLemma54
end S2Run_F3643_on2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_on2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_on2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_on2_6_1_lemma
theorem DtrLemma61 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma61 n hn p hp hnp hpn
#print axioms DtrLemma61
end S2Run_F3643_on2_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_on2_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_on2_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_on2_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma62 n hn p hp hnp hpn
#print axioms DtrLemma62
end S2Run_F3643_on2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_on2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_on2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_on2_6_3_lemma
theorem DtrLemma63 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma63 n hn p hp hnp hpn
#print axioms DtrLemma63
end S2Run_F3643_on2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_on2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_on2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_on2_6_4_lemma
theorem DtrLemma64 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma64 n hn p hp hnp hpn
#print axioms DtrLemma64
end S2Run_F3643_on2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_on2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_on2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_on3_4_2_lemma
theorem DtrLemma42 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma42 n hn p hp hnp hpn
#print axioms DtrLemma42
end S2Run_F3643_on3_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_on3_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_on3_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_on3_5_1_lemma
theorem DtrLemma51 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma51 n hn p hp hnp hpn
#print axioms DtrLemma51
end S2Run_F3643_on3_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_on3_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_on3_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_on3_5_2_lemma
theorem DtrLemma52 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma52 n hn p hp hnp hpn
#print axioms DtrLemma52
end S2Run_F3643_on3_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_on3_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_on3_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_on3_5_3_lemma
theorem DtrLemma53 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma53 n hn p hp hnp hpn
#print axioms DtrLemma53
end S2Run_F3643_on3_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_on3_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_on3_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_on3_6_1_lemma
theorem DtrLemma51 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
theorem DtrLemma61 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 ≡ 1 [MOD n] := by
  rw [(@DtrLemma51 n hn p hp hnp hpn)]
  simp [Nat.ModEq, Nat.add_mod, Nat.mul_mod]
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 ≡ 1 [MOD n]) := @DtrLemma61 n hn p hp hnp hpn
#print axioms DtrLemma61
end S2Run_F3643_on3_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_on3_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3643_on3_6_1_lemma.DtrLemma51".toName]
  logInfo ("S2PASS/F3643_on3_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_on3_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma62 n hn p hp hnp hpn
#print axioms DtrLemma62
end S2Run_F3643_on3_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_on3_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_on3_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_on3_6_3_lemma
theorem DtrLemma63 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma63 n hn p hp hnp hpn
#print axioms DtrLemma63
end S2Run_F3643_on3_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_on3_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_on3_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_off0_4_1_lemma
theorem DtrLemma41 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ≥ 2 := by
  omega
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ≥ 2) := @DtrLemma41 n hn p hp hnp hpn
#print axioms DtrLemma41
end S2Run_F3643_off0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_off0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_off0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_off0_4_4_lemma
theorem DtrLemma44 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma44 n hn p hp hnp hpn
#print axioms DtrLemma44
end S2Run_F3643_off0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_off0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_off0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_off0_5_2_lemma
theorem DtrLemma52 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma52 n hn p hp hnp hpn
#print axioms DtrLemma52
end S2Run_F3643_off0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_off0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_off0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_off0_5_4_lemma
theorem DtrLemma54 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma54 n hn p hp hnp hpn
#print axioms DtrLemma54
end S2Run_F3643_off0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_off0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_off0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_off0_6_1_lemma
theorem DtrLemma61 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma61 n hn p hp hnp hpn
#print axioms DtrLemma61
end S2Run_F3643_off0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_off0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_off0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_off0_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma62 n hn p hp hnp hpn
#print axioms DtrLemma62
end S2Run_F3643_off0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_off0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_off0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_off0_6_3_lemma
theorem DtrLemma63 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma63 n hn p hp hnp hpn
#print axioms DtrLemma63
end S2Run_F3643_off0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_off0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_off0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_off0_6_4_lemma
theorem DtrLemma64 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma64 n hn p hp hnp hpn
#print axioms DtrLemma64
end S2Run_F3643_off0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_off0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_off0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_off2_4_3_lemma
theorem DtrLemma43 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = (n + 1) * n + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = (n + 1) * n + 1) := @DtrLemma43 n hn p hp hnp hpn
#print axioms DtrLemma43
end S2Run_F3643_off2_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_off2_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_off2_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_off2_5_3_lemma
theorem DtrLemma53 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = (n + 1) * n + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = (n + 1) * n + 1) := @DtrLemma53 n hn p hp hnp hpn
#print axioms DtrLemma53
end S2Run_F3643_off2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_off2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_off2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_off2_5_4_lemma
theorem DtrLemma54 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma54 n hn p hp hnp hpn
#print axioms DtrLemma54
end S2Run_F3643_off2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_off2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_off2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_off2_6_3_lemma
theorem DtrLemma63 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = (n + 1) * n + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = (n + 1) * n + 1) := @DtrLemma63 n hn p hp hnp hpn
#print axioms DtrLemma63
end S2Run_F3643_off2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_off2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_off2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_off2_6_4_lemma
theorem DtrLemma64 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma64 n hn p hp hnp hpn
#print axioms DtrLemma64
end S2Run_F3643_off2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_off2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_off2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_ron0_4_1_lemma
theorem DtrLemma41 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma41 n hn p hp hnp hpn
#print axioms DtrLemma41
end S2Run_F3643_ron0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_ron0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_ron0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_ron0_4_2_lemma
theorem DtrLemma42 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma42 n hn p hp hnp hpn
#print axioms DtrLemma42
end S2Run_F3643_ron0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_ron0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_ron0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_ron0_5_1_lemma
theorem DtrLemma51 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma51 n hn p hp hnp hpn
#print axioms DtrLemma51
end S2Run_F3643_ron0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_ron0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_ron0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_ron0_6_1_lemma
theorem DtrLemma61 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma61 n hn p hp hnp hpn
#print axioms DtrLemma61
end S2Run_F3643_ron0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_ron0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_ron0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_ron0_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma62 n hn p hp hnp hpn
#print axioms DtrLemma62
end S2Run_F3643_ron0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_ron0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_ron0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_ron0_6_3_lemma
theorem DtrLemma63 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma63 n hn p hp hnp hpn
#print axioms DtrLemma63
end S2Run_F3643_ron0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_ron0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_ron0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_ron3_4_2_lemma
theorem DtrLemma42 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma42 n hn p hp hnp hpn
#print axioms DtrLemma42
end S2Run_F3643_ron3_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_ron3_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_ron3_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_ron3_5_1_lemma
theorem DtrLemma51 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma51 n hn p hp hnp hpn
#print axioms DtrLemma51
end S2Run_F3643_ron3_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_ron3_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_ron3_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_ron3_5_3_lemma
theorem DtrLemma53 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma53 n hn p hp hnp hpn
#print axioms DtrLemma53
end S2Run_F3643_ron3_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_ron3_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_ron3_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_ron3_6_1_lemma
theorem DtrLemma61 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma61 n hn p hp hnp hpn
#print axioms DtrLemma61
end S2Run_F3643_ron3_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_ron3_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_ron3_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_ron3_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma62 n hn p hp hnp hpn
#print axioms DtrLemma62
end S2Run_F3643_ron3_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_ron3_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_ron3_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_ron3_6_3_lemma
theorem DtrLemma63 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma63 n hn p hp hnp hpn
#print axioms DtrLemma63
end S2Run_F3643_ron3_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_ron3_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_ron3_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_roff4_5_2_lemma
theorem DtrLemma52 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma52 n hn p hp hnp hpn
#print axioms DtrLemma52
end S2Run_F3643_roff4_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_roff4_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_roff4_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_roff4_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma62 n hn p hp hnp hpn
#print axioms DtrLemma62
end S2Run_F3643_roff4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_roff4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_roff4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_ron2_4_2_lemma
theorem DtrLemma42 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma42 n hn p hp hnp hpn
#print axioms DtrLemma42
end S2Run_F3643_ron2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_ron2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_ron2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_ron2_5_1_lemma
theorem DtrLemma51 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma51 n hn p hp hnp hpn
#print axioms DtrLemma51
end S2Run_F3643_ron2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_ron2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_ron2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_ron2_5_4_lemma
theorem DtrLemma54 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma54 n hn p hp hnp hpn
#print axioms DtrLemma54
end S2Run_F3643_ron2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_ron2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_ron2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_ron2_6_1_lemma
theorem DtrLemma61 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma61 n hn p hp hnp hpn
#print axioms DtrLemma61
end S2Run_F3643_ron2_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_ron2_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_ron2_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_ron2_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma62 n hn p hp hnp hpn
#print axioms DtrLemma62
end S2Run_F3643_ron2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_ron2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_ron2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_ron2_6_3_lemma
theorem DtrLemma63 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma63 n hn p hp hnp hpn
#print axioms DtrLemma63
end S2Run_F3643_ron2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_ron2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_ron2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_ron2_6_4_lemma
theorem DtrLemma64 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma64 n hn p hp hnp hpn
#print axioms DtrLemma64
end S2Run_F3643_ron2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_ron2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_ron2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_roff0_4_3_lemma
theorem DtrLemma43 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma43 n hn p hp hnp hpn
#print axioms DtrLemma43
end S2Run_F3643_roff0_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_roff0_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_roff0_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_roff0_5_3_lemma
theorem DtrLemma53 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma53 n hn p hp hnp hpn
#print axioms DtrLemma53
end S2Run_F3643_roff0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_roff0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_roff0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_roff0_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma62 n hn p hp hnp hpn
#print axioms DtrLemma62
end S2Run_F3643_roff0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_roff0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_roff0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_ron1_4_1_lemma
theorem DtrLemma41 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma41 n hn p hp hnp hpn
#print axioms DtrLemma41
end S2Run_F3643_ron1_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_ron1_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_ron1_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_ron1_4_2_lemma
theorem DtrLemma42 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma42 n hn p hp hnp hpn
#print axioms DtrLemma42
end S2Run_F3643_ron1_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_ron1_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_ron1_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_ron1_5_3_lemma
theorem DtrLemma53 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma53 n hn p hp hnp hpn
#print axioms DtrLemma53
end S2Run_F3643_ron1_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_ron1_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_ron1_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_ron1_6_3_lemma
theorem DtrLemma63 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma63 n hn p hp hnp hpn
#print axioms DtrLemma63
end S2Run_F3643_ron1_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_ron1_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_ron1_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_ron4_4_4_lemma
theorem DtrLemma44 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma44 n hn p hp hnp hpn
#print axioms DtrLemma44
end S2Run_F3643_ron4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_ron4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_ron4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_ron4_5_1_lemma
theorem DtrLemma51 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma51 n hn p hp hnp hpn
#print axioms DtrLemma51
end S2Run_F3643_ron4_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_ron4_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_ron4_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_ron4_5_4_lemma
theorem DtrLemma54 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma54 n hn p hp hnp hpn
#print axioms DtrLemma54
end S2Run_F3643_ron4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_ron4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_ron4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_ron4_6_1_lemma
theorem DtrLemma61 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma61 n hn p hp hnp hpn
#print axioms DtrLemma61
end S2Run_F3643_ron4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_ron4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_ron4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_ron4_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma62 n hn p hp hnp hpn
#print axioms DtrLemma62
end S2Run_F3643_ron4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_ron4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_ron4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_ron4_6_4_lemma
theorem DtrLemma64 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma64 n hn p hp hnp hpn
#print axioms DtrLemma64
end S2Run_F3643_ron4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_ron4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_ron4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_roff2_4_2_lemma
theorem DtrLemma42 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma42 n hn p hp hnp hpn
#print axioms DtrLemma42
end S2Run_F3643_roff2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_roff2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_roff2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_roff2_5_2_lemma
theorem DtrLemma52 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma52 n hn p hp hnp hpn
#print axioms DtrLemma52
end S2Run_F3643_roff2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_roff2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_roff2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_roff2_5_4_lemma
theorem DtrLemma54 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma54 n hn p hp hnp hpn
#print axioms DtrLemma54
end S2Run_F3643_roff2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_roff2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_roff2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_roff2_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma62 n hn p hp hnp hpn
#print axioms DtrLemma62
end S2Run_F3643_roff2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_roff2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_roff2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_roff2_6_3_lemma
theorem DtrLemma63 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma63 n hn p hp hnp hpn
#print axioms DtrLemma63
end S2Run_F3643_roff2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_roff2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_roff2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_roff2_6_4_lemma
theorem DtrLemma64 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma64 n hn p hp hnp hpn
#print axioms DtrLemma64
end S2Run_F3643_roff2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_roff2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_roff2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0917_on3_4_1_lemma
theorem DtrLemma41 (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : ∀ i : ℕ, i < n → 2 * n - (n - 1 - i) = n + 1 + i := by
  intro i hi
  omega
example (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : (∀ i : ℕ, i < n → 2 * n - (n - 1 - i) = n + 1 + i) := @DtrLemma41 a ha n hn
#print axioms DtrLemma41
end S2Run_F0917_on3_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0917_on3_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0917_on3_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0917_on3_6_4_lemma
theorem DtrLemma64 (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x * y = 1 → 1 ≤ x + y := by
  intro x y hx hy hxy
  nlinarith [sq_nonneg (x - y)]
example (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x * y = 1 → 1 ≤ x + y) := @DtrLemma64 a ha n hn
#print axioms DtrLemma64
end S2Run_F0917_on3_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0917_on3_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0917_on3_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0917_on1_4_4_lemma
theorem DtrLemma44 (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : ∀ a : ℝ, 0 < a → 0 < ∑ i ∈ Finset.range (2 * n + 1), a ^ i := by
  intro a ha
  exact Finset.sum_pos (fun i hi => pow_pos ha i) ⟨0, by simp⟩
example (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : (∀ a : ℝ, 0 < a → 0 < ∑ i ∈ Finset.range (2 * n + 1), a ^ i) := @DtrLemma44 a ha n hn
#print axioms DtrLemma44
end S2Run_F0917_on1_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0917_on1_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0917_on1_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0917_off0_4_4_lemma
theorem DtrLemma44 (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : ∀ a : ℝ, 0 < a → 1 ≤ a → ∀ n : ℕ, 1 ≤ n → 2 * n * a ^ n ≤ n * a ^ (n - 1) + a ^ n + n * a ^ (n + 1) := by
  intro a ha ha1 n hn
  have hnpos : 0 < n := by omega
  have hx : 0 ≤ a ^ (n - 1) := pow_nonneg ha.le _
  have h₁ : a ^ n = a ^ (n - 1) * a := by
    rw [← pow_succ]
    congr 1
    omega
  have h₂ : a ^ (n + 1) = a ^ (n - 1) * a ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  rw [h₁, h₂]
  have hnonneg : 0 ≤ (n : ℝ) * a ^ (n - 1) * (a - 1) ^ 2 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hx) (sq_nonneg _)
  have hpos : 0 ≤ a ^ (n - 1) * a := mul_nonneg hx ha.le
  nlinarith
example (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : (∀ a : ℝ, 0 < a → 1 ≤ a → ∀ n : ℕ, 1 ≤ n → 2 * n * a ^ n ≤ n * a ^ (n - 1) + a ^ n + n * a ^ (n + 1)) := @DtrLemma44 a ha n hn
#print axioms DtrLemma44
end S2Run_F0917_off0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0917_off0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0917_off0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0917_off0_5_2_lemma
theorem DtrLemma52 (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : ∀ (a : ℝ) (n i : ℕ), i ≤ 2 * n → a ^ i * a ^ (2 * n - i) = (a ^ n) ^ 2 := by
  intro a n i hi
  rw [← pow_add]
  have h : i + (2 * n - i) = 2 * n := by omega
  rw [h]
  ring
example (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : (∀ (a : ℝ) (n i : ℕ), i ≤ 2 * n → a ^ i * a ^ (2 * n - i) = (a ^ n) ^ 2) := @DtrLemma52 a ha n hn
#print axioms DtrLemma52
end S2Run_F0917_off0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0917_off0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0917_off0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0917_off0_6_2_lemma
theorem DtrLemma62 (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : ∀ (a : ℝ) (n i : ℕ), 0 < a → i ≤ 2 * n → 2 * a ^ n ≤ a ^ i + a ^ (2 * n - i) := by
  intro a n i ha hi
  have hp : a ^ i * a ^ (2 * n - i) = (a ^ n) ^ 2 := by
    rw [← pow_add]
    have h : i + (2 * n - i) = 2 * n := by omega
    rw [h]
    ring
  by_contra h
  have hgap : 0 < 2 * a ^ n - (a ^ i + a ^ (2 * n - i)) := by linarith
  have hsum : 0 < a ^ i + a ^ (2 * n - i) := by positivity
  nlinarith [mul_pos hgap hsum, sq_nonneg (a ^ i - a ^ (2 * n - i)), hp]
example (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : (∀ (a : ℝ) (n i : ℕ), 0 < a → i ≤ 2 * n → 2 * a ^ n ≤ a ^ i + a ^ (2 * n - i)) := @DtrLemma62 a ha n hn
#print axioms DtrLemma62
end S2Run_F0917_off0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0917_off0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0917_off0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0917_on0_6_3_lemma
theorem DtrLemma63 (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : ∀ i ∈ Finset.range n, 2 * a ^ n ≤ a ^ i + a ^ (2 * n - i) := by
  intro i hi
  have hii := Finset.mem_range.mp hi
  have hp : a ^ i * a ^ (2 * n - i) = a ^ (2 * n) := by
    rw [← pow_add]
    congr 1
    omega
  have hs : (a ^ n) ^ 2 = a ^ (2 * n) := by
    rw [← pow_mul]
    congr 1
    omega
  have hx : 0 ≤ a ^ i := pow_nonneg ha.le i
  have hy : 0 ≤ a ^ (2 * n - i) := pow_nonneg ha.le _
  nlinarith [sq_nonneg (a ^ i - a ^ (2 * n - i)), mul_nonneg hx hy]
example (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : (∀ i ∈ Finset.range n, 2 * a ^ n ≤ a ^ i + a ^ (2 * n - i)) := @DtrLemma63 a ha n hn
#print axioms DtrLemma63
end S2Run_F0917_on0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0917_on0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0917_on0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0917_off4_5_1_lemma
theorem DtrLemma51 (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : ∀ x y : ℝ, 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x - y)]
example (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : (∀ x y : ℝ, 2 * x * y ≤ x ^ 2 + y ^ 2) := @DtrLemma51 a ha n hn
#print axioms DtrLemma51
end S2Run_F0917_off4_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0917_off4_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0917_off4_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0917_off4_5_3_lemma
theorem DtrLemma53 (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  intro x y hx hy
  nlinarith [sq_nonneg (x - y)]
example (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 2 * x * y ≤ x ^ 2 + y ^ 2) := @DtrLemma53 a ha n hn
#print axioms DtrLemma53
end S2Run_F0917_off4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0917_off4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0917_off4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0917_off2_4_1_lemma
theorem DtrLemma41 (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : ∀ i : ℕ, i < n → n + 1 + i = 2 * n - (n - 1 - i) := by
  intro i hi
  omega
example (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : (∀ i : ℕ, i < n → n + 1 + i = 2 * n - (n - 1 - i)) := @DtrLemma41 a ha n hn
#print axioms DtrLemma41
end S2Run_F0917_off2_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0917_off2_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0917_off2_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0917_off2_6_2_lemma
theorem DtrLemma62 (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : ∀ x y : ℝ, 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x - y)]
example (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : (∀ x y : ℝ, 2 * x * y ≤ x ^ 2 + y ^ 2) := @DtrLemma62 a ha n hn
#print axioms DtrLemma62
end S2Run_F0917_off2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0917_off2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0917_off2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0917_off2_6_3_lemma
theorem DtrLemma63 (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : ∀ j : ℕ, j ≤ 2 * n → 2 * n - (2 * n - j) = j := by
  intro j hj
  omega
example (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : (∀ j : ℕ, j ≤ 2 * n → 2 * n - (2 * n - j) = j) := @DtrLemma63 a ha n hn
#print axioms DtrLemma63
end S2Run_F0917_off2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0917_off2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0917_off2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0917_on4_4_2_lemma
theorem DtrLemma42 (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : 0 < ∑ i ∈ Finset.range (2 * n + 1), a ^ i := by
  apply Finset.sum_pos
  · intro i hi
    exact pow_pos ha i
  · simp
example (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : (0 < ∑ i ∈ Finset.range (2 * n + 1), a ^ i) := @DtrLemma42 a ha n hn
#print axioms DtrLemma42
end S2Run_F0917_on4_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0917_on4_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0917_on4_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on0_4_3_lemma
theorem DtrLemma13 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  have h1 : 0 < 1 + x := by positivity
  have h2 : 0 < 1 + y := by positivity
  field_simp
  nlinarith [mul_nonneg (mul_nonneg hx hy) (by linarith : 0 ≤ 2 + x + y)]
theorem DtrLemma43 (a b c : ℝ) : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → (x + y + z) / (1 + (x + y + z)) ≤ x / (1 + x) + y / (1 + y) + z / (1 + z) := by
  intro x y z hx hy hz
  have hxy := (@DtrLemma13 a b c) x y hx hy
  have hxyz := (@DtrLemma13 a b c) (x + y) z (add_nonneg hx hy) hz
  simp only [add_assoc] at hxyz ⊢
  linarith
example (a b c : ℝ) : (∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → (x + y + z) / (1 + (x + y + z)) ≤ x / (1 + x) + y / (1 + y) + z / (1 + z)) := @DtrLemma43 a b c
#print axioms DtrLemma43
end S2Run_F4577_on0_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on0_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_on0_4_3_lemma.DtrLemma13".toName]
  logInfo ("S2PASS/F4577_on0_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on0_5_2_lemma
theorem DtrLemma52 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one hx)
    (add_pos_of_pos_of_nonneg zero_lt_one (hx.trans hxy))]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma52 a b c
#print axioms DtrLemma52
end S2Run_F4577_on0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_on0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on0_5_3_full
theorem DtrLemma13 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  have h1 : 0 < 1 + x := by positivity
  have h2 : 0 < 1 + y := by positivity
  field_simp
  nlinarith [mul_nonneg (mul_nonneg hx hy) (by linarith : 0 ≤ 2 + x + y)]
theorem DtrGoal (a b c : ℝ) : abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
  set x := abs a
  set y := abs b
  set z := abs c
  have hx : 0 ≤ x := abs_nonneg a
  have hy : 0 ≤ y := abs_nonneg b
  have hz : 0 ≤ z := abs_nonneg c
  have htri : abs (a + b + c) ≤ x + y + z := by
    dsimp [x, y, z]
    linarith [abs_add_le (a + b) c, abs_add_le a b]
  have hmono : abs (a + b + c) / (1 + abs (a + b + c)) ≤
      (x + y + z) / (1 + (x + y + z)) := by
    have hdx : 0 < 1 + abs (a + b + c) := by positivity
    have hdy : 0 < 1 + (x + y + z) := by positivity
    rw [div_le_div_iff₀ hdx hdy]
    nlinarith [mul_nonneg (sub_nonneg.mpr htri) (show 0 ≤ 1 + (x + y + z) by positivity)]
  have hxy : (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) :=
    (@DtrLemma13 a b c) x y hx hy
  have hxyz : (x + y + z) / (1 + (x + y + z)) ≤
      (x + y) / (1 + (x + y)) + z / (1 + z) := by
    simpa only [add_assoc] using (@DtrLemma13 a b c) (x + y) z (add_nonneg hx hy) hz
  dsimp [x, y, z] at hmono hxy hxyz ⊢
  linarith
example (a b c : ℝ) : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F4577_on0_5_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on0_5_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_on0_5_3_full.DtrLemma13".toName]
  logInfo ("S2PASS/F4577_on0_5_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on0_6_1_lemma
theorem DtrLemma52 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one hx)
    (add_pos_of_pos_of_nonneg zero_lt_one (hx.trans hxy))]
  nlinarith
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrLemma61 (a b c : ℝ) : ∀ x y : ℝ, abs (x + y) / (1 + abs (x + y)) ≤ abs x / (1 + abs x) + abs y / (1 + abs y) := by
  intro x y
  calc
    abs (x + y) / (1 + abs (x + y)) ≤ (abs x + abs y) / (1 + (abs x + abs y)) :=
      (@DtrLemma52 a b c) (abs (x + y)) (abs x + abs y) (abs_nonneg _) (abs_add_le x y)
    _ ≤ abs x / (1 + abs x) + abs y / (1 + abs y) :=
      (@DtrLemma22 a b c) (abs x) (abs y) (abs_nonneg x) (abs_nonneg y)
example (a b c : ℝ) : (∀ x y : ℝ, abs (x + y) / (1 + abs (x + y)) ≤ abs x / (1 + abs x) + abs y / (1 + abs y)) := @DtrLemma61 a b c
#print axioms DtrLemma61
end S2Run_F4577_on0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_on0_6_1_lemma.DtrLemma52".toName,"S2Run_F4577_on0_6_1_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_on0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on0_6_2_lemma
theorem DtrLemma62 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one hx)
    (add_pos_of_pos_of_nonneg zero_lt_one (hx.trans hxy))]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma62 a b c
#print axioms DtrLemma62
end S2Run_F4577_on0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_on0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on0_6_4_lemma
theorem DtrLemma52 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one hx)
    (add_pos_of_pos_of_nonneg zero_lt_one (hx.trans hxy))]
  nlinarith
theorem DtrLemma64 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  exact (@DtrLemma52 a b c)
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma64 a b c
#print axioms DtrLemma64
end S2Run_F4577_on0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_on0_6_4_lemma.DtrLemma52".toName]
  logInfo ("S2PASS/F4577_on0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on1_5_1_lemma
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrLemma51 (a b c : ℝ) : ∀ x y : ℝ, abs (x + y) / (1 + abs (x + y)) ≤ abs x / (1 + abs x) + abs y / (1 + abs y) := by
  intro x y
  have hd₁ : 0 < 1 + abs (x + y) := by positivity
  have hd₂ : 0 < 1 + (abs x + abs y) := by
    have hx := abs_nonneg x
    have hy := abs_nonneg y
    linarith
  have hm : abs (x + y) / (1 + abs (x + y)) ≤ (abs x + abs y) / (1 + (abs x + abs y)) := by
    rw [div_le_div_iff₀ hd₁ hd₂]
    nlinarith [abs_add_le x y]
  exact hm.trans ((@DtrLemma22 a b c) (abs x) (abs y) (abs_nonneg x) (abs_nonneg y))
example (a b c : ℝ) : (∀ x y : ℝ, abs (x + y) / (1 + abs (x + y)) ≤ abs x / (1 + abs x) + abs y / (1 + abs y)) := @DtrLemma51 a b c
#print axioms DtrLemma51
end S2Run_F4577_on1_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on1_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_on1_5_1_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_on1_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on1_5_2_lemma
theorem DtrLemma52 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma52 a b c
#print axioms DtrLemma52
end S2Run_F4577_on1_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on1_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_on1_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on1_5_4_lemma
theorem DtrLemma54 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  rw [div_le_div_iff₀ hx1 hy1]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma54 a b c
#print axioms DtrLemma54
end S2Run_F4577_on1_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on1_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_on1_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on1_6_2_lemma
theorem DtrLemma62 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma62 a b c
#print axioms DtrLemma62
end S2Run_F4577_on1_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on1_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_on1_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on1_6_3_lemma
theorem DtrLemma52 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)]
  nlinarith
theorem DtrLemma63 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  exact (@DtrLemma52 a b c)
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma63 a b c
#print axioms DtrLemma63
end S2Run_F4577_on1_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on1_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_on1_6_3_lemma.DtrLemma52".toName]
  logInfo ("S2PASS/F4577_on1_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on1_6_4_lemma
theorem DtrLemma64 (a b c : ℝ) : ∀ a b c : ℝ, abs (a + b + c) ≤ abs a + abs b + abs c := by
  intro a b c
  have h₁ := abs_add_le a b
  have h₂ := abs_add_le (a + b) c
  linarith
example (a b c : ℝ) : (∀ a b c : ℝ, abs (a + b + c) ≤ abs a + abs b + abs c) := @DtrLemma64 a b c
#print axioms DtrLemma64
end S2Run_F4577_on1_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on1_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_on1_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on1_6_4_full
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrGoal (a b c : ℝ) : abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
  have hmono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
    intro x y hx hxy
    have hx1 : 0 < 1 + x := by linarith
    have hy1 : 0 < 1 + y := by linarith
    rw [div_le_div_iff₀ hx1 hy1]
    nlinarith
  have htri : abs (a + b + c) ≤ abs a + abs b + abs c := by
    have h₁ := abs_add_le a b
    have h₂ := abs_add_le (a + b) c
    linarith
  calc
    abs (a + b + c) / (1 + abs (a + b + c))
        ≤ (abs a + abs b + abs c) / (1 + (abs a + abs b + abs c)) :=
      hmono _ _ (abs_nonneg _) htri
    _ ≤ (abs a + abs b) / (1 + (abs a + abs b)) + abs c / (1 + abs c) :=
      (@DtrLemma22 a b c) (abs a + abs b) (abs c) (by positivity) (abs_nonneg _)
    _ ≤ (abs a / (1 + abs a) + abs b / (1 + abs b)) + abs c / (1 + abs c) := by
      have h := (@DtrLemma22 a b c) (abs a) (abs b) (abs_nonneg _) (abs_nonneg _)
      linarith
    _ = abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by ring
example (a b c : ℝ) : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F4577_on1_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on1_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_on1_6_4_full.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_on1_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on2_4_2_lemma
theorem DtrLemma42 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma42 a b c
#print axioms DtrLemma42
end S2Run_F4577_on2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_on2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on2_5_1_lemma
theorem DtrLemma42 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrLemma51 (a b c : ℝ) : ∀ x y : ℝ, abs (x + y) / (1 + abs (x + y)) ≤ abs x / (1 + abs x) + abs y / (1 + abs y) := by
  intro x y
  calc
    abs (x + y) / (1 + abs (x + y)) ≤ (abs x + abs y) / (1 + (abs x + abs y)) :=
      (@DtrLemma42 a b c) (abs (x + y)) (abs x + abs y) (abs_nonneg _) (abs_add_le x y)
    _ ≤ abs x / (1 + abs x) + abs y / (1 + abs y) :=
      (@DtrLemma22 a b c) (abs x) (abs y) (abs_nonneg x) (abs_nonneg y)
example (a b c : ℝ) : (∀ x y : ℝ, abs (x + y) / (1 + abs (x + y)) ≤ abs x / (1 + abs x) + abs y / (1 + abs y)) := @DtrLemma51 a b c
#print axioms DtrLemma51
end S2Run_F4577_on2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_on2_5_1_lemma.DtrLemma42".toName,"S2Run_F4577_on2_5_1_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_on2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on2_5_4_lemma
theorem DtrLemma54 (a b c : ℝ) : abs (a + b + c) ≤ abs a + abs b + abs c := by
  calc
    abs (a + b + c) ≤ abs (a + b) + abs c := abs_add_le (a + b) c
    _ ≤ (abs a + abs b) + abs c := add_le_add (abs_add_le a b) le_rfl
example (a b c : ℝ) : (abs (a + b + c) ≤ abs a + abs b + abs c) := @DtrLemma54 a b c
#print axioms DtrLemma54
end S2Run_F4577_on2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_on2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on2_6_1_full
theorem DtrLemma42 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrGoal (a b c : ℝ) : abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
  have h (x y : ℝ) : abs (x + y) / (1 + abs (x + y)) ≤ abs x / (1 + abs x) + abs y / (1 + abs y) := by
    calc
      abs (x + y) / (1 + abs (x + y)) ≤ (abs x + abs y) / (1 + (abs x + abs y)) :=
        (@DtrLemma42 a b c) (abs (x + y)) (abs x + abs y) (abs_nonneg _) (abs_add_le x y)
      _ ≤ abs x / (1 + abs x) + abs y / (1 + abs y) :=
        (@DtrLemma22 a b c) (abs x) (abs y) (abs_nonneg x) (abs_nonneg y)
  calc
    abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs (a + b) / (1 + abs (a + b)) + abs c / (1 + abs c) := h (a + b) c
    _ ≤ (abs a / (1 + abs a) + abs b / (1 + abs b)) + abs c / (1 + abs c) :=
      add_le_add_left (h a b) _
    _ = abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by ring
example (a b c : ℝ) : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F4577_on2_6_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on2_6_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_on2_6_1_full.DtrLemma42".toName,"S2Run_F4577_on2_6_1_full.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_on2_6_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on2_6_2_lemma
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrLemma62 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  exact (@DtrLemma22 a b c)
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y)) := @DtrLemma62 a b c
#print axioms DtrLemma62
end S2Run_F4577_on2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_on2_6_2_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_on2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on2_6_2_full
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrGoal (a b c : ℝ) : abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
  have hmono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
    intro x y hx hxy
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have htri : abs (a + b + c) ≤ abs a + abs b + abs c := by
    calc
      abs (a + b + c) ≤ abs (a + b) + abs c := abs_add_le _ _
      _ ≤ (abs a + abs b) + abs c := add_le_add (abs_add_le a b) le_rfl
  have h1 := (@DtrLemma22 a b c) (abs a) (abs b) (abs_nonneg a) (abs_nonneg b)
  have h2 := (@DtrLemma22 a b c) (abs a + abs b) (abs c)
    (add_nonneg (abs_nonneg a) (abs_nonneg b)) (abs_nonneg c)
  calc
    abs (a + b + c) / (1 + abs (a + b + c)) ≤
        (abs a + abs b + abs c) / (1 + (abs a + abs b + abs c)) :=
      hmono _ _ (by positivity) htri
    _ ≤ (abs a + abs b) / (1 + (abs a + abs b)) + abs c / (1 + abs c) := h2
    _ ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) :=
      add_le_add h1 le_rfl
example (a b c : ℝ) : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F4577_on2_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on2_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_on2_6_2_full.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_on2_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_off0_5_2_lemma
theorem DtrLemma52 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  have hy : 0 ≤ y := le_trans hx hxy
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hxy)]
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma52 a b c
#print axioms DtrLemma52
end S2Run_F4577_off0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_off0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_off0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_off0_6_1_lemma
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrLemma61 (a b c : ℝ) : ∀ x y : ℝ, abs (x + y) / (1 + abs (x + y)) ≤ abs x / (1 + abs x) + abs y / (1 + abs y) := by
  intro x y
  have hm : ∀ u v : ℝ, 0 ≤ u → u ≤ v → u / (1 + u) ≤ v / (1 + v) := by
    intro u v hu huv
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  calc
    abs (x + y) / (1 + abs (x + y)) ≤ (abs x + abs y) / (1 + (abs x + abs y)) :=
      hm _ _ (abs_nonneg _) (abs_add_le x y)
    _ ≤ abs x / (1 + abs x) + abs y / (1 + abs y) :=
      (@DtrLemma22 a b c) (abs x) (abs y) (abs_nonneg x) (abs_nonneg y)
example (a b c : ℝ) : (∀ x y : ℝ, abs (x + y) / (1 + abs (x + y)) ≤ abs x / (1 + abs x) + abs y / (1 + abs y)) := @DtrLemma61 a b c
#print axioms DtrLemma61
end S2Run_F4577_off0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_off0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_off0_6_1_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_off0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_off0_6_2_lemma
theorem DtrLemma62 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  have hy : 0 ≤ y := le_trans hx hxy
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hxy)]
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma62 a b c
#print axioms DtrLemma62
end S2Run_F4577_off0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_off0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_off0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_off0_6_3_full
theorem DtrLemma13 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  have h1 : 0 < 1 + x := by positivity
  have h2 : 0 < 1 + y := by positivity
  field_simp
  nlinarith [mul_nonneg (mul_nonneg hx hy) (by linarith : 0 ≤ 2 + x + y)]
theorem DtrGoal (a b c : ℝ) : abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
  set x := abs a
  set y := abs b
  set z := abs c
  have hx : 0 ≤ x := abs_nonneg a
  have hy : 0 ≤ y := abs_nonneg b
  have hz : 0 ≤ z := abs_nonneg c
  have htri : abs (a + b + c) ≤ x + y + z := by
    dsimp [x, y, z]
    linarith [abs_add_le (a + b) c, abs_add_le a b]
  have hmono : abs (a + b + c) / (1 + abs (a + b + c)) ≤
      (x + y + z) / (1 + (x + y + z)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (abs_nonneg (a + b + c)) (sub_nonneg.mpr htri)]
  have hxy : (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) :=
    (@DtrLemma13 a b c) x y hx hy
  have hxyz : (x + y + z) / (1 + (x + y + z)) ≤
      (x + y) / (1 + (x + y)) + z / (1 + z) := by
    exact (@DtrLemma13 a b c) (x + y) z (add_nonneg hx hy) hz
  dsimp [x, y, z] at hmono hxy hxyz ⊢
  linarith
example (a b c : ℝ) : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F4577_off0_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_off0_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_off0_6_3_full.DtrLemma13".toName]
  logInfo ("S2PASS/F4577_off0_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on3_4_1_lemma
theorem DtrLemma41 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  rw [div_le_div_iff₀ hx1 hy1]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma41 a b c
#print axioms DtrLemma41
end S2Run_F4577_on3_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on3_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_on3_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on3_5_1_lemma
theorem DtrLemma51 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  apply (div_le_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)).2
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma51 a b c
#print axioms DtrLemma51
end S2Run_F4577_on3_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on3_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_on3_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on3_6_1_full
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrLemma41 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  rw [div_le_div_iff₀ hx1 hy1]
  nlinarith
theorem DtrGoal (a b c : ℝ) : abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
  have hx : 0 ≤ abs a := abs_nonneg a
  have hy : 0 ≤ abs b := abs_nonneg b
  have hz : 0 ≤ abs c := abs_nonneg c
  have hxy : 0 ≤ abs a + abs b := add_nonneg hx hy
  have h1 := (@DtrLemma22 a b c) (abs a) (abs b) hx hy
  have h2 := (@DtrLemma22 a b c) (abs a + abs b) (abs c) hxy hz
  have hm : abs (a + b + c) / (1 + abs (a + b + c)) ≤
      (abs a + abs b + abs c) / (1 + (abs a + abs b + abs c)) := by
    apply (@DtrLemma41 a b c)
    · exact abs_nonneg _
    · have h := abs_add_le (a + b) c
      have h' := abs_add_le a b
      linarith
  linarith
example (a b c : ℝ) : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F4577_on3_6_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on3_6_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_on3_6_1_full.DtrLemma22".toName,"S2Run_F4577_on3_6_1_full.DtrLemma41".toName]
  logInfo ("S2PASS/F4577_on3_6_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on3_6_2_lemma
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrLemma62 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  exact (@DtrLemma22 a b c)
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y)) := @DtrLemma62 a b c
#print axioms DtrLemma62
end S2Run_F4577_on3_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on3_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_on3_6_2_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_on3_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on3_6_3_lemma
theorem DtrLemma63 (a b c : ℝ) : abs (a + b + c) ≤ abs a + abs b + abs c := by
  calc
    abs (a + b + c) ≤ abs (a + b) + abs c := abs_add_le (a + b) c
    _ ≤ (abs a + abs b) + abs c := add_le_add (abs_add_le a b) le_rfl
example (a b c : ℝ) : (abs (a + b + c) ≤ abs a + abs b + abs c) := @DtrLemma63 a b c
#print axioms DtrLemma63
end S2Run_F4577_on3_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on3_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_on3_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on3_6_4_lemma
theorem DtrLemma64 (a b c : ℝ) : ∀ a b c : ℝ, abs (a + b + c) ≤ abs a + abs b + abs c := by
  intro a b c
  calc
    abs (a + b + c) ≤ abs (a + b) + abs c := abs_add_le (a + b) c
    _ ≤ (abs a + abs b) + abs c := add_le_add (abs_add_le a b) le_rfl
example (a b c : ℝ) : (∀ a b c : ℝ, abs (a + b + c) ≤ abs a + abs b + abs c) := @DtrLemma64 a b c
#print axioms DtrLemma64
end S2Run_F4577_on3_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on3_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_on3_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_off2_4_2_lemma
theorem DtrLemma42 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  apply (div_le_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)).2
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma42 a b c
#print axioms DtrLemma42
end S2Run_F4577_off2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_off2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_off2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_off2_4_3_lemma
theorem DtrLemma43 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  have hy : 0 ≤ y := le_trans hx hxy
  apply (div_le_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)).2
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma43 a b c
#print axioms DtrLemma43
end S2Run_F4577_off2_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_off2_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_off2_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_off2_5_2_lemma
theorem DtrLemma52 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  apply (div_le_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)).2
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma52 a b c
#print axioms DtrLemma52
end S2Run_F4577_off2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_off2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_off2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_off2_5_4_lemma
theorem DtrLemma54 (a b c : ℝ) : ∀ a b c : ℝ, abs (a + b + c) ≤ abs a + abs b + abs c := by
  intro a b c
  calc
    abs (a + b + c) ≤ abs (a + b) + abs c := abs_add_le (a + b) c
    _ ≤ (abs a + abs b) + abs c := add_le_add (abs_add_le a b) le_rfl
example (a b c : ℝ) : (∀ a b c : ℝ, abs (a + b + c) ≤ abs a + abs b + abs c) := @DtrLemma54 a b c
#print axioms DtrLemma54
end S2Run_F4577_off2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_off2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_off2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_off2_6_1_lemma
theorem DtrLemma61 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hy hxy
  rw [div_le_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma61 a b c
#print axioms DtrLemma61
end S2Run_F4577_off2_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_off2_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_off2_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_off2_6_3_lemma
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrLemma63 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  exact (@DtrLemma22 a b c)
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y)) := @DtrLemma63 a b c
#print axioms DtrLemma63
end S2Run_F4577_off2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_off2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_off2_6_3_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_off2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on4_4_3_lemma
theorem DtrLemma43 (a b c : ℝ) : ∀ x : ℝ, 0 ≤ x → x / (1 + x) ≤ x / (1 + x) := by
  intro x hx
  exact le_rfl
example (a b c : ℝ) : (∀ x : ℝ, 0 ≤ x → x / (1 + x) ≤ x / (1 + x)) := @DtrLemma43 a b c
#print axioms DtrLemma43
end S2Run_F4577_on4_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on4_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_on4_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on4_4_4_lemma
theorem DtrLemma44 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma44 a b c
#print axioms DtrLemma44
end S2Run_F4577_on4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_on4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on4_5_4_lemma
theorem DtrLemma54 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma54 a b c
#print axioms DtrLemma54
end S2Run_F4577_on4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_on4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on4_6_1_full
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrLemma54 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)]
  nlinarith
theorem DtrGoal (a b c : ℝ) : abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
  have h1 := (@DtrLemma22 a b c) (abs a) (abs b) (abs_nonneg a) (abs_nonneg b)
  have h2 := (@DtrLemma22 a b c) (abs a + abs b) (abs c)
    (add_nonneg (abs_nonneg a) (abs_nonneg b)) (abs_nonneg c)
  have htri : abs (a + b + c) ≤ abs a + abs b + abs c := by
    calc
      abs (a + b + c) ≤ abs (a + b) + abs c := abs_add_le _ _
      _ ≤ (abs a + abs b) + abs c := add_le_add (abs_add_le a b) le_rfl
  have hm := (@DtrLemma54 a b c) (abs (a + b + c)) (abs a + abs b + abs c)
    (abs_nonneg _) htri
  linarith
example (a b c : ℝ) : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F4577_on4_6_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on4_6_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_on4_6_1_full.DtrLemma22".toName,"S2Run_F4577_on4_6_1_full.DtrLemma54".toName]
  logInfo ("S2PASS/F4577_on4_6_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on4_6_3_lemma
theorem DtrLemma63 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  apply (div_le_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)).2
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma63 a b c
#print axioms DtrLemma63
end S2Run_F4577_on4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on4_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_on4_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_on4_6_4_lemma
theorem DtrLemma64 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma64 a b c
#print axioms DtrLemma64
end S2Run_F4577_on4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_on4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_on4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_off4_4_2_lemma
theorem DtrLemma42 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  apply (div_le_div_iff₀ hx1 hy1).2
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma42 a b c
#print axioms DtrLemma42
end S2Run_F4577_off4_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_off4_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_off4_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_off4_4_3_lemma
theorem DtrLemma43 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hy hxy
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma43 a b c
#print axioms DtrLemma43
end S2Run_F4577_off4_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_off4_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_off4_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_off4_5_2_full
theorem DtrLemma42 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  apply (div_le_div_iff₀ hx1 hy1).2
  nlinarith
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrGoal (a b c : ℝ) : abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
  have htri : abs (a + b + c) ≤ abs a + abs b + abs c := by
    have h1 := abs_add_le a b
    have h2 := abs_add_le (a + b) c
    linarith
  have hmono := (@DtrLemma42 a b c) (abs (a + b + c)) (abs a + abs b + abs c) (abs_nonneg _) htri
  have hxy := (@DtrLemma22 a b c) (abs a) (abs b) (abs_nonneg _) (abs_nonneg _)
  have hxyz := (@DtrLemma22 a b c) (abs a + abs b) (abs c)
    (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
  calc
    abs (a + b + c) / (1 + abs (a + b + c))
        ≤ (abs a + abs b + abs c) / (1 + (abs a + abs b + abs c)) := hmono
    _ ≤ (abs a + abs b) / (1 + (abs a + abs b)) + abs c / (1 + abs c) := hxyz
    _ ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by linarith
example (a b c : ℝ) : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F4577_off4_5_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_off4_5_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_off4_5_2_full.DtrLemma42".toName,"S2Run_F4577_off4_5_2_full.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_off4_5_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_off4_5_4_lemma
theorem DtrLemma54 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)]
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hxy)]
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma54 a b c
#print axioms DtrLemma54
end S2Run_F4577_off4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_off4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_off4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_off4_6_1_lemma
theorem DtrLemma61 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma61 a b c
#print axioms DtrLemma61
end S2Run_F4577_off4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_off4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_off4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_off4_6_2_full
theorem DtrLemma42 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  apply (div_le_div_iff₀ hx1 hy1).2
  nlinarith
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrGoal (a b c : ℝ) : abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
  have htri : abs (a + b + c) ≤ abs a + abs b + abs c := by
    have h1 := abs_add_le a b
    have h2 := abs_add_le (a + b) c
    linarith
  have hmono := (@DtrLemma42 a b c) (abs (a + b + c)) (abs a + abs b + abs c) (abs_nonneg _) htri
  have hxy := (@DtrLemma22 a b c) (abs a) (abs b) (abs_nonneg _) (abs_nonneg _)
  have hxyz := (@DtrLemma22 a b c) (abs a + abs b) (abs c)
    (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
  calc
    abs (a + b + c) / (1 + abs (a + b + c))
        ≤ (abs a + abs b + abs c) / (1 + (abs a + abs b + abs c)) := hmono
    _ ≤ (abs a + abs b) / (1 + (abs a + abs b)) + abs c / (1 + abs c) := hxyz
    _ ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by linarith
example (a b c : ℝ) : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F4577_off4_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_off4_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_off4_6_2_full.DtrLemma42".toName,"S2Run_F4577_off4_6_2_full.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_off4_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_off4_6_3_full
theorem DtrLemma43 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hy hxy
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrGoal (a b c : ℝ) : abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
  have hx : 0 ≤ abs a := abs_nonneg a
  have hy : 0 ≤ abs b := abs_nonneg b
  have hz : 0 ≤ abs c := abs_nonneg c
  have hxy : 0 ≤ abs a + abs b := add_nonneg hx hy
  have hxyz : 0 ≤ abs a + abs b + abs c := add_nonneg hxy hz
  calc
    abs (a + b + c) / (1 + abs (a + b + c)) ≤
        (abs a + abs b + abs c) / (1 + (abs a + abs b + abs c)) :=
      (@DtrLemma43 a b c) _ _ (by positivity) hxyz (by
        linarith [abs_add_le a b, abs_add_le (a + b) c])
    _ ≤ (abs a + abs b) / (1 + (abs a + abs b)) +
        abs c / (1 + abs c) :=
      (@DtrLemma22 a b c) _ _ hxy hz
    _ ≤ abs a / (1 + abs a) + abs b / (1 + abs b) +
        abs c / (1 + abs c) := by
      linarith [(@DtrLemma22 a b c) (abs a) (abs b) hx hy]
example (a b c : ℝ) : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F4577_off4_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_off4_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_off4_6_3_full.DtrLemma43".toName,"S2Run_F4577_off4_6_3_full.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_off4_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_off4_6_4_lemma
theorem DtrLemma64 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)]
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hxy)]
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma64 a b c
#print axioms DtrLemma64
end S2Run_F4577_off4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_off4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_off4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_roff2_4_2_lemma
theorem DtrLemma42 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma42 a b c
#print axioms DtrLemma42
end S2Run_F4577_roff2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_roff2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_roff2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_roff2_5_2_lemma
theorem DtrLemma52 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma52 a b c
#print axioms DtrLemma52
end S2Run_F4577_roff2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_roff2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_roff2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_roff2_5_3_lemma
theorem DtrLemma53 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma53 a b c
#print axioms DtrLemma53
end S2Run_F4577_roff2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_roff2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_roff2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_roff2_6_2_lemma
theorem DtrLemma62 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma62 a b c
#print axioms DtrLemma62
end S2Run_F4577_roff2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_roff2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_roff2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_roff2_6_3_lemma
theorem DtrLemma63 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma63 a b c
#print axioms DtrLemma63
end S2Run_F4577_roff2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_roff2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_roff2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron2_5_1_lemma
theorem DtrLemma51 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma51 a b c
#print axioms DtrLemma51
end S2Run_F4577_ron2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_ron2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron2_5_3_lemma
theorem DtrLemma53 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma53 a b c
#print axioms DtrLemma53
end S2Run_F4577_ron2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_ron2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron2_6_1_lemma
theorem DtrLemma61 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma61 a b c
#print axioms DtrLemma61
end S2Run_F4577_ron2_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron2_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_ron2_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron2_6_1_full
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrGoal (a b c : ℝ) : abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
  have hf (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
      x / (1 + x) ≤ y / (1 + y) := by
    rw [div_le_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)]
    nlinarith
  have h (x y : ℝ) :
      abs (x + y) / (1 + abs (x + y)) ≤
        abs x / (1 + abs x) + abs y / (1 + abs y) := by
    calc
      abs (x + y) / (1 + abs (x + y)) ≤
          (abs x + abs y) / (1 + (abs x + abs y)) :=
        hf _ _ (abs_nonneg _) (by linarith [abs_add_le x y])
      _ ≤ abs x / (1 + abs x) + abs y / (1 + abs y) :=
        (@DtrLemma22 a b c) (abs x) (abs y) (abs_nonneg x) (abs_nonneg y)
  calc
    abs (a + b + c) / (1 + abs (a + b + c)) ≤
        abs (a + b) / (1 + abs (a + b)) + abs c / (1 + abs c) := h (a + b) c
    _ ≤ (abs a / (1 + abs a) + abs b / (1 + abs b)) + abs c / (1 + abs c) :=
      add_le_add (h a b) le_rfl
    _ = abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by ring
example (a b c : ℝ) : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F4577_ron2_6_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron2_6_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_ron2_6_1_full.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_ron2_6_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron2_6_2_full
theorem DtrLemma51 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)]
  nlinarith
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrGoal (a b c : ℝ) : abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
  calc
    abs (a + b + c) / (1 + abs (a + b + c))
        ≤ (abs a + abs b + abs c) / (1 + (abs a + abs b + abs c)) := by
          apply (@DtrLemma51 a b c) (abs (a + b + c)) (abs a + abs b + abs c) (abs_nonneg _)
          calc
            abs (a + b + c) ≤ abs (a + b) + abs c := abs_add_le (a + b) c
            _ ≤ abs a + abs b + abs c := by linarith [abs_add_le a b]
    _ ≤ (abs a + abs b) / (1 + (abs a + abs b)) + abs c / (1 + abs c) := by
          exact (@DtrLemma22 a b c) (abs a + abs b) (abs c)
            (add_nonneg (abs_nonneg a) (abs_nonneg b)) (abs_nonneg c)
    _ ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
          have h := (@DtrLemma22 a b c) (abs a) (abs b) (abs_nonneg a) (abs_nonneg b)
          linarith
example (a b c : ℝ) : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F4577_ron2_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron2_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_ron2_6_2_full.DtrLemma51".toName,"S2Run_F4577_ron2_6_2_full.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_ron2_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron2_6_3_lemma
theorem DtrLemma63 (a b c : ℝ) : ∀ a b c : ℝ, abs (a + b + c) ≤ abs a + abs b + abs c := by
  intro a b c
  calc
    abs (a + b + c) ≤ abs (a + b) + abs c := abs_add_le (a + b) c
    _ ≤ (abs a + abs b) + abs c := add_le_add (abs_add_le a b) le_rfl
example (a b c : ℝ) : (∀ a b c : ℝ, abs (a + b + c) ≤ abs a + abs b + abs c) := @DtrLemma63 a b c
#print axioms DtrLemma63
end S2Run_F4577_ron2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_ron2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron2_6_3_full
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrGoal (a b c : ℝ) : abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
  have hf : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
    intro x y hx hxy
    rw [div_le_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)]
    nlinarith
  have htri : abs (a + b + c) ≤ abs a + abs b + abs c := by
    calc
      abs (a + b + c) ≤ abs (a + b) + abs c := abs_add_le (a + b) c
      _ ≤ (abs a + abs b) + abs c := add_le_add (abs_add_le a b) le_rfl
  calc
    abs (a + b + c) / (1 + abs (a + b + c))
        ≤ (abs a + abs b + abs c) / (1 + (abs a + abs b + abs c)) :=
      hf _ _ (abs_nonneg _) htri
    _ ≤ (abs a + abs b) / (1 + (abs a + abs b)) + abs c / (1 + abs c) := by
      apply (@DtrLemma22 a b c)
      · linarith [abs_nonneg a, abs_nonneg b]
      · exact abs_nonneg c
    _ ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
      have h2 := (@DtrLemma22 a b c) (abs a) (abs b) (abs_nonneg a) (abs_nonneg b)
      linarith
example (a b c : ℝ) : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F4577_ron2_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron2_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_ron2_6_3_full.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_ron2_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron2_6_4_lemma
theorem DtrLemma64 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 1 + x by linarith)]
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma64 a b c
#print axioms DtrLemma64
end S2Run_F4577_ron2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_ron2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_roff4_4_1_lemma
theorem DtrLemma41 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 + y := by linarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma41 a b c
#print axioms DtrLemma41
end S2Run_F4577_roff4_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_roff4_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_roff4_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_roff4_4_2_lemma
theorem DtrLemma42 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  have hy : 0 ≤ y := le_trans hx hxy
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_nonneg hx hy]
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma42 a b c
#print axioms DtrLemma42
end S2Run_F4577_roff4_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_roff4_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_roff4_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_roff4_4_3_lemma
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrLemma43 (a b c : ℝ) : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → (x + y + z) / (1 + (x + y + z)) ≤ x / (1 + x) + y / (1 + y) + z / (1 + z) := by
  intro x y z hx hy hz
  have h₁ := (@DtrLemma22 a b c) x y hx hy
  have h₂ := (@DtrLemma22 a b c) (x + y) z (add_nonneg hx hy) hz
  linarith
example (a b c : ℝ) : (∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → (x + y + z) / (1 + (x + y + z)) ≤ x / (1 + x) + y / (1 + y) + z / (1 + z)) := @DtrLemma43 a b c
#print axioms DtrLemma43
end S2Run_F4577_roff4_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_roff4_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_roff4_4_3_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_roff4_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_roff4_4_4_lemma
theorem DtrLemma44 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  rw [div_le_div_iff₀ hx1 hy1]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma44 a b c
#print axioms DtrLemma44
end S2Run_F4577_roff4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_roff4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_roff4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_roff4_5_2_full
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrGoal (a b c : ℝ) : abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
  have htri : abs (a + b + c) ≤ abs a + abs b + abs c := by
    linarith [abs_add_le (a + b) c, abs_add_le a b]
  have hmono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
    intro x y hx hxy
    have hy : 0 ≤ y := le_trans hx hxy
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_nonneg hx hy]
  calc
    abs (a + b + c) / (1 + abs (a + b + c))
        ≤ (abs a + abs b + abs c) / (1 + (abs a + abs b + abs c)) :=
          hmono _ _ (abs_nonneg _) htri
    _ ≤ (abs a + abs b) / (1 + (abs a + abs b)) + abs c / (1 + abs c) :=
          (@DtrLemma22 a b c) _ _ (add_nonneg (abs_nonneg a) (abs_nonneg b)) (abs_nonneg c)
    _ ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
          linarith [(@DtrLemma22 a b c) (abs a) (abs b) (abs_nonneg a) (abs_nonneg b)]
example (a b c : ℝ) : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F4577_roff4_5_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_roff4_5_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_roff4_5_2_full.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_roff4_5_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_roff4_5_4_lemma
theorem DtrLemma54 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  rw [div_le_div_iff₀ hx1 hy1]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma54 a b c
#print axioms DtrLemma54
end S2Run_F4577_roff4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_roff4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_roff4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_roff4_6_2_lemma
theorem DtrLemma62 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  have hy : 0 ≤ y := le_trans hx hxy
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_nonneg hx hy]
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma62 a b c
#print axioms DtrLemma62
end S2Run_F4577_roff4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_roff4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_roff4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_roff4_6_2_full
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrGoal (a b c : ℝ) : abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
  have htri : abs (a + b + c) ≤ abs a + abs b + abs c := by
    linarith [abs_add_le (a + b) c, abs_add_le a b]
  have hmono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
    intro x y hx hxy
    have hy : 0 ≤ y := le_trans hx hxy
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_nonneg hx hy]
  calc
    abs (a + b + c) / (1 + abs (a + b + c))
        ≤ (abs a + abs b + abs c) / (1 + (abs a + abs b + abs c)) :=
          hmono _ _ (abs_nonneg _) htri
    _ ≤ (abs a + abs b) / (1 + (abs a + abs b)) + abs c / (1 + abs c) :=
          (@DtrLemma22 a b c) _ _ (add_nonneg (abs_nonneg a) (abs_nonneg b)) (abs_nonneg c)
    _ ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
          linarith [(@DtrLemma22 a b c) (abs a) (abs b) (abs_nonneg a) (abs_nonneg b)]
example (a b c : ℝ) : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F4577_roff4_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_roff4_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_roff4_6_2_full.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_roff4_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_roff4_6_4_lemma
theorem DtrLemma64 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  rw [div_le_div_iff₀ hx1 hy1]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma64 a b c
#print axioms DtrLemma64
end S2Run_F4577_roff4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_roff4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_roff4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_roff4_6_4_full
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrGoal (a b c : ℝ) : abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
  have mono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
    intro x y hx hxy
    have hx1 : 0 < 1 + x := by linarith
    have hy1 : 0 < 1 + y := by linarith
    rw [div_le_div_iff₀ hx1 hy1]
    nlinarith
  have htri : abs (a + b + c) ≤ abs a + abs b + abs c := by
    calc
      abs (a + b + c) ≤ abs (a + b) + abs c := abs_add_le (a + b) c
      _ ≤ (abs a + abs b) + abs c := add_le_add_left (abs_add_le a b) (abs c)
  calc
    abs (a + b + c) / (1 + abs (a + b + c))
        ≤ (abs a + abs b + abs c) / (1 + (abs a + abs b + abs c)) :=
          mono _ _ (abs_nonneg _) htri
    _ ≤ (abs a + abs b) / (1 + (abs a + abs b)) + abs c / (1 + abs c) :=
          (@DtrLemma22 a b c) (abs a + abs b) (abs c) (add_nonneg (abs_nonneg a) (abs_nonneg b)) (abs_nonneg c)
    _ ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
          have h := (@DtrLemma22 a b c) (abs a) (abs b) (abs_nonneg a) (abs_nonneg b)
          linarith
example (a b c : ℝ) : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F4577_roff4_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_roff4_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_roff4_6_4_full.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_roff4_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron4_4_1_lemma
theorem DtrLemma41 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma41 a b c
#print axioms DtrLemma41
end S2Run_F4577_ron4_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron4_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_ron4_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron4_4_3_lemma
theorem DtrLemma43 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  rw [div_le_div_iff₀ hx1 hy1]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma43 a b c
#print axioms DtrLemma43
end S2Run_F4577_ron4_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron4_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_ron4_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron4_5_1_lemma
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrLemma51 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  exact (@DtrLemma22 a b c)
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y)) := @DtrLemma51 a b c
#print axioms DtrLemma51
end S2Run_F4577_ron4_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron4_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_ron4_5_1_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_ron4_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron4_5_2_lemma
theorem DtrLemma52 (a b c : ℝ) : abs (a + b + c) ≤ abs a + abs b + abs c := by
  calc
    abs (a + b + c) ≤ abs (a + b) + abs c := abs_add_le (a + b) c
    _ ≤ (abs a + abs b) + abs c := add_le_add (abs_add_le a b) le_rfl
example (a b c : ℝ) : (abs (a + b + c) ≤ abs a + abs b + abs c) := @DtrLemma52 a b c
#print axioms DtrLemma52
end S2Run_F4577_ron4_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron4_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_ron4_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron4_5_2_full
theorem DtrLemma41 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrGoal (a b c : ℝ) : abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
  have htri : abs (a + b + c) ≤ abs a + abs b + abs c := by
    calc
      abs (a + b + c) ≤ abs (a + b) + abs c := abs_add_le (a + b) c
      _ ≤ (abs a + abs b) + abs c := add_le_add (abs_add_le a b) le_rfl
  calc
    abs (a + b + c) / (1 + abs (a + b + c))
        ≤ (abs a + abs b + abs c) / (1 + (abs a + abs b + abs c)) :=
      (@DtrLemma41 a b c) _ _ (by positivity) htri
    _ ≤ (abs a + abs b) / (1 + (abs a + abs b)) + abs c / (1 + abs c) :=
      (@DtrLemma22 a b c) (abs a + abs b) (abs c) (add_nonneg (abs_nonneg a) (abs_nonneg b)) (abs_nonneg c)
    _ ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
      have h := (@DtrLemma22 a b c) (abs a) (abs b) (abs_nonneg a) (abs_nonneg b)
      linarith
example (a b c : ℝ) : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F4577_ron4_5_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron4_5_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_ron4_5_2_full.DtrLemma41".toName,"S2Run_F4577_ron4_5_2_full.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_ron4_5_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron4_6_1_lemma
theorem DtrLemma61 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma61 a b c
#print axioms DtrLemma61
end S2Run_F4577_ron4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_ron4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron4_6_2_lemma
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrLemma62 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  exact (@DtrLemma22 a b c)
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y)) := @DtrLemma62 a b c
#print axioms DtrLemma62
end S2Run_F4577_ron4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_ron4_6_2_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_ron4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron4_6_2_full
theorem DtrLemma43 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  rw [div_le_div_iff₀ hx1 hy1]
  nlinarith
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrGoal (a b c : ℝ) : abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
  have htri : abs (a + b + c) ≤ abs a + abs b + abs c := by
    calc
      abs (a + b + c) ≤ abs (a + b) + abs c := abs_add_le (a + b) c
      _ ≤ (abs a + abs b) + abs c := add_le_add (abs_add_le a b) le_rfl
  calc
    abs (a + b + c) / (1 + abs (a + b + c))
        ≤ (abs a + abs b + abs c) / (1 + (abs a + abs b + abs c)) :=
      (@DtrLemma43 a b c) _ _ (by positivity) htri
    _ ≤ (abs a + abs b) / (1 + (abs a + abs b)) + abs c / (1 + abs c) :=
      (@DtrLemma22 a b c) (abs a + abs b) (abs c) (add_nonneg (abs_nonneg a) (abs_nonneg b)) (abs_nonneg c)
    _ ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
      have h := (@DtrLemma22 a b c) (abs a) (abs b) (abs_nonneg a) (abs_nonneg b)
      linarith
example (a b c : ℝ) : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F4577_ron4_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron4_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_ron4_6_2_full.DtrLemma43".toName,"S2Run_F4577_ron4_6_2_full.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_ron4_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron4_6_4_lemma
theorem DtrLemma64 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma64 a b c
#print axioms DtrLemma64
end S2Run_F4577_ron4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_ron4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron0_4_2_lemma
theorem DtrLemma42 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma42 a b c
#print axioms DtrLemma42
end S2Run_F4577_ron0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_ron0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron0_5_1_lemma
theorem DtrLemma42 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrLemma51 (a b c : ℝ) : ∀ x y : ℝ, abs (x + y) / (1 + abs (x + y)) ≤ abs x / (1 + abs x) + abs y / (1 + abs y) := by
  intro x y
  calc
    abs (x + y) / (1 + abs (x + y)) ≤ (abs x + abs y) / (1 + (abs x + abs y)) := by
      apply (@DtrLemma42 a b c)
      · exact abs_nonneg (x + y)
      · linarith [abs_add_le x y]
    _ ≤ abs x / (1 + abs x) + abs y / (1 + abs y) :=
      (@DtrLemma22 a b c) (abs x) (abs y) (abs_nonneg x) (abs_nonneg y)
example (a b c : ℝ) : (∀ x y : ℝ, abs (x + y) / (1 + abs (x + y)) ≤ abs x / (1 + abs x) + abs y / (1 + abs y)) := @DtrLemma51 a b c
#print axioms DtrLemma51
end S2Run_F4577_ron0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_ron0_5_1_lemma.DtrLemma42".toName,"S2Run_F4577_ron0_5_1_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_ron0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron0_5_2_lemma
theorem DtrLemma52 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma52 a b c
#print axioms DtrLemma52
end S2Run_F4577_ron0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_ron0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron0_5_3_lemma
theorem DtrLemma53 (a b c : ℝ) : abs (a + b + c) ≤ abs a + abs b + abs c := by
  linarith [abs_add_le (a + b) c, abs_add_le a b]
example (a b c : ℝ) : (abs (a + b + c) ≤ abs a + abs b + abs c) := @DtrLemma53 a b c
#print axioms DtrLemma53
end S2Run_F4577_ron0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_ron0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron3_4_1_lemma
theorem DtrLemma41 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  rw [div_le_div_iff₀ hx1 hy1]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) hx1.le]
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma41 a b c
#print axioms DtrLemma41
end S2Run_F4577_ron3_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron3_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_ron3_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron3_4_2_lemma
theorem DtrLemma42 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma42 a b c
#print axioms DtrLemma42
end S2Run_F4577_ron3_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron3_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_ron3_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron3_5_4_lemma
theorem DtrLemma41 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  rw [div_le_div_iff₀ hx1 hy1]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) hx1.le]
theorem DtrLemma54 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  exact (@DtrLemma41 a b c) x y hx hxy
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma54 a b c
#print axioms DtrLemma54
end S2Run_F4577_ron3_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron3_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_ron3_5_4_lemma.DtrLemma41".toName]
  logInfo ("S2PASS/F4577_ron3_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron3_5_4_full
theorem DtrLemma41 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  rw [div_le_div_iff₀ hx1 hy1]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) hx1.le]
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrGoal (a b c : ℝ) : abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
  have ht : abs (a + b + c) ≤ abs a + abs b + abs c := by
    calc
      abs (a + b + c) ≤ abs (a + b) + abs c := abs_add_le (a + b) c
      _ ≤ (abs a + abs b) + abs c := add_le_add (abs_add_le a b) le_rfl
  have hm : abs (a + b + c) / (1 + abs (a + b + c)) ≤
      (abs a + abs b + abs c) / (1 + (abs a + abs b + abs c)) := by
    exact (@DtrLemma41 a b c) _ _ (by positivity) ht
  have hs := (@DtrLemma22 a b c) (abs a + abs b) (abs c) (by positivity) (abs_nonneg c)
  have hs' := (@DtrLemma22 a b c) (abs a) (abs b) (abs_nonneg a) (abs_nonneg b)
  linarith
example (a b c : ℝ) : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F4577_ron3_5_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron3_5_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_ron3_5_4_full.DtrLemma41".toName,"S2Run_F4577_ron3_5_4_full.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_ron3_5_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron3_6_1_full
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrGoal (a b c : ℝ) : abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
  have h1 := (@DtrLemma22 a b c) (abs a) (abs b) (abs_nonneg a) (abs_nonneg b)
  have h2 := (@DtrLemma22 a b c) (abs a + abs b) (abs c)
    (add_nonneg (abs_nonneg a) (abs_nonneg b)) (abs_nonneg c)
  have htri : abs (a + b + c) ≤ abs a + abs b + abs c := by
    calc
      abs (a + b + c) ≤ abs (a + b) + abs c := abs_add_le (a + b) c
      _ ≤ (abs a + abs b) + abs c := add_le_add (abs_add_le a b) le_rfl
  have hx1 : 0 < 1 + abs (a + b + c) := by positivity
  have hs : 0 ≤ abs a + abs b + abs c := by positivity
  have hy1 : 0 < 1 + (abs a + abs b + abs c) := by linarith
  have hmono : abs (a + b + c) / (1 + abs (a + b + c)) ≤
      (abs a + abs b + abs c) / (1 + (abs a + abs b + abs c)) := by
    rw [div_le_div_iff₀ hx1 hy1]
    nlinarith [mul_nonneg (sub_nonneg.mpr htri) hy1.le]
  linarith
example (a b c : ℝ) : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F4577_ron3_6_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron3_6_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_ron3_6_1_full.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_ron3_6_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron3_6_3_lemma
theorem DtrLemma63 (a b c : ℝ) : ∀ a b c : ℝ, abs (a + b + c) ≤ abs a + abs b + abs c := by
  intro a b c
  linarith [abs_add_le (a + b) c, abs_add_le a b]
example (a b c : ℝ) : (∀ a b c : ℝ, abs (a + b + c) ≤ abs a + abs b + abs c) := @DtrLemma63 a b c
#print axioms DtrLemma63
end S2Run_F4577_ron3_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron3_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_ron3_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron3_6_4_full
theorem DtrLemma41 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  rw [div_le_div_iff₀ hx1 hy1]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) hx1.le]
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrGoal (a b c : ℝ) : abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
  have ht : abs (a + b + c) ≤ abs a + abs b + abs c := by
    calc
      abs (a + b + c) ≤ abs (a + b) + abs c := abs_add_le (a + b) c
      _ ≤ (abs a + abs b) + abs c := add_le_add (abs_add_le a b) le_rfl
  have hm : abs (a + b + c) / (1 + abs (a + b + c)) ≤
      (abs a + abs b + abs c) / (1 + (abs a + abs b + abs c)) := by
    exact (@DtrLemma41 a b c) _ _ (by positivity) ht
  have hs := (@DtrLemma22 a b c) (abs a + abs b) (abs c) (by positivity) (abs_nonneg c)
  have hs' := (@DtrLemma22 a b c) (abs a) (abs b) (abs_nonneg a) (abs_nonneg b)
  linarith
example (a b c : ℝ) : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F4577_ron3_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron3_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_ron3_6_4_full.DtrLemma41".toName,"S2Run_F4577_ron3_6_4_full.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_ron3_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron1_5_2_lemma
theorem DtrLemma52 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  have hxpos : 0 < 1 + x := add_pos_of_pos_of_nonneg zero_lt_one hx
  have hypos : 0 < 1 + y := add_pos_of_pos_of_nonneg zero_lt_one (hx.trans hxy)
  rw [div_le_div_iff₀ hxpos hypos]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma52 a b c
#print axioms DtrLemma52
end S2Run_F4577_ron1_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron1_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_ron1_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron1_5_3_lemma
theorem DtrLemma53 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  have hy : 0 ≤ y := le_trans hx hxy
  apply (div_le_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)).2
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma53 a b c
#print axioms DtrLemma53
end S2Run_F4577_ron1_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron1_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_ron1_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron1_6_1_lemma
theorem DtrLemma52 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  have hxpos : 0 < 1 + x := add_pos_of_pos_of_nonneg zero_lt_one hx
  have hypos : 0 < 1 + y := add_pos_of_pos_of_nonneg zero_lt_one (hx.trans hxy)
  rw [div_le_div_iff₀ hxpos hypos]
  nlinarith
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrLemma61 (a b c : ℝ) : ∀ x y : ℝ, abs (x + y) / (1 + abs (x + y)) ≤ abs x / (1 + abs x) + abs y / (1 + abs y) := by
  intro x y
  calc
    abs (x + y) / (1 + abs (x + y)) ≤ (abs x + abs y) / (1 + (abs x + abs y)) :=
      (@DtrLemma52 a b c) (abs (x + y)) (abs x + abs y) (abs_nonneg _) (abs_add_le x y)
    _ ≤ abs x / (1 + abs x) + abs y / (1 + abs y) :=
      (@DtrLemma22 a b c) (abs x) (abs y) (abs_nonneg x) (abs_nonneg y)
example (a b c : ℝ) : (∀ x y : ℝ, abs (x + y) / (1 + abs (x + y)) ≤ abs x / (1 + abs x) + abs y / (1 + abs y)) := @DtrLemma61 a b c
#print axioms DtrLemma61
end S2Run_F4577_ron1_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron1_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_ron1_6_1_lemma.DtrLemma52".toName,"S2Run_F4577_ron1_6_1_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_ron1_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron1_6_2_lemma
theorem DtrLemma62 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  have hxpos : 0 < 1 + x := add_pos_of_pos_of_nonneg zero_lt_one hx
  have hypos : 0 < 1 + y := add_pos_of_pos_of_nonneg zero_lt_one (hx.trans hxy)
  rw [div_le_div_iff₀ hxpos hypos]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma62 a b c
#print axioms DtrLemma62
end S2Run_F4577_ron1_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron1_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_ron1_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron1_6_3_lemma
theorem DtrLemma63 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  have hy : 0 ≤ y := le_trans hx hxy
  apply (div_le_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)).2
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma63 a b c
#print axioms DtrLemma63
end S2Run_F4577_ron1_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron1_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_ron1_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_ron1_6_4_lemma
theorem DtrLemma52 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hxy
  have hxpos : 0 < 1 + x := add_pos_of_pos_of_nonneg zero_lt_one hx
  have hypos : 0 < 1 + y := add_pos_of_pos_of_nonneg zero_lt_one (hx.trans hxy)
  rw [div_le_div_iff₀ hxpos hypos]
  nlinarith
theorem DtrLemma64 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x / (1 + x) ≤ (x + y) / (1 + (x + y)) := by
  intro x y hx hy
  exact (@DtrLemma52 a b c) x (x + y) hx (le_add_of_nonneg_right hy)
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x / (1 + x) ≤ (x + y) / (1 + (x + y))) := @DtrLemma64 a b c
#print axioms DtrLemma64
end S2Run_F4577_ron1_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_ron1_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_ron1_6_4_lemma.DtrLemma52".toName]
  logInfo ("S2PASS/F4577_ron1_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_roff0_5_2_lemma
theorem DtrLemma52 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hy hxy
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 + y := by linarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma52 a b c
#print axioms DtrLemma52
end S2Run_F4577_roff0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_roff0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_roff0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_roff0_5_3_lemma
theorem DtrLemma53 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hy hxy
  have hd : 0 < 1 + x := by linarith
  have hd' : 0 < 1 + y := by linarith
  apply (div_le_div_iff₀ hd hd').2
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma53 a b c
#print axioms DtrLemma53
end S2Run_F4577_roff0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_roff0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_roff0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_roff0_5_4_full
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrGoal (a b c : ℝ) : abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
  have ht : abs (a + b + c) ≤ abs a + abs b + abs c := by
    calc
      abs (a + b + c) ≤ abs (a + b) + abs c := abs_add_le (a + b) c
      _ ≤ (abs a + abs b) + abs c := add_le_add (abs_add_le a b) le_rfl
  have hm : abs (a + b + c) / (1 + abs (a + b + c)) ≤
      (abs a + abs b + abs c) / (1 + (abs a + abs b + abs c)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]
  have hs := (@DtrLemma22 a b c) (abs a + abs b) (abs c) (by positivity) (abs_nonneg c)
  have hs' := (@DtrLemma22 a b c) (abs a) (abs b) (abs_nonneg a) (abs_nonneg b)
  linarith
example (a b c : ℝ) : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F4577_roff0_5_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_roff0_5_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_roff0_5_4_full.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_roff0_5_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_roff0_6_2_lemma
theorem DtrLemma62 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hy hxy
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 + y := by linarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ y → x / (1 + x) ≤ y / (1 + y)) := @DtrLemma62 a b c
#print axioms DtrLemma62
end S2Run_F4577_roff0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_roff0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_roff0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_roff0_6_3_full
theorem DtrLemma53 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ y → x / (1 + x) ≤ y / (1 + y) := by
  intro x y hx hy hxy
  have hd : 0 < 1 + x := by linarith
  have hd' : 0 < 1 + y := by linarith
  apply (div_le_div_iff₀ hd hd').2
  nlinarith
theorem DtrLemma13 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  have h1 : 0 < 1 + x := by positivity
  have h2 : 0 < 1 + y := by positivity
  field_simp
  nlinarith [mul_nonneg (mul_nonneg hx hy) (by linarith : 0 ≤ 2 + x + y)]
theorem DtrGoal (a b c : ℝ) : abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
  set x := abs a
  set y := abs b
  set z := abs c
  have hx : 0 ≤ x := abs_nonneg a
  have hy : 0 ≤ y := abs_nonneg b
  have hz : 0 ≤ z := abs_nonneg c
  have htri : abs (a + b + c) ≤ x + y + z := by
    dsimp [x, y, z]
    linarith [abs_add_le (a + b) c, abs_add_le a b]
  have hmono : abs (a + b + c) / (1 + abs (a + b + c)) ≤
      (x + y + z) / (1 + (x + y + z)) :=
    (@DtrLemma53 a b c) _ _ (by positivity) (by positivity) htri
  have hxy : (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) :=
    (@DtrLemma13 a b c) x y hx hy
  have hxyz : (x + y + z) / (1 + (x + y + z)) ≤
      (x + y) / (1 + (x + y)) + z / (1 + z) := by
    simpa only [add_assoc] using (@DtrLemma13 a b c) (x + y) z (add_nonneg hx hy) hz
  dsimp [x, y, z] at hmono hxy hxyz ⊢
  linarith
example (a b c : ℝ) : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F4577_roff0_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_roff0_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_roff0_6_3_full.DtrLemma53".toName,"S2Run_F4577_roff0_6_3_full.DtrLemma13".toName]
  logInfo ("S2PASS/F4577_roff0_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_roff0_6_4_full
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
theorem DtrGoal (a b c : ℝ) : abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c) := by
  have ht : abs (a + b + c) ≤ abs a + abs b + abs c := by
    calc
      abs (a + b + c) ≤ abs (a + b) + abs c := abs_add_le (a + b) c
      _ ≤ (abs a + abs b) + abs c := add_le_add (abs_add_le a b) le_rfl
  have hm : abs (a + b + c) / (1 + abs (a + b + c)) ≤
      (abs a + abs b + abs c) / (1 + (abs a + abs b + abs c)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]
  have hs := (@DtrLemma22 a b c) (abs a + abs b) (abs c) (by positivity) (abs_nonneg c)
  have hs' := (@DtrLemma22 a b c) (abs a) (abs b) (abs_nonneg a) (abs_nonneg b)
  linarith
example (a b c : ℝ) : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F4577_roff0_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_roff0_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4577_roff0_6_4_full.DtrLemma22".toName]
  logInfo ("S2PASS/F4577_roff0_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_off4_4_3_lemma
theorem DtrLemma43 (n : ℕ) (hn : 0 < n) : n = 1 → ∃ k, ∀ i ∈ Finset.range n, ∃ m, 1 < m ∧ m ^ 2 ∣ (k + i) := by
  intro h
  subst n
  refine ⟨0, ?_⟩
  intro i hi
  simp only [Finset.mem_range, Nat.lt_one_iff] at hi
  subst i
  exact ⟨2, by decide, by simp⟩
example (n : ℕ) (hn : 0 < n) : (n = 1 → ∃ k, ∀ i ∈ Finset.range n, ∃ m, 1 < m ∧ m ^ 2 ∣ (k + i)) := @DtrLemma43 n hn
#print axioms DtrLemma43
end S2Run_F0129_off4_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_off4_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_off4_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_off4_6_4_lemma
theorem DtrLemma64 (n : ℕ) (hn : 0 < n) : ∀ i : Fin n, 1 < (i : ℕ) + 2 := by
  intro i
  have : 0 ≤ (i : ℕ) := Nat.zero_le _
  omega
example (n : ℕ) (hn : 0 < n) : (∀ i : Fin n, 1 < (i : ℕ) + 2) := @DtrLemma64 n hn
#print axioms DtrLemma64
end S2Run_F0129_off4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_off4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_off4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_on3_4_3_lemma
theorem DtrLemma43 (n : ℕ) (hn : 0 < n) : n = 1 → ∃ k, ∀ i ∈ Finset.range n, ∃ m, 1 < m ∧ m ^ 2 ∣ (k + i) := by
  intro h
  subst n
  refine ⟨0, ?_⟩
  intro i hi
  simp only [Finset.mem_range] at hi
  have hi0 : i = 0 := by omega
  subst i
  exact ⟨2, by norm_num, by simp⟩
example (n : ℕ) (hn : 0 < n) : (n = 1 → ∃ k, ∀ i ∈ Finset.range n, ∃ m, 1 < m ∧ m ^ 2 ∣ (k + i)) := @DtrLemma43 n hn
#print axioms DtrLemma43
end S2Run_F0129_on3_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_on3_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_on3_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_on3_4_4_lemma
theorem DtrLemma44 (n : ℕ) (hn : 0 < n) : n = 1 → ∃ k, ∀ i ∈ Finset.range n, ∃ m, 1 < m ∧ m ^ 2 ∣ (k + i) := by
  intro h
  subst n
  refine ⟨0, ?_⟩
  intro i hi
  simp only [Finset.mem_range] at hi
  interval_cases i
  exact ⟨2, by decide, by simp⟩
example (n : ℕ) (hn : 0 < n) : (n = 1 → ∃ k, ∀ i ∈ Finset.range n, ∃ m, 1 < m ∧ m ^ 2 ∣ (k + i)) := @DtrLemma44 n hn
#print axioms DtrLemma44
end S2Run_F0129_on3_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_on3_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_on3_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_on3_5_1_lemma
theorem DtrLemma51 (n : ℕ) (hn : 0 < n) : n = 1 → ∃ k, ∀ i ∈ Finset.range n, ∃ m, 1 < m ∧ m ^ 2 ∣ (k + i) := by
  intro h
  subst n
  refine ⟨0, ?_⟩
  intro i hi
  simp only [Finset.mem_range, Nat.lt_one_iff] at hi
  subst i
  exact ⟨2, by norm_num, by simp⟩
example (n : ℕ) (hn : 0 < n) : (n = 1 → ∃ k, ∀ i ∈ Finset.range n, ∃ m, 1 < m ∧ m ^ 2 ∣ (k + i)) := @DtrLemma51 n hn
#print axioms DtrLemma51
end S2Run_F0129_on3_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_on3_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_on3_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_on3_5_2_lemma
theorem DtrLemma52 (n : ℕ) (hn : 0 < n) : ∀ b : ℕ, b < Classical.choose (Nat.exists_infinite_primes (b + 1)) ∧ Nat.Prime (Classical.choose (Nat.exists_infinite_primes (b + 1))) := by
  intro b
  have h := Classical.choose_spec (Nat.exists_infinite_primes (b + 1))
  exact ⟨lt_of_lt_of_le (Nat.lt_succ_self b) h.1, h.2⟩
example (n : ℕ) (hn : 0 < n) : (∀ b : ℕ, b < Classical.choose (Nat.exists_infinite_primes (b + 1)) ∧ Nat.Prime (Classical.choose (Nat.exists_infinite_primes (b + 1)))) := @DtrLemma52 n hn
#print axioms DtrLemma52
end S2Run_F0129_on3_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_on3_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_on3_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_on3_6_1_lemma
theorem DtrLemma61 (n : ℕ) (hn : 0 < n) : ∃ k, ∀ i ∈ Finset.range 2, ∃ m, 1 < m ∧ m ^ 2 ∣ (k + i) := by
  refine ⟨8, ?_⟩
  intro i hi
  simp only [Finset.mem_range] at hi
  interval_cases i
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
example (n : ℕ) (hn : 0 < n) : (∃ k, ∀ i ∈ Finset.range 2, ∃ m, 1 < m ∧ m ^ 2 ∣ (k + i)) := @DtrLemma61 n hn
#print axioms DtrLemma61
end S2Run_F0129_on3_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_on3_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_on3_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_on3_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : 0 < n) : ∀ b : ℕ, b < Classical.choose (Nat.exists_infinite_primes (b + 1)) ∧ Nat.Prime (Classical.choose (Nat.exists_infinite_primes (b + 1))) := by
  intro b
  have h := Classical.choose_spec (Nat.exists_infinite_primes (b + 1))
  exact ⟨lt_of_lt_of_le (Nat.lt_succ_self b) h.1, h.2⟩
example (n : ℕ) (hn : 0 < n) : (∀ b : ℕ, b < Classical.choose (Nat.exists_infinite_primes (b + 1)) ∧ Nat.Prime (Classical.choose (Nat.exists_infinite_primes (b + 1)))) := @DtrLemma62 n hn
#print axioms DtrLemma62
end S2Run_F0129_on3_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_on3_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_on3_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_on3_6_3_lemma
theorem DtrLemma63 (n : ℕ) (hn : 0 < n) : ∀ p : ℕ, Nat.Prime p → 1 < p ^ 2 := by
  intro p hp
  have h : 1 < p := hp.one_lt
  nlinarith
example (n : ℕ) (hn : 0 < n) : (∀ p : ℕ, Nat.Prime p → 1 < p ^ 2) := @DtrLemma63 n hn
#print axioms DtrLemma63
end S2Run_F0129_on3_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_on3_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_on3_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_on0_4_2_lemma
theorem DtrLemma42 (n : ℕ) (hn : 0 < n) : ∀ q : ℕ, ∃ p : ℕ, q < p ∧ Nat.Prime p := by
  intro q
  obtain ⟨p, hqp, hp⟩ := Nat.exists_infinite_primes (q + 1)
  exact ⟨p, by omega, hp⟩
example (n : ℕ) (hn : 0 < n) : (∀ q : ℕ, ∃ p : ℕ, q < p ∧ Nat.Prime p) := @DtrLemma42 n hn
#print axioms DtrLemma42
end S2Run_F0129_on0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_on0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_on0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_on0_4_4_lemma
theorem DtrLemma44 (n : ℕ) (hn : 0 < n) : ∀ p : ℕ, p.Prime → 1 < p ^ 2 := by
  intro p hp
  have h := hp.two_le
  nlinarith
example (n : ℕ) (hn : 0 < n) : (∀ p : ℕ, p.Prime → 1 < p ^ 2) := @DtrLemma44 n hn
#print axioms DtrLemma44
end S2Run_F0129_on0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_on0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_on0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_on0_5_2_lemma
theorem DtrLemma52 (n : ℕ) (hn : 0 < n) : ∀ q : ℕ, ∃ p : ℕ, q < p ∧ Nat.Prime p := by
  intro q
  exact ⟨Nat.find (Nat.exists_infinite_primes (q + 1)),
    (Nat.find_spec (Nat.exists_infinite_primes (q + 1))).1,
    (Nat.find_spec (Nat.exists_infinite_primes (q + 1))).2⟩
example (n : ℕ) (hn : 0 < n) : (∀ q : ℕ, ∃ p : ℕ, q < p ∧ Nat.Prime p) := @DtrLemma52 n hn
#print axioms DtrLemma52
end S2Run_F0129_on0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_on0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_on0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_on0_5_4_lemma
theorem DtrLemma42 (n : ℕ) (hn : 0 < n) : ∀ q : ℕ, ∃ p : ℕ, q < p ∧ Nat.Prime p := by
  intro q
  obtain ⟨p, hqp, hp⟩ := Nat.exists_infinite_primes (q + 1)
  exact ⟨p, by omega, hp⟩
theorem DtrLemma54 (n : ℕ) (hn : 0 < n) : ∀ q : ℕ, ∃ p : ℕ, q < p ∧ Nat.Prime p := by
  exact (@DtrLemma42 n hn)
example (n : ℕ) (hn : 0 < n) : (∀ q : ℕ, ∃ p : ℕ, q < p ∧ Nat.Prime p) := @DtrLemma54 n hn
#print axioms DtrLemma54
end S2Run_F0129_on0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_on0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0129_on0_5_4_lemma.DtrLemma42".toName]
  logInfo ("S2PASS/F0129_on0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_on4_4_2_lemma
theorem DtrLemma42 (n : ℕ) (hn : 0 < n) : n = 1 → ∃ k, ∀ i ∈ Finset.range n, ∃ m, 1 < m ∧ m ^ 2 ∣ (k + i) := by
  intro h
  subst n
  refine ⟨0, ?_⟩
  intro i hi
  simp only [Finset.mem_range, Nat.lt_one_iff] at hi
  subst i
  exact ⟨2, by decide, by simp⟩
example (n : ℕ) (hn : 0 < n) : (n = 1 → ∃ k, ∀ i ∈ Finset.range n, ∃ m, 1 < m ∧ m ^ 2 ∣ (k + i)) := @DtrLemma42 n hn
#print axioms DtrLemma42
end S2Run_F0129_on4_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_on4_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_on4_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_on4_4_4_lemma
theorem DtrLemma44 (n : ℕ) (hn : 0 < n) : ∀ a b : ℕ, 1 < a → 1 < b → a.Coprime b → ∃ x : ℕ, x % a = 0 ∧ x % b = 0 := by
  intro a b ha hb h
  exact ⟨0, rfl, rfl⟩
example (n : ℕ) (hn : 0 < n) : (∀ a b : ℕ, 1 < a → 1 < b → a.Coprime b → ∃ x : ℕ, x % a = 0 ∧ x % b = 0) := @DtrLemma44 n hn
#print axioms DtrLemma44
end S2Run_F0129_on4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_on4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_on4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_on4_5_3_lemma
theorem DtrLemma53 (n : ℕ) (hn : 0 < n) : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → Nat.Coprime (p ^ 2) (q ^ 2) := by
  intro p q hp hq hpq
  exact ((Nat.coprime_primes hp hq).mpr hpq).pow 2 2
example (n : ℕ) (hn : 0 < n) : (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → Nat.Coprime (p ^ 2) (q ^ 2)) := @DtrLemma53 n hn
#print axioms DtrLemma53
end S2Run_F0129_on4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_on4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_on4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_on4_6_4_lemma
theorem DtrLemma53 (n : ℕ) (hn : 0 < n) : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → Nat.Coprime (p ^ 2) (q ^ 2) := by
  intro p q hp hq hpq
  exact ((Nat.coprime_primes hp hq).mpr hpq).pow 2 2
theorem DtrLemma64 (n : ℕ) (hn : 0 < n) : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → Nat.Coprime (p ^ 2) (q ^ 2) := by
  intro p q hp hq hpq
  exact (@DtrLemma53 n hn) p q hp hq hpq
example (n : ℕ) (hn : 0 < n) : (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → Nat.Coprime (p ^ 2) (q ^ 2)) := @DtrLemma64 n hn
#print axioms DtrLemma64
end S2Run_F0129_on4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_on4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0129_on4_6_4_lemma.DtrLemma53".toName]
  logInfo ("S2PASS/F0129_on4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_on2_5_2_lemma
theorem DtrLemma52 (n : ℕ) (hn : 0 < n) : ∀ N : ℕ, ∃ p, N ≤ p ∧ Nat.Prime p := by
  intro N
  exact Nat.exists_infinite_primes N
example (n : ℕ) (hn : 0 < n) : (∀ N : ℕ, ∃ p, N ≤ p ∧ Nat.Prime p) := @DtrLemma52 n hn
#print axioms DtrLemma52
end S2Run_F0129_on2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_on2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_on2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_on2_5_4_lemma
theorem DtrLemma54 (n : ℕ) (hn : 0 < n) : ∀ p : ℕ, p.Prime → 1 < p ^ 2 := by
  intro p hp
  have h := hp.two_le
  nlinarith
example (n : ℕ) (hn : 0 < n) : (∀ p : ℕ, p.Prime → 1 < p ^ 2) := @DtrLemma54 n hn
#print axioms DtrLemma54
end S2Run_F0129_on2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_on2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_on2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_on2_6_1_lemma
theorem DtrLemma61 (n : ℕ) (hn : 0 < n) : ∀ a b k : ℕ, Nat.Coprime a b → Nat.Coprime (a ^ k) b := by
  intro a b k h
  exact h.pow_left k
example (n : ℕ) (hn : 0 < n) : (∀ a b k : ℕ, Nat.Coprime a b → Nat.Coprime (a ^ k) b) := @DtrLemma61 n hn
#print axioms DtrLemma61
end S2Run_F0129_on2_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_on2_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_on2_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_on2_6_2_lemma
theorem DtrLemma52 (n : ℕ) (hn : 0 < n) : ∀ N : ℕ, ∃ p, N ≤ p ∧ Nat.Prime p := by
  intro N
  exact Nat.exists_infinite_primes N
theorem DtrLemma62 (n : ℕ) (hn : 0 < n) : ∀ N : ℕ, ∃ p, N ≤ p ∧ Nat.Prime p := by
  exact (@DtrLemma52 n hn)
example (n : ℕ) (hn : 0 < n) : (∀ N : ℕ, ∃ p, N ≤ p ∧ Nat.Prime p) := @DtrLemma62 n hn
#print axioms DtrLemma62
end S2Run_F0129_on2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_on2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0129_on2_6_2_lemma.DtrLemma52".toName]
  logInfo ("S2PASS/F0129_on2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_on2_6_4_lemma
theorem DtrLemma54 (n : ℕ) (hn : 0 < n) : ∀ p : ℕ, p.Prime → 1 < p ^ 2 := by
  intro p hp
  have h := hp.two_le
  nlinarith
theorem DtrLemma64 (n : ℕ) (hn : 0 < n) : ∀ p : ℕ, p.Prime → 1 < p ^ 2 := by
  intro p hp
  exact (@DtrLemma54 n hn) p hp
example (n : ℕ) (hn : 0 < n) : (∀ p : ℕ, p.Prime → 1 < p ^ 2) := @DtrLemma64 n hn
#print axioms DtrLemma64
end S2Run_F0129_on2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_on2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0129_on2_6_4_lemma.DtrLemma54".toName]
  logInfo ("S2PASS/F0129_on2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_off0_4_4_lemma
theorem DtrLemma44 (n : ℕ) (hn : 0 < n) : ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → Nat.Coprime (a ^ 2) (b ^ 2) := by
  intro a b ha hb hab
  exact (((Nat.coprime_primes ha hb).2 hab).pow_left 2).pow_right 2
example (n : ℕ) (hn : 0 < n) : (∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → Nat.Coprime (a ^ 2) (b ^ 2)) := @DtrLemma44 n hn
#print axioms DtrLemma44
end S2Run_F0129_off0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_off0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_off0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_off0_5_2_lemma
theorem DtrLemma52 (n : ℕ) (hn : 0 < n) : ∀ a : ℕ, a < Nat.find (Nat.exists_infinite_primes (a + 1)) := by
  intro a
  have h := Nat.find_spec (Nat.exists_infinite_primes (a + 1))
  exact lt_of_lt_of_le (Nat.lt_succ_self a) h.1
example (n : ℕ) (hn : 0 < n) : (∀ a : ℕ, a < Nat.find (Nat.exists_infinite_primes (a + 1))) := @DtrLemma52 n hn
#print axioms DtrLemma52
end S2Run_F0129_off0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_off0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_off0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_off0_5_4_lemma
theorem DtrLemma54 (n : ℕ) (hn : 0 < n) : ∀ p : ℕ, p.Prime → 1 < p ^ 2 := by
  intro p hp
  nlinarith [hp.two_le]
example (n : ℕ) (hn : 0 < n) : (∀ p : ℕ, p.Prime → 1 < p ^ 2) := @DtrLemma54 n hn
#print axioms DtrLemma54
end S2Run_F0129_off0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_off0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_off0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_off2_4_4_lemma
theorem DtrLemma44 (n : ℕ) (hn : 0 < n) : ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → Nat.Coprime (a ^ 2) (b ^ 2) := by
  intro a b ha hb hab
  exact (((Nat.coprime_primes ha hb).2 hab).pow_left 2).pow_right 2
example (n : ℕ) (hn : 0 < n) : (∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → Nat.Coprime (a ^ 2) (b ^ 2)) := @DtrLemma44 n hn
#print axioms DtrLemma44
end S2Run_F0129_off2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_off2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_off2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_off2_5_4_lemma
theorem DtrLemma54 (n : ℕ) (hn : 0 < n) : ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → Nat.Coprime (a ^ 2) (b ^ 2) := by
  intro a b ha hb hab
  exact (((Nat.coprime_primes ha hb).2 hab).pow_left 2).pow_right 2
example (n : ℕ) (hn : 0 < n) : (∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → Nat.Coprime (a ^ 2) (b ^ 2)) := @DtrLemma54 n hn
#print axioms DtrLemma54
end S2Run_F0129_off2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_off2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_off2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_off2_6_3_lemma
theorem DtrLemma63 (n : ℕ) (hn : 0 < n) : ∀ b : ℕ, ∃ q : ℕ, b < q ∧ Nat.Prime q := by
  intro b
  obtain ⟨q, hb, hq⟩ := Nat.exists_infinite_primes (b + 1)
  exact ⟨q, by omega, hq⟩
example (n : ℕ) (hn : 0 < n) : (∀ b : ℕ, ∃ q : ℕ, b < q ∧ Nat.Prime q) := @DtrLemma63 n hn
#print axioms DtrLemma63
end S2Run_F0129_off2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_off2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_off2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_on1_4_2_lemma
theorem DtrLemma42 (n : ℕ) (hn : 0 < n) : n = 1 → ∃ k, ∀ i ∈ Finset.range n, ∃ m, 1 < m ∧ m ^ 2 ∣ (k + i) := by
  intro h
  subst n
  refine ⟨0, ?_⟩
  intro i hi
  have hi0 : i = 0 := by simpa using hi
  subst i
  exact ⟨2, by decide, by simp⟩
example (n : ℕ) (hn : 0 < n) : (n = 1 → ∃ k, ∀ i ∈ Finset.range n, ∃ m, 1 < m ∧ m ^ 2 ∣ (k + i)) := @DtrLemma42 n hn
#print axioms DtrLemma42
end S2Run_F0129_on1_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_on1_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_on1_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_on1_6_1_lemma
theorem DtrLemma61 (n : ℕ) (hn : 0 < n) : ∀ i : ℕ, i + 1 ≤ Classical.choose (Nat.exists_infinite_primes (i + 1)) := by
  intro i
  exact (Classical.choose_spec (Nat.exists_infinite_primes (i + 1))).1
example (n : ℕ) (hn : 0 < n) : (∀ i : ℕ, i + 1 ≤ Classical.choose (Nat.exists_infinite_primes (i + 1))) := @DtrLemma61 n hn
#print axioms DtrLemma61
end S2Run_F0129_on1_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_on1_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_on1_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_on1_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : 0 < n) : ∀ i : Fin n, i.val < Classical.choose (Nat.exists_infinite_primes (i.val + 1)) := by
  intro i
  have h := (Classical.choose_spec (Nat.exists_infinite_primes (i.val + 1))).1
  omega
example (n : ℕ) (hn : 0 < n) : (∀ i : Fin n, i.val < Classical.choose (Nat.exists_infinite_primes (i.val + 1))) := @DtrLemma62 n hn
#print axioms DtrLemma62
end S2Run_F0129_on1_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_on1_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_on1_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_ron0_4_2_lemma
theorem DtrLemma42 (n : ℕ) (hn : 0 < n) : ∀ (a b c : ℕ), c ∣ a → c ∣ b → c ∣ (a + b) := by
  intro a b c ha hb
  exact dvd_add ha hb
example (n : ℕ) (hn : 0 < n) : (∀ (a b c : ℕ), c ∣ a → c ∣ b → c ∣ (a + b)) := @DtrLemma42 n hn
#print axioms DtrLemma42
end S2Run_F0129_ron0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_ron0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_ron0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_ron0_4_4_lemma
theorem DtrLemma44 (n : ℕ) (hn : 0 < n) : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → Nat.Coprime (p ^ 2) (q ^ 2) := by
  intro p q hp hq hne
  exact (((Nat.coprime_primes hp hq).2 hne).pow_left 2).pow_right 2
example (n : ℕ) (hn : 0 < n) : (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → Nat.Coprime (p ^ 2) (q ^ 2)) := @DtrLemma44 n hn
#print axioms DtrLemma44
end S2Run_F0129_ron0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_ron0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_ron0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_ron0_5_4_lemma
theorem DtrLemma54 (n : ℕ) (hn : 0 < n) : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → Nat.Coprime (p ^ 2) (q ^ 2) := by
  intro p q hp hq hne
  exact (((Nat.coprime_primes hp hq).2 hne).pow_left 2).pow_right 2
example (n : ℕ) (hn : 0 < n) : (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → Nat.Coprime (p ^ 2) (q ^ 2)) := @DtrLemma54 n hn
#print axioms DtrLemma54
end S2Run_F0129_ron0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_ron0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_ron0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_ron0_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : 0 < n) : ∀ a b c : ℕ, c ∣ a → c ∣ b → c ∣ (a + b) := by
  intro a b c ha hb
  exact dvd_add ha hb
example (n : ℕ) (hn : 0 < n) : (∀ a b c : ℕ, c ∣ a → c ∣ b → c ∣ (a + b)) := @DtrLemma62 n hn
#print axioms DtrLemma62
end S2Run_F0129_ron0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_ron0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_ron0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_ron0_6_3_lemma
theorem DtrLemma63 (n : ℕ) (hn : 0 < n) : ∀ a b c : ℕ, c ∣ a → c ∣ b → c ∣ (a + b) := by
  exact fun a b c ha hb => dvd_add ha hb
example (n : ℕ) (hn : 0 < n) : (∀ a b c : ℕ, c ∣ a → c ∣ b → c ∣ (a + b)) := @DtrLemma63 n hn
#print axioms DtrLemma63
end S2Run_F0129_ron0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_ron0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_ron0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_roff2_5_1_lemma
theorem DtrLemma51 (n : ℕ) (hn : 0 < n) : ∀ a b : ℕ, a.Coprime b → ∃ x : ℕ, x % a = 0 ∧ x % b = 0 := by
  intro a b h
  exact ⟨0, by simp⟩
example (n : ℕ) (hn : 0 < n) : (∀ a b : ℕ, a.Coprime b → ∃ x : ℕ, x % a = 0 ∧ x % b = 0) := @DtrLemma51 n hn
#print axioms DtrLemma51
end S2Run_F0129_roff2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_roff2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_roff2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_roff2_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : 0 < n) : n = 1 → ∃ k, ∀ i ∈ Finset.range n, ∃ m, 1 < m ∧ m ^ 2 ∣ (k + i) := by
  intro h
  subst n
  refine ⟨4, ?_⟩
  intro i hi
  have hi0 : i = 0 := by simpa using hi
  subst i
  exact ⟨2, by decide, by decide⟩
example (n : ℕ) (hn : 0 < n) : (n = 1 → ∃ k, ∀ i ∈ Finset.range n, ∃ m, 1 < m ∧ m ^ 2 ∣ (k + i)) := @DtrLemma62 n hn
#print axioms DtrLemma62
end S2Run_F0129_roff2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_roff2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_roff2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_roff2_6_4_lemma
theorem DtrLemma64 (n : ℕ) (hn : 0 < n) : ∀ i j : ℕ, i ≤ j → j ≤ i → i = j := by
  intro i j hij hji
  exact Nat.le_antisymm hij hji
example (n : ℕ) (hn : 0 < n) : (∀ i j : ℕ, i ≤ j → j ≤ i → i = j) := @DtrLemma64 n hn
#print axioms DtrLemma64
end S2Run_F0129_roff2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_roff2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_roff2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_ron2_5_2_lemma
theorem DtrLemma52 (n : ℕ) (hn : 0 < n) : ∀ i : ℕ, ∃ p : ℕ, i < p ∧ Nat.Prime p := by
  intro i
  obtain ⟨p, hp, hpi⟩ := Nat.infinite_setOf_prime.exists_gt i
  exact ⟨p, hpi, hp⟩
example (n : ℕ) (hn : 0 < n) : (∀ i : ℕ, ∃ p : ℕ, i < p ∧ Nat.Prime p) := @DtrLemma52 n hn
#print axioms DtrLemma52
end S2Run_F0129_ron2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_ron2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_ron2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_ron2_6_1_lemma
theorem DtrLemma52 (n : ℕ) (hn : 0 < n) : ∀ i : ℕ, ∃ p : ℕ, i < p ∧ Nat.Prime p := by
  intro i
  obtain ⟨p, hp, hpi⟩ := Nat.infinite_setOf_prime.exists_gt i
  exact ⟨p, hpi, hp⟩
theorem DtrLemma61 (n : ℕ) (hn : 0 < n) : ∀ i : ℕ, ∃ p : ℕ, i < p ∧ Nat.Prime p := by
  exact (@DtrLemma52 n hn)
example (n : ℕ) (hn : 0 < n) : (∀ i : ℕ, ∃ p : ℕ, i < p ∧ Nat.Prime p) := @DtrLemma61 n hn
#print axioms DtrLemma61
end S2Run_F0129_ron2_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_ron2_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0129_ron2_6_1_lemma.DtrLemma52".toName]
  logInfo ("S2PASS/F0129_ron2_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_ron2_6_3_lemma
theorem DtrLemma52 (n : ℕ) (hn : 0 < n) : ∀ i : ℕ, ∃ p : ℕ, i < p ∧ Nat.Prime p := by
  intro i
  obtain ⟨p, hp, hpi⟩ := Nat.infinite_setOf_prime.exists_gt i
  exact ⟨p, hpi, hp⟩
theorem DtrLemma63 (n : ℕ) (hn : 0 < n) : ∀ a : ℕ, ∃ p : ℕ, a < p ∧ Nat.Prime p := by
  exact (@DtrLemma52 n hn)
example (n : ℕ) (hn : 0 < n) : (∀ a : ℕ, ∃ p : ℕ, a < p ∧ Nat.Prime p) := @DtrLemma63 n hn
#print axioms DtrLemma63
end S2Run_F0129_ron2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_ron2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0129_ron2_6_3_lemma.DtrLemma52".toName]
  logInfo ("S2PASS/F0129_ron2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_roff4_4_1_lemma
theorem DtrLemma41 (n : ℕ) (hn : 0 < n) : ∃ k : ℕ, 12 ^ 2 ∣ k ∧ 17 ^ 2 ∣ (k + 1) := by
  refine ⟨288, ?_, ?_⟩ <;> norm_num [Nat.dvd_iff_mod_eq_zero]
example (n : ℕ) (hn : 0 < n) : (∃ k : ℕ, 12 ^ 2 ∣ k ∧ 17 ^ 2 ∣ (k + 1)) := @DtrLemma41 n hn
#print axioms DtrLemma41
end S2Run_F0129_roff4_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_roff4_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_roff4_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_roff4_4_4_lemma
theorem DtrLemma44 (n : ℕ) (hn : 0 < n) : ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → Nat.Coprime (a ^ 2) (b ^ 2) := by
  intro a b ha hb hab
  exact (Nat.coprime_primes ha hb).mpr hab |>.pow 2 2
example (n : ℕ) (hn : 0 < n) : (∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → Nat.Coprime (a ^ 2) (b ^ 2)) := @DtrLemma44 n hn
#print axioms DtrLemma44
end S2Run_F0129_roff4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_roff4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_roff4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_roff4_5_4_lemma
theorem DtrLemma54 (n : ℕ) (hn : 0 < n) : ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → Nat.Coprime (a ^ 2) (b ^ 2) := by
  intro a b ha hb hab
  exact ((Nat.coprime_primes ha hb).mpr hab).pow 2 2
example (n : ℕ) (hn : 0 < n) : (∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → Nat.Coprime (a ^ 2) (b ^ 2)) := @DtrLemma54 n hn
#print axioms DtrLemma54
end S2Run_F0129_roff4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_roff4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_roff4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_roff4_6_1_lemma
theorem DtrLemma61 (n : ℕ) (hn : 0 < n) : ∃ k : ℕ, 12 ^ 2 ∣ k ∧ 17 ^ 2 ∣ (k + 1) := by
  refine ⟨288, ?_, ?_⟩ <;> norm_num
example (n : ℕ) (hn : 0 < n) : (∃ k : ℕ, 12 ^ 2 ∣ k ∧ 17 ^ 2 ∣ (k + 1)) := @DtrLemma61 n hn
#print axioms DtrLemma61
end S2Run_F0129_roff4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_roff4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_roff4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_roff4_6_4_lemma
theorem DtrLemma64 (n : ℕ) (hn : 0 < n) : ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → Nat.Coprime (a ^ 2) (b ^ 2) := by
  intro a b ha hb hab
  exact ((Nat.coprime_primes ha hb).mpr hab).pow 2 2
example (n : ℕ) (hn : 0 < n) : (∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → Nat.Coprime (a ^ 2) (b ^ 2)) := @DtrLemma64 n hn
#print axioms DtrLemma64
end S2Run_F0129_roff4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_roff4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_roff4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_roff0_4_2_lemma
theorem DtrLemma42 (n : ℕ) (hn : 0 < n) : ∀ (a b : ℕ), 0 < b → a % b ≤ b := by
  intro a b hb
  exact (Nat.mod_lt a hb).le
example (n : ℕ) (hn : 0 < n) : (∀ (a b : ℕ), 0 < b → a % b ≤ b) := @DtrLemma42 n hn
#print axioms DtrLemma42
end S2Run_F0129_roff0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_roff0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_roff0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_roff0_4_4_lemma
theorem DtrLemma44 (n : ℕ) (hn : 0 < n) : ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → Nat.Coprime (a ^ 2) (b ^ 2) := by
  intro a b ha hb hab
  exact (((Nat.coprime_primes ha hb).2 hab).pow_left 2).pow_right 2
example (n : ℕ) (hn : 0 < n) : (∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → Nat.Coprime (a ^ 2) (b ^ 2)) := @DtrLemma44 n hn
#print axioms DtrLemma44
end S2Run_F0129_roff0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_roff0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_roff0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_roff0_5_2_lemma
theorem DtrLemma52 (n : ℕ) (hn : 0 < n) : ∀ (a b : ℕ), 0 < b → a % b ≤ b := by
  intro a b hb
  exact Nat.le_of_lt (Nat.mod_lt a hb)
example (n : ℕ) (hn : 0 < n) : (∀ (a b : ℕ), 0 < b → a % b ≤ b) := @DtrLemma52 n hn
#print axioms DtrLemma52
end S2Run_F0129_roff0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_roff0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_roff0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_roff0_6_4_lemma
theorem DtrLemma64 (n : ℕ) (hn : 0 < n) : ∀ i : ℕ, i < (Classical.choose (Nat.exists_infinite_primes i)) ^ 2 := by
  intro i
  let p := Classical.choose (Nat.exists_infinite_primes i)
  have hp : p.Prime := (Classical.choose_spec (Nat.exists_infinite_primes i)).2
  have hle : i ≤ p := (Classical.choose_spec (Nat.exists_infinite_primes i)).1
  have h2 : 2 ≤ p := hp.two_le
  change i < p ^ 2
  nlinarith
example (n : ℕ) (hn : 0 < n) : (∀ i : ℕ, i < (Classical.choose (Nat.exists_infinite_primes i)) ^ 2) := @DtrLemma64 n hn
#print axioms DtrLemma64
end S2Run_F0129_roff0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_roff0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_roff0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_ron1_4_4_lemma
theorem DtrLemma44 (n : ℕ) (hn : 0 < n) : ∀ p i : ℕ, p.Prime → i < p → i < p ^ 2 := by
  intro p i hp hi
  have h := hp.two_le
  nlinarith
example (n : ℕ) (hn : 0 < n) : (∀ p i : ℕ, p.Prime → i < p → i < p ^ 2) := @DtrLemma44 n hn
#print axioms DtrLemma44
end S2Run_F0129_ron1_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_ron1_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_ron1_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_ron1_5_4_lemma
theorem DtrLemma54 (n : ℕ) (hn : 0 < n) : ∀ p i : ℕ, p.Prime → i < p → 1 < p ^ 2 := by
  intro p i hp hpi
  have h2 : 2 ≤ p := hp.two_le
  nlinarith
example (n : ℕ) (hn : 0 < n) : (∀ p i : ℕ, p.Prime → i < p → 1 < p ^ 2) := @DtrLemma54 n hn
#print axioms DtrLemma54
end S2Run_F0129_ron1_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_ron1_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_ron1_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_ron1_6_2_lemma
theorem DtrLemma54 (n : ℕ) (hn : 0 < n) : ∀ p i : ℕ, p.Prime → i < p → 1 < p ^ 2 := by
  intro p i hp hpi
  have h2 : 2 ≤ p := hp.two_le
  nlinarith
theorem DtrLemma62 (n : ℕ) (hn : 0 < n) : ∀ p i : ℕ, p.Prime → i < p → 1 < p ^ 2 := by
  exact (@DtrLemma54 n hn)
example (n : ℕ) (hn : 0 < n) : (∀ p i : ℕ, p.Prime → i < p → 1 < p ^ 2) := @DtrLemma62 n hn
#print axioms DtrLemma62
end S2Run_F0129_ron1_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_ron1_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0129_ron1_6_2_lemma.DtrLemma54".toName]
  logInfo ("S2PASS/F0129_ron1_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_ron4_4_2_lemma
theorem DtrLemma42 (n : ℕ) (hn : 0 < n) : n = 1 → ∃ k, ∀ i ∈ Finset.range n, ∃ m, 1 < m ∧ m ^ 2 ∣ (k + i) := by
  intro h
  subst n
  refine ⟨0, ?_⟩
  intro i hi
  simp only [Finset.mem_range, Nat.lt_one_iff] at hi
  subst i
  exact ⟨2, by decide, by simp⟩
example (n : ℕ) (hn : 0 < n) : (n = 1 → ∃ k, ∀ i ∈ Finset.range n, ∃ m, 1 < m ∧ m ^ 2 ∣ (k + i)) := @DtrLemma42 n hn
#print axioms DtrLemma42
end S2Run_F0129_ron4_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_ron4_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_ron4_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_ron4_5_1_lemma
theorem DtrLemma51 (n : ℕ) (hn : 0 < n) : ∀ a b : ℕ, 2 ≤ a → 1 < a ^ 2 := by
  intro a b ha
  nlinarith
example (n : ℕ) (hn : 0 < n) : (∀ a b : ℕ, 2 ≤ a → 1 < a ^ 2) := @DtrLemma51 n hn
#print axioms DtrLemma51
end S2Run_F0129_ron4_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_ron4_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_ron4_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_ron4_5_2_lemma
theorem DtrLemma52 (n : ℕ) (hn : 0 < n) : ∀ a b : ℕ, a.Coprime b → 0 < a → 0 < b → ∃ x, x % a = 0 ∧ x % b = 0 := by
  intro a b h ha hb
  exact ⟨0, by simp, by simp⟩
example (n : ℕ) (hn : 0 < n) : (∀ a b : ℕ, a.Coprime b → 0 < a → 0 < b → ∃ x, x % a = 0 ∧ x % b = 0) := @DtrLemma52 n hn
#print axioms DtrLemma52
end S2Run_F0129_ron4_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_ron4_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_ron4_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_ron4_6_1_lemma
theorem DtrLemma61 (n : ℕ) (hn : 0 < n) : ∀ a b : ℕ, 2 ≤ a → 1 < a ^ 2 := by
  intro a b ha
  exact Nat.one_lt_pow (by omega) (by omega)
example (n : ℕ) (hn : 0 < n) : (∀ a b : ℕ, 2 ≤ a → 1 < a ^ 2) := @DtrLemma61 n hn
#print axioms DtrLemma61
end S2Run_F0129_ron4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_ron4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_ron4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_ron4_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : 0 < n) : ∀ n : ℕ, 0 < n → ∀ i : ℕ, i < n → (i + 2) ^ 2 ∣ ∏ j ∈ Finset.range n, (j + 2) ^ 2 := by
  intro n hn i hi
  apply Finset.dvd_prod_of_mem
  exact Finset.mem_range.mpr hi
example (n : ℕ) (hn : 0 < n) : (∀ n : ℕ, 0 < n → ∀ i : ℕ, i < n → (i + 2) ^ 2 ∣ ∏ j ∈ Finset.range n, (j + 2) ^ 2) := @DtrLemma62 n hn
#print axioms DtrLemma62
end S2Run_F0129_ron4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_ron4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_ron4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_ron4_6_3_lemma
theorem DtrLemma63 (n : ℕ) (hn : 0 < n) : ∀ n i : ℕ, i ∈ Finset.range n → i + 2 ∣ (n + 1).factorial := by
  intro n i hi
  apply Nat.dvd_factorial (by omega)
  have hi' : i < n := Finset.mem_range.mp hi
  omega
example (n : ℕ) (hn : 0 < n) : (∀ n i : ℕ, i ∈ Finset.range n → i + 2 ∣ (n + 1).factorial) := @DtrLemma63 n hn
#print axioms DtrLemma63
end S2Run_F0129_ron4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_ron4_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_ron4_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on0_4_1_lemma
theorem DtrLemma41 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hz
    have hh := h₁
    change 1 / Real.tan x + 1 / Real.tan y = 5 at hh
    rw [hz] at hh
    have hy4 : Real.tan y = 4 := by linarith [h₀]
    rw [hy4] at hh
    norm_num at hh
  have hy : Real.tan y ≠ 0 := by
    intro hz
    have hh := h₁
    change 1 / Real.tan x + 1 / Real.tan y = 5 at hh
    rw [hz] at hh
    have hx4 : Real.tan x = 4 := by linarith [h₀]
    rw [hx4] at hh
    norm_num at hh
  have hh := h₁
  field_simp [hx, hy] at hh
  nlinarith [h₀]
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma41 x y h₀ h₁
#print axioms DtrLemma41
end S2Run_F1335_on0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on0_4_2_lemma
theorem DtrLemma42 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma42 x y h₀ h₁
#print axioms DtrLemma42
end S2Run_F1335_on0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on0_4_4_lemma
theorem DtrLemma44 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma44 x y h₀ h₁
#print axioms DtrLemma44
end S2Run_F1335_on0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on0_5_1_lemma
theorem DtrLemma51 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hz
    have hh := h₁
    rw [hz] at hh
    have hy4 : Real.tan y = 4 := by linarith [h₀]
    rw [hy4] at hh
    norm_num at hh
  have hy : Real.tan y ≠ 0 := by
    intro hz
    have hh := h₁
    rw [hz] at hh
    have hx4 : Real.tan x = 4 := by linarith [h₀]
    rw [hx4] at hh
    norm_num at hh
  have hh := h₁
  field_simp [hx, hy] at hh
  nlinarith [h₀]
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma51 x y h₀ h₁
#print axioms DtrLemma51
end S2Run_F1335_on0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on0_5_2_lemma
theorem DtrLemma52 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma52 x y h₀ h₁
#print axioms DtrLemma52
end S2Run_F1335_on0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on0_5_3_lemma
theorem DtrLemma53 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hz
    rw [hz] at h₀
    have hy : Real.tan y = 4 := by linarith
    rw [hz, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hz
    rw [hz] at h₀
    have hx' : Real.tan x = 4 := by linarith
    rw [hz, hx'] at h₁
    norm_num at h₁
  have hrec : (Real.tan x + Real.tan y) / (Real.tan x * Real.tan y) = 5 := by
    calc
      (Real.tan x + Real.tan y) / (Real.tan x * Real.tan y) =
          1 / Real.tan x + 1 / Real.tan y := by field_simp [hx, hy]; ring
      _ = 5 := h₁
  rw [h₀] at hrec
  have hh := (div_eq_iff (mul_ne_zero hx hy)).mp hrec
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma53 x y h₀ h₁
#print axioms DtrLemma53
end S2Run_F1335_on0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on0_5_4_lemma
theorem DtrLemma54 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma54 x y h₀ h₁
#print axioms DtrLemma54
end S2Run_F1335_on0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on0_6_1_lemma
theorem DtrLemma41 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hz
    have hh := h₁
    change 1 / Real.tan x + 1 / Real.tan y = 5 at hh
    rw [hz] at hh
    have hy4 : Real.tan y = 4 := by linarith [h₀]
    rw [hy4] at hh
    norm_num at hh
  have hy : Real.tan y ≠ 0 := by
    intro hz
    have hh := h₁
    change 1 / Real.tan x + 1 / Real.tan y = 5 at hh
    rw [hz] at hh
    have hx4 : Real.tan x = 4 := by linarith [h₀]
    rw [hx4] at hh
    norm_num at hh
  have hh := h₁
  field_simp [hx, hy] at hh
  nlinarith [h₀]
theorem DtrLemma61 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : 1 - Real.tan x * Real.tan y ≠ 0 := by
  have h := (@DtrLemma41 x y h₀ h₁)
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (1 - Real.tan x * Real.tan y ≠ 0) := @DtrLemma61 x y h₀ h₁
#print axioms DtrLemma61
end S2Run_F1335_on0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F1335_on0_6_1_lemma.DtrLemma41".toName]
  logInfo ("S2PASS/F1335_on0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on0_6_2_lemma
theorem DtrLemma62 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.cos x * Real.cos y - Real.sin x * Real.sin y ≠ 0 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  have hprod : Real.tan x * Real.tan y = 4 / 5 := by
    field_simp [ha, hb] at h₁
    nlinarith
  have hca : Real.cos x ≠ 0 := by
    intro hc
    apply ha
    rw [Real.tan_eq_sin_div_cos, hc, div_zero]
  have hcb : Real.cos y ≠ 0 := by
    intro hc
    apply hb
    rw [Real.tan_eq_sin_div_cos, hc, div_zero]
  have hsx : Real.sin x = Real.tan x * Real.cos x := by
    have h := (eq_div_iff hca).mp (Real.tan_eq_sin_div_cos x)
    linarith
  have hsy : Real.sin y = Real.tan y * Real.cos y := by
    have h := (eq_div_iff hcb).mp (Real.tan_eq_sin_div_cos y)
    linarith
  have heq : Real.cos x * Real.cos y - Real.sin x * Real.sin y =
      Real.cos x * Real.cos y * (1 - Real.tan x * Real.tan y) := by
    rw [hsx, hsy]
    ring
  rw [heq]
  exact mul_ne_zero (mul_ne_zero hca hcb) (by rw [hprod]; norm_num)
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.cos x * Real.cos y - Real.sin x * Real.sin y ≠ 0) := @DtrLemma62 x y h₀ h₁
#print axioms DtrLemma62
end S2Run_F1335_on0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on0_6_2_full
theorem DtrGoal {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan (x + y) = 20 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  have hprod : Real.tan x * Real.tan y = 4 / 5 := by
    field_simp [ha, hb] at h₁
    nlinarith
  have hca : Real.cos x ≠ 0 := by
    intro hc
    apply ha
    rw [Real.tan_eq_sin_div_cos, hc, div_zero]
  have hcb : Real.cos y ≠ 0 := by
    intro hc
    apply hb
    rw [Real.tan_eq_sin_div_cos, hc, div_zero]
  have hsx : Real.sin x = Real.tan x * Real.cos x := by
    have h := (eq_div_iff hca).mp (Real.tan_eq_sin_div_cos x)
    linarith
  have hsy : Real.sin y = Real.tan y * Real.cos y := by
    have h := (eq_div_iff hcb).mp (Real.tan_eq_sin_div_cos y)
    linarith
  have hden : Real.cos x * Real.cos y - Real.sin x * Real.sin y ≠ 0 := by
    have heq : Real.cos x * Real.cos y - Real.sin x * Real.sin y =
        Real.cos x * Real.cos y * (1 - Real.tan x * Real.tan y) := by
      rw [hsx, hsy]
      ring
    rw [heq]
    exact mul_ne_zero (mul_ne_zero hca hcb) (by rw [hprod]; norm_num)
  rw [Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add, hsx, hsy]
  field_simp [hca, hcb, hden]
  rw [h₀, hprod]
  norm_num
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan (x + y) = 20) := @DtrGoal x y h₀ h₁
#print axioms DtrGoal
end S2Run_F1335_on0_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on0_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on0_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on0_6_4_lemma
theorem DtrLemma64 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma64 x y h₀ h₁
#print axioms DtrLemma64
end S2Run_F1335_on0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on0_6_4_full
theorem DtrGoal {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan (x + y) = 20 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hp : Real.tan x * Real.tan y = 4 / 5 := by
    have hh := h₁
    field_simp [hx, hy] at hh
    rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
    linarith
  have hcx : Real.cos x ≠ 0 := by
    intro hc
    apply hx
    rw [Real.tan_eq_sin_div_cos, hc, div_zero]
  have hcy : Real.cos y ≠ 0 := by
    intro hc
    apply hy
    rw [Real.tan_eq_sin_div_cos, hc, div_zero]
  have hx' : ∀ k : ℤ, x ≠ (2 * ↑k + 1) * Real.pi / 2 := by
    intro k hk
    apply hcx
    rw [Real.cos_eq_zero_iff]
    exact ⟨k, hk⟩
  have hy' : ∀ k : ℤ, y ≠ (2 * ↑k + 1) * Real.pi / 2 := by
    intro k hk
    apply hcy
    rw [Real.cos_eq_zero_iff]
    exact ⟨k, hk⟩
  rw [Real.tan_add (Or.inl ⟨hx', hy'⟩), h₀, hp]
  norm_num
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan (x + y) = 20) := @DtrGoal x y h₀ h₁
#print axioms DtrGoal
end S2Run_F1335_on0_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on0_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on0_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on3_4_3_lemma
theorem DtrLemma43 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    rw [hx, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    rw [hy, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma43 x y h₀ h₁
#print axioms DtrLemma43
end S2Run_F1335_on3_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on3_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on3_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on3_4_4_lemma
theorem DtrLemma44 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma44 x y h₀ h₁
#print axioms DtrLemma44
end S2Run_F1335_on3_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on3_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on3_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on3_5_2_lemma
theorem DtrLemma52 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro h
    have hy : Real.tan y = 4 := by linarith
    rw [h, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro h
    have hx' : Real.tan x = 4 := by linarith
    rw [h, hx'] at h₁
    norm_num at h₁
  field_simp [hx, hy] at h₁
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma52 x y h₀ h₁
#print axioms DtrLemma52
end S2Run_F1335_on3_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on3_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on3_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on3_5_2_full
theorem DtrGoal {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan (x + y) = 20 := by
  have hx : Real.tan x ≠ 0 := by
    intro h
    have hy : Real.tan y = 4 := by linarith
    rw [h, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro h
    have hx' : Real.tan x = 4 := by linarith
    rw [h, hx'] at h₁
    norm_num at h₁
  have hp : Real.tan x * Real.tan y = 4 / 5 := by
    field_simp [hx, hy] at h₁
    nlinarith
  have hcx : Real.cos x ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos] at hx
    exact (div_ne_zero_iff.mp hx).2
  have hcy : Real.cos y ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos] at hy
    exact (div_ne_zero_iff.mp hy).2
  rw [Real.tan_add, hp, h₀]
  norm_num
  left
  constructor
  · intro k hk
    apply hcx
    exact Real.cos_eq_zero_iff.mpr ⟨k, hk⟩
  · intro k hk
    apply hcy
    exact Real.cos_eq_zero_iff.mpr ⟨k, hk⟩
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan (x + y) = 20) := @DtrGoal x y h₀ h₁
#print axioms DtrGoal
end S2Run_F1335_on3_5_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on3_5_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on3_5_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on3_5_3_lemma
theorem DtrLemma53 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    rw [hx, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    rw [hy, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma53 x y h₀ h₁
#print axioms DtrLemma53
end S2Run_F1335_on3_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on3_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on3_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on3_5_3_full
theorem DtrLemma43 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    rw [hx, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    rw [hy, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
theorem DtrGoal {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan (x + y) = 20 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    rw [hx, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    rw [hy, hx] at h₁
    norm_num at h₁
  have hcx : Real.cos x ≠ 0 := by
    intro hc
    apply ha
    rw [Real.tan_eq_sin_div_cos, hc]
    norm_num
  have hcy : Real.cos y ≠ 0 := by
    intro hc
    apply hb
    rw [Real.tan_eq_sin_div_cos, hc]
    norm_num
  rw [Real.tan_add, h₀, (@DtrLemma43 x y h₀ h₁)]
  norm_num
  left
  constructor
  · intro k hk
    exact hcx (Real.cos_eq_zero_iff.mpr ⟨k, hk⟩)
  · intro k hk
    exact hcy (Real.cos_eq_zero_iff.mpr ⟨k, hk⟩)
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan (x + y) = 20) := @DtrGoal x y h₀ h₁
#print axioms DtrGoal
end S2Run_F1335_on3_5_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on3_5_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F1335_on3_5_3_full.DtrLemma43".toName]
  logInfo ("S2PASS/F1335_on3_5_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on3_6_1_lemma
theorem DtrLemma21 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hz
    have hh := h₁
    change 1 / Real.tan x + 1 / Real.tan y = 5 at hh
    rw [hz] at hh
    have hy4 : Real.tan y = 4 := by linarith [h₀]
    rw [hy4] at hh
    norm_num at hh
  have hy : Real.tan y ≠ 0 := by
    intro hz
    have hh := h₁
    change 1 / Real.tan x + 1 / Real.tan y = 5 at hh
    rw [hz] at hh
    have hx4 : Real.tan x = 4 := by linarith [h₀]
    rw [hx4] at hh
    norm_num at hh
  have hh := h₁
  field_simp [hx, hy] at hh
  nlinarith [h₀]
theorem DtrLemma61 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : 1 - Real.tan x * Real.tan y ≠ 0 := by
  rw [(@DtrLemma21 x y h₀ h₁)]
  norm_num
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (1 - Real.tan x * Real.tan y ≠ 0) := @DtrLemma61 x y h₀ h₁
#print axioms DtrLemma61
end S2Run_F1335_on3_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on3_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F1335_on3_6_1_lemma.DtrLemma21".toName]
  logInfo ("S2PASS/F1335_on3_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on3_6_2_lemma
theorem DtrLemma62 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro h
    have hy : Real.tan y = 4 := by linarith
    rw [h, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro h
    have hx' : Real.tan x = 4 := by linarith
    rw [h, hx'] at h₁
    norm_num at h₁
  field_simp [hx, hy] at h₁
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma62 x y h₀ h₁
#print axioms DtrLemma62
end S2Run_F1335_on3_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on3_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on3_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on3_6_2_full
theorem DtrGoal {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan (x + y) = 20 := by
  have hx : Real.tan x ≠ 0 := by
    intro h
    have hy : Real.tan y = 4 := by linarith
    rw [h, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro h
    have hx' : Real.tan x = 4 := by linarith
    rw [h, hx'] at h₁
    norm_num at h₁
  have hp : Real.tan x * Real.tan y = 4 / 5 := by
    field_simp [hx, hy] at h₁
    nlinarith
  have hcx : Real.cos x ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos] at hx
    exact (div_ne_zero_iff.mp hx).2
  have hcy : Real.cos y ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos] at hy
    exact (div_ne_zero_iff.mp hy).2
  rw [Real.tan_add, hp, h₀]
  norm_num
  left
  constructor
  · intro k hk
    apply hcx
    exact Real.cos_eq_zero_iff.mpr ⟨k, hk⟩
  · intro k hk
    apply hcy
    exact Real.cos_eq_zero_iff.mpr ⟨k, hk⟩
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan (x + y) = 20) := @DtrGoal x y h₀ h₁
#print axioms DtrGoal
end S2Run_F1335_on3_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on3_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on3_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on3_6_3_lemma
theorem DtrLemma43 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    rw [hx, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    rw [hy, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
theorem DtrLemma63 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  exact (@DtrLemma43 x y h₀ h₁)
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma63 x y h₀ h₁
#print axioms DtrLemma63
end S2Run_F1335_on3_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on3_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F1335_on3_6_3_lemma.DtrLemma43".toName]
  logInfo ("S2PASS/F1335_on3_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on3_6_3_full
theorem DtrLemma43 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    rw [hx, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    rw [hy, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
theorem DtrGoal {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan (x + y) = 20 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    rw [hx, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    rw [hy, hx] at h₁
    norm_num at h₁
  have hcx : Real.cos x ≠ 0 := by
    intro hc
    apply ha
    rw [Real.tan_eq_sin_div_cos, hc]
    norm_num
  have hcy : Real.cos y ≠ 0 := by
    intro hc
    apply hb
    rw [Real.tan_eq_sin_div_cos, hc]
    norm_num
  rw [Real.tan_add, h₀, (@DtrLemma43 x y h₀ h₁)]
  norm_num
  left
  constructor
  · intro k hk
    exact hcx (Real.cos_eq_zero_iff.mpr ⟨k, hk⟩)
  · intro k hk
    exact hcy (Real.cos_eq_zero_iff.mpr ⟨k, hk⟩)
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan (x + y) = 20) := @DtrGoal x y h₀ h₁
#print axioms DtrGoal
end S2Run_F1335_on3_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on3_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F1335_on3_6_3_full.DtrLemma43".toName]
  logInfo ("S2PASS/F1335_on3_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on3_6_4_lemma
theorem DtrLemma64 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma64 x y h₀ h₁
#print axioms DtrLemma64
end S2Run_F1335_on3_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on3_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on3_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on1_4_1_lemma
theorem DtrLemma41 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro h
    have hb : Real.tan y = 4 := by simpa [h] using h₀
    simp [h, hb] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro h
    have ha : Real.tan x = 4 := by simpa [h] using h₀
    simp [h, ha] at h₁
    norm_num at h₁
  have hs : Real.tan x + Real.tan y = 5 * (Real.tan x * Real.tan y) := by
    field_simp [hx, hy] at h₁
    nlinarith [h₁]
  rw [h₀] at hs
  nlinarith [hs]
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma41 x y h₀ h₁
#print axioms DtrLemma41
end S2Run_F1335_on1_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on1_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on1_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on1_4_2_lemma
theorem DtrLemma42 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma42 x y h₀ h₁
#print axioms DtrLemma42
end S2Run_F1335_on1_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on1_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on1_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on1_4_4_lemma
theorem DtrLemma44 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma44 x y h₀ h₁
#print axioms DtrLemma44
end S2Run_F1335_on1_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on1_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on1_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on1_5_1_lemma
theorem DtrLemma51 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x ≠ 0 ∧ Real.tan y ≠ 0 := by
  constructor
  · intro h
    have hb : Real.tan y = 4 := by simpa [h] using h₀
    simp [h, hb] at h₁
    norm_num at h₁
  · intro h
    have ha : Real.tan x = 4 := by simpa [h] using h₀
    simp [h, ha] at h₁
    norm_num at h₁
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x ≠ 0 ∧ Real.tan y ≠ 0) := @DtrLemma51 x y h₀ h₁
#print axioms DtrLemma51
end S2Run_F1335_on1_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on1_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on1_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on1_5_2_lemma
theorem DtrLemma52 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma52 x y h₀ h₁
#print axioms DtrLemma52
end S2Run_F1335_on1_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on1_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on1_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on1_5_2_full
theorem DtrGoal {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan (x + y) = 20 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  have hprod : Real.tan x * Real.tan y = 4 / 5 := by
    field_simp [ha, hb] at h₁
    nlinarith
  have hca : Real.cos x ≠ 0 := by
    intro hc
    apply ha
    rw [Real.tan_eq_sin_div_cos, hc, div_zero]
  have hcb : Real.cos y ≠ 0 := by
    intro hc
    apply hb
    rw [Real.tan_eq_sin_div_cos, hc, div_zero]
  have hs : (∀ k : ℤ, x ≠ (2 * (k : ℝ) + 1) * Real.pi / 2) ∧
      (∀ l : ℤ, y ≠ (2 * (l : ℝ) + 1) * Real.pi / 2) :=
    ⟨Real.cos_ne_zero_iff.mp hca, Real.cos_ne_zero_iff.mp hcb⟩
  rw [Real.tan_add (Or.inl hs), h₀, hprod]
  norm_num
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan (x + y) = 20) := @DtrGoal x y h₀ h₁
#print axioms DtrGoal
end S2Run_F1335_on1_5_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on1_5_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on1_5_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on1_5_3_lemma
theorem DtrLemma53 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hz
    have hy4 : Real.tan y = 4 := by rw [hz] at h₀; linarith
    rw [hz] at h₁
    simp only [div_zero, zero_add] at h₁
    rw [hy4] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hz
    have hx4 : Real.tan x = 4 := by rw [hz] at h₀; linarith
    rw [hz] at h₁
    simp only [div_zero, add_zero] at h₁
    rw [hx4] at h₁
    norm_num at h₁
  have hrec : (Real.tan x + Real.tan y) / (Real.tan x * Real.tan y) = 5 := by
    calc
      (Real.tan x + Real.tan y) / (Real.tan x * Real.tan y) =
          1 / Real.tan x + 1 / Real.tan y := by field_simp [hx, hy]; ring
      _ = 5 := h₁
  rw [h₀] at hrec
  have hh := (div_eq_iff (mul_ne_zero hx hy)).mp hrec
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma53 x y h₀ h₁
#print axioms DtrLemma53
end S2Run_F1335_on1_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on1_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on1_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on1_5_4_lemma
theorem DtrLemma54 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.cos x ≠ 0 → Real.cos y ≠ 0 → Real.tan x * Real.tan y = 4 / 5 → Real.cos (x + y) ≠ 0 := by
  intro hcx hcy hp
  have hsx : Real.sin x = Real.tan x * Real.cos x := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  have hsy : Real.sin y = Real.tan y * Real.cos y := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  rw [Real.cos_add, hsx, hsy]
  have he : Real.cos x * Real.cos y - Real.tan x * Real.cos x * (Real.tan y * Real.cos y) =
      Real.cos x * Real.cos y * (1 - Real.tan x * Real.tan y) := by ring
  rw [he, hp]
  exact mul_ne_zero (mul_ne_zero hcx hcy) (by norm_num)
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.cos x ≠ 0 → Real.cos y ≠ 0 → Real.tan x * Real.tan y = 4 / 5 → Real.cos (x + y) ≠ 0) := @DtrLemma54 x y h₀ h₁
#print axioms DtrLemma54
end S2Run_F1335_on1_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on1_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on1_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on1_6_1_lemma
theorem DtrLemma61 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro h
    have hb : Real.tan y = 4 := by simpa [h] using h₀
    simp [h, hb] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro h
    have ha : Real.tan x = 4 := by simpa [h] using h₀
    simp [h, ha] at h₁
    norm_num at h₁
  have hs : Real.tan x + Real.tan y = 5 * (Real.tan x * Real.tan y) := by
    field_simp [hx, hy] at h₁
    nlinarith [h₁]
  rw [h₀] at hs
  nlinarith [hs]
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma61 x y h₀ h₁
#print axioms DtrLemma61
end S2Run_F1335_on1_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on1_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on1_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on1_6_2_lemma
theorem DtrLemma62 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma62 x y h₀ h₁
#print axioms DtrLemma62
end S2Run_F1335_on1_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on1_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on1_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on1_6_2_full
theorem DtrGoal {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan (x + y) = 20 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  have hprod : Real.tan x * Real.tan y = 4 / 5 := by
    field_simp [ha, hb] at h₁
    nlinarith
  have hca : Real.cos x ≠ 0 := by
    intro hc
    apply ha
    rw [Real.tan_eq_sin_div_cos, hc, div_zero]
  have hcb : Real.cos y ≠ 0 := by
    intro hc
    apply hb
    rw [Real.tan_eq_sin_div_cos, hc, div_zero]
  have hs : (∀ k : ℤ, x ≠ (2 * (k : ℝ) + 1) * Real.pi / 2) ∧
      (∀ l : ℤ, y ≠ (2 * (l : ℝ) + 1) * Real.pi / 2) :=
    ⟨Real.cos_ne_zero_iff.mp hca, Real.cos_ne_zero_iff.mp hcb⟩
  rw [Real.tan_add (Or.inl hs), h₀, hprod]
  norm_num
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan (x + y) = 20) := @DtrGoal x y h₀ h₁
#print axioms DtrGoal
end S2Run_F1335_on1_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on1_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on1_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on1_6_3_lemma
theorem DtrLemma54 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.cos x ≠ 0 → Real.cos y ≠ 0 → Real.tan x * Real.tan y = 4 / 5 → Real.cos (x + y) ≠ 0 := by
  intro hcx hcy hp
  have hsx : Real.sin x = Real.tan x * Real.cos x := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  have hsy : Real.sin y = Real.tan y * Real.cos y := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  rw [Real.cos_add, hsx, hsy]
  have he : Real.cos x * Real.cos y - Real.tan x * Real.cos x * (Real.tan y * Real.cos y) =
      Real.cos x * Real.cos y * (1 - Real.tan x * Real.tan y) := by ring
  rw [he, hp]
  exact mul_ne_zero (mul_ne_zero hcx hcy) (by norm_num)
theorem DtrLemma63 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.cos x ≠ 0 → Real.cos y ≠ 0 → Real.tan x * Real.tan y = 4 / 5 → Real.cos (x + y) ≠ 0 := by
  exact (@DtrLemma54 x y h₀ h₁)
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.cos x ≠ 0 → Real.cos y ≠ 0 → Real.tan x * Real.tan y = 4 / 5 → Real.cos (x + y) ≠ 0) := @DtrLemma63 x y h₀ h₁
#print axioms DtrLemma63
end S2Run_F1335_on1_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on1_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F1335_on1_6_3_lemma.DtrLemma54".toName]
  logInfo ("S2PASS/F1335_on1_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on1_6_4_lemma
theorem DtrLemma64 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.cos x ≠ 0 → Real.sin x = Real.tan x * Real.cos x := by
  intro hcx
  rw [Real.tan_eq_sin_div_cos]
  field_simp
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.cos x ≠ 0 → Real.sin x = Real.tan x * Real.cos x) := @DtrLemma64 x y h₀ h₁
#print axioms DtrLemma64
end S2Run_F1335_on1_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on1_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on1_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_off2_4_2_lemma
theorem DtrLemma42 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma42 x y h₀ h₁
#print axioms DtrLemma42
end S2Run_F1335_off2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_off2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_off2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_off2_4_4_lemma
theorem DtrLemma44 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma44 x y h₀ h₁
#print axioms DtrLemma44
end S2Run_F1335_off2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_off2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_off2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_off2_5_2_lemma
theorem DtrLemma52 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.cos x ≠ 0 ∧ Real.cos y ≠ 0 := by
  constructor
  · intro hc
    have hx : Real.tan x = 0 := by rw [Real.tan_eq_sin_div_cos, hc, div_zero]
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  · intro hc
    have hy : Real.tan y = 0 := by rw [Real.tan_eq_sin_div_cos, hc, div_zero]
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.cos x ≠ 0 ∧ Real.cos y ≠ 0) := @DtrLemma52 x y h₀ h₁
#print axioms DtrLemma52
end S2Run_F1335_off2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_off2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_off2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_off2_5_4_lemma
theorem DtrLemma54 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma54 x y h₀ h₁
#print axioms DtrLemma54
end S2Run_F1335_off2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_off2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_off2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_off2_6_2_lemma
theorem DtrLemma62 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma62 x y h₀ h₁
#print axioms DtrLemma62
end S2Run_F1335_off2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_off2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_off2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_off2_6_4_lemma
theorem DtrLemma64 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma64 x y h₀ h₁
#print axioms DtrLemma64
end S2Run_F1335_off2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_off2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_off2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on2_4_2_lemma
theorem DtrLemma42 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma42 x y h₀ h₁
#print axioms DtrLemma42
end S2Run_F1335_on2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on2_4_4_lemma
theorem DtrLemma44 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma44 x y h₀ h₁
#print axioms DtrLemma44
end S2Run_F1335_on2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on2_5_2_lemma
theorem DtrLemma52 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma52 x y h₀ h₁
#print axioms DtrLemma52
end S2Run_F1335_on2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on2_5_2_full
theorem DtrGoal {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan (x + y) = 20 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  have hprod : Real.tan x * Real.tan y = 4 / 5 := by
    field_simp [ha, hb] at h₁
    nlinarith
  have hca : Real.cos x ≠ 0 := by
    intro hc
    apply ha
    rw [Real.tan_eq_sin_div_cos, hc, div_zero]
  have hcb : Real.cos y ≠ 0 := by
    intro hc
    apply hb
    rw [Real.tan_eq_sin_div_cos, hc, div_zero]
  have hsx : Real.sin x = Real.tan x * Real.cos x := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  have hsy : Real.sin y = Real.tan y * Real.cos y := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  have hd : 1 - Real.tan x * Real.tan y ≠ 0 := by
    rw [hprod]
    norm_num
  rw [Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add, hsx, hsy]
  field_simp [hca, hcb, hd]
  nlinarith [h₀, hprod]
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan (x + y) = 20) := @DtrGoal x y h₀ h₁
#print axioms DtrGoal
end S2Run_F1335_on2_5_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on2_5_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on2_5_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on2_5_4_lemma
theorem DtrLemma54 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma54 x y h₀ h₁
#print axioms DtrLemma54
end S2Run_F1335_on2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on2_6_2_lemma
theorem DtrLemma62 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma62 x y h₀ h₁
#print axioms DtrLemma62
end S2Run_F1335_on2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on2_6_3_lemma
theorem DtrLemma21 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hz
    have hh := h₁
    change 1 / Real.tan x + 1 / Real.tan y = 5 at hh
    rw [hz] at hh
    have hy4 : Real.tan y = 4 := by linarith [h₀]
    rw [hy4] at hh
    norm_num at hh
  have hy : Real.tan y ≠ 0 := by
    intro hz
    have hh := h₁
    change 1 / Real.tan x + 1 / Real.tan y = 5 at hh
    rw [hz] at hh
    have hx4 : Real.tan x = 4 := by linarith [h₀]
    rw [hx4] at hh
    norm_num at hh
  have hh := h₁
  field_simp [hx, hy] at hh
  nlinarith [h₀]
theorem DtrLemma63 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  exact (@DtrLemma21 x y h₀ h₁)
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma63 x y h₀ h₁
#print axioms DtrLemma63
end S2Run_F1335_on2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F1335_on2_6_3_lemma.DtrLemma21".toName]
  logInfo ("S2PASS/F1335_on2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on2_6_4_lemma
theorem DtrLemma64 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma64 x y h₀ h₁
#print axioms DtrLemma64
end S2Run_F1335_on2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on4_4_2_lemma
theorem DtrLemma21 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hz
    have hh := h₁
    change 1 / Real.tan x + 1 / Real.tan y = 5 at hh
    rw [hz] at hh
    have hy4 : Real.tan y = 4 := by linarith [h₀]
    rw [hy4] at hh
    norm_num at hh
  have hy : Real.tan y ≠ 0 := by
    intro hz
    have hh := h₁
    change 1 / Real.tan x + 1 / Real.tan y = 5 at hh
    rw [hz] at hh
    have hx4 : Real.tan x = 4 := by linarith [h₀]
    rw [hx4] at hh
    norm_num at hh
  have hh := h₁
  field_simp [hx, hy] at hh
  nlinarith [h₀]
theorem DtrLemma42 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : 1 - Real.tan x * Real.tan y ≠ 0 := by
  rw [(@DtrLemma21 x y h₀ h₁)]
  norm_num
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (1 - Real.tan x * Real.tan y ≠ 0) := @DtrLemma42 x y h₀ h₁
#print axioms DtrLemma42
end S2Run_F1335_on4_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on4_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F1335_on4_4_2_lemma.DtrLemma21".toName]
  logInfo ("S2PASS/F1335_on4_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on4_5_4_lemma
theorem DtrLemma54 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith [h₀]
    rw [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx' : Real.tan x = 4 := by linarith [h₀]
    rw [hy, hx'] at h₁
    norm_num at h₁
  field_simp [hx, hy] at h₁
  nlinarith [h₀]
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma54 x y h₀ h₁
#print axioms DtrLemma54
end S2Run_F1335_on4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_on4_6_4_lemma
theorem DtrLemma64 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith [h₀]
    rw [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx' : Real.tan x = 4 := by linarith [h₀]
    rw [hy, hx'] at h₁
    norm_num at h₁
  field_simp [hx, hy] at h₁
  nlinarith [h₀]
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma64 x y h₀ h₁
#print axioms DtrLemma64
end S2Run_F1335_on4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_on4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_on4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_off0_4_1_lemma
theorem DtrLemma41 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hz
    have hh := h₁
    change 1 / Real.tan x + 1 / Real.tan y = 5 at hh
    rw [hz] at hh
    have hy4 : Real.tan y = 4 := by linarith [h₀]
    rw [hy4] at hh
    norm_num at hh
  have hy : Real.tan y ≠ 0 := by
    intro hz
    have hh := h₁
    change 1 / Real.tan x + 1 / Real.tan y = 5 at hh
    rw [hz] at hh
    have hx4 : Real.tan x = 4 := by linarith [h₀]
    rw [hx4] at hh
    norm_num at hh
  have hh := h₁
  field_simp [hx, hy] at hh
  nlinarith [h₀]
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma41 x y h₀ h₁
#print axioms DtrLemma41
end S2Run_F1335_off0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_off0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_off0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_off0_4_2_lemma
theorem DtrLemma42 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma42 x y h₀ h₁
#print axioms DtrLemma42
end S2Run_F1335_off0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_off0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_off0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_off0_4_4_lemma
theorem DtrLemma44 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma44 x y h₀ h₁
#print axioms DtrLemma44
end S2Run_F1335_off0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_off0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_off0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_off0_5_2_lemma
theorem DtrLemma52 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma52 x y h₀ h₁
#print axioms DtrLemma52
end S2Run_F1335_off0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_off0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_off0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_off0_5_4_lemma
theorem DtrLemma54 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma54 x y h₀ h₁
#print axioms DtrLemma54
end S2Run_F1335_off0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_off0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_off0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_off0_6_4_lemma
theorem DtrLemma64 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma64 x y h₀ h₁
#print axioms DtrLemma64
end S2Run_F1335_off0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_off0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_off0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_roff0_4_1_lemma
theorem DtrLemma41 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hz
    have hh := h₁
    change 1 / Real.tan x + 1 / Real.tan y = 5 at hh
    rw [hz] at hh
    have hy4 : Real.tan y = 4 := by linarith [h₀]
    rw [hy4] at hh
    norm_num at hh
  have hy : Real.tan y ≠ 0 := by
    intro hz
    have hh := h₁
    change 1 / Real.tan x + 1 / Real.tan y = 5 at hh
    rw [hz] at hh
    have hx4 : Real.tan x = 4 := by linarith [h₀]
    rw [hx4] at hh
    norm_num at hh
  have hh := h₁
  field_simp [hx, hy] at hh
  nlinarith [h₀]
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma41 x y h₀ h₁
#print axioms DtrLemma41
end S2Run_F1335_roff0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_roff0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_roff0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_roff0_4_2_lemma
theorem DtrLemma42 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma42 x y h₀ h₁
#print axioms DtrLemma42
end S2Run_F1335_roff0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_roff0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_roff0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_roff0_4_3_lemma
theorem DtrLemma43 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hz
    have hy : Real.tan y = 4 := by linarith
    rw [hz, hy] at h₁
    norm_num [Real.cot] at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hz
    have hx : Real.tan x = 4 := by linarith
    rw [hz, hx] at h₁
    norm_num [Real.cot] at h₁
  have hrec : (Real.tan x + Real.tan y) / (Real.tan x * Real.tan y) = 5 := by
    calc
      (Real.tan x + Real.tan y) / (Real.tan x * Real.tan y) =
          1 / Real.tan x + 1 / Real.tan y := by field_simp [hx, hy]; ring
      _ = 5 := h₁
  rw [h₀] at hrec
  have hh := (div_eq_iff (mul_ne_zero hx hy)).mp hrec
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma43 x y h₀ h₁
#print axioms DtrLemma43
end S2Run_F1335_roff0_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_roff0_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_roff0_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_roff0_4_4_lemma
theorem DtrLemma44 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma44 x y h₀ h₁
#print axioms DtrLemma44
end S2Run_F1335_roff0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_roff0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_roff0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_roff0_5_1_lemma
theorem DtrLemma51 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hz
    have hh := h₁
    change 1 / Real.tan x + 1 / Real.tan y = 5 at hh
    rw [hz] at hh
    have hy4 : Real.tan y = 4 := by linarith [h₀]
    rw [hy4] at hh
    norm_num at hh
  have hy : Real.tan y ≠ 0 := by
    intro hz
    have hh := h₁
    change 1 / Real.tan x + 1 / Real.tan y = 5 at hh
    rw [hz] at hh
    have hx4 : Real.tan x = 4 := by linarith [h₀]
    rw [hx4] at hh
    norm_num at hh
  have hh := h₁
  field_simp [hx, hy] at hh
  nlinarith [h₀]
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma51 x y h₀ h₁
#print axioms DtrLemma51
end S2Run_F1335_roff0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_roff0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_roff0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_roff0_5_2_lemma
theorem DtrLemma52 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma52 x y h₀ h₁
#print axioms DtrLemma52
end S2Run_F1335_roff0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_roff0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_roff0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_roff0_5_3_lemma
theorem DtrLemma53 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hz
    have hy : Real.tan y = 4 := by linarith
    rw [hz, hy] at h₁
    norm_num [Real.cot] at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hz
    have hx : Real.tan x = 4 := by linarith
    rw [hz, hx] at h₁
    norm_num [Real.cot] at h₁
  have hrec : (Real.tan x + Real.tan y) / (Real.tan x * Real.tan y) = 5 := by
    calc
      (Real.tan x + Real.tan y) / (Real.tan x * Real.tan y) =
          1 / Real.tan x + 1 / Real.tan y := by field_simp [hx, hy]; ring
      _ = 5 := h₁
  rw [h₀] at hrec
  have hh := (div_eq_iff (mul_ne_zero hx hy)).mp hrec
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma53 x y h₀ h₁
#print axioms DtrLemma53
end S2Run_F1335_roff0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_roff0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_roff0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_roff0_5_3_full
theorem DtrGoal {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan (x + y) = 20 := by
  have hx : Real.tan x ≠ 0 := by
    intro hz
    have hy : Real.tan y = 4 := by linarith
    rw [hz, hy] at h₁
    norm_num [Real.cot] at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hz
    have hx : Real.tan x = 4 := by linarith
    rw [hz, hx] at h₁
    norm_num [Real.cot] at h₁
  have hrec : (Real.tan x + Real.tan y) / (Real.tan x * Real.tan y) = 5 := by
    calc
      (Real.tan x + Real.tan y) / (Real.tan x * Real.tan y) =
          1 / Real.tan x + 1 / Real.tan y := by field_simp [hx, hy]; ring
      _ = 5 := h₁
  rw [h₀] at hrec
  have hp : Real.tan x * Real.tan y = 4 / 5 := by
    have hh := (div_eq_iff (mul_ne_zero hx hy)).mp hrec
    linarith
  have hcx : Real.cos x ≠ 0 := by
    intro hc
    apply hx
    rw [Real.tan_eq_sin_div_cos, hc, div_zero]
  have hcy : Real.cos y ≠ 0 := by
    intro hc
    apply hy
    rw [Real.tan_eq_sin_div_cos, hc, div_zero]
  have hsx : Real.sin x = Real.tan x * Real.cos x := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  have hsy : Real.sin y = Real.tan y * Real.cos y := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  rw [Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add, hsx, hsy]
  field_simp [hcx, hcy]
  rw [h₀, hp]
  ring
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan (x + y) = 20) := @DtrGoal x y h₀ h₁
#print axioms DtrGoal
end S2Run_F1335_roff0_5_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_roff0_5_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_roff0_5_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_roff0_5_4_lemma
theorem DtrLemma54 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma54 x y h₀ h₁
#print axioms DtrLemma54
end S2Run_F1335_roff0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_roff0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_roff0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_roff0_6_2_lemma
theorem DtrLemma62 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma62 x y h₀ h₁
#print axioms DtrLemma62
end S2Run_F1335_roff0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_roff0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_roff0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_roff0_6_3_lemma
theorem DtrLemma63 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hz
    have hy : Real.tan y = 4 := by linarith
    rw [hz, hy] at h₁
    norm_num [Real.cot] at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hz
    have hx : Real.tan x = 4 := by linarith
    rw [hz, hx] at h₁
    norm_num [Real.cot] at h₁
  have hrec : (Real.tan x + Real.tan y) / (Real.tan x * Real.tan y) = 5 := by
    calc
      (Real.tan x + Real.tan y) / (Real.tan x * Real.tan y) =
          1 / Real.tan x + 1 / Real.tan y := by field_simp [hx, hy]; ring
      _ = 5 := h₁
  rw [h₀] at hrec
  have hh := (div_eq_iff (mul_ne_zero hx hy)).mp hrec
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma63 x y h₀ h₁
#print axioms DtrLemma63
end S2Run_F1335_roff0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_roff0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_roff0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_roff0_6_3_full
theorem DtrGoal {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan (x + y) = 20 := by
  have hx : Real.tan x ≠ 0 := by
    intro hz
    have hy : Real.tan y = 4 := by linarith
    rw [hz, hy] at h₁
    norm_num [Real.cot] at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hz
    have hx : Real.tan x = 4 := by linarith
    rw [hz, hx] at h₁
    norm_num [Real.cot] at h₁
  have hrec : (Real.tan x + Real.tan y) / (Real.tan x * Real.tan y) = 5 := by
    calc
      (Real.tan x + Real.tan y) / (Real.tan x * Real.tan y) =
          1 / Real.tan x + 1 / Real.tan y := by field_simp [hx, hy]; ring
      _ = 5 := h₁
  rw [h₀] at hrec
  have hp : Real.tan x * Real.tan y = 4 / 5 := by
    have hh := (div_eq_iff (mul_ne_zero hx hy)).mp hrec
    linarith
  have hcx : Real.cos x ≠ 0 := by
    intro hc
    apply hx
    rw [Real.tan_eq_sin_div_cos, hc, div_zero]
  have hcy : Real.cos y ≠ 0 := by
    intro hc
    apply hy
    rw [Real.tan_eq_sin_div_cos, hc, div_zero]
  have hsx : Real.sin x = Real.tan x * Real.cos x := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  have hsy : Real.sin y = Real.tan y * Real.cos y := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  have hc : Real.cos (x + y) ≠ 0 := by
    rw [Real.cos_add, hsx, hsy]
    have he : Real.cos x * Real.cos y - Real.tan x * Real.cos x * (Real.tan y * Real.cos y) =
        Real.cos x * Real.cos y * (1 - Real.tan x * Real.tan y) := by ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero hcx hcy) (by rw [hp]; norm_num)
  rw [Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add, hsx, hsy]
  have he : Real.tan x * Real.cos x * Real.cos y + Real.cos x * (Real.tan y * Real.cos y) =
      (Real.tan x + Real.tan y) * (Real.cos x * Real.cos y) := by ring
  have he' : Real.cos x * Real.cos y - Real.tan x * Real.cos x * (Real.tan y * Real.cos y) =
      (1 - Real.tan x * Real.tan y) * (Real.cos x * Real.cos y) := by ring
  rw [he, he', h₀, hp]
  field_simp
  norm_num
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan (x + y) = 20) := @DtrGoal x y h₀ h₁
#print axioms DtrGoal
end S2Run_F1335_roff0_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_roff0_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_roff0_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_roff0_6_4_lemma
theorem DtrLemma64 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma64 x y h₀ h₁
#print axioms DtrLemma64
end S2Run_F1335_roff0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_roff0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_roff0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_roff0_6_4_full
theorem DtrGoal {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan (x + y) = 20 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hp : Real.tan x * Real.tan y = 4 / 5 := by
    have hh := h₁
    field_simp [hx, hy] at hh
    rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
    linarith
  have hcx : Real.cos x ≠ 0 := by
    intro hc
    apply hx
    rw [Real.tan_eq_sin_div_cos, hc, div_zero]
  have hcy : Real.cos y ≠ 0 := by
    intro hc
    apply hy
    rw [Real.tan_eq_sin_div_cos, hc, div_zero]
  have hsx : Real.sin x = Real.tan x * Real.cos x := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  have hsy : Real.sin y = Real.tan y * Real.cos y := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  have hd : Real.cos (x + y) ≠ 0 := by
    rw [Real.cos_add, hsx, hsy]
    have he : Real.cos x * Real.cos y - Real.tan x * Real.cos x * (Real.tan y * Real.cos y) =
        Real.cos x * Real.cos y * (1 - Real.tan x * Real.tan y) := by ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero hcx hcy) (by rw [hp]; norm_num)
  rw [Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add, hsx, hsy]
  field_simp [hcx, hcy]
  rw [h₀, hp]
  norm_num
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan (x + y) = 20) := @DtrGoal x y h₀ h₁
#print axioms DtrGoal
end S2Run_F1335_roff0_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_roff0_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_roff0_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_roff2_4_2_lemma
theorem DtrLemma42 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma42 x y h₀ h₁
#print axioms DtrLemma42
end S2Run_F1335_roff2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_roff2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_roff2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_roff2_4_4_lemma
theorem DtrLemma44 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma44 x y h₀ h₁
#print axioms DtrLemma44
end S2Run_F1335_roff2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_roff2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_roff2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_roff2_5_2_lemma
theorem DtrLemma52 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma52 x y h₀ h₁
#print axioms DtrLemma52
end S2Run_F1335_roff2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_roff2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_roff2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_roff2_5_4_lemma
theorem DtrLemma54 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma54 x y h₀ h₁
#print axioms DtrLemma54
end S2Run_F1335_roff2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_roff2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_roff2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_roff2_6_2_lemma
theorem DtrLemma62 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma62 x y h₀ h₁
#print axioms DtrLemma62
end S2Run_F1335_roff2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_roff2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_roff2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_roff2_6_4_lemma
theorem DtrLemma64 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma64 x y h₀ h₁
#print axioms DtrLemma64
end S2Run_F1335_roff2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_roff2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_roff2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron0_4_1_lemma
theorem DtrLemma41 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hz
    have hh := h₁
    change 1 / Real.tan x + 1 / Real.tan y = 5 at hh
    rw [hz] at hh
    have hy4 : Real.tan y = 4 := by linarith [h₀]
    rw [hy4] at hh
    norm_num at hh
  have hy : Real.tan y ≠ 0 := by
    intro hz
    have hh := h₁
    change 1 / Real.tan x + 1 / Real.tan y = 5 at hh
    rw [hz] at hh
    have hx4 : Real.tan x = 4 := by linarith [h₀]
    rw [hx4] at hh
    norm_num at hh
  have hh := h₁
  field_simp [hx, hy] at hh
  nlinarith [h₀]
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma41 x y h₀ h₁
#print axioms DtrLemma41
end S2Run_F1335_ron0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_ron0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron0_4_2_lemma
theorem DtrLemma42 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma42 x y h₀ h₁
#print axioms DtrLemma42
end S2Run_F1335_ron0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_ron0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron0_4_4_lemma
theorem DtrLemma44 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma44 x y h₀ h₁
#print axioms DtrLemma44
end S2Run_F1335_ron0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_ron0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron0_5_1_lemma
theorem DtrLemma51 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hz
    have hh := h₁
    change 1 / Real.tan x + 1 / Real.tan y = 5 at hh
    rw [hz] at hh
    have hy4 : Real.tan y = 4 := by linarith [h₀]
    rw [hy4] at hh
    norm_num at hh
  have hy : Real.tan y ≠ 0 := by
    intro hz
    have hh := h₁
    change 1 / Real.tan x + 1 / Real.tan y = 5 at hh
    rw [hz] at hh
    have hx4 : Real.tan x = 4 := by linarith [h₀]
    rw [hx4] at hh
    norm_num at hh
  have hh := h₁
  field_simp [hx, hy] at hh
  nlinarith [h₀]
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma51 x y h₀ h₁
#print axioms DtrLemma51
end S2Run_F1335_ron0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_ron0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron0_5_2_lemma
theorem DtrLemma52 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma52 x y h₀ h₁
#print axioms DtrLemma52
end S2Run_F1335_ron0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_ron0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron0_5_4_lemma
theorem DtrLemma54 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma54 x y h₀ h₁
#print axioms DtrLemma54
end S2Run_F1335_ron0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_ron0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron0_6_2_lemma
theorem DtrLemma62 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma62 x y h₀ h₁
#print axioms DtrLemma62
end S2Run_F1335_ron0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_ron0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron0_6_3_lemma
theorem DtrLemma63 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x ≠ 0 ∧ Real.tan y ≠ 0 := by
  constructor
  · intro hz
    have hty : Real.tan y = 4 := by linarith
    rw [hz, hty] at h₁
    norm_num at h₁
  · intro hz
    have htx : Real.tan x = 4 := by linarith
    rw [hz, htx] at h₁
    norm_num at h₁
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x ≠ 0 ∧ Real.tan y ≠ 0) := @DtrLemma63 x y h₀ h₁
#print axioms DtrLemma63
end S2Run_F1335_ron0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_ron0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron0_6_4_lemma
theorem DtrLemma64 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma64 x y h₀ h₁
#print axioms DtrLemma64
end S2Run_F1335_ron0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_ron0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron1_4_2_lemma
theorem DtrLemma42 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma42 x y h₀ h₁
#print axioms DtrLemma42
end S2Run_F1335_ron1_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron1_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_ron1_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron1_4_3_lemma
theorem DtrLemma21 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hz
    have hh := h₁
    change 1 / Real.tan x + 1 / Real.tan y = 5 at hh
    rw [hz] at hh
    have hy4 : Real.tan y = 4 := by linarith [h₀]
    rw [hy4] at hh
    norm_num at hh
  have hy : Real.tan y ≠ 0 := by
    intro hz
    have hh := h₁
    change 1 / Real.tan x + 1 / Real.tan y = 5 at hh
    rw [hz] at hh
    have hx4 : Real.tan x = 4 := by linarith [h₀]
    rw [hx4] at hh
    norm_num at hh
  have hh := h₁
  field_simp [hx, hy] at hh
  nlinarith [h₀]
theorem DtrLemma43 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  exact (@DtrLemma21 x y h₀ h₁)
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma43 x y h₀ h₁
#print axioms DtrLemma43
end S2Run_F1335_ron1_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron1_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F1335_ron1_4_3_lemma.DtrLemma21".toName]
  logInfo ("S2PASS/F1335_ron1_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron1_4_4_lemma
theorem DtrLemma44 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma44 x y h₀ h₁
#print axioms DtrLemma44
end S2Run_F1335_ron1_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron1_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_ron1_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron1_5_2_lemma
theorem DtrLemma52 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma52 x y h₀ h₁
#print axioms DtrLemma52
end S2Run_F1335_ron1_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron1_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_ron1_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron1_5_4_lemma
theorem DtrLemma54 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma54 x y h₀ h₁
#print axioms DtrLemma54
end S2Run_F1335_ron1_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron1_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_ron1_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron1_6_2_lemma
theorem DtrLemma12 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
theorem DtrLemma62 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  exact (@DtrLemma12 x y h₀ h₁)
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma62 x y h₀ h₁
#print axioms DtrLemma62
end S2Run_F1335_ron1_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron1_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F1335_ron1_6_2_lemma.DtrLemma12".toName]
  logInfo ("S2PASS/F1335_ron1_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron1_6_3_lemma
theorem DtrLemma21 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hz
    have hh := h₁
    change 1 / Real.tan x + 1 / Real.tan y = 5 at hh
    rw [hz] at hh
    have hy4 : Real.tan y = 4 := by linarith [h₀]
    rw [hy4] at hh
    norm_num at hh
  have hy : Real.tan y ≠ 0 := by
    intro hz
    have hh := h₁
    change 1 / Real.tan x + 1 / Real.tan y = 5 at hh
    rw [hz] at hh
    have hx4 : Real.tan x = 4 := by linarith [h₀]
    rw [hx4] at hh
    norm_num at hh
  have hh := h₁
  field_simp [hx, hy] at hh
  nlinarith [h₀]
theorem DtrLemma43 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  exact (@DtrLemma21 x y h₀ h₁)
theorem DtrLemma63 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  exact (@DtrLemma43 x y h₀ h₁)
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma63 x y h₀ h₁
#print axioms DtrLemma63
end S2Run_F1335_ron1_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron1_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F1335_ron1_6_3_lemma.DtrLemma21".toName,"S2Run_F1335_ron1_6_3_lemma.DtrLemma43".toName]
  logInfo ("S2PASS/F1335_ron1_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron1_6_4_lemma
theorem DtrLemma64 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma64 x y h₀ h₁
#print axioms DtrLemma64
end S2Run_F1335_ron1_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron1_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_ron1_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron2_4_2_lemma
theorem DtrLemma42 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma42 x y h₀ h₁
#print axioms DtrLemma42
end S2Run_F1335_ron2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_ron2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron2_4_4_lemma
theorem DtrLemma44 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma44 x y h₀ h₁
#print axioms DtrLemma44
end S2Run_F1335_ron2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_ron2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron2_5_1_lemma
theorem DtrLemma51 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hz
    have hb : Real.tan y = 4 := by simpa [hz] using h₀
    norm_num [hz, hb] at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hz
    have ha' : Real.tan x = 4 := by simpa [hz] using h₀
    norm_num [hz, ha'] at h₁
  field_simp [ha, hb] at h₁
  nlinarith [h₀, h₁]
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma51 x y h₀ h₁
#print axioms DtrLemma51
end S2Run_F1335_ron2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_ron2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron2_5_2_lemma
theorem DtrLemma52 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hx
    have hx0 : (1 : ℝ) / Real.tan x = 0 := by rw [hx]; norm_num
    have hy : Real.tan y = 4 := by linarith
    rw [hx0, hy] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hy
    have hy0 : (1 : ℝ) / Real.tan y = 0 := by rw [hy]; norm_num
    have hx : Real.tan x = 4 := by linarith
    rw [hy0, hx] at h₁
    norm_num at h₁
  field_simp [ha, hb] at h₁
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma52 x y h₀ h₁
#print axioms DtrLemma52
end S2Run_F1335_ron2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_ron2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron2_5_4_lemma
theorem DtrLemma54 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma54 x y h₀ h₁
#print axioms DtrLemma54
end S2Run_F1335_ron2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_ron2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron2_5_4_full
theorem DtrGoal {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan (x + y) = 20 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hp : Real.tan x * Real.tan y = 4 / 5 := by
    have hh := h₁
    field_simp [hx, hy] at hh
    rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
    linarith
  have hcx : Real.cos x ≠ 0 := by
    intro hc
    apply hx
    rw [Real.tan_eq_sin_div_cos, hc, div_zero]
  have hcy : Real.cos y ≠ 0 := by
    intro hc
    apply hy
    rw [Real.tan_eq_sin_div_cos, hc, div_zero]
  rw [Real.cos_ne_zero_iff] at hcx hcy
  rw [Real.tan_add, h₀, hp]
  · norm_num
  · exact Or.inl ⟨hcx, hcy⟩
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan (x + y) = 20) := @DtrGoal x y h₀ h₁
#print axioms DtrGoal
end S2Run_F1335_ron2_5_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron2_5_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_ron2_5_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron2_6_1_lemma
theorem DtrLemma61 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hz
    have hb : Real.tan y = 4 := by simpa [hz] using h₀
    norm_num [hz, hb] at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hz
    have ha' : Real.tan x = 4 := by simpa [hz] using h₀
    norm_num [hz, ha'] at h₁
  field_simp [ha, hb] at h₁
  nlinarith [h₀, h₁]
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma61 x y h₀ h₁
#print axioms DtrLemma61
end S2Run_F1335_ron2_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron2_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_ron2_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron2_6_3_lemma
theorem DtrLemma63 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro ha
    rw [ha] at h₁
    have hty : Real.tan y = 4 := by linarith [h₀]
    rw [hty] at h₁
    norm_num at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hb
    rw [hb] at h₁
    have htx : Real.tan x = 4 := by linarith [h₀]
    rw [htx] at h₁
    norm_num at h₁
  have h := h₁
  field_simp [ha, hb] at h
  nlinarith [h₀]
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma63 x y h₀ h₁
#print axioms DtrLemma63
end S2Run_F1335_ron2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_ron2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron2_6_4_lemma
theorem DtrLemma64 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma64 x y h₀ h₁
#print axioms DtrLemma64
end S2Run_F1335_ron2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_ron2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron2_6_4_full
theorem DtrGoal {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan (x + y) = 20 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by linarith
    simp [hx, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx : Real.tan x = 4 := by linarith
    simp [hy, hx] at h₁
    norm_num at h₁
  have hp : Real.tan x * Real.tan y = 4 / 5 := by
    have hh := h₁
    field_simp [hx, hy] at hh
    rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
    linarith
  have hcx : Real.cos x ≠ 0 := by
    intro hc
    apply hx
    rw [Real.tan_eq_sin_div_cos, hc, div_zero]
  have hcy : Real.cos y ≠ 0 := by
    intro hc
    apply hy
    rw [Real.tan_eq_sin_div_cos, hc, div_zero]
  rw [Real.cos_ne_zero_iff] at hcx hcy
  rw [Real.tan_add, h₀, hp]
  · norm_num
  · exact Or.inl ⟨hcx, hcy⟩
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan (x + y) = 20) := @DtrGoal x y h₀ h₁
#print axioms DtrGoal
end S2Run_F1335_ron2_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron2_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_ron2_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron3_4_2_lemma
theorem DtrLemma21 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hz
    have hh := h₁
    change 1 / Real.tan x + 1 / Real.tan y = 5 at hh
    rw [hz] at hh
    have hy4 : Real.tan y = 4 := by linarith [h₀]
    rw [hy4] at hh
    norm_num at hh
  have hy : Real.tan y ≠ 0 := by
    intro hz
    have hh := h₁
    change 1 / Real.tan x + 1 / Real.tan y = 5 at hh
    rw [hz] at hh
    have hx4 : Real.tan x = 4 := by linarith [h₀]
    rw [hx4] at hh
    norm_num at hh
  have hh := h₁
  field_simp [hx, hy] at hh
  nlinarith [h₀]
theorem DtrLemma42 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  exact (@DtrLemma21 x y h₀ h₁)
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma42 x y h₀ h₁
#print axioms DtrLemma42
end S2Run_F1335_ron3_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron3_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F1335_ron3_4_2_lemma.DtrLemma21".toName]
  logInfo ("S2PASS/F1335_ron3_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron3_4_3_lemma
theorem DtrLemma43 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by simpa [hx] using h₀
    have hrec : (1 : ℝ) / Real.tan y = 5 := by simpa [hx] using h₁
    rw [hy] at hrec
    norm_num at hrec
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx' : Real.tan x = 4 := by simpa [hy] using h₀
    have hrec : (1 : ℝ) / Real.tan x = 5 := by simpa [hy] using h₁
    rw [hx'] at hrec
    norm_num at hrec
  have hrec : Real.tan x + Real.tan y = 5 * (Real.tan x * Real.tan y) := by
    field_simp [hx, hy] at h₁
    nlinarith [h₁]
  nlinarith [h₀]
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma43 x y h₀ h₁
#print axioms DtrLemma43
end S2Run_F1335_ron3_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron3_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_ron3_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron3_5_3_lemma
theorem DtrLemma43 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by simpa [hx] using h₀
    have hrec : (1 : ℝ) / Real.tan y = 5 := by simpa [hx] using h₁
    rw [hy] at hrec
    norm_num at hrec
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx' : Real.tan x = 4 := by simpa [hy] using h₀
    have hrec : (1 : ℝ) / Real.tan x = 5 := by simpa [hy] using h₁
    rw [hx'] at hrec
    norm_num at hrec
  have hrec : Real.tan x + Real.tan y = 5 * (Real.tan x * Real.tan y) := by
    field_simp [hx, hy] at h₁
    nlinarith [h₁]
  nlinarith [h₀]
theorem DtrLemma53 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  exact (@DtrLemma43 x y h₀ h₁)
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma53 x y h₀ h₁
#print axioms DtrLemma53
end S2Run_F1335_ron3_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron3_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F1335_ron3_5_3_lemma.DtrLemma43".toName]
  logInfo ("S2PASS/F1335_ron3_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron3_5_4_lemma
theorem DtrLemma54 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro h
    have hy : Real.tan y = 4 := by linarith
    simp [h, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro h
    have hx : Real.tan x = 4 := by linarith
    simp [h, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma54 x y h₀ h₁
#print axioms DtrLemma54
end S2Run_F1335_ron3_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron3_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_ron3_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron3_6_3_lemma
theorem DtrLemma43 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hx
    have hy : Real.tan y = 4 := by simpa [hx] using h₀
    have hrec : (1 : ℝ) / Real.tan y = 5 := by simpa [hx] using h₁
    rw [hy] at hrec
    norm_num at hrec
  have hy : Real.tan y ≠ 0 := by
    intro hy
    have hx' : Real.tan x = 4 := by simpa [hy] using h₀
    have hrec : (1 : ℝ) / Real.tan x = 5 := by simpa [hy] using h₁
    rw [hx'] at hrec
    norm_num at hrec
  have hrec : Real.tan x + Real.tan y = 5 * (Real.tan x * Real.tan y) := by
    field_simp [hx, hy] at h₁
    nlinarith [h₁]
  nlinarith [h₀]
theorem DtrLemma63 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  exact (@DtrLemma43 x y h₀ h₁)
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma63 x y h₀ h₁
#print axioms DtrLemma63
end S2Run_F1335_ron3_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron3_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F1335_ron3_6_3_lemma.DtrLemma43".toName]
  logInfo ("S2PASS/F1335_ron3_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron3_6_4_lemma
theorem DtrLemma64 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro h
    have hy : Real.tan y = 4 := by linarith
    simp [h, hy] at h₁
    norm_num at h₁
  have hy : Real.tan y ≠ 0 := by
    intro h
    have hx : Real.tan x = 4 := by linarith
    simp [h, hx] at h₁
    norm_num at h₁
  have hh := h₁
  field_simp [hx, hy] at hh
  rw [add_comm (Real.tan y) (Real.tan x), h₀] at hh
  linarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma64 x y h₀ h₁
#print axioms DtrLemma64
end S2Run_F1335_ron3_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron3_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_ron3_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_ron4_6_2_lemma
theorem DtrLemma21 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have hx : Real.tan x ≠ 0 := by
    intro hz
    have hh := h₁
    change 1 / Real.tan x + 1 / Real.tan y = 5 at hh
    rw [hz] at hh
    have hy4 : Real.tan y = 4 := by linarith [h₀]
    rw [hy4] at hh
    norm_num at hh
  have hy : Real.tan y ≠ 0 := by
    intro hz
    have hh := h₁
    change 1 / Real.tan x + 1 / Real.tan y = 5 at hh
    rw [hz] at hh
    have hx4 : Real.tan x = 4 := by linarith [h₀]
    rw [hx4] at hh
    norm_num at hh
  have hh := h₁
  field_simp [hx, hy] at hh
  nlinarith [h₀]
theorem DtrLemma62 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  exact (@DtrLemma21 x y h₀ h₁)
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma62 x y h₀ h₁
#print axioms DtrLemma62
end S2Run_F1335_ron4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_ron4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F1335_ron4_6_2_lemma.DtrLemma21".toName]
  logInfo ("S2PASS/F1335_ron4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_roff4_4_1_lemma
theorem DtrLemma41 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hz
    have hb : Real.tan y = 4 := by linarith
    norm_num [hz, hb] at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hz
    have ha' : Real.tan x = 4 := by linarith
    norm_num [hz, ha'] at h₁
  have hs : Real.tan x + Real.tan y = 5 * (Real.tan x * Real.tan y) := by
    field_simp [ha, hb] at h₁
    nlinarith
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma41 x y h₀ h₁
#print axioms DtrLemma41
end S2Run_F1335_roff4_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_roff4_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_roff4_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_roff4_5_1_lemma
theorem DtrLemma51 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hz
    have hb : Real.tan y = 4 := by linarith
    norm_num [hz, hb] at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hz
    have ha' : Real.tan x = 4 := by linarith
    norm_num [hz, ha'] at h₁
  have hs : Real.tan x + Real.tan y = 5 * (Real.tan x * Real.tan y) := by
    field_simp [ha, hb] at h₁
    nlinarith
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma51 x y h₀ h₁
#print axioms DtrLemma51
end S2Run_F1335_roff4_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_roff4_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_roff4_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_roff4_5_1_full
theorem DtrGoal {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan (x + y) = 20 := by
  have ha : Real.tan x ≠ 0 := by
    intro hz
    have hb : Real.tan y = 4 := by linarith
    norm_num [hz, hb] at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hz
    have ha' : Real.tan x = 4 := by linarith
    norm_num [hz, ha'] at h₁
  have hs : Real.tan x + Real.tan y = 5 * (Real.tan x * Real.tan y) := by
    field_simp [ha, hb] at h₁
    nlinarith
  have hp : Real.tan x * Real.tan y = 4 / 5 := by nlinarith
  have hcx : Real.cos x ≠ 0 := by
    intro h
    apply ha
    rw [Real.tan_eq_sin_div_cos, h, div_zero]
  have hcy : Real.cos y ≠ 0 := by
    intro h
    apply hb
    rw [Real.tan_eq_sin_div_cos, h, div_zero]
  rw [Real.tan_add, h₀, hp]
  norm_num
  left
  constructor
  · intro k hk
    apply hcx
    rw [hk]
    exact Real.cos_eq_zero_iff.mpr ⟨k, rfl⟩
  · intro k hk
    apply hcy
    rw [hk]
    exact Real.cos_eq_zero_iff.mpr ⟨k, rfl⟩
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan (x + y) = 20) := @DtrGoal x y h₀ h₁
#print axioms DtrGoal
end S2Run_F1335_roff4_5_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_roff4_5_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_roff4_5_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_roff4_6_1_lemma
theorem DtrLemma61 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
  have ha : Real.tan x ≠ 0 := by
    intro hz
    have hb : Real.tan y = 4 := by linarith
    norm_num [hz, hb] at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hz
    have ha' : Real.tan x = 4 := by linarith
    norm_num [hz, ha'] at h₁
  have hs : Real.tan x + Real.tan y = 5 * (Real.tan x * Real.tan y) := by
    field_simp [ha, hb] at h₁
    nlinarith
  nlinarith
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma61 x y h₀ h₁
#print axioms DtrLemma61
end S2Run_F1335_roff4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_roff4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_roff4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_roff4_6_1_full
theorem DtrGoal {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan (x + y) = 20 := by
  have ha : Real.tan x ≠ 0 := by
    intro hz
    have hb : Real.tan y = 4 := by linarith
    norm_num [hz, hb] at h₁
  have hb : Real.tan y ≠ 0 := by
    intro hz
    have ha' : Real.tan x = 4 := by linarith
    norm_num [hz, ha'] at h₁
  have hs : Real.tan x + Real.tan y = 5 * (Real.tan x * Real.tan y) := by
    field_simp [ha, hb] at h₁
    nlinarith
  have hp : Real.tan x * Real.tan y = 4 / 5 := by nlinarith
  have hcx : Real.cos x ≠ 0 := by
    intro h
    apply ha
    rw [Real.tan_eq_sin_div_cos, h, div_zero]
  have hcy : Real.cos y ≠ 0 := by
    intro h
    apply hb
    rw [Real.tan_eq_sin_div_cos, h, div_zero]
  rw [Real.tan_add, h₀, hp]
  norm_num
  left
  constructor
  · intro k hk
    apply hcx
    rw [hk]
    exact Real.cos_eq_zero_iff.mpr ⟨k, rfl⟩
  · intro k hk
    apply hcy
    rw [hk]
    exact Real.cos_eq_zero_iff.mpr ⟨k, rfl⟩
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan (x + y) = 20) := @DtrGoal x y h₀ h₁
#print axioms DtrGoal
end S2Run_F1335_roff4_6_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_roff4_6_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_roff4_6_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off0_4_1_lemma
theorem DtrLemma41  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x - y), sq_nonneg (x * y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma41 
#print axioms DtrLemma41
end S2Run_M073_off0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_off0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off0_4_3_full
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · rintro v ⟨x, y, rfl⟩
    nlinarith [sq_nonneg (x * y - 1), sq_nonneg (x + y), sq_nonneg (x * y + 1), sq_nonneg (x - y)]
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_off0_4_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off0_4_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_off0_4_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off0_4_4_lemma
theorem DtrLemma44  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma44 
#print axioms DtrLemma44
end S2Run_M073_off0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_off0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off0_5_3_lemma
theorem DtrLemma53  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y - 1), sq_nonneg (x + y), sq_nonneg (x * y + 1), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma53 
#print axioms DtrLemma53
end S2Run_M073_off0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_off0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off0_5_3_full
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · rintro v ⟨x, y, rfl⟩
    nlinarith [sq_nonneg (x * y - 1), sq_nonneg (x + y), sq_nonneg (x * y + 1), sq_nonneg (x - y)]
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_off0_5_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off0_5_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_off0_5_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off0_5_4_lemma
theorem DtrLemma54  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y - 2), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma54 
#print axioms DtrLemma54
end S2Run_M073_off0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_off0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off0_6_1_lemma
theorem DtrLemma61  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma61 
#print axioms DtrLemma61
end S2Run_M073_off0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_off0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off0_6_2_lemma
theorem DtrLemma12  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrLemma62  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma12)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma62 
#print axioms DtrLemma62
end S2Run_M073_off0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_off0_6_2_lemma.DtrLemma12".toName]
  logInfo ("S2PASS/M073_off0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off0_6_3_lemma
theorem DtrLemma63  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y - 1), sq_nonneg (x + y), sq_nonneg (x * y + 1), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma63 
#print axioms DtrLemma63
end S2Run_M073_off0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_off0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off0_6_3_full
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · rintro v ⟨x, y, rfl⟩
    nlinarith [sq_nonneg (x * y - 1), sq_nonneg (x + y), sq_nonneg (x * y + 1), sq_nonneg (x - y)]
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_off0_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off0_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_off0_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off0_6_4_lemma
theorem DtrLemma44  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrLemma64  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma44)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma64 
#print axioms DtrLemma64
end S2Run_M073_off0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_off0_6_4_lemma.DtrLemma44".toName]
  logInfo ("S2PASS/M073_off0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off0_6_4_full
theorem DtrLemma44  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · intro v hv
    rcases hv with ⟨x, y, rfl⟩
    exact (@DtrLemma44) x y
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_off0_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off0_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_off0_6_4_full.DtrLemma44".toName]
  logInfo ("S2PASS/M073_off0_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on4_4_1_lemma
theorem DtrLemma41  : (1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1 := by
  norm_num
example  : ((1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1) := @DtrLemma41 
#print axioms DtrLemma41
end S2Run_M073_on4_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on4_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on4_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on4_4_4_lemma
theorem DtrLemma44  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma44 
#print axioms DtrLemma44
end S2Run_M073_on4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on4_5_1_lemma
theorem DtrLemma51  : (1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1 := by
  norm_num
example  : ((1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1) := @DtrLemma51 
#print axioms DtrLemma51
end S2Run_M073_on4_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on4_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on4_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on4_5_3_lemma
theorem DtrLemma53  : (1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1 := by
  norm_num
example  : ((1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1) := @DtrLemma53 
#print axioms DtrLemma53
end S2Run_M073_on4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on4_6_1_lemma
theorem DtrLemma61  : (1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1 := by
  norm_num
example  : ((1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1) := @DtrLemma61 
#print axioms DtrLemma61
end S2Run_M073_on4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on4_6_2_lemma
theorem DtrLemma22  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrLemma62  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma22)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma62 
#print axioms DtrLemma62
end S2Run_M073_on4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_on4_6_2_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/M073_on4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on4_6_3_lemma
theorem DtrLemma22  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrLemma63  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma22)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma63 
#print axioms DtrLemma63
end S2Run_M073_on4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on4_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_on4_6_3_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/M073_on4_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on4_6_4_lemma
theorem DtrLemma64  : (1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1 := by
  norm_num
example  : ((1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1) := @DtrLemma64 
#print axioms DtrLemma64
end S2Run_M073_on4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off2_4_4_lemma
theorem DtrLemma44  : ∀ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = (x * y) ^ 2 + x ^ 2 + y ^ 2 + 1 := by
  intro x y
  ring
example  : (∀ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = (x * y) ^ 2 + x ^ 2 + y ^ 2 + 1) := @DtrLemma44 
#print axioms DtrLemma44
end S2Run_M073_off2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_off2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off2_5_1_lemma
theorem DtrLemma51  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y - 1), sq_nonneg (x + y), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma51 
#print axioms DtrLemma51
end S2Run_M073_off2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_off2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off2_5_1_full
theorem DtrLemma22  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · intro v hv
    rcases hv with ⟨x, y, h⟩
    rw [← h]
    exact (@DtrLemma22) x y
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_off2_5_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off2_5_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_off2_5_1_full.DtrLemma22".toName]
  logInfo ("S2PASS/M073_off2_5_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off2_5_3_lemma
theorem DtrLemma53  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma53 
#print axioms DtrLemma53
end S2Run_M073_off2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_off2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off2_5_3_full
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · rintro v ⟨x, y, rfl⟩
    nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_off2_5_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off2_5_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_off2_5_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off2_5_4_lemma
theorem DtrLemma22  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrLemma54  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma22)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma54 
#print axioms DtrLemma54
end S2Run_M073_off2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_off2_5_4_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/M073_off2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off2_6_2_lemma
theorem DtrLemma62  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y - 1), sq_nonneg (x + y), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma62 
#print axioms DtrLemma62
end S2Run_M073_off2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_off2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off2_6_3_lemma
theorem DtrLemma63  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma63 
#print axioms DtrLemma63
end S2Run_M073_off2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_off2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off2_6_3_full
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · rintro v ⟨x, y, rfl⟩
    nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_off2_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off2_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_off2_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off2_6_4_lemma
theorem DtrLemma22  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrLemma64  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma22)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma64 
#print axioms DtrLemma64
end S2Run_M073_off2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_off2_6_4_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/M073_off2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on3_4_1_full
theorem DtrLemma22  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · refine ⟨0, 0, ?_⟩
    norm_num
  · rintro v ⟨x, y, rfl⟩
    exact (@DtrLemma22) x y
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_on3_4_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on3_4_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_on3_4_1_full.DtrLemma22".toName]
  logInfo ("S2PASS/M073_on3_4_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on3_4_2_lemma
theorem DtrLemma42  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y - 1), sq_nonneg (x + y), sq_nonneg (x * y + 1), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma42 
#print axioms DtrLemma42
end S2Run_M073_on3_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on3_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on3_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on3_4_4_lemma
theorem DtrLemma44  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma44 
#print axioms DtrLemma44
end S2Run_M073_on3_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on3_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on3_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on3_5_2_lemma
theorem DtrLemma52  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma52 
#print axioms DtrLemma52
end S2Run_M073_on3_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on3_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on3_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on3_5_2_full
theorem DtrLemma12  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · rintro v ⟨x, y, rfl⟩
    exact (@DtrLemma12) x y
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_on3_5_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on3_5_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_on3_5_2_full.DtrLemma12".toName]
  logInfo ("S2PASS/M073_on3_5_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on3_5_4_lemma
theorem DtrLemma54  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma54 
#print axioms DtrLemma54
end S2Run_M073_on3_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on3_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on3_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on3_5_4_full
theorem DtrLemma44  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · intro v hv
    rcases hv with ⟨x, y, rfl⟩
    exact (@DtrLemma44) x y
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_on3_5_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on3_5_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_on3_5_4_full.DtrLemma44".toName]
  logInfo ("S2PASS/M073_on3_5_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on3_6_1_lemma
theorem DtrLemma22  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrLemma61  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma22)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma61 
#print axioms DtrLemma61
end S2Run_M073_on3_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on3_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_on3_6_1_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/M073_on3_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on3_6_1_full
theorem DtrLemma22  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · rintro v ⟨x, y, rfl⟩
    exact (@DtrLemma22) x y
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_on3_6_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on3_6_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_on3_6_1_full.DtrLemma22".toName]
  logInfo ("S2PASS/M073_on3_6_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on3_6_2_lemma
theorem DtrLemma62  : ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = 1 := by
  exact ⟨0, 0, by norm_num⟩
example  : (∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = 1) := @DtrLemma62 
#print axioms DtrLemma62
end S2Run_M073_on3_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on3_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on3_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on3_6_2_full
theorem DtrLemma12  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · rintro v ⟨x, y, rfl⟩
    exact (@DtrLemma12) x y
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_on3_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on3_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_on3_6_2_full.DtrLemma12".toName]
  logInfo ("S2PASS/M073_on3_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on3_6_3_lemma
theorem DtrLemma63  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y - 1), sq_nonneg (x + y), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma63 
#print axioms DtrLemma63
end S2Run_M073_on3_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on3_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on3_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on3_6_3_full
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · intro v hv
    rcases hv with ⟨x, y, rfl⟩
    nlinarith [sq_nonneg (x * y - 1), sq_nonneg (x + y), sq_nonneg (x - y)]
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_on3_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on3_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on3_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on3_6_4_lemma
theorem DtrLemma44  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
theorem DtrLemma64  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma44)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma64 
#print axioms DtrLemma64
end S2Run_M073_on3_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on3_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_on3_6_4_lemma.DtrLemma44".toName]
  logInfo ("S2PASS/M073_on3_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on3_6_4_full
theorem DtrLemma44  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · intro v hv
    rcases hv with ⟨x, y, rfl⟩
    exact (@DtrLemma44) x y
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_on3_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on3_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_on3_6_4_full.DtrLemma44".toName]
  logInfo ("S2PASS/M073_on3_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on2_4_1_lemma
theorem DtrLemma41  : ∀ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = (x * y + 1) ^ 2 + (x - y) ^ 2 := by
  intro x y
  ring
example  : (∀ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = (x * y + 1) ^ 2 + (x - y) ^ 2) := @DtrLemma41 
#print axioms DtrLemma41
end S2Run_M073_on2_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on2_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on2_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on2_4_3_lemma
theorem DtrLemma43  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y - 1), sq_nonneg (x + y), sq_nonneg (x * y + 1), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma43 
#print axioms DtrLemma43
end S2Run_M073_on2_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on2_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on2_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on2_4_3_full
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · rintro v ⟨x, y, rfl⟩
    nlinarith [sq_nonneg (x * y - 1), sq_nonneg (x + y), sq_nonneg (x * y + 1), sq_nonneg (x - y)]
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_on2_4_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on2_4_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on2_4_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on2_5_1_lemma
theorem DtrLemma51  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma51 
#print axioms DtrLemma51
end S2Run_M073_on2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on2_5_1_full
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · rintro v ⟨x, y, rfl⟩
    nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_on2_5_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on2_5_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on2_5_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on2_5_2_lemma
theorem DtrLemma52  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  have h := sq_nonneg (x * y - 1)
  have h' := sq_nonneg (x + y)
  nlinarith [sq_nonneg (x * y + 1), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma52 
#print axioms DtrLemma52
end S2Run_M073_on2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on2_5_3_lemma
theorem DtrLemma53  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y - 1), sq_nonneg (x + y), sq_nonneg (x * y + 1), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma53 
#print axioms DtrLemma53
end S2Run_M073_on2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on2_5_3_full
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · rintro v ⟨x, y, rfl⟩
    nlinarith [sq_nonneg (x * y - 1), sq_nonneg (x + y), sq_nonneg (x * y + 1), sq_nonneg (x - y)]
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_on2_5_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on2_5_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on2_5_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on2_5_4_lemma
theorem DtrLemma22  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrLemma54  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma22)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma54 
#print axioms DtrLemma54
end S2Run_M073_on2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_on2_5_4_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/M073_on2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on2_6_1_lemma
theorem DtrLemma51  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrLemma61  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma51)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma61 
#print axioms DtrLemma61
end S2Run_M073_on2_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on2_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_on2_6_1_lemma.DtrLemma51".toName]
  logInfo ("S2PASS/M073_on2_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on2_6_2_lemma
theorem DtrLemma12  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrLemma62  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma12)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma62 
#print axioms DtrLemma62
end S2Run_M073_on2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_on2_6_2_lemma.DtrLemma12".toName]
  logInfo ("S2PASS/M073_on2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on2_6_2_full
theorem DtrLemma12  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · rintro v ⟨x, y, rfl⟩
    exact (@DtrLemma12) x y
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_on2_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on2_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_on2_6_2_full.DtrLemma12".toName]
  logInfo ("S2PASS/M073_on2_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on2_6_3_lemma
theorem DtrLemma63  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y - 1), sq_nonneg (x + y), sq_nonneg (x * y + 1), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma63 
#print axioms DtrLemma63
end S2Run_M073_on2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on2_6_4_lemma
theorem DtrLemma22  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrLemma54  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma22)
theorem DtrLemma64  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma54)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma64 
#print axioms DtrLemma64
end S2Run_M073_on2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_on2_6_4_lemma.DtrLemma22".toName,"S2Run_M073_on2_6_4_lemma.DtrLemma54".toName]
  logInfo ("S2PASS/M073_on2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on2_6_4_full
theorem DtrLemma22  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrLemma54  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma22)
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · rintro v ⟨x, y, rfl⟩
    exact (@DtrLemma54) x y
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_on2_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on2_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_on2_6_4_full.DtrLemma22".toName,"S2Run_M073_on2_6_4_full.DtrLemma54".toName]
  logInfo ("S2PASS/M073_on2_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off4_4_1_lemma
theorem DtrLemma41  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  have h : (x * y - 1) ^ 2 + (x + y) ^ 2 = (x * y + 1) ^ 2 + (x - y) ^ 2 := by ring
  rw [h]
  nlinarith [sq_nonneg (x * y + 1), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma41 
#print axioms DtrLemma41
end S2Run_M073_off4_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off4_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_off4_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off4_4_4_lemma
theorem DtrLemma44  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y - 1), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma44 
#print axioms DtrLemma44
end S2Run_M073_off4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_off4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off4_5_1_lemma
theorem DtrLemma51  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  have he : (x * y - 1) ^ 2 + (x + y) ^ 2 = (x * y + 1) ^ 2 + (x - y) ^ 2 := by ring
  rw [he]
  nlinarith [sq_nonneg (x * y + 1), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma51 
#print axioms DtrLemma51
end S2Run_M073_off4_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off4_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_off4_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off4_5_3_lemma
theorem DtrLemma53  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma53 
#print axioms DtrLemma53
end S2Run_M073_off4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_off4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off4_5_4_lemma
theorem DtrLemma54  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma54 
#print axioms DtrLemma54
end S2Run_M073_off4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_off4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off4_6_1_lemma
theorem DtrLemma41  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  have h : (x * y - 1) ^ 2 + (x + y) ^ 2 = (x * y + 1) ^ 2 + (x - y) ^ 2 := by ring
  rw [h]
  nlinarith [sq_nonneg (x * y + 1), sq_nonneg (x - y)]
theorem DtrLemma61  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma41)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma61 
#print axioms DtrLemma61
end S2Run_M073_off4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_off4_6_1_lemma.DtrLemma41".toName]
  logInfo ("S2PASS/M073_off4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off4_6_4_lemma
theorem DtrLemma64  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma64 
#print axioms DtrLemma64
end S2Run_M073_off4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_off4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_off4_6_4_full
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · refine ⟨0, 0, ?_⟩
    norm_num
  · intro v hv
    rcases hv with ⟨x, y, rfl⟩
    nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_off4_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_off4_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_off4_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on1_4_1_lemma
theorem DtrLemma41  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y + 1), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma41 
#print axioms DtrLemma41
end S2Run_M073_on1_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on1_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on1_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on1_4_2_lemma
theorem DtrLemma42  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y - 2), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma42 
#print axioms DtrLemma42
end S2Run_M073_on1_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on1_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on1_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on1_4_4_lemma
theorem DtrLemma44  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma44 
#print axioms DtrLemma44
end S2Run_M073_on1_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on1_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on1_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on1_5_1_lemma
theorem DtrLemma51  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y - 2), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma51 
#print axioms DtrLemma51
end S2Run_M073_on1_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on1_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on1_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on1_5_2_lemma
theorem DtrLemma52  : ∀ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = 1 + (x * y) ^ 2 + x ^ 2 + y ^ 2 := by
  intro x y
  ring
example  : (∀ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = 1 + (x * y) ^ 2 + x ^ 2 + y ^ 2) := @DtrLemma52 
#print axioms DtrLemma52
end S2Run_M073_on1_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on1_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on1_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on1_5_3_lemma
theorem DtrLemma53  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma53 
#print axioms DtrLemma53
end S2Run_M073_on1_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on1_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on1_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on1_5_3_full
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  refine ⟨?_, ?_⟩
  · exact ⟨0, 0, by norm_num⟩
  · rintro v ⟨x, y, rfl⟩
    nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_on1_5_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on1_5_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on1_5_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on1_5_4_lemma
theorem DtrLemma44  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
theorem DtrLemma54  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma44)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma54 
#print axioms DtrLemma54
end S2Run_M073_on1_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on1_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_on1_5_4_lemma.DtrLemma44".toName]
  logInfo ("S2PASS/M073_on1_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on1_6_1_lemma
theorem DtrLemma61  : ∀ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = 1 + (x * y) ^ 2 + x ^ 2 + y ^ 2 := by
  intro x y
  ring
example  : (∀ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = 1 + (x * y) ^ 2 + x ^ 2 + y ^ 2) := @DtrLemma61 
#print axioms DtrLemma61
end S2Run_M073_on1_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on1_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on1_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on1_6_2_lemma
theorem DtrLemma62  : ∀ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = 1 + (x * y) ^ 2 + x ^ 2 + y ^ 2 := by
  intro x y
  ring
example  : (∀ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = 1 + (x * y) ^ 2 + x ^ 2 + y ^ 2) := @DtrLemma62 
#print axioms DtrLemma62
end S2Run_M073_on1_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on1_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on1_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on1_6_3_lemma
theorem DtrLemma63  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma63 
#print axioms DtrLemma63
end S2Run_M073_on1_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on1_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on1_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on1_6_4_lemma
theorem DtrLemma44  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
theorem DtrLemma64  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma44)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma64 
#print axioms DtrLemma64
end S2Run_M073_on1_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on1_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_on1_6_4_lemma.DtrLemma44".toName]
  logInfo ("S2PASS/M073_on1_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on0_4_1_lemma
theorem DtrLemma41  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma41 
#print axioms DtrLemma41
end S2Run_M073_on0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on0_4_2_lemma
theorem DtrLemma42  : (1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1 := by
  norm_num
example  : ((1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1) := @DtrLemma42 
#print axioms DtrLemma42
end S2Run_M073_on0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on0_4_3_lemma
theorem DtrLemma43  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y - 1), sq_nonneg (x + y), sq_nonneg (x * y + 1), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma43 
#print axioms DtrLemma43
end S2Run_M073_on0_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on0_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on0_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on0_4_3_full
theorem DtrLemma13  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  have h := sq_nonneg ((x + y) ^ 2 - (x - y) ^ 2)
  have hs := add_nonneg (sq_nonneg (x + y)) (sq_nonneg (x - y))
  nlinarith
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · rintro v ⟨x, y, rfl⟩
    exact (@DtrLemma13) x y
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_on0_4_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on0_4_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_on0_4_3_full.DtrLemma13".toName]
  logInfo ("S2PASS/M073_on0_4_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on0_4_4_lemma
theorem DtrLemma44  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma44 
#print axioms DtrLemma44
end S2Run_M073_on0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on0_5_1_lemma
theorem DtrLemma51  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y - 1), sq_nonneg (x + y), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma51 
#print axioms DtrLemma51
end S2Run_M073_on0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on0_5_2_full
theorem DtrLemma12  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · rintro v ⟨x, y, rfl⟩
    exact (@DtrLemma12) x y
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_on0_5_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on0_5_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_on0_5_2_full.DtrLemma12".toName]
  logInfo ("S2PASS/M073_on0_5_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on0_5_4_lemma
theorem DtrLemma54  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y - 1), sq_nonneg (x + y), sq_nonneg (x * y + 1), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma54 
#print axioms DtrLemma54
end S2Run_M073_on0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on0_6_1_lemma
theorem DtrLemma61  : (1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1 := by
  norm_num
example  : ((1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1) := @DtrLemma61 
#print axioms DtrLemma61
end S2Run_M073_on0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_on0_6_4_lemma
theorem DtrLemma64  : (1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1 := by
  norm_num
example  : ((1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1) := @DtrLemma64 
#print axioms DtrLemma64
end S2Run_M073_on0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_on0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_on0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron2_4_1_lemma
theorem DtrLemma41  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma41 
#print axioms DtrLemma41
end S2Run_M073_ron2_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron2_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron2_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron2_4_3_full
theorem DtrLemma13  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  have h := sq_nonneg ((x + y) ^ 2 - (x - y) ^ 2)
  have hs := add_nonneg (sq_nonneg (x + y)) (sq_nonneg (x - y))
  nlinarith
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · rintro v ⟨x, y, rfl⟩
    exact (@DtrLemma13) x y
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_ron2_4_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron2_4_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_ron2_4_3_full.DtrLemma13".toName]
  logInfo ("S2PASS/M073_ron2_4_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron2_4_4_lemma
theorem DtrLemma44  : (1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1 := by
  norm_num
example  : ((1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1) := @DtrLemma44 
#print axioms DtrLemma44
end S2Run_M073_ron2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron2_5_1_lemma
theorem DtrLemma51  : (1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1 := by
  norm_num
example  : ((1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1) := @DtrLemma51 
#print axioms DtrLemma51
end S2Run_M073_ron2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron2_5_4_lemma
theorem DtrLemma54  : (1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1 := by
  norm_num
example  : ((1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1) := @DtrLemma54 
#print axioms DtrLemma54
end S2Run_M073_ron2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron2_6_1_lemma
theorem DtrLemma61  : (1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1 := by
  norm_num
example  : ((1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1) := @DtrLemma61 
#print axioms DtrLemma61
end S2Run_M073_ron2_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron2_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron2_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron2_6_2_full
theorem DtrLemma12  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · rintro v ⟨x, y, rfl⟩
    exact (@DtrLemma12) x y
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_ron2_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron2_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_ron2_6_2_full.DtrLemma12".toName]
  logInfo ("S2PASS/M073_ron2_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron2_6_3_lemma
theorem DtrLemma22  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrLemma63  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma22)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma63 
#print axioms DtrLemma63
end S2Run_M073_ron2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_ron2_6_3_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/M073_ron2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron2_6_3_full
theorem DtrLemma22  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · rintro v ⟨x, y, rfl⟩
    exact (@DtrLemma22) x y
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_ron2_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron2_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_ron2_6_3_full.DtrLemma22".toName]
  logInfo ("S2PASS/M073_ron2_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron2_6_4_lemma
theorem DtrLemma64  : (1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1 := by
  norm_num
example  : ((1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1) := @DtrLemma64 
#print axioms DtrLemma64
end S2Run_M073_ron2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron0_4_1_lemma
theorem DtrLemma41  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma41 
#print axioms DtrLemma41
end S2Run_M073_ron0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron0_4_3_full
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · rintro v ⟨x, y, rfl⟩
    nlinarith [sq_nonneg (x * y - 1), sq_nonneg (x + y), sq_nonneg (x * y), sq_nonneg (x - y)]
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_ron0_4_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron0_4_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron0_4_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron0_4_4_lemma
theorem DtrLemma44  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x - y), sq_nonneg (x * y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma44 
#print axioms DtrLemma44
end S2Run_M073_ron0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron0_5_1_lemma
theorem DtrLemma51  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y - 2), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma51 
#print axioms DtrLemma51
end S2Run_M073_ron0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron0_5_3_full
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · rintro v ⟨x, y, rfl⟩
    nlinarith [sq_nonneg (x * y - 1), sq_nonneg (x + y), sq_nonneg (x * y), sq_nonneg (x - y)]
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_ron0_5_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron0_5_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron0_5_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron0_5_4_lemma
theorem DtrLemma54  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y - 1), sq_nonneg (x + y), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma54 
#print axioms DtrLemma54
end S2Run_M073_ron0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron0_6_1_lemma
theorem DtrLemma41  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
theorem DtrLemma61  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma41)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma61 
#print axioms DtrLemma61
end S2Run_M073_ron0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_ron0_6_1_lemma.DtrLemma41".toName]
  logInfo ("S2PASS/M073_ron0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron0_6_2_lemma
theorem DtrLemma12  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrLemma62  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma12)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma62 
#print axioms DtrLemma62
end S2Run_M073_ron0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_ron0_6_2_lemma.DtrLemma12".toName]
  logInfo ("S2PASS/M073_ron0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron0_6_3_lemma
theorem DtrLemma13  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  have h := sq_nonneg ((x + y) ^ 2 - (x - y) ^ 2)
  have hs := add_nonneg (sq_nonneg (x + y)) (sq_nonneg (x - y))
  nlinarith
theorem DtrLemma63  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma13)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma63 
#print axioms DtrLemma63
end S2Run_M073_ron0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_ron0_6_3_lemma.DtrLemma13".toName]
  logInfo ("S2PASS/M073_ron0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron0_6_4_lemma
theorem DtrLemma44  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x - y), sq_nonneg (x * y)]
theorem DtrLemma64  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma44)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma64 
#print axioms DtrLemma64
end S2Run_M073_ron0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_ron0_6_4_lemma.DtrLemma44".toName]
  logInfo ("S2PASS/M073_ron0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff4_4_1_lemma
theorem DtrLemma41  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma41 
#print axioms DtrLemma41
end S2Run_M073_roff4_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff4_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_roff4_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff4_4_1_full
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · refine ⟨0, 0, ?_⟩
    norm_num
  · intro v hv
    rcases hv with ⟨x, y, h⟩
    rw [← h]
    nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_roff4_4_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff4_4_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_roff4_4_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff4_4_2_lemma
theorem DtrLemma42  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma42 
#print axioms DtrLemma42
end S2Run_M073_roff4_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff4_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_roff4_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff4_4_4_lemma
theorem DtrLemma44  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma44 
#print axioms DtrLemma44
end S2Run_M073_roff4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_roff4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff4_5_1_lemma
theorem DtrLemma51  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma51 
#print axioms DtrLemma51
end S2Run_M073_roff4_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff4_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_roff4_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff4_5_1_full
theorem DtrLemma41  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · refine ⟨0, 0, ?_⟩
    norm_num
  · intro v hv
    rcases hv with ⟨x, y, h⟩
    rw [← h]
    exact (@DtrLemma41) x y
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_roff4_5_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff4_5_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_roff4_5_1_full.DtrLemma41".toName]
  logInfo ("S2PASS/M073_roff4_5_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff4_5_3_lemma
theorem DtrLemma53  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma53 
#print axioms DtrLemma53
end S2Run_M073_roff4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_roff4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff4_6_1_lemma
theorem DtrLemma41  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
theorem DtrLemma61  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma41)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma61 
#print axioms DtrLemma61
end S2Run_M073_roff4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_roff4_6_1_lemma.DtrLemma41".toName]
  logInfo ("S2PASS/M073_roff4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff4_6_1_full
theorem DtrLemma41  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · refine ⟨0, 0, ?_⟩
    norm_num
  · intro v hv
    rcases hv with ⟨x, y, h⟩
    rw [← h]
    exact (@DtrLemma41) x y
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_roff4_6_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff4_6_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_roff4_6_1_full.DtrLemma41".toName]
  logInfo ("S2PASS/M073_roff4_6_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff4_6_2_lemma
theorem DtrLemma62  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma62 
#print axioms DtrLemma62
end S2Run_M073_roff4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_roff4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff4_6_4_lemma
theorem DtrLemma44  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrLemma64  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma44)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma64 
#print axioms DtrLemma64
end S2Run_M073_roff4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_roff4_6_4_lemma.DtrLemma44".toName]
  logInfo ("S2PASS/M073_roff4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron1_4_2_lemma
theorem DtrLemma42  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y - 2), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma42 
#print axioms DtrLemma42
end S2Run_M073_ron1_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron1_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron1_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron1_4_3_lemma
theorem DtrLemma43  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y - 1), sq_nonneg (x + y), sq_nonneg (x * y + 1), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma43 
#print axioms DtrLemma43
end S2Run_M073_ron1_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron1_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron1_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron1_4_4_lemma
theorem DtrLemma44  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma44 
#print axioms DtrLemma44
end S2Run_M073_ron1_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron1_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron1_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron1_5_1_lemma
theorem DtrLemma51  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y - 2), sq_nonneg (x - y), sq_nonneg (x * y), sq_nonneg (x + y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma51 
#print axioms DtrLemma51
end S2Run_M073_ron1_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron1_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron1_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron1_5_1_full
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · intro v hv
    rcases hv with ⟨x, y, h⟩
    rw [← h]
    nlinarith [sq_nonneg (x * y - 2), sq_nonneg (x - y), sq_nonneg (x * y), sq_nonneg (x + y)]
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_ron1_5_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron1_5_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron1_5_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron1_5_2_lemma
theorem DtrLemma52  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y - 2), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma52 
#print axioms DtrLemma52
end S2Run_M073_ron1_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron1_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron1_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron1_5_3_lemma
theorem DtrLemma53  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y - 1), sq_nonneg (x + y), sq_nonneg (x * y + 1), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma53 
#print axioms DtrLemma53
end S2Run_M073_ron1_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron1_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron1_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron1_5_3_full
theorem DtrLemma13  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  have h := sq_nonneg ((x + y) ^ 2 - (x - y) ^ 2)
  have hs := add_nonneg (sq_nonneg (x + y)) (sq_nonneg (x - y))
  nlinarith
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · rintro v ⟨x, y, rfl⟩
    exact (@DtrLemma13) x y
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_ron1_5_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron1_5_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_ron1_5_3_full.DtrLemma13".toName]
  logInfo ("S2PASS/M073_ron1_5_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron1_6_2_lemma
theorem DtrLemma12  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrLemma62  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma12)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma62 
#print axioms DtrLemma62
end S2Run_M073_ron1_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron1_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_ron1_6_2_lemma.DtrLemma12".toName]
  logInfo ("S2PASS/M073_ron1_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron1_6_3_lemma
theorem DtrLemma63  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y - 1), sq_nonneg (x + y), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma63 
#print axioms DtrLemma63
end S2Run_M073_ron1_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron1_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron1_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron1_6_4_full
theorem DtrLemma44  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · intro v hv
    rcases hv with ⟨x, y, hxy⟩
    subst v
    exact (@DtrLemma44) x y
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_ron1_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron1_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_ron1_6_4_full.DtrLemma44".toName]
  logInfo ("S2PASS/M073_ron1_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron4_4_1_lemma
theorem DtrLemma41  : (1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1 := by
  norm_num
example  : ((1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1) := @DtrLemma41 
#print axioms DtrLemma41
end S2Run_M073_ron4_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron4_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron4_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron4_4_2_lemma
theorem DtrLemma42  : (1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1 := by
  norm_num
example  : ((1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1) := @DtrLemma42 
#print axioms DtrLemma42
end S2Run_M073_ron4_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron4_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron4_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron4_4_4_lemma
theorem DtrLemma44  : ∀ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = (x * y) ^ 2 + x ^ 2 + y ^ 2 + 1 := by
  intro x y
  ring
example  : (∀ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = (x * y) ^ 2 + x ^ 2 + y ^ 2 + 1) := @DtrLemma44 
#print axioms DtrLemma44
end S2Run_M073_ron4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron4_5_1_lemma
theorem DtrLemma51  : ∀ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = (x * y) ^ 2 + x ^ 2 + y ^ 2 + 1 := by
  intro x y
  ring
example  : (∀ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = (x * y) ^ 2 + x ^ 2 + y ^ 2 + 1) := @DtrLemma51 
#print axioms DtrLemma51
end S2Run_M073_ron4_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron4_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron4_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron4_5_2_lemma
theorem DtrLemma52  : (1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1 := by
  norm_num
example  : ((1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1) := @DtrLemma52 
#print axioms DtrLemma52
end S2Run_M073_ron4_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron4_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron4_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron4_5_3_lemma
theorem DtrLemma53  : (1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1 := by
  norm_num
example  : ((1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1) := @DtrLemma53 
#print axioms DtrLemma53
end S2Run_M073_ron4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron4_5_4_lemma
theorem DtrLemma54  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  have h := sq_nonneg (x * y)
  have hx := sq_nonneg x
  have hy := sq_nonneg y
  nlinarith
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma54 
#print axioms DtrLemma54
end S2Run_M073_ron4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron4_6_1_lemma
theorem DtrLemma22  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrLemma61  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma22)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma61 
#print axioms DtrLemma61
end S2Run_M073_ron4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_ron4_6_1_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/M073_ron4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron4_6_2_lemma
theorem DtrLemma22  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrLemma62  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma22)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma62 
#print axioms DtrLemma62
end S2Run_M073_ron4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_ron4_6_2_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/M073_ron4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron4_6_3_lemma
theorem DtrLemma63  : (1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1 := by
  norm_num
example  : ((1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1) := @DtrLemma63 
#print axioms DtrLemma63
end S2Run_M073_ron4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron4_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron4_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron4_6_4_lemma
theorem DtrLemma54  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  have h := sq_nonneg (x * y)
  have hx := sq_nonneg x
  have hy := sq_nonneg y
  nlinarith
theorem DtrLemma64  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma54)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma64 
#print axioms DtrLemma64
end S2Run_M073_ron4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_ron4_6_4_lemma.DtrLemma54".toName]
  logInfo ("S2PASS/M073_ron4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff2_4_1_lemma
theorem DtrLemma41  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma41 
#print axioms DtrLemma41
end S2Run_M073_roff2_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff2_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_roff2_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff2_4_1_full
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · rintro v ⟨x, y, rfl⟩
    nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_roff2_4_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff2_4_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_roff2_4_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff2_4_4_lemma
theorem DtrLemma44  : ∀ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = 1 + x ^ 2 * y ^ 2 + x ^ 2 + y ^ 2 := by
  intro x y
  ring
example  : (∀ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = 1 + x ^ 2 * y ^ 2 + x ^ 2 + y ^ 2) := @DtrLemma44 
#print axioms DtrLemma44
end S2Run_M073_roff2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_roff2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff2_5_1_lemma
theorem DtrLemma51  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma51 
#print axioms DtrLemma51
end S2Run_M073_roff2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_roff2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff2_5_1_full
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · rintro v ⟨x, y, rfl⟩
    nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_roff2_5_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff2_5_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_roff2_5_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff2_5_3_lemma
theorem DtrLemma53  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y + 1), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma53 
#print axioms DtrLemma53
end S2Run_M073_roff2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_roff2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff2_5_3_full
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · rintro v ⟨x, y, rfl⟩
    nlinarith [sq_nonneg (x * y + 1), sq_nonneg (x - y)]
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_roff2_5_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff2_5_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_roff2_5_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff2_6_1_lemma
theorem DtrLemma61  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma61 
#print axioms DtrLemma61
end S2Run_M073_roff2_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff2_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_roff2_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff2_6_1_full
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · rintro v ⟨x, y, rfl⟩
    nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_roff2_6_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff2_6_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_roff2_6_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff2_6_2_lemma
theorem DtrLemma12  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrLemma62  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma12)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma62 
#print axioms DtrLemma62
end S2Run_M073_roff2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_roff2_6_2_lemma.DtrLemma12".toName]
  logInfo ("S2PASS/M073_roff2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff2_6_3_lemma
theorem DtrLemma13  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  have h := sq_nonneg ((x + y) ^ 2 - (x - y) ^ 2)
  have hs := add_nonneg (sq_nonneg (x + y)) (sq_nonneg (x - y))
  nlinarith
theorem DtrLemma63  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma13)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma63 
#print axioms DtrLemma63
end S2Run_M073_roff2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_roff2_6_3_lemma.DtrLemma13".toName]
  logInfo ("S2PASS/M073_roff2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff2_6_3_full
theorem DtrLemma13  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  have h := sq_nonneg ((x + y) ^ 2 - (x - y) ^ 2)
  have hs := add_nonneg (sq_nonneg (x + y)) (sq_nonneg (x - y))
  nlinarith
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · rintro v ⟨x, y, rfl⟩
    exact (@DtrLemma13) x y
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_roff2_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff2_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_roff2_6_3_full.DtrLemma13".toName]
  logInfo ("S2PASS/M073_roff2_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff2_6_4_lemma
theorem DtrLemma22  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrLemma64  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  exact (@DtrLemma22) x y
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma64 
#print axioms DtrLemma64
end S2Run_M073_roff2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_roff2_6_4_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/M073_roff2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff0_4_2_lemma
theorem DtrLemma42  : (1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1 := by
  norm_num
example  : ((1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1) := @DtrLemma42 
#print axioms DtrLemma42
end S2Run_M073_roff0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_roff0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff0_4_3_full
theorem DtrLemma13  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  have h := sq_nonneg ((x + y) ^ 2 - (x - y) ^ 2)
  have hs := add_nonneg (sq_nonneg (x + y)) (sq_nonneg (x - y))
  nlinarith
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · rintro v ⟨x, y, rfl⟩
    exact (@DtrLemma13) x y
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_roff0_4_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff0_4_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_roff0_4_3_full.DtrLemma13".toName]
  logInfo ("S2PASS/M073_roff0_4_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff0_4_4_lemma
theorem DtrLemma44  : (1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1 := by
  norm_num
example  : ((1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1) := @DtrLemma44 
#print axioms DtrLemma44
end S2Run_M073_roff0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_roff0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff0_5_1_lemma
theorem DtrLemma51  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y - 2), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma51 
#print axioms DtrLemma51
end S2Run_M073_roff0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_roff0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff0_5_2_lemma
theorem DtrLemma52  : (1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1 := by
  norm_num
example  : ((1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1) := @DtrLemma52 
#print axioms DtrLemma52
end S2Run_M073_roff0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_roff0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff0_5_4_lemma
theorem DtrLemma54  : (1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1 := by
  norm_num
example  : ((1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1) := @DtrLemma54 
#print axioms DtrLemma54
end S2Run_M073_roff0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_roff0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff0_6_1_lemma
theorem DtrLemma51  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y - 2), sq_nonneg (x - y)]
theorem DtrLemma61  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma51)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma61 
#print axioms DtrLemma61
end S2Run_M073_roff0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_roff0_6_1_lemma.DtrLemma51".toName]
  logInfo ("S2PASS/M073_roff0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff0_6_2_lemma
theorem DtrLemma62  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y - 2), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma62 
#print axioms DtrLemma62
end S2Run_M073_roff0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_roff0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff0_6_3_lemma
theorem DtrLemma63  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma63 
#print axioms DtrLemma63
end S2Run_M073_roff0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_roff0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff0_6_3_full
theorem DtrLemma13  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  have h := sq_nonneg ((x + y) ^ 2 - (x - y) ^ 2)
  have hs := add_nonneg (sq_nonneg (x + y)) (sq_nonneg (x - y))
  nlinarith
theorem DtrGoal  : IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1) := by
  constructor
  · exact ⟨0, 0, by norm_num⟩
  · rintro v ⟨x, y, rfl⟩
    exact (@DtrLemma13) x y
example  : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M073_roff0_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff0_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_roff0_6_3_full.DtrLemma13".toName]
  logInfo ("S2PASS/M073_roff0_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_roff0_6_4_lemma
theorem DtrLemma64  : (1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1 := by
  norm_num
example  : ((1 * 0 - 1) ^ 2 + (1 + 0) ^ 2 = 1) := @DtrLemma64 
#print axioms DtrLemma64
end S2Run_M073_roff0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_roff0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_roff0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron3_4_1_lemma
theorem DtrLemma41  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x - y), sq_nonneg (x * y + 1)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma41 
#print axioms DtrLemma41
end S2Run_M073_ron3_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron3_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron3_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron3_4_2_lemma
theorem DtrLemma42  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y - 2), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma42 
#print axioms DtrLemma42
end S2Run_M073_ron3_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron3_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron3_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron3_4_4_lemma
theorem DtrLemma44  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma44 
#print axioms DtrLemma44
end S2Run_M073_ron3_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron3_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron3_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron3_5_1_lemma
theorem DtrLemma51  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x - y), sq_nonneg (x * y + 1)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma51 
#print axioms DtrLemma51
end S2Run_M073_ron3_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron3_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron3_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron3_5_2_lemma
theorem DtrLemma52  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x - y), sq_nonneg (x * y + 1)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma52 
#print axioms DtrLemma52
end S2Run_M073_ron3_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron3_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron3_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron3_5_3_lemma
theorem DtrLemma53  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x - y), sq_nonneg (x * y + 1)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma53 
#print axioms DtrLemma53
end S2Run_M073_ron3_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron3_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron3_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron3_5_4_lemma
theorem DtrLemma54  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y), sq_nonneg x, sq_nonneg y]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma54 
#print axioms DtrLemma54
end S2Run_M073_ron3_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron3_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron3_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron3_6_2_lemma
theorem DtrLemma62  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg (x * y - 1), sq_nonneg (x + y), sq_nonneg (x * y + 1), sq_nonneg (x - y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma62 
#print axioms DtrLemma62
end S2Run_M073_ron3_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron3_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_ron3_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_ron3_6_3_lemma
theorem DtrLemma22  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrLemma63  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma22)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma63 
#print axioms DtrLemma63
end S2Run_M073_ron3_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_ron3_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_ron3_6_3_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/M073_ron3_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_off0_4_2_lemma
theorem DtrLemma42 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : Nat.Coprime (a / Nat.gcd a c) (c / Nat.gcd a c) := by
  have hg : 0 < Nat.gcd a c := by
    rw [Nat.gcd_comm]
    exact Nat.gcd_pos_of_pos_right c h₀
  exact Nat.coprime_div_gcd_div_gcd hg
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (Nat.Coprime (a / Nat.gcd a c) (c / Nat.gcd a c)) := @DtrLemma42 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma42
end S2Run_F0141_off0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_off0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_off0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_off0_5_1_lemma
theorem DtrLemma51 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ x z g y : ℕ, (x + z) * (g + y) = g * x + z * y + g * z + x * y := by
  intro x z g y
  ring
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ x z g y : ℕ, (x + z) * (g + y) = g * x + z * y + g * z + x * y) := @DtrLemma51 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma51
end S2Run_F0141_off0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_off0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_off0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_off0_6_1_lemma
theorem DtrLemma31 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < g + z ∧ 1 < x + y := by
  intro x y z g hx hy hz hg
  constructor <;> omega
theorem DtrLemma61 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < (x + z) * (g + y) := by
  intro x y z g hx hy hz hg
  have h₁ := (@DtrLemma31 a b c d h₀ h₁ h₂ h₃ h₄) x y z g hx hy hz hg
  have h₂ : 1 < x + z := by omega
  have h₃ : 1 < g + y := by omega
  nlinarith
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < (x + z) * (g + y)) := @DtrLemma61 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma61
end S2Run_F0141_off0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_off0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0141_off0_6_1_lemma.DtrLemma31".toName]
  logInfo ("S2PASS/F0141_off0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_on3_4_1_lemma
theorem DtrLemma41 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < g + z ∧ 1 < x + y := by
  intro x y z g hx hy hz hg
  constructor <;> omega
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < g + z ∧ 1 < x + y) := @DtrLemma41 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma41
end S2Run_F0141_on3_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_on3_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_on3_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_on3_4_3_lemma
theorem DtrLemma43 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ g x y k : ℕ, 0 < g → 0 < x → 0 < y → 0 < k → 1 < g + k ∧ 1 < x + y := by
  intro g x y k hg hx hy hk
  omega
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ g x y k : ℕ, 0 < g → 0 < x → 0 < y → 0 < k → 1 < g + k ∧ 1 < x + y) := @DtrLemma43 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma43
end S2Run_F0141_on3_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_on3_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_on3_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_on3_5_3_lemma
theorem DtrLemma53 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ g x y k : ℕ, 0 < g → 0 < x → 0 < y → 0 < k → 1 < g + k ∧ 1 < x + y := by
  intro g x y k hg hx hy hk
  omega
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ g x y k : ℕ, 0 < g → 0 < x → 0 < y → 0 < k → 1 < g + k ∧ 1 < x + y) := @DtrLemma53 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma53
end S2Run_F0141_on3_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_on3_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_on3_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_on3_5_4_lemma
theorem DtrLemma54 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ g x y k : ℕ, 0 < g → 0 < x → 0 < y → 0 < k → 1 < g + k ∧ 1 < x + y := by
  intro g x y k hg hx hy hk
  constructor <;> omega
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ g x y k : ℕ, 0 < g → 0 < x → 0 < y → 0 < k → 1 < g + k ∧ 1 < x + y) := @DtrLemma54 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma54
end S2Run_F0141_on3_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_on3_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_on3_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_on3_6_1_lemma
theorem DtrLemma61 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ g x y z : ℕ, 0 < g → 0 < x → 0 < y → 0 < z → 1 < g + y ∧ 1 < x + z := by
  intro g x y z hg hx hy hz
  omega
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ g x y z : ℕ, 0 < g → 0 < x → 0 < y → 0 < z → 1 < g + y ∧ 1 < x + z) := @DtrLemma61 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma61
end S2Run_F0141_on3_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_on3_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_on3_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_on3_6_2_lemma
theorem DtrLemma53 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ g x y k : ℕ, 0 < g → 0 < x → 0 < y → 0 < k → 1 < g + k ∧ 1 < x + y := by
  intro g x y k hg hx hy hk
  omega
theorem DtrLemma62 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ g x y k : ℕ, 0 < g → 0 < x → 0 < y → 0 < k → 1 < g + k ∧ 1 < x + y := by
  exact (@DtrLemma53 a b c d h₀ h₁ h₂ h₃ h₄)
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ g x y k : ℕ, 0 < g → 0 < x → 0 < y → 0 < k → 1 < g + k ∧ 1 < x + y) := @DtrLemma62 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma62
end S2Run_F0141_on3_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_on3_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0141_on3_6_2_lemma.DtrLemma53".toName]
  logInfo ("S2PASS/F0141_on3_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_on3_6_4_lemma
theorem DtrLemma64 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ g x y k : ℕ, 0 < g → 0 < x → 0 < y → 0 < k → 1 < g + k ∧ 1 < x + y := by
  intro g x y k hg hx hy hk
  constructor <;> omega
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ g x y k : ℕ, 0 < g → 0 < x → 0 < y → 0 < k → 1 < g + k ∧ 1 < x + y) := @DtrLemma64 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma64
end S2Run_F0141_on3_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_on3_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_on3_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
