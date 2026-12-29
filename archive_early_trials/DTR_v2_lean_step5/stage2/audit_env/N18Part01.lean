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
