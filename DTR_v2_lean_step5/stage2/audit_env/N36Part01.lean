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

namespace S2Run_F4581_off2_5_1_lemma
theorem DtrLemma51 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ((a : ℤ) - 1) * a * (a + 1) - ((a : ℤ) ^ 2 + k) * ((a : ℤ) - 1) = ((a : ℤ) - 1) * (a - k) := by
  ring
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (((a : ℤ) - 1) * a * (a + 1) - ((a : ℤ) ^ 2 + k) * ((a : ℤ) - 1) = ((a : ℤ) - 1) * (a - k)) := @DtrLemma51 a k h₀ h₁ h₂
#print axioms DtrLemma51
end S2Run_F4581_off2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_off2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_off2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_off2_6_2_lemma
theorem DtrLemma62 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a ^ 2 + k ∣ (a - 1) * a * (a + 1)) → a ^ 2 + k ∣ a * (k + 1) := by
  intro h
  have ha : a - 1 + 1 = a := Nat.sub_add_cancel h₀
  have he : a * (a ^ 2 + k) = (a - 1) * a * (a + 1) + a * (k + 1) := by
    nlinarith [ha]
  have hs : a ^ 2 + k ∣ a * (a ^ 2 + k) := dvd_mul_left (a ^ 2 + k) a
  have hd := Nat.dvd_sub hs h
  have he' : a * (a ^ 2 + k) - (a - 1) * a * (a + 1) = a * (k + 1) := by
    rw [he, Nat.add_sub_cancel_left]
  rwa [he'] at hd
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ((a ^ 2 + k ∣ (a - 1) * a * (a + 1)) → a ^ 2 + k ∣ a * (k + 1)) := @DtrLemma62 a k h₀ h₁ h₂
#print axioms DtrLemma62
end S2Run_F4581_off2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_off2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_off2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_off2_6_2_full
theorem DtrGoal (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : a ≤ k := by
  have hdiv : a ^ 2 + k ∣ a * (k + 1) := by
    have ha : a - 1 + 1 = a := Nat.sub_add_cancel h₀
    have he : a * (a ^ 2 + k) = (a - 1) * a * (a + 1) + a * (k + 1) := by
      nlinarith [ha]
    have hs : a ^ 2 + k ∣ a * (a ^ 2 + k) := dvd_mul_left (a ^ 2 + k) a
    have hd := Nat.dvd_sub hs h₂
    have he' : a * (a ^ 2 + k) - (a - 1) * a * (a + 1) = a * (k + 1) := by
      rw [he, Nat.add_sub_cancel_left]
    rwa [he'] at hd
  by_contra hn
  have hk : k < a := by omega
  have hp : 0 < (a - 1) * (a - k) := Nat.mul_pos (by omega) (by omega)
  have hlt : a * (k + 1) < a ^ 2 + k := by nlinarith [hp]
  have hpos : 0 < a * (k + 1) := Nat.mul_pos h₀ (by omega)
  have hge := Nat.le_of_dvd hpos hdiv
  omega
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a ≤ k) := @DtrGoal a k h₀ h₁ h₂
#print axioms DtrGoal
end S2Run_F4581_off2_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_off2_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_off2_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_off2_6_3_lemma
theorem DtrLemma63 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : a ^ 2 + k > 0 := by
  positivity
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a ^ 2 + k > 0) := @DtrLemma63 a k h₀ h₁ h₂
#print axioms DtrLemma63
end S2Run_F4581_off2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_off2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_off2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on0_4_3_lemma
theorem DtrLemma43 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k) := by
  nlinarith [Nat.sub_add_cancel h₀]
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ((a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k)) := @DtrLemma43 a k h₀ h₁ h₂
#print axioms DtrLemma43
end S2Run_F4581_on0_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on0_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_on0_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on0_5_1_lemma
theorem DtrLemma43 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k) := by
  nlinarith [Nat.sub_add_cancel h₀]
theorem DtrLemma51 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k) := by
  exact (@DtrLemma43 a k h₀ h₁ h₂)
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ((a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k)) := @DtrLemma51 a k h₀ h₁ h₂
#print axioms DtrLemma51
end S2Run_F4581_on0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4581_on0_5_1_lemma.DtrLemma43".toName]
  logInfo ("S2PASS/F4581_on0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on0_6_1_lemma
theorem DtrLemma43 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k) := by
  nlinarith [Nat.sub_add_cancel h₀]
theorem DtrLemma51 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k) := by
  exact (@DtrLemma43 a k h₀ h₁ h₂)
theorem DtrLemma61 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k) := by
  exact (@DtrLemma51 a k h₀ h₁ h₂)
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ((a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k)) := @DtrLemma61 a k h₀ h₁ h₂
#print axioms DtrLemma61
end S2Run_F4581_on0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4581_on0_6_1_lemma.DtrLemma43".toName,"S2Run_F4581_on0_6_1_lemma.DtrLemma51".toName]
  logInfo ("S2PASS/F4581_on0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on0_6_3_full
theorem DtrGoal (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : a ≤ k := by
  by_cases ha : a = 1
  · subst a
    omega
  have ha' : 1 < a := by omega
  by_contra hn
  have hk : k < a := by omega
  have hd : 0 < a ^ 2 + k := by positivity
  have hsum : (a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k) := by
    nlinarith [Nat.sub_add_cancel h₀]
  have hdiv : a ^ 2 + k ∣ a * (k + 1) := by
    have ht := Nat.dvd_sub (dvd_mul_right (a ^ 2 + k) a) h₂
    rw [Nat.mul_comm (a ^ 2 + k) a, ← hsum] at ht
    simpa only [Nat.add_sub_cancel_left] using ht
  have hle := Nat.le_of_dvd (by positivity) hdiv
  have hpos : 0 < (a - 1) * (a - k) := mul_pos (by omega) (by omega)
  nlinarith
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a ≤ k) := @DtrGoal a k h₀ h₁ h₂
#print axioms DtrGoal
end S2Run_F4581_on0_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on0_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_on0_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_off0_6_2_lemma
theorem DtrLemma62 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : a ^ 2 + k ∣ a * (k + 1) := by
  have ha : a - 1 + 1 = a := by omega
  have he : a * (a ^ 2 + k) = (a - 1) * a * (a + 1) + a * (k + 1) := by
    nlinarith [ha]
  have hs : a ^ 2 + k ∣ a * (a ^ 2 + k) := ⟨a, by rw [Nat.mul_comm]⟩
  have hd := Nat.dvd_sub hs h₂
  simpa [he, Nat.add_sub_cancel_left] using hd
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a ^ 2 + k ∣ a * (k + 1)) := @DtrLemma62 a k h₀ h₁ h₂
#print axioms DtrLemma62
end S2Run_F4581_off0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_off0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_off0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_off0_6_2_full
theorem DtrGoal (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : a ≤ k := by
  have hdiv : a ^ 2 + k ∣ a * (k + 1) := by
    have ha : a - 1 + 1 = a := by omega
    have he : a * (a ^ 2 + k) = (a - 1) * a * (a + 1) + a * (k + 1) := by
      nlinarith [ha]
    have hs : a ^ 2 + k ∣ a * (a ^ 2 + k) := ⟨a, by rw [Nat.mul_comm]⟩
    have hd := Nat.dvd_sub hs h₂
    simpa [he, Nat.add_sub_cancel_left] using hd
  by_contra hn
  have hk : k < a := by omega
  have hp : 0 < (a - 1) * (a - k) := Nat.mul_pos (by omega) (by omega)
  have hlt : a * (k + 1) < a ^ 2 + k := by nlinarith [hp]
  have hpos : 0 < a * (k + 1) := Nat.mul_pos h₀ (by omega)
  have hge := Nat.le_of_dvd hpos hdiv
  omega
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a ≤ k) := @DtrGoal a k h₀ h₁ h₂
#print axioms DtrGoal
end S2Run_F4581_off0_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_off0_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_off0_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on2_4_2_lemma
theorem DtrLemma42 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a ^ 2 + k ∣ a * (k + 1)) → a ≤ k := by
  intro hdiv
  by_contra hn
  have hk : k < a := by omega
  have hp : 0 < (a - 1) * (a - k) := Nat.mul_pos (by omega) (by omega)
  have hlt : a * (k + 1) < a ^ 2 + k := by nlinarith [hp]
  have hpos : 0 < a * (k + 1) := Nat.mul_pos h₀ (by omega)
  have hge := Nat.le_of_dvd hpos hdiv
  omega
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ((a ^ 2 + k ∣ a * (k + 1)) → a ≤ k) := @DtrLemma42 a k h₀ h₁ h₂
#print axioms DtrLemma42
end S2Run_F4581_on2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_on2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on2_4_3_lemma
theorem DtrLemma43 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k) := by
  have h : a - 1 + 1 = a := by omega
  nlinarith
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ((a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k)) := @DtrLemma43 a k h₀ h₁ h₂
#print axioms DtrLemma43
end S2Run_F4581_on2_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on2_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_on2_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on2_5_2_lemma
theorem DtrLemma52 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a ^ 2 + k ∣ a * (k + 1)) → a ≤ k := by
  intro hdiv
  by_contra hn
  have hk : k < a := by omega
  have hp : 0 < (a - 1) * (a - k) := Nat.mul_pos (by omega) (by omega)
  have hlt : a * (k + 1) < a ^ 2 + k := by nlinarith [hp]
  have hpos : 0 < a * (k + 1) := Nat.mul_pos h₀ (by omega)
  have hge := Nat.le_of_dvd hpos hdiv
  omega
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ((a ^ 2 + k ∣ a * (k + 1)) → a ≤ k) := @DtrLemma52 a k h₀ h₁ h₂
#print axioms DtrLemma52
end S2Run_F4581_on2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_on2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on2_5_2_full
theorem DtrGoal (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : a ≤ k := by
  have hdiv : a ^ 2 + k ∣ a * (k + 1) := by
    have ha : a - 1 + 1 = a := by omega
    have he : a * (a ^ 2 + k) = (a - 1) * a * (a + 1) + a * (k + 1) := by
      nlinarith [ha]
    have hs : a ^ 2 + k ∣ a * (a ^ 2 + k) := by
      simpa [Nat.mul_comm] using dvd_mul_right (a ^ 2 + k) a
    obtain ⟨b, hb⟩ := h₂
    obtain ⟨c, hc⟩ := hs
    have hbc : b ≤ c := by
      rw [he] at hc
      nlinarith
    refine ⟨c - b, ?_⟩
    rw [he] at hc
    nlinarith [Nat.sub_add_cancel hbc]
  by_contra hn
  have hk : k < a := by omega
  have hp : 0 < (a - 1) * (a - k) := Nat.mul_pos (by omega) (by omega)
  have hlt : a * (k + 1) < a ^ 2 + k := by nlinarith [hp]
  have hpos : 0 < a * (k + 1) := Nat.mul_pos h₀ (by omega)
  have hge := Nat.le_of_dvd hpos hdiv
  omega
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a ≤ k) := @DtrGoal a k h₀ h₁ h₂
#print axioms DtrGoal
end S2Run_F4581_on2_5_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on2_5_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_on2_5_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on2_5_3_lemma
theorem DtrLemma53 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : a = 1 → 1 ≤ k := by
  omega
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a = 1 → 1 ≤ k) := @DtrLemma53 a k h₀ h₁ h₂
#print axioms DtrLemma53
end S2Run_F4581_on2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_on2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on2_6_2_lemma
theorem DtrLemma42 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a ^ 2 + k ∣ a * (k + 1)) → a ≤ k := by
  intro hdiv
  by_contra hn
  have hk : k < a := by omega
  have hp : 0 < (a - 1) * (a - k) := Nat.mul_pos (by omega) (by omega)
  have hlt : a * (k + 1) < a ^ 2 + k := by nlinarith [hp]
  have hpos : 0 < a * (k + 1) := Nat.mul_pos h₀ (by omega)
  have hge := Nat.le_of_dvd hpos hdiv
  omega
theorem DtrLemma62 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a ^ 2 + k ∣ a * (k + 1)) → a ≤ k := by
  exact (@DtrLemma42 a k h₀ h₁ h₂)
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ((a ^ 2 + k ∣ a * (k + 1)) → a ≤ k) := @DtrLemma62 a k h₀ h₁ h₂
#print axioms DtrLemma62
end S2Run_F4581_on2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4581_on2_6_2_lemma.DtrLemma42".toName]
  logInfo ("S2PASS/F4581_on2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on2_6_2_full
theorem DtrLemma42 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a ^ 2 + k ∣ a * (k + 1)) → a ≤ k := by
  intro hdiv
  by_contra hn
  have hk : k < a := by omega
  have hp : 0 < (a - 1) * (a - k) := Nat.mul_pos (by omega) (by omega)
  have hlt : a * (k + 1) < a ^ 2 + k := by nlinarith [hp]
  have hpos : 0 < a * (k + 1) := Nat.mul_pos h₀ (by omega)
  have hge := Nat.le_of_dvd hpos hdiv
  omega
theorem DtrGoal (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : a ≤ k := by
  apply (@DtrLemma42 a k h₀ h₁ h₂)
  have ha : a - 1 + 1 = a := by omega
  have he : a * (a ^ 2 + k) = (a - 1) * a * (a + 1) + a * (k + 1) := by
    nlinarith [ha]
  have hs : a ^ 2 + k ∣ a * (a ^ 2 + k) := by
    simpa [Nat.mul_comm] using dvd_mul_right (a ^ 2 + k) a
  obtain ⟨b, hb⟩ := h₂
  obtain ⟨c, hc⟩ := hs
  have hbc : b ≤ c := by
    rw [he] at hc
    nlinarith
  refine ⟨c - b, ?_⟩
  rw [he] at hc
  nlinarith [Nat.sub_add_cancel hbc]
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a ≤ k) := @DtrGoal a k h₀ h₁ h₂
#print axioms DtrGoal
end S2Run_F4581_on2_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on2_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4581_on2_6_2_full.DtrLemma42".toName]
  logInfo ("S2PASS/F4581_on2_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on2_6_4_lemma
theorem DtrLemma52 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a ^ 2 + k ∣ a * (k + 1)) → a ≤ k := by
  intro hdiv
  by_contra hn
  have hk : k < a := by omega
  have hp : 0 < (a - 1) * (a - k) := Nat.mul_pos (by omega) (by omega)
  have hlt : a * (k + 1) < a ^ 2 + k := by nlinarith [hp]
  have hpos : 0 < a * (k + 1) := Nat.mul_pos h₀ (by omega)
  have hge := Nat.le_of_dvd hpos hdiv
  omega
theorem DtrLemma64 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a ^ 2 + k ∣ a * (k + 1)) → a ≤ k := by
  exact (@DtrLemma52 a k h₀ h₁ h₂)
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ((a ^ 2 + k ∣ a * (k + 1)) → a ≤ k) := @DtrLemma64 a k h₀ h₁ h₂
#print axioms DtrLemma64
end S2Run_F4581_on2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4581_on2_6_4_lemma.DtrLemma52".toName]
  logInfo ("S2PASS/F4581_on2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_off4_4_2_lemma
theorem DtrLemma42 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a : ℤ) * ((a : ℤ) + 1) * ((a : ℤ) - 1) = (a : ℤ) ^ 3 - a := by
  ring
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ((a : ℤ) * ((a : ℤ) + 1) * ((a : ℤ) - 1) = (a : ℤ) ^ 3 - a) := @DtrLemma42 a k h₀ h₁ h₂
#print axioms DtrLemma42
end S2Run_F4581_off4_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_off4_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_off4_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_off4_5_4_lemma
theorem DtrLemma54 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k) := by
  cases a with
  | zero => omega
  | succ a =>
    simp only [Nat.succ_sub_one]
    ring
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ((a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k)) := @DtrLemma54 a k h₀ h₁ h₂
#print axioms DtrLemma54
end S2Run_F4581_off4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_off4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_off4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on1_4_2_lemma
theorem DtrLemma42 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a - 1 : ℕ) + 1 = a := by
  omega
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ((a - 1 : ℕ) + 1 = a) := @DtrLemma42 a k h₀ h₁ h₂
#print axioms DtrLemma42
end S2Run_F4581_on1_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on1_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_on1_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on1_4_3_lemma
theorem DtrLemma43 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k) := by
  have h : a - 1 + 1 = a := Nat.sub_add_cancel h₀
  nlinarith [congrArg (fun x : ℕ => x * a * (a + 1)) h]
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ((a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k)) := @DtrLemma43 a k h₀ h₁ h₂
#print axioms DtrLemma43
end S2Run_F4581_on1_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on1_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_on1_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on1_5_2_lemma
theorem DtrLemma52 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a - 1 : ℕ) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k) := by
  have ha : a - 1 + 1 = a := by omega
  nlinarith [ha]
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ((a - 1 : ℕ) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k)) := @DtrLemma52 a k h₀ h₁ h₂
#print axioms DtrLemma52
end S2Run_F4581_on1_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on1_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_on1_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on1_5_3_lemma
theorem DtrLemma53 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a - 1 : ℕ) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k) := by
  have h : a - 1 + 1 = a := Nat.sub_add_cancel (by assumption)
  nlinarith [congrArg (fun x : ℕ => x * a * (a + 1)) h]
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ((a - 1 : ℕ) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k)) := @DtrLemma53 a k h₀ h₁ h₂
#print axioms DtrLemma53
end S2Run_F4581_on1_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on1_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_on1_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on1_5_4_lemma
theorem DtrLemma43 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k) := by
  have h : a - 1 + 1 = a := Nat.sub_add_cancel h₀
  nlinarith [congrArg (fun x : ℕ => x * a * (a + 1)) h]
theorem DtrLemma54 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k) := by
  exact (@DtrLemma43 a k h₀ h₁ h₂)
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ((a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k)) := @DtrLemma54 a k h₀ h₁ h₂
#print axioms DtrLemma54
end S2Run_F4581_on1_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on1_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4581_on1_5_4_lemma.DtrLemma43".toName]
  logInfo ("S2PASS/F4581_on1_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on1_6_1_lemma
theorem DtrLemma61 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a - 1 : ℕ) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k) := by
  have hh : 1 ≤ a := h₀
  nlinarith [Nat.sub_add_cancel hh]
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ((a - 1 : ℕ) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k)) := @DtrLemma61 a k h₀ h₁ h₂
#print axioms DtrLemma61
end S2Run_F4581_on1_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on1_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_on1_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on1_6_2_lemma
theorem DtrLemma62 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a - 1 : ℕ) * a * (a + 1) + a * (k + 1) - (a - 1) * a * (a + 1) = a * (k + 1) := by
  omega
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ((a - 1 : ℕ) * a * (a + 1) + a * (k + 1) - (a - 1) * a * (a + 1) = a * (k + 1)) := @DtrLemma62 a k h₀ h₁ h₂
#print axioms DtrLemma62
end S2Run_F4581_on1_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on1_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_on1_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on1_6_2_full
theorem DtrGoal (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : a ≤ k := by
  by_contra hn
  have hk : k < a := by omega
  have ha : a - 1 + 1 = a := by omega
  have he : a * (a ^ 2 + k) = (a - 1) * a * (a + 1) + a * (k + 1) := by
    nlinarith [ha]
  have hs : a ^ 2 + k ∣ a * (a ^ 2 + k) := by
    simpa [Nat.mul_comm] using dvd_mul_right (a ^ 2 + k) a
  have hdiv : a ^ 2 + k ∣ a * (k + 1) := by
    have hd := Nat.dvd_sub hs h₂
    rw [he] at hd
    have hsub : (a - 1) * a * (a + 1) + a * (k + 1) - (a - 1) * a * (a + 1) = a * (k + 1) := by omega
    rwa [hsub] at hd
  have hp : 0 < (a - 1) * (a - k) := Nat.mul_pos (by omega) (by omega)
  have hlt : a * (k + 1) < a ^ 2 + k := by nlinarith [hp]
  have hpos : 0 < a * (k + 1) := Nat.mul_pos h₀ (by omega)
  have hge := Nat.le_of_dvd hpos hdiv
  omega
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a ≤ k) := @DtrGoal a k h₀ h₁ h₂
#print axioms DtrGoal
end S2Run_F4581_on1_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on1_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_on1_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on1_6_3_lemma
theorem DtrLemma63 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a - 1) * a * (a + 1) + a * (k + 1) - (a - 1) * a * (a + 1) = a * (k + 1) := by
  rw [Nat.add_sub_cancel_left]
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ((a - 1) * a * (a + 1) + a * (k + 1) - (a - 1) * a * (a + 1) = a * (k + 1)) := @DtrLemma63 a k h₀ h₁ h₂
#print axioms DtrLemma63
end S2Run_F4581_on1_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on1_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_on1_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on1_6_3_full
theorem DtrGoal (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : a ≤ k := by
  by_cases ha : a = 1
  · subst a
    omega
  have ha' : 1 < a := by omega
  by_contra hn
  have hk : k < a := by omega
  have hd : 0 < a ^ 2 + k := by positivity
  have hsum : (a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k) := by
    have h : a - 1 + 1 = a := Nat.sub_add_cancel h₀
    nlinarith [congrArg (fun x : ℕ => x * a * (a + 1)) h]
  have hdiv : a ^ 2 + k ∣ a * (k + 1) := by
    have ht := Nat.dvd_sub (dvd_mul_right (a ^ 2 + k) a) h₂
    rw [mul_comm (a ^ 2 + k) a, ← hsum, Nat.add_sub_cancel_left] at ht
    exact ht
  have hle := Nat.le_of_dvd (by positivity) hdiv
  have hpos : 0 < (a - 1) * (a - k) := mul_pos (by omega) (by omega)
  nlinarith
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a ≤ k) := @DtrGoal a k h₀ h₁ h₂
#print axioms DtrGoal
end S2Run_F4581_on1_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on1_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_on1_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on1_6_4_lemma
theorem DtrLemma43 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k) := by
  have h : a - 1 + 1 = a := Nat.sub_add_cancel h₀
  nlinarith [congrArg (fun x : ℕ => x * a * (a + 1)) h]
theorem DtrLemma54 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k) := by
  exact (@DtrLemma43 a k h₀ h₁ h₂)
theorem DtrLemma64 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k) := by
  exact (@DtrLemma54 a k h₀ h₁ h₂)
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ((a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k)) := @DtrLemma64 a k h₀ h₁ h₂
#print axioms DtrLemma64
end S2Run_F4581_on1_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on1_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4581_on1_6_4_lemma.DtrLemma43".toName,"S2Run_F4581_on1_6_4_lemma.DtrLemma54".toName]
  logInfo ("S2PASS/F4581_on1_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on1_6_4_full
theorem DtrLemma43 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k) := by
  have h : a - 1 + 1 = a := Nat.sub_add_cancel h₀
  nlinarith [congrArg (fun x : ℕ => x * a * (a + 1)) h]
theorem DtrLemma54 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k) := by
  exact (@DtrLemma43 a k h₀ h₁ h₂)
theorem DtrGoal (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : a ≤ k := by
  have hd : a ^ 2 + k ∣ a * (a ^ 2 + k) := by
    simpa [Nat.mul_comm] using dvd_mul_right (a ^ 2 + k) a
  have hs := Nat.dvd_sub hd h₂
  have he : a * (a ^ 2 + k) - (a - 1) * a * (a + 1) = a * (k + 1) := by
    rw [← (@DtrLemma54 a k h₀ h₁ h₂)]
    omega
  rw [he] at hs
  by_contra ha
  have hak : k < a := Nat.lt_of_not_ge ha
  have hle := Nat.le_of_dvd (by positivity : 0 < a * (k + 1)) hs
  have hmul : a * (k + 1) ≤ a ^ 2 := by
    nlinarith [Nat.mul_le_mul_left a (show k + 1 ≤ a by omega)]
  have hsquare : a ^ 2 < a ^ 2 + k := Nat.lt_add_of_pos_right (by positivity)
  omega
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a ≤ k) := @DtrGoal a k h₀ h₁ h₂
#print axioms DtrGoal
end S2Run_F4581_on1_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on1_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4581_on1_6_4_full.DtrLemma43".toName,"S2Run_F4581_on1_6_4_full.DtrLemma54".toName]
  logInfo ("S2PASS/F4581_on1_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on3_4_3_lemma
theorem DtrLemma43 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ∀ a k : ℕ, 0 < a → 0 < k → k < a → a * (k + 1) < a ^ 2 + k := by
  intro a k ha hk hka
  have h₁ : k + 1 ≤ a := by omega
  calc
    a * (k + 1) ≤ a * a := Nat.mul_le_mul_left a h₁
    _ < a ^ 2 + k := by nlinarith
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (∀ a k : ℕ, 0 < a → 0 < k → k < a → a * (k + 1) < a ^ 2 + k) := @DtrLemma43 a k h₀ h₁ h₂
#print axioms DtrLemma43
end S2Run_F4581_on3_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on3_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_on3_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on3_5_3_lemma
theorem DtrLemma53 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ∀ a k : ℕ, 0 < a → 0 < k → k < a → a * (k + 1) < a ^ 2 + k := by
  intro a k ha hk hka
  have h : k + 1 ≤ a := by omega
  calc
    a * (k + 1) ≤ a * a := Nat.mul_le_mul_left a h
    _ < a ^ 2 + k := by nlinarith
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (∀ a k : ℕ, 0 < a → 0 < k → k < a → a * (k + 1) < a ^ 2 + k) := @DtrLemma53 a k h₀ h₁ h₂
#print axioms DtrLemma53
end S2Run_F4581_on3_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on3_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_on3_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on3_6_2_lemma
theorem DtrLemma53 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ∀ a k : ℕ, 0 < a → 0 < k → k < a → a * (k + 1) < a ^ 2 + k := by
  intro a k ha hk hka
  have h : k + 1 ≤ a := by omega
  calc
    a * (k + 1) ≤ a * a := Nat.mul_le_mul_left a h
    _ < a ^ 2 + k := by nlinarith
theorem DtrLemma62 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ∀ a k : ℕ, 0 < a → 0 < k → k < a → a * (k + 1) < a ^ 2 + k := by
  exact (@DtrLemma53 a k h₀ h₁ h₂)
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (∀ a k : ℕ, 0 < a → 0 < k → k < a → a * (k + 1) < a ^ 2 + k) := @DtrLemma62 a k h₀ h₁ h₂
#print axioms DtrLemma62
end S2Run_F4581_on3_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on3_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4581_on3_6_2_lemma.DtrLemma53".toName]
  logInfo ("S2PASS/F4581_on3_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on3_6_2_full
theorem DtrLemma53 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ∀ a k : ℕ, 0 < a → 0 < k → k < a → a * (k + 1) < a ^ 2 + k := by
  intro a k ha hk hka
  have h : k + 1 ≤ a := by omega
  calc
    a * (k + 1) ≤ a * a := Nat.mul_le_mul_left a h
    _ < a ^ 2 + k := by nlinarith
theorem DtrGoal (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : a ≤ k := by
  by_contra hn
  have hk : k < a := by omega
  have hdiv : a ^ 2 + k ∣ a * (k + 1) := by
    obtain ⟨q, hq⟩ := h₂
    have ha : a - 1 + 1 = a := by omega
    have he : a * (a ^ 2 + k) = (a - 1) * a * (a + 1) + a * (k + 1) := by
      nlinarith [ha]
    have hqa : q ≤ a := by
      have hh : (a ^ 2 + k) * q ≤ (a ^ 2 + k) * a := by
        nlinarith [hq, he]
      exact Nat.le_of_mul_le_mul_left hh (by omega)
    refine ⟨a - q, ?_⟩
    have hs : a - q + q = a := by omega
    nlinarith [hq, he, hs]
  have hlt : a * (k + 1) < a ^ 2 + k := (@DtrLemma53 a k h₀ h₁ h₂) a k h₀ h₁ hk
  have hpos : 0 < a * (k + 1) := Nat.mul_pos h₀ (by omega)
  have hge := Nat.le_of_dvd hpos hdiv
  omega
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a ≤ k) := @DtrGoal a k h₀ h₁ h₂
#print axioms DtrGoal
end S2Run_F4581_on3_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on3_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4581_on3_6_2_full.DtrLemma53".toName]
  logInfo ("S2PASS/F4581_on3_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on4_4_2_lemma
theorem DtrLemma42 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a : ℤ) - 1 + 1 = a := by
  have h : 1 ≤ a := by omega
  exact_mod_cast Nat.sub_add_cancel h
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ((a : ℤ) - 1 + 1 = a) := @DtrLemma42 a k h₀ h₁ h₂
#print axioms DtrLemma42
end S2Run_F4581_on4_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on4_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_on4_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on4_5_2_lemma
theorem DtrLemma52 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k) := by
  have hs : a - 1 + 1 = a := by omega
  nlinarith [hs]
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ((a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k)) := @DtrLemma52 a k h₀ h₁ h₂
#print axioms DtrLemma52
end S2Run_F4581_on4_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on4_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_on4_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on4_6_1_lemma
theorem DtrLemma61 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k) := by
  nlinarith [Nat.sub_add_cancel h₀]
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ((a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k)) := @DtrLemma61 a k h₀ h₁ h₂
#print axioms DtrLemma61
end S2Run_F4581_on4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_on4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_on4_6_2_lemma
theorem DtrLemma52 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k) := by
  have hs : a - 1 + 1 = a := by omega
  nlinarith [hs]
theorem DtrLemma62 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k) := by
  exact (@DtrLemma52 a k h₀ h₁ h₂)
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ((a - 1) * a * (a + 1) + a * (k + 1) = a * (a ^ 2 + k)) := @DtrLemma62 a k h₀ h₁ h₂
#print axioms DtrLemma62
end S2Run_F4581_on4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_on4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4581_on4_6_2_lemma.DtrLemma52".toName]
  logInfo ("S2PASS/F4581_on4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on3_4_1_lemma
theorem DtrLemma11 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y z : ℝ, 0 ≤ z → x + y + z ≤ 2 → 0 ≤ x → 0 ≤ y → x * y * (x + y) ≤ 2 := by
  intro x y z hz hsum hx hy
  have hs : 0 ≤ x + y := add_nonneg hx hy
  have hcube : (x + y) ^ 3 ≤ 8 := by
    have hp : 0 ≤ (2 - (x + y)) * ((x + y) ^ 2 + 2 * (x + y) + 4) :=
      mul_nonneg (by linarith) (by nlinarith [sq_nonneg (x + y)])
    nlinarith
  nlinarith [sq_nonneg (x - y)]
theorem DtrLemma41 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y z : ℝ, (0 ≤ x ∧ x ≤ 2) → (0 ≤ y ∧ y ≤ 2) → (0 ≤ z ∧ z ≤ 2) → y ≤ x → z ≤ y → (x - y) * (y - z) * (x - z) ≤ 2 := by
  intro x y z hx hy hz hxy hyz
  have h := (@DtrLemma11 a b c h₀ h₁ h₂) (x - y) (y - z) z hz.1 (by linarith) (by linarith) (by linarith)
  convert h using 1 <;> ring
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y z : ℝ, (0 ≤ x ∧ x ≤ 2) → (0 ≤ y ∧ y ≤ 2) → (0 ≤ z ∧ z ≤ 2) → y ≤ x → z ≤ y → (x - y) * (y - z) * (x - z) ≤ 2) := @DtrLemma41 a b c h₀ h₁ h₂
#print axioms DtrLemma41
end S2Run_F2351_on3_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on3_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_on3_4_1_lemma.DtrLemma11".toName]
  logInfo ("S2PASS/F2351_on3_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on3_4_2_lemma
theorem DtrLemma42 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (a - b) * (b - c) * (a - c) = (a - b) * (b - c) * ((a - b) + (b - c)) := by
  ring
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ((a - b) * (b - c) * (a - c) = (a - b) * (b - c) * ((a - b) + (b - c))) := @DtrLemma42 a b c h₀ h₁ h₂
#print axioms DtrLemma42
end S2Run_F2351_on3_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on3_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2351_on3_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on3_4_4_lemma
theorem DtrLemma23 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hs
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hsq : (x + y) ^ 2 ≤ 4 := by
    nlinarith [mul_self_le_mul_self (add_nonneg hx hy) hs]
  calc
    x * y * (x + y) ≤ ((x + y) ^ 2 / 4) * (x + y) :=
      mul_le_mul_of_nonneg_right hxy (add_nonneg hx hy)
    _ ≤ (4 / 4 : ℝ) * (x + y) := by gcongr
    _ ≤ 2 := by linarith
theorem DtrLemma44 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma23 a b c h₀ h₁ h₂)
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma44 a b c h₀ h₁ h₂
#print axioms DtrLemma44
end S2Run_F2351_on3_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on3_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_on3_4_4_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F2351_on3_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on3_5_3_lemma
theorem DtrLemma23 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hs
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hsq : (x + y) ^ 2 ≤ 4 := by
    nlinarith [mul_self_le_mul_self (add_nonneg hx hy) hs]
  calc
    x * y * (x + y) ≤ ((x + y) ^ 2 / 4) * (x + y) :=
      mul_le_mul_of_nonneg_right hxy (add_nonneg hx hy)
    _ ≤ (4 / 4 : ℝ) * (x + y) := by gcongr
    _ ≤ 2 := by linarith
theorem DtrLemma53 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma23 a b c h₀ h₁ h₂)
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma53 a b c h₀ h₁ h₂
#print axioms DtrLemma53
end S2Run_F2351_on3_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on3_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_on3_5_3_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F2351_on3_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on3_5_4_lemma
theorem DtrLemma23 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hs
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hsq : (x + y) ^ 2 ≤ 4 := by
    nlinarith [mul_self_le_mul_self (add_nonneg hx hy) hs]
  calc
    x * y * (x + y) ≤ ((x + y) ^ 2 / 4) * (x + y) :=
      mul_le_mul_of_nonneg_right hxy (add_nonneg hx hy)
    _ ≤ (4 / 4 : ℝ) * (x + y) := by gcongr
    _ ≤ 2 := by linarith
theorem DtrLemma44 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma23 a b c h₀ h₁ h₂)
theorem DtrLemma54 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma44 a b c h₀ h₁ h₂)
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma54 a b c h₀ h₁ h₂
#print axioms DtrLemma54
end S2Run_F2351_on3_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on3_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_on3_5_4_lemma.DtrLemma23".toName,"S2Run_F2351_on3_5_4_lemma.DtrLemma44".toName]
  logInfo ("S2PASS/F2351_on3_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on3_6_3_lemma
theorem DtrLemma23 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hs
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hsq : (x + y) ^ 2 ≤ 4 := by
    nlinarith [mul_self_le_mul_self (add_nonneg hx hy) hs]
  calc
    x * y * (x + y) ≤ ((x + y) ^ 2 / 4) * (x + y) :=
      mul_le_mul_of_nonneg_right hxy (add_nonneg hx hy)
    _ ≤ (4 / 4 : ℝ) * (x + y) := by gcongr
    _ ≤ 2 := by linarith
theorem DtrLemma53 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma23 a b c h₀ h₁ h₂)
theorem DtrLemma63 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma53 a b c h₀ h₁ h₂)
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma63 a b c h₀ h₁ h₂
#print axioms DtrLemma63
end S2Run_F2351_on3_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on3_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_on3_6_3_lemma.DtrLemma23".toName,"S2Run_F2351_on3_6_3_lemma.DtrLemma53".toName]
  logInfo ("S2PASS/F2351_on3_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on3_6_4_lemma
theorem DtrLemma23 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hs
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hsq : (x + y) ^ 2 ≤ 4 := by
    nlinarith [mul_self_le_mul_self (add_nonneg hx hy) hs]
  calc
    x * y * (x + y) ≤ ((x + y) ^ 2 / 4) * (x + y) :=
      mul_le_mul_of_nonneg_right hxy (add_nonneg hx hy)
    _ ≤ (4 / 4 : ℝ) * (x + y) := by gcongr
    _ ≤ 2 := by linarith
theorem DtrLemma44 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma23 a b c h₀ h₁ h₂)
theorem DtrLemma64 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma44 a b c h₀ h₁ h₂)
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma64 a b c h₀ h₁ h₂
#print axioms DtrLemma64
end S2Run_F2351_on3_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on3_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_on3_6_4_lemma.DtrLemma23".toName,"S2Run_F2351_on3_6_4_lemma.DtrLemma44".toName]
  logInfo ("S2PASS/F2351_on3_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on0_4_1_lemma
theorem DtrLemma11 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y z : ℝ, 0 ≤ z → x + y + z ≤ 2 → 0 ≤ x → 0 ≤ y → x * y * (x + y) ≤ 2 := by
  intro x y z hz hsum hx hy
  have hs : 0 ≤ x + y := add_nonneg hx hy
  have hcube : (x + y) ^ 3 ≤ 8 := by
    have hp : 0 ≤ (2 - (x + y)) * ((x + y) ^ 2 + 2 * (x + y) + 4) :=
      mul_nonneg (by linarith) (by nlinarith [sq_nonneg (x + y)])
    nlinarith
  nlinarith [sq_nonneg (x - y)]
theorem DtrLemma41 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y z : ℝ, (0 ≤ x ∧ x ≤ 2) → (0 ≤ y ∧ y ≤ 2) → (0 ≤ z ∧ z ≤ 2) → y ≤ x → z ≤ y → (x - y) * (y - z) * (x - z) ≤ 2 := by
  intro x y z hx hy hz hxy hyz
  have h := (@DtrLemma11 a b c h₀ h₁ h₂) (x - y) (y - z) z hz.1 (by linarith) (by linarith) (by linarith)
  convert h using 1 <;> ring
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y z : ℝ, (0 ≤ x ∧ x ≤ 2) → (0 ≤ y ∧ y ≤ 2) → (0 ≤ z ∧ z ≤ 2) → y ≤ x → z ≤ y → (x - y) * (y - z) * (x - z) ≤ 2) := @DtrLemma41 a b c h₀ h₁ h₂
#print axioms DtrLemma41
end S2Run_F2351_on0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_on0_4_1_lemma.DtrLemma11".toName]
  logInfo ("S2PASS/F2351_on0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on0_4_2_lemma
theorem DtrLemma23 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hs
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hsq : (x + y) ^ 2 ≤ 4 := by
    nlinarith [mul_self_le_mul_self (add_nonneg hx hy) hs]
  calc
    x * y * (x + y) ≤ ((x + y) ^ 2 / 4) * (x + y) :=
      mul_le_mul_of_nonneg_right hxy (add_nonneg hx hy)
    _ ≤ (4 / 4 : ℝ) * (x + y) := by gcongr
    _ ≤ 2 := by linarith
theorem DtrLemma42 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma23 a b c h₀ h₁ h₂)
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma42 a b c h₀ h₁ h₂
#print axioms DtrLemma42
end S2Run_F2351_on0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_on0_4_2_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F2351_on0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on0_4_4_lemma
theorem DtrLemma23 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hs
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hsq : (x + y) ^ 2 ≤ 4 := by
    nlinarith [mul_self_le_mul_self (add_nonneg hx hy) hs]
  calc
    x * y * (x + y) ≤ ((x + y) ^ 2 / 4) * (x + y) :=
      mul_le_mul_of_nonneg_right hxy (add_nonneg hx hy)
    _ ≤ (4 / 4 : ℝ) * (x + y) := by gcongr
    _ ≤ 2 := by linarith
theorem DtrLemma44 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x → x ≤ 2 → (x - y) * (y - z) * (x - z) ≤ 2 := by
  intro x y z hz hzy hyx hx
  have h := (@DtrLemma23 a b c h₀ h₁ h₂) (x - y) (y - z) (by linarith) (by linarith) (by linarith)
  convert h using 1 <;> ring
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x → x ≤ 2 → (x - y) * (y - z) * (x - z) ≤ 2) := @DtrLemma44 a b c h₀ h₁ h₂
#print axioms DtrLemma44
end S2Run_F2351_on0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_on0_4_4_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F2351_on0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on0_5_2_lemma
theorem DtrLemma23 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hs
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hsq : (x + y) ^ 2 ≤ 4 := by
    nlinarith [mul_self_le_mul_self (add_nonneg hx hy) hs]
  calc
    x * y * (x + y) ≤ ((x + y) ^ 2 / 4) * (x + y) :=
      mul_le_mul_of_nonneg_right hxy (add_nonneg hx hy)
    _ ≤ (4 / 4 : ℝ) * (x + y) := by gcongr
    _ ≤ 2 := by linarith
theorem DtrLemma44 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x → x ≤ 2 → (x - y) * (y - z) * (x - z) ≤ 2 := by
  intro x y z hz hzy hyx hx
  have h := (@DtrLemma23 a b c h₀ h₁ h₂) (x - y) (y - z) (by linarith) (by linarith) (by linarith)
  convert h using 1 <;> ring
theorem DtrLemma52 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x → x ≤ 2 → (x - y) * (y - z) * (x - z) ≤ 2 := by
  exact (@DtrLemma44 a b c h₀ h₁ h₂)
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x → x ≤ 2 → (x - y) * (y - z) * (x - z) ≤ 2) := @DtrLemma52 a b c h₀ h₁ h₂
#print axioms DtrLemma52
end S2Run_F2351_on0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_on0_5_2_lemma.DtrLemma23".toName,"S2Run_F2351_on0_5_2_lemma.DtrLemma44".toName]
  logInfo ("S2PASS/F2351_on0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on0_5_3_lemma
theorem DtrLemma13 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hs
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hsq : (x + y) ^ 2 ≤ 4 := by
    nlinarith [mul_self_le_mul_self (add_nonneg hx hy) hs]
  calc
    x * y * (x + y) ≤ ((x + y) ^ 2 / 4) * (x + y) :=
      mul_le_mul_of_nonneg_right hxy (add_nonneg hx hy)
    _ ≤ (4 / 4 : ℝ) * (x + y) := by
      gcongr
    _ ≤ 2 := by linarith
theorem DtrLemma53 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma13 a b c h₀ h₁ h₂)
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma53 a b c h₀ h₁ h₂
#print axioms DtrLemma53
end S2Run_F2351_on0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_on0_5_3_lemma.DtrLemma13".toName]
  logInfo ("S2PASS/F2351_on0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on0_5_4_lemma
theorem DtrLemma23 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hs
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hsq : (x + y) ^ 2 ≤ 4 := by
    nlinarith [mul_self_le_mul_self (add_nonneg hx hy) hs]
  calc
    x * y * (x + y) ≤ ((x + y) ^ 2 / 4) * (x + y) :=
      mul_le_mul_of_nonneg_right hxy (add_nonneg hx hy)
    _ ≤ (4 / 4 : ℝ) * (x + y) := by gcongr
    _ ≤ 2 := by linarith
theorem DtrLemma54 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x → x ≤ 2 → (x - y) * (y - z) * (x - z) ≤ 2 := by
  intro x y z hz hzy hyx hx
  have h := (@DtrLemma23 a b c h₀ h₁ h₂) (x - y) (y - z) (by linarith) (by linarith) (by linarith)
  convert h using 1 <;> ring
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x → x ≤ 2 → (x - y) * (y - z) * (x - z) ≤ 2) := @DtrLemma54 a b c h₀ h₁ h₂
#print axioms DtrLemma54
end S2Run_F2351_on0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_on0_5_4_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F2351_on0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on0_6_3_lemma
theorem DtrLemma13 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hs
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hsq : (x + y) ^ 2 ≤ 4 := by
    nlinarith [mul_self_le_mul_self (add_nonneg hx hy) hs]
  calc
    x * y * (x + y) ≤ ((x + y) ^ 2 / 4) * (x + y) :=
      mul_le_mul_of_nonneg_right hxy (add_nonneg hx hy)
    _ ≤ (4 / 4 : ℝ) * (x + y) := by
      gcongr
    _ ≤ 2 := by linarith
theorem DtrLemma53 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma13 a b c h₀ h₁ h₂)
theorem DtrLemma63 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma53 a b c h₀ h₁ h₂)
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma63 a b c h₀ h₁ h₂
#print axioms DtrLemma63
end S2Run_F2351_on0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_on0_6_3_lemma.DtrLemma13".toName,"S2Run_F2351_on0_6_3_lemma.DtrLemma53".toName]
  logInfo ("S2PASS/F2351_on0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on0_6_4_lemma
theorem DtrLemma23 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hs
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hsq : (x + y) ^ 2 ≤ 4 := by
    nlinarith [mul_self_le_mul_self (add_nonneg hx hy) hs]
  calc
    x * y * (x + y) ≤ ((x + y) ^ 2 / 4) * (x + y) :=
      mul_le_mul_of_nonneg_right hxy (add_nonneg hx hy)
    _ ≤ (4 / 4 : ℝ) * (x + y) := by gcongr
    _ ≤ 2 := by linarith
theorem DtrLemma64 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x → x ≤ 2 → (x - y) * (y - z) * (x - z) ≤ 2 := by
  intro x y z hz hzy hyx hx
  have h := (@DtrLemma23 a b c h₀ h₁ h₂) (x - y) (y - z) (by linarith) (by linarith) (by linarith)
  convert h using 1 <;> ring
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x → x ≤ 2 → (x - y) * (y - z) * (x - z) ≤ 2) := @DtrLemma64 a b c h₀ h₁ h₂
#print axioms DtrLemma64
end S2Run_F2351_on0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_on0_6_4_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F2351_on0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_off0_4_1_lemma
theorem DtrLemma11 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y z : ℝ, 0 ≤ z → x + y + z ≤ 2 → 0 ≤ x → 0 ≤ y → x * y * (x + y) ≤ 2 := by
  intro x y z hz hsum hx hy
  have hs : 0 ≤ x + y := add_nonneg hx hy
  have hcube : (x + y) ^ 3 ≤ 8 := by
    have hp : 0 ≤ (2 - (x + y)) * ((x + y) ^ 2 + 2 * (x + y) + 4) :=
      mul_nonneg (by linarith) (by nlinarith [sq_nonneg (x + y)])
    nlinarith
  nlinarith [sq_nonneg (x - y)]
theorem DtrLemma41 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y z : ℝ, (0 ≤ x ∧ x ≤ 2) → (0 ≤ y ∧ y ≤ 2) → (0 ≤ z ∧ z ≤ 2) → y ≤ x → z ≤ y → (x - y) * (y - z) * (x - z) ≤ 2 := by
  intro x y z hx hy hz hxy hyz
  have h := (@DtrLemma11 a b c h₀ h₁ h₂) (x - y) (y - z) z hz.1 (by linarith) (by linarith) (by linarith)
  convert h using 1 <;> ring
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y z : ℝ, (0 ≤ x ∧ x ≤ 2) → (0 ≤ y ∧ y ≤ 2) → (0 ≤ z ∧ z ≤ 2) → y ≤ x → z ≤ y → (x - y) * (y - z) * (x - z) ≤ 2) := @DtrLemma41 a b c h₀ h₁ h₂
#print axioms DtrLemma41
end S2Run_F2351_off0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_off0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_off0_4_1_lemma.DtrLemma11".toName]
  logInfo ("S2PASS/F2351_off0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_off0_4_2_lemma
theorem DtrLemma23 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hs
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hsq : (x + y) ^ 2 ≤ 4 := by
    nlinarith [mul_self_le_mul_self (add_nonneg hx hy) hs]
  calc
    x * y * (x + y) ≤ ((x + y) ^ 2 / 4) * (x + y) :=
      mul_le_mul_of_nonneg_right hxy (add_nonneg hx hy)
    _ ≤ (4 / 4 : ℝ) * (x + y) := by gcongr
    _ ≤ 2 := by linarith
theorem DtrLemma42 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma23 a b c h₀ h₁ h₂)
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma42 a b c h₀ h₁ h₂
#print axioms DtrLemma42
end S2Run_F2351_off0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_off0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_off0_4_2_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F2351_off0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_off0_4_4_lemma
theorem DtrLemma23 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hs
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hsq : (x + y) ^ 2 ≤ 4 := by
    nlinarith [mul_self_le_mul_self (add_nonneg hx hy) hs]
  calc
    x * y * (x + y) ≤ ((x + y) ^ 2 / 4) * (x + y) :=
      mul_le_mul_of_nonneg_right hxy (add_nonneg hx hy)
    _ ≤ (4 / 4 : ℝ) * (x + y) := by gcongr
    _ ≤ 2 := by linarith
theorem DtrLemma44 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x → x ≤ 2 → (x - y) * (y - z) * (x - z) ≤ 2 := by
  intro x y z hz hzy hyx hx
  have h := (@DtrLemma23 a b c h₀ h₁ h₂) (x - y) (y - z) (by linarith) (by linarith) (by linarith)
  have he : (x - y) + (y - z) = x - z := by ring
  rw [he] at h
  exact h
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x → x ≤ 2 → (x - y) * (y - z) * (x - z) ≤ 2) := @DtrLemma44 a b c h₀ h₁ h₂
#print axioms DtrLemma44
end S2Run_F2351_off0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_off0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_off0_4_4_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F2351_off0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_off0_6_1_lemma
theorem DtrLemma61 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 < x - y → y < x := by
  exact fun x y h => sub_pos.mp h
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 < x - y → y < x) := @DtrLemma61 a b c h₀ h₁ h₂
#print axioms DtrLemma61
end S2Run_F2351_off0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_off0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2351_off0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_off0_6_4_lemma
theorem DtrLemma23 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hs
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hsq : (x + y) ^ 2 ≤ 4 := by
    nlinarith [mul_self_le_mul_self (add_nonneg hx hy) hs]
  calc
    x * y * (x + y) ≤ ((x + y) ^ 2 / 4) * (x + y) :=
      mul_le_mul_of_nonneg_right hxy (add_nonneg hx hy)
    _ ≤ (4 / 4 : ℝ) * (x + y) := by gcongr
    _ ≤ 2 := by linarith
theorem DtrLemma64 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma23 a b c h₀ h₁ h₂)
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma64 a b c h₀ h₁ h₂
#print axioms DtrLemma64
end S2Run_F2351_off0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_off0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_off0_6_4_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F2351_off0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on2_4_1_lemma
theorem DtrLemma11 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y z : ℝ, 0 ≤ z → x + y + z ≤ 2 → 0 ≤ x → 0 ≤ y → x * y * (x + y) ≤ 2 := by
  intro x y z hz hsum hx hy
  have hs : 0 ≤ x + y := add_nonneg hx hy
  have hcube : (x + y) ^ 3 ≤ 8 := by
    have hp : 0 ≤ (2 - (x + y)) * ((x + y) ^ 2 + 2 * (x + y) + 4) :=
      mul_nonneg (by linarith) (by nlinarith [sq_nonneg (x + y)])
    nlinarith
  nlinarith [sq_nonneg (x - y)]
theorem DtrLemma41 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y z : ℝ, (0 ≤ x ∧ x ≤ 2) → (0 ≤ y ∧ y ≤ 2) → (0 ≤ z ∧ z ≤ 2) → y ≤ x → z ≤ y → (x - y) * (y - z) * (x - z) ≤ 2 := by
  intro x y z hx hy hz hxy hyz
  have h := (@DtrLemma11 a b c h₀ h₁ h₂) (x - y) (y - z) z hz.1 (by linarith) (by linarith) (by linarith)
  convert h using 1 <;> ring
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y z : ℝ, (0 ≤ x ∧ x ≤ 2) → (0 ≤ y ∧ y ≤ 2) → (0 ≤ z ∧ z ≤ 2) → y ≤ x → z ≤ y → (x - y) * (y - z) * (x - z) ≤ 2) := @DtrLemma41 a b c h₀ h₁ h₂
#print axioms DtrLemma41
end S2Run_F2351_on2_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on2_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_on2_4_1_lemma.DtrLemma11".toName]
  logInfo ("S2PASS/F2351_on2_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on2_4_3_lemma
theorem DtrLemma43 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y z : ℝ, x ≤ 0 → y ≤ 0 → z ≤ 0 → x * y * z ≤ 0 := by
  intro x y z hx hy hz
  nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.mpr hx) (neg_nonneg.mpr hy)) (neg_nonneg.mpr hz)]
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y z : ℝ, x ≤ 0 → y ≤ 0 → z ≤ 0 → x * y * z ≤ 0) := @DtrLemma43 a b c h₀ h₁ h₂
#print axioms DtrLemma43
end S2Run_F2351_on2_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on2_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2351_on2_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on2_5_4_lemma
theorem DtrLemma23 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hs
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hsq : (x + y) ^ 2 ≤ 4 := by
    nlinarith [mul_self_le_mul_self (add_nonneg hx hy) hs]
  calc
    x * y * (x + y) ≤ ((x + y) ^ 2 / 4) * (x + y) :=
      mul_le_mul_of_nonneg_right hxy (add_nonneg hx hy)
    _ ≤ (4 / 4 : ℝ) * (x + y) := by gcongr
    _ ≤ 2 := by linarith
theorem DtrLemma54 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma23 a b c h₀ h₁ h₂)
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma54 a b c h₀ h₁ h₂
#print axioms DtrLemma54
end S2Run_F2351_on2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_on2_5_4_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F2351_on2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on2_6_4_lemma
theorem DtrLemma23 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hs
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hsq : (x + y) ^ 2 ≤ 4 := by
    nlinarith [mul_self_le_mul_self (add_nonneg hx hy) hs]
  calc
    x * y * (x + y) ≤ ((x + y) ^ 2 / 4) * (x + y) :=
      mul_le_mul_of_nonneg_right hxy (add_nonneg hx hy)
    _ ≤ (4 / 4 : ℝ) * (x + y) := by gcongr
    _ ≤ 2 := by linarith
theorem DtrLemma54 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma23 a b c h₀ h₁ h₂)
theorem DtrLemma64 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma54 a b c h₀ h₁ h₂)
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma64 a b c h₀ h₁ h₂
#print axioms DtrLemma64
end S2Run_F2351_on2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_on2_6_4_lemma.DtrLemma23".toName,"S2Run_F2351_on2_6_4_lemma.DtrLemma54".toName]
  logInfo ("S2PASS/F2351_on2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_off2_4_1_lemma
theorem DtrLemma11 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y z : ℝ, 0 ≤ z → x + y + z ≤ 2 → 0 ≤ x → 0 ≤ y → x * y * (x + y) ≤ 2 := by
  intro x y z hz hsum hx hy
  have hs : 0 ≤ x + y := add_nonneg hx hy
  have hcube : (x + y) ^ 3 ≤ 8 := by
    have hp : 0 ≤ (2 - (x + y)) * ((x + y) ^ 2 + 2 * (x + y) + 4) :=
      mul_nonneg (by linarith) (by nlinarith [sq_nonneg (x + y)])
    nlinarith
  nlinarith [sq_nonneg (x - y)]
theorem DtrLemma41 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y z : ℝ, (0 ≤ x ∧ x ≤ 2) → (0 ≤ y ∧ y ≤ 2) → (0 ≤ z ∧ z ≤ 2) → y ≤ x → z ≤ y → (x - y) * (y - z) * (x - z) ≤ 2 := by
  intro x y z hx hy hz hxy hyz
  have h := (@DtrLemma11 a b c h₀ h₁ h₂) (x - y) (y - z) z hz.1 (by linarith) (by linarith) (by linarith)
  convert h using 1 <;> ring
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y z : ℝ, (0 ≤ x ∧ x ≤ 2) → (0 ≤ y ∧ y ≤ 2) → (0 ≤ z ∧ z ≤ 2) → y ≤ x → z ≤ y → (x - y) * (y - z) * (x - z) ≤ 2) := @DtrLemma41 a b c h₀ h₁ h₂
#print axioms DtrLemma41
end S2Run_F2351_off2_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_off2_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_off2_4_1_lemma.DtrLemma11".toName]
  logInfo ("S2PASS/F2351_off2_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_off2_4_3_lemma
theorem DtrLemma43 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y z : ℝ, x ≤ 0 → y ≤ 0 → z ≤ 0 → x * y * z ≤ 0 := by
  intro x y z hx hy hz
  have hxy : 0 ≤ x * y := mul_nonneg_of_nonpos_of_nonpos hx hy
  exact mul_nonpos_of_nonneg_of_nonpos hxy hz
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y z : ℝ, x ≤ 0 → y ≤ 0 → z ≤ 0 → x * y * z ≤ 0) := @DtrLemma43 a b c h₀ h₁ h₂
#print axioms DtrLemma43
end S2Run_F2351_off2_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_off2_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2351_off2_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_off2_5_1_lemma
theorem DtrLemma51 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 < x * y ↔ (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0) := by
  intro x y
  exact mul_pos_iff
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 < x * y ↔ (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)) := @DtrLemma51 a b c h₀ h₁ h₂
#print axioms DtrLemma51
end S2Run_F2351_off2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_off2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2351_off2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_off2_6_1_lemma
theorem DtrLemma61 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 < x - y ↔ y < x := by
  intro x y
  exact sub_pos
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 < x - y ↔ y < x) := @DtrLemma61 a b c h₀ h₁ h₂
#print axioms DtrLemma61
end S2Run_F2351_off2_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_off2_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2351_off2_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_off2_6_3_lemma
theorem DtrLemma63 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y z : ℝ, x ≤ 0 → 0 ≤ y → 0 ≤ z → x * y * z ≤ 0 := by
  intro x y z hx hy hz
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hx hy) hz
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y z : ℝ, x ≤ 0 → 0 ≤ y → 0 ≤ z → x * y * z ≤ 0) := @DtrLemma63 a b c h₀ h₁ h₂
#print axioms DtrLemma63
end S2Run_F2351_off2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_off2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2351_off2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on4_4_2_lemma
theorem DtrLemma23 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hs
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hsq : (x + y) ^ 2 ≤ 4 := by
    nlinarith [mul_self_le_mul_self (add_nonneg hx hy) hs]
  calc
    x * y * (x + y) ≤ ((x + y) ^ 2 / 4) * (x + y) :=
      mul_le_mul_of_nonneg_right hxy (add_nonneg hx hy)
    _ ≤ (4 / 4 : ℝ) * (x + y) := by gcongr
    _ ≤ 2 := by linarith
theorem DtrLemma42 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma23 a b c h₀ h₁ h₂)
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma42 a b c h₀ h₁ h₂
#print axioms DtrLemma42
end S2Run_F2351_on4_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on4_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_on4_4_2_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F2351_on4_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on4_4_3_lemma
theorem DtrLemma23 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hs
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hsq : (x + y) ^ 2 ≤ 4 := by
    nlinarith [mul_self_le_mul_self (add_nonneg hx hy) hs]
  calc
    x * y * (x + y) ≤ ((x + y) ^ 2 / 4) * (x + y) :=
      mul_le_mul_of_nonneg_right hxy (add_nonneg hx hy)
    _ ≤ (4 / 4 : ℝ) * (x + y) := by gcongr
    _ ≤ 2 := by linarith
theorem DtrLemma43 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma23 a b c h₀ h₁ h₂)
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma43 a b c h₀ h₁ h₂
#print axioms DtrLemma43
end S2Run_F2351_on4_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on4_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_on4_4_3_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F2351_on4_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on4_5_2_lemma
theorem DtrLemma52 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hxy
  nlinarith [sq_nonneg (x - y), mul_nonneg hx hy]
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma52 a b c h₀ h₁ h₂
#print axioms DtrLemma52
end S2Run_F2351_on4_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on4_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2351_on4_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on4_6_2_lemma
theorem DtrLemma23 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hs
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hsq : (x + y) ^ 2 ≤ 4 := by
    nlinarith [mul_self_le_mul_self (add_nonneg hx hy) hs]
  calc
    x * y * (x + y) ≤ ((x + y) ^ 2 / 4) * (x + y) :=
      mul_le_mul_of_nonneg_right hxy (add_nonneg hx hy)
    _ ≤ (4 / 4 : ℝ) * (x + y) := by gcongr
    _ ≤ 2 := by linarith
theorem DtrLemma42 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma23 a b c h₀ h₁ h₂)
theorem DtrLemma62 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma42 a b c h₀ h₁ h₂)
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma62 a b c h₀ h₁ h₂
#print axioms DtrLemma62
end S2Run_F2351_on4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_on4_6_2_lemma.DtrLemma23".toName,"S2Run_F2351_on4_6_2_lemma.DtrLemma42".toName]
  logInfo ("S2PASS/F2351_on4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on4_6_3_lemma
theorem DtrLemma23 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hs
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hsq : (x + y) ^ 2 ≤ 4 := by
    nlinarith [mul_self_le_mul_self (add_nonneg hx hy) hs]
  calc
    x * y * (x + y) ≤ ((x + y) ^ 2 / 4) * (x + y) :=
      mul_le_mul_of_nonneg_right hxy (add_nonneg hx hy)
    _ ≤ (4 / 4 : ℝ) * (x + y) := by gcongr
    _ ≤ 2 := by linarith
theorem DtrLemma63 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma23 a b c h₀ h₁ h₂)
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma63 a b c h₀ h₁ h₂
#print axioms DtrLemma63
end S2Run_F2351_on4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on4_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_on4_6_3_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F2351_on4_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on1_4_2_lemma
theorem DtrLemma23 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hs
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hsq : (x + y) ^ 2 ≤ 4 := by
    nlinarith [mul_self_le_mul_self (add_nonneg hx hy) hs]
  calc
    x * y * (x + y) ≤ ((x + y) ^ 2 / 4) * (x + y) :=
      mul_le_mul_of_nonneg_right hxy (add_nonneg hx hy)
    _ ≤ (4 / 4 : ℝ) * (x + y) := by gcongr
    _ ≤ 2 := by linarith
theorem DtrLemma42 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma23 a b c h₀ h₁ h₂)
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma42 a b c h₀ h₁ h₂
#print axioms DtrLemma42
end S2Run_F2351_on1_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on1_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_on1_4_2_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F2351_on1_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on1_4_3_lemma
theorem DtrLemma43 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x * y * (x + y) ≤ 2 → x * y * (x - y) ≤ 2 := by
  intro x y hx hy h
  have hs : 0 ≤ x * y := mul_nonneg hx hy
  have hm : x * y * (x - y) ≤ x * y * (x + y) :=
    mul_le_mul_of_nonneg_left (by linarith) hs
  exact hm.trans h
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x * y * (x + y) ≤ 2 → x * y * (x - y) ≤ 2) := @DtrLemma43 a b c h₀ h₁ h₂
#print axioms DtrLemma43
end S2Run_F2351_on1_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on1_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2351_on1_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on1_4_4_lemma
theorem DtrLemma44 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hsum
  have hxy : x * y ≤ 1 := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (x + y - 2)]
  calc
    x * y * (x + y) ≤ 1 * (x + y) := mul_le_mul_of_nonneg_right hxy (add_nonneg hx hy)
    _ ≤ 2 := by simpa using hsum
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma44 a b c h₀ h₁ h₂
#print axioms DtrLemma44
end S2Run_F2351_on1_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on1_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2351_on1_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on1_5_1_lemma
theorem DtrLemma51 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hxy
  nlinarith [mul_nonneg hx hy, sq_nonneg (x - y)]
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma51 a b c h₀ h₁ h₂
#print axioms DtrLemma51
end S2Run_F2351_on1_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on1_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2351_on1_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on1_5_2_lemma
theorem DtrLemma52 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hs
  nlinarith [mul_nonneg hx hy, sq_nonneg (x - y)]
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma52 a b c h₀ h₁ h₂
#print axioms DtrLemma52
end S2Run_F2351_on1_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on1_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2351_on1_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on1_5_3_lemma
theorem DtrLemma53 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hs
  nlinarith [mul_nonneg hx hy, sq_nonneg (x - y)]
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma53 a b c h₀ h₁ h₂
#print axioms DtrLemma53
end S2Run_F2351_on1_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on1_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2351_on1_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on1_6_1_lemma
theorem DtrLemma51 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hxy
  nlinarith [mul_nonneg hx hy, sq_nonneg (x - y)]
theorem DtrLemma61 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma51 a b c h₀ h₁ h₂)
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma61 a b c h₀ h₁ h₂
#print axioms DtrLemma61
end S2Run_F2351_on1_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on1_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_on1_6_1_lemma.DtrLemma51".toName]
  logInfo ("S2PASS/F2351_on1_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on1_6_2_lemma
theorem DtrLemma23 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hs
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hsq : (x + y) ^ 2 ≤ 4 := by
    nlinarith [mul_self_le_mul_self (add_nonneg hx hy) hs]
  calc
    x * y * (x + y) ≤ ((x + y) ^ 2 / 4) * (x + y) :=
      mul_le_mul_of_nonneg_right hxy (add_nonneg hx hy)
    _ ≤ (4 / 4 : ℝ) * (x + y) := by gcongr
    _ ≤ 2 := by linarith
theorem DtrLemma42 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma23 a b c h₀ h₁ h₂)
theorem DtrLemma62 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma42 a b c h₀ h₁ h₂)
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma62 a b c h₀ h₁ h₂
#print axioms DtrLemma62
end S2Run_F2351_on1_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on1_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_on1_6_2_lemma.DtrLemma23".toName,"S2Run_F2351_on1_6_2_lemma.DtrLemma42".toName]
  logInfo ("S2PASS/F2351_on1_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on1_6_3_lemma
theorem DtrLemma13 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hs
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hsq : (x + y) ^ 2 ≤ 4 := by
    nlinarith [mul_self_le_mul_self (add_nonneg hx hy) hs]
  calc
    x * y * (x + y) ≤ ((x + y) ^ 2 / 4) * (x + y) :=
      mul_le_mul_of_nonneg_right hxy (add_nonneg hx hy)
    _ ≤ (4 / 4 : ℝ) * (x + y) := by
      gcongr
    _ ≤ 2 := by linarith
theorem DtrLemma63 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma13 a b c h₀ h₁ h₂)
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma63 a b c h₀ h₁ h₂
#print axioms DtrLemma63
end S2Run_F2351_on1_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on1_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_on1_6_3_lemma.DtrLemma13".toName]
  logInfo ("S2PASS/F2351_on1_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_on1_6_4_lemma
theorem DtrLemma44 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hsum
  have hxy : x * y ≤ 1 := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (x + y - 2)]
  calc
    x * y * (x + y) ≤ 1 * (x + y) := mul_le_mul_of_nonneg_right hxy (add_nonneg hx hy)
    _ ≤ 2 := by simpa using hsum
theorem DtrLemma64 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma44 a b c h₀ h₁ h₂)
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma64 a b c h₀ h₁ h₂
#print axioms DtrLemma64
end S2Run_F2351_on1_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_on1_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_on1_6_4_lemma.DtrLemma44".toName]
  logInfo ("S2PASS/F2351_on1_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_off4_4_4_lemma
theorem DtrLemma23 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hs
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hsq : (x + y) ^ 2 ≤ 4 := by
    nlinarith [mul_self_le_mul_self (add_nonneg hx hy) hs]
  calc
    x * y * (x + y) ≤ ((x + y) ^ 2 / 4) * (x + y) :=
      mul_le_mul_of_nonneg_right hxy (add_nonneg hx hy)
    _ ≤ (4 / 4 : ℝ) * (x + y) := by gcongr
    _ ≤ 2 := by linarith
theorem DtrLemma44 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma23 a b c h₀ h₁ h₂)
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma44 a b c h₀ h₁ h₂
#print axioms DtrLemma44
end S2Run_F2351_off4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_off4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_off4_4_4_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F2351_off4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_off4_5_3_lemma
theorem DtrLemma23 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hs
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hsq : (x + y) ^ 2 ≤ 4 := by
    nlinarith [mul_self_le_mul_self (add_nonneg hx hy) hs]
  calc
    x * y * (x + y) ≤ ((x + y) ^ 2 / 4) * (x + y) :=
      mul_le_mul_of_nonneg_right hxy (add_nonneg hx hy)
    _ ≤ (4 / 4 : ℝ) * (x + y) := by gcongr
    _ ≤ 2 := by linarith
theorem DtrLemma53 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma23 a b c h₀ h₁ h₂)
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma53 a b c h₀ h₁ h₂
#print axioms DtrLemma53
end S2Run_F2351_off4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_off4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_off4_5_3_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F2351_off4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_off4_6_3_lemma
theorem DtrLemma23 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  intro x y hx hy hs
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hsq : (x + y) ^ 2 ≤ 4 := by
    nlinarith [mul_self_le_mul_self (add_nonneg hx hy) hs]
  calc
    x * y * (x + y) ≤ ((x + y) ^ 2 / 4) * (x + y) :=
      mul_le_mul_of_nonneg_right hxy (add_nonneg hx hy)
    _ ≤ (4 / 4 : ℝ) * (x + y) := by gcongr
    _ ≤ 2 := by linarith
theorem DtrLemma53 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma23 a b c h₀ h₁ h₂)
theorem DtrLemma63 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma53 a b c h₀ h₁ h₂)
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma63 a b c h₀ h₁ h₂
#print axioms DtrLemma63
end S2Run_F2351_off4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_off4_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_off4_6_3_lemma.DtrLemma23".toName,"S2Run_F2351_off4_6_3_lemma.DtrLemma53".toName]
  logInfo ("S2PASS/F2351_off4_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_off0_4_3_lemma
theorem DtrLemma43 (p : ℕ) (hp : Nat.Prime p) : ∀ a b : ℕ, Even a → Even b → Even (a - b) := by
  intro a b ha hb
  rcases ha with ⟨x, hx⟩
  rcases hb with ⟨y, hy⟩
  refine ⟨x - y, ?_⟩
  omega
example (p : ℕ) (hp : Nat.Prime p) : (∀ a b : ℕ, Even a → Even b → Even (a - b)) := @DtrLemma43 p hp
#print axioms DtrLemma43
end S2Run_F0130_off0_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_off0_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_off0_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_off0_5_1_lemma
theorem DtrLemma51 (p : ℕ) (hp : Nat.Prime p) : ∀ n : ℕ, n < 2 ^ n := by
  exact fun n => Nat.lt_two_pow_self
example (p : ℕ) (hp : Nat.Prime p) : (∀ n : ℕ, n < 2 ^ n) := @DtrLemma51 p hp
#print axioms DtrLemma51
end S2Run_F0130_off0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_off0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_off0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_off0_6_1_lemma
theorem DtrLemma61 (p : ℕ) (hp : Nat.Prime p) : ∀ n : ℕ, n < 2 ^ n := by
  exact fun n => Nat.lt_two_pow_self
example (p : ℕ) (hp : Nat.Prime p) : (∀ n : ℕ, n < 2 ^ n) := @DtrLemma61 p hp
#print axioms DtrLemma61
end S2Run_F0130_off0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_off0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_off0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_off0_6_3_lemma
theorem DtrLemma63 (p : ℕ) (hp : Nat.Prime p) : ∀ a b : ℕ, Even a → Even b → 2 ∣ a - b := by
  intro a b ha hb
  rcases ha with ⟨x, rfl⟩
  rcases hb with ⟨y, rfl⟩
  exact ⟨x - y, by omega⟩
example (p : ℕ) (hp : Nat.Prime p) : (∀ a b : ℕ, Even a → Even b → 2 ∣ a - b) := @DtrLemma63 p hp
#print axioms DtrLemma63
end S2Run_F0130_off0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_off0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_off0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_off4_4_1_lemma
theorem DtrLemma41 (p : ℕ) (hp : Nat.Prime p) : ∀ (p : ℕ), Nat.Prime p → p.totient = p - 1 := by
  intro p hp
  exact Nat.totient_prime hp
example (p : ℕ) (hp : Nat.Prime p) : (∀ (p : ℕ), Nat.Prime p → p.totient = p - 1) := @DtrLemma41 p hp
#print axioms DtrLemma41
end S2Run_F0130_off4_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_off4_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_off4_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_off4_5_2_lemma
theorem DtrLemma52 (p : ℕ) (hp : Nat.Prime p) : ∀ a b c : ℕ, c ∣ a → c ∣ b → c ∣ a - b := by
  intro a b c ha hb
  exact Nat.dvd_sub ha hb
example (p : ℕ) (hp : Nat.Prime p) : (∀ a b c : ℕ, c ∣ a → c ∣ b → c ∣ a - b) := @DtrLemma52 p hp
#print axioms DtrLemma52
end S2Run_F0130_off4_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_off4_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_off4_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_off4_6_2_lemma
theorem DtrLemma62 (p : ℕ) (hp : Nat.Prime p) : ∀ a b c : ℕ, c ∣ a → c ∣ b → c ∣ a - b := by
  intro a b c ha hb
  exact Nat.dvd_sub ha hb
example (p : ℕ) (hp : Nat.Prime p) : (∀ a b c : ℕ, c ∣ a → c ∣ b → c ∣ a - b) := @DtrLemma62 p hp
#print axioms DtrLemma62
end S2Run_F0130_off4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_off4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_off4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_off4_6_3_lemma
theorem DtrLemma63 (p : ℕ) (hp : Nat.Prime p) : ∀ n : ℕ, n < 2 ^ n := by
  intro n
  exact Nat.lt_two_pow_self
example (p : ℕ) (hp : Nat.Prime p) : (∀ n : ℕ, n < 2 ^ n) := @DtrLemma63 p hp
#print axioms DtrLemma63
end S2Run_F0130_off4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_off4_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_off4_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_off4_6_4_lemma
theorem DtrLemma64 (p : ℕ) (hp : Nat.Prime p) : ∀ k : ℕ, k + 1 ≤ 2 ^ (k + 1) := by
  intro k
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega
example (p : ℕ) (hp : Nat.Prime p) : (∀ k : ℕ, k + 1 ≤ 2 ^ (k + 1)) := @DtrLemma64 p hp
#print axioms DtrLemma64
end S2Run_F0130_off4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_off4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_off4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_on4_6_1_lemma
theorem DtrLemma61 (p : ℕ) (hp : Nat.Prime p) : ∀ n : ℕ, n < 2 ^ n := by
  intro n
  exact Nat.lt_two_pow_self
example (p : ℕ) (hp : Nat.Prime p) : (∀ n : ℕ, n < 2 ^ n) := @DtrLemma61 p hp
#print axioms DtrLemma61
end S2Run_F0130_on4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_on4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_on4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_on4_6_2_lemma
theorem DtrLemma62 (p : ℕ) (hp : Nat.Prime p) : ∀ n : ℕ, n ≤ 2 ^ n := by
  intro n
  exact (Nat.lt_two_pow_self).le
example (p : ℕ) (hp : Nat.Prime p) : (∀ n : ℕ, n ≤ 2 ^ n) := @DtrLemma62 p hp
#print axioms DtrLemma62
end S2Run_F0130_on4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_on4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_on4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_on1_4_1_lemma
theorem DtrLemma41 (p : ℕ) (hp : Nat.Prime p) : ∀ k : ℕ, k ≤ 2 ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have hpos : 0 < 2 ^ k := pow_pos (by omega) _
    omega
example (p : ℕ) (hp : Nat.Prime p) : (∀ k : ℕ, k ≤ 2 ^ k) := @DtrLemma41 p hp
#print axioms DtrLemma41
end S2Run_F0130_on1_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_on1_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_on1_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_on1_4_2_lemma
theorem DtrLemma42 (p : ℕ) (hp : Nat.Prime p) : ∀ a b : ℕ, a ∣ b → a ∣ a - b := by
  exact fun a b h => Nat.dvd_sub (dvd_refl a) h
example (p : ℕ) (hp : Nat.Prime p) : (∀ a b : ℕ, a ∣ b → a ∣ a - b) := @DtrLemma42 p hp
#print axioms DtrLemma42
end S2Run_F0130_on1_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_on1_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_on1_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_on1_5_3_lemma
theorem DtrLemma53 (p : ℕ) (hp : Nat.Prime p) : ∀ a b n : ℕ, (a : ZMod n) = (b : ZMod n) → a ≡ b [MOD n] := by
  intro a b n h
  exact (ZMod.natCast_eq_natCast_iff a b n).mp h
example (p : ℕ) (hp : Nat.Prime p) : (∀ a b n : ℕ, (a : ZMod n) = (b : ZMod n) → a ≡ b [MOD n]) := @DtrLemma53 p hp
#print axioms DtrLemma53
end S2Run_F0130_on1_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_on1_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_on1_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_on1_5_4_lemma
theorem DtrLemma54 (p : ℕ) (hp : Nat.Prime p) : ∀ k : ℕ, k ≤ 2 ^ k := by
  intro k
  exact Nat.le_of_lt Nat.lt_two_pow_self
example (p : ℕ) (hp : Nat.Prime p) : (∀ k : ℕ, k ≤ 2 ^ k) := @DtrLemma54 p hp
#print axioms DtrLemma54
end S2Run_F0130_on1_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_on1_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_on1_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_on1_6_2_lemma
theorem DtrLemma62 (p : ℕ) (hp : Nat.Prime p) : ∀ a b c : ℕ, (a : ZMod c) = (b : ZMod c) ↔ a ≡ b [MOD c] := by
  exact ZMod.natCast_eq_natCast_iff'
example (p : ℕ) (hp : Nat.Prime p) : (∀ a b c : ℕ, (a : ZMod c) = (b : ZMod c) ↔ a ≡ b [MOD c]) := @DtrLemma62 p hp
#print axioms DtrLemma62
end S2Run_F0130_on1_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_on1_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_on1_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_on0_4_1_lemma
theorem DtrLemma41 (p : ℕ) (hp : Nat.Prime p) : ∀ N : ℕ, N ≤ 2 ^ N := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ]
    have h : 0 < 2 ^ N := pow_pos (by decide) _
    nlinarith
example (p : ℕ) (hp : Nat.Prime p) : (∀ N : ℕ, N ≤ 2 ^ N) := @DtrLemma41 p hp
#print axioms DtrLemma41
end S2Run_F0130_on0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_on0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_on0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_on0_5_2_lemma
theorem DtrLemma52 (p : ℕ) (hp : Nat.Prime p) : ∀ N : ℕ, N ≤ 2 ^ N := by
  intro N
  exact Nat.le_of_lt Nat.lt_two_pow_self
example (p : ℕ) (hp : Nat.Prime p) : (∀ N : ℕ, N ≤ 2 ^ N) := @DtrLemma52 p hp
#print axioms DtrLemma52
end S2Run_F0130_on0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_on0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_on0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_on0_6_1_lemma
theorem DtrLemma61 (p : ℕ) (hp : Nat.Prime p) : ∀ (a b c : ℕ), a ∣ b → a ∣ c → a ∣ b - c := by
  intro a b c hb hc
  exact Nat.dvd_sub hb hc
example (p : ℕ) (hp : Nat.Prime p) : (∀ (a b c : ℕ), a ∣ b → a ∣ c → a ∣ b - c) := @DtrLemma61 p hp
#print axioms DtrLemma61
end S2Run_F0130_on0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_on0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_on0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_off2_4_3_lemma
theorem DtrLemma43 (p : ℕ) (hp : Nat.Prime p) : ∀ k : ℕ, k ≤ 2 ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      k + 1 ≤ 2 ^ k + 1 := Nat.succ_le_succ ih
      _ ≤ 2 ^ k + 2 ^ k := by
        have h : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        omega
      _ = 2 ^ (k + 1) := by rw [pow_succ]; omega
example (p : ℕ) (hp : Nat.Prime p) : (∀ k : ℕ, k ≤ 2 ^ k) := @DtrLemma43 p hp
#print axioms DtrLemma43
end S2Run_F0130_off2_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_off2_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_off2_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_off2_5_3_lemma
theorem DtrLemma53 (p : ℕ) (hp : Nat.Prime p) : ∀ k : ℕ, k ≤ 2 ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega
example (p : ℕ) (hp : Nat.Prime p) : (∀ k : ℕ, k ≤ 2 ^ k) := @DtrLemma53 p hp
#print axioms DtrLemma53
end S2Run_F0130_off2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_off2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_off2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_on3_6_1_lemma
theorem DtrLemma61 (p : ℕ) (hp : Nat.Prime p) : ∀ n : ℕ, n < 2 ^ n := by
  exact fun n => Nat.lt_two_pow_self
example (p : ℕ) (hp : Nat.Prime p) : (∀ n : ℕ, n < 2 ^ n) := @DtrLemma61 p hp
#print axioms DtrLemma61
end S2Run_F0130_on3_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_on3_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_on3_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_on2_4_2_lemma
theorem DtrLemma42 (p : ℕ) (hp : Nat.Prime p) : ∀ k : ℕ, k ≤ 2 ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      have h : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]
      omega
example (p : ℕ) (hp : Nat.Prime p) : (∀ k : ℕ, k ≤ 2 ^ k) := @DtrLemma42 p hp
#print axioms DtrLemma42
end S2Run_F0130_on2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_on2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_on2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_on2_5_2_lemma
theorem DtrLemma52 (p : ℕ) (hp : Nat.Prime p) : ∀ k : ℕ, k ≤ 2 ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]
    omega
example (p : ℕ) (hp : Nat.Prime p) : (∀ k : ℕ, k ≤ 2 ^ k) := @DtrLemma52 p hp
#print axioms DtrLemma52
end S2Run_F0130_on2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_on2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_on2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_on2_5_3_lemma
theorem DtrLemma53 (p : ℕ) (hp : Nat.Prime p) : ∀ a b : ℕ, Even a → Even b → ∃ c : ℕ, a - b = 2 * c := by
  intro a b ha hb
  rcases ha with ⟨x, rfl⟩
  rcases hb with ⟨y, rfl⟩
  refine ⟨x - y, ?_⟩
  omega
example (p : ℕ) (hp : Nat.Prime p) : (∀ a b : ℕ, Even a → Even b → ∃ c : ℕ, a - b = 2 * c) := @DtrLemma53 p hp
#print axioms DtrLemma53
end S2Run_F0130_on2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_on2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_on2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_on2_6_1_lemma
theorem DtrLemma61 (p : ℕ) (hp : Nat.Prime p) : ∀ n : ℕ, n ≤ 2 ^ n := by
  intro n
  exact Nat.le_of_lt Nat.lt_two_pow_self
example (p : ℕ) (hp : Nat.Prime p) : (∀ n : ℕ, n ≤ 2 ^ n) := @DtrLemma61 p hp
#print axioms DtrLemma61
end S2Run_F0130_on2_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_on2_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_on2_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_on2_6_3_lemma
theorem DtrLemma63 (p : ℕ) (hp : Nat.Prime p) : ∀ a b : ℕ, Even a → Even b → ∃ c : ℕ, a - b = 2 * c := by
  intro a b ha hb
  rcases ha with ⟨x, hx⟩
  rcases hb with ⟨y, hy⟩
  refine ⟨x - y, ?_⟩
  omega
example (p : ℕ) (hp : Nat.Prime p) : (∀ a b : ℕ, Even a → Even b → ∃ c : ℕ, a - b = 2 * c) := @DtrLemma63 p hp
#print axioms DtrLemma63
end S2Run_F0130_on2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_on2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_on2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_roff4_6_2_lemma
theorem DtrLemma62 (p : ℕ) (hp : Nat.Prime p) : ∀ N : ℕ, N ≤ 2 * (N + 1) := by
  intro N
  omega
example (p : ℕ) (hp : Nat.Prime p) : (∀ N : ℕ, N ≤ 2 * (N + 1)) := @DtrLemma62 p hp
#print axioms DtrLemma62
end S2Run_F0130_roff4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_roff4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_roff4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_roff0_6_2_lemma
theorem DtrLemma62 (p : ℕ) (hp : Nat.Prime p) : ∀ N : ℕ, N < 2 ^ N := by
  intro N
  exact Nat.lt_two_pow_self
example (p : ℕ) (hp : Nat.Prime p) : (∀ N : ℕ, N < 2 ^ N) := @DtrLemma62 p hp
#print axioms DtrLemma62
end S2Run_F0130_roff0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_roff0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_roff0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_ron2_4_2_lemma
theorem DtrLemma42 (p : ℕ) (hp : Nat.Prime p) : ∀ a b : ℕ, a ∣ b → a ∣ a - b := by
  intro a b h
  exact Nat.dvd_sub (dvd_refl a) h
example (p : ℕ) (hp : Nat.Prime p) : (∀ a b : ℕ, a ∣ b → a ∣ a - b) := @DtrLemma42 p hp
#print axioms DtrLemma42
end S2Run_F0130_ron2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_ron2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_ron2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_ron2_4_3_lemma
theorem DtrLemma43 (p : ℕ) (hp : Nat.Prime p) : ∀ k : ℕ, k ≤ 2 ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 2 ^ k ≥ 1 := Nat.one_le_two_pow
    simp only [pow_succ]
    omega
example (p : ℕ) (hp : Nat.Prime p) : (∀ k : ℕ, k ≤ 2 ^ k) := @DtrLemma43 p hp
#print axioms DtrLemma43
end S2Run_F0130_ron2_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_ron2_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_ron2_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_ron2_5_4_lemma
theorem DtrLemma54 (p : ℕ) (hp : Nat.Prime p) : ∀ k : ℕ, k ≤ 2 ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have hpos : 0 < 2 ^ k := pow_pos (by omega) _
    omega
example (p : ℕ) (hp : Nat.Prime p) : (∀ k : ℕ, k ≤ 2 ^ k) := @DtrLemma54 p hp
#print axioms DtrLemma54
end S2Run_F0130_ron2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_ron2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_ron2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_ron2_6_1_lemma
theorem DtrLemma43 (p : ℕ) (hp : Nat.Prime p) : ∀ k : ℕ, k ≤ 2 ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 2 ^ k ≥ 1 := Nat.one_le_two_pow
    simp only [pow_succ]
    omega
theorem DtrLemma61 (p : ℕ) (hp : Nat.Prime p) : ∀ k : ℕ, k ≤ 2 ^ k := by
  exact (@DtrLemma43 p hp)
example (p : ℕ) (hp : Nat.Prime p) : (∀ k : ℕ, k ≤ 2 ^ k) := @DtrLemma61 p hp
#print axioms DtrLemma61
end S2Run_F0130_ron2_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_ron2_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0130_ron2_6_1_lemma.DtrLemma43".toName]
  logInfo ("S2PASS/F0130_ron2_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_ron2_6_3_lemma
theorem DtrLemma43 (p : ℕ) (hp : Nat.Prime p) : ∀ k : ℕ, k ≤ 2 ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 2 ^ k ≥ 1 := Nat.one_le_two_pow
    simp only [pow_succ]
    omega
theorem DtrLemma63 (p : ℕ) (hp : Nat.Prime p) : ∀ k : ℕ, k ≤ 2 ^ k := by
  exact (@DtrLemma43 p hp)
example (p : ℕ) (hp : Nat.Prime p) : (∀ k : ℕ, k ≤ 2 ^ k) := @DtrLemma63 p hp
#print axioms DtrLemma63
end S2Run_F0130_ron2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_ron2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0130_ron2_6_3_lemma.DtrLemma43".toName]
  logInfo ("S2PASS/F0130_ron2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_ron2_6_4_lemma
theorem DtrLemma64 (p : ℕ) (hp : Nat.Prime p) : ∀ k : ℕ, k ≤ 2 ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have hpos : 0 < 2 ^ k := pow_pos (by omega) _
    omega
example (p : ℕ) (hp : Nat.Prime p) : (∀ k : ℕ, k ≤ 2 ^ k) := @DtrLemma64 p hp
#print axioms DtrLemma64
end S2Run_F0130_ron2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_ron2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_ron2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_roff2_5_2_lemma
theorem DtrLemma52 (p : ℕ) (hp : Nat.Prime p) : ∀ k : ℕ, k < 2 ^ k := by
  intro k
  exact Nat.lt_pow_self (a := 2) (n := k) (by omega)
example (p : ℕ) (hp : Nat.Prime p) : (∀ k : ℕ, k < 2 ^ k) := @DtrLemma52 p hp
#print axioms DtrLemma52
end S2Run_F0130_roff2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_roff2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_roff2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_roff2_5_3_lemma
theorem DtrLemma53 (p : ℕ) (hp : Nat.Prime p) : ∀ N : ℕ, 2 ∣ 2 ^ (2 * (N + 1)) - 2 * (N + 1) := by
  intro N
  have hpow : 2 ∣ 2 ^ (2 * (N + 1)) := dvd_pow (by decide : 2 ∣ 2) (by omega)
  have hn : 2 ∣ 2 * (N + 1) := dvd_mul_right 2 (N + 1)
  exact Nat.dvd_sub hpow hn
example (p : ℕ) (hp : Nat.Prime p) : (∀ N : ℕ, 2 ∣ 2 ^ (2 * (N + 1)) - 2 * (N + 1)) := @DtrLemma53 p hp
#print axioms DtrLemma53
end S2Run_F0130_roff2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_roff2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_roff2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_ron4_5_4_lemma
theorem DtrLemma54 (p : ℕ) (hp : Nat.Prime p) : ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a - 1 - (b - 1) = a - b := by
  intro a b c ha hb
  omega
example (p : ℕ) (hp : Nat.Prime p) : (∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a - 1 - (b - 1) = a - b) := @DtrLemma54 p hp
#print axioms DtrLemma54
end S2Run_F0130_ron4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_ron4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_ron4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_ron4_6_4_lemma
theorem DtrLemma64 (p : ℕ) (hp : Nat.Prime p) : ∀ p : ℕ, p ∣ 2 → Nat.Prime p → p = 2 := by
  intro p hd hp
  have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hd
  have hge : 2 ≤ p := hp.two_le
  omega
example (p : ℕ) (hp : Nat.Prime p) : (∀ p : ℕ, p ∣ 2 → Nat.Prime p → p = 2) := @DtrLemma64 p hp
#print axioms DtrLemma64
end S2Run_F0130_ron4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_ron4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_ron4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_ron0_4_3_lemma
theorem DtrLemma43 (p : ℕ) (hp : Nat.Prime p) : ∀ a b : ℕ, b ≤ a → ((a - b : ℕ) : ZMod 2) = ((a : ZMod 2) - (b : ZMod 2)) := by
  intro a b h
  rw [Nat.cast_sub h]
example (p : ℕ) (hp : Nat.Prime p) : (∀ a b : ℕ, b ≤ a → ((a - b : ℕ) : ZMod 2) = ((a : ZMod 2) - (b : ZMod 2))) := @DtrLemma43 p hp
#print axioms DtrLemma43
end S2Run_F0130_ron0_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_ron0_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_ron0_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_ron0_4_4_lemma
theorem DtrLemma44 (p : ℕ) (hp : Nat.Prime p) : ∀ N : ℕ, 2 ^ (2 * (N + 1)) % 2 = (2 * (N + 1)) % 2 := by
  intro N
  simp [Nat.pow_mod]
example (p : ℕ) (hp : Nat.Prime p) : (∀ N : ℕ, 2 ^ (2 * (N + 1)) % 2 = (2 * (N + 1)) % 2) := @DtrLemma44 p hp
#print axioms DtrLemma44
end S2Run_F0130_ron0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_ron0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_ron0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_ron0_5_1_lemma
theorem DtrLemma51 (p : ℕ) (hp : Nat.Prime p) : ∀ a b : ℕ, b ∣ a → b ∣ 1 → b ∣ a - 1 := by
  intro a b ha hb
  exact Nat.dvd_sub ha hb
example (p : ℕ) (hp : Nat.Prime p) : (∀ a b : ℕ, b ∣ a → b ∣ 1 → b ∣ a - 1) := @DtrLemma51 p hp
#print axioms DtrLemma51
end S2Run_F0130_ron0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_ron0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_ron0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_ron0_5_2_lemma
theorem DtrLemma52 (p : ℕ) (hp : Nat.Prime p) : ∀ N : ℕ, 2 * (N + 1) ≥ N + 1 := by
  intro N
  have h := Nat.lt_two_pow_self (n := N + 1)
  omega
example (p : ℕ) (hp : Nat.Prime p) : (∀ N : ℕ, 2 * (N + 1) ≥ N + 1) := @DtrLemma52 p hp
#print axioms DtrLemma52
end S2Run_F0130_ron0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_ron0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_ron0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_ron0_6_2_lemma
theorem DtrLemma62 (p : ℕ) (hp : Nat.Prime p) : ∀ N : ℕ, 2 * (N + 1) ≥ N + 1 := by
  intro N
  omega
example (p : ℕ) (hp : Nat.Prime p) : (∀ N : ℕ, 2 * (N + 1) ≥ N + 1) := @DtrLemma62 p hp
#print axioms DtrLemma62
end S2Run_F0130_ron0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_ron0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_ron0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_ron0_6_3_lemma
theorem DtrLemma63 (p : ℕ) (hp : Nat.Prime p) : ∀ N : ℕ, 2 * (N + 1) ≥ N + 1 := by
  omega
example (p : ℕ) (hp : Nat.Prime p) : (∀ N : ℕ, 2 * (N + 1) ≥ N + 1) := @DtrLemma63 p hp
#print axioms DtrLemma63
end S2Run_F0130_ron0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_ron0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_ron0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_ron3_4_4_lemma
theorem DtrLemma44 (p : ℕ) (hp : Nat.Prime p) : ∀ k : ℕ, 2 * (2 ^ k) = 2 ^ (k + 1) := by
  intro k
  rw [pow_succ]
  ring
example (p : ℕ) (hp : Nat.Prime p) : (∀ k : ℕ, 2 * (2 ^ k) = 2 ^ (k + 1)) := @DtrLemma44 p hp
#print axioms DtrLemma44
end S2Run_F0130_ron3_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_ron3_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_ron3_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_ron3_5_2_lemma
theorem DtrLemma52 (p : ℕ) (hp : Nat.Prime p) : ∀ p : ℕ, Nat.Prime p → p ≠ 2 → (2 ^ (p - 1) : ℕ) ≡ 1 [MOD p] := by
  intro p hp hp2
  simpa [Nat.totient_prime hp] using
    Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2))
example (p : ℕ) (hp : Nat.Prime p) : (∀ p : ℕ, Nat.Prime p → p ≠ 2 → (2 ^ (p - 1) : ℕ) ≡ 1 [MOD p]) := @DtrLemma52 p hp
#print axioms DtrLemma52
end S2Run_F0130_ron3_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_ron3_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_ron3_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_ron3_6_1_lemma
theorem DtrLemma61 (p : ℕ) (hp : Nat.Prime p) : ∀ p N : ℕ, Nat.Prime p → p ≠ 2 → 2 + p * (p - 1) * (N + 1) ≤ 2 ^ (2 + p * (p - 1) * (N + 1)) := by
  intro p N hp h2
  exact Nat.le_of_lt Nat.lt_two_pow_self
example (p : ℕ) (hp : Nat.Prime p) : (∀ p N : ℕ, Nat.Prime p → p ≠ 2 → 2 + p * (p - 1) * (N + 1) ≤ 2 ^ (2 + p * (p - 1) * (N + 1))) := @DtrLemma61 p hp
#print axioms DtrLemma61
end S2Run_F0130_ron3_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_ron3_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_ron3_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_ron3_6_3_lemma
theorem DtrLemma63 (p : ℕ) (hp : Nat.Prime p) : ∀ N : ℕ, N ≤ 2 * (N + 1) := by
  intro N
  omega
example (p : ℕ) (hp : Nat.Prime p) : (∀ N : ℕ, N ≤ 2 * (N + 1)) := @DtrLemma63 p hp
#print axioms DtrLemma63
end S2Run_F0130_ron3_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_ron3_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_ron3_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_off0_4_2_lemma
theorem DtrLemma42 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : 0 < a → a < 1 → 1 - a ≤ 1 / (1 + a) := by
  intros ha0 ha1
  apply (le_div_iff₀ (by linarith : 0 < 1 + a)).2
  nlinarith [sq_nonneg a]
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (0 < a → a < 1 → 1 - a ≤ 1 / (1 + a)) := @DtrLemma42 a ha x hx0 hxn
#print axioms DtrLemma42
end S2Run_F0032_off0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_off0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_off0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_off0_4_3_lemma
theorem DtrLemma43 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : x 1 = 1 + a ∧ 1 < x 1 := by
  have h : x 1 = 1 + a := by
    rw [hxn, hx0]
    norm_num
  rw [h]
  exact ⟨rfl, by linarith [ha.2]⟩
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (x 1 = 1 + a ∧ 1 < x 1) := @DtrLemma43 a ha x hx0 hxn
#print axioms DtrLemma43
end S2Run_F0032_off0_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_off0_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_off0_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_off0_4_4_lemma
theorem DtrLemma44 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : a < 1 := by
  exact ha.2
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (a < 1) := @DtrLemma44 a ha x hx0 hxn
#print axioms DtrLemma44
end S2Run_F0032_off0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_off0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_off0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_off0_5_2_lemma
theorem DtrLemma52 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : 0 < a → a < 1 → 1 - a ≤ 1 / (1 + a) := by
  intro ha0 ha1
  apply (le_div_iff₀ (by linarith : 0 < 1 + a)).2
  nlinarith [sq_nonneg a]
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (0 < a → a < 1 → 1 - a ≤ 1 / (1 + a)) := @DtrLemma52 a ha x hx0 hxn
#print axioms DtrLemma52
end S2Run_F0032_off0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_off0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_off0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_off0_5_4_lemma
theorem DtrLemma54 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : a < 1 := by
  exact ha.2
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (a < 1) := @DtrLemma54 a ha x hx0 hxn
#print axioms DtrLemma54
end S2Run_F0032_off0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_off0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_off0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_off0_6_2_lemma
theorem DtrLemma62 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : 0 < a → a < 1 → 1 - a ≤ 1 / (1 + a) := by
  intro ha0 ha1
  apply (le_div_iff₀ (by linarith : 0 < 1 + a)).2
  nlinarith [sq_nonneg a]
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (0 < a → a < 1 → 1 - a ≤ 1 / (1 + a)) := @DtrLemma62 a ha x hx0 hxn
#print axioms DtrLemma62
end S2Run_F0032_off0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_off0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_off0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_off0_6_4_lemma
theorem DtrLemma64 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : a < 1 := by
  exact ha.2
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (a < 1) := @DtrLemma64 a ha x hx0 hxn
#print axioms DtrLemma64
end S2Run_F0032_off0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_off0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_off0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_off0_6_4_full
theorem DtrGoal (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : ∀ n, 0 < n → x n > 1 := by
  have hbase : 1 + a < 1 / (1 - a) := by
    rw [lt_div_iff₀ (sub_pos.mpr ha.2)]
    nlinarith [sq_pos_of_pos ha.1]
  have hbound : ∀ n : ℕ, 1 ≤ n → 1 < x n ∧ x n < 1 / (1 - a) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro hn
      cases n with
      | zero =>
        rw [hxn, hx0]
        constructor
        · linarith [ha.1]
        · simpa using hbase
      | succ n =>
        have h := ih (by omega)
        have hxpos : 0 < x (n + 1) := lt_trans zero_lt_one h.1
        rw [hxn]
        constructor
        · have hr : 1 - a < 1 / x (n + 1) := by
            rw [lt_div_iff₀ hxpos]
            have hu := (lt_div_iff₀ (sub_pos.mpr ha.2)).mp h.2
            nlinarith
          linarith
        · have hr : 1 / x (n + 1) < 1 := (div_lt_one hxpos).2 h.1
          linarith
  intro n hn
  exact (hbound n hn).1
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (∀ n, 0 < n → x n > 1) := @DtrGoal a ha x hx0 hxn
#print axioms DtrGoal
end S2Run_F0032_off0_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_off0_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_off0_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_on4_6_3_lemma
theorem DtrLemma63 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : ∀ n : ℕ, 1 ≤ x n ∧ x n ≤ 1 + a := by
  intro n
  induction n with
  | zero => simp [hx0, le_of_lt ha.1]
  | succ n ih =>
    rw [hxn n]
    have hp : 0 < x n := lt_of_lt_of_le zero_lt_one ih.1
    have hrec : 1 / x n ≤ 1 := (div_le_one hp).2 ih.1
    have hm : (1 - a) * x n ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left ih.2 (by linarith : 0 ≤ 1 - a)
      nlinarith
    have hl : 1 - a ≤ 1 / x n := (le_div_iff₀ hp).2 hm
    constructor <;> linarith
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (∀ n : ℕ, 1 ≤ x n ∧ x n ≤ 1 + a) := @DtrLemma63 a ha x hx0 hxn
#print axioms DtrLemma63
end S2Run_F0032_on4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_on4_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_on4_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_off2_4_3_lemma
theorem DtrLemma43 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : 1 + a < 1 / (1 - a) := by
  have h : 0 < 1 - a := by linarith
  rw [lt_div_iff₀ h]
  nlinarith
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (1 + a < 1 / (1 - a)) := @DtrLemma43 a ha x hx0 hxn
#print axioms DtrLemma43
end S2Run_F0032_off2_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_off2_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_off2_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_off2_5_3_lemma
theorem DtrLemma53 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : 1 + a < 1 / (1 - a) := by
  have h : 0 < 1 - a := by linarith
  rw [lt_div_iff₀ h]
  nlinarith
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (1 + a < 1 / (1 - a)) := @DtrLemma53 a ha x hx0 hxn
#print axioms DtrLemma53
end S2Run_F0032_off2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_off2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_off2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_off2_6_2_lemma
theorem DtrLemma62 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : ∀ n, 1 ≤ x n ∧ x n ≤ 1 + a := by
  intro n
  induction n with
  | zero => simp [hx0]; linarith [ha.2]
  | succ n ih =>
    have hp : 0 < x n := by linarith [ih.1]
    have hrec : 1 / x n ≤ 1 := by
      rw [div_le_iff₀ hp]
      simpa using ih.1
    have hlow : 1 / (1 + a) ≤ 1 / x n := by
      rw [div_le_div_iff₀ (by linarith : 0 < 1 + a) hp]
      linarith [ih.2]
    have hbase : 1 - a < 1 / (1 + a) := by
      rw [lt_div_iff₀ (by linarith : 0 < 1 + a)]
      nlinarith [ha.2]
    rw [hxn]
    constructor <;> linarith
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (∀ n, 1 ≤ x n ∧ x n ≤ 1 + a) := @DtrLemma62 a ha x hx0 hxn
#print axioms DtrLemma62
end S2Run_F0032_off2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_off2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_off2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_off2_6_2_full
theorem DtrGoal (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : ∀ n, 0 < n → x n > 1 := by
  have hb : ∀ n, 1 ≤ x n ∧ x n ≤ 1 + a := by
    intro n
    induction n with
    | zero => simp [hx0]; linarith [ha.2]
    | succ n ih =>
      have hp : 0 < x n := by linarith [ih.1]
      have hrec : 1 / x n ≤ 1 := by
        rw [div_le_iff₀ hp]
        simpa using ih.1
      have hlow : 1 / (1 + a) ≤ 1 / x n := by
        rw [div_le_div_iff₀ (by linarith : 0 < 1 + a) hp]
        linarith [ih.2]
      have hbase : 1 - a < 1 / (1 + a) := by
        rw [lt_div_iff₀ (by linarith : 0 < 1 + a)]
        nlinarith [ha.2]
      rw [hxn]
      constructor <;> linarith
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    have hp : 0 < x n := by linarith [(hb n).1]
    have hlow : 1 / (1 + a) ≤ 1 / x n := by
      rw [div_le_div_iff₀ (by linarith : 0 < 1 + a) hp]
      linarith [(hb n).2]
    have hstrict : 1 - a < 1 / (1 + a) := by
      rw [lt_div_iff₀ (by linarith : 0 < 1 + a)]
      nlinarith [ha.2]
    rw [hxn]
    linarith
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (∀ n, 0 < n → x n > 1) := @DtrGoal a ha x hx0 hxn
#print axioms DtrGoal
end S2Run_F0032_off2_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_off2_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_off2_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_off2_6_3_lemma
theorem DtrLemma53 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : 1 + a < 1 / (1 - a) := by
  have h : 0 < 1 - a := by linarith
  rw [lt_div_iff₀ h]
  nlinarith
theorem DtrLemma63 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : 1 + a < 1 / (1 - a) := by
  exact (@DtrLemma53 a ha x hx0 hxn)
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (1 + a < 1 / (1 - a)) := @DtrLemma63 a ha x hx0 hxn
#print axioms DtrLemma63
end S2Run_F0032_off2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_off2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0032_off2_6_3_lemma.DtrLemma53".toName]
  logInfo ("S2PASS/F0032_off2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_off2_6_4_full
theorem DtrGoal (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : ∀ n, 0 < n → x n > 1 := by
  have hb : ∀ n, 1 ≤ x n ∧ x n ≤ 1 + a := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [hx0]
      · rw [hx0]
        linarith [ha.2]
    | succ n ih =>
      rcases ih with ⟨hl, hu⟩
      have hp : 0 < x n := lt_of_lt_of_le zero_lt_one hl
      have hap : 0 < 1 + a := by linarith [ha.1]
      have hcrit : 1 - a < 1 / (1 + a) := by
        rw [lt_div_iff₀ hap]
        nlinarith [mul_pos ha.1 (sub_pos.mpr ha.2)]
      have hrec : 1 / (1 + a) ≤ 1 / x n :=
        one_div_le_one_div_of_le hp hu
      rw [hxn]
      constructor
      · linarith
      · have hle : 1 / x n ≤ 1 := (div_le_one hp).2 hl
        linarith
  intro n hn
  cases n with
  | zero => omega
  | succ k =>
    have hp : 0 < x k := lt_of_lt_of_le zero_lt_one (hb k).1
    have hap : 0 < 1 + a := by linarith [ha.1]
    have hcrit : 1 - a < 1 / (1 + a) := by
      rw [lt_div_iff₀ hap]
      nlinarith [mul_pos ha.1 (sub_pos.mpr ha.2)]
    have hrec : 1 / (1 + a) ≤ 1 / x k :=
      one_div_le_one_div_of_le hp (hb k).2
    rw [hxn]
    linarith
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (∀ n, 0 < n → x n > 1) := @DtrGoal a ha x hx0 hxn
#print axioms DtrGoal
end S2Run_F0032_off2_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_off2_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_off2_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_on2_4_1_lemma
theorem DtrLemma41 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : a + 1 / (1 : ℝ) > 1 := by
  linarith
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (a + 1 / (1 : ℝ) > 1) := @DtrLemma41 a ha x hx0 hxn
#print axioms DtrLemma41
end S2Run_F0032_on2_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_on2_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_on2_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_on2_5_1_lemma
theorem DtrLemma51 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : a + 1 / (1 : ℝ) > 1 := by
  linarith
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (a + 1 / (1 : ℝ) > 1) := @DtrLemma51 a ha x hx0 hxn
#print axioms DtrLemma51
end S2Run_F0032_on2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_on2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_on2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_on2_5_3_lemma
theorem DtrLemma53 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : a + 1 / (1 + a) > 1 := by
  have h : (1 - a) * (1 + a) < 1 := by nlinarith [sq_nonneg a]
  have h' := (lt_div_iff₀ (by linarith : 0 < 1 + a)).2 h
  linarith
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (a + 1 / (1 + a) > 1) := @DtrLemma53 a ha x hx0 hxn
#print axioms DtrLemma53
end S2Run_F0032_on2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_on2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_on2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_on2_5_4_lemma
theorem DtrLemma54 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : 1 - a < 1 / (1 + a) := by
  rw [lt_div_iff₀ (by linarith : 0 < 1 + a)]
  nlinarith [sq_nonneg a]
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (1 - a < 1 / (1 + a)) := @DtrLemma54 a ha x hx0 hxn
#print axioms DtrLemma54
end S2Run_F0032_on2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_on2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_on2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_on2_5_4_full
theorem DtrGoal (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : ∀ n, 0 < n → x n > 1 := by
  have hb : ∀ n, 1 ≤ x n ∧ x n ≤ 1 + a := by
    intro n
    induction n with
    | zero => simp [hx0]; linarith [ha.2]
    | succ n ih =>
      have hp : 0 < x n := by linarith [ih.1]
      have hlo : 1 / (1 + a) ≤ 1 / x n := one_div_le_one_div_of_le hp ih.2
      have hcrit : 1 - a < 1 / (1 + a) := by
        rw [lt_div_iff₀ (by linarith : 0 < 1 + a)]
        nlinarith [sq_nonneg a]
      have hup : 1 / x n ≤ 1 := by
        rw [div_le_iff₀ hp]
        simpa using ih.1
      rw [hxn]
      constructor <;> nlinarith
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    have hp : 0 < x n := by linarith [(hb n).1]
    have hlo : 1 / (1 + a) ≤ 1 / x n := one_div_le_one_div_of_le hp (hb n).2
    have hcrit : 1 - a < 1 / (1 + a) := by
      rw [lt_div_iff₀ (by linarith : 0 < 1 + a)]
      nlinarith [sq_nonneg a]
    rw [hxn]
    nlinarith
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (∀ n, 0 < n → x n > 1) := @DtrGoal a ha x hx0 hxn
#print axioms DtrGoal
end S2Run_F0032_on2_5_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_on2_5_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_on2_5_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_on2_6_2_full
theorem DtrGoal (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : ∀ n, 0 < n → x n > 1 := by
  have hb : ∀ n, 1 ≤ x n ∧ x n ≤ 1 + a ∧ (0 < n → 1 < x n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [hx0], by simp [hx0]; linarith [ha.2], ?_⟩
      omega
    | succ k ih =>
      rw [hxn]
      have hp : 0 < x k := lt_of_lt_of_le zero_lt_one ih.1
      have hpa : 0 < 1 + a := by linarith [ha.1]
      have hrec : 1 / (1 + a) ≤ 1 / x k :=
        (div_le_div_iff₀ hpa hp).2 (by simpa using ih.2.1)
      have hlt : 1 - a < 1 / (1 + a) := by
        rw [lt_div_iff₀ hpa]
        nlinarith [mul_pos ha.1 (sub_pos.mpr ha.2)]
      have hup : 1 / x k ≤ 1 := (div_le_iff₀ hp).2 (by simpa using ih.1)
      refine ⟨by linarith, by linarith, ?_⟩
      intro hn
      cases k with
      | zero => simp [hx0]; linarith [ha.1]
      | succ j =>
        have hs : 1 < x (j + 1) := ih.2.2 (Nat.succ_pos j)
        have hpos : 0 < x (j + 1) := lt_trans zero_lt_one hs
        have hr : 1 / x (j + 1) < 1 := (div_lt_iff₀ hpos).2 (by simpa using hs)
        linarith
  intro n hn
  exact (hb n).2.2 hn
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (∀ n, 0 < n → x n > 1) := @DtrGoal a ha x hx0 hxn
#print axioms DtrGoal
end S2Run_F0032_on2_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_on2_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_on2_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_on2_6_3_lemma
theorem DtrLemma63 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : 1 - a < 1 / (1 + a) := by
  have hp : 0 < 1 + a := by linarith [ha.1]
  apply (lt_div_iff₀ hp).2
  nlinarith [sq_nonneg a]
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (1 - a < 1 / (1 + a)) := @DtrLemma63 a ha x hx0 hxn
#print axioms DtrLemma63
end S2Run_F0032_on2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_on2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_on2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_on2_6_4_lemma
theorem DtrLemma64 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : 1 - a < 1 / (1 + a) := by
  rw [lt_div_iff₀ (by linarith : 0 < 1 + a)]
  nlinarith [sq_nonneg a]
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (1 - a < 1 / (1 + a)) := @DtrLemma64 a ha x hx0 hxn
#print axioms DtrLemma64
end S2Run_F0032_on2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_on2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_on2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_on2_6_4_full
theorem DtrGoal (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : ∀ n, 0 < n → x n > 1 := by
  have hb : ∀ n, 1 ≤ x n ∧ x n ≤ 1 + a := by
    intro n
    induction n with
    | zero => simp [hx0]; linarith [ha.2]
    | succ n ih =>
      have hp : 0 < x n := by linarith [ih.1]
      have hlo : 1 / (1 + a) ≤ 1 / x n := one_div_le_one_div_of_le hp ih.2
      have hcrit : 1 - a < 1 / (1 + a) := by
        rw [lt_div_iff₀ (by linarith : 0 < 1 + a)]
        nlinarith [sq_nonneg a]
      have hup : 1 / x n ≤ 1 := by
        rw [div_le_iff₀ hp]
        simpa using ih.1
      rw [hxn]
      constructor <;> nlinarith
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    have hp : 0 < x n := by linarith [(hb n).1]
    have hlo : 1 / (1 + a) ≤ 1 / x n := one_div_le_one_div_of_le hp (hb n).2
    have hcrit : 1 - a < 1 / (1 + a) := by
      rw [lt_div_iff₀ (by linarith : 0 < 1 + a)]
      nlinarith [sq_nonneg a]
    rw [hxn]
    nlinarith
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (∀ n, 0 < n → x n > 1) := @DtrGoal a ha x hx0 hxn
#print axioms DtrGoal
end S2Run_F0032_on2_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_on2_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_on2_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_on3_4_1_lemma
theorem DtrLemma41 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : 1 - a < 1 / (1 + a) := by
  apply (lt_div_iff₀ (by linarith [ha.1])).2
  nlinarith [sq_pos_of_pos ha.1]
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (1 - a < 1 / (1 + a)) := @DtrLemma41 a ha x hx0 hxn
#print axioms DtrLemma41
end S2Run_F0032_on3_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_on3_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_on3_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_on3_6_1_lemma
theorem DtrLemma61 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : 1 - a < 1 / (1 + a) := by
  apply (lt_div_iff₀ (by linarith [ha.1])).2
  nlinarith [sq_pos_of_pos ha.1]
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (1 - a < 1 / (1 + a)) := @DtrLemma61 a ha x hx0 hxn
#print axioms DtrLemma61
end S2Run_F0032_on3_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_on3_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_on3_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_on3_6_3_lemma
theorem DtrLemma63 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (1 - a) * (1 + a) < 1 := by
  nlinarith [sq_pos_of_pos ha.1]
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : ((1 - a) * (1 + a) < 1) := @DtrLemma63 a ha x hx0 hxn
#print axioms DtrLemma63
end S2Run_F0032_on3_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_on3_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_on3_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_on3_6_4_lemma
theorem DtrLemma64 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : 1 - a ≤ 1 / (1 + a) := by
  rw [le_div_iff₀ (by linarith [ha.1] : (0 : ℝ) < 1 + a)]
  nlinarith [sq_nonneg a]
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (1 - a ≤ 1 / (1 + a)) := @DtrLemma64 a ha x hx0 hxn
#print axioms DtrLemma64
end S2Run_F0032_on3_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_on3_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_on3_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_off4_4_1_lemma
theorem DtrLemma41 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : ∀ n, 1 ≤ x n ∧ x n ≤ 1 / (1 - a) := by
  intro n
  induction n with
  | zero =>
    constructor
    · rw [hx0]
    · rw [hx0]
      apply (le_div_iff₀ (sub_pos.mpr ha.2)).2
      nlinarith
  | succ n ih =>
    rw [hxn]
    constructor
    · have hpos : 0 < x n := lt_of_lt_of_le zero_lt_one ih.1
      have hrec : 1 - a ≤ 1 / x n := by
        apply (le_div_iff₀ hpos).2
        have h := (le_div_iff₀ (sub_pos.mpr ha.2)).1 ih.2
        nlinarith
      linarith
    · have hrec : 1 / x n ≤ 1 := by
        apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one ih.1)).2
        simpa using ih.1
      have hbound : 1 + a ≤ 1 / (1 - a) := by
        apply (le_div_iff₀ (sub_pos.mpr ha.2)).2
        nlinarith
      linarith
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (∀ n, 1 ≤ x n ∧ x n ≤ 1 / (1 - a)) := @DtrLemma41 a ha x hx0 hxn
#print axioms DtrLemma41
end S2Run_F0032_off4_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_off4_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_off4_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_off4_4_2_lemma
theorem DtrLemma42 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : 1 + a < 1 / (1 - a) := by
  rw [lt_div_iff₀ (sub_pos.mpr ha.2)]
  nlinarith [mul_pos ha.1 (sub_pos.mpr ha.2)]
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (1 + a < 1 / (1 - a)) := @DtrLemma42 a ha x hx0 hxn
#print axioms DtrLemma42
end S2Run_F0032_off4_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_off4_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_off4_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_off4_4_3_lemma
theorem DtrLemma43 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : ∀ a : ℝ, 0 < a → a < 1 → 1 + a < 1 / (1 - a) := by
  intro a ha h
  apply (lt_div_iff₀ (sub_pos.mpr h)).mpr
  nlinarith [mul_pos ha (sub_pos.mpr h)]
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (∀ a : ℝ, 0 < a → a < 1 → 1 + a < 1 / (1 - a)) := @DtrLemma43 a ha x hx0 hxn
#print axioms DtrLemma43
end S2Run_F0032_off4_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_off4_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_off4_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_off4_4_3_full
theorem DtrGoal (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : ∀ n, 0 < n → x n > 1 := by
  have hbound : ∀ a : ℝ, 0 < a → a < 1 → 1 + a < 1 / (1 - a) := by
    intro a ha h
    apply (lt_div_iff₀ (sub_pos.mpr h)).mpr
    nlinarith [mul_pos ha (sub_pos.mpr h)]
  have hinv : ∀ n, 1 ≤ x n ∧ x n < 1 / (1 - a) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [hx0]
      · rw [hx0]
        apply (lt_div_iff₀ (sub_pos.mpr ha.2)).mpr
        nlinarith
    | succ n ih =>
      rcases ih with ⟨hl, hu⟩
      have hp : 0 < x n := lt_of_lt_of_le zero_lt_one hl
      have hmul : x n * (1 - a) < 1 := (lt_div_iff₀ (sub_pos.mpr ha.2)).mp hu
      have hrec : 1 - a < 1 / x n := (lt_div_iff₀ hp).mpr (by nlinarith)
      have hrec2 : 1 / x n ≤ 1 := (div_le_iff₀ hp).mpr (by simpa using hl)
      rw [hxn]
      constructor
      · nlinarith
      · have hb := hbound a ha.1 ha.2
        linarith
  intro n hn
  cases n with
  | zero => omega
  | succ k =>
    have hl := (hinv k).1
    have hu := (hinv k).2
    have hp : 0 < x k := lt_of_lt_of_le zero_lt_one hl
    have hmul : x k * (1 - a) < 1 := (lt_div_iff₀ (sub_pos.mpr ha.2)).mp hu
    have hrec : 1 - a < 1 / x k := (lt_div_iff₀ hp).mpr (by nlinarith)
    rw [hxn]
    nlinarith
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (∀ n, 0 < n → x n > 1) := @DtrGoal a ha x hx0 hxn
#print axioms DtrGoal
end S2Run_F0032_off4_4_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_off4_4_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_off4_4_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_off4_5_3_lemma
theorem DtrLemma53 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : ∀ a : ℝ, 0 < a → a < 1 → 1 + a < 1 / (1 - a) := by
  intro a ha h
  apply (lt_div_iff₀ (sub_pos.mpr h)).mpr
  nlinarith [mul_pos ha (sub_pos.mpr h)]
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (∀ a : ℝ, 0 < a → a < 1 → 1 + a < 1 / (1 - a)) := @DtrLemma53 a ha x hx0 hxn
#print axioms DtrLemma53
end S2Run_F0032_off4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_off4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_off4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_off4_5_3_full
theorem DtrGoal (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : ∀ n, 0 < n → x n > 1 := by
  have hbound : ∀ a : ℝ, 0 < a → a < 1 → 1 + a < 1 / (1 - a) := by
    intro a ha h
    apply (lt_div_iff₀ (sub_pos.mpr h)).mpr
    nlinarith [mul_pos ha (sub_pos.mpr h)]
  have hinv : ∀ n, 1 ≤ x n ∧ x n < 1 / (1 - a) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [hx0]
      · rw [hx0]
        apply (lt_div_iff₀ (sub_pos.mpr ha.2)).mpr
        nlinarith
    | succ n ih =>
      rcases ih with ⟨hl, hu⟩
      have hp : 0 < x n := lt_of_lt_of_le zero_lt_one hl
      have hmul : x n * (1 - a) < 1 := (lt_div_iff₀ (sub_pos.mpr ha.2)).mp hu
      have hrec : 1 - a < 1 / x n := (lt_div_iff₀ hp).mpr (by nlinarith)
      have hrec2 : 1 / x n ≤ 1 := (div_le_iff₀ hp).mpr (by simpa using hl)
      rw [hxn]
      constructor
      · nlinarith
      · have hb := hbound a ha.1 ha.2
        linarith
  intro n hn
  cases n with
  | zero => omega
  | succ k =>
    have hl := (hinv k).1
    have hu := (hinv k).2
    have hp : 0 < x k := lt_of_lt_of_le zero_lt_one hl
    have hmul : x k * (1 - a) < 1 := (lt_div_iff₀ (sub_pos.mpr ha.2)).mp hu
    have hrec : 1 - a < 1 / x k := (lt_div_iff₀ hp).mpr (by nlinarith)
    rw [hxn]
    linarith
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (∀ n, 0 < n → x n > 1) := @DtrGoal a ha x hx0 hxn
#print axioms DtrGoal
end S2Run_F0032_off4_5_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_off4_5_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_off4_5_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_off4_6_2_full
theorem DtrGoal (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : ∀ n, 0 < n → x n > 1 := by
  have hU : ∀ n, 1 ≤ x n ∧ x n < 1 / (1 - a) := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [hx0]
      · rw [hx0]
        rw [lt_div_iff₀ (sub_pos.mpr ha.2)]
        nlinarith
    | succ n ih =>
      rcases ih with ⟨hl, hu⟩
      have hp : 0 < x n := lt_of_lt_of_le zero_lt_one hl
      have hrec : 1 - a < 1 / x n := by
        rw [lt_div_iff₀ hp]
        have hu' := (lt_div_iff₀ (sub_pos.mpr ha.2)).mp hu
        nlinarith
      have hnext : 1 < x (n + 1) := by
        rw [hxn]
        linarith
      have hrec' : 1 / x n ≤ 1 := by
        rw [div_le_one hp]
        exact hl
      have hb : x (n + 1) ≤ 1 + a := by
        rw [hxn]
        linarith
      have htop : 1 + a < 1 / (1 - a) := by
        rw [lt_div_iff₀ (sub_pos.mpr ha.2)]
        nlinarith [mul_pos ha.1 (sub_pos.mpr ha.2)]
      exact ⟨le_of_lt hnext, lt_of_le_of_lt hb htop⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    rcases hU n with ⟨hl, hu⟩
    have hp : 0 < x n := lt_of_lt_of_le zero_lt_one hl
    have hrec : 1 - a < 1 / x n := by
      rw [lt_div_iff₀ hp]
      have hu' := (lt_div_iff₀ (sub_pos.mpr ha.2)).mp hu
      nlinarith
    rw [hxn]
    linarith
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (∀ n, 0 < n → x n > 1) := @DtrGoal a ha x hx0 hxn
#print axioms DtrGoal
end S2Run_F0032_off4_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_off4_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_off4_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_off4_6_3_lemma
theorem DtrLemma63 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : ∀ a : ℝ, 0 < a → a < 1 → 1 + a < 1 / (1 - a) := by
  intro a ha h
  apply (lt_div_iff₀ (sub_pos.mpr h)).mpr
  nlinarith [mul_pos ha (sub_pos.mpr h)]
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (∀ a : ℝ, 0 < a → a < 1 → 1 + a < 1 / (1 - a)) := @DtrLemma63 a ha x hx0 hxn
#print axioms DtrLemma63
end S2Run_F0032_off4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_off4_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_off4_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_off4_6_3_full
theorem DtrGoal (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : ∀ n, 0 < n → x n > 1 := by
  have hbound : ∀ a : ℝ, 0 < a → a < 1 → 1 + a < 1 / (1 - a) := by
    intro a ha h
    apply (lt_div_iff₀ (sub_pos.mpr h)).mpr
    nlinarith [mul_pos ha (sub_pos.mpr h)]
  have hinv : ∀ n, 1 ≤ x n ∧ x n < 1 / (1 - a) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [hx0]
      · rw [hx0]
        apply (lt_div_iff₀ (sub_pos.mpr ha.2)).mpr
        nlinarith
    | succ n ih =>
      rcases ih with ⟨hl, hu⟩
      have hp : 0 < x n := lt_of_lt_of_le zero_lt_one hl
      have hmul : x n * (1 - a) < 1 := (lt_div_iff₀ (sub_pos.mpr ha.2)).mp hu
      have hrec : 1 - a < 1 / x n := (lt_div_iff₀ hp).mpr (by nlinarith)
      have hrec2 : 1 / x n ≤ 1 := (div_le_iff₀ hp).mpr (by simpa using hl)
      rw [hxn]
      constructor
      · nlinarith
      · have hb := hbound a ha.1 ha.2
        linarith
  intro n hn
  cases n with
  | zero => omega
  | succ k =>
    have hl := (hinv k).1
    have hu := (hinv k).2
    have hp : 0 < x k := lt_of_lt_of_le zero_lt_one hl
    have hmul : x k * (1 - a) < 1 := (lt_div_iff₀ (sub_pos.mpr ha.2)).mp hu
    have hrec : 1 - a < 1 / x k := (lt_div_iff₀ hp).mpr (by nlinarith)
    rw [hxn]
    linarith
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (∀ n, 0 < n → x n > 1) := @DtrGoal a ha x hx0 hxn
#print axioms DtrGoal
end S2Run_F0032_off4_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_off4_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_off4_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_on1_5_3_lemma
theorem DtrLemma53 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : ∀ a : ℝ, 0 < a → 0 ≤ a := by
  intro a ha
  exact le_of_lt ha
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (∀ a : ℝ, 0 < a → 0 ≤ a) := @DtrLemma53 a ha x hx0 hxn
#print axioms DtrLemma53
end S2Run_F0032_on1_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_on1_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_on1_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_on1_6_1_lemma
theorem DtrLemma61 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : x 1 = 1 + a := by
  rw [hxn 0, hx0]
  simp
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (x 1 = 1 + a) := @DtrLemma61 a ha x hx0 hxn
#print axioms DtrLemma61
end S2Run_F0032_on1_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_on1_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_on1_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_on1_6_4_lemma
theorem DtrLemma64 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : ∀ a : ℝ, 0 < a → a < 1 → 1 + a < 1 / (1 - a) := by
  intro a ha ha1
  rw [lt_div_iff₀ (sub_pos.mpr ha1)]
  nlinarith [sq_pos_of_pos ha]
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (∀ a : ℝ, 0 < a → a < 1 → 1 + a < 1 / (1 - a)) := @DtrLemma64 a ha x hx0 hxn
#print axioms DtrLemma64
end S2Run_F0032_on1_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_on1_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_on1_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_on0_4_1_lemma
theorem DtrLemma41 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : a + 1 / (1 + a) > 1 := by
  have h : 1 - a < 1 / (1 + a) := (lt_div_iff₀ (by linarith [ha.1])).2 (by nlinarith [sq_pos_of_pos ha.1])
  linarith
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (a + 1 / (1 + a) > 1) := @DtrLemma41 a ha x hx0 hxn
#print axioms DtrLemma41
end S2Run_F0032_on0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_on0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_on0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_on0_4_2_lemma
theorem DtrLemma42 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : 1 - a ≤ 1 / (1 + a) := by
  rw [le_div_iff₀ (by linarith : 0 < 1 + a)]
  nlinarith [sq_nonneg a]
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (1 - a ≤ 1 / (1 + a)) := @DtrLemma42 a ha x hx0 hxn
#print axioms DtrLemma42
end S2Run_F0032_on0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_on0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_on0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_on0_5_2_lemma
theorem DtrLemma52 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : 1 - a ≤ 1 / (1 + a) := by
  rw [le_div_iff₀ (by linarith : 0 < 1 + a)]
  nlinarith [sq_nonneg a]
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (1 - a ≤ 1 / (1 + a)) := @DtrLemma52 a ha x hx0 hxn
#print axioms DtrLemma52
end S2Run_F0032_on0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_on0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_on0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_on0_5_3_lemma
theorem DtrLemma53 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : 1 - a ≤ 1 / (1 + a) := by
  apply (le_div_iff₀ (by linarith : 0 < 1 + a)).mpr
  nlinarith [sq_nonneg a]
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (1 - a ≤ 1 / (1 + a)) := @DtrLemma53 a ha x hx0 hxn
#print axioms DtrLemma53
end S2Run_F0032_on0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_on0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_on0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_on0_6_2_lemma
theorem DtrLemma62 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : 1 - a ≤ 1 / (1 + a) := by
  rw [le_div_iff₀ (by linarith : 0 < 1 + a)]
  nlinarith [sq_nonneg a]
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (1 - a ≤ 1 / (1 + a)) := @DtrLemma62 a ha x hx0 hxn
#print axioms DtrLemma62
end S2Run_F0032_on0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_on0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_on0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0032_on0_6_3_lemma
theorem DtrLemma63 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : 1 - a ≤ 1 / (1 + a) := by
  apply (le_div_iff₀ (by linarith : 0 < 1 + a)).mpr
  nlinarith
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : (1 - a ≤ 1 / (1 + a)) := @DtrLemma63 a ha x hx0 hxn
#print axioms DtrLemma63
end S2Run_F0032_on0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0032_on0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0032_on0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1750_on4_6_4_lemma
theorem DtrLemma64 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : Real.logb 2 a * b = 1 := by
  have h := congrArg Real.log h2
  rw [Real.log_rpow ha] at h
  rw [Real.logb]
  calc
    Real.log a / Real.log 2 * b = (b * Real.log a) / Real.log 2 := by ring
    _ = 1 := by rw [h]; exact div_self (ne_of_gt (Real.log_pos (by norm_num)))
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : (Real.logb 2 a * b = 1) := @DtrLemma64 a b ha hb h1 h2
#print axioms DtrLemma64
end S2Run_F1750_on4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1750_on4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1750_on4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1750_on2_4_2_lemma
theorem DtrLemma42 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : a * 2 ^ b = (2 : ℝ) ^ 3 := by
  simpa only [show (8 : ℝ) = 2 ^ 3 by norm_num] using h1
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : (a * 2 ^ b = (2 : ℝ) ^ 3) := @DtrLemma42 a b ha hb h1 h2
#print axioms DtrLemma42
end S2Run_F1750_on2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1750_on2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1750_on2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1750_on2_5_2_lemma
theorem DtrLemma52 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : b * (3 - b) = 1 := by
  have h1' : a * 2 ^ b = (2 : ℝ) ^ 3 := by
    simpa only [show (8 : ℝ) = 2 ^ 3 by norm_num] using h1
  have haeq : a = 2 ^ (3 - b) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    apply (eq_div_iff (ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) b))).2
    nlinarith
  have hlog : Real.log a = (3 - b) * Real.log 2 := by
    rw [haeq, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hlog2 : Real.log a * b = Real.log 2 := by
    have h := congrArg Real.log h2
    rw [Real.log_rpow ha] at h
    simpa [mul_comm] using h
  have hn : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  rw [hlog] at hlog2
  have hc : b * (3 - b) * Real.log 2 = 1 * Real.log 2 := by nlinarith [hlog2]
  exact mul_right_cancel₀ hn hc
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : (b * (3 - b) = 1) := @DtrLemma52 a b ha hb h1 h2
#print axioms DtrLemma52
end S2Run_F1750_on2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1750_on2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1750_on2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1750_on3_4_1_lemma
theorem DtrLemma41 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : ∀ x b : ℝ, x + b = 3 → x * b = 1 → x ^ 2 + b ^ 2 = 7 := by
  intro x b hs hp
  nlinarith [sq_nonneg (x - b)]
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : (∀ x b : ℝ, x + b = 3 → x * b = 1 → x ^ 2 + b ^ 2 = 7) := @DtrLemma41 a b ha hb h1 h2
#print axioms DtrLemma41
end S2Run_F1750_on3_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1750_on3_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1750_on3_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1750_on3_5_1_lemma
theorem DtrLemma51 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : ∀ x b : ℝ, x + b = 3 → x * b = 1 → x ^ 2 + b ^ 2 = 7 := by
  intro x b hs hp
  nlinarith [sq_nonneg (x - b)]
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : (∀ x b : ℝ, x + b = 3 → x * b = 1 → x ^ 2 + b ^ 2 = 7) := @DtrLemma51 a b ha hb h1 h2
#print axioms DtrLemma51
end S2Run_F1750_on3_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1750_on3_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1750_on3_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1750_on3_6_4_lemma
theorem DtrLemma64 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : ∀ x b : ℝ, x + b = 3 → b * x = 1 → x * x + b ^ 2 = 7 := by
  intro x b h1 h2
  calc
    x * x + b ^ 2 = (x + b) ^ 2 - 2 * (b * x) := by ring
    _ = 7 := by rw [h1, h2]; norm_num
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : (∀ x b : ℝ, x + b = 3 → b * x = 1 → x * x + b ^ 2 = 7) := @DtrLemma64 a b ha hb h1 h2
#print axioms DtrLemma64
end S2Run_F1750_on3_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1750_on3_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1750_on3_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1750_off2_4_2_lemma
theorem DtrLemma42 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : b * (3 - b) = 1 := by
  have h1' : a * 2 ^ b = (2 : ℝ) ^ 3 := by
    simpa only [show (8 : ℝ) = 2 ^ 3 by norm_num] using h1
  have haeq : a = 2 ^ (3 - b) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    apply (eq_div_iff (ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) b))).2
    nlinarith
  have hlog : Real.log a = (3 - b) * Real.log 2 := by
    rw [haeq, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hlog2 : Real.log a * b = Real.log 2 := by
    have h := congrArg Real.log h2
    rw [Real.log_rpow ha] at h
    simpa [mul_comm] using h
  have hn : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  rw [hlog] at hlog2
  have hc : b * (3 - b) * Real.log 2 = 1 * Real.log 2 := by nlinarith [hlog2]
  exact mul_right_cancel₀ hn hc
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : (b * (3 - b) = 1) := @DtrLemma42 a b ha hb h1 h2
#print axioms DtrLemma42
end S2Run_F1750_off2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1750_off2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1750_off2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1750_off2_5_2_lemma
theorem DtrLemma52 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : b * (3 - b) = 1 := by
  have h1' : a * 2 ^ b = (2 : ℝ) ^ 3 := by
    simpa only [show (8 : ℝ) = 2 ^ 3 by norm_num] using h1
  have haeq : a = 2 ^ (3 - b) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    apply (eq_div_iff (ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) b))).2
    nlinarith
  have hlog : Real.log a = (3 - b) * Real.log 2 := by
    rw [haeq, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hlog2 : Real.log a * b = Real.log 2 := by
    have h := congrArg Real.log h2
    rw [Real.log_rpow ha] at h
    simpa [mul_comm] using h
  have hn : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  rw [hlog] at hlog2
  have hc : b * (3 - b) * Real.log 2 = 1 * Real.log 2 := by nlinarith [hlog2]
  exact mul_right_cancel₀ hn hc
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : (b * (3 - b) = 1) := @DtrLemma52 a b ha hb h1 h2
#print axioms DtrLemma52
end S2Run_F1750_off2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1750_off2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1750_off2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1750_off2_5_4_lemma
theorem DtrLemma54 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : a * 2^b = 8 → Real.log a + b * Real.log 2 = 3 * Real.log 2 := by
  intro h
  have h' := congrArg Real.log h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num)] at h'
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h'
  norm_num at h'
  exact h'
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : (a * 2^b = 8 → Real.log a + b * Real.log 2 = 3 * Real.log 2) := @DtrLemma54 a b ha hb h1 h2
#print axioms DtrLemma54
end S2Run_F1750_off2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1750_off2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1750_off2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1750_on1_4_2_lemma
theorem DtrLemma42 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : b * (3 - b) = 1 → (3 - b) ^ 2 + b ^ 2 = 7 := by
  intro h
  nlinarith
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : (b * (3 - b) = 1 → (3 - b) ^ 2 + b ^ 2 = 7) := @DtrLemma42 a b ha hb h1 h2
#print axioms DtrLemma42
end S2Run_F1750_on1_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1750_on1_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1750_on1_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1750_on1_5_1_lemma
theorem DtrLemma51 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : b ^ 2 - 3 * b + 1 = 0 → b ^ 2 + 1 ≠ 7 := by
  intro h heq
  nlinarith
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : (b ^ 2 - 3 * b + 1 = 0 → b ^ 2 + 1 ≠ 7) := @DtrLemma51 a b ha hb h1 h2
#print axioms DtrLemma51
end S2Run_F1750_on1_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1750_on1_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1750_on1_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1750_on1_5_2_lemma
theorem DtrLemma52 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : b * (3 - b) = 1 → (3 - b) ^ 2 + b ^ 2 = 7 := by
  intro h
  nlinarith [sq_nonneg (3 - b - b)]
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : (b * (3 - b) = 1 → (3 - b) ^ 2 + b ^ 2 = 7) := @DtrLemma52 a b ha hb h1 h2
#print axioms DtrLemma52
end S2Run_F1750_on1_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1750_on1_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1750_on1_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1750_on1_6_2_lemma
theorem DtrLemma42 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : b * (3 - b) = 1 → (3 - b) ^ 2 + b ^ 2 = 7 := by
  intro h
  nlinarith
theorem DtrLemma62 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : b * (3 - b) = 1 → (3 - b) * (3 - b) + b ^ 2 = 7 := by
  intro h
  nlinarith [(@DtrLemma42 a b ha hb h1 h2) h]
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : (b * (3 - b) = 1 → (3 - b) * (3 - b) + b ^ 2 = 7) := @DtrLemma62 a b ha hb h1 h2
#print axioms DtrLemma62
end S2Run_F1750_on1_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1750_on1_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F1750_on1_6_2_lemma.DtrLemma42".toName]
  logInfo ("S2PASS/F1750_on1_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1750_on1_6_3_lemma
theorem DtrLemma63 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : b * (3 - b) = 1 → b ^ 2 + (1 / b) ^ 2 = 7 := by
  intro h
  have hb : b ≠ 0 := by intro hb; rw [hb] at h; norm_num at h
  have hi : 1 / b = 3 - b := by field_simp; nlinarith
  rw [hi]
  nlinarith
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : (b * (3 - b) = 1 → b ^ 2 + (1 / b) ^ 2 = 7) := @DtrLemma63 a b ha hb h1 h2
#print axioms DtrLemma63
end S2Run_F1750_on1_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1750_on1_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1750_on1_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1750_on1_6_4_lemma
theorem DtrLemma64 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : b * (3 - b) = 1 → b ^ 2 + 1 = 3 * b := by
  intro h
  nlinarith
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : (b * (3 - b) = 1 → b ^ 2 + 1 = 3 * b) := @DtrLemma64 a b ha hb h1 h2
#print axioms DtrLemma64
end S2Run_F1750_on1_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1750_on1_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1750_on1_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1750_off0_4_1_lemma
theorem DtrLemma41 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : b * Real.log a = Real.log 2 := by
  have h := congrArg Real.log h2
  simpa [Real.log_rpow ha] using h
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : (b * Real.log a = Real.log 2) := @DtrLemma41 a b ha hb h1 h2
#print axioms DtrLemma41
end S2Run_F1750_off0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1750_off0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1750_off0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1750_off0_4_2_lemma
theorem DtrLemma42 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : b * (3 - b) = 1 := by
  have h1' : a * 2 ^ b = (2 : ℝ) ^ 3 := by
    simpa only [show (8 : ℝ) = 2 ^ 3 by norm_num] using h1
  have haeq : a = 2 ^ (3 - b) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    apply (eq_div_iff (ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) b))).2
    nlinarith
  have hlog : Real.log a = (3 - b) * Real.log 2 := by
    rw [haeq, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hlog2 : Real.log a * b = Real.log 2 := by
    have h := congrArg Real.log h2
    rw [Real.log_rpow ha] at h
    simpa [mul_comm] using h
  have hn : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  rw [hlog] at hlog2
  have hc : b * (3 - b) * Real.log 2 = 1 * Real.log 2 := by nlinarith [hlog2]
  exact mul_right_cancel₀ hn hc
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : (b * (3 - b) = 1) := @DtrLemma42 a b ha hb h1 h2
#print axioms DtrLemma42
end S2Run_F1750_off0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1750_off0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1750_off0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1750_off0_5_2_lemma
theorem DtrLemma52 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : Real.log a * Real.logb 2 a + Real.log 2 * b ^ 2 = 7 * Real.log 2 := by
  have hlog : Real.log a = (3 - b) * Real.log 2 := by
    have h1' : a * 2 ^ b = (2 : ℝ) ^ 3 := by
      simpa only [show (8 : ℝ) = 2 ^ 3 by norm_num] using h1
    have haeq : a = 2 ^ (3 - b) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      apply (eq_div_iff (ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) b))).2
      nlinarith
    rw [haeq, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hlog2 : Real.log a * b = Real.log 2 := by
    have h := congrArg Real.log h2
    rw [Real.log_rpow ha] at h
    simpa [mul_comm] using h
  have hn : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have hrel : b * (3 - b) = 1 := by
    rw [hlog] at hlog2
    have hc : b * (3 - b) * Real.log 2 = 1 * Real.log 2 := by nlinarith [hlog2]
    exact mul_right_cancel₀ hn hc
  have hc : (3 - b) ^ 2 + b ^ 2 = 7 := by nlinarith [hrel]
  rw [Real.logb, hlog]
  field_simp
  nlinarith [hc]
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : (Real.log a * Real.logb 2 a + Real.log 2 * b ^ 2 = 7 * Real.log 2) := @DtrLemma52 a b ha hb h1 h2
#print axioms DtrLemma52
end S2Run_F1750_off0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1750_off0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1750_off0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1750_off0_6_2_lemma
theorem DtrLemma52 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : Real.log a * Real.logb 2 a + Real.log 2 * b ^ 2 = 7 * Real.log 2 := by
  have hlog : Real.log a = (3 - b) * Real.log 2 := by
    have h1' : a * 2 ^ b = (2 : ℝ) ^ 3 := by
      simpa only [show (8 : ℝ) = 2 ^ 3 by norm_num] using h1
    have haeq : a = 2 ^ (3 - b) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      apply (eq_div_iff (ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) b))).2
      nlinarith
    rw [haeq, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hlog2 : Real.log a * b = Real.log 2 := by
    have h := congrArg Real.log h2
    rw [Real.log_rpow ha] at h
    simpa [mul_comm] using h
  have hn : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have hrel : b * (3 - b) = 1 := by
    rw [hlog] at hlog2
    have hc : b * (3 - b) * Real.log 2 = 1 * Real.log 2 := by nlinarith [hlog2]
    exact mul_right_cancel₀ hn hc
  have hc : (3 - b) ^ 2 + b ^ 2 = 7 := by nlinarith [hrel]
  rw [Real.logb, hlog]
  field_simp
  nlinarith [hc]
theorem DtrLemma62 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : Real.log a * Real.logb 2 a + Real.log 2 * b ^ 2 = 7 * Real.log 2 := by
  exact (@DtrLemma52 a b ha hb h1 h2)
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : (Real.log a * Real.logb 2 a + Real.log 2 * b ^ 2 = 7 * Real.log 2) := @DtrLemma62 a b ha hb h1 h2
#print axioms DtrLemma62
end S2Run_F1750_off0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1750_off0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F1750_off0_6_2_lemma.DtrLemma52".toName]
  logInfo ("S2PASS/F1750_off0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1750_on0_4_2_lemma
theorem DtrLemma42 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : b * (3 - b) = 1 := by
  have h1' : a * 2 ^ b = (2 : ℝ) ^ 3 := by
    simpa only [show (8 : ℝ) = 2 ^ 3 by norm_num] using h1
  have haeq : a = 2 ^ (3 - b) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    apply (eq_div_iff (ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) b))).2
    nlinarith
  have hlog : Real.log a = (3 - b) * Real.log 2 := by
    rw [haeq, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hlog2 : Real.log a * b = Real.log 2 := by
    have h := congrArg Real.log h2
    rw [Real.log_rpow ha] at h
    simpa [mul_comm] using h
  have hn : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  rw [hlog] at hlog2
  have hc : b * (3 - b) * Real.log 2 = 1 * Real.log 2 := by nlinarith
  exact mul_right_cancel₀ hn hc
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : (b * (3 - b) = 1) := @DtrLemma42 a b ha hb h1 h2
#print axioms DtrLemma42
end S2Run_F1750_on0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1750_on0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1750_on0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1750_on0_5_1_lemma
theorem DtrLemma51 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : b ^ 2 - 3 * b + 1 = 0 := by
  have hl2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hlog2 : b * Real.log a = Real.log 2 := by
    have h := congrArg Real.log h2
    simpa [Real.log_rpow ha] using h
  have hlog1 : Real.log a + b * Real.log 2 = 3 * Real.log 2 := by
    have h := congrArg Real.log h1
    simpa [Real.log_mul (ne_of_gt ha)
      (ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) b)),
      Real.log_rpow (by norm_num : (0:ℝ) < 2),
      show (8:ℝ) = 2^3 by norm_num, Real.log_pow] using h
  have hla : Real.log a = Real.log 2 / b := by
    apply (eq_div_iff hb.ne').2
    nlinarith [hlog2]
  have hm := congrArg (fun x : ℝ => b * x) hlog1
  rw [hla] at hm
  field_simp [hb.ne'] at hm
  nlinarith [hm, hlog2]
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : (b ^ 2 - 3 * b + 1 = 0) := @DtrLemma51 a b ha hb h1 h2
#print axioms DtrLemma51
end S2Run_F1750_on0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1750_on0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1750_on0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1750_on0_5_2_lemma
theorem DtrLemma52 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : b * (3 - b) = 1 := by
  have h1' : a * 2 ^ b = (2 : ℝ) ^ 3 := by
    simpa only [show (8 : ℝ) = 2 ^ 3 by norm_num] using h1
  have haeq : a = 2 ^ (3 - b) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    apply (eq_div_iff (ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) b))).2
    nlinarith
  have hlog : Real.log a = (3 - b) * Real.log 2 := by
    rw [haeq, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hlog2 : Real.log a * b = Real.log 2 := by
    have h := congrArg Real.log h2
    rw [Real.log_rpow ha] at h
    simpa [mul_comm] using h
  have hn : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  rw [hlog] at hlog2
  have hc : b * (3 - b) * Real.log 2 = 1 * Real.log 2 := by nlinarith
  exact mul_right_cancel₀ hn hc
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : (b * (3 - b) = 1) := @DtrLemma52 a b ha hb h1 h2
#print axioms DtrLemma52
end S2Run_F1750_on0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1750_on0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1750_on0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1750_on0_6_2_lemma
theorem DtrLemma62 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : b * (3 - b) = 1 := by
  have h1' : a * 2 ^ b = (2 : ℝ) ^ 3 := by
    simpa only [show (8 : ℝ) = 2 ^ 3 by norm_num] using h1
  have haeq : a = 2 ^ (3 - b) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    apply (eq_div_iff (ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) b))).2
    nlinarith
  have hlog : Real.log a = (3 - b) * Real.log 2 := by
    rw [haeq, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hlog2 : Real.log a * b = Real.log 2 := by
    have h := congrArg Real.log h2
    rw [Real.log_rpow ha] at h
    simpa [mul_comm] using h
  have hn : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  rw [hlog] at hlog2
  have hc : b * (3 - b) * Real.log 2 = 1 * Real.log 2 := by nlinarith
  exact mul_right_cancel₀ hn hc
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : (b * (3 - b) = 1) := @DtrLemma62 a b ha hb h1 h2
#print axioms DtrLemma62
end S2Run_F1750_on0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1750_on0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1750_on0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1750_on0_6_3_lemma
theorem DtrLemma63 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : b ^ 2 + (1 / b) ^ 2 = 7 := by
  have ht' : 1 + b ^ 2 = b * 3 := by
    have ha_eq : a = 2 ^ (1 / b) := by
      calc
        a = (a ^ b) ^ (1 / b) := by
          rw [one_div, Real.rpow_rpow_inv (le_of_lt ha) hb.ne']
        _ = 2 ^ (1 / b) := by rw [h2]
    have ht := congrArg Real.log h1
    rw [Real.log_mul (ne_of_gt ha)
      (ne_of_gt (Real.rpow_pos_of_pos (by norm_num) b)),
      Real.log_rpow (by norm_num : (0 : ℝ) < 2),
      ha_eq, Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at ht
    have he : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      ring
    rw [he] at ht
    have ht'' := congrArg (fun x : ℝ => x * b) ht
    field_simp [hb.ne'] at ht''
    exact ht''
  have hs : b + 1 / b = 3 := by
    apply mul_right_cancel₀ hb.ne'
    field_simp
    nlinarith [ht']
  have hh := congrArg (fun x : ℝ => x ^ 2) hs
  have hbinv : b * (1 / b) = 1 := by field_simp
  nlinarith [hh, hbinv]
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : (b ^ 2 + (1 / b) ^ 2 = 7) := @DtrLemma63 a b ha hb h1 h2
#print axioms DtrLemma63
end S2Run_F1750_on0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1750_on0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1750_on0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_off4_4_2_lemma
theorem DtrLemma42 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ) := by
  intro x hx a ha b hb
  simp only [Finset.mem_singleton] at ha hb
  subst a
  subst b
  simp only [Finset.mem_singleton]
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ)) := @DtrLemma42 n hn A hA hA1
#print axioms DtrLemma42
end S2Run_F0149_off4_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_off4_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_off4_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_off4_4_4_lemma
theorem DtrLemma44 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ) := by
  intro x hx a ha b hb
  simp only [Finset.mem_singleton] at ha hb
  subst a
  subst b
  simp only [Finset.mem_singleton]
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ)) := @DtrLemma44 n hn A hA hA1
#print axioms DtrLemma44
end S2Run_F0149_off4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_off4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_off4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_off4_5_1_lemma
theorem DtrLemma51 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ (A : Finset ℕ) (a : ℕ), a ∈ A → (∀ x ∈ A, x > 0) → ∃ B ⊆ A, B.Nonempty ∧ ∀ x ∈ B, ∀ y ∈ B, x + y ∉ B := by
  intro A a ha hpos
  refine ⟨{a}, Finset.singleton_subset_iff.mpr ha, Finset.singleton_nonempty a, ?_⟩
  intro x hx y hy hxy
  simp only [Finset.mem_singleton] at hx hy hxy
  subst x
  subst y
  have h : 0 < a := hpos a ha
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ (A : Finset ℕ) (a : ℕ), a ∈ A → (∀ x ∈ A, x > 0) → ∃ B ⊆ A, B.Nonempty ∧ ∀ x ∈ B, ∀ y ∈ B, x + y ∉ B) := @DtrLemma51 n hn A hA hA1
#print axioms DtrLemma51
end S2Run_F0149_off4_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_off4_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_off4_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_off4_5_3_lemma
theorem DtrLemma53 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ A : Finset ℕ, ∀ x ∈ A.filter (fun a => a % 2 = 1), ∀ y ∈ A.filter (fun a => a % 2 = 1), x + y ∉ A.filter (fun a => a % 2 = 1) := by
  intro A x hx y hy hxy
  simp only [Finset.mem_filter] at hx hy hxy
  have hxo := hx.2
  have hyo := hy.2
  have hs := hxy.2
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ A : Finset ℕ, ∀ x ∈ A.filter (fun a => a % 2 = 1), ∀ y ∈ A.filter (fun a => a % 2 = 1), x + y ∉ A.filter (fun a => a % 2 = 1)) := @DtrLemma53 n hn A hA hA1
#print axioms DtrLemma53
end S2Run_F0149_off4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_off4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_off4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_off4_5_4_lemma
theorem DtrLemma54 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ (A : Finset ℕ) (m : ℕ), (∀ x ∈ A, x ≤ m) → (∀ x ∈ A, m / 2 < x) → ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A := by
  intro A m hmax hhalf x hx y hy hxy
  have hx' : m / 2 < x := hhalf x hx
  have hy' : m / 2 < y := hhalf y hy
  have hm : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
  have hsum : m < x + y := by omega
  have hle : x + y ≤ m := hmax (x + y) hxy
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ (A : Finset ℕ) (m : ℕ), (∀ x ∈ A, x ≤ m) → (∀ x ∈ A, m / 2 < x) → ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) := @DtrLemma54 n hn A hA hA1
#print axioms DtrLemma54
end S2Run_F0149_off4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_off4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_off4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_off2_4_2_lemma
theorem DtrLemma42 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ) := by
  intro x hx a ha b hb
  simp only [Finset.mem_singleton] at ha hb
  subst a
  subst b
  simpa using (Nat.ne_of_lt hx).symm
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ)) := @DtrLemma42 n hn A hA hA1
#print axioms DtrLemma42
end S2Run_F0149_off2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_off2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_off2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_off2_4_3_lemma
theorem DtrLemma43 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ) := by
  intro x hx a ha b hb
  simp only [Finset.mem_singleton] at ha hb
  subst a
  subst b
  simp only [Finset.mem_singleton]
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ)) := @DtrLemma43 n hn A hA hA1
#print axioms DtrLemma43
end S2Run_F0149_off2_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_off2_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_off2_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_off2_4_4_lemma
theorem DtrLemma44 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ) := by
  intro x hx a ha b hb
  simp only [Finset.mem_singleton] at ha hb
  subst a
  subst b
  simp only [Finset.mem_singleton, not_true_eq_false]
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ)) := @DtrLemma44 n hn A hA hA1
#print axioms DtrLemma44
end S2Run_F0149_off2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_off2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_off2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_off2_5_1_lemma
theorem DtrLemma51 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, ∀ y : ℕ, x % 3 = 1 → y % 3 = 1 → (x + y) % 3 ≠ 1 := by
  intro x y hx hy
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, ∀ y : ℕ, x % 3 = 1 → y % 3 = 1 → (x + y) % 3 ≠ 1) := @DtrLemma51 n hn A hA hA1
#print axioms DtrLemma51
end S2Run_F0149_off2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_off2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_off2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_off2_5_2_lemma
theorem DtrLemma52 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ) := by
  intro x hx a ha b hb
  simp only [Finset.mem_singleton] at ha hb
  subst a
  subst b
  simpa using (Nat.ne_of_lt hx).symm
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ)) := @DtrLemma52 n hn A hA hA1
#print axioms DtrLemma52
end S2Run_F0149_off2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_off2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_off2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_off2_6_4_lemma
theorem DtrLemma64 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → ∃ B : Finset ℕ, B ⊆ {x} ∧ B.card > ({x} : Finset ℕ).card / 3 ∧ ∀ a ∈ B, ∀ b ∈ B, a + b ∉ B := by
  intro x hx
  refine ⟨{x}, by simp, ?_, ?_⟩
  · simp
  · intro a ha b hb
    simp only [Finset.mem_singleton] at ha hb
    subst a
    subst b
    simp [ne_of_gt hx]
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, 0 < x → ∃ B : Finset ℕ, B ⊆ {x} ∧ B.card > ({x} : Finset ℕ).card / 3 ∧ ∀ a ∈ B, ∀ b ∈ B, a + b ∉ B) := @DtrLemma64 n hn A hA hA1
#print axioms DtrLemma64
end S2Run_F0149_off2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_off2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_off2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_on4_4_1_lemma
theorem DtrLemma41 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ (A : Finset ℕ) (m : ℕ), (∀ x ∈ A, x ≤ m) → m ∈ A → ∀ x ∈ A, m / 2 < x → ∀ y ∈ A, m / 2 < y → x + y ∉ A := by
  intro A m hmax hm x hx hxhalf y hy hyhalf hsum
  have hxm : x ≤ m := hmax x hx
  have hym : y ≤ m := hmax y hy
  have hxpos : 0 < x := by omega
  have hypos : 0 < y := by omega
  have htwo : 2 * x > m := by omega
  have hsumgt : m < x + y := by omega
  have := hmax (x + y) hsum
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ (A : Finset ℕ) (m : ℕ), (∀ x ∈ A, x ≤ m) → m ∈ A → ∀ x ∈ A, m / 2 < x → ∀ y ∈ A, m / 2 < y → x + y ∉ A) := @DtrLemma41 n hn A hA hA1
#print axioms DtrLemma41
end S2Run_F0149_on4_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_on4_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_on4_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_on4_4_4_lemma
theorem DtrLemma44 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → x + x ≠ x := by
  intro x hx
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, 0 < x → x + x ≠ x) := @DtrLemma44 n hn A hA hA1
#print axioms DtrLemma44
end S2Run_F0149_on4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_on4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_on4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_on4_5_4_lemma
theorem DtrLemma54 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ (A : Finset ℕ), (A.filter (fun x => x % 2 = 1)).card > A.card / 3 → ∃ B ⊆ A, B.card > A.card / 3 ∧ ∀ x ∈ B, ∀ y ∈ B, x + y ∉ B := by
  intro A h
  refine ⟨A.filter (fun x => x % 2 = 1), Finset.filter_subset _ _, ?_, ?_⟩
  · simpa using h
  · intro x hx y hy hxy
    have hxodd := (Finset.mem_filter.mp hx).2
    have hyodd := (Finset.mem_filter.mp hy).2
    have hsum := (Finset.mem_filter.mp hxy).2
    have hmod := Nat.add_mod x y 2
    omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ (A : Finset ℕ), (A.filter (fun x => x % 2 = 1)).card > A.card / 3 → ∃ B ⊆ A, B.card > A.card / 3 ∧ ∀ x ∈ B, ∀ y ∈ B, x + y ∉ B) := @DtrLemma54 n hn A hA hA1
#print axioms DtrLemma54
end S2Run_F0149_on4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_on4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_on4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_on4_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ (A : Finset ℕ), (∀ x ∈ A, 0 < x) → ∀ B ⊆ A, (∀ x ∈ B, ∀ y ∈ B, x + y ∉ B) → ∀ C ⊆ B, (∀ x ∈ C, ∀ y ∈ C, x + y ∉ C) := by
  intro A hA B hB hsum C hC x hx y hy hxy
  exact hsum x (hC hx) y (hC hy) (hC hxy)
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ (A : Finset ℕ), (∀ x ∈ A, 0 < x) → ∀ B ⊆ A, (∀ x ∈ B, ∀ y ∈ B, x + y ∉ B) → ∀ C ⊆ B, (∀ x ∈ C, ∀ y ∈ C, x + y ∉ C)) := @DtrLemma62 n hn A hA hA1
#print axioms DtrLemma62
end S2Run_F0149_on4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_on4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_on4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_on4_6_4_lemma
theorem DtrLemma64 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ (A : Finset ℕ) (m : ℕ), (∀ x ∈ A, x ≤ m) → m ∈ A → A.card / 3 < (A.filter (fun x => m / 2 < x)).card → ∃ B ⊆ A, B.card > A.card / 3 ∧ ∀ x ∈ B, ∀ y ∈ B, x + y ∉ B := by
  intro A m hbound hm hcard
  refine ⟨A.filter (fun x => m / 2 < x), Finset.filter_subset _ _, hcard, ?_⟩
  intro x hx y hy hxy
  have hx' := (Finset.mem_filter.mp hx).2
  have hy' := (Finset.mem_filter.mp hy).2
  have hle := hbound (x + y) (Finset.mem_filter.mp hxy).1
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ (A : Finset ℕ) (m : ℕ), (∀ x ∈ A, x ≤ m) → m ∈ A → A.card / 3 < (A.filter (fun x => m / 2 < x)).card → ∃ B ⊆ A, B.card > A.card / 3 ∧ ∀ x ∈ B, ∀ y ∈ B, x + y ∉ B) := @DtrLemma64 n hn A hA hA1
#print axioms DtrLemma64
end S2Run_F0149_on4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_on4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_on4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_on0_4_1_lemma
theorem DtrLemma22 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → x + x ≠ x := by
  intro x hx
  omega
theorem DtrLemma41 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → ∃ B : Finset ℕ, B = {x} ∧ B.card = 1 ∧ ∀ a ∈ B, ∀ b ∈ B, a + b ∉ B := by
  intro x hx
  refine ⟨{x}, rfl, ?_, ?_⟩
  · simp
  · intro a ha b hb
    simp only [Finset.mem_singleton] at ha hb
    subst a
    subst b
    simpa using (@DtrLemma22 n hn A hA hA1) x hx
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, 0 < x → ∃ B : Finset ℕ, B = {x} ∧ B.card = 1 ∧ ∀ a ∈ B, ∀ b ∈ B, a + b ∉ B) := @DtrLemma41 n hn A hA hA1
#print axioms DtrLemma41
end S2Run_F0149_on0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_on0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0149_on0_4_1_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/F0149_on0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_on0_4_4_lemma
theorem DtrLemma44 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ (A : Finset ℕ), (∀ x ∈ A, 0 < x) → ∀ x ∈ A.filter (fun x => x % 2 = 1), ∀ y ∈ A.filter (fun x => x % 2 = 1), x + y ∉ A.filter (fun x => x % 2 = 1) := by
  intro A hA x hx y hy hxy
  have hxodd : x % 2 = 1 := (Finset.mem_filter.mp hx).2
  have hyodd : y % 2 = 1 := (Finset.mem_filter.mp hy).2
  have hsum : (x + y) % 2 = 0 := by omega
  have hmem := (Finset.mem_filter.mp hxy).2
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ (A : Finset ℕ), (∀ x ∈ A, 0 < x) → ∀ x ∈ A.filter (fun x => x % 2 = 1), ∀ y ∈ A.filter (fun x => x % 2 = 1), x + y ∉ A.filter (fun x => x % 2 = 1)) := @DtrLemma44 n hn A hA hA1
#print axioms DtrLemma44
end S2Run_F0149_on0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_on0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_on0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_on0_5_2_lemma
theorem DtrLemma52 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → ∃ B : Finset ℕ, B = {x} ∧ B.card = 1 ∧ ∀ a ∈ B, ∀ b ∈ B, a + b ∉ B := by
  intro x hx
  refine ⟨{x}, rfl, ?_, ?_⟩
  · simp
  · intro a ha b hb
    simp only [Finset.mem_singleton] at ha hb
    subst a
    subst b
    simp only [Finset.mem_singleton]
    omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, 0 < x → ∃ B : Finset ℕ, B = {x} ∧ B.card = 1 ∧ ∀ a ∈ B, ∀ b ∈ B, a + b ∉ B) := @DtrLemma52 n hn A hA hA1
#print axioms DtrLemma52
end S2Run_F0149_on0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_on0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_on0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_on0_5_3_lemma
theorem DtrLemma53 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ) := by
  intro x hx a ha b hb hab
  simp only [Finset.mem_singleton] at ha hb hab
  subst a
  subst b
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ)) := @DtrLemma53 n hn A hA hA1
#print axioms DtrLemma53
end S2Run_F0149_on0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_on0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_on0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_on0_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : n = 2 → ∃ B ⊆ A, B.card > n / 3 ∧ ∀ x ∈ B, ∀ y ∈ B, x + y ∉ B := by
  intro h
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, ?_, ?_⟩
  · simp [h]
  · intro a ha b hb
    simp only [Finset.mem_singleton] at ha hb
    subst a
    subst b
    simp only [Finset.mem_singleton, not_true_eq_false]
    exact fun h => (Nat.ne_of_gt (hA1 x hx)) (by simpa using h)
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (n = 2 → ∃ B ⊆ A, B.card > n / 3 ∧ ∀ x ∈ B, ∀ y ∈ B, x + y ∉ B) := @DtrLemma62 n hn A hA hA1
#print axioms DtrLemma62
end S2Run_F0149_on0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_on0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_on0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_on0_6_3_lemma
theorem DtrLemma63 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ) := by
  intro x hx a ha b hb hab
  simp only [Finset.mem_singleton] at ha hb hab
  subst a
  subst b
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ)) := @DtrLemma63 n hn A hA hA1
#print axioms DtrLemma63
end S2Run_F0149_on0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_on0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_on0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_on0_6_4_lemma
theorem DtrLemma64 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ (A : Finset ℕ), (∀ x ∈ A, 0 < x) → ∀ x ∈ A.filter (fun x => x % 2 = 1), ∀ y ∈ A.filter (fun x => x % 2 = 1), x + y ∉ A.filter (fun x => x % 2 = 1) := by
  intro A hA x hx y hy hxy
  have hxodd : x % 2 = 1 := (Finset.mem_filter.mp hx).2
  have hyodd : y % 2 = 1 := (Finset.mem_filter.mp hy).2
  have hsum : (x + y) % 2 = 0 := by omega
  have hmem : x + y ∈ A.filter (fun z => z % 2 = 1) := hxy
  have := (Finset.mem_filter.mp hmem).2
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ (A : Finset ℕ), (∀ x ∈ A, 0 < x) → ∀ x ∈ A.filter (fun x => x % 2 = 1), ∀ y ∈ A.filter (fun x => x % 2 = 1), x + y ∉ A.filter (fun x => x % 2 = 1)) := @DtrLemma64 n hn A hA hA1
#print axioms DtrLemma64
end S2Run_F0149_on0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_on0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_on0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_off0_4_1_lemma
theorem DtrLemma41 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : n = 2 → ∃ x ∈ A, x > 0 := by
  intro h
  have hne : A.Nonempty := by
    rw [← Finset.card_pos]
    omega
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, hx, by aesop⟩
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (n = 2 → ∃ x ∈ A, x > 0) := @DtrLemma41 n hn A hA hA1
#print axioms DtrLemma41
end S2Run_F0149_off0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_off0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_off0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_off0_4_2_lemma
theorem DtrLemma42 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x y : ℕ, x % 3 = 1 → y % 3 = 1 → (x + y) % 3 ≠ 1 := by
  intro x y hx hy
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x y : ℕ, x % 3 = 1 → y % 3 = 1 → (x + y) % 3 ≠ 1) := @DtrLemma42 n hn A hA hA1
#print axioms DtrLemma42
end S2Run_F0149_off0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_off0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_off0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_off0_4_3_lemma
theorem DtrLemma43 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ (n : ℕ) (A : Finset ℕ), (∀ x ∈ A, x % 2 = 1) → ∀ a ∈ A, ∀ b ∈ A, a + b ∉ A := by
  intro n A h a ha b hb hab
  have hh := h (a + b) hab
  have h1 := h a ha
  have h2 := h b hb
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ (n : ℕ) (A : Finset ℕ), (∀ x ∈ A, x % 2 = 1) → ∀ a ∈ A, ∀ b ∈ A, a + b ∉ A) := @DtrLemma43 n hn A hA hA1
#print axioms DtrLemma43
end S2Run_F0149_off0_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_off0_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_off0_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_off0_5_2_lemma
theorem DtrLemma52 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x y : ℕ, x % 3 = 1 → y % 3 = 1 → (x + y) % 3 ≠ 1 := by
  intro x y hx hy
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x y : ℕ, x % 3 = 1 → y % 3 = 1 → (x + y) % 3 ≠ 1) := @DtrLemma52 n hn A hA hA1
#print axioms DtrLemma52
end S2Run_F0149_off0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_off0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_off0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_off0_5_3_lemma
theorem DtrLemma53 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ (n : ℕ) (A : Finset ℕ), (∀ x ∈ A, x % 2 = 1) → ∀ a ∈ A, ∀ b ∈ A, a + b ∉ A := by
  intro n A h a ha b hb hab
  have hh := h (a + b) hab
  have h1 := h a ha
  have h2 := h b hb
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ (n : ℕ) (A : Finset ℕ), (∀ x ∈ A, x % 2 = 1) → ∀ a ∈ A, ∀ b ∈ A, a + b ∉ A) := @DtrLemma53 n hn A hA hA1
#print axioms DtrLemma53
end S2Run_F0149_off0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_off0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_off0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_off0_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ (A : Finset ℕ) (x : ℕ), x ∈ A → x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by
  intro A x hx
  have h := Nat.mod_lt x (by omega : 0 < 3)
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ (A : Finset ℕ) (x : ℕ), x ∈ A → x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) := @DtrLemma62 n hn A hA hA1
#print axioms DtrLemma62
end S2Run_F0149_off0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_off0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_off0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_off0_6_4_lemma
theorem DtrLemma64 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ) := by
  intro x hx a ha b hb
  simp only [Finset.mem_singleton] at ha hb
  subst a
  subst b
  simp only [Finset.mem_singleton, not_true_eq_false]
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ)) := @DtrLemma64 n hn A hA hA1
#print axioms DtrLemma64
end S2Run_F0149_off0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_off0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_off0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_on1_4_1_lemma
theorem DtrLemma41 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ (A : Finset ℕ) (m : ℕ), A.Nonempty → m ∈ A → (∀ x ∈ A, x ≤ m) → ∀ x ∈ A.filter (fun z => m < 2 * z), ∀ y ∈ A.filter (fun z => m < 2 * z), x + y ∉ A.filter (fun z => m < 2 * z) := by
  intro A m hne hm hmax x hx y hy hxy
  simp only [Finset.mem_filter] at hx hy hxy
  rcases hx with ⟨hxA, hxm⟩
  rcases hy with ⟨hyA, hym⟩
  rcases hxy with ⟨hxyA, hxym⟩
  have hxm' := hmax x hxA
  have hym' := hmax y hyA
  have hsum := hmax (x + y) hxyA
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ (A : Finset ℕ) (m : ℕ), A.Nonempty → m ∈ A → (∀ x ∈ A, x ≤ m) → ∀ x ∈ A.filter (fun z => m < 2 * z), ∀ y ∈ A.filter (fun z => m < 2 * z), x + y ∉ A.filter (fun z => m < 2 * z)) := @DtrLemma41 n hn A hA hA1
#print axioms DtrLemma41
end S2Run_F0149_on1_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_on1_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_on1_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_on1_4_4_lemma
theorem DtrLemma44 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x y : ℕ, x % 2 = 1 → y % 2 = 1 → (x + y) % 2 = 0 := by
  intro x y hx hy
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x y : ℕ, x % 2 = 1 → y % 2 = 1 → (x + y) % 2 = 0) := @DtrLemma44 n hn A hA hA1
#print axioms DtrLemma44
end S2Run_F0149_on1_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_on1_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_on1_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_on1_6_4_lemma
theorem DtrLemma41 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ (A : Finset ℕ) (m : ℕ), A.Nonempty → m ∈ A → (∀ x ∈ A, x ≤ m) → ∀ x ∈ A.filter (fun z => m < 2 * z), ∀ y ∈ A.filter (fun z => m < 2 * z), x + y ∉ A.filter (fun z => m < 2 * z) := by
  intro A m hne hm hmax x hx y hy hxy
  simp only [Finset.mem_filter] at hx hy hxy
  rcases hx with ⟨hxA, hxm⟩
  rcases hy with ⟨hyA, hym⟩
  rcases hxy with ⟨hxyA, hxym⟩
  have hxm' := hmax x hxA
  have hym' := hmax y hyA
  have hsum := hmax (x + y) hxyA
  omega
theorem DtrLemma64 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ (A : Finset ℕ) (m : ℕ), A.Nonempty → m ∈ A → (∀ x ∈ A, x ≤ m) → ∀ x ∈ A.filter (fun z => m < 2 * z), ∀ y ∈ A.filter (fun z => m < 2 * z), x + y ∉ A.filter (fun z => m < 2 * z) := by
  exact (@DtrLemma41 n hn A hA hA1)
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ (A : Finset ℕ) (m : ℕ), A.Nonempty → m ∈ A → (∀ x ∈ A, x ≤ m) → ∀ x ∈ A.filter (fun z => m < 2 * z), ∀ y ∈ A.filter (fun z => m < 2 * z), x + y ∉ A.filter (fun z => m < 2 * z)) := @DtrLemma64 n hn A hA hA1
#print axioms DtrLemma64
end S2Run_F0149_on1_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_on1_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0149_on1_6_4_lemma.DtrLemma41".toName]
  logInfo ("S2PASS/F0149_on1_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_on3_4_1_lemma
theorem DtrLemma41 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : A.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have hc := hA
  rw [h] at hc
  simp at hc
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (A.Nonempty) := @DtrLemma41 n hn A hA hA1
#print axioms DtrLemma41
end S2Run_F0149_on3_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_on3_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_on3_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_on3_4_4_lemma
theorem DtrLemma44 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x y : ℕ, x % 2 = 1 → y % 2 = 1 → (x + y) % 2 = 0 := by
  intro x y hx hy
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x y : ℕ, x % 2 = 1 → y % 2 = 1 → (x + y) % 2 = 0) := @DtrLemma44 n hn A hA hA1
#print axioms DtrLemma44
end S2Run_F0149_on3_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_on3_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_on3_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_on3_5_1_lemma
theorem DtrLemma51 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : A.Nonempty := by
  classical
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have hc := hA
  rw [h] at hc
  simp at hc
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (A.Nonempty) := @DtrLemma51 n hn A hA hA1
#print axioms DtrLemma51
end S2Run_F0149_on3_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_on3_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_on3_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_on3_5_2_lemma
theorem DtrLemma52 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, x % 2 = 0 → 0 < x → 0 < x / 2 := by
  intro x hx hpos
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, x % 2 = 0 → 0 < x → 0 < x / 2) := @DtrLemma52 n hn A hA hA1
#print axioms DtrLemma52
end S2Run_F0149_on3_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_on3_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_on3_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_on3_6_1_lemma
theorem DtrLemma61 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → x + x ≠ x := by
  intro x hx
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, 0 < x → x + x ≠ x) := @DtrLemma61 n hn A hA hA1
#print axioms DtrLemma61
end S2Run_F0149_on3_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_on3_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_on3_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_on2_4_1_lemma
theorem DtrLemma41 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ (A : Finset ℕ) (x : ℕ), x ∈ A → (A.erase x).card + 1 = A.card := by
  intro A x hx
  exact Finset.card_erase_add_one hx
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ (A : Finset ℕ) (x : ℕ), x ∈ A → (A.erase x).card + 1 = A.card) := @DtrLemma41 n hn A hA hA1
#print axioms DtrLemma41
end S2Run_F0149_on2_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_on2_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_on2_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_on2_5_2_lemma
theorem DtrLemma52 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ (A : Finset ℕ), (∀ x ∈ A.filter (fun x => x % 2 = 1), ∀ y ∈ A.filter (fun x => x % 2 = 1), x + y ∉ A.filter (fun x => x % 2 = 1)) := by
  intro A x hx y hy hz
  have hxodd : x % 2 = 1 := (Finset.mem_filter.mp hx).2
  have hyodd : y % 2 = 1 := (Finset.mem_filter.mp hy).2
  have hsum : (x + y) % 2 = 0 := by omega
  have hzodd : (x + y) % 2 = 1 := (Finset.mem_filter.mp hz).2
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ (A : Finset ℕ), (∀ x ∈ A.filter (fun x => x % 2 = 1), ∀ y ∈ A.filter (fun x => x % 2 = 1), x + y ∉ A.filter (fun x => x % 2 = 1))) := @DtrLemma52 n hn A hA hA1
#print axioms DtrLemma52
end S2Run_F0149_on2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_on2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_on2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_on2_5_3_lemma
theorem DtrLemma53 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ r : ℕ, r % 3 = 1 → ∀ a ∈ (Finset.filter (fun x : ℕ => x % 3 = 1) A), ∀ b ∈ (Finset.filter (fun x : ℕ => x % 3 = 1) A), a + b ∉ (Finset.filter (fun x : ℕ => x % 3 = 1) A) := by
  intro r hr a ha b hb hab
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  have hsum := (Finset.mem_filter.mp hab).2
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ r : ℕ, r % 3 = 1 → ∀ a ∈ (Finset.filter (fun x : ℕ => x % 3 = 1) A), ∀ b ∈ (Finset.filter (fun x : ℕ => x % 3 = 1) A), a + b ∉ (Finset.filter (fun x : ℕ => x % 3 = 1) A)) := @DtrLemma53 n hn A hA hA1
#print axioms DtrLemma53
end S2Run_F0149_on2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_on2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_on2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_on2_5_4_lemma
theorem DtrLemma54 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x y : ℕ, x % 2 = 1 → y % 2 = 1 → (x + y) % 2 = 0 := by
  intro x y hx hy
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x y : ℕ, x % 2 = 1 → y % 2 = 1 → (x + y) % 2 = 0) := @DtrLemma54 n hn A hA hA1
#print axioms DtrLemma54
end S2Run_F0149_on2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_on2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_on2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_on2_6_1_lemma
theorem DtrLemma61 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ (A : Finset ℕ), (A.filter (fun x => x % 2 = 1)).card + (A.filter (fun x => x % 2 = 0)).card = A.card := by
  intro A
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
      by_cases h : a % 2 = 1
      · have h0 : a % 2 ≠ 0 := by omega
        simp [Finset.filter_insert, h, h0, ha, ih]
        omega
      · have h0 : a % 2 = 0 := by omega
        simp [Finset.filter_insert, h, h0, ha, ih]
        omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ (A : Finset ℕ), (A.filter (fun x => x % 2 = 1)).card + (A.filter (fun x => x % 2 = 0)).card = A.card) := @DtrLemma61 n hn A hA hA1
#print axioms DtrLemma61
end S2Run_F0149_on2_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_on2_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_on2_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_on2_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ (A : Finset ℕ), (∀ x ∈ A.filter (fun x => x % 2 = 1), ∀ y ∈ A.filter (fun x => x % 2 = 1), x + y ∉ A.filter (fun x => x % 2 = 1)) := by
  intro A x hx y hy hz
  have hxodd : x % 2 = 1 := (Finset.mem_filter.mp hx).2
  have hyodd : y % 2 = 1 := (Finset.mem_filter.mp hy).2
  have hsum : (x + y) % 2 = 0 := by omega
  have hzodd : (x + y) % 2 = 1 := (Finset.mem_filter.mp hz).2
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ (A : Finset ℕ), (∀ x ∈ A.filter (fun x => x % 2 = 1), ∀ y ∈ A.filter (fun x => x % 2 = 1), x + y ∉ A.filter (fun x => x % 2 = 1))) := @DtrLemma62 n hn A hA hA1
#print axioms DtrLemma62
end S2Run_F0149_on2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_on2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_on2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_on2_6_3_lemma
theorem DtrLemma63 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ (A : Finset ℕ) (m : ℕ), (∀ x ∈ A, x ≤ m) → (∀ x ∈ A.filter (fun x => m < 2 * x), ∀ y ∈ A.filter (fun x => m < 2 * x), x + y ∉ A.filter (fun x => m < 2 * x)) := by
  intro A m hm x hx y hy hxy
  have hx' : m < 2 * x := (Finset.mem_filter.mp hx).2
  have hy' : m < 2 * y := (Finset.mem_filter.mp hy).2
  have hle : x + y ≤ m := hm (x + y) (Finset.mem_filter.mp hxy).1
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ (A : Finset ℕ) (m : ℕ), (∀ x ∈ A, x ≤ m) → (∀ x ∈ A.filter (fun x => m < 2 * x), ∀ y ∈ A.filter (fun x => m < 2 * x), x + y ∉ A.filter (fun x => m < 2 * x))) := @DtrLemma63 n hn A hA hA1
#print axioms DtrLemma63
end S2Run_F0149_on2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_on2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_on2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_on2_6_4_lemma
theorem DtrLemma64 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ (A : Finset ℕ) (x : ℕ), x ∈ A → x ∉ A.erase x := by
  intro A x hx
  simp
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ (A : Finset ℕ) (x : ℕ), x ∈ A → x ∉ A.erase x) := @DtrLemma64 n hn A hA hA1
#print axioms DtrLemma64
end S2Run_F0149_on2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_on2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_on2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_roff2_5_1_lemma
theorem DtrLemma51 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ) := by
  intro x hx a ha b hb
  simp only [Finset.mem_singleton] at ha hb
  subst a
  subst b
  simp only [Finset.mem_singleton]
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ)) := @DtrLemma51 n hn A hA hA1
#print axioms DtrLemma51
end S2Run_F0149_roff2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_roff2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_roff2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_roff2_5_3_lemma
theorem DtrLemma53 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ (A : Finset ℕ), (∀ x ∈ A, 0 < x) → (∀ a ∈ A.filter (fun x => x % 2 = 1), ∀ b ∈ A.filter (fun x => x % 2 = 1), a + b ∉ A.filter (fun x => x % 2 = 1)) := by
  intro A hA a ha b hb hab
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  have hsum := Nat.mod_add_mod a b 2
  have hmod : (a + b) % 2 = 0 := by omega
  have hne : (a + b) % 2 ≠ 1 := by omega
  exact hne ((Finset.mem_filter.mp hab).2)
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ (A : Finset ℕ), (∀ x ∈ A, 0 < x) → (∀ a ∈ A.filter (fun x => x % 2 = 1), ∀ b ∈ A.filter (fun x => x % 2 = 1), a + b ∉ A.filter (fun x => x % 2 = 1))) := @DtrLemma53 n hn A hA hA1
#print axioms DtrLemma53
end S2Run_F0149_roff2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_roff2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_roff2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_roff2_5_4_lemma
theorem DtrLemma54 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x y : ℕ, x % 2 = 1 → y % 2 = 1 → (x + y) % 2 = 0 := by
  intro x y hx hy
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x y : ℕ, x % 2 = 1 → y % 2 = 1 → (x + y) % 2 = 0) := @DtrLemma54 n hn A hA hA1
#print axioms DtrLemma54
end S2Run_F0149_roff2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_roff2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_roff2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_roff2_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → x + x ≠ x := by
  intro x hx
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, 0 < x → x + x ≠ x) := @DtrLemma62 n hn A hA hA1
#print axioms DtrLemma62
end S2Run_F0149_roff2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_roff2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_roff2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_roff4_4_3_lemma
theorem DtrLemma43 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ) := by
  intro x hx a ha b hb
  simp only [Finset.mem_singleton] at ha hb
  subst a
  subst b
  simp only [Finset.mem_singleton]
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ)) := @DtrLemma43 n hn A hA hA1
#print axioms DtrLemma43
end S2Run_F0149_roff4_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_roff4_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_roff4_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_roff4_5_2_lemma
theorem DtrLemma52 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ a b : ℕ, 0 < b → a + b ≠ a := by
  intro a b hb
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ a b : ℕ, 0 < b → a + b ≠ a) := @DtrLemma52 n hn A hA hA1
#print axioms DtrLemma52
end S2Run_F0149_roff4_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_roff4_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_roff4_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_roff4_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ s : Finset ℕ, s.card ≤ 3 * (s.card - s.card / 3) := by
  intro s
  have h := Nat.div_le_self s.card 3
  have h' := Nat.mod_lt s.card (by decide : 0 < 3)
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ s : Finset ℕ, s.card ≤ 3 * (s.card - s.card / 3)) := @DtrLemma62 n hn A hA hA1
#print axioms DtrLemma62
end S2Run_F0149_roff4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_roff4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_roff4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_roff4_6_4_lemma
theorem DtrLemma64 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → x + x ≠ x := by
  intro x hx
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, 0 < x → x + x ≠ x) := @DtrLemma64 n hn A hA hA1
#print axioms DtrLemma64
end S2Run_F0149_roff4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_roff4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_roff4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_ron3_4_1_lemma
theorem DtrLemma41 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ) := by
  intro x hx a ha b hb
  simp only [Finset.mem_singleton] at ha hb
  subst a
  subst b
  simp only [Finset.mem_singleton]
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ)) := @DtrLemma41 n hn A hA hA1
#print axioms DtrLemma41
end S2Run_F0149_ron3_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_ron3_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_ron3_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_ron3_4_2_lemma
theorem DtrLemma42 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ (A : Finset ℕ) (m : ℕ), (∀ x ∈ A, x ≤ m) → ∀ x ∈ A.filter (fun x => m / 2 < x), ∀ y ∈ A.filter (fun x => m / 2 < x), x + y ∉ A.filter (fun x => m / 2 < x) := by
  intro A m hm x hx y hy hxy
  have hxm : x ≤ m := hm x (Finset.mem_filter.mp hx).1
  have hym : y ≤ m := hm y (Finset.mem_filter.mp hy).1
  have hx' : m / 2 < x := (Finset.mem_filter.mp hx).2
  have hy' : m / 2 < y := (Finset.mem_filter.mp hy).2
  have hsum : m < x + y := by omega
  have hle : x + y ≤ m := hm (x + y) (Finset.mem_filter.mp hxy).1
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ (A : Finset ℕ) (m : ℕ), (∀ x ∈ A, x ≤ m) → ∀ x ∈ A.filter (fun x => m / 2 < x), ∀ y ∈ A.filter (fun x => m / 2 < x), x + y ∉ A.filter (fun x => m / 2 < x)) := @DtrLemma42 n hn A hA hA1
#print axioms DtrLemma42
end S2Run_F0149_ron3_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_ron3_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_ron3_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_ron3_4_3_lemma
theorem DtrLemma43 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ m : ℕ, ∀ x ∈ (Finset.Ioc (m / 2) m), ∀ y ∈ (Finset.Ioc (m / 2) m), x + y ∉ (Finset.Ioc (m / 2) m) := by
  intro m x hx y hy hz
  simp only [Finset.mem_Ioc] at hx hy hz
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ m : ℕ, ∀ x ∈ (Finset.Ioc (m / 2) m), ∀ y ∈ (Finset.Ioc (m / 2) m), x + y ∉ (Finset.Ioc (m / 2) m)) := @DtrLemma43 n hn A hA hA1
#print axioms DtrLemma43
end S2Run_F0149_ron3_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_ron3_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_ron3_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_ron3_5_3_lemma
theorem DtrLemma53 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ n : ℕ, n ≥ 2 → n - 3 < n := by
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ n : ℕ, n ≥ 2 → n - 3 < n) := @DtrLemma53 n hn A hA hA1
#print axioms DtrLemma53
end S2Run_F0149_ron3_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_ron3_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_ron3_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_ron0_4_1_lemma
theorem DtrLemma23 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ) := by
  intro x hx a ha b hb
  simp only [Finset.mem_singleton] at ha hb ⊢
  subst a
  subst b
  omega
theorem DtrLemma41 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ) := by
  exact (@DtrLemma23 n hn A hA hA1)
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ)) := @DtrLemma41 n hn A hA hA1
#print axioms DtrLemma41
end S2Run_F0149_ron0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_ron0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0149_ron0_4_1_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F0149_ron0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_ron0_4_3_lemma
theorem DtrLemma43 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → ∀ a ∈ ({x, 2 * x + 1} : Finset ℕ), ∀ b ∈ ({x, 2 * x + 1} : Finset ℕ), a + b ∉ ({x, 2 * x + 1} : Finset ℕ) := by
  intro x hx a ha b hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] <;> omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, 0 < x → ∀ a ∈ ({x, 2 * x + 1} : Finset ℕ), ∀ b ∈ ({x, 2 * x + 1} : Finset ℕ), a + b ∉ ({x, 2 * x + 1} : Finset ℕ)) := @DtrLemma43 n hn A hA hA1
#print axioms DtrLemma43
end S2Run_F0149_ron0_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_ron0_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_ron0_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_ron0_5_1_lemma
theorem DtrLemma51 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ (C : Finset ℕ), (∀ a ∈ C, ∀ b ∈ C, a + b ∉ C) → ∀ a ∈ C.image (fun x => 2 * x), ∀ b ∈ C.image (fun x => 2 * x), a + b ∉ C.image (fun x => 2 * x) := by
  intro C hC a ha b hb hab
  simp only [Finset.mem_image] at ha hb hab
  rcases ha with ⟨x, hx, rfl⟩
  rcases hb with ⟨y, hy, rfl⟩
  rcases hab with ⟨z, hz, heq⟩
  apply hC x hx y hy
  have hxyz : x + y = z := by omega
  simpa [hxyz]
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ (C : Finset ℕ), (∀ a ∈ C, ∀ b ∈ C, a + b ∉ C) → ∀ a ∈ C.image (fun x => 2 * x), ∀ b ∈ C.image (fun x => 2 * x), a + b ∉ C.image (fun x => 2 * x)) := @DtrLemma51 n hn A hA hA1
#print axioms DtrLemma51
end S2Run_F0149_ron0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_ron0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_ron0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_ron0_5_4_lemma
theorem DtrLemma54 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x y z : ℕ, x % 3 = 1 → y % 3 = 1 → z % 3 = 1 → x + y ≠ z := by
  intro x y z hx hy hz h
  have h' : (x + y) % 3 = 1 := by simpa [h] using hz
  have hx' : x % 3 = 1 := hx
  have hy' : y % 3 = 1 := hy
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x y z : ℕ, x % 3 = 1 → y % 3 = 1 → z % 3 = 1 → x + y ≠ z) := @DtrLemma54 n hn A hA hA1
#print axioms DtrLemma54
end S2Run_F0149_ron0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_ron0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_ron0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_ron0_6_3_lemma
theorem DtrLemma63 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x y z : ℕ, x % 3 = 1 → y % 3 = 1 → z % 3 = 1 → x + y ≠ z := by
  intro x y z hx hy hz
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x y z : ℕ, x % 3 = 1 → y % 3 = 1 → z % 3 = 1 → x + y ≠ z) := @DtrLemma63 n hn A hA hA1
#print axioms DtrLemma63
end S2Run_F0149_ron0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_ron0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_ron0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_ron0_6_4_lemma
theorem DtrLemma64 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ) := by
  intro x hx a ha b hb
  simp only [Finset.mem_singleton] at ha hb
  subst a
  subst b
  simp only [Finset.mem_singleton]
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ)) := @DtrLemma64 n hn A hA hA1
#print axioms DtrLemma64
end S2Run_F0149_ron0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_ron0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_ron0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_roff0_4_1_lemma
theorem DtrLemma41 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ A : Finset ℕ, (∀ x ∈ A, x % 2 = 1) → (∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) := by
  intro A hodd x hx y hy hsum
  have h := hodd x hx
  have h' := hodd y hy
  have h'' := hodd (x + y) hsum
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ A : Finset ℕ, (∀ x ∈ A, x % 2 = 1) → (∀ x ∈ A, ∀ y ∈ A, x + y ∉ A)) := @DtrLemma41 n hn A hA hA1
#print axioms DtrLemma41
end S2Run_F0149_roff0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_roff0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_roff0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_roff0_5_3_lemma
theorem DtrLemma53 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ (A : Finset ℕ) (z x y : ℕ), x ∈ A.erase z → y ∈ A.erase z → x + y ∈ A.erase z → x + y ≠ z := by
  intro A z x y hx hy hxy
  exact (Finset.mem_erase.mp hxy).1
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ (A : Finset ℕ) (z x y : ℕ), x ∈ A.erase z → y ∈ A.erase z → x + y ∈ A.erase z → x + y ≠ z) := @DtrLemma53 n hn A hA hA1
#print axioms DtrLemma53
end S2Run_F0149_roff0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_roff0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_roff0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_ron1_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ) := by
  intro x hx a ha b hb
  simp only [Finset.mem_singleton] at ha hb
  subst a
  subst b
  simp only [Finset.mem_singleton]
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ)) := @DtrLemma62 n hn A hA hA1
#print axioms DtrLemma62
end S2Run_F0149_ron1_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_ron1_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_ron1_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_ron4_4_1_lemma
theorem DtrLemma41 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → x + x ≠ x := by
  intro x hx
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, 0 < x → x + x ≠ x) := @DtrLemma41 n hn A hA hA1
#print axioms DtrLemma41
end S2Run_F0149_ron4_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_ron4_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_ron4_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_ron4_4_3_lemma
theorem DtrLemma43 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x y : ℕ, 0 < x → 0 < y → x ≠ y → ∃ B : Finset ℕ, B ⊆ {x, y} ∧ B.card > 2 / 3 ∧ ∀ a ∈ B, ∀ b ∈ B, a + b ∉ B := by
  intro x y hx hy hxy
  refine ⟨{x}, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro a ha b hb
    simp only [Finset.mem_singleton] at ha hb
    subst a
    subst b
    simp only [Finset.mem_singleton]
    omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x y : ℕ, 0 < x → 0 < y → x ≠ y → ∃ B : Finset ℕ, B ⊆ {x, y} ∧ B.card > 2 / 3 ∧ ∀ a ∈ B, ∀ b ∈ B, a + b ∉ B) := @DtrLemma43 n hn A hA hA1
#print axioms DtrLemma43
end S2Run_F0149_ron4_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_ron4_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_ron4_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_ron4_4_4_lemma
theorem DtrLemma44 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x y : ℕ, x % 2 = 1 → y % 2 = 1 → (x + y) % 2 = 0 := by
  intro x y hx hy
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x y : ℕ, x % 2 = 1 → y % 2 = 1 → (x + y) % 2 = 0) := @DtrLemma44 n hn A hA hA1
#print axioms DtrLemma44
end S2Run_F0149_ron4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_ron4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_ron4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_ron4_5_4_lemma
theorem DtrLemma54 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ (A : Finset ℕ), (∀ x ∈ A, x % 2 = 1) → ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A := by
  intro A hA x hx y hy hxy
  have h := hA (x + y) hxy
  have hx' := hA x hx
  have hy' := hA y hy
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ (A : Finset ℕ), (∀ x ∈ A, x % 2 = 1) → ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) := @DtrLemma54 n hn A hA hA1
#print axioms DtrLemma54
end S2Run_F0149_ron4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_ron4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_ron4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_ron4_6_1_lemma
theorem DtrLemma61 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ) := by
  intro x hx a ha b hb hab
  simp only [Finset.mem_singleton] at ha hb
  subst a
  subst b
  have hne : x + x ≠ x := by omega
  exact hne (by simpa using hab)
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ)) := @DtrLemma61 n hn A hA hA1
#print axioms DtrLemma61
end S2Run_F0149_ron4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_ron4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_ron4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_ron2_4_1_lemma
theorem DtrLemma41 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → ({x} : Finset ℕ).card > 0 / 3 ∧ ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ) := by
  intro x hx
  constructor
  · simp
  · intro a ha b hb
    simp only [Finset.mem_singleton] at ha hb
    subst a
    subst b
    simp only [Finset.mem_singleton]
    omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, 0 < x → ({x} : Finset ℕ).card > 0 / 3 ∧ ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ)) := @DtrLemma41 n hn A hA hA1
#print axioms DtrLemma41
end S2Run_F0149_ron2_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_ron2_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_ron2_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_ron2_5_1_lemma
theorem DtrLemma51 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ (A : Finset ℕ), (∀ x ∈ A, x % 2 = 1) → ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A := by
  intro A hodd x hx y hy hsum
  have hx1 := hodd x hx
  have hy1 := hodd y hy
  have h2 := Nat.add_mod x y 2
  rw [hx1, hy1] at h2
  have hz := hodd (x + y) hsum
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ (A : Finset ℕ), (∀ x ∈ A, x % 2 = 1) → ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) := @DtrLemma51 n hn A hA hA1
#print axioms DtrLemma51
end S2Run_F0149_ron2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_ron2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_ron2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_ron2_5_3_lemma
theorem DtrLemma53 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ (A : Finset ℕ), A.Nonempty → ∀ m ∈ A, (∀ x ∈ A, x ≤ m) → ∀ x ∈ A.filter (fun a => m / 2 < a), ∀ y ∈ A.filter (fun a => m / 2 < a), x + y ∉ A.filter (fun a => m / 2 < a) := by
  intro A hne m hm hmax x hx y hy hxy
  simp only [Finset.mem_filter] at hx hy hxy
  have hxm : x ≤ m := hmax x hx.1
  have hym : y ≤ m := hmax y hy.1
  have hle : x + y ≤ m := hmax (x + y) hxy.1
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ (A : Finset ℕ), A.Nonempty → ∀ m ∈ A, (∀ x ∈ A, x ≤ m) → ∀ x ∈ A.filter (fun a => m / 2 < a), ∀ y ∈ A.filter (fun a => m / 2 < a), x + y ∉ A.filter (fun a => m / 2 < a)) := @DtrLemma53 n hn A hA hA1
#print axioms DtrLemma53
end S2Run_F0149_ron2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_ron2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_ron2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_ron2_6_4_lemma
theorem DtrLemma64 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ (n : ℕ) (A : Finset ℕ), A.card = n → n / 3 < (A.filter (fun x => x % 2 = 1)).card → ∃ B ⊆ A, B.card > n / 3 ∧ ∀ x ∈ B, ∀ y ∈ B, x + y ∉ B := by
  intro n A hA hodd
  refine ⟨A.filter (fun x => x % 2 = 1), Finset.filter_subset _ _, hodd, ?_⟩
  intro x hx y hy hxy
  have hxodd := (Finset.mem_filter.mp hx).2
  have hyodd := (Finset.mem_filter.mp hy).2
  have hsum := (Finset.mem_filter.mp hxy).2
  have hmod : (x + y) % 2 = 0 := by omega
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ (n : ℕ) (A : Finset ℕ), A.card = n → n / 3 < (A.filter (fun x => x % 2 = 1)).card → ∃ B ⊆ A, B.card > n / 3 ∧ ∀ x ∈ B, ∀ y ∈ B, x + y ∉ B) := @DtrLemma64 n hn A hA hA1
#print axioms DtrLemma64
end S2Run_F0149_ron2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_ron2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_ron2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_on0_6_4_lemma
theorem DtrLemma64 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by
  exact Nat.zero_le 1
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (0 ≤ 1) := @DtrLemma64 m n hmpos hnpos hdiv
#print axioms DtrLemma64
end S2Run_F0143_on0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_on0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_on0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_off2_6_4_lemma
theorem DtrLemma64 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : Nat.Coprime 2 3 := by
  decide
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (Nat.Coprime 2 3) := @DtrLemma64 m n hmpos hnpos hdiv
#print axioms DtrLemma64
end S2Run_F0143_off2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_off2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_off2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_off4_5_1_lemma
theorem DtrLemma51 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : ∀ a b : ℕ, 0 < Nat.gcd a b → Nat.Coprime (a / Nat.gcd a b) (b / Nat.gcd a b) := by
  intro a b hg
  exact Nat.coprime_div_gcd_div_gcd hg
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (∀ a b : ℕ, 0 < Nat.gcd a b → Nat.Coprime (a / Nat.gcd a b) (b / Nat.gcd a b)) := @DtrLemma51 m n hmpos hnpos hdiv
#print axioms DtrLemma51
end S2Run_F0143_off4_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_off4_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_off4_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_off4_5_3_lemma
theorem DtrLemma53 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by
  norm_num
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (0 ≤ 1) := @DtrLemma53 m n hmpos hnpos hdiv
#print axioms DtrLemma53
end S2Run_F0143_off4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_off4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_off4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_off0_4_4_lemma
theorem DtrLemma44 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by
  norm_num
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (0 ≤ 1) := @DtrLemma44 m n hmpos hnpos hdiv
#print axioms DtrLemma44
end S2Run_F0143_off0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_off0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_off0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_off0_5_4_lemma
theorem DtrLemma54 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by
  norm_num
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (0 ≤ 1) := @DtrLemma54 m n hmpos hnpos hdiv
#print axioms DtrLemma54
end S2Run_F0143_off0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_off0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_off0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_off0_6_2_lemma
theorem DtrLemma32 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : ∀ a b : ℕ, Nat.Coprime a b → a ∣ b ^ 2 → a = 1 := by
  intro a b hc hd
  apply hc.eq_one_of_dvd
  exact hc.dvd_of_dvd_mul_left (by simpa [pow_two] using hd)
theorem DtrLemma62 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : ∀ a b : ℕ, Nat.Coprime a b → a ∣ b ^ 2 → a = 1 := by
  exact (@DtrLemma32 m n hmpos hnpos hdiv)
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (∀ a b : ℕ, Nat.Coprime a b → a ∣ b ^ 2 → a = 1) := @DtrLemma62 m n hmpos hnpos hdiv
#print axioms DtrLemma62
end S2Run_F0143_off0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_off0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0143_off0_6_2_lemma.DtrLemma32".toName]
  logInfo ("S2PASS/F0143_off0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_off0_6_4_lemma
theorem DtrLemma64 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by
  exact Nat.zero_le 1
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (0 ≤ 1) := @DtrLemma64 m n hmpos hnpos hdiv
#print axioms DtrLemma64
end S2Run_F0143_off0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_off0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_off0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_on2_5_4_lemma
theorem DtrLemma54 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : ∀ x : ℤ, 0 < x → 0 < x.toNat := by
  intro x hx
  have h := Int.toNat_of_nonneg hx.le
  omega
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (∀ x : ℤ, 0 < x → 0 < x.toNat) := @DtrLemma54 m n hmpos hnpos hdiv
#print axioms DtrLemma54
end S2Run_F0143_on2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_on2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_on2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_on2_6_4_lemma
theorem DtrLemma64 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : ∀ x : ℤ, 0 < x → 0 < x.toNat := by
  intro x hx
  have h := Int.toNat_of_nonneg hx.le
  omega
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (∀ x : ℤ, 0 < x → 0 < x.toNat) := @DtrLemma64 m n hmpos hnpos hdiv
#print axioms DtrLemma64
end S2Run_F0143_on2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_on2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_on2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_on1_4_4_lemma
theorem DtrLemma44 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by
  norm_num
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (0 ≤ 1) := @DtrLemma44 m n hmpos hnpos hdiv
#print axioms DtrLemma44
end S2Run_F0143_on1_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_on1_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_on1_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_on1_5_1_lemma
theorem DtrLemma51 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : ∀ a b : ℕ, Nat.Coprime a b → a ∣ b ^ 2 → a = 1 := by
  intro a b hab ha
  exact (hab.pow_right 2).eq_one_of_dvd ha
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (∀ a b : ℕ, Nat.Coprime a b → a ∣ b ^ 2 → a = 1) := @DtrLemma51 m n hmpos hnpos hdiv
#print axioms DtrLemma51
end S2Run_F0143_on1_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_on1_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_on1_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_on1_5_4_lemma
theorem DtrLemma54 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by
  norm_num
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (0 ≤ 1) := @DtrLemma54 m n hmpos hnpos hdiv
#print axioms DtrLemma54
end S2Run_F0143_on1_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_on1_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_on1_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_roff2_5_1_lemma
theorem DtrLemma51 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by
  omega
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (0 ≤ 1) := @DtrLemma51 m n hmpos hnpos hdiv
#print axioms DtrLemma51
end S2Run_F0143_roff2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_roff2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_roff2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_roff2_5_2_lemma
theorem DtrLemma52 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by
  norm_num
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (0 ≤ 1) := @DtrLemma52 m n hmpos hnpos hdiv
#print axioms DtrLemma52
end S2Run_F0143_roff2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_roff2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_roff2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_roff2_5_4_lemma
theorem DtrLemma54 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by
  norm_num
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (0 ≤ 1) := @DtrLemma54 m n hmpos hnpos hdiv
#print axioms DtrLemma54
end S2Run_F0143_roff2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_roff2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_roff2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_roff2_6_1_lemma
theorem DtrLemma61 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by
  exact Nat.zero_le 1
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (0 ≤ 1) := @DtrLemma61 m n hmpos hnpos hdiv
#print axioms DtrLemma61
end S2Run_F0143_roff2_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_roff2_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_roff2_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_roff2_6_2_lemma
theorem DtrLemma62 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by
  exact Nat.zero_le 1
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (0 ≤ 1) := @DtrLemma62 m n hmpos hnpos hdiv
#print axioms DtrLemma62
end S2Run_F0143_roff2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_roff2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_roff2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_roff2_6_4_lemma
theorem DtrLemma64 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by
  exact Nat.zero_le 1
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (0 ≤ 1) := @DtrLemma64 m n hmpos hnpos hdiv
#print axioms DtrLemma64
end S2Run_F0143_roff2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_roff2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_roff2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_ron0_6_2_lemma
theorem DtrLemma32 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : ∀ a b : ℕ, Nat.Coprime a b → a ∣ b ^ 2 → a = 1 := by
  intro a b hc hd
  apply hc.eq_one_of_dvd
  exact hc.dvd_of_dvd_mul_left (by simpa [pow_two] using hd)
theorem DtrLemma62 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : ∀ a b : ℕ, Nat.Coprime a b → a ∣ b ^ 2 → a = 1 := by
  exact (@DtrLemma32 m n hmpos hnpos hdiv)
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (∀ a b : ℕ, Nat.Coprime a b → a ∣ b ^ 2 → a = 1) := @DtrLemma62 m n hmpos hnpos hdiv
#print axioms DtrLemma62
end S2Run_F0143_ron0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_ron0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0143_ron0_6_2_lemma.DtrLemma32".toName]
  logInfo ("S2PASS/F0143_ron0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_ron4_4_1_lemma
theorem DtrLemma41 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : ∀ a b : ℕ, a.Coprime b → a ∣ b ^ 2 → a ∣ b := by
  intro a b hc ha
  exact (Nat.Coprime.dvd_mul_right hc).mp (by simpa [pow_two] using ha)
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (∀ a b : ℕ, a.Coprime b → a ∣ b ^ 2 → a ∣ b) := @DtrLemma41 m n hmpos hnpos hdiv
#print axioms DtrLemma41
end S2Run_F0143_ron4_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_ron4_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_ron4_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_ron4_5_3_lemma
theorem DtrLemma41 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : ∀ a b : ℕ, a.Coprime b → a ∣ b ^ 2 → a ∣ b := by
  intro a b hc ha
  exact (Nat.Coprime.dvd_mul_right hc).mp (by simpa [pow_two] using ha)
theorem DtrLemma53 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : ∀ a b : ℕ, Nat.Coprime a b → a ∣ b ^ 2 → a ∣ b := by
  intro a b hc hd
  exact (@DtrLemma41 m n hmpos hnpos hdiv) a b hc hd
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (∀ a b : ℕ, Nat.Coprime a b → a ∣ b ^ 2 → a ∣ b) := @DtrLemma53 m n hmpos hnpos hdiv
#print axioms DtrLemma53
end S2Run_F0143_ron4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_ron4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0143_ron4_5_3_lemma.DtrLemma41".toName]
  logInfo ("S2PASS/F0143_ron4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_ron4_5_4_lemma
theorem DtrLemma41 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : ∀ a b : ℕ, a.Coprime b → a ∣ b ^ 2 → a ∣ b := by
  intro a b hc ha
  exact (Nat.Coprime.dvd_mul_right hc).mp (by simpa [pow_two] using ha)
theorem DtrLemma54 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : ∀ a b : ℕ, Nat.Coprime a b → a ∣ b ^ 2 → a ∣ b := by
  exact (@DtrLemma41 m n hmpos hnpos hdiv)
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (∀ a b : ℕ, Nat.Coprime a b → a ∣ b ^ 2 → a ∣ b) := @DtrLemma54 m n hmpos hnpos hdiv
#print axioms DtrLemma54
end S2Run_F0143_ron4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_ron4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0143_ron4_5_4_lemma.DtrLemma41".toName]
  logInfo ("S2PASS/F0143_ron4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_ron4_6_1_lemma
theorem DtrLemma41 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : ∀ a b : ℕ, a.Coprime b → a ∣ b ^ 2 → a ∣ b := by
  intro a b hc ha
  exact (Nat.Coprime.dvd_mul_right hc).mp (by simpa [pow_two] using ha)
theorem DtrLemma61 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : ∀ a b : ℕ, a.Coprime b → a ∣ b ^ 2 → a ∣ b := by
  exact (@DtrLemma41 m n hmpos hnpos hdiv)
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (∀ a b : ℕ, a.Coprime b → a ∣ b ^ 2 → a ∣ b) := @DtrLemma61 m n hmpos hnpos hdiv
#print axioms DtrLemma61
end S2Run_F0143_ron4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_ron4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0143_ron4_6_1_lemma.DtrLemma41".toName]
  logInfo ("S2PASS/F0143_ron4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_ron4_6_3_lemma
theorem DtrLemma63 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : ∀ a b : ℕ, Nat.Coprime a b → a ∣ b → a = 1 := by
  intro a b hc ha
  apply Nat.dvd_one.mp
  have h : a ∣ Nat.gcd a b := Nat.dvd_gcd (dvd_refl a) ha
  simpa [hc.gcd_eq_one] using h
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (∀ a b : ℕ, Nat.Coprime a b → a ∣ b → a = 1) := @DtrLemma63 m n hmpos hnpos hdiv
#print axioms DtrLemma63
end S2Run_F0143_ron4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_ron4_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_ron4_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_roff0_4_4_lemma
theorem DtrLemma44 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by
  norm_num
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (0 ≤ 1) := @DtrLemma44 m n hmpos hnpos hdiv
#print axioms DtrLemma44
end S2Run_F0143_roff0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_roff0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_roff0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_roff0_5_1_lemma
theorem DtrLemma51 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : ∀ a b : ℕ, Nat.Coprime a b → a ∣ b ^ 2 → a = 1 := by
  intro a b hab ha
  exact Nat.Coprime.eq_one_of_dvd (hab.pow_right 2) ha
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (∀ a b : ℕ, Nat.Coprime a b → a ∣ b ^ 2 → a = 1) := @DtrLemma51 m n hmpos hnpos hdiv
#print axioms DtrLemma51
end S2Run_F0143_roff0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_roff0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_roff0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_roff0_5_4_lemma
theorem DtrLemma54 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by
  norm_num
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (0 ≤ 1) := @DtrLemma54 m n hmpos hnpos hdiv
#print axioms DtrLemma54
end S2Run_F0143_roff0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_roff0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_roff0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_roff0_6_1_lemma
theorem DtrLemma51 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : ∀ a b : ℕ, Nat.Coprime a b → a ∣ b ^ 2 → a = 1 := by
  intro a b hab ha
  exact Nat.Coprime.eq_one_of_dvd (hab.pow_right 2) ha
theorem DtrLemma61 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : ∀ a b : ℕ, Nat.Coprime a b → a ∣ b ^ 2 → b ∣ a ^ 2 → a = 1 ∧ b = 1 := by
  intro a b hab ha hb
  exact ⟨(@DtrLemma51 m n hmpos hnpos hdiv) a b hab ha, (@DtrLemma51 m n hmpos hnpos hdiv) b a hab.symm hb⟩
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (∀ a b : ℕ, Nat.Coprime a b → a ∣ b ^ 2 → b ∣ a ^ 2 → a = 1 ∧ b = 1) := @DtrLemma61 m n hmpos hnpos hdiv
#print axioms DtrLemma61
end S2Run_F0143_roff0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_roff0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0143_roff0_6_1_lemma.DtrLemma51".toName]
  logInfo ("S2PASS/F0143_roff0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_roff0_6_2_lemma
theorem DtrLemma32 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : ∀ a b : ℕ, Nat.Coprime a b → a ∣ b ^ 2 → a = 1 := by
  intro a b hc hd
  apply hc.eq_one_of_dvd
  exact hc.dvd_of_dvd_mul_left (by simpa [pow_two] using hd)
theorem DtrLemma62 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : ∀ a b : ℕ, Nat.Coprime a b → a ∣ b ^ 2 → b ∣ a ^ 2 → a = b := by
  intro a b hc ha hb
  have ha1 := (@DtrLemma32 m n hmpos hnpos hdiv) a b hc ha
  have hb1 := (@DtrLemma32 m n hmpos hnpos hdiv) b a hc.symm hb
  omega
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (∀ a b : ℕ, Nat.Coprime a b → a ∣ b ^ 2 → b ∣ a ^ 2 → a = b) := @DtrLemma62 m n hmpos hnpos hdiv
#print axioms DtrLemma62
end S2Run_F0143_roff0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_roff0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0143_roff0_6_2_lemma.DtrLemma32".toName]
  logInfo ("S2PASS/F0143_roff0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_roff0_6_4_lemma
theorem DtrLemma64 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by
  norm_num
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (0 ≤ 1) := @DtrLemma64 m n hmpos hnpos hdiv
#print axioms DtrLemma64
end S2Run_F0143_roff0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_roff0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_roff0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_ron1_4_4_lemma
theorem DtrLemma44 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by
  norm_num
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (0 ≤ 1) := @DtrLemma44 m n hmpos hnpos hdiv
#print axioms DtrLemma44
end S2Run_F0143_ron1_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_ron1_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_ron1_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_ron1_5_1_lemma
theorem DtrLemma51 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by
  omega
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (0 ≤ 1) := @DtrLemma51 m n hmpos hnpos hdiv
#print axioms DtrLemma51
end S2Run_F0143_ron1_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_ron1_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_ron1_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_ron1_5_4_lemma
theorem DtrLemma54 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by
  omega
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (0 ≤ 1) := @DtrLemma54 m n hmpos hnpos hdiv
#print axioms DtrLemma54
end S2Run_F0143_ron1_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_ron1_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_ron1_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_ron1_6_1_lemma
theorem DtrLemma61 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by
  exact Nat.zero_le 1
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (0 ≤ 1) := @DtrLemma61 m n hmpos hnpos hdiv
#print axioms DtrLemma61
end S2Run_F0143_ron1_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_ron1_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_ron1_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_ron1_6_3_lemma
theorem DtrLemma63 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by
  exact Nat.zero_le 1
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (0 ≤ 1) := @DtrLemma63 m n hmpos hnpos hdiv
#print axioms DtrLemma63
end S2Run_F0143_ron1_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_ron1_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_ron1_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_ron1_6_4_lemma
theorem DtrLemma64 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by
  exact Nat.zero_le 1
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (0 ≤ 1) := @DtrLemma64 m n hmpos hnpos hdiv
#print axioms DtrLemma64
end S2Run_F0143_ron1_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_ron1_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_ron1_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_ron3_6_4_lemma
theorem DtrLemma64 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by
  norm_num
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (0 ≤ 1) := @DtrLemma64 m n hmpos hnpos hdiv
#print axioms DtrLemma64
end S2Run_F0143_ron3_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_ron3_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_ron3_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_roff4_4_4_lemma
theorem DtrLemma44 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : m ∣ n^2 := by
  have h : m ∣ m * n := dvd_mul_right m n
  have h' : m ∣ m^2 + n^2 := h.trans hdiv
  simpa [pow_two, add_comm] using h'
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (m ∣ n^2) := @DtrLemma44 m n hmpos hnpos hdiv
#print axioms DtrLemma44
end S2Run_F0143_roff4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_roff4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_roff4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_roff4_6_3_lemma
theorem DtrLemma63 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by
  norm_num
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (0 ≤ 1) := @DtrLemma63 m n hmpos hnpos hdiv
#print axioms DtrLemma63
end S2Run_F0143_roff4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_roff4_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_roff4_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on1_4_1_lemma
theorem DtrLemma41 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (2 : ℝ) / 3 ≤ Real.pi / 2 := by
  nlinarith [Real.pi_gt_three]
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ((2 : ℝ) / 3 ≤ Real.pi / 2) := @DtrLemma41 x h₀
#print axioms DtrLemma41
end S2Run_M139_on1_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on1_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_on1_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on1_4_4_lemma
theorem DtrLemma44 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  intro x hx₀ hxπ
  have hd : 0 < x * Real.sin x := mul_pos hx₀ (Real.sin_pos_of_pos_of_lt_pi hx₀ hxπ)
  rw [le_div_iff₀ hd]
  nlinarith [sq_nonneg (3 * x * Real.sin x - 2)]
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x)) := @DtrLemma44 x h₀
#print axioms DtrLemma44
end S2Run_M139_on1_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on1_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_on1_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on1_5_1_lemma
theorem DtrLemma51 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (2 : ℝ) / 3 ≤ (Real.pi / 2) * Real.sin (Real.pi / 2) := by
  rw [Real.sin_pi_div_two]
  nlinarith [Real.pi_gt_three]
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ((2 : ℝ) / 3 ≤ (Real.pi / 2) * Real.sin (Real.pi / 2)) := @DtrLemma51 x h₀
#print axioms DtrLemma51
end S2Run_M139_on1_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on1_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_on1_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on1_5_2_lemma
theorem DtrLemma52 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (0 : ℝ) ≤ Real.pi / 2 := by
  positivity
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ((0 : ℝ) ≤ Real.pi / 2) := @DtrLemma52 x h₀
#print axioms DtrLemma52
end S2Run_M139_on1_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on1_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_on1_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on1_5_4_lemma
theorem DtrLemma54 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : 0 ≤ Real.pi / 2 := by
  linarith [Real.pi_pos]
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (0 ≤ Real.pi / 2) := @DtrLemma54 x h₀
#print axioms DtrLemma54
end S2Run_M139_on1_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on1_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_on1_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on1_6_1_lemma
theorem DtrLemma61 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (2 : ℝ) / 3 ≤ Real.pi / 2 := by
  have h := Real.pi_gt_three
  linarith
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ((2 : ℝ) / 3 ≤ Real.pi / 2) := @DtrLemma61 x h₀
#print axioms DtrLemma61
end S2Run_M139_on1_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on1_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_on1_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on1_6_2_lemma
theorem DtrLemma23 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  intro z hz hzpi
  have hs : 0 < Real.sin z := Real.sin_pos_of_pos_of_lt_pi hz hzpi
  have hd : 0 < z * Real.sin z := mul_pos hz hs
  have hn : 0 ≤ (3 * (z * Real.sin z) - 2) ^ 2 := sq_nonneg _
  rw [le_div_iff₀ hd]
  nlinarith
theorem DtrLemma62 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  exact (@DtrLemma23 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z)) := @DtrLemma62 x h₀
#print axioms DtrLemma62
end S2Run_M139_on1_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on1_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_on1_6_2_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/M139_on1_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on1_6_3_lemma
theorem DtrLemma24 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  intro x hx₀ hxπ
  have hd : 0 < x * Real.sin x := mul_pos hx₀ (Real.sin_pos_of_pos_of_lt_pi hx₀ hxπ)
  rw [le_div_iff₀ hd]
  nlinarith [sq_nonneg (3 * x * Real.sin x - 2)]
theorem DtrLemma63 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  exact (@DtrLemma24 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z)) := @DtrLemma63 x h₀
#print axioms DtrLemma63
end S2Run_M139_on1_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on1_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_on1_6_3_lemma.DtrLemma24".toName]
  logInfo ("S2PASS/M139_on1_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on1_6_4_lemma
theorem DtrLemma44 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  intro x hx₀ hxπ
  have hd : 0 < x * Real.sin x := mul_pos hx₀ (Real.sin_pos_of_pos_of_lt_pi hx₀ hxπ)
  rw [le_div_iff₀ hd]
  nlinarith [sq_nonneg (3 * x * Real.sin x - 2)]
theorem DtrLemma64 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  exact (@DtrLemma44 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x)) := @DtrLemma64 x h₀
#print axioms DtrLemma64
end S2Run_M139_on1_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on1_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_on1_6_4_lemma.DtrLemma44".toName]
  logInfo ("S2PASS/M139_on1_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on0_4_1_lemma
theorem DtrLemma41 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (2 : ℝ) / 3 ≤ Real.pi / 2 := by
  nlinarith [Real.pi_gt_three]
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ((2 : ℝ) / 3 ≤ Real.pi / 2) := @DtrLemma41 x h₀
#print axioms DtrLemma41
end S2Run_M139_on0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_on0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on0_4_2_lemma
theorem DtrLemma23 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  intro z hz hzpi
  have hs : 0 < Real.sin z := Real.sin_pos_of_pos_of_lt_pi hz hzpi
  have hd : 0 < z * Real.sin z := mul_pos hz hs
  have hn : 0 ≤ (3 * (z * Real.sin z) - 2) ^ 2 := sq_nonneg _
  rw [le_div_iff₀ hd]
  nlinarith
theorem DtrLemma42 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  exact (@DtrLemma23 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z)) := @DtrLemma42 x h₀
#print axioms DtrLemma42
end S2Run_M139_on0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_on0_4_2_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/M139_on0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on0_4_4_lemma
theorem DtrLemma44 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  intro x hx₀ hxπ
  have hd : 0 < x * Real.sin x := mul_pos hx₀ (Real.sin_pos_of_pos_of_lt_pi hx₀ hxπ)
  rw [le_div_iff₀ hd]
  nlinarith [sq_nonneg (3 * x * Real.sin x - 2)]
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x)) := @DtrLemma44 x h₀
#print axioms DtrLemma44
end S2Run_M139_on0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_on0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on0_5_1_lemma
theorem DtrLemma51 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (2 : ℝ) / 3 ≤ Real.pi / 2 := by
  nlinarith [Real.pi_gt_three]
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ((2 : ℝ) / 3 ≤ Real.pi / 2) := @DtrLemma51 x h₀
#print axioms DtrLemma51
end S2Run_M139_on0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_on0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on0_5_2_lemma
theorem DtrLemma23 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  intro z hz hzpi
  have hs : 0 < Real.sin z := Real.sin_pos_of_pos_of_lt_pi hz hzpi
  have hd : 0 < z * Real.sin z := mul_pos hz hs
  have hn : 0 ≤ (3 * (z * Real.sin z) - 2) ^ 2 := sq_nonneg _
  rw [le_div_iff₀ hd]
  nlinarith
theorem DtrLemma42 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  exact (@DtrLemma23 x h₀)
theorem DtrLemma52 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  exact (@DtrLemma42 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z)) := @DtrLemma52 x h₀
#print axioms DtrLemma52
end S2Run_M139_on0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_on0_5_2_lemma.DtrLemma23".toName,"S2Run_M139_on0_5_2_lemma.DtrLemma42".toName]
  logInfo ("S2PASS/M139_on0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on0_5_4_lemma
theorem DtrLemma44 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  intro x hx₀ hxπ
  have hd : 0 < x * Real.sin x := mul_pos hx₀ (Real.sin_pos_of_pos_of_lt_pi hx₀ hxπ)
  rw [le_div_iff₀ hd]
  nlinarith [sq_nonneg (3 * x * Real.sin x - 2)]
theorem DtrLemma54 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  exact (@DtrLemma44 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z)) := @DtrLemma54 x h₀
#print axioms DtrLemma54
end S2Run_M139_on0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_on0_5_4_lemma.DtrLemma44".toName]
  logInfo ("S2PASS/M139_on0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on0_6_1_lemma
theorem DtrLemma51 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (2 : ℝ) / 3 ≤ Real.pi / 2 := by
  nlinarith [Real.pi_gt_three]
theorem DtrLemma61 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (2 : ℝ) / 3 ≤ Real.pi / 2 := by
  exact (@DtrLemma51 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ((2 : ℝ) / 3 ≤ Real.pi / 2) := @DtrLemma61 x h₀
#print axioms DtrLemma61
end S2Run_M139_on0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_on0_6_1_lemma.DtrLemma51".toName]
  logInfo ("S2PASS/M139_on0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on0_6_4_lemma
theorem DtrLemma44 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  intro x hx₀ hxπ
  have hd : 0 < x * Real.sin x := mul_pos hx₀ (Real.sin_pos_of_pos_of_lt_pi hx₀ hxπ)
  rw [le_div_iff₀ hd]
  nlinarith [sq_nonneg (3 * x * Real.sin x - 2)]
theorem DtrLemma64 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  exact (@DtrLemma44 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z)) := @DtrLemma64 x h₀
#print axioms DtrLemma64
end S2Run_M139_on0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_on0_6_4_lemma.DtrLemma44".toName]
  logInfo ("S2PASS/M139_on0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on4_4_1_lemma
theorem DtrLemma41 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : x * Real.sin x > 0 := by
  exact mul_pos h₀.1 (Real.sin_pos_of_pos_of_lt_pi h₀.1 h₀.2)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (x * Real.sin x > 0) := @DtrLemma41 x h₀
#print axioms DtrLemma41
end S2Run_M139_on4_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on4_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_on4_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on4_5_1_lemma
theorem DtrLemma51 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (2 : ℝ) / 3 < Real.pi / 2 := by
  nlinarith [Real.pi_gt_three]
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ((2 : ℝ) / 3 < Real.pi / 2) := @DtrLemma51 x h₀
#print axioms DtrLemma51
end S2Run_M139_on4_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on4_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_on4_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on4_5_2_lemma
theorem DtrLemma52 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ContinuousOn (fun y : ℝ => y * Real.sin y) (Set.Icc 0 (Real.pi / 2)) := by
  exact (continuous_id.mul Real.continuous_sin).continuousOn
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (ContinuousOn (fun y : ℝ => y * Real.sin y) (Set.Icc 0 (Real.pi / 2))) := @DtrLemma52 x h₀
#print axioms DtrLemma52
end S2Run_M139_on4_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on4_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_on4_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on4_6_1_lemma
theorem DtrLemma61 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : x * Real.sin x > 0 := by
  exact mul_pos h₀.1 (Real.sin_pos_of_pos_of_lt_pi h₀.1 h₀.2)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (x * Real.sin x > 0) := @DtrLemma61 x h₀
#print axioms DtrLemma61
end S2Run_M139_on4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_on4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on4_6_2_lemma
theorem DtrLemma51 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (2 : ℝ) / 3 < Real.pi / 2 := by
  nlinarith [Real.pi_gt_three]
theorem DtrLemma62 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (2 : ℝ) / 3 < Real.pi / 2 := by
  exact (@DtrLemma51 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ((2 : ℝ) / 3 < Real.pi / 2) := @DtrLemma62 x h₀
#print axioms DtrLemma62
end S2Run_M139_on4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_on4_6_2_lemma.DtrLemma51".toName]
  logInfo ("S2PASS/M139_on4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on4_6_3_lemma
theorem DtrLemma51 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (2 : ℝ) / 3 < Real.pi / 2 := by
  nlinarith [Real.pi_gt_three]
theorem DtrLemma63 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (2 : ℝ) / 3 < Real.pi / 2 := by
  exact (@DtrLemma51 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ((2 : ℝ) / 3 < Real.pi / 2) := @DtrLemma63 x h₀
#print axioms DtrLemma63
end S2Run_M139_on4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on4_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_on4_6_3_lemma.DtrLemma51".toName]
  logInfo ("S2PASS/M139_on4_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on4_6_4_lemma
theorem DtrLemma51 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (2 : ℝ) / 3 < Real.pi / 2 := by
  nlinarith [Real.pi_gt_three]
theorem DtrLemma64 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (2 : ℝ) / 3 ≤ (Real.pi / 2) * Real.sin (Real.pi / 2) := by
  simpa [Real.sin_pi_div_two] using (le_of_lt (@DtrLemma51 x h₀))
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ((2 : ℝ) / 3 ≤ (Real.pi / 2) * Real.sin (Real.pi / 2)) := @DtrLemma64 x h₀
#print axioms DtrLemma64
end S2Run_M139_on4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_on4_6_4_lemma.DtrLemma51".toName]
  logInfo ("S2PASS/M139_on4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_off2_4_1_lemma
theorem DtrLemma41 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (2 : ℝ) / 3 ≤ Real.pi / 2 := by
  nlinarith [Real.pi_gt_three]
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ((2 : ℝ) / 3 ≤ Real.pi / 2) := @DtrLemma41 x h₀
#print axioms DtrLemma41
end S2Run_M139_off2_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_off2_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_off2_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_off2_4_2_lemma
theorem DtrLemma23 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  intro z hz hzpi
  have hs : 0 < Real.sin z := Real.sin_pos_of_pos_of_lt_pi hz hzpi
  have hd : 0 < z * Real.sin z := mul_pos hz hs
  have hn : 0 ≤ (3 * (z * Real.sin z) - 2) ^ 2 := sq_nonneg _
  rw [le_div_iff₀ hd]
  nlinarith
theorem DtrLemma42 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  exact (@DtrLemma23 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z)) := @DtrLemma42 x h₀
#print axioms DtrLemma42
end S2Run_M139_off2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_off2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_off2_4_2_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/M139_off2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_off2_5_1_lemma
theorem DtrLemma24 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  intro x hx₀ hxπ
  have hd : 0 < x * Real.sin x := mul_pos hx₀ (Real.sin_pos_of_pos_of_lt_pi hx₀ hxπ)
  rw [le_div_iff₀ hd]
  nlinarith [sq_nonneg (3 * x * Real.sin x - 2)]
theorem DtrLemma51 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  exact (@DtrLemma24 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x)) := @DtrLemma51 x h₀
#print axioms DtrLemma51
end S2Run_M139_off2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_off2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_off2_5_1_lemma.DtrLemma24".toName]
  logInfo ("S2PASS/M139_off2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_off2_5_2_lemma
theorem DtrLemma23 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  intro z hz hzpi
  have hs : 0 < Real.sin z := Real.sin_pos_of_pos_of_lt_pi hz hzpi
  have hd : 0 < z * Real.sin z := mul_pos hz hs
  have hn : 0 ≤ (3 * (z * Real.sin z) - 2) ^ 2 := sq_nonneg _
  rw [le_div_iff₀ hd]
  nlinarith
theorem DtrLemma42 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  exact (@DtrLemma23 x h₀)
theorem DtrLemma52 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  exact (@DtrLemma42 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z)) := @DtrLemma52 x h₀
#print axioms DtrLemma52
end S2Run_M139_off2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_off2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_off2_5_2_lemma.DtrLemma23".toName,"S2Run_M139_off2_5_2_lemma.DtrLemma42".toName]
  logInfo ("S2PASS/M139_off2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_off2_5_3_lemma
theorem DtrLemma53 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : 0 ≤ Real.pi / 2 := by
  positivity
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (0 ≤ Real.pi / 2) := @DtrLemma53 x h₀
#print axioms DtrLemma53
end S2Run_M139_off2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_off2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_off2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_off2_5_4_lemma
theorem DtrLemma24 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  intro x hx₀ hxπ
  have hd : 0 < x * Real.sin x := mul_pos hx₀ (Real.sin_pos_of_pos_of_lt_pi hx₀ hxπ)
  rw [le_div_iff₀ hd]
  nlinarith [sq_nonneg (3 * x * Real.sin x - 2)]
theorem DtrLemma54 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  exact (@DtrLemma24 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x)) := @DtrLemma54 x h₀
#print axioms DtrLemma54
end S2Run_M139_off2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_off2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_off2_5_4_lemma.DtrLemma24".toName]
  logInfo ("S2PASS/M139_off2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_off2_6_1_lemma
theorem DtrLemma24 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  intro x hx₀ hxπ
  have hd : 0 < x * Real.sin x := mul_pos hx₀ (Real.sin_pos_of_pos_of_lt_pi hx₀ hxπ)
  rw [le_div_iff₀ hd]
  nlinarith [sq_nonneg (3 * x * Real.sin x - 2)]
theorem DtrLemma51 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  exact (@DtrLemma24 x h₀)
theorem DtrLemma61 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  exact (@DtrLemma51 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x)) := @DtrLemma61 x h₀
#print axioms DtrLemma61
end S2Run_M139_off2_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_off2_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_off2_6_1_lemma.DtrLemma24".toName,"S2Run_M139_off2_6_1_lemma.DtrLemma51".toName]
  logInfo ("S2PASS/M139_off2_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_off2_6_2_lemma
theorem DtrLemma62 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (0 : ℝ) ≤ Real.pi / 2 := by
  linarith [Real.pi_pos]
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ((0 : ℝ) ≤ Real.pi / 2) := @DtrLemma62 x h₀
#print axioms DtrLemma62
end S2Run_M139_off2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_off2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_off2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_off2_6_3_lemma
theorem DtrLemma23 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  intro z hz hzpi
  have hs : 0 < Real.sin z := Real.sin_pos_of_pos_of_lt_pi hz hzpi
  have hd : 0 < z * Real.sin z := mul_pos hz hs
  have hn : 0 ≤ (3 * (z * Real.sin z) - 2) ^ 2 := sq_nonneg _
  rw [le_div_iff₀ hd]
  nlinarith
theorem DtrLemma63 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  exact (@DtrLemma23 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z)) := @DtrLemma63 x h₀
#print axioms DtrLemma63
end S2Run_M139_off2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_off2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_off2_6_3_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/M139_off2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_off2_6_4_lemma
theorem DtrLemma24 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  intro x hx₀ hxπ
  have hd : 0 < x * Real.sin x := mul_pos hx₀ (Real.sin_pos_of_pos_of_lt_pi hx₀ hxπ)
  rw [le_div_iff₀ hd]
  nlinarith [sq_nonneg (3 * x * Real.sin x - 2)]
theorem DtrLemma54 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  exact (@DtrLemma24 x h₀)
theorem DtrLemma64 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  exact (@DtrLemma54 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x)) := @DtrLemma64 x h₀
#print axioms DtrLemma64
end S2Run_M139_off2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_off2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_off2_6_4_lemma.DtrLemma24".toName,"S2Run_M139_off2_6_4_lemma.DtrLemma54".toName]
  logInfo ("S2PASS/M139_off2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on3_4_1_lemma
theorem DtrLemma41 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : Real.sin (Real.pi / 2) = 1 := by
  simp
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (Real.sin (Real.pi / 2) = 1) := @DtrLemma41 x h₀
#print axioms DtrLemma41
end S2Run_M139_on3_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on3_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_on3_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on3_5_1_lemma
theorem DtrLemma24 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  intro x hx₀ hxπ
  have hd : 0 < x * Real.sin x := mul_pos hx₀ (Real.sin_pos_of_pos_of_lt_pi hx₀ hxπ)
  rw [le_div_iff₀ hd]
  nlinarith [sq_nonneg (3 * x * Real.sin x - 2)]
theorem DtrLemma51 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  exact (@DtrLemma24 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x)) := @DtrLemma51 x h₀
#print axioms DtrLemma51
end S2Run_M139_on3_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on3_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_on3_5_1_lemma.DtrLemma24".toName]
  logInfo ("S2PASS/M139_on3_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on3_5_3_lemma
theorem DtrLemma24 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  intro x hx₀ hxπ
  have hd : 0 < x * Real.sin x := mul_pos hx₀ (Real.sin_pos_of_pos_of_lt_pi hx₀ hxπ)
  rw [le_div_iff₀ hd]
  nlinarith [sq_nonneg (3 * x * Real.sin x - 2)]
theorem DtrLemma53 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  exact (@DtrLemma24 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z)) := @DtrLemma53 x h₀
#print axioms DtrLemma53
end S2Run_M139_on3_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on3_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_on3_5_3_lemma.DtrLemma24".toName]
  logInfo ("S2PASS/M139_on3_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on3_6_1_lemma
theorem DtrLemma61 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ c : ℝ, c * Real.sin c = (2 : ℝ) / 3 → (9 * (c ^ 2 * Real.sin c ^ 2) + 4) / (c * Real.sin c) = 12 := by
  intro c hc
  have hs : Real.sin c ≠ 0 := by
    intro hs
    rw [hs, mul_zero] at hc
    norm_num at hc
  have hden : c * Real.sin c ≠ 0 := by
    intro hz
    rw [hz] at hc
    norm_num at hc
  rw [hc]
  have hid : c ^ 2 * Real.sin c ^ 2 = (c * Real.sin c) ^ 2 := by ring
  rw [hid, hc]
  norm_num
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ c : ℝ, c * Real.sin c = (2 : ℝ) / 3 → (9 * (c ^ 2 * Real.sin c ^ 2) + 4) / (c * Real.sin c) = 12) := @DtrLemma61 x h₀
#print axioms DtrLemma61
end S2Run_M139_on3_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on3_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_on3_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on3_6_3_lemma
theorem DtrLemma24 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  intro x hx₀ hxπ
  have hd : 0 < x * Real.sin x := mul_pos hx₀ (Real.sin_pos_of_pos_of_lt_pi hx₀ hxπ)
  rw [le_div_iff₀ hd]
  nlinarith [sq_nonneg (3 * x * Real.sin x - 2)]
theorem DtrLemma53 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  exact (@DtrLemma24 x h₀)
theorem DtrLemma63 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  exact (@DtrLemma53 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z)) := @DtrLemma63 x h₀
#print axioms DtrLemma63
end S2Run_M139_on3_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on3_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_on3_6_3_lemma.DtrLemma24".toName,"S2Run_M139_on3_6_3_lemma.DtrLemma53".toName]
  logInfo ("S2PASS/M139_on3_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on3_6_4_lemma
theorem DtrLemma64 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : Real.sin (Real.pi / 2) = 1 := by
  exact Real.sin_pi_div_two
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (Real.sin (Real.pi / 2) = 1) := @DtrLemma64 x h₀
#print axioms DtrLemma64
end S2Run_M139_on3_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on3_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_on3_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_off4_4_3_lemma
theorem DtrLemma43 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 12 * (z * Real.sin z) ≤ 9 * (z ^ 2 * Real.sin z ^ 2) + 4 := by
  intro z
  nlinarith [sq_nonneg (3 * (z * Real.sin z) - 2)]
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ z : ℝ, 12 * (z * Real.sin z) ≤ 9 * (z ^ 2 * Real.sin z ^ 2) + 4) := @DtrLemma43 x h₀
#print axioms DtrLemma43
end S2Run_M139_off4_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_off4_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_off4_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_off4_4_4_lemma
theorem DtrLemma44 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) = 9 * (x * Real.sin x) + 4 / (x * Real.sin x) := by
  intro x hx₀ hxπ
  have hs : Real.sin x ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hx₀ hxπ)
  have hx : x ≠ 0 := ne_of_gt hx₀
  field_simp
  <;> ring
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ x : ℝ, 0 < x → x < Real.pi → (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) = 9 * (x * Real.sin x) + 4 / (x * Real.sin x)) := @DtrLemma44 x h₀
#print axioms DtrLemma44
end S2Run_M139_off4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_off4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_off4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_off4_5_2_lemma
theorem DtrLemma24 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  intro x hx₀ hxπ
  have hd : 0 < x * Real.sin x := mul_pos hx₀ (Real.sin_pos_of_pos_of_lt_pi hx₀ hxπ)
  rw [le_div_iff₀ hd]
  nlinarith [sq_nonneg (3 * x * Real.sin x - 2)]
theorem DtrLemma52 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  exact (@DtrLemma24 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x)) := @DtrLemma52 x h₀
#print axioms DtrLemma52
end S2Run_M139_off4_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_off4_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_off4_5_2_lemma.DtrLemma24".toName]
  logInfo ("S2PASS/M139_off4_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_off4_5_3_lemma
theorem DtrLemma53 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (2 : ℝ) / 3 < Real.pi / 2 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  linarith
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ((2 : ℝ) / 3 < Real.pi / 2) := @DtrLemma53 x h₀
#print axioms DtrLemma53
end S2Run_M139_off4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_off4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_off4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_off4_6_1_lemma
theorem DtrLemma24 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  intro x hx₀ hxπ
  have hd : 0 < x * Real.sin x := mul_pos hx₀ (Real.sin_pos_of_pos_of_lt_pi hx₀ hxπ)
  rw [le_div_iff₀ hd]
  nlinarith [sq_nonneg (3 * x * Real.sin x - 2)]
theorem DtrLemma61 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  exact (@DtrLemma24 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z)) := @DtrLemma61 x h₀
#print axioms DtrLemma61
end S2Run_M139_off4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_off4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_off4_6_1_lemma.DtrLemma24".toName]
  logInfo ("S2PASS/M139_off4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_off4_6_2_lemma
theorem DtrLemma24 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  intro x hx₀ hxπ
  have hd : 0 < x * Real.sin x := mul_pos hx₀ (Real.sin_pos_of_pos_of_lt_pi hx₀ hxπ)
  rw [le_div_iff₀ hd]
  nlinarith [sq_nonneg (3 * x * Real.sin x - 2)]
theorem DtrLemma52 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  exact (@DtrLemma24 x h₀)
theorem DtrLemma62 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  exact (@DtrLemma52 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x)) := @DtrLemma62 x h₀
#print axioms DtrLemma62
end S2Run_M139_off4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_off4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_off4_6_2_lemma.DtrLemma24".toName,"S2Run_M139_off4_6_2_lemma.DtrLemma52".toName]
  logInfo ("S2PASS/M139_off4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_off4_6_3_lemma
theorem DtrLemma63 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  intro z hz₁ hz₂
  have hsin : 0 < Real.sin z := Real.sin_pos_of_pos_of_lt_pi hz₁ hz₂
  have hden : 0 < z * Real.sin z := mul_pos hz₁ hsin
  rw [le_div_iff₀ hden]
  nlinarith [sq_nonneg (3 * (z * Real.sin z) - 2)]
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z)) := @DtrLemma63 x h₀
#print axioms DtrLemma63
end S2Run_M139_off4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_off4_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_off4_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_off4_6_4_lemma
theorem DtrLemma24 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  intro x hx₀ hxπ
  have hd : 0 < x * Real.sin x := mul_pos hx₀ (Real.sin_pos_of_pos_of_lt_pi hx₀ hxπ)
  rw [le_div_iff₀ hd]
  nlinarith [sq_nonneg (3 * x * Real.sin x - 2)]
theorem DtrLemma64 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  exact (@DtrLemma24 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x)) := @DtrLemma64 x h₀
#print axioms DtrLemma64
end S2Run_M139_off4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_off4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_off4_6_4_lemma.DtrLemma24".toName]
  logInfo ("S2PASS/M139_off4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_off0_4_1_lemma
theorem DtrLemma41 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (2 : ℝ) / 3 ≤ Real.pi / 2 := by
  nlinarith [Real.pi_gt_three]
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ((2 : ℝ) / 3 ≤ Real.pi / 2) := @DtrLemma41 x h₀
#print axioms DtrLemma41
end S2Run_M139_off0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_off0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_off0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_off0_4_3_lemma
theorem DtrLemma43 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ y : ℝ, y * Real.sin y = 2 / 3 → (9 * (y ^ 2 * Real.sin y ^ 2) + 4) / (y * Real.sin y) = 12 := by
  intro y ht
  have he : 9 * (y ^ 2 * Real.sin y ^ 2) + 4 = 9 * (y * Real.sin y) ^ 2 + 4 := by ring
  rw [he, ht]
  norm_num
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ y : ℝ, y * Real.sin y = 2 / 3 → (9 * (y ^ 2 * Real.sin y ^ 2) + 4) / (y * Real.sin y) = 12) := @DtrLemma43 x h₀
#print axioms DtrLemma43
end S2Run_M139_off0_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_off0_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_off0_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_off0_5_1_lemma
theorem DtrLemma51 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (2 : ℝ) / 3 ≤ Real.pi / 2 := by
  nlinarith [Real.pi_gt_three]
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ((2 : ℝ) / 3 ≤ Real.pi / 2) := @DtrLemma51 x h₀
#print axioms DtrLemma51
end S2Run_M139_off0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_off0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_off0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_off0_5_2_lemma
theorem DtrLemma52 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (3 * (x * Real.sin x) - 2) ^ 2 ≥ 0 := by
  nlinarith [sq_nonneg (3 * (x * Real.sin x) - 2)]
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ((3 * (x * Real.sin x) - 2) ^ 2 ≥ 0) := @DtrLemma52 x h₀
#print axioms DtrLemma52
end S2Run_M139_off0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_off0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_off0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_off0_5_3_lemma
theorem DtrLemma53 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ y : ℝ, y * Real.sin y = 2 / 3 → (9 * (y ^ 2 * Real.sin y ^ 2) + 4) / (y * Real.sin y) = 12 := by
  intro y hy
  have he : 9 * (y ^ 2 * Real.sin y ^ 2) + 4 = 9 * (y * Real.sin y) ^ 2 + 4 := by ring
  rw [he, hy]
  norm_num
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ y : ℝ, y * Real.sin y = 2 / 3 → (9 * (y ^ 2 * Real.sin y ^ 2) + 4) / (y * Real.sin y) = 12) := @DtrLemma53 x h₀
#print axioms DtrLemma53
end S2Run_M139_off0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_off0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_off0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_off0_6_1_lemma
theorem DtrLemma23 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  intro z hz hzpi
  have hs : 0 < Real.sin z := Real.sin_pos_of_pos_of_lt_pi hz hzpi
  have hd : 0 < z * Real.sin z := mul_pos hz hs
  have hn : 0 ≤ (3 * (z * Real.sin z) - 2) ^ 2 := sq_nonneg _
  rw [le_div_iff₀ hd]
  nlinarith
theorem DtrLemma61 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  exact (@DtrLemma23 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x)) := @DtrLemma61 x h₀
#print axioms DtrLemma61
end S2Run_M139_off0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_off0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_off0_6_1_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/M139_off0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_off0_6_3_lemma
theorem DtrLemma63 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ y : ℝ, y * Real.sin y = 2 / 3 → (9 * (y ^ 2 * Real.sin y ^ 2) + 4) / (y * Real.sin y) = 12 := by
  intro y hy
  have he : 9 * (y ^ 2 * Real.sin y ^ 2) + 4 = 9 * (y * Real.sin y) ^ 2 + 4 := by ring
  rw [he, hy]
  norm_num
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ y : ℝ, y * Real.sin y = 2 / 3 → (9 * (y ^ 2 * Real.sin y ^ 2) + 4) / (y * Real.sin y) = 12) := @DtrLemma63 x h₀
#print axioms DtrLemma63
end S2Run_M139_off0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_off0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_off0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_off0_6_4_lemma
theorem DtrLemma64 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  intro z hz hzp
  have hd : 0 < z * Real.sin z := mul_pos hz (Real.sin_pos_of_pos_of_lt_pi hz hzp)
  rw [le_div_iff₀ hd]
  nlinarith [sq_nonneg (3 * z * Real.sin z - 2)]
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z)) := @DtrLemma64 x h₀
#print axioms DtrLemma64
end S2Run_M139_off0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_off0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_off0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on2_4_1_lemma
theorem DtrLemma41 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (2 : ℝ) / 3 ≤ Real.pi / 2 := by
  nlinarith [Real.pi_gt_three]
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ((2 : ℝ) / 3 ≤ Real.pi / 2) := @DtrLemma41 x h₀
#print axioms DtrLemma41
end S2Run_M139_on2_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on2_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_on2_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on2_5_1_lemma
theorem DtrLemma24 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  intro x hx₀ hxπ
  have hd : 0 < x * Real.sin x := mul_pos hx₀ (Real.sin_pos_of_pos_of_lt_pi hx₀ hxπ)
  rw [le_div_iff₀ hd]
  nlinarith [sq_nonneg (3 * x * Real.sin x - 2)]
theorem DtrLemma51 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  exact (@DtrLemma24 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z)) := @DtrLemma51 x h₀
#print axioms DtrLemma51
end S2Run_M139_on2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_on2_5_1_lemma.DtrLemma24".toName]
  logInfo ("S2PASS/M139_on2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on2_5_3_lemma
theorem DtrLemma41 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (2 : ℝ) / 3 ≤ Real.pi / 2 := by
  nlinarith [Real.pi_gt_three]
theorem DtrLemma53 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (2 : ℝ) / 3 ≤ Real.pi / 2 := by
  exact (@DtrLemma41 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ((2 : ℝ) / 3 ≤ Real.pi / 2) := @DtrLemma53 x h₀
#print axioms DtrLemma53
end S2Run_M139_on2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_on2_5_3_lemma.DtrLemma41".toName]
  logInfo ("S2PASS/M139_on2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on2_6_1_lemma
theorem DtrLemma61 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (2 : ℝ) / 3 ≤ Real.pi / 2 := by
  linarith [Real.pi_gt_three]
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ((2 : ℝ) / 3 ≤ Real.pi / 2) := @DtrLemma61 x h₀
#print axioms DtrLemma61
end S2Run_M139_on2_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on2_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_on2_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on2_6_2_lemma
theorem DtrLemma23 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  intro z hz hzpi
  have hs : 0 < Real.sin z := Real.sin_pos_of_pos_of_lt_pi hz hzpi
  have hd : 0 < z * Real.sin z := mul_pos hz hs
  have hn : 0 ≤ (3 * (z * Real.sin z) - 2) ^ 2 := sq_nonneg _
  rw [le_div_iff₀ hd]
  nlinarith
theorem DtrLemma62 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  exact (@DtrLemma23 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z)) := @DtrLemma62 x h₀
#print axioms DtrLemma62
end S2Run_M139_on2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_on2_6_2_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/M139_on2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on2_6_3_lemma
theorem DtrLemma23 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  intro z hz hzpi
  have hs : 0 < Real.sin z := Real.sin_pos_of_pos_of_lt_pi hz hzpi
  have hd : 0 < z * Real.sin z := mul_pos hz hs
  have hn : 0 ≤ (3 * (z * Real.sin z) - 2) ^ 2 := sq_nonneg _
  rw [le_div_iff₀ hd]
  nlinarith
theorem DtrLemma63 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  exact (@DtrLemma23 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z)) := @DtrLemma63 x h₀
#print axioms DtrLemma63
end S2Run_M139_on2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_on2_6_3_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/M139_on2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_on2_6_4_lemma
theorem DtrLemma41 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (2 : ℝ) / 3 ≤ Real.pi / 2 := by
  nlinarith [Real.pi_gt_three]
theorem DtrLemma53 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (2 : ℝ) / 3 ≤ Real.pi / 2 := by
  exact (@DtrLemma41 x h₀)
theorem DtrLemma64 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (2 : ℝ) / 3 ≤ Real.pi / 2 := by
  exact (@DtrLemma53 x h₀)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ((2 : ℝ) / 3 ≤ Real.pi / 2) := @DtrLemma64 x h₀
#print axioms DtrLemma64
end S2Run_M139_on2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_on2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M139_on2_6_4_lemma.DtrLemma41".toName,"S2Run_M139_on2_6_4_lemma.DtrLemma53".toName]
  logInfo ("S2PASS/M139_on2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on1_4_2_lemma
theorem DtrLemma42 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∀ (x : NNReal), x ≠ 0 → 1 + Real.log (x : ℝ) ≤ (x : ℝ) := by
  intro x hx
  have hpos : 0 < (x : ℝ) := by
    exact_mod_cast (lt_of_le_of_ne (zero_le : 0 ≤ x) (Ne.symm hx))
  have h := Real.log_le_sub_one_of_pos hpos
  linarith
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∀ (x : NNReal), x ≠ 0 → 1 + Real.log (x : ℝ) ≤ (x : ℝ)) := @DtrLemma42 a n h₀
#print axioms DtrLemma42
end S2Run_M047_on1_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on1_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on1_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on1_4_2_full
theorem DtrGoal (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, a i ≥ n := by
  have hne : ∀ i ∈ Finset.range n, (a i : ℝ) ≠ 0 := by
    intro i hi
    have hz : a i ≠ 0 := (Finset.prod_ne_zero_iff.mp (by rw [h₀]; norm_num)) i hi
    exact_mod_cast hz
  have hp : (∏ i ∈ Finset.range n, (a i : ℝ)) = 1 := by
    exact_mod_cast h₀
  have hlog : ∑ i ∈ Finset.range n, Real.log (a i) = 0 := by
    rw [← Real.log_prod hne, hp]
    norm_num
  have hle : ∀ i ∈ Finset.range n, 1 + Real.log (a i) ≤ (a i : ℝ) := by
    intro i hi
    have hz : a i ≠ 0 := (Finset.prod_ne_zero_iff.mp (by rw [h₀]; norm_num)) i hi
    have hpos : 0 < (a i : ℝ) := by
      exact_mod_cast (lt_of_le_of_ne (zero_le : 0 ≤ a i) (Ne.symm hz))
    have h := Real.log_le_sub_one_of_pos hpos
    linarith
  have hs := Finset.sum_le_sum hle
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, hlog, add_zero] at hs
  exact_mod_cast hs
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∑ i ∈ Finset.range n, a i ≥ n) := @DtrGoal a n h₀
#print axioms DtrGoal
end S2Run_M047_on1_4_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on1_4_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on1_4_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on1_4_4_lemma
theorem DtrLemma44 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (0 : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by
  exact Finset.sum_nonneg fun i _ => (a i).coe_nonneg
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ((0 : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ)) := @DtrLemma44 a n h₀
#print axioms DtrLemma44
end S2Run_M047_on1_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on1_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on1_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on1_5_2_lemma
theorem DtrLemma52 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∀ (x : NNReal), x ≠ 0 → 1 + Real.log (x : ℝ) ≤ (x : ℝ) := by
  intro x hx
  have hpos : 0 < (x : ℝ) := by
    exact_mod_cast (lt_of_le_of_ne (zero_le : 0 ≤ x) (Ne.symm hx))
  have h := Real.log_le_sub_one_of_pos hpos
  linarith
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∀ (x : NNReal), x ≠ 0 → 1 + Real.log (x : ℝ) ≤ (x : ℝ)) := @DtrLemma52 a n h₀
#print axioms DtrLemma52
end S2Run_M047_on1_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on1_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on1_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on1_5_2_full
theorem DtrGoal (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, a i ≥ n := by
  have hne : ∀ i ∈ Finset.range n, (a i : ℝ) ≠ 0 := by
    intro i hi
    have hz : a i ≠ 0 := (Finset.prod_ne_zero_iff.mp (by rw [h₀]; norm_num)) i hi
    exact_mod_cast hz
  have hp : (∏ i ∈ Finset.range n, (a i : ℝ)) = 1 := by
    exact_mod_cast h₀
  have hlog : ∑ i ∈ Finset.range n, Real.log (a i) = 0 := by
    rw [← Real.log_prod hne, hp]
    norm_num
  have hle : ∀ i ∈ Finset.range n, 1 + Real.log (a i) ≤ (a i : ℝ) := by
    intro i hi
    have hz : a i ≠ 0 := (Finset.prod_ne_zero_iff.mp (by rw [h₀]; norm_num)) i hi
    have hpos : 0 < (a i : ℝ) := by
      exact_mod_cast (lt_of_le_of_ne (zero_le : 0 ≤ a i) (Ne.symm hz))
    have h := Real.log_le_sub_one_of_pos hpos
    linarith
  have hs := Finset.sum_le_sum hle
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, hlog, add_zero] at hs
  exact_mod_cast hs
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∑ i ∈ Finset.range n, a i ≥ n) := @DtrGoal a n h₀
#print axioms DtrGoal
end S2Run_M047_on1_5_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on1_5_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on1_5_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on1_5_4_lemma
theorem DtrLemma54 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (0 : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by
  exact Finset.sum_nonneg fun i hi => (a i).coe_nonneg
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ((0 : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ)) := @DtrLemma54 a n h₀
#print axioms DtrLemma54
end S2Run_M047_on1_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on1_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on1_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on1_6_2_lemma
theorem DtrLemma62 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, (1 + Real.log (a i)) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by
  apply Finset.sum_le_sum
  intro i hi
  have hz : a i ≠ 0 := (Finset.prod_ne_zero_iff.mp (by rw [h₀]; norm_num)) i hi
  have hpos : 0 < (a i : ℝ) := by
    exact_mod_cast (lt_of_le_of_ne (zero_le : 0 ≤ a i) (Ne.symm hz))
  have h := Real.log_le_sub_one_of_pos hpos
  linarith
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∑ i ∈ Finset.range n, (1 + Real.log (a i)) ≤ ∑ i ∈ Finset.range n, (a i : ℝ)) := @DtrLemma62 a n h₀
#print axioms DtrLemma62
end S2Run_M047_on1_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on1_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on1_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on1_6_2_full
theorem DtrGoal (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, a i ≥ n := by
  have hne : ∀ i ∈ Finset.range n, (a i : ℝ) ≠ 0 := by
    intro i hi
    have hz : a i ≠ 0 := (Finset.prod_ne_zero_iff.mp (by rw [h₀]; norm_num)) i hi
    exact_mod_cast hz
  have hp : (∏ i ∈ Finset.range n, (a i : ℝ)) = 1 := by
    exact_mod_cast h₀
  have hlog : ∑ i ∈ Finset.range n, Real.log (a i) = 0 := by
    rw [← Real.log_prod hne, hp]
    norm_num
  have hle : ∀ i ∈ Finset.range n, 1 + Real.log (a i) ≤ (a i : ℝ) := by
    intro i hi
    have hz : a i ≠ 0 := (Finset.prod_ne_zero_iff.mp (by rw [h₀]; norm_num)) i hi
    have hpos : 0 < (a i : ℝ) := by
      exact_mod_cast (lt_of_le_of_ne (zero_le : 0 ≤ a i) (Ne.symm hz))
    have h := Real.log_le_sub_one_of_pos hpos
    linarith
  have hs := Finset.sum_le_sum hle
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, hlog, add_zero] at hs
  exact_mod_cast hs
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∑ i ∈ Finset.range n, a i ≥ n) := @DtrGoal a n h₀
#print axioms DtrGoal
end S2Run_M047_on1_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on1_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on1_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on1_6_4_lemma
theorem DtrLemma64 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (0 : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by
  exact Finset.sum_nonneg fun i hi => (a i).coe_nonneg
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ((0 : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ)) := @DtrLemma64 a n h₀
#print axioms DtrLemma64
end S2Run_M047_on1_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on1_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on1_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on4_4_1_lemma
theorem DtrLemma41 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, (a i : ℝ) ≥ 0 := by
  exact Finset.sum_nonneg fun i _ => NNReal.coe_nonneg (a i)
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∑ i ∈ Finset.range n, (a i : ℝ) ≥ 0) := @DtrLemma41 a n h₀
#print axioms DtrLemma41
end S2Run_M047_on4_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on4_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on4_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on4_4_2_lemma
theorem DtrLemma42 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by
  exact_mod_cast h₀
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∏ i ∈ Finset.range n, (a i : ℝ) = 1) := @DtrLemma42 a n h₀
#print axioms DtrLemma42
end S2Run_M047_on4_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on4_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on4_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on4_4_3_lemma
theorem DtrLemma43 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, a i ≥ 0 := by
  exact Finset.sum_nonneg (fun i _ => (a i).2)
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∑ i ∈ Finset.range n, a i ≥ 0) := @DtrLemma43 a n h₀
#print axioms DtrLemma43
end S2Run_M047_on4_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on4_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on4_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on4_5_2_lemma
theorem DtrLemma52 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, Real.log (a i) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) - n := by
  have hp : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by exact_mod_cast h₀
  have hnz : ∀ i ∈ Finset.range n, (a i : ℝ) ≠ 0 := by
    intro i hi
    have h := Finset.prod_ne_zero_iff.mp (by rw [hp]; exact one_ne_zero)
    exact h i hi
  have hlog : ∑ i ∈ Finset.range n, Real.log (a i) = 0 := by
    rw [← Real.log_prod hnz, hp, Real.log_one]
  calc
    ∑ i ∈ Finset.range n, Real.log (a i)
        ≤ ∑ i ∈ Finset.range n, ((a i : ℝ) - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          exact Real.log_le_sub_one_of_pos
            (lt_of_le_of_ne (NNReal.coe_nonneg (a i)) (Ne.symm (hnz i hi)))
    _ = ∑ i ∈ Finset.range n, (a i : ℝ) - n := by
          simp [Finset.sum_sub_distrib]
    _ = ∑ i ∈ Finset.range n, (a i : ℝ) - n := rfl
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∑ i ∈ Finset.range n, Real.log (a i) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) - n) := @DtrLemma52 a n h₀
#print axioms DtrLemma52
end S2Run_M047_on4_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on4_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on4_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on4_5_2_full
theorem DtrGoal (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, a i ≥ n := by
  have hp : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by exact_mod_cast h₀
  have hnz : ∀ i ∈ Finset.range n, (a i : ℝ) ≠ 0 := by
    intro i hi
    have h := Finset.prod_ne_zero_iff.mp (by rw [hp]; exact one_ne_zero)
    exact h i hi
  have hlog : ∑ i ∈ Finset.range n, Real.log (a i) = 0 := by
    rw [← Real.log_prod hnz, hp, Real.log_one]
  have hle : ∑ i ∈ Finset.range n, Real.log (a i)
      ≤ ∑ i ∈ Finset.range n, (a i : ℝ) - n := by
    calc
      ∑ i ∈ Finset.range n, Real.log (a i)
          ≤ ∑ i ∈ Finset.range n, ((a i : ℝ) - 1) := by
            apply Finset.sum_le_sum
            intro i hi
            exact Real.log_le_sub_one_of_pos
              (lt_of_le_of_ne (NNReal.coe_nonneg (a i)) (Ne.symm (hnz i hi)))
      _ = ∑ i ∈ Finset.range n, (a i : ℝ) - n := by
            simp [Finset.sum_sub_distrib]
  rw [hlog] at hle
  have hr : (n : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by linarith
  exact_mod_cast hr
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∑ i ∈ Finset.range n, a i ≥ n) := @DtrGoal a n h₀
#print axioms DtrGoal
end S2Run_M047_on4_5_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on4_5_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on4_5_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on4_6_1_lemma
theorem DtrLemma61 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, (a i : ℝ) ≥ (n : ℝ) := by
  have hprod : (∏ i ∈ Finset.range n, a i : NNReal) ≠ 0 := by
    rw [h₀]
    exact one_ne_zero
  have hne : ∀ i ∈ Finset.range n, a i ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hprod
  have hpos : ∀ i ∈ Finset.range n, (0 : ℝ) < a i :=
    fun i hi => NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hne i hi))
  have hlog : ∑ i ∈ Finset.range n, Real.log (a i) = 0 := by
    rw [← Real.log_prod (fun i hi => ne_of_gt (hpos i hi))]
    rw [show (∏ i ∈ Finset.range n, (a i : ℝ)) = 1 by exact_mod_cast h₀]
    exact Real.log_one
  have h := Finset.sum_le_sum (s := Finset.range n)
    (fun i hi => Real.log_le_sub_one_of_pos (hpos i hi))
  rw [hlog, Finset.sum_sub_distrib] at h
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
  linarith
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∑ i ∈ Finset.range n, (a i : ℝ) ≥ (n : ℝ)) := @DtrLemma61 a n h₀
#print axioms DtrLemma61
end S2Run_M047_on4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on4_6_1_full
theorem DtrGoal (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, a i ≥ n := by
  have hprod : (∏ i ∈ Finset.range n, a i : NNReal) ≠ 0 := by
    rw [h₀]
    exact one_ne_zero
  have hne : ∀ i ∈ Finset.range n, a i ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hprod
  have hpos : ∀ i ∈ Finset.range n, (0 : ℝ) < a i :=
    fun i hi => NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hne i hi))
  have hlog : ∑ i ∈ Finset.range n, Real.log (a i) = 0 := by
    rw [← Real.log_prod (fun i hi => ne_of_gt (hpos i hi))]
    rw [show (∏ i ∈ Finset.range n, (a i : ℝ)) = 1 by exact_mod_cast h₀]
    exact Real.log_one
  have h := Finset.sum_le_sum (s := Finset.range n)
    (fun i hi => Real.log_le_sub_one_of_pos (hpos i hi))
  rw [hlog, Finset.sum_sub_distrib] at h
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
  have hr : (n : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by linarith
  exact_mod_cast hr
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∑ i ∈ Finset.range n, a i ≥ n) := @DtrGoal a n h₀
#print axioms DtrGoal
end S2Run_M047_on4_6_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on4_6_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on4_6_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on4_6_2_lemma
theorem DtrLemma62 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, Real.log (a i) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) - n := by
  calc
    ∑ i ∈ Finset.range n, Real.log (a i)
        ≤ ∑ i ∈ Finset.range n, ((a i : ℝ) - 1) := by
      apply Finset.sum_le_sum
      intro i hi
      have hp : ∏ j ∈ Finset.range n, (a j : ℝ) = 1 := by exact_mod_cast h₀
      have hnz : ∀ j ∈ Finset.range n, (a j : ℝ) ≠ 0 := by
        intro j hj
        exact (Finset.prod_ne_zero_iff.mp (by rw [hp]; exact one_ne_zero)) j hj
      exact Real.log_le_sub_one_of_pos
        (lt_of_le_of_ne (NNReal.coe_nonneg (a i)) (Ne.symm (hnz i hi)))
    _ = ∑ i ∈ Finset.range n, (a i : ℝ) - n := by
      simp [Finset.sum_sub_distrib]
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∑ i ∈ Finset.range n, Real.log (a i) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) - n) := @DtrLemma62 a n h₀
#print axioms DtrLemma62
end S2Run_M047_on4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on4_6_2_full
theorem DtrGoal (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, a i ≥ n := by
  have hp : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by exact_mod_cast h₀
  have hnz : ∀ i ∈ Finset.range n, (a i : ℝ) ≠ 0 := by
    intro i hi
    exact (Finset.prod_ne_zero_iff.mp (by rw [hp]; exact one_ne_zero)) i hi
  have hlog : ∑ i ∈ Finset.range n, Real.log (a i) = 0 := by
    rw [← Real.log_prod hnz, hp, Real.log_one]
  have hle : ∑ i ∈ Finset.range n, Real.log (a i)
      ≤ ∑ i ∈ Finset.range n, (a i : ℝ) - n := by
    calc
      ∑ i ∈ Finset.range n, Real.log (a i)
          ≤ ∑ i ∈ Finset.range n, ((a i : ℝ) - 1) := by
            apply Finset.sum_le_sum
            intro i hi
            exact Real.log_le_sub_one_of_pos
              (lt_of_le_of_ne (NNReal.coe_nonneg (a i)) (Ne.symm (hnz i hi)))
      _ = ∑ i ∈ Finset.range n, (a i : ℝ) - n := by
            simp [Finset.sum_sub_distrib]
  rw [hlog] at hle
  have hr : (n : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by linarith
  exact_mod_cast hr
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∑ i ∈ Finset.range n, a i ≥ n) := @DtrGoal a n h₀
#print axioms DtrGoal
end S2Run_M047_on4_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on4_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on4_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on4_6_3_lemma
theorem DtrLemma52 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, Real.log (a i) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) - n := by
  have hp : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by exact_mod_cast h₀
  have hnz : ∀ i ∈ Finset.range n, (a i : ℝ) ≠ 0 := by
    intro i hi
    have h := Finset.prod_ne_zero_iff.mp (by rw [hp]; exact one_ne_zero)
    exact h i hi
  have hlog : ∑ i ∈ Finset.range n, Real.log (a i) = 0 := by
    rw [← Real.log_prod hnz, hp, Real.log_one]
  calc
    ∑ i ∈ Finset.range n, Real.log (a i)
        ≤ ∑ i ∈ Finset.range n, ((a i : ℝ) - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          exact Real.log_le_sub_one_of_pos
            (lt_of_le_of_ne (NNReal.coe_nonneg (a i)) (Ne.symm (hnz i hi)))
    _ = ∑ i ∈ Finset.range n, (a i : ℝ) - n := by
          simp [Finset.sum_sub_distrib]
    _ = ∑ i ∈ Finset.range n, (a i : ℝ) - n := rfl
theorem DtrLemma63 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, Real.log (a i) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) - n := by
  exact (@DtrLemma52 a n h₀)
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∑ i ∈ Finset.range n, Real.log (a i) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) - n) := @DtrLemma63 a n h₀
#print axioms DtrLemma63
end S2Run_M047_on4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on4_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M047_on4_6_3_lemma.DtrLemma52".toName]
  logInfo ("S2PASS/M047_on4_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on2_4_2_lemma
theorem DtrLemma42 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∀ (x : ℝ), 0 < x → 1 + Real.log x ≤ x := by
  intro x hx
  have h := Real.log_le_sub_one_of_pos hx
  linarith
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∀ (x : ℝ), 0 < x → 1 + Real.log x ≤ x) := @DtrLemma42 a n h₀
#print axioms DtrLemma42
end S2Run_M047_on2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on2_4_3_lemma
theorem DtrLemma43 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, Real.log (a i : ℝ) ≤ ∑ i ∈ Finset.range n, ((a i : ℝ) - 1) := by
  apply Finset.sum_le_sum
  intro i hi
  have hp : ∏ j ∈ Finset.range n, a j ≠ 0 := by rw [h₀]; exact one_ne_zero
  have ha := (Finset.prod_ne_zero_iff.mp hp) i hi
  have hapos : 0 < a i := lt_of_le_of_ne zero_le (Ne.symm ha)
  exact Real.log_le_sub_one_of_pos (by exact_mod_cast hapos)
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∑ i ∈ Finset.range n, Real.log (a i : ℝ) ≤ ∑ i ∈ Finset.range n, ((a i : ℝ) - 1)) := @DtrLemma43 a n h₀
#print axioms DtrLemma43
end S2Run_M047_on2_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on2_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on2_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on2_5_1_lemma
theorem DtrLemma51 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∀ (a : ℕ → NNReal) (n : ℕ), (∏ i ∈ Finset.range n, a i = 1) → ∀ i ∈ Finset.range n, a i ≠ 0 := by
  intro a n h₀ i hi hz
  have hp : (∏ j ∈ Finset.range n, a j) = 0 := Finset.prod_eq_zero hi hz
  rw [h₀] at hp
  exact zero_ne_one hp.symm
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∀ (a : ℕ → NNReal) (n : ℕ), (∏ i ∈ Finset.range n, a i = 1) → ∀ i ∈ Finset.range n, a i ≠ 0) := @DtrLemma51 a n h₀
#print axioms DtrLemma51
end S2Run_M047_on2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on2_5_3_lemma
theorem DtrLemma53 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, Real.log (a i : ℝ) ≤ ∑ i ∈ Finset.range n, ((a i : ℝ) - 1) := by
  apply Finset.sum_le_sum
  intro i hi
  have hp : ∏ j ∈ Finset.range n, a j ≠ 0 := by rw [h₀]; exact one_ne_zero
  have ha := (Finset.prod_ne_zero_iff.mp hp) i hi
  have hapos : 0 < a i := lt_of_le_of_ne zero_le (Ne.symm ha)
  exact Real.log_le_sub_one_of_pos (by exact_mod_cast hapos)
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∑ i ∈ Finset.range n, Real.log (a i : ℝ) ≤ ∑ i ∈ Finset.range n, ((a i : ℝ) - 1)) := @DtrLemma53 a n h₀
#print axioms DtrLemma53
end S2Run_M047_on2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on2_6_2_full
theorem DtrGoal (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, a i ≥ n := by
  have hne : ∀ i ∈ Finset.range n, (a i : ℝ) ≠ 0 := by
    intro i hi
    have hz : a i ≠ 0 := (Finset.prod_ne_zero_iff.mp (by rw [h₀]; norm_num)) i hi
    exact_mod_cast hz
  have hp : (∏ i ∈ Finset.range n, (a i : ℝ)) = 1 := by
    exact_mod_cast h₀
  have hlog : ∑ i ∈ Finset.range n, Real.log (a i : ℝ) = 0 := by
    rw [← Real.log_prod hne, hp]
    norm_num
  have hle : ∀ i ∈ Finset.range n, 1 + Real.log (a i : ℝ) ≤ (a i : ℝ) := by
    intro i hi
    have hz : a i ≠ 0 := (Finset.prod_ne_zero_iff.mp (by rw [h₀]; norm_num)) i hi
    have hz' : (a i : ℝ) ≠ 0 := by exact_mod_cast hz
    have hpos : 0 < (a i : ℝ) := lt_of_le_of_ne (a i).coe_nonneg (Ne.symm hz')
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hs := Finset.sum_le_sum hle
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, hlog, add_zero] at hs
  exact_mod_cast hs
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∑ i ∈ Finset.range n, a i ≥ n) := @DtrGoal a n h₀
#print axioms DtrGoal
end S2Run_M047_on2_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on2_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on2_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on2_6_3_lemma
theorem DtrLemma63 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∏ i ∈ Finset.range n, (a i : ℝ)) = 1 := by
  rw [← NNReal.coe_prod, h₀]
  simp
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ((∏ i ∈ Finset.range n, (a i : ℝ)) = 1) := @DtrLemma63 a n h₀
#print axioms DtrLemma63
end S2Run_M047_on2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on2_6_3_full
theorem DtrGoal (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, a i ≥ n := by
  have hpos : ∀ i ∈ Finset.range n, 0 < a i := by
    intro i hi
    have hp : ∏ j ∈ Finset.range n, a j ≠ 0 := by rw [h₀]; exact one_ne_zero
    have ha := (Finset.prod_ne_zero_iff.mp hp) i hi
    exact lt_of_le_of_ne zero_le (Ne.symm ha)
  have hne : ∀ i ∈ Finset.range n, (a i : ℝ) ≠ 0 := by
    intro i hi
    exact ne_of_gt (by exact_mod_cast hpos i hi)
  have hlog := Real.log_prod (fun i hi => hne i hi)
  have hc : (∏ i ∈ Finset.range n, (a i : ℝ)) = 1 := by
    rw [← NNReal.coe_prod, h₀]
    simp
  have hsum : ∑ i ∈ Finset.range n, Real.log (a i : ℝ) ≤
      ∑ i ∈ Finset.range n, ((a i : ℝ) - 1) := by
    apply Finset.sum_le_sum
    intro i hi
    exact Real.log_le_sub_one_of_pos (by exact_mod_cast hpos i hi)
  rw [← hlog, hc] at hsum
  simp only [Real.log_one, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  have hr : (n : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by linarith
  exact_mod_cast hr
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∑ i ∈ Finset.range n, a i ≥ n) := @DtrGoal a n h₀
#print axioms DtrGoal
end S2Run_M047_on2_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on2_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on2_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off0_4_2_lemma
theorem DtrLemma42 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∀ (x : ℝ), 0 < x → 1 + Real.log x ≤ x := by
  intro x hx
  have h := Real.log_le_sub_one_of_pos hx
  linarith
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∀ (x : ℝ), 0 < x → 1 + Real.log x ≤ x) := @DtrLemma42 a n h₀
#print axioms DtrLemma42
end S2Run_M047_off0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_off0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off0_4_2_full
theorem DtrGoal (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, a i ≥ n := by
  have hne : ∀ i ∈ Finset.range n, (a i : ℝ) ≠ 0 := by
    intro i hi
    have hz : a i ≠ 0 := (Finset.prod_ne_zero_iff.mp (by rw [h₀]; norm_num)) i hi
    exact_mod_cast hz
  have hp : (∏ i ∈ Finset.range n, (a i : ℝ)) = 1 := by
    exact_mod_cast h₀
  have hlog : ∑ i ∈ Finset.range n, Real.log (a i) = 0 := by
    rw [← Real.log_prod hne, hp]
    norm_num
  have hle : ∀ i ∈ Finset.range n, 1 + Real.log (a i) ≤ (a i : ℝ) := by
    intro i hi
    have hz : a i ≠ 0 := (Finset.prod_ne_zero_iff.mp (by rw [h₀]; norm_num)) i hi
    have hpos : 0 < (a i : ℝ) := by
      exact_mod_cast (lt_of_le_of_ne (zero_le : 0 ≤ a i) (Ne.symm hz))
    have h := Real.log_le_sub_one_of_pos hpos
    linarith
  have hs := Finset.sum_le_sum hle
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, hlog, add_zero] at hs
  exact_mod_cast hs
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∑ i ∈ Finset.range n, a i ≥ n) := @DtrGoal a n h₀
#print axioms DtrGoal
end S2Run_M047_off0_4_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off0_4_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_off0_4_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off0_4_4_lemma
theorem DtrLemma44 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by
  exact_mod_cast h₀
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∏ i ∈ Finset.range n, (a i : ℝ) = 1) := @DtrLemma44 a n h₀
#print axioms DtrLemma44
end S2Run_M047_off0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_off0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off0_5_2_lemma
theorem DtrLemma52 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∀ (x : ℝ), 0 < x → 1 + Real.log x ≤ x := by
  intro x hx
  have h := Real.log_le_sub_one_of_pos hx
  linarith
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∀ (x : ℝ), 0 < x → 1 + Real.log x ≤ x) := @DtrLemma52 a n h₀
#print axioms DtrLemma52
end S2Run_M047_off0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_off0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off0_5_2_full
theorem DtrGoal (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, a i ≥ n := by
  have hne : ∀ i ∈ Finset.range n, (a i : ℝ) ≠ 0 := by
    intro i hi
    have hz : a i ≠ 0 := (Finset.prod_ne_zero_iff.mp (by rw [h₀]; norm_num)) i hi
    exact_mod_cast hz
  have hp : (∏ i ∈ Finset.range n, (a i : ℝ)) = 1 := by
    exact_mod_cast h₀
  have hlog : ∑ i ∈ Finset.range n, Real.log (a i) = 0 := by
    rw [← Real.log_prod hne, hp]
    norm_num
  have hle : ∀ i ∈ Finset.range n, 1 + Real.log (a i) ≤ (a i : ℝ) := by
    intro i hi
    have hz : a i ≠ 0 := (Finset.prod_ne_zero_iff.mp (by rw [h₀]; norm_num)) i hi
    have hpos : 0 < (a i : ℝ) := by
      exact_mod_cast (lt_of_le_of_ne (zero_le : 0 ≤ a i) (Ne.symm hz))
    have h := Real.log_le_sub_one_of_pos hpos
    linarith
  have hs := Finset.sum_le_sum hle
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, hlog, add_zero] at hs
  exact_mod_cast hs
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∑ i ∈ Finset.range n, a i ≥ n) := @DtrGoal a n h₀
#print axioms DtrGoal
end S2Run_M047_off0_5_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off0_5_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_off0_5_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off0_5_3_lemma
theorem DtrLemma53 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by
  exact_mod_cast h₀
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∏ i ∈ Finset.range n, (a i : ℝ) = 1) := @DtrLemma53 a n h₀
#print axioms DtrLemma53
end S2Run_M047_off0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_off0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off0_6_2_lemma
theorem DtrLemma42 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∀ (x : ℝ), 0 < x → 1 + Real.log x ≤ x := by
  intro x hx
  have h := Real.log_le_sub_one_of_pos hx
  linarith
theorem DtrLemma62 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∀ x : ℝ, 0 < x → 1 + Real.log x ≤ x := by
  exact (@DtrLemma42 a n h₀)
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∀ x : ℝ, 0 < x → 1 + Real.log x ≤ x) := @DtrLemma62 a n h₀
#print axioms DtrLemma62
end S2Run_M047_off0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M047_off0_6_2_lemma.DtrLemma42".toName]
  logInfo ("S2PASS/M047_off0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off0_6_2_full
theorem DtrLemma42 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∀ (x : ℝ), 0 < x → 1 + Real.log x ≤ x := by
  intro x hx
  have h := Real.log_le_sub_one_of_pos hx
  linarith
theorem DtrGoal (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, a i ≥ n := by
  have hne : ∀ i ∈ Finset.range n, (a i : ℝ) ≠ 0 := by
    intro i hi
    have hz : a i ≠ 0 := (Finset.prod_ne_zero_iff.mp (by rw [h₀]; norm_num)) i hi
    exact_mod_cast hz
  have hp : (∏ i ∈ Finset.range n, (a i : ℝ)) = 1 := by
    exact_mod_cast h₀
  have hlog : ∑ i ∈ Finset.range n, Real.log (a i) = 0 := by
    rw [← Real.log_prod hne, hp]
    norm_num
  have hle : ∀ i ∈ Finset.range n, 1 + Real.log (a i) ≤ (a i : ℝ) := by
    intro i hi
    have hz : a i ≠ 0 := (Finset.prod_ne_zero_iff.mp (by rw [h₀]; norm_num)) i hi
    have hpos : 0 < (a i : ℝ) := by
      exact_mod_cast (lt_of_le_of_ne (zero_le : 0 ≤ a i) (Ne.symm hz))
    exact (@DtrLemma42 a n h₀) (a i) hpos
  have hs := Finset.sum_le_sum hle
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, hlog, add_zero] at hs
  exact_mod_cast hs
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∑ i ∈ Finset.range n, a i ≥ n) := @DtrGoal a n h₀
#print axioms DtrGoal
end S2Run_M047_off0_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off0_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M047_off0_6_2_full.DtrLemma42".toName]
  logInfo ("S2PASS/M047_off0_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off0_6_3_lemma
theorem DtrLemma53 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by
  exact_mod_cast h₀
theorem DtrLemma63 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by
  exact (@DtrLemma53 a n h₀)
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∏ i ∈ Finset.range n, (a i : ℝ) = 1) := @DtrLemma63 a n h₀
#print axioms DtrLemma63
end S2Run_M047_off0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M047_off0_6_3_lemma.DtrLemma53".toName]
  logInfo ("S2PASS/M047_off0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off0_6_3_full
theorem DtrLemma53 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by
  exact_mod_cast h₀
theorem DtrGoal (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, a i ≥ n := by
  have hpos : ∀ i ∈ Finset.range n, 0 < a i := by
    intro i hi
    have hp : ∏ j ∈ Finset.range n, a j ≠ 0 := by rw [h₀]; exact one_ne_zero
    have ha := (Finset.prod_ne_zero_iff.mp hp) i hi
    exact lt_of_le_of_ne zero_le (Ne.symm ha)
  have hne : ∀ i ∈ Finset.range n, (a i : ℝ) ≠ 0 := by
    intro i hi
    exact ne_of_gt (by exact_mod_cast hpos i hi)
  have hlog := Real.log_prod (fun i hi => hne i hi)
  have hsum : ∑ i ∈ Finset.range n, Real.log (a i : ℝ) ≤
      ∑ i ∈ Finset.range n, ((a i : ℝ) - 1) := by
    apply Finset.sum_le_sum
    intro i hi
    exact Real.log_le_sub_one_of_pos (by exact_mod_cast hpos i hi)
  rw [← hlog, (@DtrLemma53 a n h₀)] at hsum
  simp only [NNReal.coe_one, Real.log_one, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  have hr : (n : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by linarith
  exact_mod_cast hr
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∑ i ∈ Finset.range n, a i ≥ n) := @DtrGoal a n h₀
#print axioms DtrGoal
end S2Run_M047_off0_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off0_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M047_off0_6_3_full.DtrLemma53".toName]
  logInfo ("S2PASS/M047_off0_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off0_6_4_lemma
theorem DtrLemma64 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by
  exact_mod_cast h₀
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∏ i ∈ Finset.range n, (a i : ℝ) = 1) := @DtrLemma64 a n h₀
#print axioms DtrLemma64
end S2Run_M047_off0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_off0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on3_4_1_lemma
theorem DtrLemma41 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (0 : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by
  apply Finset.sum_nonneg
  intro i hi
  positivity
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ((0 : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ)) := @DtrLemma41 a n h₀
#print axioms DtrLemma41
end S2Run_M047_on3_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on3_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on3_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on3_4_2_lemma
theorem DtrLemma42 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, Real.log (a i) = 0 := by
  have hne : ∀ i ∈ Finset.range n, (a i : ℝ) ≠ 0 := by
    intro i hi
    have hz : a i ≠ 0 := (Finset.prod_ne_zero_iff.mp (by rw [h₀]; norm_num)) i hi
    exact_mod_cast hz
  have hp : (∏ i ∈ Finset.range n, (a i : ℝ)) = 1 := by
    exact_mod_cast h₀
  rw [← Real.log_prod hne, hp]
  norm_num
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∑ i ∈ Finset.range n, Real.log (a i) = 0) := @DtrLemma42 a n h₀
#print axioms DtrLemma42
end S2Run_M047_on3_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on3_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on3_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on3_5_3_lemma
theorem DtrLemma21 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∀ i ∈ Finset.range n, a i ≠ 0 := by
  intro i hi
  have hp : (∏ j ∈ Finset.range n, a j) ≠ 0 := by rw [h₀]; exact one_ne_zero
  exact (Finset.prod_ne_zero_iff.mp hp) i hi
theorem DtrLemma42 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, Real.log (a i) = 0 := by
  have hne : ∀ i ∈ Finset.range n, (a i : ℝ) ≠ 0 := by
    intro i hi
    have hz : a i ≠ 0 := (Finset.prod_ne_zero_iff.mp (by rw [h₀]; norm_num)) i hi
    exact_mod_cast hz
  have hp : (∏ i ∈ Finset.range n, (a i : ℝ)) = 1 := by
    exact_mod_cast h₀
  rw [← Real.log_prod hne, hp]
  norm_num
theorem DtrLemma53 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (n : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by
  have hpos : ∀ i ∈ Finset.range n, 0 < (a i : ℝ) := by
    intro i hi
    have hz : (a i : ℝ) ≠ 0 := by exact_mod_cast (@DtrLemma21 a n h₀) i hi
    exact lt_of_le_of_ne (by positivity) (Ne.symm hz)
  have hlog : ∑ i ∈ Finset.range n, Real.log (a i) ≤
      ∑ i ∈ Finset.range n, ((a i : ℝ) - 1) := by
    apply Finset.sum_le_sum
    intro i hi
    exact Real.log_le_sub_one_of_pos (hpos i hi)
  rw [(@DtrLemma42 a n h₀)] at hlog
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at hlog
  linarith
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ((n : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ)) := @DtrLemma53 a n h₀
#print axioms DtrLemma53
end S2Run_M047_on3_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on3_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M047_on3_5_3_lemma.DtrLemma21".toName,"S2Run_M047_on3_5_3_lemma.DtrLemma42".toName]
  logInfo ("S2PASS/M047_on3_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on3_5_3_full
theorem DtrLemma21 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∀ i ∈ Finset.range n, a i ≠ 0 := by
  intro i hi
  have hp : (∏ j ∈ Finset.range n, a j) ≠ 0 := by rw [h₀]; exact one_ne_zero
  exact (Finset.prod_ne_zero_iff.mp hp) i hi
theorem DtrLemma42 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, Real.log (a i) = 0 := by
  have hne : ∀ i ∈ Finset.range n, (a i : ℝ) ≠ 0 := by
    intro i hi
    have hz : a i ≠ 0 := (Finset.prod_ne_zero_iff.mp (by rw [h₀]; norm_num)) i hi
    exact_mod_cast hz
  have hp : (∏ i ∈ Finset.range n, (a i : ℝ)) = 1 := by
    exact_mod_cast h₀
  rw [← Real.log_prod hne, hp]
  norm_num
theorem DtrGoal (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, a i ≥ n := by
  have hpos : ∀ i ∈ Finset.range n, 0 < (a i : ℝ) := by
    intro i hi
    have hz : (a i : ℝ) ≠ 0 := by exact_mod_cast (@DtrLemma21 a n h₀) i hi
    exact lt_of_le_of_ne (by positivity) (Ne.symm hz)
  have hlog : ∑ i ∈ Finset.range n, Real.log (a i) ≤
      ∑ i ∈ Finset.range n, ((a i : ℝ) - 1) := by
    apply Finset.sum_le_sum
    intro i hi
    exact Real.log_le_sub_one_of_pos (hpos i hi)
  rw [(@DtrLemma42 a n h₀)] at hlog
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at hlog
  have hreal : (n : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by linarith
  exact_mod_cast hreal
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∑ i ∈ Finset.range n, a i ≥ n) := @DtrGoal a n h₀
#print axioms DtrGoal
end S2Run_M047_on3_5_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on3_5_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M047_on3_5_3_full.DtrLemma21".toName,"S2Run_M047_on3_5_3_full.DtrLemma42".toName]
  logInfo ("S2PASS/M047_on3_5_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on3_6_2_lemma
theorem DtrLemma21 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∀ i ∈ Finset.range n, a i ≠ 0 := by
  intro i hi
  have hp : (∏ j ∈ Finset.range n, a j) ≠ 0 := by rw [h₀]; exact one_ne_zero
  exact (Finset.prod_ne_zero_iff.mp hp) i hi
theorem DtrLemma42 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, Real.log (a i) = 0 := by
  have hne : ∀ i ∈ Finset.range n, (a i : ℝ) ≠ 0 := by
    intro i hi
    have hz : a i ≠ 0 := (Finset.prod_ne_zero_iff.mp (by rw [h₀]; norm_num)) i hi
    exact_mod_cast hz
  have hp : (∏ i ∈ Finset.range n, (a i : ℝ)) = 1 := by
    exact_mod_cast h₀
  rw [← Real.log_prod hne, hp]
  norm_num
theorem DtrLemma53 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (n : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by
  have hpos : ∀ i ∈ Finset.range n, 0 < (a i : ℝ) := by
    intro i hi
    have hz : (a i : ℝ) ≠ 0 := by exact_mod_cast (@DtrLemma21 a n h₀) i hi
    exact lt_of_le_of_ne (by positivity) (Ne.symm hz)
  have hlog : ∑ i ∈ Finset.range n, Real.log (a i) ≤
      ∑ i ∈ Finset.range n, ((a i : ℝ) - 1) := by
    apply Finset.sum_le_sum
    intro i hi
    exact Real.log_le_sub_one_of_pos (hpos i hi)
  rw [(@DtrLemma42 a n h₀)] at hlog
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at hlog
  linarith
theorem DtrLemma62 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (n : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by
  exact (@DtrLemma53 a n h₀)
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ((n : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ)) := @DtrLemma62 a n h₀
#print axioms DtrLemma62
end S2Run_M047_on3_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on3_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M047_on3_6_2_lemma.DtrLemma21".toName,"S2Run_M047_on3_6_2_lemma.DtrLemma42".toName,"S2Run_M047_on3_6_2_lemma.DtrLemma53".toName]
  logInfo ("S2PASS/M047_on3_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on3_6_2_full
theorem DtrLemma21 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∀ i ∈ Finset.range n, a i ≠ 0 := by
  intro i hi
  have hp : (∏ j ∈ Finset.range n, a j) ≠ 0 := by rw [h₀]; exact one_ne_zero
  exact (Finset.prod_ne_zero_iff.mp hp) i hi
theorem DtrLemma42 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, Real.log (a i) = 0 := by
  have hne : ∀ i ∈ Finset.range n, (a i : ℝ) ≠ 0 := by
    intro i hi
    have hz : a i ≠ 0 := (Finset.prod_ne_zero_iff.mp (by rw [h₀]; norm_num)) i hi
    exact_mod_cast hz
  have hp : (∏ i ∈ Finset.range n, (a i : ℝ)) = 1 := by
    exact_mod_cast h₀
  rw [← Real.log_prod hne, hp]
  norm_num
theorem DtrLemma53 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (n : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by
  have hpos : ∀ i ∈ Finset.range n, 0 < (a i : ℝ) := by
    intro i hi
    have hz : (a i : ℝ) ≠ 0 := by exact_mod_cast (@DtrLemma21 a n h₀) i hi
    exact lt_of_le_of_ne (by positivity) (Ne.symm hz)
  have hlog : ∑ i ∈ Finset.range n, Real.log (a i) ≤
      ∑ i ∈ Finset.range n, ((a i : ℝ) - 1) := by
    apply Finset.sum_le_sum
    intro i hi
    exact Real.log_le_sub_one_of_pos (hpos i hi)
  rw [(@DtrLemma42 a n h₀)] at hlog
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at hlog
  linarith
theorem DtrGoal (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, a i ≥ n := by
  exact_mod_cast (@DtrLemma53 a n h₀)
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∑ i ∈ Finset.range n, a i ≥ n) := @DtrGoal a n h₀
#print axioms DtrGoal
end S2Run_M047_on3_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on3_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M047_on3_6_2_full.DtrLemma21".toName,"S2Run_M047_on3_6_2_full.DtrLemma42".toName,"S2Run_M047_on3_6_2_full.DtrLemma53".toName]
  logInfo ("S2PASS/M047_on3_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on3_6_3_lemma
theorem DtrLemma21 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∀ i ∈ Finset.range n, a i ≠ 0 := by
  intro i hi
  have hp : (∏ j ∈ Finset.range n, a j) ≠ 0 := by rw [h₀]; exact one_ne_zero
  exact (Finset.prod_ne_zero_iff.mp hp) i hi
theorem DtrLemma42 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, Real.log (a i) = 0 := by
  have hne : ∀ i ∈ Finset.range n, (a i : ℝ) ≠ 0 := by
    intro i hi
    have hz : a i ≠ 0 := (Finset.prod_ne_zero_iff.mp (by rw [h₀]; norm_num)) i hi
    exact_mod_cast hz
  have hp : (∏ i ∈ Finset.range n, (a i : ℝ)) = 1 := by
    exact_mod_cast h₀
  rw [← Real.log_prod hne, hp]
  norm_num
theorem DtrLemma53 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (n : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by
  have hpos : ∀ i ∈ Finset.range n, 0 < (a i : ℝ) := by
    intro i hi
    have hz : (a i : ℝ) ≠ 0 := by exact_mod_cast (@DtrLemma21 a n h₀) i hi
    exact lt_of_le_of_ne (by positivity) (Ne.symm hz)
  have hlog : ∑ i ∈ Finset.range n, Real.log (a i) ≤
      ∑ i ∈ Finset.range n, ((a i : ℝ) - 1) := by
    apply Finset.sum_le_sum
    intro i hi
    exact Real.log_le_sub_one_of_pos (hpos i hi)
  rw [(@DtrLemma42 a n h₀)] at hlog
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at hlog
  linarith
theorem DtrLemma63 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (n : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by
  exact (@DtrLemma53 a n h₀)
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ((n : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ)) := @DtrLemma63 a n h₀
#print axioms DtrLemma63
end S2Run_M047_on3_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on3_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M047_on3_6_3_lemma.DtrLemma21".toName,"S2Run_M047_on3_6_3_lemma.DtrLemma42".toName,"S2Run_M047_on3_6_3_lemma.DtrLemma53".toName]
  logInfo ("S2PASS/M047_on3_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on3_6_3_full
theorem DtrLemma21 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∀ i ∈ Finset.range n, a i ≠ 0 := by
  intro i hi
  have hp : (∏ j ∈ Finset.range n, a j) ≠ 0 := by rw [h₀]; exact one_ne_zero
  exact (Finset.prod_ne_zero_iff.mp hp) i hi
theorem DtrLemma42 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, Real.log (a i) = 0 := by
  have hne : ∀ i ∈ Finset.range n, (a i : ℝ) ≠ 0 := by
    intro i hi
    have hz : a i ≠ 0 := (Finset.prod_ne_zero_iff.mp (by rw [h₀]; norm_num)) i hi
    exact_mod_cast hz
  have hp : (∏ i ∈ Finset.range n, (a i : ℝ)) = 1 := by
    exact_mod_cast h₀
  rw [← Real.log_prod hne, hp]
  norm_num
theorem DtrLemma53 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (n : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by
  have hpos : ∀ i ∈ Finset.range n, 0 < (a i : ℝ) := by
    intro i hi
    have hz : (a i : ℝ) ≠ 0 := by exact_mod_cast (@DtrLemma21 a n h₀) i hi
    exact lt_of_le_of_ne (by positivity) (Ne.symm hz)
  have hlog : ∑ i ∈ Finset.range n, Real.log (a i) ≤
      ∑ i ∈ Finset.range n, ((a i : ℝ) - 1) := by
    apply Finset.sum_le_sum
    intro i hi
    exact Real.log_le_sub_one_of_pos (hpos i hi)
  rw [(@DtrLemma42 a n h₀)] at hlog
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at hlog
  linarith
theorem DtrGoal (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, a i ≥ n := by
  exact_mod_cast (@DtrLemma53 a n h₀)
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∑ i ∈ Finset.range n, a i ≥ n) := @DtrGoal a n h₀
#print axioms DtrGoal
end S2Run_M047_on3_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on3_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M047_on3_6_3_full.DtrLemma21".toName,"S2Run_M047_on3_6_3_full.DtrLemma42".toName,"S2Run_M047_on3_6_3_full.DtrLemma53".toName]
  logInfo ("S2PASS/M047_on3_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on0_4_2_lemma
theorem DtrLemma42 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by
  exact_mod_cast h₀
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∏ i ∈ Finset.range n, (a i : ℝ) = 1) := @DtrLemma42 a n h₀
#print axioms DtrLemma42
end S2Run_M047_on0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on0_4_4_lemma
theorem DtrLemma44 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by
  exact_mod_cast h₀
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∏ i ∈ Finset.range n, (a i : ℝ) = 1) := @DtrLemma44 a n h₀
#print axioms DtrLemma44
end S2Run_M047_on0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on0_5_1_lemma
theorem DtrLemma51 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by
  exact_mod_cast h₀
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∏ i ∈ Finset.range n, (a i : ℝ) = 1) := @DtrLemma51 a n h₀
#print axioms DtrLemma51
end S2Run_M047_on0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on0_5_3_lemma
theorem DtrLemma53 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by
  exact_mod_cast h₀
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∏ i ∈ Finset.range n, (a i : ℝ) = 1) := @DtrLemma53 a n h₀
#print axioms DtrLemma53
end S2Run_M047_on0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on0_5_4_lemma
theorem DtrLemma54 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by
  exact_mod_cast h₀
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∏ i ∈ Finset.range n, (a i : ℝ) = 1) := @DtrLemma54 a n h₀
#print axioms DtrLemma54
end S2Run_M047_on0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on0_6_1_lemma
theorem DtrLemma61 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by
  exact_mod_cast h₀
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∏ i ∈ Finset.range n, (a i : ℝ) = 1) := @DtrLemma61 a n h₀
#print axioms DtrLemma61
end S2Run_M047_on0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on0_6_2_lemma
theorem DtrLemma62 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by
  exact_mod_cast h₀
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∏ i ∈ Finset.range n, (a i : ℝ) = 1) := @DtrLemma62 a n h₀
#print axioms DtrLemma62
end S2Run_M047_on0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on0_6_3_lemma
theorem DtrLemma63 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by
  exact_mod_cast h₀
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∏ i ∈ Finset.range n, (a i : ℝ) = 1) := @DtrLemma63 a n h₀
#print axioms DtrLemma63
end S2Run_M047_on0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_on0_6_4_lemma
theorem DtrLemma64 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by
  exact_mod_cast h₀
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∏ i ∈ Finset.range n, (a i : ℝ) = 1) := @DtrLemma64 a n h₀
#print axioms DtrLemma64
end S2Run_M047_on0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_on0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_on0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off4_4_1_lemma
theorem DtrLemma41 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : 0 ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by
  exact Finset.sum_nonneg fun i _ => NNReal.coe_nonneg (a i)
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (0 ≤ ∑ i ∈ Finset.range n, (a i : ℝ)) := @DtrLemma41 a n h₀
#print axioms DtrLemma41
end S2Run_M047_off4_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off4_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_off4_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off4_4_2_lemma
theorem DtrLemma42 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by
  rw [← NNReal.coe_prod, h₀]
  norm_num
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∏ i ∈ Finset.range n, (a i : ℝ) = 1) := @DtrLemma42 a n h₀
#print axioms DtrLemma42
end S2Run_M047_off4_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off4_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_off4_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off4_4_3_lemma
theorem DtrLemma43 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by
  exact_mod_cast h₀
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∏ i ∈ Finset.range n, (a i : ℝ) = 1) := @DtrLemma43 a n h₀
#print axioms DtrLemma43
end S2Run_M047_off4_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off4_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_off4_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off4_4_4_lemma
theorem DtrLemma44 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : 0 ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by
  exact Finset.sum_nonneg fun i _ => (a i).coe_nonneg
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (0 ≤ ∑ i ∈ Finset.range n, (a i : ℝ)) := @DtrLemma44 a n h₀
#print axioms DtrLemma44
end S2Run_M047_off4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_off4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off4_5_1_lemma
theorem DtrLemma51 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by
  rw [← NNReal.coe_prod, h₀]
  norm_num
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∏ i ∈ Finset.range n, (a i : ℝ) = 1) := @DtrLemma51 a n h₀
#print axioms DtrLemma51
end S2Run_M047_off4_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off4_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_off4_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off4_5_2_lemma
theorem DtrLemma52 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by
  rw [← NNReal.coe_prod, h₀]
  norm_num
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∏ i ∈ Finset.range n, (a i : ℝ) = 1) := @DtrLemma52 a n h₀
#print axioms DtrLemma52
end S2Run_M047_off4_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off4_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_off4_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off4_5_3_lemma
theorem DtrLemma53 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by
  exact_mod_cast h₀
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∏ i ∈ Finset.range n, (a i : ℝ) = 1) := @DtrLemma53 a n h₀
#print axioms DtrLemma53
end S2Run_M047_off4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_off4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off4_5_4_lemma
theorem DtrLemma54 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : 0 ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by
  exact Finset.sum_nonneg fun i _ => (a i).coe_nonneg
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (0 ≤ ∑ i ∈ Finset.range n, (a i : ℝ)) := @DtrLemma54 a n h₀
#print axioms DtrLemma54
end S2Run_M047_off4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_off4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off4_6_1_lemma
theorem DtrLemma61 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by
  exact_mod_cast h₀
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∏ i ∈ Finset.range n, (a i : ℝ) = 1) := @DtrLemma61 a n h₀
#print axioms DtrLemma61
end S2Run_M047_off4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_off4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off4_6_2_lemma
theorem DtrLemma62 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by
  rw [← NNReal.coe_prod, h₀]
  norm_num
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∏ i ∈ Finset.range n, (a i : ℝ) = 1) := @DtrLemma62 a n h₀
#print axioms DtrLemma62
end S2Run_M047_off4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_off4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off4_6_3_lemma
theorem DtrLemma63 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by
  exact_mod_cast h₀
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∏ i ∈ Finset.range n, (a i : ℝ) = 1) := @DtrLemma63 a n h₀
#print axioms DtrLemma63
end S2Run_M047_off4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off4_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_off4_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off4_6_4_lemma
theorem DtrLemma64 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∀ i ∈ Finset.range n, a i ≠ 0 := by
  intro i hi
  have hprod : (∏ j ∈ Finset.range n, a j) ≠ 0 := by rw [h₀]; norm_num
  exact (Finset.prod_ne_zero_iff.mp hprod) i hi
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∀ i ∈ Finset.range n, a i ≠ 0) := @DtrLemma64 a n h₀
#print axioms DtrLemma64
end S2Run_M047_off4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_off4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off2_4_2_lemma
theorem DtrLemma42 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∀ x : ℝ, 0 < x → 1 + Real.log x ≤ x := by
  intro x hx
  have h := Real.log_le_sub_one_of_pos hx
  linarith
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∀ x : ℝ, 0 < x → 1 + Real.log x ≤ x) := @DtrLemma42 a n h₀
#print axioms DtrLemma42
end S2Run_M047_off2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_off2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off2_4_3_lemma
theorem DtrLemma43 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∀ i ∈ Finset.range n, Real.log (a i : ℝ) ≤ (a i : ℝ) - 1 := by
  intro i hi
  exact Real.log_le_sub_one_of_pos (by exact_mod_cast lt_of_le_of_ne zero_le (Ne.symm ((Finset.prod_ne_zero_iff.mp (by rw [h₀]; exact one_ne_zero)) i hi)))
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∀ i ∈ Finset.range n, Real.log (a i : ℝ) ≤ (a i : ℝ) - 1) := @DtrLemma43 a n h₀
#print axioms DtrLemma43
end S2Run_M047_off2_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off2_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_off2_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off2_4_4_lemma
theorem DtrLemma44 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (0 : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by
  exact Finset.sum_nonneg fun i _ => NNReal.coe_nonneg (a i)
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ((0 : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ)) := @DtrLemma44 a n h₀
#print axioms DtrLemma44
end S2Run_M047_off2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_off2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off2_5_2_lemma
theorem DtrLemma52 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∀ x : ℝ, 0 < x → 1 + Real.log x ≤ x := by
  intro x hx
  have h := Real.log_le_sub_one_of_pos hx
  linarith
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∀ x : ℝ, 0 < x → 1 + Real.log x ≤ x) := @DtrLemma52 a n h₀
#print axioms DtrLemma52
end S2Run_M047_off2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_off2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off2_5_3_lemma
theorem DtrLemma53 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, Real.log (a i : ℝ) ≤ ∑ i ∈ Finset.range n, ((a i : ℝ) - 1) := by
  apply Finset.sum_le_sum
  intro i hi
  exact Real.log_le_sub_one_of_pos (by exact_mod_cast (show 0 < a i from by
    have hp : ∏ j ∈ Finset.range n, a j ≠ 0 := by rw [h₀]; exact one_ne_zero
    exact lt_of_le_of_ne zero_le (Ne.symm ((Finset.prod_ne_zero_iff.mp hp) i hi))))
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∑ i ∈ Finset.range n, Real.log (a i : ℝ) ≤ ∑ i ∈ Finset.range n, ((a i : ℝ) - 1)) := @DtrLemma53 a n h₀
#print axioms DtrLemma53
end S2Run_M047_off2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_off2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off2_5_4_lemma
theorem DtrLemma54 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (0 : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by
  exact Finset.sum_nonneg fun i _ => (a i).coe_nonneg
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ((0 : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ)) := @DtrLemma54 a n h₀
#print axioms DtrLemma54
end S2Run_M047_off2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_off2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off2_6_2_lemma
theorem DtrLemma62 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∀ x : ℝ, 0 < x → 1 + Real.log x ≤ x := by
  intro x hx
  have h := Real.log_le_sub_one_of_pos hx
  linarith
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∀ x : ℝ, 0 < x → 1 + Real.log x ≤ x) := @DtrLemma62 a n h₀
#print axioms DtrLemma62
end S2Run_M047_off2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_off2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off2_6_3_lemma
theorem DtrLemma63 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by
  exact_mod_cast h₀
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∏ i ∈ Finset.range n, (a i : ℝ) = 1) := @DtrLemma63 a n h₀
#print axioms DtrLemma63
end S2Run_M047_off2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_off2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off2_6_3_full
theorem DtrGoal (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∑ i ∈ Finset.range n, a i ≥ n := by
  have hpos : ∀ i ∈ Finset.range n, 0 < a i := by
    intro i hi
    have hp : ∏ j ∈ Finset.range n, a j ≠ 0 := by rw [h₀]; exact one_ne_zero
    have ha := (Finset.prod_ne_zero_iff.mp hp) i hi
    exact lt_of_le_of_ne zero_le (Ne.symm ha)
  have hne : ∀ i ∈ Finset.range n, (a i : ℝ) ≠ 0 := by
    intro i hi
    exact ne_of_gt (by exact_mod_cast hpos i hi)
  have hlog := Real.log_prod (fun i hi => hne i hi)
  have hprod : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by
    exact_mod_cast h₀
  have hsum : ∑ i ∈ Finset.range n, Real.log (a i : ℝ) ≤
      ∑ i ∈ Finset.range n, ((a i : ℝ) - 1) := by
    apply Finset.sum_le_sum
    intro i hi
    exact Real.log_le_sub_one_of_pos (by exact_mod_cast hpos i hi)
  rw [← hlog, hprod] at hsum
  simp only [NNReal.coe_one, Real.log_one, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  have hr : (n : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by linarith
  exact_mod_cast hr
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∑ i ∈ Finset.range n, a i ≥ n) := @DtrGoal a n h₀
#print axioms DtrGoal
end S2Run_M047_off2_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off2_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_off2_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_off2_6_4_lemma
theorem DtrLemma64 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (0 : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ) := by
  exact Finset.sum_nonneg fun i _ => (a i).coe_nonneg
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ((0 : ℝ) ≤ ∑ i ∈ Finset.range n, (a i : ℝ)) := @DtrLemma64 a n h₀
#print axioms DtrLemma64
end S2Run_M047_off2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_off2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_off2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
