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

namespace S2Run_F5020_prefix_1_1_lemma
theorem DtrLemma11 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : n = 2 * (n / 2) := by
  obtain ⟨k, hk⟩ := h₀
  omega
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (n = 2 * (n / 2)) := @DtrLemma11 n h₀ h₁
#print axioms DtrLemma11
end S2Run_F5020_prefix_1_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_prefix_1_1_lemma.DtrLemma11".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_prefix_1_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_prefix_1_3_lemma
theorem DtrLemma13 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : ∀ m : ℕ, Nat.totient m ≤ m := by
  exact fun m => Nat.totient_le m
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (∀ m : ℕ, Nat.totient m ≤ m) := @DtrLemma13 n h₀ h₁
#print axioms DtrLemma13
end S2Run_F5020_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_prefix_1_4_lemma
theorem DtrLemma14 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : n % 2 = 0 := by
  exact Nat.even_iff.mp h₀
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (n % 2 = 0) := @DtrLemma14 n h₀ h₁
#print axioms DtrLemma14
end S2Run_F5020_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_prefix_2_3_lemma
theorem DtrLemma23 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : ∀ m : ℕ, Odd m → Nat.totient (2 * m) ≤ m := by
  intro m hm
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr hm), Nat.totient_two, one_mul]
  exact Nat.totient_le m
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (∀ m : ℕ, Odd m → Nat.totient (2 * m) ≤ m) := @DtrLemma23 n h₀ h₁
#print axioms DtrLemma23
end S2Run_F5020_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_prefix_2_4_lemma
theorem DtrLemma24 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : n % 2 = 0 := by
  exact Nat.even_iff.mp h₀
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (n % 2 = 0) := @DtrLemma24 n h₀ h₁
#print axioms DtrLemma24
end S2Run_F5020_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M006_prefix_2_4_lemma
theorem DtrLemma24 (m x : ℤ) (h₀ : 10 ≤ m) (h₁ : m ≤ 99) (h₂ : 6 * x % m = 1) (h₃ : (x - 6 ^ 2) % m = 0) : m ∣ 215 := by
  have hd₁ : m ∣ 6 * x - 1 := by
    apply Int.dvd_of_emod_eq_zero
    rw [Int.sub_emod, h₂]
    simp
  have hd₂ : m ∣ x - 36 := Int.dvd_of_emod_eq_zero h₃
  have h := dvd_sub hd₁ (dvd_mul_of_dvd_right hd₂ 6)
  have heq : (6 * x - 1) - 6 * (x - 36) = 215 := by ring
  rwa [heq] at h
example (m x : ℤ) (h₀ : 10 ≤ m) (h₁ : m ≤ 99) (h₂ : 6 * x % m = 1) (h₃ : (x - 6 ^ 2) % m = 0) : (m ∣ 215) := @DtrLemma24 m x h₀ h₁ h₂ h₃
#print axioms DtrLemma24
end S2Run_M006_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M006_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M006_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M006_prefix_3_1_lemma
theorem DtrLemma24 (m x : ℤ) (h₀ : 10 ≤ m) (h₁ : m ≤ 99) (h₂ : 6 * x % m = 1) (h₃ : (x - 6 ^ 2) % m = 0) : m ∣ 215 := by
  have hd₁ : m ∣ 6 * x - 1 := by
    apply Int.dvd_of_emod_eq_zero
    rw [Int.sub_emod, h₂]
    simp
  have hd₂ : m ∣ x - 36 := Int.dvd_of_emod_eq_zero h₃
  have h := dvd_sub hd₁ (dvd_mul_of_dvd_right hd₂ 6)
  have heq : (6 * x - 1) - 6 * (x - 36) = 215 := by ring
  rwa [heq] at h
theorem DtrLemma31 (m x : ℤ) (h₀ : 10 ≤ m) (h₁ : m ≤ 99) (h₂ : 6 * x % m = 1) (h₃ : (x - 6 ^ 2) % m = 0) : m ∣ 215 := by
  exact (@DtrLemma24 m x h₀ h₁ h₂ h₃)
example (m x : ℤ) (h₀ : 10 ≤ m) (h₁ : m ≤ 99) (h₂ : 6 * x % m = 1) (h₃ : (x - 6 ^ 2) % m = 0) : (m ∣ 215) := @DtrLemma31 m x h₀ h₁ h₂ h₃
#print axioms DtrLemma31
end S2Run_M006_prefix_3_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M006_prefix_3_1_lemma.DtrLemma31".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M006_prefix_3_1_lemma.DtrLemma24".toName]
  logInfo ("S2PASS/M006_prefix_3_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M006_prefix_3_1_full
theorem DtrLemma24 (m x : ℤ) (h₀ : 10 ≤ m) (h₁ : m ≤ 99) (h₂ : 6 * x % m = 1) (h₃ : (x - 6 ^ 2) % m = 0) : m ∣ 215 := by
  have hd₁ : m ∣ 6 * x - 1 := by
    apply Int.dvd_of_emod_eq_zero
    rw [Int.sub_emod, h₂]
    simp
  have hd₂ : m ∣ x - 36 := Int.dvd_of_emod_eq_zero h₃
  have h := dvd_sub hd₁ (dvd_mul_of_dvd_right hd₂ 6)
  have heq : (6 * x - 1) - 6 * (x - 36) = 215 := by ring
  rwa [heq] at h
theorem DtrGoal (m x : ℤ) (h₀ : 10 ≤ m) (h₁ : m ≤ 99) (h₂ : 6 * x % m = 1) (h₃ : (x - 6 ^ 2) % m = 0) : m = (43) := by
  have hmpos : 0 < m := by omega
  rcases (@DtrLemma24 m x h₀ h₁ h₂ h₃) with ⟨k, hk⟩
  have hkpos : 0 < k := by
    by_contra h
    have hk0 : k ≤ 0 := by omega
    have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hmpos) hk0
    omega
  have hk21 : k ≤ 21 := by
    have h := mul_le_mul_of_nonneg_right (show (10 : ℤ) ≤ m by omega) (le_of_lt hkpos)
    omega
  interval_cases k <;> omega
example (m x : ℤ) (h₀ : 10 ≤ m) (h₁ : m ≤ 99) (h₂ : 6 * x % m = 1) (h₃ : (x - 6 ^ 2) % m = 0) : (m = (43)) := @DtrGoal m x h₀ h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_M006_prefix_3_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M006_prefix_3_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M006_prefix_3_1_full.DtrLemma24".toName]
  logInfo ("S2PASS/M006_prefix_3_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M006_prefix_3_4_full
theorem DtrGoal (m x : ℤ) (h₀ : 10 ≤ m) (h₁ : m ≤ 99) (h₂ : 6 * x % m = 1) (h₃ : (x - 6 ^ 2) % m = 0) : m = (43) := by
  have hd₁ : m ∣ 6 * x - 1 := by
    apply Int.dvd_of_emod_eq_zero
    rw [Int.sub_emod, h₂]
    simp
  have hd₂ : m ∣ x - 36 := Int.dvd_of_emod_eq_zero h₃
  have hd : m ∣ 215 := by
    have h := dvd_sub hd₁ (dvd_mul_of_dvd_right hd₂ 6)
    have heq : (6 * x - 1) - 6 * (x - 36) = 215 := by ring
    rwa [heq] at h
  interval_cases m <;> norm_num at hd <;> norm_num
example (m x : ℤ) (h₀ : 10 ≤ m) (h₁ : m ≤ 99) (h₂ : 6 * x % m = 1) (h₃ : (x - 6 ^ 2) % m = 0) : (m = (43)) := @DtrGoal m x h₀ h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_M006_prefix_3_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M006_prefix_3_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M006_prefix_3_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M101_prefix_1_1_lemma
theorem DtrLemma11 (x y : ℕ) (h₀ : 0 < x ∧ 0 < y) (h₁ : x * y + (x + y) = 71) (h₂ : x ^ 2 * y + x * y ^ 2 = 880) : (x : ℤ) * (y : ℤ) ≥ (x : ℤ) + (y : ℤ) - 1 := by
  have hx : 0 ≤ (x : ℤ) - 1 := by omega
  have hy : 0 ≤ (y : ℤ) - 1 := by omega
  nlinarith [mul_nonneg hx hy]
example (x y : ℕ) (h₀ : 0 < x ∧ 0 < y) (h₁ : x * y + (x + y) = 71) (h₂ : x ^ 2 * y + x * y ^ 2 = 880) : ((x : ℤ) * (y : ℤ) ≥ (x : ℤ) + (y : ℤ) - 1) := @DtrLemma11 x y h₀ h₁ h₂
#print axioms DtrLemma11
end S2Run_M101_prefix_1_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M101_prefix_1_1_lemma.DtrLemma11".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M101_prefix_1_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M101_prefix_3_1_lemma
theorem DtrLemma31 (x y : ℕ) (h₀ : 0 < x ∧ 0 < y) (h₁ : x * y + (x + y) = 71) (h₂ : x ^ 2 * y + x * y ^ 2 = 880) : ((x : ℤ) + (y : ℤ) - 16) * ((x : ℤ) + (y : ℤ) - 55) = 0 := by
  have h1' : (x : ℤ) * (y : ℤ) + ((x : ℤ) + (y : ℤ)) = 71 := by exact_mod_cast h₁
  have h2' : (x : ℤ) ^ 2 * (y : ℤ) + (x : ℤ) * (y : ℤ) ^ 2 = 880 := by exact_mod_cast h₂
  have heq : ((x : ℤ) + (y : ℤ)) * ((x : ℤ) * (y : ℤ) + ((x : ℤ) + (y : ℤ))) =
      ((x : ℤ) ^ 2 * (y : ℤ) + (x : ℤ) * (y : ℤ) ^ 2) + ((x : ℤ) + (y : ℤ)) ^ 2 := by ring
  have hq : ((x : ℤ) + (y : ℤ)) ^ 2 - 71 * ((x : ℤ) + (y : ℤ)) + 880 = 0 := by
    nlinarith [h1', h2', heq]
  nlinarith [hq]
example (x y : ℕ) (h₀ : 0 < x ∧ 0 < y) (h₁ : x * y + (x + y) = 71) (h₂ : x ^ 2 * y + x * y ^ 2 = 880) : (((x : ℤ) + (y : ℤ) - 16) * ((x : ℤ) + (y : ℤ) - 55) = 0) := @DtrLemma31 x y h₀ h₁ h₂
#print axioms DtrLemma31
end S2Run_M101_prefix_3_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M101_prefix_3_1_lemma.DtrLemma31".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M101_prefix_3_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M101_prefix_3_1_full
theorem DtrGoal (x y : ℕ) (h₀ : 0 < x ∧ 0 < y) (h₁ : x * y + (x + y) = 71) (h₂ : x ^ 2 * y + x * y ^ 2 = 880) : x ^ 2 + y ^ 2 = (146) := by
  have hb : (x : ℤ) * (y : ℤ) ≥ (x : ℤ) + (y : ℤ) - 1 := by
    have hx : 0 ≤ (x : ℤ) - 1 := by omega
    have hy : 0 ≤ (y : ℤ) - 1 := by omega
    nlinarith [mul_nonneg hx hy]
  have h1' : (x : ℤ) * (y : ℤ) + ((x : ℤ) + (y : ℤ)) = 71 := by exact_mod_cast h₁
  have h2' : (x : ℤ) ^ 2 * (y : ℤ) + (x : ℤ) * (y : ℤ) ^ 2 = 880 := by exact_mod_cast h₂
  have heq : ((x : ℤ) + (y : ℤ)) * ((x : ℤ) * (y : ℤ) + ((x : ℤ) + (y : ℤ))) =
      ((x : ℤ) ^ 2 * (y : ℤ) + (x : ℤ) * (y : ℤ) ^ 2) + ((x : ℤ) + (y : ℤ)) ^ 2 := by ring
  have hq : ((x : ℤ) + (y : ℤ)) ^ 2 - 71 * ((x : ℤ) + (y : ℤ)) + 880 = 0 := by
    nlinarith [h1', h2', heq]
  have hs : (x : ℤ) + (y : ℤ) = 16 := by
    have hle : (x : ℤ) + (y : ℤ) ≤ 36 := by linarith
    nlinarith [hq]
  have hval : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = 146 := by nlinarith
  exact_mod_cast hval
example (x y : ℕ) (h₀ : 0 < x ∧ 0 < y) (h₁ : x * y + (x + y) = 71) (h₂ : x ^ 2 * y + x * y ^ 2 = 880) : (x ^ 2 + y ^ 2 = (146)) := @DtrGoal x y h₀ h₁ h₂
#print axioms DtrGoal
end S2Run_M101_prefix_3_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M101_prefix_3_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M101_prefix_3_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M101_prefix_3_3_lemma
theorem DtrLemma33 (x y : ℕ) (h₀ : 0 < x ∧ 0 < y) (h₁ : x * y + (x + y) = 71) (h₂ : x ^ 2 * y + x * y ^ 2 = 880) : ((x : ℤ) + y) * (x * y : ℤ) = 880 := by
  have h := h₂
  push_cast at h ⊢
  nlinarith [h]
example (x y : ℕ) (h₀ : 0 < x ∧ 0 < y) (h₁ : x * y + (x + y) = 71) (h₂ : x ^ 2 * y + x * y ^ 2 = 880) : (((x : ℤ) + y) * (x * y : ℤ) = 880) := @DtrLemma33 x y h₀ h₁ h₂
#print axioms DtrLemma33
end S2Run_M101_prefix_3_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M101_prefix_3_3_lemma.DtrLemma33".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M101_prefix_3_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M101_prefix_3_3_full
theorem DtrGoal (x y : ℕ) (h₀ : 0 < x ∧ 0 < y) (h₁ : x * y + (x + y) = 71) (h₂ : x ^ 2 * y + x * y ^ 2 = 880) : x ^ 2 + y ^ 2 = (146) := by
  let s := x + y
  let p := x * y
  have hs : s + p = 71 := by simpa [s, p, Nat.add_comm] using h₁
  have hsp : s * p = 880 := by
    dsimp [s, p]
    nlinarith [h₂]
  have hsZ : (s : ℤ) + (p : ℤ) = 71 := by exact_mod_cast hs
  have hspZ : (s : ℤ) * (p : ℤ) = 880 := by exact_mod_cast hsp
  have hsq : ((s : ℤ) - (p : ℤ)) ^ 2 = 1521 := by nlinarith [hsZ, hspZ]
  have hf : ((s : ℤ) - (p : ℤ) - 39) * ((s : ℤ) - (p : ℤ) + 39) = 0 := by
    nlinarith [hsq]
  rcases mul_eq_zero.mp hf with h | h
  · have hp : p = 16 := by omega
    have hs' : s = 55 := by omega
    have hxy : x * y = 16 := by exact_mod_cast hp
    have hx : x ≤ 16 := by
      have := Nat.le_mul_of_pos_right x h₀.2
      omega
    have hy : y ≤ 16 := by
      have := Nat.le_mul_of_pos_left y h₀.1
      omega
    omega
  · have hp : p = 55 := by omega
    have hs' : s = 16 := by omega
    have hpZ : (p : ℤ) = 55 := by exact_mod_cast hp
    have hsZ' : (s : ℤ) = 16 := by exact_mod_cast hs'
    have hxyZ : (x : ℤ) + y = 16 := by exact_mod_cast hs'
    have hgoalZ : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = 146 := by
      dsimp [s, p] at hsZ' hpZ
      push_cast at hsZ' hpZ
      nlinarith [hxyZ, hsZ', hpZ]
    exact_mod_cast hgoalZ
example (x y : ℕ) (h₀ : 0 < x ∧ 0 < y) (h₁ : x * y + (x + y) = 71) (h₂ : x ^ 2 * y + x * y ^ 2 = 880) : (x ^ 2 + y ^ 2 = (146)) := @DtrGoal x y h₀ h₁ h₂
#print axioms DtrGoal
end S2Run_M101_prefix_3_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M101_prefix_3_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M101_prefix_3_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M101_prefix_3_4_lemma
theorem DtrLemma34 (x y : ℕ) (h₀ : 0 < x ∧ 0 < y) (h₁ : x * y + (x + y) = 71) (h₂ : x ^ 2 * y + x * y ^ 2 = 880) : (x : ℤ) * (y : ℤ) * ((x : ℤ) + (y : ℤ)) = 880 := by
  have hp : x * y * (x + y) = 880 := by nlinarith [h₂]
  exact_mod_cast hp
example (x y : ℕ) (h₀ : 0 < x ∧ 0 < y) (h₁ : x * y + (x + y) = 71) (h₂ : x ^ 2 * y + x * y ^ 2 = 880) : ((x : ℤ) * (y : ℤ) * ((x : ℤ) + (y : ℤ)) = 880) := @DtrLemma34 x y h₀ h₁ h₂
#print axioms DtrLemma34
end S2Run_M101_prefix_3_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M101_prefix_3_4_lemma.DtrLemma34".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M101_prefix_3_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
