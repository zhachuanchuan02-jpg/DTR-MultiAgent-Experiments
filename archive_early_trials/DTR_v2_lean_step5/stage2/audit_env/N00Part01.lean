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
namespace S2Run_M021_prefix_1_1_lemma
theorem DtrLemma11 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ∀ x : ℕ, x ∈ S → x < 1000 := by
  intro x hx
  exact ((h₀ x).mp hx).2.1
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (∀ x : ℕ, x ∈ S → x < 1000) := @DtrLemma11 S h₀
#print axioms DtrLemma11
end S2Run_M021_prefix_1_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_prefix_1_1_lemma.DtrLemma11".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_prefix_1_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_prefix_1_4_lemma
theorem DtrLemma14 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : S = (Finset.range 1000).filter (fun x : ℕ => 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hx
    exact ⟨h₀ x |>.mp hx |>.2.1, (h₀ x).mp hx⟩
  · rintro ⟨hx, hp⟩
    exact (h₀ x).mpr ⟨hp.1, hx, hp.2.2⟩
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (S = (Finset.range 1000).filter (fun x : ℕ => 0 < x ∧ x < 1000 ∧ x.divisors.card = 3)) := @DtrLemma14 S h₀
#print axioms DtrLemma14
end S2Run_M021_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_prefix_2_1_lemma
theorem DtrLemma21 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ∀ x : ℕ, x ∈ S → x < 1000 := by
  intro x hx
  exact ((h₀ x).mp hx).2.1
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (∀ x : ℕ, x ∈ S → x < 1000) := @DtrLemma21 S h₀
#print axioms DtrLemma21
end S2Run_M021_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_prefix_3_2_lemma
theorem DtrLemma32 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11 := by
  decide
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11) := @DtrLemma32 S h₀
#print axioms DtrLemma32
end S2Run_M021_prefix_3_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_prefix_3_2_lemma.DtrLemma32".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_prefix_3_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0025_prefix_1_3_lemma
theorem DtrLemma13 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∀ a : Fin 2011 → ℝ, (∀ i, 0 < a i) → ∀ i j : Fin 2011, i < j → ((1 + a i) * (1 + a j)) / 2010 ≤ a j - a i → 1 / 2010 ≤ a j / (1 + a j) - a i / (1 + a i) := by
  intro a ha i j hij h
  have hi : 0 < 1 + a i := by linarith [ha i]
  have hj : 0 < 1 + a j := by linarith [ha j]
  have heq : a j / (1 + a j) - a i / (1 + a i) = (a j - a i) / ((1 + a i) * (1 + a j)) := by
    field_simp
    ring
  rw [heq]
  apply (le_div_iff₀ (mul_pos hi hj)).2
  nlinarith
example (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : (∀ a : Fin 2011 → ℝ, (∀ i, 0 < a i) → ∀ i j : Fin 2011, i < j → ((1 + a i) * (1 + a j)) / 2010 ≤ a j - a i → 1 / 2010 ≤ a j / (1 + a j) - a i / (1 + a i)) := @DtrLemma13 a ha ha'
#print axioms DtrLemma13
end S2Run_F0025_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0025_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0025_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1731_prefix_3_1_full
theorem DtrGoal (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c ≤ 1) : 1 / a + 1 / b + 1 / c ≥ 1 + 6 / (a + b + c) := by
  let x := 1 / a
  let y := 1 / b
  let z := 1 / c
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have hz : 0 < z := by dsimp [z]; positivity
  have hp : 1 ≤ x * y * z := by
    have h := mul_le_mul_of_nonneg_left habc (by positivity : 0 ≤ x * y * z)
    have hid : a * b * c * (x * y * z) = 1 := by
      dsimp [x, y, z]
      field_simp
    nlinarith
  have hsos : 27 * x * y * z ≤ (x + y + z) ^ 3 := by
    have h1 := mul_nonneg hx.le (sq_nonneg (y - z))
    have h2 := mul_nonneg hy.le (sq_nonneg (z - x))
    have h3 := mul_nonneg hz.le (sq_nonneg (x - y))
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
  have hs : 3 ≤ x + y + z := by
    by_contra h
    have ht : 0 < (x + y + z) ^ 2 + 3 * (x + y + z) + 9 := by
      nlinarith [sq_nonneg (x + y + z)]
    have hn := mul_nonneg (by linarith : 0 ≤ 3 - (x + y + z)) ht.le
    nlinarith
  have hsq : 9 * x * y * z ≤ (x + y + z) * (x * y + y * z + z * x) := by
    have h1 := mul_nonneg hx.le (sq_nonneg (y - z))
    have h2 := mul_nonneg hy.le (sq_nonneg (z - x))
    have h3 := mul_nonneg hz.le (sq_nonneg (x - y))
    nlinarith
  have hq : 0 < x * y + y * z + z * x := by positivity
  have hmain : 6 * x * y * z ≤ (x + y + z - 1) * (x * y + y * z + z * x) := by
    have h := mul_nonneg (by linarith : 0 ≤ x + y + z - 3) hq.le
    nlinarith
  have hden : 0 < a + b + c := by positivity
  have hqden : 0 < a * b + a * c + b * c := by positivity
  have hrden : 0 < a * b * c := by positivity
  have hh := hmain
  dsimp [x, y, z] at hh
  field_simp [ha.ne', hb.ne', hc.ne', hden.ne', hqden.ne', hrden.ne'] at hh ⊢
  nlinarith [hh]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c ≤ 1) : (1 / a + 1 / b + 1 / c ≥ 1 + 6 / (a + b + c)) := @DtrGoal a b c ha hb hc habc
#print axioms DtrGoal
end S2Run_F1731_prefix_3_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1731_prefix_3_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1731_prefix_3_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_prefix_1_3_lemma
theorem DtrLemma13 (a b c : ℝ) : ∀ x y z : ℝ, |x - y| ≤ 1 + ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 6 := by
  intro x y z
  nlinarith [sq_abs (x - y), sq_nonneg (|x - y| - 2), sq_nonneg (2 * (y - z) + (x - y))]
example (a b c : ℝ) : (∀ x y z : ℝ, |x - y| ≤ 1 + ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 6) := @DtrLemma13 a b c
#print axioms DtrLemma13
end S2Run_F0996_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_prefix_2_3_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
example (a b c : ℝ) : (∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma23 a b c
#print axioms DtrLemma23
end S2Run_F0996_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_prefix_2_4_lemma
theorem DtrLemma24 (a b c : ℝ) : ∀ x y z : ℝ, |x - y| ≤ 1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by
  intro x y z
  have h1 : |x - y| ≤ 1 + (x - y) ^ 2 / 4 := by
    have hs := sq_nonneg (|x - y| - 2)
    nlinarith [sq_abs (x - y)]
  have h2 : (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 ≥ 3 / 2 * (x - y) ^ 2 := by
    nlinarith [sq_nonneg (x + y - 2 * z)]
  nlinarith
example (a b c : ℝ) : (∀ x y z : ℝ, |x - y| ≤ 1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6) := @DtrLemma24 a b c
#print axioms DtrLemma24
end S2Run_F0996_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_prefix_3_1_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma31 (a b c : ℝ) : a * b + b * c + c * a + 1 + (1 / 6) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have H := (@DtrLemma23 a b c) a b c
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
example (a b c : ℝ) : (a * b + b * c + c * a + 1 + (1 / 6) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrLemma31 a b c
#print axioms DtrLemma31
end S2Run_F0996_prefix_3_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_prefix_3_1_lemma.DtrLemma31".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_prefix_3_1_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_prefix_3_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_prefix_3_3_lemma
theorem DtrLemma33 (a b c : ℝ) : 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  ring
example (a b c : ℝ) : (1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma33 a b c
#print axioms DtrLemma33
end S2Run_F0996_prefix_3_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_prefix_3_3_lemma.DtrLemma33".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_prefix_3_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_prefix_1_4_lemma
theorem DtrLemma14 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, 2 ^ i < 2 ^ j → 2 ^ i * 2 ≤ 2 ^ j := by
  intro i j h
  have hij : i < j := by
    by_contra hn
    have hji : j ≤ i := Nat.le_of_not_gt hn
    have hle := Nat.pow_le_pow_right (by omega : 0 < 2) hji
    omega
  calc
    2 ^ i * 2 = 2 ^ (i + 1) := by ring
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ i j : ℕ, 2 ^ i < 2 ^ j → 2 ^ i * 2 ≤ 2 ^ j) := @DtrLemma14 S hS
#print axioms DtrLemma14
end S2Run_F2742_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2742_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_prefix_2_4_lemma
theorem DtrLemma24 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  intro i j h
  calc
    2 ^ i * 2 = 2 ^ (i + 1) := by ring
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j) := @DtrLemma24 S hS
#print axioms DtrLemma24
end S2Run_F2742_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2742_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_prefix_1_4_lemma
theorem DtrLemma14 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a + b) * (b + c) * (c + a) = a * a * b + a * b * b + b * b * c + b * c * c + c * c * a + c * a * a + 2 * a * b * c := by
  ring
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a + b) * (b + c) * (c + a) = a * a * b + a * b * b + b * b * c + b * c * c + c * c * a + c * a * a + 2 * a * b * c) := @DtrLemma14 a b c ha hb hc habc
#print axioms DtrLemma14
end S2Run_F0686_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_prefix_2_1_lemma
theorem DtrLemma21 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : a * b * c = 1 := by
  exact habc
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a * b * c = 1) := @DtrLemma21 a b c ha hb hc habc
#print axioms DtrLemma21
end S2Run_F0686_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_prefix_2_2_lemma
theorem DtrLemma22 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a + b) * (b + c) * (c + a) = (a + b + c) * (a * b + b * c + c * a) - a * b * c := by
  ring
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a + b) * (b + c) * (c + a) = (a + b + c) * (a * b + b * c + c * a) - a * b * c) := @DtrLemma22 a b c ha hb hc habc
#print axioms DtrLemma22
end S2Run_F0686_prefix_2_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_prefix_2_2_lemma.DtrLemma22".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_prefix_2_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4755_prefix_1_2_lemma
theorem DtrLemma12 (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : ((4 * n : ℕ) : ZMod (4 * n + 1)) = -1 := by
  have h := ZMod.natCast_self (4 * n + 1)
  push_cast at h ⊢
  linear_combination h
example (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : (((4 * n : ℕ) : ZMod (4 * n + 1)) = -1) := @DtrLemma12 n h h1
#print axioms DtrLemma12
end S2Run_F4755_prefix_1_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4755_prefix_1_2_lemma.DtrLemma12".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4755_prefix_1_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_prefix_1_2_lemma
theorem DtrLemma12 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 - 1 = 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) := by
  intro x
  have h2 : Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := Real.cos_two_mul x
  have h3 : Real.cos (3 * x) = 4 * Real.cos x ^ 3 - 3 * Real.cos x := Real.cos_three_mul x
  rw [h2, h3]
  ring
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 - 1 = 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1)) := @DtrLemma12 S h₀
#print axioms DtrLemma12
end S2Run_M044_prefix_1_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_prefix_1_2_lemma.DtrLemma12".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_prefix_1_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_prefix_2_1_lemma
theorem DtrLemma21 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  intro x
  rw [Real.cos_two_mul, Real.cos_three_mul]
  constructor <;> intro h <;> nlinarith [h]
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0) := @DtrLemma21 S h₀
#print axioms DtrLemma21
end S2Run_M044_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_prefix_2_2_lemma
theorem DtrLemma22 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 - 1 = 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) := by
  intro x
  rw [Real.cos_two_mul x, Real.cos_three_mul x]
  ring
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 - 1 = 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1)) := @DtrLemma22 S h₀
#print axioms DtrLemma22
end S2Run_M044_prefix_2_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_prefix_2_2_lemma.DtrLemma22".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_prefix_2_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_prefix_3_2_lemma
theorem DtrLemma32 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 0 → Real.cos x ^ 2 = 1 / 2 := by
  intro x h
  rw [Real.cos_two_mul] at h
  linarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos (2 * x) = 0 → Real.cos x ^ 2 = 1 / 2) := @DtrLemma32 S h₀
#print axioms DtrLemma32
end S2Run_M044_prefix_3_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_prefix_3_2_lemma.DtrLemma32".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_prefix_3_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_prefix_3_4_lemma
theorem DtrLemma34 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 = 1 / 2 ↔ Real.cos (2 * x) = 0 := by
  intro x
  rw [Real.cos_two_mul]
  constructor <;> intro h <;> nlinarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 = 1 / 2 ↔ Real.cos (2 * x) = 0) := @DtrLemma34 S h₀
#print axioms DtrLemma34
end S2Run_M044_prefix_3_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_prefix_3_4_lemma.DtrLemma34".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_prefix_3_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_prefix_1_1_lemma
theorem DtrLemma11 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ a : ℕ → ℝ, (∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) → ∀ n ≥ 1, a (n + 8) = 16 * a n := by
  intro a h n hn
  have r : ∀ m ≥ 1, a (m + 2) = 2 * a (m + 1) - 2 * a m := by
    intro m hm
    have hh := h m hm
    linarith
  have h1 := r n hn
  have h2 := r (n + 1) (by omega)
  have h3 := r (n + 2) (by omega)
  have h4 := r (n + 3) (by omega)
  have h5 := r (n + 4) (by omega)
  have h6 := r (n + 5) (by omega)
  have h7 := r (n + 6) (by omega)
  simp only [Nat.add_assoc] at h1 h2 h3 h4 h5 h6 h7 ⊢
  norm_num at h1 h2 h3 h4 h5 h6 h7 ⊢
  linarith
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (∀ a : ℕ → ℝ, (∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) → ∀ n ≥ 1, a (n + 8) = 16 * a n) := @DtrLemma11 a h₁ h₂ h₃
#print axioms DtrLemma11
end S2Run_F3576_prefix_1_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_prefix_1_1_lemma.DtrLemma11".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_prefix_1_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_prefix_1_2_lemma
theorem DtrLemma12 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
  intro n hn
  have hA := h₃ n hn
  have hB := h₃ (n + 1) (by omega)
  have hC := h₃ (n + 2) (by omega)
  have hD := h₃ (n + 3) (by omega)
  linarith
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (∀ n ≥ 1, a (n + 4) = -4 * a n) := @DtrLemma12 a h₁ h₂ h₃
#print axioms DtrLemma12
end S2Run_F3576_prefix_1_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_prefix_1_2_lemma.DtrLemma12".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_prefix_1_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_prefix_1_4_lemma
theorem DtrLemma14 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ n ≥ 1, a (n + 4) = -4 * a n := by
  intro n hn
  have h0 := h₃ n hn
  have h1 := h₃ (n + 1) (by omega)
  have h2 := h₃ (n + 2) (by omega)
  linarith
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (∀ n ≥ 1, a (n + 4) = -4 * a n) := @DtrLemma14 a h₁ h₂ h₃
#print axioms DtrLemma14
end S2Run_F3576_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_prefix_2_2_lemma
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
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (∀ k : ℕ, a (4 * k + 4) = (-4 : ℝ) ^ (k + 1)) := @DtrLemma22 a h₁ h₂ h₃
#print axioms DtrLemma22
end S2Run_F3576_prefix_2_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_prefix_2_2_lemma.DtrLemma22".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_prefix_2_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_prefix_2_3_lemma
theorem DtrLemma23 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : ∀ n ≥ 1, a (n + 2) = 2 * a (n + 1) - 2 * a n := by
  intro n hn
  have h := h₃ n hn
  linarith
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (∀ n ≥ 1, a (n + 2) = 2 * a (n + 1) - 2 * a n) := @DtrLemma23 a h₁ h₂ h₃
#print axioms DtrLemma23
end S2Run_F3576_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3576_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3576_prefix_3_1_lemma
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
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : (a 2004 = (-4 : ℝ) ^ 501) := @DtrLemma31 a h₁ h₂ h₃
#print axioms DtrLemma31
end S2Run_F3576_prefix_3_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3576_prefix_3_1_lemma.DtrLemma31".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F3576_prefix_3_1_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/F3576_prefix_3_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0014_prefix_1_2_lemma
theorem DtrLemma12 (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : ∀ u v : ℝ, 1 ≤ u → 1 ≤ v → (u^2 - 2*u + 2)*(v^2 - 2*v + 2) ≤ (u*v)^2 - 2*(u*v) + 2 := by
  intro u v hu hv
  have ha : 0 ≤ u - 1 := sub_nonneg.mpr hu
  have hb : 0 ≤ v - 1 := sub_nonneg.mpr hv
  have h1 : 0 ≤ (u - 1)*(v - 1) := mul_nonneg ha hb
  have h2 : 0 ≤ (u - 1)^2*(v - 1) := mul_nonneg (sq_nonneg (u - 1)) hb
  have h3 : 0 ≤ (u - 1)*(v - 1)^2 := mul_nonneg ha (sq_nonneg (v - 1))
  have h4 : 0 ≤ (u - 1)^2*(v - 1)^2 := mul_nonneg (sq_nonneg (u - 1)) (sq_nonneg (v - 1))
  nlinarith
example (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : (∀ u v : ℝ, 1 ≤ u → 1 ≤ v → (u^2 - 2*u + 2)*(v^2 - 2*v + 2) ≤ (u*v)^2 - 2*(u*v) + 2) := @DtrLemma12 x y z hx hy hz
#print axioms DtrLemma12
end S2Run_F0014_prefix_1_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0014_prefix_1_2_lemma.DtrLemma12".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0014_prefix_1_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0014_prefix_1_2_full
theorem DtrGoal (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : (x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) * (z^2 - 2 * z + 2) ≤ (x * y * z)^2 - 2 * x * y * z + 2 := by
  have aux : ∀ u v : ℝ, 1 ≤ u → 1 ≤ v →
      (u^2 - 2*u + 2)*(v^2 - 2*v + 2) ≤ (u*v)^2 - 2*(u*v) + 2 := by
    intro u v hu hv
    have ha : 0 ≤ u - 1 := sub_nonneg.mpr hu
    have hb : 0 ≤ v - 1 := sub_nonneg.mpr hv
    have h1 : 0 ≤ (u - 1)*(v - 1) := mul_nonneg ha hb
    have h2 : 0 ≤ (u - 1)^2*(v - 1) := mul_nonneg (sq_nonneg (u - 1)) hb
    have h3 : 0 ≤ (u - 1)*(v - 1)^2 := mul_nonneg ha (sq_nonneg (v - 1))
    have h4 : 0 ≤ (u - 1)^2*(v - 1)^2 := mul_nonneg (sq_nonneg (u - 1)) (sq_nonneg (v - 1))
    nlinarith
  have hxy : 1 ≤ x*y := by nlinarith
  calc
    (x^2 - 2*x + 2)*(y^2 - 2*y + 2)*(z^2 - 2*z + 2)
        ≤ ((x*y)^2 - 2*(x*y) + 2)*(z^2 - 2*z + 2) :=
          mul_le_mul_of_nonneg_right (aux x y hx hy) (by nlinarith [sq_nonneg (z - 1)])
    _ ≤ (x*y*z)^2 - 2*x*y*z + 2 := by
          convert aux (x*y) z hxy hz using 1 <;> ring
example (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : ((x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) * (z^2 - 2 * z + 2) ≤ (x * y * z)^2 - 2 * x * y * z + 2) := @DtrGoal x y z hx hy hz
#print axioms DtrGoal
end S2Run_F0014_prefix_1_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0014_prefix_1_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0014_prefix_1_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0014_prefix_1_3_lemma
theorem DtrLemma13 (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : ∀ a b : ℝ, ((a * b) - 1) ^ 2 + 1 - ((a - 1) ^ 2 + 1) * ((b - 1) ^ 2 + 1) = 2 * (a - 1) * (b - 1) * (a + b - 1) := by
  intro a b
  ring
example (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : (∀ a b : ℝ, ((a * b) - 1) ^ 2 + 1 - ((a - 1) ^ 2 + 1) * ((b - 1) ^ 2 + 1) = 2 * (a - 1) * (b - 1) * (a + b - 1)) := @DtrLemma13 x y z hx hy hz
#print axioms DtrLemma13
end S2Run_F0014_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0014_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0014_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0014_prefix_1_3_full
theorem DtrGoal (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : (x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) * (z^2 - 2 * z + 2) ≤ (x * y * z)^2 - 2 * x * y * z + 2 := by
  have aux : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b →
      ((a - 1) ^ 2 + 1) * ((b - 1) ^ 2 + 1) ≤ (a * b - 1) ^ 2 + 1 := by
    intro a b ha hb
    have ha' : 0 ≤ a - 1 := sub_nonneg.mpr ha
    have hb' : 0 ≤ b - 1 := sub_nonneg.mpr hb
    have hp : 0 ≤ (a - 1) * (b - 1) := mul_nonneg ha' hb'
    have hs : 0 ≤ (a - 1) + (b - 1) + 1 := by linarith
    have hps : 0 ≤ ((a - 1) * (b - 1)) * ((a - 1) + (b - 1) + 1) := mul_nonneg hp hs
    nlinarith
  have hxy : 1 ≤ x * y := by
    have hp : 0 ≤ (x - 1) * (y - 1) :=
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
    nlinarith
  have h₁ := aux x y hx hy
  have h₂ := aux (x * y) z hxy hz
  have hz0 : 0 ≤ (z - 1) ^ 2 + 1 := by nlinarith [sq_nonneg (z - 1)]
  calc
    (x ^ 2 - 2 * x + 2) * (y ^ 2 - 2 * y + 2) * (z ^ 2 - 2 * z + 2) =
        (((x - 1) ^ 2 + 1) * ((y - 1) ^ 2 + 1)) * ((z - 1) ^ 2 + 1) := by ring
    _ ≤ ((x * y - 1) ^ 2 + 1) * ((z - 1) ^ 2 + 1) :=
      mul_le_mul_of_nonneg_right h₁ hz0
    _ ≤ (x * y * z - 1) ^ 2 + 1 := h₂
    _ = (x * y * z) ^ 2 - 2 * x * y * z + 2 := by ring
example (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : ((x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) * (z^2 - 2 * z + 2) ≤ (x * y * z)^2 - 2 * x * y * z + 2) := @DtrGoal x y z hx hy hz
#print axioms DtrGoal
end S2Run_F0014_prefix_1_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0014_prefix_1_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0014_prefix_1_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0014_prefix_1_4_lemma
theorem DtrLemma14 (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → (x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) ≤ (x * y)^2 - 2 * x * y + 2 := by
  intro x y hx hy
  have h : 0 ≤ 2 * (x - 1) * (y - 1) * (x + y - 1) := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx)) (sub_nonneg.mpr hy)) (by linarith)
  nlinarith [h]
example (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : (∀ x y : ℝ, 1 ≤ x → 1 ≤ y → (x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) ≤ (x * y)^2 - 2 * x * y + 2) := @DtrLemma14 x y z hx hy hz
#print axioms DtrLemma14
end S2Run_F0014_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0014_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0014_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0014_prefix_2_1_lemma
theorem DtrLemma21 (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → (x^2 - 2*x + 2)*(y^2 - 2*y + 2) ≤ (x*y)^2 - 2*x*y + 2 := by
  intro x y hx hy
  have ha : 0 ≤ x - 1 := by linarith
  have hb : 0 ≤ y - 1 := by linarith
  have hc : 0 ≤ x + y - 1 := by linarith
  nlinarith [mul_nonneg (mul_nonneg ha hb) hc]
example (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : (∀ x y : ℝ, 1 ≤ x → 1 ≤ y → (x^2 - 2*x + 2)*(y^2 - 2*y + 2) ≤ (x*y)^2 - 2*x*y + 2) := @DtrLemma21 x y z hx hy hz
#print axioms DtrLemma21
end S2Run_F0014_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0014_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0014_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0014_prefix_2_2_lemma
theorem DtrLemma22 (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : ∀ u v : ℝ, 1 ≤ u → 1 ≤ v → (u^2 - 2*u + 2)*(v^2 - 2*v + 2) ≤ (u*v)^2 - 2*(u*v) + 2 := by
  intro u v hu hv
  have ha : 0 ≤ u - 1 := sub_nonneg.mpr hu
  have hb : 0 ≤ v - 1 := sub_nonneg.mpr hv
  have h1 : 0 ≤ (u - 1)*(v - 1) := mul_nonneg ha hb
  have h2 : 0 ≤ (u - 1)^2*(v - 1) := mul_nonneg (sq_nonneg (u - 1)) hb
  have h3 : 0 ≤ (u - 1)*(v - 1)^2 := mul_nonneg ha (sq_nonneg (v - 1))
  have h4 : 0 ≤ (u - 1)^2*(v - 1)^2 := mul_nonneg (sq_nonneg (u - 1)) (sq_nonneg (v - 1))
  nlinarith
example (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : (∀ u v : ℝ, 1 ≤ u → 1 ≤ v → (u^2 - 2*u + 2)*(v^2 - 2*v + 2) ≤ (u*v)^2 - 2*(u*v) + 2) := @DtrLemma22 x y z hx hy hz
#print axioms DtrLemma22
end S2Run_F0014_prefix_2_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0014_prefix_2_2_lemma.DtrLemma22".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0014_prefix_2_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0014_prefix_2_2_full
theorem DtrLemma12 (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : ∀ u v : ℝ, 1 ≤ u → 1 ≤ v → (u^2 - 2*u + 2)*(v^2 - 2*v + 2) ≤ (u*v)^2 - 2*(u*v) + 2 := by
  intro u v hu hv
  have ha : 0 ≤ u - 1 := sub_nonneg.mpr hu
  have hb : 0 ≤ v - 1 := sub_nonneg.mpr hv
  have h1 : 0 ≤ (u - 1)*(v - 1) := mul_nonneg ha hb
  have h2 : 0 ≤ (u - 1)^2*(v - 1) := mul_nonneg (sq_nonneg (u - 1)) hb
  have h3 : 0 ≤ (u - 1)*(v - 1)^2 := mul_nonneg ha (sq_nonneg (v - 1))
  have h4 : 0 ≤ (u - 1)^2*(v - 1)^2 := mul_nonneg (sq_nonneg (u - 1)) (sq_nonneg (v - 1))
  nlinarith
theorem DtrGoal (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : (x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) * (z^2 - 2 * z + 2) ≤ (x * y * z)^2 - 2 * x * y * z + 2 := by
  have hxy : 1 ≤ x*y := by nlinarith
  have hzq : 0 ≤ z^2 - 2*z + 2 := by nlinarith [sq_nonneg (z - 1)]
  calc
    (x^2 - 2*x + 2)*(y^2 - 2*y + 2)*(z^2 - 2*z + 2)
        ≤ ((x*y)^2 - 2*(x*y) + 2)*(z^2 - 2*z + 2) :=
          mul_le_mul_of_nonneg_right ((@DtrLemma12 x y z hx hy hz) x y hx hy) hzq
    _ ≤ (x*y*z)^2 - 2*x*y*z + 2 := by
      convert (@DtrLemma12 x y z hx hy hz) (x*y) z hxy hz using 1 <;> ring
example (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : ((x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) * (z^2 - 2 * z + 2) ≤ (x * y * z)^2 - 2 * x * y * z + 2) := @DtrGoal x y z hx hy hz
#print axioms DtrGoal
end S2Run_F0014_prefix_2_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0014_prefix_2_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0014_prefix_2_2_full.DtrLemma12".toName]
  logInfo ("S2PASS/F0014_prefix_2_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0014_prefix_2_3_lemma
theorem DtrLemma23 (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → ((a - 1) ^ 2 + 1) * ((b - 1) ^ 2 + 1) ≤ (a * b - 1) ^ 2 + 1 := by
  intro a b ha hb
  have ha' : 0 ≤ a - 1 := sub_nonneg.mpr ha
  have hb' : 0 ≤ b - 1 := sub_nonneg.mpr hb
  have hp : 0 ≤ (a - 1) * (b - 1) := mul_nonneg ha' hb'
  have hs : 0 ≤ (a - 1) + (b - 1) + 1 := by linarith
  have hps : 0 ≤ ((a - 1) * (b - 1)) * ((a - 1) + (b - 1) + 1) := mul_nonneg hp hs
  nlinarith
example (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : (∀ a b : ℝ, 1 ≤ a → 1 ≤ b → ((a - 1) ^ 2 + 1) * ((b - 1) ^ 2 + 1) ≤ (a * b - 1) ^ 2 + 1) := @DtrLemma23 x y z hx hy hz
#print axioms DtrLemma23
end S2Run_F0014_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0014_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0014_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0014_prefix_2_3_full
theorem DtrGoal (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : (x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) * (z^2 - 2 * z + 2) ≤ (x * y * z)^2 - 2 * x * y * z + 2 := by
  have aux : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b →
      ((a - 1) ^ 2 + 1) * ((b - 1) ^ 2 + 1) ≤ (a * b - 1) ^ 2 + 1 := by
    intro a b ha hb
    have ha' : 0 ≤ a - 1 := sub_nonneg.mpr ha
    have hb' : 0 ≤ b - 1 := sub_nonneg.mpr hb
    have hp : 0 ≤ (a - 1) * (b - 1) := mul_nonneg ha' hb'
    have hs : 0 ≤ (a - 1) + (b - 1) + 1 := by linarith
    have hps : 0 ≤ ((a - 1) * (b - 1)) * ((a - 1) + (b - 1) + 1) := mul_nonneg hp hs
    nlinarith
  have hxy : 1 ≤ x * y := by
    have hp : 0 ≤ (x - 1) * (y - 1) :=
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
    nlinarith
  have h₁ := aux x y hx hy
  have h₂ := aux (x * y) z hxy hz
  have hz0 : 0 ≤ (z - 1) ^ 2 + 1 := by nlinarith [sq_nonneg (z - 1)]
  calc
    (x ^ 2 - 2 * x + 2) * (y ^ 2 - 2 * y + 2) * (z ^ 2 - 2 * z + 2)
        = ((x - 1) ^ 2 + 1) * ((y - 1) ^ 2 + 1) * ((z - 1) ^ 2 + 1) := by ring
    _ ≤ ((x * y - 1) ^ 2 + 1) * ((z - 1) ^ 2 + 1) :=
      mul_le_mul_of_nonneg_right h₁ hz0
    _ ≤ ((x * y * z - 1) ^ 2 + 1) := h₂
    _ = (x * y * z) ^ 2 - 2 * x * y * z + 2 := by ring
example (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : ((x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) * (z^2 - 2 * z + 2) ≤ (x * y * z)^2 - 2 * x * y * z + 2) := @DtrGoal x y z hx hy hz
#print axioms DtrGoal
end S2Run_F0014_prefix_2_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0014_prefix_2_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0014_prefix_2_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0014_prefix_2_4_full
theorem DtrLemma14 (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → (x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) ≤ (x * y)^2 - 2 * x * y + 2 := by
  intro x y hx hy
  have h : 0 ≤ 2 * (x - 1) * (y - 1) * (x + y - 1) := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx)) (sub_nonneg.mpr hy)) (by linarith)
  nlinarith [h]
theorem DtrGoal (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : (x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) * (z^2 - 2 * z + 2) ≤ (x * y * z)^2 - 2 * x * y * z + 2 := by
  have hxy : 1 ≤ x * y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  have hz0 : 0 ≤ z^2 - 2 * z + 2 := by
    nlinarith [sq_nonneg (z - 1)]
  calc
    (x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) * (z^2 - 2 * z + 2)
        ≤ ((x * y)^2 - 2 * x * y + 2) * (z^2 - 2 * z + 2) :=
          mul_le_mul_of_nonneg_right ((@DtrLemma14 x y z hx hy hz) x y hx hy) hz0
    _ ≤ (x * y * z)^2 - 2 * x * y * z + 2 := by
      simpa [mul_assoc] using (@DtrLemma14 x y z hx hy hz) (x * y) z hxy hz
example (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : ((x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) * (z^2 - 2 * z + 2) ≤ (x * y * z)^2 - 2 * x * y * z + 2) := @DtrGoal x y z hx hy hz
#print axioms DtrGoal
end S2Run_F0014_prefix_2_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0014_prefix_2_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0014_prefix_2_4_full.DtrLemma14".toName]
  logInfo ("S2PASS/F0014_prefix_2_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0014_prefix_3_2_full
theorem DtrLemma12 (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : ∀ u v : ℝ, 1 ≤ u → 1 ≤ v → (u^2 - 2*u + 2)*(v^2 - 2*v + 2) ≤ (u*v)^2 - 2*(u*v) + 2 := by
  intro u v hu hv
  have ha : 0 ≤ u - 1 := sub_nonneg.mpr hu
  have hb : 0 ≤ v - 1 := sub_nonneg.mpr hv
  have h1 : 0 ≤ (u - 1)*(v - 1) := mul_nonneg ha hb
  have h2 : 0 ≤ (u - 1)^2*(v - 1) := mul_nonneg (sq_nonneg (u - 1)) hb
  have h3 : 0 ≤ (u - 1)*(v - 1)^2 := mul_nonneg ha (sq_nonneg (v - 1))
  have h4 : 0 ≤ (u - 1)^2*(v - 1)^2 := mul_nonneg (sq_nonneg (u - 1)) (sq_nonneg (v - 1))
  nlinarith
theorem DtrGoal (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : (x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) * (z^2 - 2 * z + 2) ≤ (x * y * z)^2 - 2 * x * y * z + 2 := by
  have hxy : 1 ≤ x * y := by nlinarith
  have hzq : 0 ≤ z^2 - 2 * z + 2 := by nlinarith [sq_nonneg (z - 1)]
  calc
    (x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) * (z^2 - 2 * z + 2)
        ≤ ((x * y)^2 - 2 * (x * y) + 2) * (z^2 - 2 * z + 2) :=
      mul_le_mul_of_nonneg_right ((@DtrLemma12 x y z hx hy hz) x y hx hy) hzq
    _ ≤ (x * y * z)^2 - 2 * x * y * z + 2 := by
      convert (@DtrLemma12 x y z hx hy hz) (x * y) z hxy hz using 1 <;> ring
example (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : ((x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) * (z^2 - 2 * z + 2) ≤ (x * y * z)^2 - 2 * x * y * z + 2) := @DtrGoal x y z hx hy hz
#print axioms DtrGoal
end S2Run_F0014_prefix_3_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0014_prefix_3_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0014_prefix_3_2_full.DtrLemma12".toName]
  logInfo ("S2PASS/F0014_prefix_3_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0014_prefix_3_3_lemma
theorem DtrLemma33 (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : 1 ≤ x * y := by
  have hp : 0 ≤ (x - 1) * (y - 1) :=
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  nlinarith
example (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : (1 ≤ x * y) := @DtrLemma33 x y z hx hy hz
#print axioms DtrLemma33
end S2Run_F0014_prefix_3_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0014_prefix_3_3_lemma.DtrLemma33".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0014_prefix_3_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0014_prefix_3_4_full
theorem DtrLemma14 (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → (x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) ≤ (x * y)^2 - 2 * x * y + 2 := by
  intro x y hx hy
  have h : 0 ≤ 2 * (x - 1) * (y - 1) * (x + y - 1) := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx)) (sub_nonneg.mpr hy)) (by linarith)
  nlinarith [h]
theorem DtrGoal (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : (x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) * (z^2 - 2 * z + 2) ≤ (x * y * z)^2 - 2 * x * y * z + 2 := by
  have hxy : 1 ≤ x * y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  have hz0 : 0 ≤ z^2 - 2 * z + 2 := by
    nlinarith [sq_nonneg (z - 1)]
  calc
    (x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) * (z^2 - 2 * z + 2)
        ≤ ((x * y)^2 - 2 * x * y + 2) * (z^2 - 2 * z + 2) :=
          mul_le_mul_of_nonneg_right ((@DtrLemma14 x y z hx hy hz) x y hx hy) hz0
    _ ≤ (x * y * z)^2 - 2 * x * y * z + 2 := by
      simpa [mul_assoc] using (@DtrLemma14 x y z hx hy hz) (x * y) z hxy hz
example (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : ((x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) * (z^2 - 2 * z + 2) ≤ (x * y * z)^2 - 2 * x * y * z + 2) := @DtrGoal x y z hx hy hz
#print axioms DtrGoal
end S2Run_F0014_prefix_3_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0014_prefix_3_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0014_prefix_3_4_full.DtrLemma14".toName]
  logInfo ("S2PASS/F0014_prefix_3_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0667_prefix_1_1_lemma
theorem DtrLemma11 (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : (x - 2)^2 + (y - 3)^2 = 4 := by
  nlinarith
example (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : ((x - 2)^2 + (y - 3)^2 = 4) := @DtrLemma11 x y h
#print axioms DtrLemma11
end S2Run_F0667_prefix_1_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0667_prefix_1_1_lemma.DtrLemma11".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0667_prefix_1_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0667_prefix_1_1_full
theorem DtrGoal (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : 19 ≤ x^2 + y^2 + 12 * x + 6 * y ∧ x^2 + y^2 + 12 * x + 6 * y ≤ 99 := by
  have hs : (x - 2)^2 + (y - 3)^2 = 4 := by nlinarith
  have hc := sq_nonneg (16 * (y - 3) - 12 * (x - 2))
  constructor <;> nlinarith
example (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : (19 ≤ x^2 + y^2 + 12 * x + 6 * y ∧ x^2 + y^2 + 12 * x + 6 * y ≤ 99) := @DtrGoal x y h
#print axioms DtrGoal
end S2Run_F0667_prefix_1_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0667_prefix_1_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0667_prefix_1_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0667_prefix_1_2_lemma
theorem DtrLemma12 (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : (x - 2)^2 + (y - 3)^2 = 4 := by
  nlinarith [h]
example (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : ((x - 2)^2 + (y - 3)^2 = 4) := @DtrLemma12 x y h
#print axioms DtrLemma12
end S2Run_F0667_prefix_1_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0667_prefix_1_2_lemma.DtrLemma12".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0667_prefix_1_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0667_prefix_1_3_lemma
theorem DtrLemma13 (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : (4 * (x - 2) + 3 * (y - 3)) ^ 2 ≤ 100 := by
  have hc : (x - 2) ^ 2 + (y - 3) ^ 2 = 4 := by nlinarith [h]
  nlinarith [sq_nonneg (3 * (x - 2) - 4 * (y - 3)), hc]
example (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : ((4 * (x - 2) + 3 * (y - 3)) ^ 2 ≤ 100) := @DtrLemma13 x y h
#print axioms DtrLemma13
end S2Run_F0667_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0667_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0667_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0667_prefix_1_3_full
theorem DtrGoal (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : 19 ≤ x^2 + y^2 + 12 * x + 6 * y ∧ x^2 + y^2 + 12 * x + 6 * y ≤ 99 := by
  have hc : (x - 2) ^ 2 + (y - 3) ^ 2 = 4 := by nlinarith [h]
  have hs : (4 * (x - 2) + 3 * (y - 3)) ^ 2 ≤ 100 := by
    nlinarith [sq_nonneg (3 * (x - 2) - 4 * (y - 3)), hc]
  constructor <;>
    nlinarith [sq_nonneg (4 * (x - 2) + 3 * (y - 3) - 10),
      sq_nonneg (4 * (x - 2) + 3 * (y - 3) + 10)]
example (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : (19 ≤ x^2 + y^2 + 12 * x + 6 * y ∧ x^2 + y^2 + 12 * x + 6 * y ≤ 99) := @DtrGoal x y h
#print axioms DtrGoal
end S2Run_F0667_prefix_1_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0667_prefix_1_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0667_prefix_1_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0667_prefix_1_4_lemma
theorem DtrLemma14 (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : (x - 2)^2 + (y - 3)^2 = 4 := by
  nlinarith
example (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : ((x - 2)^2 + (y - 3)^2 = 4) := @DtrLemma14 x y h
#print axioms DtrLemma14
end S2Run_F0667_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0667_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0667_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0667_prefix_1_4_full
theorem DtrGoal (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : 19 ≤ x^2 + y^2 + 12 * x + 6 * y ∧ x^2 + y^2 + 12 * x + 6 * y ≤ 99 := by
  have hc : (x - 2)^2 + (y - 3)^2 = 4 := by nlinarith
  have hs := sq_nonneg (12 * (x - 2) - 16 * (y - 3))
  constructor <;> nlinarith [hc, hs]
example (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : (19 ≤ x^2 + y^2 + 12 * x + 6 * y ∧ x^2 + y^2 + 12 * x + 6 * y ≤ 99) := @DtrGoal x y h
#print axioms DtrGoal
end S2Run_F0667_prefix_1_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0667_prefix_1_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0667_prefix_1_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0667_prefix_2_1_lemma
theorem DtrLemma21 (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : (x - 2)^2 + (y - 3)^2 = 4 := by
  nlinarith
example (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : ((x - 2)^2 + (y - 3)^2 = 4) := @DtrLemma21 x y h
#print axioms DtrLemma21
end S2Run_F0667_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0667_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0667_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0667_prefix_2_3_lemma
theorem DtrLemma23 (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : (4 * (x - 2) + 3 * (y - 3)) ^ 2 ≤ 100 := by
  have hc : (x - 2) ^ 2 + (y - 3) ^ 2 = 4 := by nlinarith [h]
  nlinarith [sq_nonneg (3 * (x - 2) - 4 * (y - 3)), hc]
example (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : ((4 * (x - 2) + 3 * (y - 3)) ^ 2 ≤ 100) := @DtrLemma23 x y h
#print axioms DtrLemma23
end S2Run_F0667_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0667_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0667_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0667_prefix_2_3_full
theorem DtrLemma13 (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : (4 * (x - 2) + 3 * (y - 3)) ^ 2 ≤ 100 := by
  have hc : (x - 2) ^ 2 + (y - 3) ^ 2 = 4 := by nlinarith [h]
  nlinarith [sq_nonneg (3 * (x - 2) - 4 * (y - 3)), hc]
theorem DtrGoal (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : 19 ≤ x^2 + y^2 + 12 * x + 6 * y ∧ x^2 + y^2 + 12 * x + 6 * y ≤ 99 := by
  have hc : (x - 2) ^ 2 + (y - 3) ^ 2 = 4 := by nlinarith [h]
  constructor <;>
    nlinarith [(@DtrLemma13 x y h), sq_nonneg (4 * (x - 2) + 3 * (y - 3) - 10),
      sq_nonneg (4 * (x - 2) + 3 * (y - 3) + 10)]
example (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : (19 ≤ x^2 + y^2 + 12 * x + 6 * y ∧ x^2 + y^2 + 12 * x + 6 * y ≤ 99) := @DtrGoal x y h
#print axioms DtrGoal
end S2Run_F0667_prefix_2_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0667_prefix_2_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0667_prefix_2_3_full.DtrLemma13".toName]
  logInfo ("S2PASS/F0667_prefix_2_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0667_prefix_2_4_lemma
theorem DtrLemma24 (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : (x - 2)^2 + (y - 3)^2 = 4 := by
  nlinarith
example (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : ((x - 2)^2 + (y - 3)^2 = 4) := @DtrLemma24 x y h
#print axioms DtrLemma24
end S2Run_F0667_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0667_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0667_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0667_prefix_2_4_full
theorem DtrGoal (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : 19 ≤ x^2 + y^2 + 12 * x + 6 * y ∧ x^2 + y^2 + 12 * x + 6 * y ≤ 99 := by
  have hc : (x - 2)^2 + (y - 3)^2 = 4 := by nlinarith
  have hs := sq_nonneg (12 * (x - 2) - 16 * (y - 3))
  constructor <;> nlinarith [hc, hs]
example (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : (19 ≤ x^2 + y^2 + 12 * x + 6 * y ∧ x^2 + y^2 + 12 * x + 6 * y ≤ 99) := @DtrGoal x y h
#print axioms DtrGoal
end S2Run_F0667_prefix_2_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0667_prefix_2_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0667_prefix_2_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0667_prefix_3_1_lemma
theorem DtrLemma23 (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : (4 * (x - 2) + 3 * (y - 3)) ^ 2 ≤ 100 := by
  have hc : (x - 2) ^ 2 + (y - 3) ^ 2 = 4 := by nlinarith [h]
  nlinarith [sq_nonneg (3 * (x - 2) - 4 * (y - 3)), hc]
theorem DtrLemma31 (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : -10 ≤ 4 * (x - 2) + 3 * (y - 3) ∧ 4 * (x - 2) + 3 * (y - 3) ≤ 10 := by
  have h1 := sq_nonneg (4 * (x - 2) + 3 * (y - 3) - 10)
  have h2 := sq_nonneg (4 * (x - 2) + 3 * (y - 3) + 10)
  constructor <;> nlinarith [(@DtrLemma23 x y h)]
example (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : (-10 ≤ 4 * (x - 2) + 3 * (y - 3) ∧ 4 * (x - 2) + 3 * (y - 3) ≤ 10) := @DtrLemma31 x y h
#print axioms DtrLemma31
end S2Run_F0667_prefix_3_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0667_prefix_3_1_lemma.DtrLemma31".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0667_prefix_3_1_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F0667_prefix_3_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0667_prefix_3_1_full
theorem DtrLemma11 (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : (x - 2)^2 + (y - 3)^2 = 4 := by
  nlinarith
theorem DtrLemma23 (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : (4 * (x - 2) + 3 * (y - 3)) ^ 2 ≤ 100 := by
  have hc : (x - 2) ^ 2 + (y - 3) ^ 2 = 4 := by nlinarith [h]
  nlinarith [sq_nonneg (3 * (x - 2) - 4 * (y - 3)), hc]
theorem DtrGoal (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : 19 ≤ x^2 + y^2 + 12 * x + 6 * y ∧ x^2 + y^2 + 12 * x + 6 * y ≤ 99 := by
  have h1 := sq_nonneg (4 * (x - 2) + 3 * (y - 3) - 10)
  have h2 := sq_nonneg (4 * (x - 2) + 3 * (y - 3) + 10)
  constructor <;> nlinarith [(@DtrLemma11 x y h), (@DtrLemma23 x y h), h1, h2]
example (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : (19 ≤ x^2 + y^2 + 12 * x + 6 * y ∧ x^2 + y^2 + 12 * x + 6 * y ≤ 99) := @DtrGoal x y h
#print axioms DtrGoal
end S2Run_F0667_prefix_3_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0667_prefix_3_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0667_prefix_3_1_full.DtrLemma11".toName,"S2Run_F0667_prefix_3_1_full.DtrLemma23".toName]
  logInfo ("S2PASS/F0667_prefix_3_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0667_prefix_3_3_full
theorem DtrLemma13 (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : (4 * (x - 2) + 3 * (y - 3)) ^ 2 ≤ 100 := by
  have hc : (x - 2) ^ 2 + (y - 3) ^ 2 = 4 := by nlinarith [h]
  nlinarith [sq_nonneg (3 * (x - 2) - 4 * (y - 3)), hc]
theorem DtrGoal (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : 19 ≤ x^2 + y^2 + 12 * x + 6 * y ∧ x^2 + y^2 + 12 * x + 6 * y ≤ 99 := by
  have hc : (x - 2) ^ 2 + (y - 3) ^ 2 = 4 := by nlinarith [h]
  constructor <;>
    nlinarith [(@DtrLemma13 x y h), sq_nonneg (4 * (x - 2) + 3 * (y - 3) - 10),
      sq_nonneg (4 * (x - 2) + 3 * (y - 3) + 10)]
example (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : (19 ≤ x^2 + y^2 + 12 * x + 6 * y ∧ x^2 + y^2 + 12 * x + 6 * y ≤ 99) := @DtrGoal x y h
#print axioms DtrGoal
end S2Run_F0667_prefix_3_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0667_prefix_3_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0667_prefix_3_3_full.DtrLemma13".toName]
  logInfo ("S2PASS/F0667_prefix_3_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0667_prefix_3_4_lemma
theorem DtrLemma34 (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : (16 * (x - 2) + 12 * (y - 3)) ^ 2 ≤ 1600 := by
  have hc : (x - 2) ^ 2 + (y - 3) ^ 2 = 4 := by nlinarith
  have hs := sq_nonneg (12 * (x - 2) - 16 * (y - 3))
  nlinarith [hc, hs]
example (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : ((16 * (x - 2) + 12 * (y - 3)) ^ 2 ≤ 1600) := @DtrLemma34 x y h
#print axioms DtrLemma34
end S2Run_F0667_prefix_3_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0667_prefix_3_4_lemma.DtrLemma34".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0667_prefix_3_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0667_prefix_3_4_full
theorem DtrGoal (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : 19 ≤ x^2 + y^2 + 12 * x + 6 * y ∧ x^2 + y^2 + 12 * x + 6 * y ≤ 99 := by
  have hc : (x - 2) ^ 2 + (y - 3) ^ 2 = 4 := by nlinarith
  have hs := sq_nonneg (12 * (x - 2) - 16 * (y - 3))
  constructor <;> nlinarith [hc, hs]
example (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : (19 ≤ x^2 + y^2 + 12 * x + 6 * y ∧ x^2 + y^2 + 12 * x + 6 * y ≤ 99) := @DtrGoal x y h
#print axioms DtrGoal
end S2Run_F0667_prefix_3_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0667_prefix_3_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0667_prefix_3_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2339_prefix_1_4_lemma
theorem DtrLemma14 (x y z : ℝ) : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 2*(a*b+a*c+b*c)-4*(a^2*b+b^2*c+c^2*a)-2*(a^2+b^2+c^2) ≤ 0 := by
  intro a b c ha hb hc
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a),
    mul_nonneg (sq_nonneg a) hb, mul_nonneg (sq_nonneg b) hc,
    mul_nonneg (sq_nonneg c) ha]
example (x y z : ℝ) : (∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 2*(a*b+a*c+b*c)-4*(a^2*b+b^2*c+c^2*a)-2*(a^2+b^2+c^2) ≤ 0) := @DtrLemma14 x y z
#print axioms DtrLemma14
end S2Run_F2339_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2339_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2339_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2339_prefix_2_1_lemma
theorem DtrLemma21 (x y z : ℝ) : 2 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) ≤ x ^ 4 + y ^ 4 + z ^ 4 + (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) := by
  nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (y ^ 2 - z ^ 2), sq_nonneg (z ^ 2 - x ^ 2)]
example (x y z : ℝ) : (2 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) ≤ x ^ 4 + y ^ 4 + z ^ 4 + (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2)) := @DtrLemma21 x y z
#print axioms DtrLemma21
end S2Run_F2339_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2339_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2339_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2339_prefix_3_1_lemma
theorem DtrLemma31 (x y z : ℝ) : ∀ a : ℝ, (a ^ 2 + 1) / (2 * a ^ 2 + 1) ≥ 0 := by
  intro a
  exact div_nonneg (by positivity) (by positivity)
example (x y z : ℝ) : (∀ a : ℝ, (a ^ 2 + 1) / (2 * a ^ 2 + 1) ≥ 0) := @DtrLemma31 x y z
#print axioms DtrLemma31
end S2Run_F2339_prefix_3_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2339_prefix_3_1_lemma.DtrLemma31".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2339_prefix_3_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2339_prefix_3_3_lemma
theorem DtrLemma33 (x y z : ℝ) : 0 ≤ (2 * y ^ 2 + 1) / (2 * (2 * x ^ 2 + 1)) := by
  positivity
example (x y z : ℝ) : (0 ≤ (2 * y ^ 2 + 1) / (2 * (2 * x ^ 2 + 1))) := @DtrLemma33 x y z
#print axioms DtrLemma33
end S2Run_F2339_prefix_3_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2339_prefix_3_3_lemma.DtrLemma33".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2339_prefix_3_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5129_prefix_1_1_lemma
theorem DtrLemma11 (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : Nat.Prime 28603 := by
  norm_num
example (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : (Nat.Prime 28603) := @DtrLemma11 n hn h1 h2
#print axioms DtrLemma11
end S2Run_F5129_prefix_1_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5129_prefix_1_1_lemma.DtrLemma11".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5129_prefix_1_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1517_prefix_1_1_lemma
theorem DtrLemma11 (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : n ≥ 6 := by
  exact hn
example (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : (n ≥ 6) := @DtrLemma11 n hn h
#print axioms DtrLemma11
end S2Run_F1517_prefix_1_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1517_prefix_1_1_lemma.DtrLemma11".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1517_prefix_1_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2453_prefix_2_2_lemma
theorem DtrLemma22 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : ∀ a : ℝ, a * a = 1 → a * a = a → a = 1 := by
  intro a h1 h2
  nlinarith
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : (∀ a : ℝ, a * a = 1 → a * a = a → a = 1) := @DtrLemma22 f h
#print axioms DtrLemma22
end S2Run_F2453_prefix_2_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2453_prefix_2_2_lemma.DtrLemma22".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2453_prefix_2_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1314_prefix_1_1_lemma
theorem DtrLemma11 (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : (a + 1) ^ 2 + (b + 1) ^ 2 + (c + 1) ^ 2 + (d + 1) ^ 2 = 4 := by
  nlinarith [h₀, h₁]
example (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : ((a + 1) ^ 2 + (b + 1) ^ 2 + (c + 1) ^ 2 + (d + 1) ^ 2 = 4) := @DtrLemma11 a b c d h₀ h₁
#print axioms DtrLemma11
end S2Run_F1314_prefix_1_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1314_prefix_1_1_lemma.DtrLemma11".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1314_prefix_1_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1314_prefix_1_2_lemma
theorem DtrLemma12 (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : (a + 1) * (b + 1) + (a + 1) * (c + 1) + (a + 1) * (d + 1) + (b + 1) * (c + 1) + (b + 1) * (d + 1) + (c + 1) * (d + 1) = 0 := by
  nlinarith [h₀, h₁]
example (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : ((a + 1) * (b + 1) + (a + 1) * (c + 1) + (a + 1) * (d + 1) + (b + 1) * (c + 1) + (b + 1) * (d + 1) + (c + 1) * (d + 1) = 0) := @DtrLemma12 a b c d h₀ h₁
#print axioms DtrLemma12
end S2Run_F1314_prefix_1_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1314_prefix_1_2_lemma.DtrLemma12".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1314_prefix_1_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1314_prefix_1_3_lemma
theorem DtrLemma13 (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : (a + 1) ^ 2 + (b + 1) ^ 2 + (c + 1) ^ 2 + (d + 1) ^ 2 = 4 := by
  nlinarith [h₀, h₁]
example (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : ((a + 1) ^ 2 + (b + 1) ^ 2 + (c + 1) ^ 2 + (d + 1) ^ 2 = 4) := @DtrLemma13 a b c d h₀ h₁
#print axioms DtrLemma13
end S2Run_F1314_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1314_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1314_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1314_prefix_1_3_full
theorem DtrGoal (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : ∃ x, x ≤ -1 ∧ (x = a ∨ x = b ∨ x = c ∨ x = d) := by
  by_cases ha : a ≤ -1
  · exact ⟨a, ha, Or.inl rfl⟩
  · have ha' : -1 < a := lt_of_not_ge ha
    by_cases hb : b ≤ -1
    · exact ⟨b, hb, Or.inr (Or.inl rfl)⟩
    · have hb' : -1 < b := lt_of_not_ge hb
      by_cases hc : c ≤ -1
      · exact ⟨c, hc, Or.inr (Or.inr (Or.inl rfl))⟩
      · have hc' : -1 < c := lt_of_not_ge hc
        by_cases hd : d ≤ -1
        · exact ⟨d, hd, Or.inr (Or.inr (Or.inr rfl))⟩
        · have hd' : -1 < d := lt_of_not_ge hd
          exfalso
          have hs : (a + 1) + (b + 1) + (c + 1) + (d + 1) = 2 := by linarith
          have hsq : (a + 1) ^ 2 + (b + 1) ^ 2 + (c + 1) ^ 2 + (d + 1) ^ 2 = 4 := by
            nlinarith [h₀, h₁]
          have ha0 : 0 < a + 1 := by linarith
          have hb0 : 0 < b + 1 := by linarith
          have hc0 : 0 < c + 1 := by linarith
          have hd0 : 0 < d + 1 := by linarith
          have ha2 : a + 1 < 2 := by linarith
          have hb2 : b + 1 < 2 := by linarith
          have hc2 : c + 1 < 2 := by linarith
          have hd2 : d + 1 < 2 := by linarith
          nlinarith [mul_pos ha0 (sub_pos.mpr ha2), mul_pos hb0 (sub_pos.mpr hb2),
            mul_pos hc0 (sub_pos.mpr hc2), mul_pos hd0 (sub_pos.mpr hd2)]
example (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : (∃ x, x ≤ -1 ∧ (x = a ∨ x = b ∨ x = c ∨ x = d)) := @DtrGoal a b c d h₀ h₁
#print axioms DtrGoal
end S2Run_F1314_prefix_1_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1314_prefix_1_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1314_prefix_1_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1314_prefix_1_4_lemma
theorem DtrLemma14 (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : (a + 1) * (b + 1) + (a + 1) * (c + 1) + (a + 1) * (d + 1) + (b + 1) * (c + 1) + (b + 1) * (d + 1) + (c + 1) * (d + 1) = 0 := by
  nlinarith [h₀, h₁]
example (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : ((a + 1) * (b + 1) + (a + 1) * (c + 1) + (a + 1) * (d + 1) + (b + 1) * (c + 1) + (b + 1) * (d + 1) + (c + 1) * (d + 1) = 0) := @DtrLemma14 a b c d h₀ h₁
#print axioms DtrLemma14
end S2Run_F1314_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1314_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1314_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1314_prefix_1_4_full
theorem DtrGoal (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : ∃ x, x ≤ -1 ∧ (x = a ∨ x = b ∨ x = c ∨ x = d) := by
  by_contra h
  have ha : -1 < a := by
    by_contra ha
    exact h ⟨a, by linarith, Or.inl rfl⟩
  have hb : -1 < b := by
    by_contra hb
    exact h ⟨b, by linarith, Or.inr (Or.inl rfl)⟩
  have hc : -1 < c := by
    by_contra hc
    exact h ⟨c, by linarith, Or.inr (Or.inr (Or.inl rfl))⟩
  have hd : -1 < d := by
    by_contra hd
    exact h ⟨d, by linarith, Or.inr (Or.inr (Or.inr rfl))⟩
  have hab : 0 < (a + 1) * (b + 1) := mul_pos (by linarith) (by linarith)
  have hac : 0 < (a + 1) * (c + 1) := mul_pos (by linarith) (by linarith)
  have had : 0 < (a + 1) * (d + 1) := mul_pos (by linarith) (by linarith)
  have hbc : 0 < (b + 1) * (c + 1) := mul_pos (by linarith) (by linarith)
  have hbd : 0 < (b + 1) * (d + 1) := mul_pos (by linarith) (by linarith)
  have hcd : 0 < (c + 1) * (d + 1) := mul_pos (by linarith) (by linarith)
  nlinarith [h₀, h₁, hab, hac, had, hbc, hbd, hcd]
example (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : (∃ x, x ≤ -1 ∧ (x = a ∨ x = b ∨ x = c ∨ x = d)) := @DtrGoal a b c d h₀ h₁
#print axioms DtrGoal
end S2Run_F1314_prefix_1_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1314_prefix_1_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1314_prefix_1_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1314_prefix_2_1_lemma
theorem DtrLemma21 (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : (a + 1) * (b + 1) + (a + 1) * (c + 1) + (a + 1) * (d + 1) + (b + 1) * (c + 1) + (b + 1) * (d + 1) + (c + 1) * (d + 1) = 0 := by
  nlinarith [h₀, h₁]
example (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : ((a + 1) * (b + 1) + (a + 1) * (c + 1) + (a + 1) * (d + 1) + (b + 1) * (c + 1) + (b + 1) * (d + 1) + (c + 1) * (d + 1) = 0) := @DtrLemma21 a b c d h₀ h₁
#print axioms DtrLemma21
end S2Run_F1314_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1314_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1314_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1314_prefix_2_2_lemma
theorem DtrLemma22 (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : (a + 1) * (b + 1) + (a + 1) * (c + 1) + (a + 1) * (d + 1) + (b + 1) * (c + 1) + (b + 1) * (d + 1) + (c + 1) * (d + 1) = 0 := by
  nlinarith [h₀, h₁]
example (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : ((a + 1) * (b + 1) + (a + 1) * (c + 1) + (a + 1) * (d + 1) + (b + 1) * (c + 1) + (b + 1) * (d + 1) + (c + 1) * (d + 1) = 0) := @DtrLemma22 a b c d h₀ h₁
#print axioms DtrLemma22
end S2Run_F1314_prefix_2_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1314_prefix_2_2_lemma.DtrLemma22".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1314_prefix_2_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1314_prefix_2_3_lemma
theorem DtrLemma23 (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : (a + 1) ^ 2 + (b + 1) ^ 2 + (c + 1) ^ 2 + (d + 1) ^ 2 = 4 := by
  nlinarith [h₀, h₁]
example (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : ((a + 1) ^ 2 + (b + 1) ^ 2 + (c + 1) ^ 2 + (d + 1) ^ 2 = 4) := @DtrLemma23 a b c d h₀ h₁
#print axioms DtrLemma23
end S2Run_F1314_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1314_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1314_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1314_prefix_2_4_lemma
theorem DtrLemma24 (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : (a + 1) * (b + 1) + (a + 1) * (c + 1) + (a + 1) * (d + 1) + (b + 1) * (c + 1) + (b + 1) * (d + 1) + (c + 1) * (d + 1) = 0 := by
  nlinarith [h₀, h₁]
example (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : ((a + 1) * (b + 1) + (a + 1) * (c + 1) + (a + 1) * (d + 1) + (b + 1) * (c + 1) + (b + 1) * (d + 1) + (c + 1) * (d + 1) = 0) := @DtrLemma24 a b c d h₀ h₁
#print axioms DtrLemma24
end S2Run_F1314_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1314_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1314_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1314_prefix_2_4_full
theorem DtrLemma14 (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : (a + 1) * (b + 1) + (a + 1) * (c + 1) + (a + 1) * (d + 1) + (b + 1) * (c + 1) + (b + 1) * (d + 1) + (c + 1) * (d + 1) = 0 := by
  nlinarith [h₀, h₁]
theorem DtrGoal (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : ∃ x, x ≤ -1 ∧ (x = a ∨ x = b ∨ x = c ∨ x = d) := by
  by_contra h
  have ha : -1 < a := by
    by_contra ha
    exact h ⟨a, by linarith, Or.inl rfl⟩
  have hb : -1 < b := by
    by_contra hb
    exact h ⟨b, by linarith, Or.inr (Or.inl rfl)⟩
  have hc : -1 < c := by
    by_contra hc
    exact h ⟨c, by linarith, Or.inr (Or.inr (Or.inl rfl))⟩
  have hd : -1 < d := by
    by_contra hd
    exact h ⟨d, by linarith, Or.inr (Or.inr (Or.inr rfl))⟩
  have hab : 0 < (a + 1) * (b + 1) := mul_pos (by linarith) (by linarith)
  have hac : 0 < (a + 1) * (c + 1) := mul_pos (by linarith) (by linarith)
  have had : 0 < (a + 1) * (d + 1) := mul_pos (by linarith) (by linarith)
  have hbc : 0 < (b + 1) * (c + 1) := mul_pos (by linarith) (by linarith)
  have hbd : 0 < (b + 1) * (d + 1) := mul_pos (by linarith) (by linarith)
  have hcd : 0 < (c + 1) * (d + 1) := mul_pos (by linarith) (by linarith)
  nlinarith [(@DtrLemma14 a b c d h₀ h₁), hab, hac, had, hbc, hbd, hcd]
example (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : (∃ x, x ≤ -1 ∧ (x = a ∨ x = b ∨ x = c ∨ x = d)) := @DtrGoal a b c d h₀ h₁
#print axioms DtrGoal
end S2Run_F1314_prefix_2_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1314_prefix_2_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F1314_prefix_2_4_full.DtrLemma14".toName]
  logInfo ("S2PASS/F1314_prefix_2_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1314_prefix_3_2_full
theorem DtrGoal (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : ∃ x, x ≤ -1 ∧ (x = a ∨ x = b ∨ x = c ∨ x = d) := by
  have hp : (a + 1) * (b + 1) + (a + 1) * (c + 1) + (a + 1) * (d + 1) + (b + 1) * (c + 1) + (b + 1) * (d + 1) + (c + 1) * (d + 1) = 0 := by
    nlinarith [h₀, h₁]
  have hn : ¬ (a > -1 ∧ b > -1 ∧ c > -1 ∧ d > -1) := by
    rintro ⟨ha, hb, hc, hd⟩
    have hab : 0 < (a + 1) * (b + 1) := mul_pos (by linarith) (by linarith)
    have hac : 0 < (a + 1) * (c + 1) := mul_pos (by linarith) (by linarith)
    have had : 0 < (a + 1) * (d + 1) := mul_pos (by linarith) (by linarith)
    have hbc : 0 < (b + 1) * (c + 1) := mul_pos (by linarith) (by linarith)
    have hbd : 0 < (b + 1) * (d + 1) := mul_pos (by linarith) (by linarith)
    have hcd : 0 < (c + 1) * (d + 1) := mul_pos (by linarith) (by linarith)
    nlinarith [hab, hac, had, hbc, hbd, hcd]
  have hd : a ≤ -1 ∨ b ≤ -1 ∨ c ≤ -1 ∨ d ≤ -1 := by
    by_contra h
    apply hn
    push_neg at h
    exact h
  rcases hd with ha | hb | hc | hd
  · exact ⟨a, ha, Or.inl rfl⟩
  · exact ⟨b, hb, Or.inr (Or.inl rfl)⟩
  · exact ⟨c, hc, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨d, hd, Or.inr (Or.inr (Or.inr rfl))⟩
example (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : (∃ x, x ≤ -1 ∧ (x = a ∨ x = b ∨ x = c ∨ x = d)) := @DtrGoal a b c d h₀ h₁
#print axioms DtrGoal
end S2Run_F1314_prefix_3_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1314_prefix_3_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1314_prefix_3_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1314_prefix_3_3_lemma
theorem DtrLemma13 (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : (a + 1) ^ 2 + (b + 1) ^ 2 + (c + 1) ^ 2 + (d + 1) ^ 2 = 4 := by
  nlinarith [h₀, h₁]
theorem DtrLemma33 (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : (a + 1) * (b + 1) + (a + 1) * (c + 1) + (a + 1) * (d + 1) + (b + 1) * (c + 1) + (b + 1) * (d + 1) + (c + 1) * (d + 1) = 0 := by
  have hs : (a + 1) + (b + 1) + (c + 1) + (d + 1) = 2 := by linarith
  nlinarith [(@DtrLemma13 a b c d h₀ h₁)]
example (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : ((a + 1) * (b + 1) + (a + 1) * (c + 1) + (a + 1) * (d + 1) + (b + 1) * (c + 1) + (b + 1) * (d + 1) + (c + 1) * (d + 1) = 0) := @DtrLemma33 a b c d h₀ h₁
#print axioms DtrLemma33
end S2Run_F1314_prefix_3_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1314_prefix_3_3_lemma.DtrLemma33".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F1314_prefix_3_3_lemma.DtrLemma13".toName]
  logInfo ("S2PASS/F1314_prefix_3_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1314_prefix_3_3_full
theorem DtrLemma13 (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : (a + 1) ^ 2 + (b + 1) ^ 2 + (c + 1) ^ 2 + (d + 1) ^ 2 = 4 := by
  nlinarith [h₀, h₁]
theorem DtrGoal (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : ∃ x, x ≤ -1 ∧ (x = a ∨ x = b ∨ x = c ∨ x = d) := by
  by_cases ha : a ≤ -1
  · exact ⟨a, ha, Or.inl rfl⟩
  · have ha' : -1 < a := lt_of_not_ge ha
    by_cases hb : b ≤ -1
    · exact ⟨b, hb, Or.inr (Or.inl rfl)⟩
    · have hb' : -1 < b := lt_of_not_ge hb
      by_cases hc : c ≤ -1
      · exact ⟨c, hc, Or.inr (Or.inr (Or.inl rfl))⟩
      · have hc' : -1 < c := lt_of_not_ge hc
        by_cases hd : d ≤ -1
        · exact ⟨d, hd, Or.inr (Or.inr (Or.inr rfl))⟩
        · have hd' : -1 < d := lt_of_not_ge hd
          exfalso
          have ha0 : 0 < a + 1 := by linarith
          have hb0 : 0 < b + 1 := by linarith
          have hc0 : 0 < c + 1 := by linarith
          have hd0 : 0 < d + 1 := by linarith
          have hs : (a + 1) + (b + 1) + (c + 1) + (d + 1) = 2 := by linarith
          nlinarith [(@DtrLemma13 a b c d h₀ h₁), mul_pos ha0 hb0, mul_pos ha0 hc0, mul_pos ha0 hd0,
            mul_pos hb0 hc0, mul_pos hb0 hd0, mul_pos hc0 hd0]
example (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : (∃ x, x ≤ -1 ∧ (x = a ∨ x = b ∨ x = c ∨ x = d)) := @DtrGoal a b c d h₀ h₁
#print axioms DtrGoal
end S2Run_F1314_prefix_3_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1314_prefix_3_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F1314_prefix_3_3_full.DtrLemma13".toName]
  logInfo ("S2PASS/F1314_prefix_3_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1314_prefix_3_4_lemma
theorem DtrLemma34 (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : (a + 1) * (b + 1) + (a + 1) * (c + 1) + (a + 1) * (d + 1) + (b + 1) * (c + 1) + (b + 1) * (d + 1) + (c + 1) * (d + 1) = 0 := by
  nlinarith [h₀, h₁]
example (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : ((a + 1) * (b + 1) + (a + 1) * (c + 1) + (a + 1) * (d + 1) + (b + 1) * (c + 1) + (b + 1) * (d + 1) + (c + 1) * (d + 1) = 0) := @DtrLemma34 a b c d h₀ h₁
#print axioms DtrLemma34
end S2Run_F1314_prefix_3_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1314_prefix_3_4_lemma.DtrLemma34".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1314_prefix_3_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1314_prefix_3_4_full
theorem DtrLemma14 (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : (a + 1) * (b + 1) + (a + 1) * (c + 1) + (a + 1) * (d + 1) + (b + 1) * (c + 1) + (b + 1) * (d + 1) + (c + 1) * (d + 1) = 0 := by
  nlinarith [h₀, h₁]
theorem DtrGoal (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : ∃ x, x ≤ -1 ∧ (x = a ∨ x = b ∨ x = c ∨ x = d) := by
  by_contra h
  have ha : -1 < a := by
    by_contra ha
    exact h ⟨a, by linarith, Or.inl rfl⟩
  have hb : -1 < b := by
    by_contra hb
    exact h ⟨b, by linarith, Or.inr (Or.inl rfl)⟩
  have hc : -1 < c := by
    by_contra hc
    exact h ⟨c, by linarith, Or.inr (Or.inr (Or.inl rfl))⟩
  have hd : -1 < d := by
    by_contra hd
    exact h ⟨d, by linarith, Or.inr (Or.inr (Or.inr rfl))⟩
  have hab : 0 < (a + 1) * (b + 1) := mul_pos (by linarith) (by linarith)
  have hac : 0 < (a + 1) * (c + 1) := mul_pos (by linarith) (by linarith)
  have had : 0 < (a + 1) * (d + 1) := mul_pos (by linarith) (by linarith)
  have hbc : 0 < (b + 1) * (c + 1) := mul_pos (by linarith) (by linarith)
  have hbd : 0 < (b + 1) * (d + 1) := mul_pos (by linarith) (by linarith)
  have hcd : 0 < (c + 1) * (d + 1) := mul_pos (by linarith) (by linarith)
  nlinarith [(@DtrLemma14 a b c d h₀ h₁), hab, hac, had, hbc, hbd, hcd]
example (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : (∃ x, x ≤ -1 ∧ (x = a ∨ x = b ∨ x = c ∨ x = d)) := @DtrGoal a b c d h₀ h₁
#print axioms DtrGoal
end S2Run_F1314_prefix_3_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1314_prefix_3_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F1314_prefix_3_4_full.DtrLemma14".toName]
  logInfo ("S2PASS/F1314_prefix_3_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1934_prefix_1_3_lemma
theorem DtrLemma13 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = 1) : ∀ a : ℝ, 0 < a → 12 - 36 * a ≤ 1 / a := by
  intro a ha
  have hs := sq_nonneg (6 * a - 1)
  have hd := div_nonneg hs ha.le
  field_simp at hd ⊢
  nlinarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = 1) : (∀ a : ℝ, 0 < a → 12 - 36 * a ≤ 1 / a) := @DtrLemma13 a b c ha hb hc h
#print axioms DtrLemma13
end S2Run_F1934_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1934_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1934_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1934_prefix_1_3_full
theorem DtrGoal (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = 1) : 36 ≤ 1 / a + 4 / b + 9 / c := by
  have h1 : 12 - 36 * a ≤ 1 / a := by
    have hs := sq_nonneg (6 * a - 1)
    have hd := div_nonneg hs ha.le
    field_simp at hd ⊢
    nlinarith
  have h2 : 24 - 36 * b ≤ 4 / b := by
    have hs := sq_nonneg (6 * b - 2)
    have hd := div_nonneg hs hb.le
    field_simp at hd ⊢
    nlinarith
  have h3 : 36 - 36 * c ≤ 9 / c := by
    have hs := sq_nonneg (6 * c - 3)
    have hd := div_nonneg hs hc.le
    field_simp at hd ⊢
    nlinarith
  nlinarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = 1) : (36 ≤ 1 / a + 4 / b + 9 / c) := @DtrGoal a b c ha hb hc h
#print axioms DtrGoal
end S2Run_F1934_prefix_1_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1934_prefix_1_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1934_prefix_1_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1934_prefix_2_1_lemma
theorem DtrLemma21 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = 1) : 12 - 216 * a ≤ 1 / a := by
  apply (le_div_iff₀ ha).2
  nlinarith [sq_nonneg (6 * a - 1)]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = 1) : (12 - 216 * a ≤ 1 / a) := @DtrLemma21 a b c ha hb hc h
#print axioms DtrLemma21
end S2Run_F1934_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1934_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1934_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1934_prefix_2_3_lemma
theorem DtrLemma23 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = 1) : ∀ a : ℝ, 0 < a → 12 - 36 * a ≤ 1 / a := by
  intro a ha
  have hs := sq_nonneg (6 * a - 1)
  have hd := div_nonneg hs ha.le
  field_simp at hd ⊢
  nlinarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = 1) : (∀ a : ℝ, 0 < a → 12 - 36 * a ≤ 1 / a) := @DtrLemma23 a b c ha hb hc h
#print axioms DtrLemma23
end S2Run_F1934_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1934_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1934_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1934_prefix_2_3_full
theorem DtrGoal (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = 1) : 36 ≤ 1 / a + 4 / b + 9 / c := by
  have h1 : 12 - 36 * a ≤ 1 / a := by
    have hs := sq_nonneg (6 * a - 1)
    have hd := div_nonneg hs ha.le
    field_simp at hd ⊢
    nlinarith
  have h2 : 24 - 36 * b ≤ 4 / b := by
    have hs := sq_nonneg (6 * b - 2)
    have hd := div_nonneg hs hb.le
    field_simp at hd ⊢
    nlinarith
  have h3 : 36 - 36 * c ≤ 9 / c := by
    have hs := sq_nonneg (6 * c - 3)
    have hd := div_nonneg hs hc.le
    field_simp at hd ⊢
    nlinarith
  nlinarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = 1) : (36 ≤ 1 / a + 4 / b + 9 / c) := @DtrGoal a b c ha hb hc h
#print axioms DtrGoal
end S2Run_F1934_prefix_2_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1934_prefix_2_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1934_prefix_2_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1934_prefix_3_3_lemma
theorem DtrLemma33 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = 1) : ∀ x : ℝ, 0 < x → 24 - 36 * x ≤ 4 / x := by
  intro x hx
  have hs := sq_nonneg (6 * x - 2)
  have hd := div_nonneg hs hx.le
  field_simp at hd ⊢
  nlinarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = 1) : (∀ x : ℝ, 0 < x → 24 - 36 * x ≤ 4 / x) := @DtrLemma33 a b c ha hb hc h
#print axioms DtrLemma33
end S2Run_F1934_prefix_3_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1934_prefix_3_3_lemma.DtrLemma33".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1934_prefix_3_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1934_prefix_3_3_full
theorem DtrLemma13 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = 1) : ∀ a : ℝ, 0 < a → 12 - 36 * a ≤ 1 / a := by
  intro a ha
  have hs := sq_nonneg (6 * a - 1)
  have hd := div_nonneg hs ha.le
  field_simp at hd ⊢
  nlinarith
theorem DtrGoal (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = 1) : 36 ≤ 1 / a + 4 / b + 9 / c := by
  have h1 : 12 - 36 * a ≤ 1 / a := (@DtrLemma13 a b c ha hb hc h) a ha
  have h2 : 24 - 36 * b ≤ 4 / b := by
    have hs := sq_nonneg (6 * b - 2)
    have hd := div_nonneg hs hb.le
    field_simp at hd ⊢
    nlinarith
  have h3 : 36 - 36 * c ≤ 9 / c := by
    have hs := sq_nonneg (6 * c - 3)
    have hd := div_nonneg hs hc.le
    field_simp at hd ⊢
    nlinarith
  nlinarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = 1) : (36 ≤ 1 / a + 4 / b + 9 / c) := @DtrGoal a b c ha hb hc h
#print axioms DtrGoal
end S2Run_F1934_prefix_3_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1934_prefix_3_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F1934_prefix_3_3_full.DtrLemma13".toName]
  logInfo ("S2PASS/F1934_prefix_3_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M120_prefix_2_1_lemma
theorem DtrLemma21  : ∀ s : ℝ, 4 ≤ s → (4 / 5) * (s + 1) ≤ (s - 2) ^ 2 := by
  intro s hs
  have hp : 0 ≤ (s - 4) * (5 * s - 4) :=
    mul_nonneg (sub_nonneg.mpr hs) (by linarith)
  nlinarith
example  : (∀ s : ℝ, 4 ≤ s → (4 / 5) * (s + 1) ≤ (s - 2) ^ 2) := @DtrLemma21 
#print axioms DtrLemma21
end S2Run_M120_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M120_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M120_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M120_prefix_2_1_full
theorem DtrGoal  : IsLeast {(a^2 + b^2) | (a : ℝ) (b : ℝ) (h : ∃ x, x^4 + a * x^3 + b * x^2 + a * x + 1 = 0)} (4 / 5) := by
  constructor
  · refine ⟨4 / 5, -2 / 5, ⟨-1, ?_⟩, ?_⟩ <;> norm_num
  · rintro y ⟨a, b, h, rfl⟩
    obtain ⟨x, hx⟩ := h
    have hx0 : x ≠ 0 := by
      intro hzero
      subst x
      norm_num at hx
    have ht : (x + 1 / x) ^ 2 + a * (x + 1 / x) + b - 2 = 0 := by
      calc
        (x + 1 / x) ^ 2 + a * (x + 1 / x) + b - 2 =
            (x ^ 4 + a * x ^ 3 + b * x ^ 2 + a * x + 1) / x ^ 2 := by
              field_simp [hx0]
              ring
        _ = 0 := by rw [hx]; norm_num
    have hinv : x * (1 / x) = 1 := by simp [hx0]
    have hsq : 4 ≤ (x + 1 / x) ^ 2 := by
      nlinarith [sq_nonneg (x - 1 / x), hinv]
    have hc : ((x + 1 / x) ^ 2 - 2) ^ 2 ≤
        (a ^ 2 + b ^ 2) * ((x + 1 / x) ^ 2 + 1) := by
      have heq : a * (x + 1 / x) + b = 2 - (x + 1 / x) ^ 2 := by linarith
      nlinarith [sq_nonneg (b * (x + 1 / x) - a)]
    have hp : 0 ≤ ((x + 1 / x) ^ 2 - 4) * (5 * (x + 1 / x) ^ 2 - 4) :=
      mul_nonneg (sub_nonneg.mpr hsq) (by nlinarith)
    nlinarith
example  : (IsLeast {(a^2 + b^2) | (a : ℝ) (b : ℝ) (h : ∃ x, x^4 + a * x^3 + b * x^2 + a * x + 1 = 0)} (4 / 5)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M120_prefix_2_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M120_prefix_2_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M120_prefix_2_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M120_prefix_2_2_lemma
theorem DtrLemma22  : ∀ a b x : ℝ, 4 * ((x ^ 3 + x) ^ 2 + x ^ 4) ≤ 5 * (x ^ 4 + 1) ^ 2 := by
  intro a b x
  have h := mul_nonneg (sq_nonneg (x ^ 2 - 1))
    (show 0 ≤ 5 * x ^ 4 + 6 * x ^ 2 + 5 by
      nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)])
  nlinarith
example  : (∀ a b x : ℝ, 4 * ((x ^ 3 + x) ^ 2 + x ^ 4) ≤ 5 * (x ^ 4 + 1) ^ 2) := @DtrLemma22 
#print axioms DtrLemma22
end S2Run_M120_prefix_2_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M120_prefix_2_2_lemma.DtrLemma22".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M120_prefix_2_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M120_prefix_2_3_lemma
theorem DtrLemma23  : ∀ t : ℝ, 4 ≤ t ^ 2 → 4 * (t ^ 2 + 1) ≤ 5 * (t ^ 2 - 2) ^ 2 := by
  intro t ht
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 5 * t ^ 2 - 4 by nlinarith [sq_nonneg t])]
example  : (∀ t : ℝ, 4 ≤ t ^ 2 → 4 * (t ^ 2 + 1) ≤ 5 * (t ^ 2 - 2) ^ 2) := @DtrLemma23 
#print axioms DtrLemma23
end S2Run_M120_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M120_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M120_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M120_prefix_3_1_lemma
theorem DtrLemma31  : ∀ s u : ℝ, 0 < u → s * u ≥ 4 / 5 * u → s ≥ 4 / 5 := by
  intro s u hu h
  nlinarith
example  : (∀ s u : ℝ, 0 < u → s * u ≥ 4 / 5 * u → s ≥ 4 / 5) := @DtrLemma31 
#print axioms DtrLemma31
end S2Run_M120_prefix_3_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M120_prefix_3_1_lemma.DtrLemma31".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M120_prefix_3_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M120_prefix_3_3_lemma
theorem DtrLemma33  : ∃ x : ℝ, x ^ 4 + (-8 / 5) * x ^ 3 + (6 / 5) * x ^ 2 + (-8 / 5) * x + 1 = 0 := by
  refine ⟨1, ?_⟩
  norm_num
example  : (∃ x : ℝ, x ^ 4 + (-8 / 5) * x ^ 3 + (6 / 5) * x ^ 2 + (-8 / 5) * x + 1 = 0) := @DtrLemma33 
#print axioms DtrLemma33
end S2Run_M120_prefix_3_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M120_prefix_3_3_lemma.DtrLemma33".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M120_prefix_3_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4607_prefix_1_2_lemma
theorem DtrLemma12 (a b c : ℝ) (ha : a + b + c > 0) (hb : a * b + b * c + c * a > 0) (hc : a * b * c > 0) : ∀ a b c : ℝ, a + b + c > 0 → a * b + b * c + c * a > 0 → a * b * c > 0 → ¬ a ≤ 0 := by
  intro a b c hs hp hprod ha
  have han : a < 0 := lt_of_le_of_ne ha (by intro h; subst a; simp at hprod)
  have h : a * (b * c) > 0 := by simpa [mul_assoc] using hprod
  rcases mul_pos_iff.mp h with hpos | hneg
  · exact (not_lt_of_ge ha) hpos.1
  · have hbc : b * c < 0 := hneg.2
    have hsum : 0 < b + c := by linarith
    have hmul : a * (b + c) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha (le_of_lt hsum)
    nlinarith
example (a b c : ℝ) (ha : a + b + c > 0) (hb : a * b + b * c + c * a > 0) (hc : a * b * c > 0) : (∀ a b c : ℝ, a + b + c > 0 → a * b + b * c + c * a > 0 → a * b * c > 0 → ¬ a ≤ 0) := @DtrLemma12 a b c ha hb hc
#print axioms DtrLemma12
end S2Run_F4607_prefix_1_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4607_prefix_1_2_lemma.DtrLemma12".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4607_prefix_1_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4607_prefix_1_2_full
theorem DtrGoal (a b c : ℝ) (ha : a + b + c > 0) (hb : a * b + b * c + c * a > 0) (hc : a * b * c > 0) : a > 0 ∧ b > 0 ∧ c > 0 := by
  have hnota : ¬ a ≤ 0 := by
    intro ha
    have han : a < 0 := lt_of_le_of_ne ha (by intro h; subst a; simp at hc)
    have h : a * (b * c) > 0 := by simpa [mul_assoc] using hc
    rcases mul_pos_iff.mp h with hpos | hneg
    · exact (not_lt_of_ge ha) hpos.1
    · have hbc : b * c < 0 := hneg.2
      have hsum : 0 < b + c := by linarith
      have hmul : a * (b + c) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha (le_of_lt hsum)
      nlinarith
  have hnotb : ¬ b ≤ 0 := by
    intro hb0
    have hbn : b < 0 := lt_of_le_of_ne hb0 (by intro h; subst b; simp at hc)
    have h : b * (a * c) > 0 := by
      calc
        b * (a * c) = a * b * c := by ring
        _ > 0 := hc
    rcases mul_pos_iff.mp h with hpos | hneg
    · exact (not_lt_of_ge hb0) hpos.1
    · have hac : a * c < 0 := hneg.2
      have hsum : 0 < a + c := by linarith
      have hmul : b * (a + c) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb0 (le_of_lt hsum)
      nlinarith
  have hnotc : ¬ c ≤ 0 := by
    intro hc0
    have hcn : c < 0 := lt_of_le_of_ne hc0 (by intro h; subst c; simp at hc)
    have h : c * (a * b) > 0 := by
      calc
        c * (a * b) = a * b * c := by ring
        _ > 0 := hc
    rcases mul_pos_iff.mp h with hpos | hneg
    · exact (not_lt_of_ge hc0) hpos.1
    · have hab : a * b < 0 := hneg.2
      have hsum : 0 < a + b := by linarith
      have hmul : c * (a + b) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0 (le_of_lt hsum)
      nlinarith
  exact ⟨lt_of_not_ge hnota, lt_of_not_ge hnotb, lt_of_not_ge hnotc⟩
example (a b c : ℝ) (ha : a + b + c > 0) (hb : a * b + b * c + c * a > 0) (hc : a * b * c > 0) : (a > 0 ∧ b > 0 ∧ c > 0) := @DtrGoal a b c ha hb hc
#print axioms DtrGoal
end S2Run_F4607_prefix_1_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4607_prefix_1_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4607_prefix_1_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4607_prefix_1_4_lemma
theorem DtrLemma14 (a b c : ℝ) (ha : a + b + c > 0) (hb : a * b + b * c + c * a > 0) (hc : a * b * c > 0) : a * b * c > 0 → a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
  intro h
  have ha : a ≠ 0 := by
    intro ha
    simp [ha] at h
  have hb : b ≠ 0 := by
    intro hb
    simp [hb] at h
  have hc : c ≠ 0 := by
    intro hc
    simp [hc] at h
  exact ⟨ha, hb, hc⟩
example (a b c : ℝ) (ha : a + b + c > 0) (hb : a * b + b * c + c * a > 0) (hc : a * b * c > 0) : (a * b * c > 0 → a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0) := @DtrLemma14 a b c ha hb hc
#print axioms DtrLemma14
end S2Run_F4607_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4607_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4607_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4607_prefix_2_2_lemma
theorem DtrLemma12 (a b c : ℝ) (ha : a + b + c > 0) (hb : a * b + b * c + c * a > 0) (hc : a * b * c > 0) : ∀ a b c : ℝ, a + b + c > 0 → a * b + b * c + c * a > 0 → a * b * c > 0 → ¬ a ≤ 0 := by
  intro a b c hs hp hprod ha
  have han : a < 0 := lt_of_le_of_ne ha (by intro h; subst a; simp at hprod)
  have h : a * (b * c) > 0 := by simpa [mul_assoc] using hprod
  rcases mul_pos_iff.mp h with hpos | hneg
  · exact (not_lt_of_ge ha) hpos.1
  · have hbc : b * c < 0 := hneg.2
    have hsum : 0 < b + c := by linarith
    have hmul : a * (b + c) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha (le_of_lt hsum)
    nlinarith
theorem DtrLemma22 (a b c : ℝ) (ha : a + b + c > 0) (hb : a * b + b * c + c * a > 0) (hc : a * b * c > 0) : ¬ b ≤ 0 := by
  have h₁ : b + c + a > 0 := by linarith
  have h₂ : b * c + c * a + a * b > 0 := by nlinarith
  have h₃ : b * c * a > 0 := by nlinarith
  exact (@DtrLemma12 a b c ha hb hc) b c a h₁ h₂ h₃
example (a b c : ℝ) (ha : a + b + c > 0) (hb : a * b + b * c + c * a > 0) (hc : a * b * c > 0) : (¬ b ≤ 0) := @DtrLemma22 a b c ha hb hc
#print axioms DtrLemma22
end S2Run_F4607_prefix_2_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4607_prefix_2_2_lemma.DtrLemma22".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4607_prefix_2_2_lemma.DtrLemma12".toName]
  logInfo ("S2PASS/F4607_prefix_2_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4607_prefix_2_2_full
theorem DtrLemma12 (a b c : ℝ) (ha : a + b + c > 0) (hb : a * b + b * c + c * a > 0) (hc : a * b * c > 0) : ∀ a b c : ℝ, a + b + c > 0 → a * b + b * c + c * a > 0 → a * b * c > 0 → ¬ a ≤ 0 := by
  intro a b c hs hp hprod ha
  have han : a < 0 := lt_of_le_of_ne ha (by intro h; subst a; simp at hprod)
  have h : a * (b * c) > 0 := by simpa [mul_assoc] using hprod
  rcases mul_pos_iff.mp h with hpos | hneg
  · exact (not_lt_of_ge ha) hpos.1
  · have hbc : b * c < 0 := hneg.2
    have hsum : 0 < b + c := by linarith
    have hmul : a * (b + c) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha (le_of_lt hsum)
    nlinarith
theorem DtrGoal (a b c : ℝ) (ha : a + b + c > 0) (hb : a * b + b * c + c * a > 0) (hc : a * b * c > 0) : a > 0 ∧ b > 0 ∧ c > 0 := by
  have hna : ¬ a ≤ 0 := (@DtrLemma12 a b c ha hb hc) a b c ha hb hc
  have hnb : ¬ b ≤ 0 := by
    have h₁ : b + c + a > 0 := by linarith
    have h₂ : b * c + c * a + a * b > 0 := by nlinarith
    have h₃ : b * c * a > 0 := by nlinarith
    exact (@DtrLemma12 a b c ha hb hc) b c a h₁ h₂ h₃
  have hnc : ¬ c ≤ 0 := by
    have h₁ : c + a + b > 0 := by linarith
    have h₂ : c * a + a * b + b * c > 0 := by nlinarith
    have h₃ : c * a * b > 0 := by nlinarith
    exact (@DtrLemma12 a b c ha hb hc) c a b h₁ h₂ h₃
  exact ⟨lt_of_not_ge hna, lt_of_not_ge hnb, lt_of_not_ge hnc⟩
example (a b c : ℝ) (ha : a + b + c > 0) (hb : a * b + b * c + c * a > 0) (hc : a * b * c > 0) : (a > 0 ∧ b > 0 ∧ c > 0) := @DtrGoal a b c ha hb hc
#print axioms DtrGoal
end S2Run_F4607_prefix_2_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4607_prefix_2_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4607_prefix_2_2_full.DtrLemma12".toName]
  logInfo ("S2PASS/F4607_prefix_2_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4607_prefix_2_4_lemma
theorem DtrLemma24 (a b c : ℝ) (ha : a + b + c > 0) (hb : a * b + b * c + c * a > 0) (hc : a * b * c > 0) : a * b * c > 0 → a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
  intro h
  have ha : a ≠ 0 := by intro e; simp [e] at h
  have hb : b ≠ 0 := by intro e; simp [e] at h
  have hc : c ≠ 0 := by intro e; simp [e] at h
  exact ⟨ha, hb, hc⟩
example (a b c : ℝ) (ha : a + b + c > 0) (hb : a * b + b * c + c * a > 0) (hc : a * b * c > 0) : (a * b * c > 0 → a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0) := @DtrLemma24 a b c ha hb hc
#print axioms DtrLemma24
end S2Run_F4607_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4607_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4607_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4607_prefix_3_2_full
theorem DtrLemma12 (a b c : ℝ) (ha : a + b + c > 0) (hb : a * b + b * c + c * a > 0) (hc : a * b * c > 0) : ∀ a b c : ℝ, a + b + c > 0 → a * b + b * c + c * a > 0 → a * b * c > 0 → ¬ a ≤ 0 := by
  intro a b c hs hp hprod ha
  have han : a < 0 := lt_of_le_of_ne ha (by intro h; subst a; simp at hprod)
  have h : a * (b * c) > 0 := by simpa [mul_assoc] using hprod
  rcases mul_pos_iff.mp h with hpos | hneg
  · exact (not_lt_of_ge ha) hpos.1
  · have hbc : b * c < 0 := hneg.2
    have hsum : 0 < b + c := by linarith
    have hmul : a * (b + c) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha (le_of_lt hsum)
    nlinarith
theorem DtrLemma22 (a b c : ℝ) (ha : a + b + c > 0) (hb : a * b + b * c + c * a > 0) (hc : a * b * c > 0) : ¬ b ≤ 0 := by
  have h₁ : b + c + a > 0 := by linarith
  have h₂ : b * c + c * a + a * b > 0 := by nlinarith
  have h₃ : b * c * a > 0 := by nlinarith
  exact (@DtrLemma12 a b c ha hb hc) b c a h₁ h₂ h₃
theorem DtrGoal (a b c : ℝ) (ha : a + b + c > 0) (hb : a * b + b * c + c * a > 0) (hc : a * b * c > 0) : a > 0 ∧ b > 0 ∧ c > 0 := by
  have hna : ¬ a ≤ 0 := (@DtrLemma12 a b c ha hb hc) a b c ha hb hc
  have hnb : ¬ b ≤ 0 := (@DtrLemma22 a b c ha hb hc)
  have hnc : ¬ c ≤ 0 := by
    have h₁ : c + a + b > 0 := by linarith
    have h₂ : c * a + a * b + b * c > 0 := by nlinarith
    have h₃ : c * a * b > 0 := by nlinarith
    exact (@DtrLemma12 a b c ha hb hc) c a b h₁ h₂ h₃
  exact ⟨lt_of_not_ge hna, lt_of_not_ge hnb, lt_of_not_ge hnc⟩
example (a b c : ℝ) (ha : a + b + c > 0) (hb : a * b + b * c + c * a > 0) (hc : a * b * c > 0) : (a > 0 ∧ b > 0 ∧ c > 0) := @DtrGoal a b c ha hb hc
#print axioms DtrGoal
end S2Run_F4607_prefix_3_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4607_prefix_3_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4607_prefix_3_2_full.DtrLemma12".toName,"S2Run_F4607_prefix_3_2_full.DtrLemma22".toName]
  logInfo ("S2PASS/F4607_prefix_3_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4607_prefix_3_4_lemma
theorem DtrLemma34 (a b c : ℝ) (ha : a + b + c > 0) (hb : a * b + b * c + c * a > 0) (hc : a * b * c > 0) : a * b * c > 0 → a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
  intro h
  have ha : a ≠ 0 := by intro e; simp [e] at h
  have hb : b ≠ 0 := by intro e; simp [e] at h
  have hc : c ≠ 0 := by intro e; simp [e] at h
  exact ⟨ha, hb, hc⟩
example (a b c : ℝ) (ha : a + b + c > 0) (hb : a * b + b * c + c * a > 0) (hc : a * b * c > 0) : (a * b * c > 0 → a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0) := @DtrLemma34 a b c ha hb hc
#print axioms DtrLemma34
end S2Run_F4607_prefix_3_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4607_prefix_3_4_lemma.DtrLemma34".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4607_prefix_3_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M240_prefix_1_1_lemma
theorem DtrLemma11 (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) : 0 < a → 0 < b → 0 < c → (a / b) * (b / c) + (b / c) * (c / a) + (c / a) * (a / b) = b / a + c / b + a / c := by
  intro ha hb hc
  field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hc]
  ring
example (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) : (0 < a → 0 < b → 0 < c → (a / b) * (b / c) + (b / c) * (c / a) + (c / a) * (a / b) = b / a + c / b + a / c) := @DtrLemma11 a b c h₀
#print axioms DtrLemma11
end S2Run_M240_prefix_1_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M240_prefix_1_1_lemma.DtrLemma11".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M240_prefix_1_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M240_prefix_1_1_full
theorem DtrGoal (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) : a ^ 2 / b ^ 2 + b ^ 2 / c ^ 2 + c ^ 2 / a ^ 2 ≥ b / a + c / b + a / c := by
  let x := a / b
  let y := b / c
  let z := c / a
  calc
    a ^ 2 / b ^ 2 + b ^ 2 / c ^ 2 + c ^ 2 / a ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
      dsimp [x, y, z]
      ring
    _ ≥ x * y + y * z + z * x := by
      nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
    _ = b / a + c / b + a / c := by
      dsimp [x, y, z]
      field_simp [ne_of_gt h₀.1, ne_of_gt h₀.2.1, ne_of_gt h₀.2.2]
      ring
example (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) : (a ^ 2 / b ^ 2 + b ^ 2 / c ^ 2 + c ^ 2 / a ^ 2 ≥ b / a + c / b + a / c) := @DtrGoal a b c h₀
#print axioms DtrGoal
end S2Run_M240_prefix_1_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M240_prefix_1_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M240_prefix_1_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M240_prefix_1_3_lemma
theorem DtrLemma13 (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) : ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 - (x * y + y * z + z * x) = ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 := by
  intro x y z
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
example (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) : (∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 - (x * y + y * z + z * x) = ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2) := @DtrLemma13 a b c h₀
#print axioms DtrLemma13
end S2Run_M240_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M240_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M240_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M240_prefix_1_4_lemma
theorem DtrLemma14 (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) : ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 ≥ x * y + y * z + z * x := by
  intro x y z
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
example (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) : (∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 ≥ x * y + y * z + z * x) := @DtrLemma14 a b c h₀
#print axioms DtrLemma14
end S2Run_M240_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M240_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M240_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M240_prefix_2_1_lemma
theorem DtrLemma21 (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) : (a / b) * (b / c) + (b / c) * (c / a) + (c / a) * (a / b) = b / a + c / b + a / c := by
  field_simp [ne_of_gt h₀.1, ne_of_gt h₀.2.1, ne_of_gt h₀.2.2]
  ring
example (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) : ((a / b) * (b / c) + (b / c) * (c / a) + (c / a) * (a / b) = b / a + c / b + a / c) := @DtrLemma21 a b c h₀
#print axioms DtrLemma21
end S2Run_M240_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M240_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M240_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M240_prefix_2_1_full
theorem DtrGoal (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) : a ^ 2 / b ^ 2 + b ^ 2 / c ^ 2 + c ^ 2 / a ^ 2 ≥ b / a + c / b + a / c := by
  let x := a / b
  let y := b / c
  let z := c / a
  calc
    a ^ 2 / b ^ 2 + b ^ 2 / c ^ 2 + c ^ 2 / a ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
      dsimp [x, y, z]
      ring
    _ ≥ x * y + y * z + z * x := by
      nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
    _ = b / a + c / b + a / c := by
      dsimp [x, y, z]
      field_simp [ne_of_gt h₀.1, ne_of_gt h₀.2.1, ne_of_gt h₀.2.2]
      ring
example (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) : (a ^ 2 / b ^ 2 + b ^ 2 / c ^ 2 + c ^ 2 / a ^ 2 ≥ b / a + c / b + a / c) := @DtrGoal a b c h₀
#print axioms DtrGoal
end S2Run_M240_prefix_2_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M240_prefix_2_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M240_prefix_2_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M240_prefix_2_2_lemma
theorem DtrLemma22 (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) : b / a = (b / c) * (c / a) := by
  field_simp [ne_of_gt h₀.1, ne_of_gt h₀.2.1, ne_of_gt h₀.2.2] <;> ring
example (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) : (b / a = (b / c) * (c / a)) := @DtrLemma22 a b c h₀
#print axioms DtrLemma22
end S2Run_M240_prefix_2_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M240_prefix_2_2_lemma.DtrLemma22".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M240_prefix_2_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M240_prefix_2_3_lemma
theorem DtrLemma23 (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) : ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 - (x * y + y * z + z * x) = ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 := by
  intro x y z
  ring
example (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) : (∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 - (x * y + y * z + z * x) = ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2) := @DtrLemma23 a b c h₀
#print axioms DtrLemma23
end S2Run_M240_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M240_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M240_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M240_prefix_3_1_lemma
theorem DtrLemma31 (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) : (a / b - b / c) ^ 2 + (b / c - c / a) ^ 2 + (c / a - a / b) ^ 2 ≥ 0 := by
  positivity
example (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) : ((a / b - b / c) ^ 2 + (b / c - c / a) ^ 2 + (c / a - a / b) ^ 2 ≥ 0) := @DtrLemma31 a b c h₀
#print axioms DtrLemma31
end S2Run_M240_prefix_3_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M240_prefix_3_1_lemma.DtrLemma31".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M240_prefix_3_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M240_prefix_3_1_full
theorem DtrGoal (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) : a ^ 2 / b ^ 2 + b ^ 2 / c ^ 2 + c ^ 2 / a ^ 2 ≥ b / a + c / b + a / c := by
  let x := a / b
  let y := b / c
  let z := c / a
  calc
    a ^ 2 / b ^ 2 + b ^ 2 / c ^ 2 + c ^ 2 / a ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
      dsimp [x, y, z]
      ring
    _ ≥ x * y + y * z + z * x := by
      nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
    _ = b / a + c / b + a / c := by
      dsimp [x, y, z]
      field_simp [ne_of_gt h₀.1, ne_of_gt h₀.2.1, ne_of_gt h₀.2.2]
      ring
example (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) : (a ^ 2 / b ^ 2 + b ^ 2 / c ^ 2 + c ^ 2 / a ^ 2 ≥ b / a + c / b + a / c) := @DtrGoal a b c h₀
#print axioms DtrGoal
end S2Run_M240_prefix_3_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M240_prefix_3_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M240_prefix_3_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M240_prefix_3_3_lemma
theorem DtrLemma33 (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) : ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 ≥ x * y + y * z + z * x := by
  intro x y z
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
example (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) : (∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 ≥ x * y + y * z + z * x) := @DtrLemma33 a b c h₀
#print axioms DtrLemma33
end S2Run_M240_prefix_3_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M240_prefix_3_3_lemma.DtrLemma33".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M240_prefix_3_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M061_prefix_1_2_lemma
theorem DtrLemma12  : ∀ (x c : ℝ), 2 * x ^ 2 + 5 * x + c = 0 → c ≤ 25 / 8 := by
  intro x c h
  nlinarith [sq_nonneg (4 * x + 5)]
example  : (∀ (x c : ℝ), 2 * x ^ 2 + 5 * x + c = 0 → c ≤ 25 / 8) := @DtrLemma12 
#print axioms DtrLemma12
end S2Run_M061_prefix_1_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M061_prefix_1_2_lemma.DtrLemma12".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M061_prefix_1_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M061_prefix_1_2_full
theorem DtrLemma12  : ∀ (x c : ℝ), 2 * x ^ 2 + 5 * x + c = 0 → c ≤ 25 / 8 := by
  intro x c h
  nlinarith [sq_nonneg (4 * x + 5)]
theorem DtrGoal  : IsGreatest {c : ℝ | ∃ x : ℝ, 2 * x ^ 2 + 5 * x + c = 0} (25 / 8) := by
  refine ⟨⟨-5 / 4, by norm_num⟩, ?_⟩
  rintro c ⟨x, hx⟩
  exact (@DtrLemma12) x c hx
example  : (IsGreatest {c : ℝ | ∃ x : ℝ, 2 * x ^ 2 + 5 * x + c = 0} (25 / 8)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M061_prefix_1_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M061_prefix_1_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M061_prefix_1_2_full.DtrLemma12".toName]
  logInfo ("S2PASS/M061_prefix_1_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M061_prefix_1_3_lemma
theorem DtrLemma13  : ∀ x c : ℝ, 2 * x ^ 2 + 5 * x + c = 0 → 25 / 8 - c = (4 * x + 5) ^ 2 / 8 := by
  intro x c hx
  nlinarith [sq_nonneg (4 * x + 5)]
example  : (∀ x c : ℝ, 2 * x ^ 2 + 5 * x + c = 0 → 25 / 8 - c = (4 * x + 5) ^ 2 / 8) := @DtrLemma13 
#print axioms DtrLemma13
end S2Run_M061_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M061_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M061_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M061_prefix_1_3_full
theorem DtrGoal  : IsGreatest {c : ℝ | ∃ x : ℝ, 2 * x ^ 2 + 5 * x + c = 0} (25 / 8) := by
  constructor
  · refine ⟨-5 / 4, ?_⟩
    norm_num
  · intro c hc
    rcases hc with ⟨x, hx⟩
    have hs := sq_nonneg (4 * x + 5)
    nlinarith
example  : (IsGreatest {c : ℝ | ∃ x : ℝ, 2 * x ^ 2 + 5 * x + c = 0} (25 / 8)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M061_prefix_1_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M061_prefix_1_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M061_prefix_1_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M061_prefix_1_4_lemma
theorem DtrLemma14  : ∀ x c : ℝ, 2 * x ^ 2 + 5 * x + c = 0 → c ≤ 25 / 8 := by
  intro x c h
  nlinarith [sq_nonneg (4 * x + 5)]
example  : (∀ x c : ℝ, 2 * x ^ 2 + 5 * x + c = 0 → c ≤ 25 / 8) := @DtrLemma14 
#print axioms DtrLemma14
end S2Run_M061_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M061_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M061_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M061_prefix_1_4_full
theorem DtrGoal  : IsGreatest {c : ℝ | ∃ x : ℝ, 2 * x ^ 2 + 5 * x + c = 0} (25 / 8) := by
  constructor
  · refine ⟨-5 / 4, ?_⟩
    norm_num
  · rintro c ⟨x, hx⟩
    nlinarith [sq_nonneg (4 * x + 5)]
example  : (IsGreatest {c : ℝ | ∃ x : ℝ, 2 * x ^ 2 + 5 * x + c = 0} (25 / 8)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M061_prefix_1_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M061_prefix_1_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M061_prefix_1_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M061_prefix_2_1_lemma
theorem DtrLemma21  : ∀ x c : ℝ, 2 * x ^ 2 + 5 * x + c = 0 → c ≤ 25 / 8 := by
  intro x c hx
  nlinarith [sq_nonneg (x + 5 / 4)]
example  : (∀ x c : ℝ, 2 * x ^ 2 + 5 * x + c = 0 → c ≤ 25 / 8) := @DtrLemma21 
#print axioms DtrLemma21
end S2Run_M061_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M061_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M061_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M061_prefix_2_2_lemma
theorem DtrLemma22  : ∀ (x c : ℝ), 2 * x ^ 2 + 5 * x + c = 0 → c ≤ 25 / 8 := by
  intro x c h
  have hs : 0 ≤ (2 * x + 5 / 2) ^ 2 := sq_nonneg _
  nlinarith
example  : (∀ (x c : ℝ), 2 * x ^ 2 + 5 * x + c = 0 → c ≤ 25 / 8) := @DtrLemma22 
#print axioms DtrLemma22
end S2Run_M061_prefix_2_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M061_prefix_2_2_lemma.DtrLemma22".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M061_prefix_2_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M061_prefix_2_2_full
theorem DtrGoal  : IsGreatest {c : ℝ | ∃ x : ℝ, 2 * x ^ 2 + 5 * x + c = 0} (25 / 8) := by
  refine ⟨⟨-5 / 4, by norm_num⟩, ?_⟩
  rintro c ⟨x, hx⟩
  have hs : 0 ≤ (2 * x + 5 / 2) ^ 2 := sq_nonneg _
  nlinarith
example  : (IsGreatest {c : ℝ | ∃ x : ℝ, 2 * x ^ 2 + 5 * x + c = 0} (25 / 8)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M061_prefix_2_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M061_prefix_2_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M061_prefix_2_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M061_prefix_2_3_lemma
theorem DtrLemma13  : ∀ x c : ℝ, 2 * x ^ 2 + 5 * x + c = 0 → 25 / 8 - c = (4 * x + 5) ^ 2 / 8 := by
  intro x c hx
  nlinarith [sq_nonneg (4 * x + 5)]
theorem DtrLemma23  : ∀ x c : ℝ, 2 * x ^ 2 + 5 * x + c = 0 → c ≤ 25 / 8 := by
  intro x c hx
  have h := (@DtrLemma13) x c hx
  nlinarith [sq_nonneg (4 * x + 5)]
example  : (∀ x c : ℝ, 2 * x ^ 2 + 5 * x + c = 0 → c ≤ 25 / 8) := @DtrLemma23 
#print axioms DtrLemma23
end S2Run_M061_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M061_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M061_prefix_2_3_lemma.DtrLemma13".toName]
  logInfo ("S2PASS/M061_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M061_prefix_2_3_full
theorem DtrLemma13  : ∀ x c : ℝ, 2 * x ^ 2 + 5 * x + c = 0 → 25 / 8 - c = (4 * x + 5) ^ 2 / 8 := by
  intro x c hx
  nlinarith [sq_nonneg (4 * x + 5)]
theorem DtrGoal  : IsGreatest {c : ℝ | ∃ x : ℝ, 2 * x ^ 2 + 5 * x + c = 0} (25 / 8) := by
  constructor
  · refine ⟨-5 / 4, ?_⟩
    norm_num
  · intro c hc
    rcases hc with ⟨x, hx⟩
    have h := (@DtrLemma13) x c hx
    nlinarith [sq_nonneg (4 * x + 5)]
example  : (IsGreatest {c : ℝ | ∃ x : ℝ, 2 * x ^ 2 + 5 * x + c = 0} (25 / 8)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M061_prefix_2_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M061_prefix_2_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M061_prefix_2_3_full.DtrLemma13".toName]
  logInfo ("S2PASS/M061_prefix_2_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M061_prefix_2_4_lemma
theorem DtrLemma24  : ∀ x c : ℝ, 2 * x ^ 2 + 5 * x + c = 0 → c ≤ 25 / 8 := by
  intro x c h
  nlinarith [sq_nonneg (4 * x + 5)]
example  : (∀ x c : ℝ, 2 * x ^ 2 + 5 * x + c = 0 → c ≤ 25 / 8) := @DtrLemma24 
#print axioms DtrLemma24
end S2Run_M061_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M061_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M061_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M061_prefix_2_4_full
theorem DtrGoal  : IsGreatest {c : ℝ | ∃ x : ℝ, 2 * x ^ 2 + 5 * x + c = 0} (25 / 8) := by
  constructor
  · refine ⟨-5 / 4, ?_⟩
    norm_num
  · rintro c ⟨x, hx⟩
    nlinarith [sq_nonneg (4 * x + 5)]
example  : (IsGreatest {c : ℝ | ∃ x : ℝ, 2 * x ^ 2 + 5 * x + c = 0} (25 / 8)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M061_prefix_2_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M061_prefix_2_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M061_prefix_2_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M061_prefix_3_1_lemma
theorem DtrLemma31  : ∃ x : ℝ, 2 * x ^ 2 + 5 * x + (25 / 8 : ℝ) = 0 := by
  refine ⟨-5 / 4, ?_⟩
  norm_num
example  : (∃ x : ℝ, 2 * x ^ 2 + 5 * x + (25 / 8 : ℝ) = 0) := @DtrLemma31 
#print axioms DtrLemma31
end S2Run_M061_prefix_3_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M061_prefix_3_1_lemma.DtrLemma31".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M061_prefix_3_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M061_prefix_3_2_lemma
theorem DtrLemma32  : ∀ x c : ℝ, 2 * x ^ 2 + 5 * x + c = 0 → 8 * (25 / 8 - c) = (4 * x + 5) ^ 2 := by
  intro x c hx
  nlinarith [sq_nonneg (4 * x + 5)]
example  : (∀ x c : ℝ, 2 * x ^ 2 + 5 * x + c = 0 → 8 * (25 / 8 - c) = (4 * x + 5) ^ 2) := @DtrLemma32 
#print axioms DtrLemma32
end S2Run_M061_prefix_3_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M061_prefix_3_2_lemma.DtrLemma32".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M061_prefix_3_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M061_prefix_3_2_full
theorem DtrGoal  : IsGreatest {c : ℝ | ∃ x : ℝ, 2 * x ^ 2 + 5 * x + c = 0} (25 / 8) := by
  refine ⟨⟨-5 / 4, by norm_num⟩, ?_⟩
  rintro c ⟨x, hx⟩
  have hs : 0 ≤ (4 * x + 5) ^ 2 := sq_nonneg _
  nlinarith
example  : (IsGreatest {c : ℝ | ∃ x : ℝ, 2 * x ^ 2 + 5 * x + c = 0} (25 / 8)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M061_prefix_3_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M061_prefix_3_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M061_prefix_3_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M061_prefix_3_3_full
theorem DtrLemma13  : ∀ x c : ℝ, 2 * x ^ 2 + 5 * x + c = 0 → 25 / 8 - c = (4 * x + 5) ^ 2 / 8 := by
  intro x c hx
  nlinarith [sq_nonneg (4 * x + 5)]
theorem DtrGoal  : IsGreatest {c : ℝ | ∃ x : ℝ, 2 * x ^ 2 + 5 * x + c = 0} (25 / 8) := by
  constructor
  · refine ⟨-5 / 4, ?_⟩
    norm_num
  · intro c hc
    rcases hc with ⟨x, hx⟩
    have h := (@DtrLemma13) x c hx
    nlinarith [sq_nonneg (4 * x + 5)]
example  : (IsGreatest {c : ℝ | ∃ x : ℝ, 2 * x ^ 2 + 5 * x + c = 0} (25 / 8)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M061_prefix_3_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M061_prefix_3_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M061_prefix_3_3_full.DtrLemma13".toName]
  logInfo ("S2PASS/M061_prefix_3_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M061_prefix_3_4_lemma
theorem DtrLemma34  : ∃ x : ℝ, 2 * x ^ 2 + 5 * x + (25 / 8 : ℝ) = 0 := by
  refine ⟨-5 / 4, ?_⟩
  norm_num
example  : (∃ x : ℝ, 2 * x ^ 2 + 5 * x + (25 / 8 : ℝ) = 0) := @DtrLemma34 
#print axioms DtrLemma34
end S2Run_M061_prefix_3_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M061_prefix_3_4_lemma.DtrLemma34".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M061_prefix_3_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M061_prefix_3_4_full
theorem DtrGoal  : IsGreatest {c : ℝ | ∃ x : ℝ, 2 * x ^ 2 + 5 * x + c = 0} (25 / 8) := by
  constructor
  · exact ⟨-5 / 4, by norm_num⟩
  · rintro c ⟨x, hx⟩
    nlinarith [sq_nonneg (4 * x + 5)]
example  : (IsGreatest {c : ℝ | ∃ x : ℝ, 2 * x ^ 2 + 5 * x + c = 0} (25 / 8)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M061_prefix_3_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M061_prefix_3_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M061_prefix_3_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0661_prefix_1_2_lemma
theorem DtrLemma12 (x : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) : x 0 * (x 0 - x 1) * (x 0 - x 2) + x 1 * (x 1 - x 2) * (x 1 - x 0) + x 2 * (x 2 - x 0) * (x 2 - x 1) = x 0 ^ 3 + x 1 ^ 3 + x 2 ^ 3 + 3 * x 0 * x 1 * x 2 - (x 0 ^ 2 * x 1 + x 0 * x 1 ^ 2 + x 1 ^ 2 * x 2 + x 1 * x 2 ^ 2 + x 2 ^ 2 * x 0 + x 2 * x 0 ^ 2) := by
  ring
example (x : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) : (x 0 * (x 0 - x 1) * (x 0 - x 2) + x 1 * (x 1 - x 2) * (x 1 - x 0) + x 2 * (x 2 - x 0) * (x 2 - x 1) = x 0 ^ 3 + x 1 ^ 3 + x 2 ^ 3 + 3 * x 0 * x 1 * x 2 - (x 0 ^ 2 * x 1 + x 0 * x 1 ^ 2 + x 1 ^ 2 * x 2 + x 1 * x 2 ^ 2 + x 2 ^ 2 * x 0 + x 2 * x 0 ^ 2)) := @DtrLemma12 x hx
#print axioms DtrLemma12
end S2Run_F0661_prefix_1_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0661_prefix_1_2_lemma.DtrLemma12".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0661_prefix_1_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0661_prefix_1_3_lemma
theorem DtrLemma13 (x : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 0 ≤ b+c-a → 0 ≤ a+c-b → 0 ≤ a+b-c → a*b*c ≥ (b+c-a)*(a+c-b)*(a+b-c) := by
  intro a b c ha hb hc hp hq hr
  have h1 := mul_nonneg hp (sq_nonneg ((a+c-b)-(a+b-c)))
  have h2 := mul_nonneg hq (sq_nonneg ((a+b-c)-(b+c-a)))
  have h3 := mul_nonneg hr (sq_nonneg ((b+c-a)-(a+c-b)))
  nlinarith
example (x : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) : (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 0 ≤ b+c-a → 0 ≤ a+c-b → 0 ≤ a+b-c → a*b*c ≥ (b+c-a)*(a+c-b)*(a+b-c)) := @DtrLemma13 x hx
#print axioms DtrLemma13
end S2Run_F0661_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0661_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0661_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0661_prefix_1_3_full
theorem DtrGoal (x : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) : x 0 * x 1 * x 2 ≥ (x 1 + x 2 - x 0) * (x 0 + x 2 - x 1) * (x 0 + x 1 - x 2) := by
  by_cases hp : 0 ≤ x 1 + x 2 - x 0
  · by_cases hq : 0 ≤ x 0 + x 2 - x 1
    · by_cases hr : 0 ≤ x 0 + x 1 - x 2
      · have h1 := mul_nonneg hp (sq_nonneg ((x 0 + x 2 - x 1) - (x 0 + x 1 - x 2)))
        have h2 := mul_nonneg hq (sq_nonneg ((x 0 + x 1 - x 2) - (x 1 + x 2 - x 0)))
        have h3 := mul_nonneg hr (sq_nonneg ((x 1 + x 2 - x 0) - (x 0 + x 2 - x 1)))
        nlinarith
      · have hq' : 0 ≤ x 0 + x 2 - x 1 := by nlinarith [hx 0, hx 1, hx 2]
        have hp' : 0 ≤ x 1 + x 2 - x 0 := by nlinarith [hx 0, hx 1, hx 2]
        have hs := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hr) (mul_nonneg hp' hq')
        have ht : 0 < x 0 * x 1 * x 2 := mul_pos (mul_pos (hx 0) (hx 1)) (hx 2)
        linarith
    · have hr' : 0 ≤ x 0 + x 1 - x 2 := by nlinarith [hx 0, hx 1, hx 2]
      have hp' : 0 ≤ x 1 + x 2 - x 0 := by nlinarith [hx 0, hx 1, hx 2]
      have hs := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hq) (mul_nonneg hr' hp')
      have ht : 0 < x 0 * x 1 * x 2 := mul_pos (mul_pos (hx 0) (hx 1)) (hx 2)
      linarith
  · have hq' : 0 ≤ x 0 + x 2 - x 1 := by nlinarith [hx 0, hx 1, hx 2]
    have hr' : 0 ≤ x 0 + x 1 - x 2 := by nlinarith [hx 0, hx 1, hx 2]
    have hs := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) (mul_nonneg hq' hr')
    have ht : 0 < x 0 * x 1 * x 2 := mul_pos (mul_pos (hx 0) (hx 1)) (hx 2)
    linarith
example (x : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) : (x 0 * x 1 * x 2 ≥ (x 1 + x 2 - x 0) * (x 0 + x 2 - x 1) * (x 0 + x 1 - x 2)) := @DtrGoal x hx
#print axioms DtrGoal
end S2Run_F0661_prefix_1_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0661_prefix_1_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0661_prefix_1_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0661_prefix_2_3_lemma
theorem DtrLemma13 (x : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 0 ≤ b+c-a → 0 ≤ a+c-b → 0 ≤ a+b-c → a*b*c ≥ (b+c-a)*(a+c-b)*(a+b-c) := by
  intro a b c ha hb hc hp hq hr
  have h1 := mul_nonneg hp (sq_nonneg ((a+c-b)-(a+b-c)))
  have h2 := mul_nonneg hq (sq_nonneg ((a+b-c)-(b+c-a)))
  have h3 := mul_nonneg hr (sq_nonneg ((b+c-a)-(a+c-b)))
  nlinarith
theorem DtrLemma23 (x : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a*b*c ≥ (b+c-a)*(a+c-b)*(a+b-c) := by
  intro a b c ha hb hc
  by_cases hp : 0 ≤ b+c-a
  · by_cases hq : 0 ≤ a+c-b
    · by_cases hr : 0 ≤ a+b-c
      · exact (@DtrLemma13 x hx) a b c ha hb hc hp hq hr
      · have hp' : 0 ≤ b+c-a := by nlinarith
        have hq' : 0 ≤ a+c-b := by nlinarith
        have hs := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hr) (mul_nonneg hp' hq')
        have ht : 0 < a*b*c := mul_pos (mul_pos ha hb) hc
        linarith
    · have hp' : 0 ≤ b+c-a := by nlinarith
      have hr' : 0 ≤ a+b-c := by nlinarith
      have hs := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp' hr') (le_of_not_ge hq)
      have ht : 0 < a*b*c := mul_pos (mul_pos ha hb) hc
      nlinarith
  · have hq' : 0 ≤ a+c-b := by nlinarith
    have hr' : 0 ≤ a+b-c := by nlinarith
    have hs := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) (mul_nonneg hq' hr')
    have ht : 0 < a*b*c := mul_pos (mul_pos ha hb) hc
    linarith
example (x : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) : (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a*b*c ≥ (b+c-a)*(a+c-b)*(a+b-c)) := @DtrLemma23 x hx
#print axioms DtrLemma23
end S2Run_F0661_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0661_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0661_prefix_2_3_lemma.DtrLemma13".toName]
  logInfo ("S2PASS/F0661_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0661_prefix_2_4_lemma
theorem DtrLemma24 (x : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) : x 0 * x 1 * x 2 - (x 1 + x 2 - x 0) * (x 0 + x 2 - x 1) * (x 0 + x 1 - x 2) = ((x 0 - x 1) ^ 2 * (x 0 + x 1 - x 2) + (x 1 - x 2) ^ 2 * (x 1 + x 2 - x 0) + (x 2 - x 0) ^ 2 * (x 2 + x 0 - x 1)) / 2 := by
  ring
example (x : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) : (x 0 * x 1 * x 2 - (x 1 + x 2 - x 0) * (x 0 + x 2 - x 1) * (x 0 + x 1 - x 2) = ((x 0 - x 1) ^ 2 * (x 0 + x 1 - x 2) + (x 1 - x 2) ^ 2 * (x 1 + x 2 - x 0) + (x 2 - x 0) ^ 2 * (x 2 + x 0 - x 1)) / 2) := @DtrLemma24 x hx
#print axioms DtrLemma24
end S2Run_F0661_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0661_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0661_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0661_prefix_3_1_lemma
theorem DtrLemma31 (x : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) : ∀ u v w : ℝ, 0 < u → 0 < v → 0 < w → u ≤ v → v ≤ w → u * v * w ≥ (v + w - u) * (u + w - v) * (u + v - w) := by
  intro u v w hu hv hw huv hvw
  by_cases h : 0 ≤ u + v - w
  · have h1 : 0 ≤ (u - v) ^ 2 * (u + v - w) := mul_nonneg (sq_nonneg _) h
    have h2 : 0 ≤ (v - w) ^ 2 * (v + w - u) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    have h3 : 0 ≤ (w - u) ^ 2 * (w + u - v) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith
  · have h1 : 0 ≤ u + w - v := by linarith
    have h2 : 0 ≤ v + w - u := by linarith
    have h3 : (v + w - u) * (u + w - v) * (u + v - w) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h2 h1) (le_of_not_ge h)
    have h4 : 0 < u * v * w := mul_pos (mul_pos hu hv) hw
    linarith
example (x : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) : (∀ u v w : ℝ, 0 < u → 0 < v → 0 < w → u ≤ v → v ≤ w → u * v * w ≥ (v + w - u) * (u + w - v) * (u + v - w)) := @DtrLemma31 x hx
#print axioms DtrLemma31
end S2Run_F0661_prefix_3_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0661_prefix_3_1_lemma.DtrLemma31".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0661_prefix_3_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0661_prefix_3_1_full
theorem DtrGoal (x : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) : x 0 * x 1 * x 2 ≥ (x 1 + x 2 - x 0) * (x 0 + x 2 - x 1) * (x 0 + x 1 - x 2) := by
  have hs : ∀ u v w : ℝ, 0 < u → 0 < v → 0 < w → u ≤ v → v ≤ w →
      u * v * w ≥ (v + w - u) * (u + w - v) * (u + v - w) := by
    intro u v w hu hv hw huv hvw
    by_cases h : 0 ≤ u + v - w
    · have h1 : 0 ≤ (u - v) ^ 2 * (u + v - w) := mul_nonneg (sq_nonneg _) h
      have h2 : 0 ≤ (v - w) ^ 2 * (v + w - u) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      have h3 : 0 ≤ (w - u) ^ 2 * (w + u - v) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      nlinarith
    · have h1 : 0 ≤ u + w - v := by linarith
      have h2 : 0 ≤ v + w - u := by linarith
      have h3 : (v + w - u) * (u + w - v) * (u + v - w) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h2 h1) (le_of_not_ge h)
      have h4 : 0 < u * v * w := mul_pos (mul_pos hu hv) hw
      linarith
  have ha := hx 0
  have hb := hx 1
  have hc := hx 2
  rcases le_total (x 0) (x 1) with hab | hba
  · rcases le_total (x 1) (x 2) with hbc | hcb
    · exact hs (x 0) (x 1) (x 2) ha hb hc hab hbc
    · rcases le_total (x 0) (x 2) with hac | hca
      · convert hs (x 0) (x 2) (x 1) ha hc hb hac hcb using 1 <;> ring
      · convert hs (x 2) (x 0) (x 1) hc ha hb hca hab using 1 <;> ring
  · rcases le_total (x 1) (x 2) with hbc | hcb
    · rcases le_total (x 0) (x 2) with hac | hca
      · convert hs (x 1) (x 0) (x 2) hb ha hc hba hac using 1 <;> ring
      · convert hs (x 1) (x 2) (x 0) hb hc ha hbc hca using 1 <;> ring
    · convert hs (x 2) (x 1) (x 0) hc hb ha hcb hba using 1 <;> ring
example (x : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) : (x 0 * x 1 * x 2 ≥ (x 1 + x 2 - x 0) * (x 0 + x 2 - x 1) * (x 0 + x 1 - x 2)) := @DtrGoal x hx
#print axioms DtrGoal
end S2Run_F0661_prefix_3_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0661_prefix_3_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0661_prefix_3_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0661_prefix_3_3_full
theorem DtrLemma13 (x : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 0 ≤ b+c-a → 0 ≤ a+c-b → 0 ≤ a+b-c → a*b*c ≥ (b+c-a)*(a+c-b)*(a+b-c) := by
  intro a b c ha hb hc hp hq hr
  have h1 := mul_nonneg hp (sq_nonneg ((a+c-b)-(a+b-c)))
  have h2 := mul_nonneg hq (sq_nonneg ((a+b-c)-(b+c-a)))
  have h3 := mul_nonneg hr (sq_nonneg ((b+c-a)-(a+c-b)))
  nlinarith
theorem DtrLemma23 (x : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a*b*c ≥ (b+c-a)*(a+c-b)*(a+b-c) := by
  intro a b c ha hb hc
  by_cases hp : 0 ≤ b+c-a
  · by_cases hq : 0 ≤ a+c-b
    · by_cases hr : 0 ≤ a+b-c
      · exact (@DtrLemma13 x hx) a b c ha hb hc hp hq hr
      · have hp' : 0 ≤ b+c-a := by nlinarith
        have hq' : 0 ≤ a+c-b := by nlinarith
        have hs := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hr) (mul_nonneg hp' hq')
        have ht : 0 < a*b*c := mul_pos (mul_pos ha hb) hc
        linarith
    · have hp' : 0 ≤ b+c-a := by nlinarith
      have hr' : 0 ≤ a+b-c := by nlinarith
      have hs := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp' hr') (le_of_not_ge hq)
      have ht : 0 < a*b*c := mul_pos (mul_pos ha hb) hc
      nlinarith
  · have hq' : 0 ≤ a+c-b := by nlinarith
    have hr' : 0 ≤ a+b-c := by nlinarith
    have hs := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) (mul_nonneg hq' hr')
    have ht : 0 < a*b*c := mul_pos (mul_pos ha hb) hc
    linarith
theorem DtrGoal (x : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) : x 0 * x 1 * x 2 ≥ (x 1 + x 2 - x 0) * (x 0 + x 2 - x 1) * (x 0 + x 1 - x 2) := by
  exact (@DtrLemma23 x hx) (x 0) (x 1) (x 2) (hx 0) (hx 1) (hx 2)
example (x : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) : (x 0 * x 1 * x 2 ≥ (x 1 + x 2 - x 0) * (x 0 + x 2 - x 1) * (x 0 + x 1 - x 2)) := @DtrGoal x hx
#print axioms DtrGoal
end S2Run_F0661_prefix_3_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0661_prefix_3_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0661_prefix_3_3_full.DtrLemma13".toName,"S2Run_F0661_prefix_3_3_full.DtrLemma23".toName]
  logInfo ("S2PASS/F0661_prefix_3_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0738_prefix_1_1_lemma
theorem DtrLemma11 (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : (x.1 * y.1 + x.2 * y.2 - 1) ^ 2 - (x.1 ^ 2 + x.2 ^ 2 - 1) * (y.1 ^ 2 + y.2 ^ 2 - 1) = (1 - (x.1 ^ 2 + x.2 ^ 2)) * (y.1 ^ 2 + y.2 ^ 2 - 1) + (x.1 * y.1 + x.2 * y.2 - 1) ^ 2 := by
  ring
example (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : ((x.1 * y.1 + x.2 * y.2 - 1) ^ 2 - (x.1 ^ 2 + x.2 ^ 2 - 1) * (y.1 ^ 2 + y.2 ^ 2 - 1) = (1 - (x.1 ^ 2 + x.2 ^ 2)) * (y.1 ^ 2 + y.2 ^ 2 - 1) + (x.1 * y.1 + x.2 * y.2 - 1) ^ 2) := @DtrLemma11 x y h₀
#print axioms DtrLemma11
end S2Run_F0738_prefix_1_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0738_prefix_1_1_lemma.DtrLemma11".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0738_prefix_1_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0738_prefix_1_4_lemma
theorem DtrLemma14 (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : (x.1 * y.2 - x.2 * y.1) ^ 2 ≥ 0 := by
  exact sq_nonneg (x.1 * y.2 - x.2 * y.1)
example (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : ((x.1 * y.2 - x.2 * y.1) ^ 2 ≥ 0) := @DtrLemma14 x y h₀
#print axioms DtrLemma14
end S2Run_F0738_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0738_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0738_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0738_prefix_2_4_lemma
theorem DtrLemma24 (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : (x.1 * y.2 - x.2 * y.1) ^ 2 ≥ 0 := by
  exact sq_nonneg (x.1 * y.2 - x.2 * y.1)
example (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : ((x.1 * y.2 - x.2 * y.1) ^ 2 ≥ 0) := @DtrLemma24 x y h₀
#print axioms DtrLemma24
end S2Run_F0738_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0738_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0738_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0118_prefix_1_4_full
theorem DtrGoal {a b c d : ℤ} (h : a * d - b * c > 1) : ¬(a * d - b * c ∣ a ∧ a * d - b * c ∣ b ∧ a * d - b * c ∣ c ∧ a * d - b * c ∣ d) := by
  intro hcon
  rcases hcon with ⟨ha, hb, hc, hd⟩
  have hn : 0 < a * d - b * c := by omega
  have h1 : (a * d - b * c) * (a * d - b * c) ∣ a * d :=
    mul_dvd_mul ha hd
  have h2 : (a * d - b * c) * (a * d - b * c) ∣ b * c :=
    mul_dvd_mul hb hc
  have hdiv : (a * d - b * c) * (a * d - b * c) ∣ a * d - b * c :=
    dvd_sub h1 h2
  have hle := Int.le_of_dvd hn hdiv
  nlinarith
example {a b c d : ℤ} (h : a * d - b * c > 1) : (¬(a * d - b * c ∣ a ∧ a * d - b * c ∣ b ∧ a * d - b * c ∣ c ∧ a * d - b * c ∣ d)) := @DtrGoal a b c d h
#print axioms DtrGoal
end S2Run_F0118_prefix_1_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0118_prefix_1_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0118_prefix_1_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0118_prefix_2_2_lemma
theorem DtrLemma22 {a b c d : ℤ} (h : a * d - b * c > 1) : ∀ a b c d : ℤ, a * d - b * c ∣ a → a * d - b * c ∣ b → a * d - b * c ∣ c → a * d - b * c ∣ d → (a * d - b * c) * (a * d - b * c) ∣ a * d - b * c := by
  intro a b c d ha hb hc hd
  have h₁ : (a * d - b * c) * (a * d - b * c) ∣ a * d := mul_dvd_mul ha hd
  have h₂ : (a * d - b * c) * (a * d - b * c) ∣ b * c := mul_dvd_mul hb hc
  simpa using dvd_sub h₁ h₂
example {a b c d : ℤ} (h : a * d - b * c > 1) : (∀ a b c d : ℤ, a * d - b * c ∣ a → a * d - b * c ∣ b → a * d - b * c ∣ c → a * d - b * c ∣ d → (a * d - b * c) * (a * d - b * c) ∣ a * d - b * c) := @DtrLemma22 a b c d h
#print axioms DtrLemma22
end S2Run_F0118_prefix_2_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0118_prefix_2_2_lemma.DtrLemma22".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0118_prefix_2_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0118_prefix_2_2_full
theorem DtrGoal {a b c d : ℤ} (h : a * d - b * c > 1) : ¬(a * d - b * c ∣ a ∧ a * d - b * c ∣ b ∧ a * d - b * c ∣ c ∧ a * d - b * c ∣ d) := by
  intro hdiv
  rcases hdiv with ⟨ha, hb, hc, hd⟩
  have h₁ : (a * d - b * c) * (a * d - b * c) ∣ a * d := mul_dvd_mul ha hd
  have h₂ : (a * d - b * c) * (a * d - b * c) ∣ b * c := mul_dvd_mul hb hc
  have h₃ : (a * d - b * c) * (a * d - b * c) ∣ a * d - b * c := by
    simpa using dvd_sub h₁ h₂
  have hpos : 0 < a * d - b * c := by omega
  have hle := Int.le_of_dvd hpos h₃
  nlinarith
example {a b c d : ℤ} (h : a * d - b * c > 1) : (¬(a * d - b * c ∣ a ∧ a * d - b * c ∣ b ∧ a * d - b * c ∣ c ∧ a * d - b * c ∣ d)) := @DtrGoal a b c d h
#print axioms DtrGoal
end S2Run_F0118_prefix_2_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0118_prefix_2_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0118_prefix_2_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0118_prefix_2_3_lemma
theorem DtrLemma23 {a b c d : ℤ} (h : a * d - b * c > 1) : ∀ a b c d : ℤ, a * d - b * c ∣ a → a * d - b * c ∣ d → a * d - b * c ∣ b → a * d - b * c ∣ c → (a * d - b * c) * (a * d - b * c) ∣ a * d - b * c := by
  intro a b c d ha hd hb hc
  have h₁ := mul_dvd_mul ha hd
  have h₂ := mul_dvd_mul hb hc
  simpa [mul_sub, mul_assoc] using dvd_sub h₁ h₂
example {a b c d : ℤ} (h : a * d - b * c > 1) : (∀ a b c d : ℤ, a * d - b * c ∣ a → a * d - b * c ∣ d → a * d - b * c ∣ b → a * d - b * c ∣ c → (a * d - b * c) * (a * d - b * c) ∣ a * d - b * c) := @DtrLemma23 a b c d h
#print axioms DtrLemma23
end S2Run_F0118_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0118_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0118_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0118_prefix_2_3_full
theorem DtrGoal {a b c d : ℤ} (h : a * d - b * c > 1) : ¬(a * d - b * c ∣ a ∧ a * d - b * c ∣ b ∧ a * d - b * c ∣ c ∧ a * d - b * c ∣ d) := by
  rintro ⟨ha, hb, hc, hd⟩
  have h₁ := mul_dvd_mul ha hd
  have h₂ := mul_dvd_mul hb hc
  have hsq : (a * d - b * c) * (a * d - b * c) ∣ a * d - b * c := by
    simpa [mul_sub, mul_assoc] using dvd_sub h₁ h₂
  obtain ⟨k, hk⟩ := hsq
  have hn : a * d - b * c ≠ 0 := by omega
  have hz : (a * d - b * c) * (1 - (a * d - b * c) * k) = 0 := by
    nlinarith [hk]
  have heq : 1 = (a * d - b * c) * k := by
    rcases mul_eq_zero.mp hz with hzero | hzero
    · exact False.elim (hn hzero)
    · linarith
  have hd1 : a * d - b * c ∣ 1 := ⟨k, heq⟩
  have hp := Int.le_of_dvd (by norm_num : (0 : ℤ) < 1) hd1
  have hm : -(a * d - b * c) ≤ 1 :=
    Int.le_of_dvd (by norm_num : (0 : ℤ) < 1) ⟨-k, by rw [heq]; ring⟩
  omega
example {a b c d : ℤ} (h : a * d - b * c > 1) : (¬(a * d - b * c ∣ a ∧ a * d - b * c ∣ b ∧ a * d - b * c ∣ c ∧ a * d - b * c ∣ d)) := @DtrGoal a b c d h
#print axioms DtrGoal
end S2Run_F0118_prefix_2_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0118_prefix_2_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0118_prefix_2_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0118_prefix_2_4_full
theorem DtrGoal {a b c d : ℤ} (h : a * d - b * c > 1) : ¬(a * d - b * c ∣ a ∧ a * d - b * c ∣ b ∧ a * d - b * c ∣ c ∧ a * d - b * c ∣ d) := by
  intro hcon
  rcases hcon with ⟨ha, hb, hc, hd⟩
  have hn : 0 < a * d - b * c := by omega
  have h1 : (a * d - b * c) * (a * d - b * c) ∣ a * d :=
    mul_dvd_mul ha hd
  have h2 : (a * d - b * c) * (a * d - b * c) ∣ b * c :=
    mul_dvd_mul hb hc
  have hdiv : (a * d - b * c) * (a * d - b * c) ∣ a * d - b * c :=
    dvd_sub h1 h2
  have hle := Int.le_of_dvd hn hdiv
  nlinarith
example {a b c d : ℤ} (h : a * d - b * c > 1) : (¬(a * d - b * c ∣ a ∧ a * d - b * c ∣ b ∧ a * d - b * c ∣ c ∧ a * d - b * c ∣ d)) := @DtrGoal a b c d h
#print axioms DtrGoal
end S2Run_F0118_prefix_2_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0118_prefix_2_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0118_prefix_2_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0118_prefix_3_1_full
theorem DtrGoal {a b c d : ℤ} (h : a * d - b * c > 1) : ¬(a * d - b * c ∣ a ∧ a * d - b * c ∣ b ∧ a * d - b * c ∣ c ∧ a * d - b * c ∣ d) := by
  intro hdiv
  rcases hdiv with ⟨ha, hb, hc, hd⟩
  have h₁ : (a * d - b * c) * (a * d - b * c) ∣ a * d :=
    mul_dvd_mul ha hd
  have h₂ : (a * d - b * c) * (a * d - b * c) ∣ b * c :=
    mul_dvd_mul hb hc
  have h₃ : (a * d - b * c) * (a * d - b * c) ∣ a * d - b * c := by
    simpa using dvd_sub h₁ h₂
  have hle : (a * d - b * c) * (a * d - b * c) ≤ a * d - b * c :=
    Int.le_of_dvd (by omega) h₃
  nlinarith
example {a b c d : ℤ} (h : a * d - b * c > 1) : (¬(a * d - b * c ∣ a ∧ a * d - b * c ∣ b ∧ a * d - b * c ∣ c ∧ a * d - b * c ∣ d)) := @DtrGoal a b c d h
#print axioms DtrGoal
end S2Run_F0118_prefix_3_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0118_prefix_3_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0118_prefix_3_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0118_prefix_3_2_full
theorem DtrLemma22 {a b c d : ℤ} (h : a * d - b * c > 1) : ∀ a b c d : ℤ, a * d - b * c ∣ a → a * d - b * c ∣ b → a * d - b * c ∣ c → a * d - b * c ∣ d → (a * d - b * c) * (a * d - b * c) ∣ a * d - b * c := by
  intro a b c d ha hb hc hd
  have h₁ : (a * d - b * c) * (a * d - b * c) ∣ a * d := mul_dvd_mul ha hd
  have h₂ : (a * d - b * c) * (a * d - b * c) ∣ b * c := mul_dvd_mul hb hc
  simpa using dvd_sub h₁ h₂
theorem DtrGoal {a b c d : ℤ} (h : a * d - b * c > 1) : ¬(a * d - b * c ∣ a ∧ a * d - b * c ∣ b ∧ a * d - b * c ∣ c ∧ a * d - b * c ∣ d) := by
  intro hdiv
  rcases hdiv with ⟨ha, hb, hc, hd⟩
  have h₃ := (@DtrLemma22 a b c d h) a b c d ha hb hc hd
  have hpos : 0 < a * d - b * c := by omega
  have hle := Int.le_of_dvd hpos h₃
  nlinarith
example {a b c d : ℤ} (h : a * d - b * c > 1) : (¬(a * d - b * c ∣ a ∧ a * d - b * c ∣ b ∧ a * d - b * c ∣ c ∧ a * d - b * c ∣ d)) := @DtrGoal a b c d h
#print axioms DtrGoal
end S2Run_F0118_prefix_3_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0118_prefix_3_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0118_prefix_3_2_full.DtrLemma22".toName]
  logInfo ("S2PASS/F0118_prefix_3_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0118_prefix_3_3_full
theorem DtrGoal {a b c d : ℤ} (h : a * d - b * c > 1) : ¬(a * d - b * c ∣ a ∧ a * d - b * c ∣ b ∧ a * d - b * c ∣ c ∧ a * d - b * c ∣ d) := by
  rintro ⟨ha, hb, hc, hd⟩
  have hsq : (a * d - b * c) * (a * d - b * c) ∣ a * d - b * c := by
    have h₁ := mul_dvd_mul ha hd
    have h₂ := mul_dvd_mul hb hc
    simpa [mul_sub, mul_assoc] using dvd_sub h₁ h₂
  obtain ⟨k, hk⟩ := hsq
  have hn : a * d - b * c ≠ 0 := by omega
  have hz : (a * d - b * c) * (1 - (a * d - b * c) * k) = 0 := by
    nlinarith [hk]
  have heq : 1 = (a * d - b * c) * k := by
    rcases mul_eq_zero.mp hz with hzero | hzero
    · exact False.elim (hn hzero)
    · linarith
  have hd1 : a * d - b * c ∣ 1 := ⟨k, heq⟩
  have hp := Int.le_of_dvd (by norm_num : (0 : ℤ) < 1) hd1
  have hm : -(a * d - b * c) ≤ 1 :=
    Int.le_of_dvd (by norm_num : (0 : ℤ) < 1) ⟨-k, by rw [heq]; ring⟩
  omega
example {a b c d : ℤ} (h : a * d - b * c > 1) : (¬(a * d - b * c ∣ a ∧ a * d - b * c ∣ b ∧ a * d - b * c ∣ c ∧ a * d - b * c ∣ d)) := @DtrGoal a b c d h
#print axioms DtrGoal
end S2Run_F0118_prefix_3_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0118_prefix_3_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0118_prefix_3_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0118_prefix_3_4_lemma
theorem DtrLemma34 {a b c d : ℤ} (h : a * d - b * c > 1) : ∀ a b c d : ℤ, a * d - b * c ∣ a → a * d - b * c ∣ d → a * d - b * c ∣ b → a * d - b * c ∣ c → (a * d - b * c) * (a * d - b * c) ∣ a * d - b * c := by
  intro a b c d ha hd hb hc
  have h1 : (a * d - b * c) * (a * d - b * c) ∣ a * d := mul_dvd_mul ha hd
  have h2 : (a * d - b * c) * (a * d - b * c) ∣ b * c := mul_dvd_mul hb hc
  exact dvd_sub h1 h2
example {a b c d : ℤ} (h : a * d - b * c > 1) : (∀ a b c d : ℤ, a * d - b * c ∣ a → a * d - b * c ∣ d → a * d - b * c ∣ b → a * d - b * c ∣ c → (a * d - b * c) * (a * d - b * c) ∣ a * d - b * c) := @DtrLemma34 a b c d h
#print axioms DtrLemma34
end S2Run_F0118_prefix_3_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0118_prefix_3_4_lemma.DtrLemma34".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0118_prefix_3_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0118_prefix_3_4_full
theorem DtrGoal {a b c d : ℤ} (h : a * d - b * c > 1) : ¬(a * d - b * c ∣ a ∧ a * d - b * c ∣ b ∧ a * d - b * c ∣ c ∧ a * d - b * c ∣ d) := by
  intro hcon
  rcases hcon with ⟨ha, hb, hc, hd⟩
  have hn : 0 < a * d - b * c := by omega
  have h1 : (a * d - b * c) * (a * d - b * c) ∣ a * d := mul_dvd_mul ha hd
  have h2 : (a * d - b * c) * (a * d - b * c) ∣ b * c := mul_dvd_mul hb hc
  have hdiv : (a * d - b * c) * (a * d - b * c) ∣ a * d - b * c := dvd_sub h1 h2
  have hle := Int.le_of_dvd hn hdiv
  nlinarith
example {a b c d : ℤ} (h : a * d - b * c > 1) : (¬(a * d - b * c ∣ a ∧ a * d - b * c ∣ b ∧ a * d - b * c ∣ c ∧ a * d - b * c ∣ d)) := @DtrGoal a b c d h
#print axioms DtrGoal
end S2Run_F0118_prefix_3_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0118_prefix_3_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0118_prefix_3_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_prefix_1_1_lemma
theorem DtrLemma11 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a) := by
  intro a ha h2a
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, one_div_div, one_div_div]
  field_simp [ha, h2a]
  have h := Real.sin_sub (2 * a) a
  rw [show 2 * a - a = a by ring] at h
  nlinarith [h]
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a)) := @DtrLemma11 n x h₀ h₁
#print axioms DtrLemma11
end S2Run_M202_prefix_1_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_prefix_1_1_lemma.DtrLemma11".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_prefix_1_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_prefix_1_2_lemma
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
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (a : ℝ), Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = Real.cot a - Real.cot (2 * a)) := @DtrLemma12 n x h₀ h₁
#print axioms DtrLemma12
end S2Run_M202_prefix_1_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_prefix_1_2_lemma.DtrLemma12".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_prefix_1_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_prefix_1_4_lemma
theorem DtrLemma14 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (y : ℝ), Real.sin y ≠ 0 → Real.sin (2 * y) ≠ 0 → 1 / Real.tan y - 1 / Real.tan (2 * y) = 1 / Real.sin (2 * y) := by
  intro y hy h2
  simp only [one_div, Real.tan_eq_sin_div_cos, inv_div]
  rw [Real.sin_two_mul] at h2 ⊢
  rw [Real.cos_two_mul]
  field_simp
  ring
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (y : ℝ), Real.sin y ≠ 0 → Real.sin (2 * y) ≠ 0 → 1 / Real.tan y - 1 / Real.tan (2 * y) = 1 / Real.sin (2 * y)) := @DtrLemma14 n x h₀ h₁
#print axioms DtrLemma14
end S2Run_M202_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_prefix_2_1_lemma
theorem DtrLemma21 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a) := by
  intro a ha h2a
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, one_div_div, one_div_div]
  field_simp [ha, h2a]
  have h := Real.sin_sub (2 * a) a
  rw [show 2 * a - a = a by ring] at h
  nlinarith [h]
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = 1 / Real.tan a - 1 / Real.tan (2 * a)) := @DtrLemma21 n x h₀ h₁
#print axioms DtrLemma21
end S2Run_M202_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_prefix_2_2_lemma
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
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (a : ℝ), Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → 1 / Real.sin (2 * a) = Real.cot a - Real.cot (2 * a)) := @DtrLemma22 n x h₀ h₁
#print axioms DtrLemma22
end S2Run_M202_prefix_2_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_prefix_2_2_lemma.DtrLemma22".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_prefix_2_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_prefix_3_2_lemma
theorem DtrLemma32 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) → 0 < n → Real.cos (2 ^ (n - 1) * x) ≠ 0 := by
  intro n x h₀ h₁ hc
  have hs : Real.sin (2 ^ n * x) ≠ 0 := by
    intro hz
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hz
    apply h₀ n (le_refl n) k
    rw [hk]
    field_simp
  apply hs
  have hn : n = (n - 1) + 1 := by omega
  rw [hn, pow_succ]
  rw [show 2 ^ (n - 1) * 2 * x = 2 * (2 ^ (n - 1) * x) by ring,
    Real.sin_two_mul, hc, mul_zero]
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ (n : ℕ) (x : ℝ), (∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) → 0 < n → Real.cos (2 ^ (n - 1) * x) ≠ 0) := @DtrLemma32 n x h₀ h₁
#print axioms DtrLemma32
end S2Run_M202_prefix_3_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_prefix_3_2_lemma.DtrLemma32".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_prefix_3_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M202_prefix_3_3_lemma
theorem DtrLemma33 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : ∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → Real.cos a ≠ 0 := by
  intro a ha h2a hc
  apply h2a
  rw [Real.sin_two_mul]
  simp [ha, hc]
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : (∀ a : ℝ, Real.sin a ≠ 0 → Real.sin (2 * a) ≠ 0 → Real.cos a ≠ 0) := @DtrLemma33 n x h₀ h₁
#print axioms DtrLemma33
end S2Run_M202_prefix_3_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M202_prefix_3_3_lemma.DtrLemma33".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M202_prefix_3_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_prefix_2_1_lemma
theorem DtrLemma21 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ≥ 2 := by
  omega
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ≥ 2) := @DtrLemma21 n hn p hp hnp hpn
#print axioms DtrLemma21
end S2Run_F3643_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3643_prefix_2_3_lemma
theorem DtrLemma23 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : n ^ 2 + n + 1 = n * (n + 1) + 1 := by
  ring
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : (n ^ 2 + n + 1 = n * (n + 1) + 1) := @DtrLemma23 n hn p hp hnp hpn
#print axioms DtrLemma23
end S2Run_F3643_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3643_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3643_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M188_prefix_2_1_full
theorem DtrGoal  : IsLeast {n : ℕ | ∃ a : Fin n → ℝ, (∀ n, abs (a n) < 1) ∧ ∑ k, abs (a k) = 19 + abs (∑ k, a k)} (20) := by
  constructor
  · refine ⟨fun k => if k.val < 10 then (19 : ℝ) / 20 else -(19 : ℝ) / 20, ?_, ?_⟩
    · intro k
      dsimp
      split_ifs <;> norm_num
    · simp only [Fin.sum_univ_succ]
      norm_num [Fin.sum_univ_succ, Finset.sum_ite, Finset.sum_const, abs_of_pos]
  · intro n hn
    obtain ⟨a, ha, he⟩ := hn
    by_contra hcon
    have hn' : n ≤ 19 := by omega
    have hpos : 0 < n := by
      by_contra hz
      have : n = 0 := by omega
      subst n
      simp at he
    have hsum : (∑ k, abs (a k)) < (n : ℝ) := by
      calc
        (∑ k, abs (a k)) < ∑ _k : Fin n, (1 : ℝ) := by
          apply Finset.sum_lt_sum
          · intro k hk
            exact le_of_lt (ha k)
          · exact ⟨⟨0, hpos⟩, Finset.mem_univ _, ha ⟨0, hpos⟩⟩
        _ = (n : ℝ) := by simp
    rw [he] at hsum
    have hnonneg : 0 ≤ abs (∑ k, a k) := abs_nonneg _
    have hcast : (n : ℝ) ≤ 19 := by exact_mod_cast hn'
    linarith
example  : (IsLeast {n : ℕ | ∃ a : Fin n → ℝ, (∀ n, abs (a n) < 1) ∧ ∑ k, abs (a k) = 19 + abs (∑ k, a k)} (20)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M188_prefix_2_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M188_prefix_2_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M188_prefix_2_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M188_prefix_2_4_lemma
theorem DtrLemma24  : ∀ n : ℕ, 0 < n → (∑ _k : Fin n, (1 : ℝ)) = n := by
  intro n hn
  simp
example  : (∀ n : ℕ, 0 < n → (∑ _k : Fin n, (1 : ℝ)) = n) := @DtrLemma24 
#print axioms DtrLemma24
end S2Run_M188_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M188_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M188_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M188_prefix_3_1_lemma
theorem DtrLemma31  : ∀ n : ℕ, (∑ _k : Fin n, (1 : ℝ)) = n := by
  intro n
  simp
example  : (∀ n : ℕ, (∑ _k : Fin n, (1 : ℝ)) = n) := @DtrLemma31 
#print axioms DtrLemma31
end S2Run_M188_prefix_3_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M188_prefix_3_1_lemma.DtrLemma31".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M188_prefix_3_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M188_prefix_3_3_lemma
theorem DtrLemma33  : ∀ (n : ℕ) (a : Fin n → ℝ), (∀ k, abs (a k) < 1) → 0 < n → (∑ k, abs (a k)) < (n : ℝ) := by
  intro n a ha hn
  calc
    (∑ k, abs (a k)) < ∑ _k : Fin n, (1 : ℝ) := by
      apply Finset.sum_lt_sum
      · intro k hk
        exact (ha k).le
      · refine ⟨⟨0, hn⟩, Finset.mem_univ _, ?_⟩
        simpa using ha ⟨0, hn⟩
    _ = (n : ℝ) := by simp
example  : (∀ (n : ℕ) (a : Fin n → ℝ), (∀ k, abs (a k) < 1) → 0 < n → (∑ k, abs (a k)) < (n : ℝ)) := @DtrLemma33 
#print axioms DtrLemma33
end S2Run_M188_prefix_3_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M188_prefix_3_3_lemma.DtrLemma33".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M188_prefix_3_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M188_prefix_3_4_lemma
theorem DtrLemma34  : ∀ n : ℕ, 0 < n → (∑ _k : Fin n, (1 : ℝ)) = n := by
  intro n hn
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
example  : (∀ n : ℕ, 0 < n → (∑ _k : Fin n, (1 : ℝ)) = n) := @DtrLemma34 
#print axioms DtrLemma34
end S2Run_M188_prefix_3_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M188_prefix_3_4_lemma.DtrLemma34".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M188_prefix_3_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4585_prefix_1_1_lemma
theorem DtrLemma11 (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : ∀ x : ℤ, (x ^ 2 + x + 1) ^ 2 + 1 = (x ^ 2 + 1) * (x ^ 2 + 2 * x + 2) := by
  intro x
  ring
example (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : (∀ x : ℤ, (x ^ 2 + x + 1) ^ 2 + 1 = (x ^ 2 + 1) * (x ^ 2 + 2 * x + 2)) := @DtrLemma11 a ha1 han
#print axioms DtrLemma11
end S2Run_F4585_prefix_1_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4585_prefix_1_1_lemma.DtrLemma11".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4585_prefix_1_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4585_prefix_1_1_full
theorem DtrGoal (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : ∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1 := by
  intro n hn
  rw [han n hn]
  refine ⟨a n ^ 2 + 2 * a n + 2, ?_⟩
  ring
example (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : (∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1) := @DtrGoal a ha1 han
#print axioms DtrGoal
end S2Run_F4585_prefix_1_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4585_prefix_1_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4585_prefix_1_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4585_prefix_1_2_lemma
theorem DtrLemma12 (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : ∀ x : ℤ, x ^ 2 + 1 ∣ (x ^ 2 + x + 1) ^ 2 + 1 := by
  intro x
  use x ^ 2 + 2 * x + 2
  ring
example (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : (∀ x : ℤ, x ^ 2 + 1 ∣ (x ^ 2 + x + 1) ^ 2 + 1) := @DtrLemma12 a ha1 han
#print axioms DtrLemma12
end S2Run_F4585_prefix_1_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4585_prefix_1_2_lemma.DtrLemma12".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4585_prefix_1_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4585_prefix_1_2_full
theorem DtrGoal (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : ∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1 := by
  intro n hn
  rw [han n hn]
  use a n ^ 2 + 2 * a n + 2
  ring
example (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : (∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1) := @DtrGoal a ha1 han
#print axioms DtrGoal
end S2Run_F4585_prefix_1_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4585_prefix_1_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4585_prefix_1_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4585_prefix_1_3_lemma
theorem DtrLemma13 (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : ∀ x : ℤ, (x ^ 2 + x + 1) ^ 2 + 1 = (x ^ 2 + 1) * (x ^ 2 + 2 * x + 2) := by
  intro x
  ring
example (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : (∀ x : ℤ, (x ^ 2 + x + 1) ^ 2 + 1 = (x ^ 2 + 1) * (x ^ 2 + 2 * x + 2)) := @DtrLemma13 a ha1 han
#print axioms DtrLemma13
end S2Run_F4585_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4585_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4585_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4585_prefix_1_3_full
theorem DtrGoal (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : ∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1 := by
  intro n hn
  rw [han n hn]
  refine ⟨a n ^ 2 + 2 * a n + 2, ?_⟩
  ring
example (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : (∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1) := @DtrGoal a ha1 han
#print axioms DtrGoal
end S2Run_F4585_prefix_1_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4585_prefix_1_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4585_prefix_1_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4585_prefix_1_4_lemma
theorem DtrLemma14 (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : ∀ x : ℤ, (x ^ 2 + 1) * (x ^ 2 + 2 * x + 2) = (x ^ 2 + x + 1) ^ 2 + 1 := by
  intro x
  ring
example (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : (∀ x : ℤ, (x ^ 2 + 1) * (x ^ 2 + 2 * x + 2) = (x ^ 2 + x + 1) ^ 2 + 1) := @DtrLemma14 a ha1 han
#print axioms DtrLemma14
end S2Run_F4585_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4585_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4585_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4585_prefix_1_4_full
theorem DtrGoal (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : ∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1 := by
  intro n hn
  rw [han n hn]
  have h : (a n ^ 2 + 1) * (a n ^ 2 + 2 * a n + 2) = (a n ^ 2 + a n + 1) ^ 2 + 1 := by
    ring
  rw [← h]
  exact dvd_mul_right (a n ^ 2 + 1) (a n ^ 2 + 2 * a n + 2)
example (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : (∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1) := @DtrGoal a ha1 han
#print axioms DtrGoal
end S2Run_F4585_prefix_1_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4585_prefix_1_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4585_prefix_1_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4585_prefix_2_1_lemma
theorem DtrLemma21 (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : ∀ x : ℤ, (x ^ 2 + x + 1) ^ 2 + 1 = (x ^ 2 + 1) * (x ^ 2 + 2 * x + 2) := by
  intro x
  ring
example (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : (∀ x : ℤ, (x ^ 2 + x + 1) ^ 2 + 1 = (x ^ 2 + 1) * (x ^ 2 + 2 * x + 2)) := @DtrLemma21 a ha1 han
#print axioms DtrLemma21
end S2Run_F4585_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4585_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4585_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4585_prefix_2_1_full
theorem DtrGoal (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : ∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1 := by
  intro n hn
  rw [han n hn]
  refine ⟨a n ^ 2 + 2 * a n + 2, ?_⟩
  ring
example (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : (∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1) := @DtrGoal a ha1 han
#print axioms DtrGoal
end S2Run_F4585_prefix_2_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4585_prefix_2_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4585_prefix_2_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4585_prefix_2_2_lemma
theorem DtrLemma22 (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : ∀ x : ℤ, x ^ 2 + 1 ∣ (x ^ 2 + x + 1) ^ 2 + 1 := by
  intro x
  use x ^ 2 + 2 * x + 2
  ring
example (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : (∀ x : ℤ, x ^ 2 + 1 ∣ (x ^ 2 + x + 1) ^ 2 + 1) := @DtrLemma22 a ha1 han
#print axioms DtrLemma22
end S2Run_F4585_prefix_2_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4585_prefix_2_2_lemma.DtrLemma22".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4585_prefix_2_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4585_prefix_2_2_full
theorem DtrGoal (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : ∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1 := by
  intro n hn
  rw [han n hn]
  use a n ^ 2 + 2 * a n + 2
  ring
example (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : (∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1) := @DtrGoal a ha1 han
#print axioms DtrGoal
end S2Run_F4585_prefix_2_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4585_prefix_2_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4585_prefix_2_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4585_prefix_2_3_lemma
theorem DtrLemma23 (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : ∀ x : ℤ, (x ^ 2 + x + 1) ^ 2 + 1 = (x ^ 2 + 1) * (x ^ 2 + 2 * x + 2) := by
  intro x
  ring
example (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : (∀ x : ℤ, (x ^ 2 + x + 1) ^ 2 + 1 = (x ^ 2 + 1) * (x ^ 2 + 2 * x + 2)) := @DtrLemma23 a ha1 han
#print axioms DtrLemma23
end S2Run_F4585_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4585_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4585_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4585_prefix_2_3_full
theorem DtrGoal (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : ∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1 := by
  intro n hn
  rw [han n hn]
  refine ⟨a n ^ 2 + 2 * a n + 2, ?_⟩
  ring
example (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : (∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1) := @DtrGoal a ha1 han
#print axioms DtrGoal
end S2Run_F4585_prefix_2_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4585_prefix_2_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4585_prefix_2_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4585_prefix_2_4_lemma
theorem DtrLemma24 (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : ∀ x : ℤ, (x ^ 2 + 1) * (x ^ 2 + 2 * x + 2) = (x ^ 2 + x + 1) ^ 2 + 1 := by
  intro x
  ring
example (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : (∀ x : ℤ, (x ^ 2 + 1) * (x ^ 2 + 2 * x + 2) = (x ^ 2 + x + 1) ^ 2 + 1) := @DtrLemma24 a ha1 han
#print axioms DtrLemma24
end S2Run_F4585_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4585_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4585_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4585_prefix_2_4_full
theorem DtrGoal (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : ∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1 := by
  intro n hn
  rw [han n hn]
  have h : (a n ^ 2 + 1) * (a n ^ 2 + 2 * a n + 2) = (a n ^ 2 + a n + 1) ^ 2 + 1 := by
    ring
  rw [← h]
  exact dvd_mul_right (a n ^ 2 + 1) (a n ^ 2 + 2 * a n + 2)
example (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : (∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1) := @DtrGoal a ha1 han
#print axioms DtrGoal
end S2Run_F4585_prefix_2_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4585_prefix_2_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4585_prefix_2_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4585_prefix_3_1_lemma
theorem DtrLemma31 (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : ∀ x : ℤ, x ^ 2 + 1 ∣ (x ^ 2 + x + 1) ^ 2 + 1 := by
  intro x
  refine ⟨x ^ 2 + 2 * x + 2, ?_⟩
  ring
example (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : (∀ x : ℤ, x ^ 2 + 1 ∣ (x ^ 2 + x + 1) ^ 2 + 1) := @DtrLemma31 a ha1 han
#print axioms DtrLemma31
end S2Run_F4585_prefix_3_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4585_prefix_3_1_lemma.DtrLemma31".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4585_prefix_3_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4585_prefix_3_1_full
theorem DtrGoal (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : ∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1 := by
  intro n hn
  rw [han n hn]
  refine ⟨a n ^ 2 + 2 * a n + 2, ?_⟩
  ring
example (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : (∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1) := @DtrGoal a ha1 han
#print axioms DtrGoal
end S2Run_F4585_prefix_3_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4585_prefix_3_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4585_prefix_3_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4585_prefix_3_2_full
theorem DtrGoal (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : ∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1 := by
  intro n hn
  rw [han n hn]
  use a n ^ 2 + 2 * a n + 2
  ring
example (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : (∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1) := @DtrGoal a ha1 han
#print axioms DtrGoal
end S2Run_F4585_prefix_3_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4585_prefix_3_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4585_prefix_3_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4585_prefix_3_3_full
theorem DtrGoal (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : ∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1 := by
  intro n hn
  rw [han n hn]
  refine ⟨a n ^ 2 + 2 * a n + 2, ?_⟩
  ring
example (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : (∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1) := @DtrGoal a ha1 han
#print axioms DtrGoal
end S2Run_F4585_prefix_3_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4585_prefix_3_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4585_prefix_3_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4585_prefix_3_4_lemma
theorem DtrLemma34 (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : ∀ x : ℤ, (x ^ 2 + 1) * (x ^ 2 + 2 * x + 2) = (x ^ 2 + x + 1) ^ 2 + 1 := by
  intro x
  ring
example (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : (∀ x : ℤ, (x ^ 2 + 1) * (x ^ 2 + 2 * x + 2) = (x ^ 2 + x + 1) ^ 2 + 1) := @DtrLemma34 a ha1 han
#print axioms DtrLemma34
end S2Run_F4585_prefix_3_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4585_prefix_3_4_lemma.DtrLemma34".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4585_prefix_3_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4585_prefix_3_4_full
theorem DtrGoal (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : ∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1 := by
  intro n hn
  rw [han n hn]
  have h : (a n ^ 2 + 1) * (a n ^ 2 + 2 * a n + 2) = (a n ^ 2 + a n + 1) ^ 2 + 1 := by
    ring
  rw [← h]
  exact dvd_mul_right (a n ^ 2 + 1) (a n ^ 2 + 2 * a n + 2)
example (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : (∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1) := @DtrGoal a ha1 han
#print axioms DtrGoal
end S2Run_F4585_prefix_3_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4585_prefix_3_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4585_prefix_3_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0917_prefix_1_4_lemma
theorem DtrLemma14 (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : ∀ x : ℝ, 0 < x → 0 < x ^ (2 * 1 + 1) := by
  intro x hx
  positivity
example (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : (∀ x : ℝ, 0 < x → 0 < x ^ (2 * 1 + 1)) := @DtrLemma14 a ha n hn
#print axioms DtrLemma14
end S2Run_F0917_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0917_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0917_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0917_prefix_3_4_lemma
theorem DtrLemma34 (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ m n : ℕ, m ≤ n → a ^ n ≤ a ^ m := by
  intro a ha0 ha1 m n hmn
  exact pow_le_pow_of_le_one ha0 ha1 hmn
example (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : (∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ m n : ℕ, m ≤ n → a ^ n ≤ a ^ m) := @DtrLemma34 a ha n hn
#print axioms DtrLemma34
end S2Run_F0917_prefix_3_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0917_prefix_3_4_lemma.DtrLemma34".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0917_prefix_3_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2060_prefix_1_2_lemma
theorem DtrLemma12 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : (1 + a) * (1 + b) * (1 + c) = 8) : Real.sqrt a * Real.sqrt b * Real.sqrt c ≤ 1 := by
  have hsa : 2 * Real.sqrt a ≤ 1 + a := by
    nlinarith [sq_nonneg (Real.sqrt a - 1), Real.sq_sqrt ha.le]
  have hsb : 2 * Real.sqrt b ≤ 1 + b := by
    nlinarith [sq_nonneg (Real.sqrt b - 1), Real.sq_sqrt hb.le]
  have hsc : 2 * Real.sqrt c ≤ 1 + c := by
    nlinarith [sq_nonneg (Real.sqrt c - 1), Real.sq_sqrt hc.le]
  have hab := mul_le_mul hsa hsb (by positivity) (by positivity)
  have habc := mul_le_mul hab hsc (by positivity) (by positivity)
  nlinarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : (1 + a) * (1 + b) * (1 + c) = 8) : (Real.sqrt a * Real.sqrt b * Real.sqrt c ≤ 1) := @DtrLemma12 a b c ha hb hc h
#print axioms DtrLemma12
end S2Run_F2060_prefix_1_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2060_prefix_1_2_lemma.DtrLemma12".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2060_prefix_1_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2060_prefix_1_3_lemma
theorem DtrLemma13 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : (1 + a) * (1 + b) * (1 + c) = 8) : 64 * (a * b * c) ≤ ((1 + a) * (1 + b) * (1 + c)) ^ 2 := by
  have ha4 : 4 * a ≤ (1 + a) ^ 2 := by nlinarith [sq_nonneg (a - 1)]
  have hb4 : 4 * b ≤ (1 + b) ^ 2 := by nlinarith [sq_nonneg (b - 1)]
  have hc4 : 4 * c ≤ (1 + c) ^ 2 := by nlinarith [sq_nonneg (c - 1)]
  calc
    64 * (a * b * c) = (4 * a) * (4 * b) * (4 * c) := by ring
    _ ≤ (1 + a) ^ 2 * (1 + b) ^ 2 * (1 + c) ^ 2 := by
      apply mul_le_mul
      · exact mul_le_mul ha4 hb4 (by positivity) (by positivity)
      · exact hc4
      · positivity
      · positivity
    _ = ((1 + a) * (1 + b) * (1 + c)) ^ 2 := by ring
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : (1 + a) * (1 + b) * (1 + c) = 8) : (64 * (a * b * c) ≤ ((1 + a) * (1 + b) * (1 + c)) ^ 2) := @DtrLemma13 a b c ha hb hc h
#print axioms DtrLemma13
end S2Run_F2060_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2060_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2060_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2060_prefix_1_3_full
theorem DtrGoal (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : (1 + a) * (1 + b) * (1 + c) = 8) : a * b * c ≤ 1 := by
  have ha4 : 4 * a ≤ (1 + a) ^ 2 := by nlinarith [sq_nonneg (a - 1)]
  have hb4 : 4 * b ≤ (1 + b) ^ 2 := by nlinarith [sq_nonneg (b - 1)]
  have hc4 : 4 * c ≤ (1 + c) ^ 2 := by nlinarith [sq_nonneg (c - 1)]
  have hp : 64 * (a * b * c) ≤ ((1 + a) * (1 + b) * (1 + c)) ^ 2 := by
    calc
      64 * (a * b * c) = (4 * a) * (4 * b) * (4 * c) := by ring
      _ ≤ (1 + a) ^ 2 * (1 + b) ^ 2 * (1 + c) ^ 2 := by
        apply mul_le_mul
        · exact mul_le_mul ha4 hb4 (by positivity) (by positivity)
        · exact hc4
        · positivity
        · positivity
      _ = ((1 + a) * (1 + b) * (1 + c)) ^ 2 := by ring
  rw [h] at hp
  norm_num at hp
  linarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : (1 + a) * (1 + b) * (1 + c) = 8) : (a * b * c ≤ 1) := @DtrGoal a b c ha hb hc h
#print axioms DtrGoal
end S2Run_F2060_prefix_1_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2060_prefix_1_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2060_prefix_1_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2060_prefix_2_1_lemma
theorem DtrLemma21 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : (1 + a) * (1 + b) * (1 + c) = 8) : 2 * Real.sqrt a ≤ 1 + a := by
  have hx := Real.mul_self_sqrt (le_of_lt ha)
  nlinarith [sq_nonneg (Real.sqrt a - 1)]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : (1 + a) * (1 + b) * (1 + c) = 8) : (2 * Real.sqrt a ≤ 1 + a) := @DtrLemma21 a b c ha hb hc h
#print axioms DtrLemma21
end S2Run_F2060_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2060_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2060_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2060_prefix_2_2_lemma
theorem DtrLemma22 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : (1 + a) * (1 + b) * (1 + c) = 8) : Real.sqrt a * Real.sqrt b * Real.sqrt c ≤ 1 := by
  have hsa : 2 * Real.sqrt a ≤ 1 + a := by
    nlinarith [sq_nonneg (Real.sqrt a - 1), Real.sq_sqrt ha.le]
  have hsb : 2 * Real.sqrt b ≤ 1 + b := by
    nlinarith [sq_nonneg (Real.sqrt b - 1), Real.sq_sqrt hb.le]
  have hsc : 2 * Real.sqrt c ≤ 1 + c := by
    nlinarith [sq_nonneg (Real.sqrt c - 1), Real.sq_sqrt hc.le]
  have hab := mul_le_mul hsa hsb (by positivity) (by positivity)
  have habc := mul_le_mul hab hsc (by positivity) (by positivity)
  nlinarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : (1 + a) * (1 + b) * (1 + c) = 8) : (Real.sqrt a * Real.sqrt b * Real.sqrt c ≤ 1) := @DtrLemma22 a b c ha hb hc h
#print axioms DtrLemma22
end S2Run_F2060_prefix_2_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2060_prefix_2_2_lemma.DtrLemma22".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2060_prefix_2_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2060_prefix_2_3_lemma
theorem DtrLemma23 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : (1 + a) * (1 + b) * (1 + c) = 8) : 64 * (a * b * c) ≤ ((1 + a) * (1 + b) * (1 + c)) ^ 2 := by
  have ha4 : 4 * a ≤ (1 + a) ^ 2 := by nlinarith [sq_nonneg (a - 1)]
  have hb4 : 4 * b ≤ (1 + b) ^ 2 := by nlinarith [sq_nonneg (b - 1)]
  have hc4 : 4 * c ≤ (1 + c) ^ 2 := by nlinarith [sq_nonneg (c - 1)]
  calc
    64 * (a * b * c) = (4 * a) * (4 * b) * (4 * c) := by ring
    _ ≤ (1 + a) ^ 2 * (1 + b) ^ 2 * (1 + c) ^ 2 := by
      exact mul_le_mul (mul_le_mul ha4 hb4 (by positivity) (by positivity)) hc4
        (by positivity) (by positivity)
    _ = ((1 + a) * (1 + b) * (1 + c)) ^ 2 := by ring
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : (1 + a) * (1 + b) * (1 + c) = 8) : (64 * (a * b * c) ≤ ((1 + a) * (1 + b) * (1 + c)) ^ 2) := @DtrLemma23 a b c ha hb hc h
#print axioms DtrLemma23
end S2Run_F2060_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2060_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2060_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2060_prefix_2_3_full
theorem DtrGoal (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : (1 + a) * (1 + b) * (1 + c) = 8) : a * b * c ≤ 1 := by
  have ha4 : 4 * a ≤ (1 + a) ^ 2 := by nlinarith [sq_nonneg (a - 1)]
  have hb4 : 4 * b ≤ (1 + b) ^ 2 := by nlinarith [sq_nonneg (b - 1)]
  have hc4 : 4 * c ≤ (1 + c) ^ 2 := by nlinarith [sq_nonneg (c - 1)]
  have hp : 64 * (a * b * c) ≤ ((1 + a) * (1 + b) * (1 + c)) ^ 2 := by
    calc
      64 * (a * b * c) = (4 * a) * (4 * b) * (4 * c) := by ring
      _ ≤ (1 + a) ^ 2 * (1 + b) ^ 2 * (1 + c) ^ 2 := by
        exact mul_le_mul (mul_le_mul ha4 hb4 (by positivity) (by positivity)) hc4
          (by positivity) (by positivity)
      _ = ((1 + a) * (1 + b) * (1 + c)) ^ 2 := by ring
  rw [h] at hp
  norm_num at hp
  linarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : (1 + a) * (1 + b) * (1 + c) = 8) : (a * b * c ≤ 1) := @DtrGoal a b c ha hb hc h
#print axioms DtrGoal
end S2Run_F2060_prefix_2_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2060_prefix_2_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2060_prefix_2_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2060_prefix_2_4_lemma
theorem DtrLemma24 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : (1 + a) * (1 + b) * (1 + c) = 8) : 1 < (a * b * c) ^ (1 / 3 : ℝ) → 8 < 1 + 3 * (a * b * c) ^ (1 / 3 : ℝ) + 3 * ((a * b * c) ^ (1 / 3 : ℝ)) ^ 2 + ((a * b * c) ^ (1 / 3 : ℝ)) ^ 3 := by
  intro h
  have hp : 0 < ((a * b * c) ^ (1 / 3 : ℝ) - 1) * (((a * b * c) ^ (1 / 3 : ℝ)) ^ 2 + (a * b * c) ^ (1 / 3 : ℝ) + 1) :=
    mul_pos (sub_pos.mpr h) (by positivity)
  nlinarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : (1 + a) * (1 + b) * (1 + c) = 8) : (1 < (a * b * c) ^ (1 / 3 : ℝ) → 8 < 1 + 3 * (a * b * c) ^ (1 / 3 : ℝ) + 3 * ((a * b * c) ^ (1 / 3 : ℝ)) ^ 2 + ((a * b * c) ^ (1 / 3 : ℝ)) ^ 3) := @DtrLemma24 a b c ha hb hc h
#print axioms DtrLemma24
end S2Run_F2060_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2060_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2060_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2060_prefix_3_1_full
theorem DtrLemma23 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : (1 + a) * (1 + b) * (1 + c) = 8) : 64 * (a * b * c) ≤ ((1 + a) * (1 + b) * (1 + c)) ^ 2 := by
  have ha4 : 4 * a ≤ (1 + a) ^ 2 := by nlinarith [sq_nonneg (a - 1)]
  have hb4 : 4 * b ≤ (1 + b) ^ 2 := by nlinarith [sq_nonneg (b - 1)]
  have hc4 : 4 * c ≤ (1 + c) ^ 2 := by nlinarith [sq_nonneg (c - 1)]
  calc
    64 * (a * b * c) = (4 * a) * (4 * b) * (4 * c) := by ring
    _ ≤ (1 + a) ^ 2 * (1 + b) ^ 2 * (1 + c) ^ 2 := by
      exact mul_le_mul (mul_le_mul ha4 hb4 (by positivity) (by positivity)) hc4
        (by positivity) (by positivity)
    _ = ((1 + a) * (1 + b) * (1 + c)) ^ 2 := by ring
theorem DtrGoal (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : (1 + a) * (1 + b) * (1 + c) = 8) : a * b * c ≤ 1 := by
  nlinarith [(@DtrLemma23 a b c ha hb hc h), h]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : (1 + a) * (1 + b) * (1 + c) = 8) : (a * b * c ≤ 1) := @DtrGoal a b c ha hb hc h
#print axioms DtrGoal
end S2Run_F2060_prefix_3_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2060_prefix_3_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2060_prefix_3_1_full.DtrLemma23".toName]
  logInfo ("S2PASS/F2060_prefix_3_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2060_prefix_3_3_lemma
theorem DtrLemma33 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : (1 + a) * (1 + b) * (1 + c) = 8) : 64 * (a * b * c) ≤ ((1 + a) * (1 + b) * (1 + c)) ^ 2 := by
  have ha4 : 4 * a ≤ (1 + a) ^ 2 := by nlinarith [sq_nonneg (a - 1)]
  have hb4 : 4 * b ≤ (1 + b) ^ 2 := by nlinarith [sq_nonneg (b - 1)]
  have hc4 : 4 * c ≤ (1 + c) ^ 2 := by nlinarith [sq_nonneg (c - 1)]
  calc
    64 * (a * b * c) = (4 * a) * (4 * b) * (4 * c) := by ring
    _ ≤ (1 + a) ^ 2 * (1 + b) ^ 2 * (1 + c) ^ 2 := by
      exact mul_le_mul (mul_le_mul ha4 hb4 (by positivity) (by positivity)) hc4
        (by positivity) (by positivity)
    _ = ((1 + a) * (1 + b) * (1 + c)) ^ 2 := by ring
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : (1 + a) * (1 + b) * (1 + c) = 8) : (64 * (a * b * c) ≤ ((1 + a) * (1 + b) * (1 + c)) ^ 2) := @DtrLemma33 a b c ha hb hc h
#print axioms DtrLemma33
end S2Run_F2060_prefix_3_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2060_prefix_3_3_lemma.DtrLemma33".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2060_prefix_3_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2060_prefix_3_3_full
theorem DtrGoal (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : (1 + a) * (1 + b) * (1 + c) = 8) : a * b * c ≤ 1 := by
  have ha4 : 4 * a ≤ (1 + a) ^ 2 := by nlinarith [sq_nonneg (a - 1)]
  have hb4 : 4 * b ≤ (1 + b) ^ 2 := by nlinarith [sq_nonneg (b - 1)]
  have hc4 : 4 * c ≤ (1 + c) ^ 2 := by nlinarith [sq_nonneg (c - 1)]
  have hp : 64 * (a * b * c) ≤ ((1 + a) * (1 + b) * (1 + c)) ^ 2 := by
    calc
      64 * (a * b * c) = (4 * a) * (4 * b) * (4 * c) := by ring
      _ ≤ (1 + a) ^ 2 * (1 + b) ^ 2 * (1 + c) ^ 2 := by
        exact mul_le_mul (mul_le_mul ha4 hb4 (by positivity) (by positivity)) hc4
          (by positivity) (by positivity)
      _ = ((1 + a) * (1 + b) * (1 + c)) ^ 2 := by ring
  rw [h] at hp
  norm_num at hp
  linarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : (1 + a) * (1 + b) * (1 + c) = 8) : (a * b * c ≤ 1) := @DtrGoal a b c ha hb hc h
#print axioms DtrGoal
end S2Run_F2060_prefix_3_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2060_prefix_3_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2060_prefix_3_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2060_prefix_3_4_full
theorem DtrLemma23 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : (1 + a) * (1 + b) * (1 + c) = 8) : 64 * (a * b * c) ≤ ((1 + a) * (1 + b) * (1 + c)) ^ 2 := by
  have ha4 : 4 * a ≤ (1 + a) ^ 2 := by nlinarith [sq_nonneg (a - 1)]
  have hb4 : 4 * b ≤ (1 + b) ^ 2 := by nlinarith [sq_nonneg (b - 1)]
  have hc4 : 4 * c ≤ (1 + c) ^ 2 := by nlinarith [sq_nonneg (c - 1)]
  calc
    64 * (a * b * c) = (4 * a) * (4 * b) * (4 * c) := by ring
    _ ≤ (1 + a) ^ 2 * (1 + b) ^ 2 * (1 + c) ^ 2 := by
      exact mul_le_mul (mul_le_mul ha4 hb4 (by positivity) (by positivity)) hc4
        (by positivity) (by positivity)
    _ = ((1 + a) * (1 + b) * (1 + c)) ^ 2 := by ring
theorem DtrGoal (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : (1 + a) * (1 + b) * (1 + c) = 8) : a * b * c ≤ 1 := by
  have H := (@DtrLemma23 a b c ha hb hc h)
  rw [h] at H
  norm_num at H
  linarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : (1 + a) * (1 + b) * (1 + c) = 8) : (a * b * c ≤ 1) := @DtrGoal a b c ha hb hc h
#print axioms DtrGoal
end S2Run_F2060_prefix_3_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2060_prefix_3_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2060_prefix_3_4_full.DtrLemma23".toName]
  logInfo ("S2PASS/F2060_prefix_3_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_prefix_1_3_lemma
theorem DtrLemma13 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  have h1 : 0 < 1 + x := by positivity
  have h2 : 0 < 1 + y := by positivity
  field_simp
  nlinarith [mul_nonneg (mul_nonneg hx hy) (by linarith : 0 ≤ 2 + x + y)]
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y)) := @DtrLemma13 a b c
#print axioms DtrLemma13
end S2Run_F4577_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_prefix_2_2_lemma
theorem DtrLemma22 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y))]
  field_simp
  nlinarith [mul_nonneg hx hy]
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y)) := @DtrLemma22 a b c
#print axioms DtrLemma22
end S2Run_F4577_prefix_2_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_prefix_2_2_lemma.DtrLemma22".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_prefix_2_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4577_prefix_2_4_lemma
theorem DtrLemma24 (a b c : ℝ) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
  intro x y hx hy
  have hp : 0 < (1 + x) * (1 + y) := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 1 + (x + y)),
    div_add_div _ _ (by positivity : (1 : ℝ) + x ≠ 0) (by positivity : (1 : ℝ) + y ≠ 0),
    div_mul_eq_mul_div]
  apply (le_div_iff₀ hp).2
  nlinarith [mul_nonneg hx hy]
example (a b c : ℝ) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y)) := @DtrLemma24 a b c
#print axioms DtrLemma24
end S2Run_F4577_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4577_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4577_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0129_prefix_2_1_lemma
theorem DtrLemma21 (n : ℕ) (hn : 0 < n) : n = 1 → ∃ k, ∀ i ∈ Finset.range n, ∃ m, 1 < m ∧ m ^ 2 ∣ (k + i) := by
  intro h
  subst n
  refine ⟨4, ?_⟩
  intro i hi
  have hi0 : i = 0 := by simpa using hi
  subst i
  exact ⟨2, by decide, by decide⟩
example (n : ℕ) (hn : 0 < n) : (n = 1 → ∃ k, ∀ i ∈ Finset.range n, ∃ m, 1 < m ∧ m ^ 2 ∣ (k + i)) := @DtrLemma21 n hn
#print axioms DtrLemma21
end S2Run_F0129_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0129_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0129_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_prefix_1_2_lemma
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
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma12 x y h₀ h₁
#print axioms DtrLemma12
end S2Run_F1335_prefix_1_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_prefix_1_2_lemma.DtrLemma12".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_prefix_1_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_prefix_2_1_lemma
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
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma21 x y h₀ h₁
#print axioms DtrLemma21
end S2Run_F1335_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_prefix_2_4_lemma
theorem DtrLemma24 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.tan x * Real.tan y = 4 / 5 := by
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
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.tan x * Real.tan y = 4 / 5) := @DtrLemma24 x y h₀ h₁
#print axioms DtrLemma24
end S2Run_F1335_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1335_prefix_3_1_lemma
theorem DtrLemma31 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Real.cos x ≠ 0 ∧ Real.cos y ≠ 0 := by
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
  constructor
  · intro hc
    rw [Real.cos_eq_zero_iff] at hc
    obtain ⟨k, hk⟩ := hc
    apply hx
    rw [Real.tan_eq_zero_iff]
    refine ⟨2 * k + 1, ?_⟩
    rw [hk]
    push_cast
    ring
  · intro hc
    rw [Real.cos_eq_zero_iff] at hc
    obtain ⟨k, hk⟩ := hc
    apply hy
    rw [Real.tan_eq_zero_iff]
    refine ⟨2 * k + 1, ?_⟩
    rw [hk]
    push_cast
    ring
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : (Real.cos x ≠ 0 ∧ Real.cos y ≠ 0) := @DtrLemma31 x y h₀ h₁
#print axioms DtrLemma31
end S2Run_F1335_prefix_3_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1335_prefix_3_1_lemma.DtrLemma31".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1335_prefix_3_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0694_prefix_2_3_lemma
theorem DtrLemma23 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : ∀ x y : ℝ, 0 < x → 0 < y → 0 ≤ (x - y) * (Real.log x - Real.log y) := by
  intro x y hx hy
  rcases le_total x y with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (sub_nonpos.mpr (Real.log_le_log hx h))
  · exact mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr (Real.log_le_log hy h))
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : (∀ x y : ℝ, 0 < x → 0 < y → 0 ≤ (x - y) * (Real.log x - Real.log y)) := @DtrLemma23 a b c ha hb hc
#print axioms DtrLemma23
end S2Run_F0694_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0694_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0694_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0694_prefix_3_3_full
theorem DtrGoal (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a^(2*a) * b^(2*b) * c^(2*c) ≥ a^(b + c) * b^(c + a) * c^(a + b) := by
  have hlog : ∀ x y : ℝ, 0 < x → 0 < y → 0 ≤ (x - y) * (Real.log x - Real.log y) := by
    intro x y hx hy
    rcases le_total x y with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (Real.log_le_log hx h))
    · exact mul_nonneg (sub_nonneg.mpr h)
        (sub_nonneg.mpr (Real.log_le_log hy h))
  have hE := add_nonneg (add_nonneg (hlog a b ha hb) (hlog a c ha hc)) (hlog b c hb hc)
  simp only [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, Real.rpow_def_of_pos hc]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  ring_nf at hE ⊢
  linarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : (a^(2*a) * b^(2*b) * c^(2*c) ≥ a^(b + c) * b^(c + a) * c^(a + b)) := @DtrGoal a b c ha hb hc
#print axioms DtrGoal
end S2Run_F0694_prefix_3_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0694_prefix_3_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0694_prefix_3_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0694_prefix_3_4_lemma
theorem DtrLemma34 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → (b + c) * Real.log a + (c + a) * Real.log b + (a + b) * Real.log c ≤ (2 * a) * Real.log a + (2 * b) * Real.log b + (2 * c) * Real.log c := by
  intro a b c ha hb hc
  have hab : 0 ≤ (a - b) * (Real.log a - Real.log b) := by
    rcases le_total a b with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (Real.log_le_log ha h))
    · exact mul_nonneg (sub_nonneg.mpr h)
        (sub_nonneg.mpr (Real.log_le_log hb h))
  have hac : 0 ≤ (a - c) * (Real.log a - Real.log c) := by
    rcases le_total a c with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (Real.log_le_log ha h))
    · exact mul_nonneg (sub_nonneg.mpr h)
        (sub_nonneg.mpr (Real.log_le_log hc h))
  have hbc : 0 ≤ (b - c) * (Real.log b - Real.log c) := by
    rcases le_total b c with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (Real.log_le_log hb h))
    · exact mul_nonneg (sub_nonneg.mpr h)
        (sub_nonneg.mpr (Real.log_le_log hc h))
  nlinarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → (b + c) * Real.log a + (c + a) * Real.log b + (a + b) * Real.log c ≤ (2 * a) * Real.log a + (2 * b) * Real.log b + (2 * c) * Real.log c) := @DtrLemma34 a b c ha hb hc
#print axioms DtrLemma34
end S2Run_F0694_prefix_3_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0694_prefix_3_4_lemma.DtrLemma34".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0694_prefix_3_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_prefix_1_2_lemma
theorem DtrLemma12  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma12 
#print axioms DtrLemma12
end S2Run_M073_prefix_1_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_prefix_1_2_lemma.DtrLemma12".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_prefix_1_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_prefix_1_3_lemma
theorem DtrLemma13  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  have h := sq_nonneg ((x + y) ^ 2 - (x - y) ^ 2)
  have hs := add_nonneg (sq_nonneg (x + y)) (sq_nonneg (x - y))
  nlinarith
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma13 
#print axioms DtrLemma13
end S2Run_M073_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_prefix_2_2_lemma
theorem DtrLemma22  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma22 
#print axioms DtrLemma22
end S2Run_M073_prefix_2_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_prefix_2_2_lemma.DtrLemma22".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_prefix_2_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_prefix_2_3_lemma
theorem DtrLemma23  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  have h := sq_nonneg ((x + y) ^ 2 - (x - y) ^ 2)
  have hs := add_nonneg (sq_nonneg (x + y)) (sq_nonneg (x - y))
  nlinarith
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma23 
#print axioms DtrLemma23
end S2Run_M073_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_prefix_2_4_lemma
theorem DtrLemma24  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  by_cases h : 0 ≤ x * y
  · nlinarith [sq_nonneg (x - y), sq_nonneg (x * y - 1)]
  · nlinarith [sq_nonneg (x * y), sq_nonneg (x * y - 1)]
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma24 
#print axioms DtrLemma24
end S2Run_M073_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M073_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M073_prefix_3_2_lemma
theorem DtrLemma12  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  intro x y
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
theorem DtrLemma32  : ∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2 := by
  exact (@DtrLemma12)
example  : (∀ x y : ℝ, 1 ≤ (x * y - 1) ^ 2 + (x + y) ^ 2) := @DtrLemma32 
#print axioms DtrLemma32
end S2Run_M073_prefix_3_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M073_prefix_3_2_lemma.DtrLemma32".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M073_prefix_3_2_lemma.DtrLemma12".toName]
  logInfo ("S2PASS/M073_prefix_3_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2473_prefix_2_1_lemma
theorem DtrLemma21 (m n : ℤ) (hmnpos : m > 0 ∧ n > 0) (hdiv : 5 * m + n ∣ 5 * n + m) : ∀ k m n : ℤ, 5 * n + m = k * (5 * m + n) → (5 * k - 1) * m = (5 - k) * n := by
  intro k m n h
  nlinarith
example (m n : ℤ) (hmnpos : m > 0 ∧ n > 0) (hdiv : 5 * m + n ∣ 5 * n + m) : (∀ k m n : ℤ, 5 * n + m = k * (5 * m + n) → (5 * k - 1) * m = (5 - k) * n) := @DtrLemma21 m n hmnpos hdiv
#print axioms DtrLemma21
end S2Run_F2473_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2473_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2473_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2473_prefix_2_2_lemma
theorem DtrLemma22 (m n : ℤ) (hmnpos : m > 0 ∧ n > 0) (hdiv : 5 * m + n ∣ 5 * n + m) : ∀ m n k : ℤ, 5 * n + m = k * (5 * m + n) → 0 < m → 0 < n → 1 ≤ k ∧ k ≤ 4 := by
  intro m n k h hm hn
  have hk : 0 < k := by nlinarith
  constructor
  · omega
  · by_contra hk'
    have : 5 ≤ k := by omega
    nlinarith
example (m n : ℤ) (hmnpos : m > 0 ∧ n > 0) (hdiv : 5 * m + n ∣ 5 * n + m) : (∀ m n k : ℤ, 5 * n + m = k * (5 * m + n) → 0 < m → 0 < n → 1 ≤ k ∧ k ≤ 4) := @DtrLemma22 m n hmnpos hdiv
#print axioms DtrLemma22
end S2Run_F2473_prefix_2_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2473_prefix_2_2_lemma.DtrLemma22".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2473_prefix_2_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2473_prefix_2_2_full
theorem DtrGoal (m n : ℤ) (hmnpos : m > 0 ∧ n > 0) (hdiv : 5 * m + n ∣ 5 * n + m) : m ∣ n := by
  rcases hdiv with ⟨k, hk⟩
  have hpos : 0 < k := by nlinarith [hmnpos.1, hmnpos.2]
  have hle : k ≤ 4 := by
    by_contra h
    have : 5 ≤ k := by omega
    nlinarith [hmnpos.1, hmnpos.2]
  interval_cases k
  · exact ⟨1, by nlinarith⟩
  · exact ⟨3, by nlinarith⟩
  · exact ⟨7, by nlinarith⟩
  · exact ⟨19, by nlinarith⟩
example (m n : ℤ) (hmnpos : m > 0 ∧ n > 0) (hdiv : 5 * m + n ∣ 5 * n + m) : (m ∣ n) := @DtrGoal m n hmnpos hdiv
#print axioms DtrGoal
end S2Run_F2473_prefix_2_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2473_prefix_2_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2473_prefix_2_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2473_prefix_2_3_lemma
theorem DtrLemma23 (m n : ℤ) (hmnpos : m > 0 ∧ n > 0) (hdiv : 5 * m + n ∣ 5 * n + m) : m > 0 ∧ n > 0 → 5 * m + n ∣ 5 * n + m → m ∣ n := by
  rintro ⟨hm, hn⟩ hdiv
  obtain ⟨k, hk⟩ := hdiv
  have hd : 0 ≤ 5 * m + n := by linarith
  have hkpos : 0 < k := by
    by_contra h
    have hk0 : k ≤ 0 := le_of_not_gt h
    have hp := mul_nonpos_of_nonpos_of_nonneg hk0 hd
    nlinarith
  have hk5 : k ≤ 5 := by
    by_contra h
    have h6 : 6 ≤ k := by omega
    have hp := mul_le_mul_of_nonneg_right h6 hd
    nlinarith
  interval_cases k <;> norm_num at hk <;>
    first
    | (use 1; nlinarith)
    | (use 3; nlinarith)
    | (use 7; nlinarith)
    | (use 19; nlinarith)
    | (use 6; nlinarith)
example (m n : ℤ) (hmnpos : m > 0 ∧ n > 0) (hdiv : 5 * m + n ∣ 5 * n + m) : (m > 0 ∧ n > 0 → 5 * m + n ∣ 5 * n + m → m ∣ n) := @DtrLemma23 m n hmnpos hdiv
#print axioms DtrLemma23
end S2Run_F2473_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2473_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2473_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2473_prefix_2_3_full
theorem DtrGoal (m n : ℤ) (hmnpos : m > 0 ∧ n > 0) (hdiv : 5 * m + n ∣ 5 * n + m) : m ∣ n := by
  obtain ⟨hm, hn⟩ := hmnpos
  obtain ⟨k, hk⟩ := hdiv
  have hd : 0 ≤ 5 * m + n := by linarith
  have hkpos : 0 < k := by
    by_contra h
    have hk0 : k ≤ 0 := le_of_not_gt h
    have hp := mul_nonpos_of_nonpos_of_nonneg hk0 hd
    nlinarith
  have hk5 : k ≤ 5 := by
    by_contra h
    have h6 : 6 ≤ k := by omega
    have hp := mul_le_mul_of_nonneg_right h6 hd
    nlinarith
  interval_cases k <;> norm_num at hk <;>
    first
    | (use 1; nlinarith)
    | (use 3; nlinarith)
    | (use 7; nlinarith)
    | (use 19; nlinarith)
    | (use 6; nlinarith)
example (m n : ℤ) (hmnpos : m > 0 ∧ n > 0) (hdiv : 5 * m + n ∣ 5 * n + m) : (m ∣ n) := @DtrGoal m n hmnpos hdiv
#print axioms DtrGoal
end S2Run_F2473_prefix_2_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2473_prefix_2_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2473_prefix_2_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2473_prefix_3_2_full
theorem DtrGoal (m n : ℤ) (hmnpos : m > 0 ∧ n > 0) (hdiv : 5 * m + n ∣ 5 * n + m) : m ∣ n := by
  rcases hdiv with ⟨k, hk⟩
  have hpos : 0 < k := by nlinarith [hmnpos.1, hmnpos.2]
  have hle : k ≤ 4 := by
    by_contra h
    have : 5 ≤ k := by omega
    nlinarith [hmnpos.1, hmnpos.2]
  interval_cases k
  · exact ⟨1, by nlinarith⟩
  · exact ⟨3, by nlinarith⟩
  · exact ⟨7, by nlinarith⟩
  · exact ⟨19, by nlinarith⟩
example (m n : ℤ) (hmnpos : m > 0 ∧ n > 0) (hdiv : 5 * m + n ∣ 5 * n + m) : (m ∣ n) := @DtrGoal m n hmnpos hdiv
#print axioms DtrGoal
end S2Run_F2473_prefix_3_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2473_prefix_3_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2473_prefix_3_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2473_prefix_3_3_lemma
theorem DtrLemma33 (m n : ℤ) (hmnpos : m > 0 ∧ n > 0) (hdiv : 5 * m + n ∣ 5 * n + m) : ∀ m n k : ℤ, 5 * n + m = k * (5 * m + n) → k = 2 → n = 3 * m := by
  intro m n k hk h2
  rw [h2] at hk
  nlinarith
example (m n : ℤ) (hmnpos : m > 0 ∧ n > 0) (hdiv : 5 * m + n ∣ 5 * n + m) : (∀ m n k : ℤ, 5 * n + m = k * (5 * m + n) → k = 2 → n = 3 * m) := @DtrLemma33 m n hmnpos hdiv
#print axioms DtrLemma33
end S2Run_F2473_prefix_3_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2473_prefix_3_3_lemma.DtrLemma33".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2473_prefix_3_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_prefix_1_2_lemma
theorem DtrLemma12 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : 4 ≤ a + b + c + d := by
  omega
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (4 ≤ a + b + c + d) := @DtrLemma12 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma12
end S2Run_F0141_prefix_1_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_prefix_1_2_lemma.DtrLemma12".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_prefix_1_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_prefix_3_1_lemma
theorem DtrLemma31 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < g + z ∧ 1 < x + y := by
  intro x y z g hx hy hz hg
  constructor <;> omega
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < g + z ∧ 1 < x + y) := @DtrLemma31 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma31
end S2Run_F0141_prefix_3_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_prefix_3_1_lemma.DtrLemma31".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_prefix_3_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4472_prefix_1_1_lemma
theorem DtrLemma11 (x y : ℝ) : 8 * (x ^ 2 - x * y + y ^ 2) ^ 2 - (x + y) ^ 2 * (x ^ 2 + y ^ 2) = (x - y) ^ 2 * (7 * x ^ 2 - 4 * x * y + 7 * y ^ 2) := by
  ring
example (x y : ℝ) : (8 * (x ^ 2 - x * y + y ^ 2) ^ 2 - (x + y) ^ 2 * (x ^ 2 + y ^ 2) = (x - y) ^ 2 * (7 * x ^ 2 - 4 * x * y + 7 * y ^ 2)) := @DtrLemma11 x y
#print axioms DtrLemma11
end S2Run_F4472_prefix_1_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4472_prefix_1_1_lemma.DtrLemma11".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4472_prefix_1_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4472_prefix_1_2_lemma
theorem DtrLemma12 (x y : ℝ) : (x - y) ^ 2 * (7 * (x ^ 2 + y ^ 2) - 4 * x * y) ≥ 0 := by
  have h₁ : 0 ≤ 7 * (x ^ 2 + y ^ 2) - 4 * x * y := by
    nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x - y)]
  exact mul_nonneg (sq_nonneg (x - y)) h₁
example (x y : ℝ) : ((x - y) ^ 2 * (7 * (x ^ 2 + y ^ 2) - 4 * x * y) ≥ 0) := @DtrLemma12 x y
#print axioms DtrLemma12
end S2Run_F4472_prefix_1_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4472_prefix_1_2_lemma.DtrLemma12".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4472_prefix_1_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4472_prefix_1_4_lemma
theorem DtrLemma14 (x y : ℝ) : 0 ≤ 8 * (x ^ 2 - x * y + y ^ 2) ^ 2 - (x + y) ^ 2 * (x ^ 2 + y ^ 2) := by
  have h : 0 ≤ 7 * x ^ 2 - 4 * x * y + 7 * y ^ 2 := by
    nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x - y)]
  have he : 8 * (x ^ 2 - x * y + y ^ 2) ^ 2 - (x + y) ^ 2 * (x ^ 2 + y ^ 2) =
      (x - y) ^ 2 * (7 * x ^ 2 - 4 * x * y + 7 * y ^ 2) := by ring
  rw [he]
  exact mul_nonneg (sq_nonneg (x - y)) h
example (x y : ℝ) : (0 ≤ 8 * (x ^ 2 - x * y + y ^ 2) ^ 2 - (x + y) ^ 2 * (x ^ 2 + y ^ 2)) := @DtrLemma14 x y
#print axioms DtrLemma14
end S2Run_F4472_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4472_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4472_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4472_prefix_2_2_lemma
theorem DtrLemma22 (x y : ℝ) : (x - y) ^ 2 * (7 * (x ^ 2 + y ^ 2) - 4 * x * y) ≥ 0 := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x ^ 2 + y ^ 2 - 2 * x * y)]
example (x y : ℝ) : ((x - y) ^ 2 * (7 * (x ^ 2 + y ^ 2) - 4 * x * y) ≥ 0) := @DtrLemma22 x y
#print axioms DtrLemma22
end S2Run_F4472_prefix_2_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4472_prefix_2_2_lemma.DtrLemma22".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4472_prefix_2_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4472_prefix_2_4_lemma
theorem DtrLemma24 (x y : ℝ) : 0 ≤ 8 * (x ^ 2 - x * y + y ^ 2) ^ 2 - (x + y) ^ 2 * (x ^ 2 + y ^ 2) := by
  have h := sq_nonneg (x - y)
  have hq : 0 ≤ 7 * x ^ 2 - 4 * x * y + 7 * y ^ 2 := by
    nlinarith [sq_nonneg x, sq_nonneg y]
  nlinarith [mul_nonneg h hq]
example (x y : ℝ) : (0 ≤ 8 * (x ^ 2 - x * y + y ^ 2) ^ 2 - (x + y) ^ 2 * (x ^ 2 + y ^ 2)) := @DtrLemma24 x y
#print axioms DtrLemma24
end S2Run_F4472_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4472_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4472_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4472_prefix_3_2_full
theorem DtrLemma24 (x y : ℝ) : 0 ≤ 8 * (x ^ 2 - x * y + y ^ 2) ^ 2 - (x + y) ^ 2 * (x ^ 2 + y ^ 2) := by
  have h := sq_nonneg (x - y)
  have hq : 0 ≤ 7 * x ^ 2 - 4 * x * y + 7 * y ^ 2 := by
    nlinarith [sq_nonneg x, sq_nonneg y]
  nlinarith [mul_nonneg h hq]
theorem DtrGoal (x y : ℝ) : (x + y) / (x ^ 2 - x * y + y ^ 2) ≤ 2 * √2 / √(x ^ 2 + y ^ 2) := by
  have hD : 0 ≤ x ^ 2 - x * y + y ^ 2 := by
    nlinarith [sq_nonneg (x - y)]
  have hS : 0 ≤ x ^ 2 + y ^ 2 := by
    nlinarith [sq_nonneg x, sq_nonneg y]
  by_cases hz : x ^ 2 + y ^ 2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg x]
    have hy : y = 0 := by nlinarith [sq_nonneg y]
    simp [hx, hy]
  · have hSp : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne hS (Ne.symm hz)
    have hDp : 0 < x ^ 2 - x * y + y ^ 2 := by
      nlinarith [sq_nonneg (x - y)]
    have hsqrtS : 0 ≤ √(x ^ 2 + y ^ 2) := Real.sqrt_nonneg _
    have hsqrtSp : 0 < √(x ^ 2 + y ^ 2) := Real.sqrt_pos.2 hSp
    have hsqS : (√(x ^ 2 + y ^ 2)) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hS
    have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [div_le_div_iff₀ hDp hsqrtSp]
    by_cases hxy : 0 ≤ x + y
    · have hleft : 0 ≤ (x + y) * √(x ^ 2 + y ^ 2) := mul_nonneg hxy hsqrtS
      have hright : 0 ≤ 2 * √2 * (x ^ 2 - x * y + y ^ 2) := by positivity
      nlinarith [(@DtrLemma24 x y), hsqS, h2,
        sq_nonneg ((x + y) * √(x ^ 2 + y ^ 2) - 2 * √2 * (x ^ 2 - x * y + y ^ 2))]
    · have hleft : (x + y) * √(x ^ 2 + y ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge hxy)) hsqrtS
      have hright : 0 ≤ 2 * √2 * (x ^ 2 - x * y + y ^ 2) := by positivity
      exact hleft.trans hright
example (x y : ℝ) : ((x + y) / (x ^ 2 - x * y + y ^ 2) ≤ 2 * √2 / √(x ^ 2 + y ^ 2)) := @DtrGoal x y
#print axioms DtrGoal
end S2Run_F4472_prefix_3_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4472_prefix_3_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F4472_prefix_3_2_full.DtrLemma24".toName]
  logInfo ("S2PASS/F4472_prefix_3_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4472_prefix_3_3_lemma
theorem DtrLemma33 (x y : ℝ) : 0 < x ^ 2 + y ^ 2 → 0 < x ^ 2 - x * y + y ^ 2 := by
  intro h
  nlinarith [sq_nonneg (x - y)]
example (x y : ℝ) : (0 < x ^ 2 + y ^ 2 → 0 < x ^ 2 - x * y + y ^ 2) := @DtrLemma33 x y
#print axioms DtrLemma33
end S2Run_F4472_prefix_3_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4472_prefix_3_3_lemma.DtrLemma33".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4472_prefix_3_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4472_prefix_3_4_lemma
theorem DtrLemma34 (x y : ℝ) : 0 ≤ 8 * (x ^ 2 - x * y + y ^ 2) ^ 2 - (x + y) ^ 2 * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]
example (x y : ℝ) : (0 ≤ 8 * (x ^ 2 - x * y + y ^ 2) ^ 2 - (x + y) ^ 2 * (x ^ 2 + y ^ 2)) := @DtrLemma34 x y
#print axioms DtrLemma34
end S2Run_F4472_prefix_3_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4472_prefix_3_4_lemma.DtrLemma34".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4472_prefix_3_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M041_prefix_1_1_lemma
theorem DtrLemma11 (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : (x - r) * (x + r - p - q) = 0 := by
  linear_combination h₀
example (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : ((x - r) * (x + r - p - q) = 0) := @DtrLemma11 p q r x h₀ h₁
#print axioms DtrLemma11
end S2Run_M041_prefix_1_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M041_prefix_1_1_lemma.DtrLemma11".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M041_prefix_1_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M041_prefix_1_2_lemma
theorem DtrLemma12 (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : (x - r) * (x + r - p - q) = 0 := by
  linear_combination h₀
example (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : ((x - r) * (x + r - p - q) = 0) := @DtrLemma12 p q r x h₀ h₁
#print axioms DtrLemma12
end S2Run_M041_prefix_1_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M041_prefix_1_2_lemma.DtrLemma12".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M041_prefix_1_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M041_prefix_1_2_full
theorem DtrGoal (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : x = (p + q - r) := by
  have h : (x - r) * (x + r - p - q) = 0 := by
    linear_combination h₀
  have h' := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h₁)
  linear_combination h'
example (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : (x = (p + q - r)) := @DtrGoal p q r x h₀ h₁
#print axioms DtrGoal
end S2Run_M041_prefix_1_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M041_prefix_1_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M041_prefix_1_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M041_prefix_1_3_lemma
theorem DtrLemma13 (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : (x - r) * (x + r - p - q) = 0 := by
  have h : (x - p) * (x - q) - (r - p) * (r - q) = 0 := sub_eq_zero.mpr h₀
  calc
    (x - r) * (x + r - p - q) = (x - p) * (x - q) - (r - p) * (r - q) := by ring
    _ = 0 := h
example (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : ((x - r) * (x + r - p - q) = 0) := @DtrLemma13 p q r x h₀ h₁
#print axioms DtrLemma13
end S2Run_M041_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M041_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M041_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M041_prefix_1_4_lemma
theorem DtrLemma14 (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : (x - r) * (x + r - p - q) = 0 := by
  linear_combination h₀
example (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : ((x - r) * (x + r - p - q) = 0) := @DtrLemma14 p q r x h₀ h₁
#print axioms DtrLemma14
end S2Run_M041_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M041_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M041_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M041_prefix_2_1_lemma
theorem DtrLemma21 (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : x + r - p - q = 0 := by
  have h : (x - r) * (x + r - p - q) = 0 := by
    linear_combination h₀
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h₁)
example (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : (x + r - p - q = 0) := @DtrLemma21 p q r x h₀ h₁
#print axioms DtrLemma21
end S2Run_M041_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M041_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M041_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M041_prefix_2_1_full
theorem DtrGoal (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : x = (p + q - r) := by
  have h : (x - r) * (x + r - p - q) = 0 := by
    linear_combination h₀
  have hz : x + r - p - q = 0 :=
    (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h₁)
  linear_combination hz
example (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : (x = (p + q - r)) := @DtrGoal p q r x h₀ h₁
#print axioms DtrGoal
end S2Run_M041_prefix_2_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M041_prefix_2_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M041_prefix_2_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M041_prefix_2_2_lemma
theorem DtrLemma22 (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : (x - r) * (x + r - p - q) = 0 := by
  linear_combination h₀
example (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : ((x - r) * (x + r - p - q) = 0) := @DtrLemma22 p q r x h₀ h₁
#print axioms DtrLemma22
end S2Run_M041_prefix_2_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M041_prefix_2_2_lemma.DtrLemma22".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M041_prefix_2_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M041_prefix_2_2_full
theorem DtrGoal (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : x = (p + q - r) := by
  have h : (x - r) * (x + r - p - q) = 0 := by
    linear_combination h₀
  have h' := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h₁)
  linear_combination h'
example (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : (x = (p + q - r)) := @DtrGoal p q r x h₀ h₁
#print axioms DtrGoal
end S2Run_M041_prefix_2_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M041_prefix_2_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M041_prefix_2_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M041_prefix_2_3_lemma
theorem DtrLemma23 (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : (x - r) * (x + r - p - q) = 0 := by
  calc
    (x - r) * (x + r - p - q) = (x - p) * (x - q) - (r - p) * (r - q) := by ring
    _ = 0 := sub_eq_zero.mpr h₀
example (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : ((x - r) * (x + r - p - q) = 0) := @DtrLemma23 p q r x h₀ h₁
#print axioms DtrLemma23
end S2Run_M041_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M041_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M041_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M041_prefix_2_3_full
theorem DtrGoal (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : x = (p + q - r) := by
  have h : (x - r) * (x + r - p - q) = 0 := by
    calc
      (x - r) * (x + r - p - q) = (x - p) * (x - q) - (r - p) * (r - q) := by ring
      _ = 0 := sub_eq_zero.mpr h₀
  rcases mul_eq_zero.mp h with hx | hsum
  · exact False.elim (h₁ (sub_eq_zero.mp hx))
  · linear_combination hsum
example (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : (x = (p + q - r)) := @DtrGoal p q r x h₀ h₁
#print axioms DtrGoal
end S2Run_M041_prefix_2_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M041_prefix_2_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M041_prefix_2_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M041_prefix_2_4_lemma
theorem DtrLemma24 (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : (x - r) * (x + r - p - q) = 0 := by
  linear_combination h₀
example (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : ((x - r) * (x + r - p - q) = 0) := @DtrLemma24 p q r x h₀ h₁
#print axioms DtrLemma24
end S2Run_M041_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M041_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M041_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M041_prefix_3_1_lemma
theorem DtrLemma31 (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : x + r = p + q := by
  have h : (x - r) * (x + r - p - q) = 0 := by
    linear_combination h₀
  have hz : x + r - p - q = 0 :=
    (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h₁)
  linear_combination hz
example (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : (x + r = p + q) := @DtrLemma31 p q r x h₀ h₁
#print axioms DtrLemma31
end S2Run_M041_prefix_3_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M041_prefix_3_1_lemma.DtrLemma31".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M041_prefix_3_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M041_prefix_3_1_full
theorem DtrGoal (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : x = (p + q - r) := by
  have h : (x - r) * (x + r - p - q) = 0 := by
    linear_combination h₀
  have hz : x + r - p - q = 0 :=
    (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h₁)
  linear_combination hz
example (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : (x = (p + q - r)) := @DtrGoal p q r x h₀ h₁
#print axioms DtrGoal
end S2Run_M041_prefix_3_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M041_prefix_3_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M041_prefix_3_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M041_prefix_3_2_lemma
theorem DtrLemma32 (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : x + r - p - q = 0 := by
  have h : (x - r) * (x + r - p - q) = 0 := by
    linear_combination h₀
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h₁)
example (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : (x + r - p - q = 0) := @DtrLemma32 p q r x h₀ h₁
#print axioms DtrLemma32
end S2Run_M041_prefix_3_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M041_prefix_3_2_lemma.DtrLemma32".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M041_prefix_3_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M041_prefix_3_2_full
theorem DtrGoal (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : x = (p + q - r) := by
  have h : (x - r) * (x + r - p - q) = 0 := by
    linear_combination h₀
  have h' := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h₁)
  linear_combination h'
example (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : (x = (p + q - r)) := @DtrGoal p q r x h₀ h₁
#print axioms DtrGoal
end S2Run_M041_prefix_3_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M041_prefix_3_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M041_prefix_3_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M041_prefix_3_3_lemma
theorem DtrLemma33 (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : x + r - p - q = 0 := by
  have h : (x - r) * (x + r - p - q) = 0 := by
    calc
      (x - r) * (x + r - p - q) = (x - p) * (x - q) - (r - p) * (r - q) := by ring
      _ = 0 := sub_eq_zero.mpr h₀
  rcases mul_eq_zero.mp h with hx | hsum
  · exact False.elim (h₁ (sub_eq_zero.mp hx))
  · exact hsum
example (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : (x + r - p - q = 0) := @DtrLemma33 p q r x h₀ h₁
#print axioms DtrLemma33
end S2Run_M041_prefix_3_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M041_prefix_3_3_lemma.DtrLemma33".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M041_prefix_3_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M041_prefix_3_3_full
theorem DtrGoal (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : x = (p + q - r) := by
  have h : (x - r) * (x + r - p - q) = 0 := by
    calc
      (x - r) * (x + r - p - q) = (x - p) * (x - q) - (r - p) * (r - q) := by ring
      _ = 0 := sub_eq_zero.mpr h₀
  rcases mul_eq_zero.mp h with hx | hsum
  · exact False.elim (h₁ (sub_eq_zero.mp hx))
  · linear_combination hsum
example (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : (x = (p + q - r)) := @DtrGoal p q r x h₀ h₁
#print axioms DtrGoal
end S2Run_M041_prefix_3_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M041_prefix_3_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M041_prefix_3_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M041_prefix_3_4_lemma
theorem DtrLemma34 (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : x + r - p - q = 0 := by
  have h2 : (x - r) * (x + r - p - q) = 0 := by
    linear_combination h₀
  rcases mul_eq_zero.mp h2 with h | h
  · exact (h₁ (sub_eq_zero.mp h)).elim
  · exact h
example (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : (x + r - p - q = 0) := @DtrLemma34 p q r x h₀ h₁
#print axioms DtrLemma34
end S2Run_M041_prefix_3_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M041_prefix_3_4_lemma.DtrLemma34".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M041_prefix_3_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M041_prefix_3_4_full
theorem DtrGoal (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : x = (p + q - r) := by
  have h2 : (x - r) * (x + r - p - q) = 0 := by
    linear_combination h₀
  rcases mul_eq_zero.mp h2 with h | h
  · exact (h₁ (sub_eq_zero.mp h)).elim
  · linear_combination h
example (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : (x = (p + q - r)) := @DtrGoal p q r x h₀ h₁
#print axioms DtrGoal
end S2Run_M041_prefix_3_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M041_prefix_3_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M041_prefix_3_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3822_prefix_1_1_lemma
theorem DtrLemma11 (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : a*b*(-(a+b))*(3+5*(a*b+b*(-(a+b))+(-(a+b))*a))=0 := by
  have hc' : c = -(a+b) := by linarith
  subst c
  nlinarith [h2]
example (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : (a*b*(-(a+b))*(3+5*(a*b+b*(-(a+b))+(-(a+b))*a))=0) := @DtrLemma11 a b c ha hb hc h1 h2
#print axioms DtrLemma11
end S2Run_F3822_prefix_1_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3822_prefix_1_1_lemma.DtrLemma11".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3822_prefix_1_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3822_prefix_1_2_lemma
theorem DtrLemma12 (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : a * b * (a + b) * (a ^ 2 + a * b + b ^ 2 - 3 / 5) = 0 := by
  have hc' : c = -a - b := by linarith
  subst c
  ring_nf at h2
  nlinarith [h2]
example (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : (a * b * (a + b) * (a ^ 2 + a * b + b ^ 2 - 3 / 5) = 0) := @DtrLemma12 a b c ha hb hc h1 h2
#print axioms DtrLemma12
end S2Run_F3822_prefix_1_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3822_prefix_1_2_lemma.DtrLemma12".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3822_prefix_1_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3822_prefix_1_3_lemma
theorem DtrLemma13 (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : a * b * c * (3 + 5 * (a * b + a * c + b * c)) = 0 := by
  have h3 : a ^ 3 + b ^ 3 + c ^ 3 = 3 * (a * b * c) := by
    rw [show c = -a - b by linarith]
    ring
  have h5 : a ^ 5 + b ^ 5 + c ^ 5 = -5 * (a * b + a * c + b * c) * (a * b * c) := by
    rw [show c = -a - b by linarith]
    ring
  rw [h3, h5] at h2
  nlinarith
example (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : (a * b * c * (3 + 5 * (a * b + a * c + b * c)) = 0) := @DtrLemma13 a b c ha hb hc h1 h2
#print axioms DtrLemma13
end S2Run_F3822_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3822_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3822_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3822_prefix_1_3_full
theorem DtrGoal (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : a^2 + b^2 + c^2 = 6 / 5 := by
  have h3 : a ^ 3 + b ^ 3 + c ^ 3 = 3 * (a * b * c) := by
    rw [show c = -a - b by linarith]
    ring
  have h5 : a ^ 5 + b ^ 5 + c ^ 5 = -5 * (a * b + a * c + b * c) * (a * b * c) := by
    rw [show c = -a - b by linarith]
    ring
  rw [h3, h5] at h2
  have hz : a * b * c * (3 + 5 * (a * b + a * c + b * c)) = 0 := by
    nlinarith
  have hq : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
  have hp : a * b + a * c + b * c = -3 / 5 := by
    have hfac := (mul_eq_zero.mp hz).resolve_left hq
    linarith
  have hs : a ^ 2 + b ^ 2 + c ^ 2 = -2 * (a * b + a * c + b * c) := by
    rw [show c = -a - b by linarith]
    ring
  rw [hs, hp]
  norm_num
example (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : (a^2 + b^2 + c^2 = 6 / 5) := @DtrGoal a b c ha hb hc h1 h2
#print axioms DtrGoal
end S2Run_F3822_prefix_1_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3822_prefix_1_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3822_prefix_1_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3822_prefix_2_1_full
theorem DtrGoal (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : a^2 + b^2 + c^2 = 6 / 5 := by
  have hc' : c = -(a+b) := by linarith
  subst c
  have hp : a*b*(-(a+b))*(3+5*(a*b+b*(-(a+b))+(-(a+b))*a))=0 := by
    nlinarith [h2]
  rcases mul_eq_zero.mp hp with hr | hq
  · exfalso
    rcases mul_eq_zero.mp hr with hr | hr
    · rcases mul_eq_zero.mp hr with hr | hr
      · exact ha hr
      · exact hb hr
    · exact hc hr
  · have hs : a*b+b*(-(a+b))+(-(a+b))*a = -(3/5) := by linarith
    nlinarith
example (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : (a^2 + b^2 + c^2 = 6 / 5) := @DtrGoal a b c ha hb hc h1 h2
#print axioms DtrGoal
end S2Run_F3822_prefix_2_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3822_prefix_2_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3822_prefix_2_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3822_prefix_2_3_lemma
theorem DtrLemma23 (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : a * b * c * (3 + 5 * (a * b + a * c + b * c)) = 0 := by
  have h3 : a ^ 3 + b ^ 3 + c ^ 3 = 3 * (a * b * c) := by
    rw [show c = -a - b by linarith]
    ring
  have h5 : a ^ 5 + b ^ 5 + c ^ 5 = -5 * (a * b + a * c + b * c) * (a * b * c) := by
    rw [show c = -a - b by linarith]
    ring
  rw [h3, h5] at h2
  nlinarith
example (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : (a * b * c * (3 + 5 * (a * b + a * c + b * c)) = 0) := @DtrLemma23 a b c ha hb hc h1 h2
#print axioms DtrLemma23
end S2Run_F3822_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3822_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3822_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3822_prefix_2_3_full
theorem DtrGoal (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : a^2 + b^2 + c^2 = 6 / 5 := by
  have h3 : a ^ 3 + b ^ 3 + c ^ 3 = 3 * (a * b * c) := by
    rw [show c = -a - b by linarith]
    ring
  have h5 : a ^ 5 + b ^ 5 + c ^ 5 = -5 * (a * b + a * c + b * c) * (a * b * c) := by
    rw [show c = -a - b by linarith]
    ring
  rw [h3, h5] at h2
  have hz : a * b * c * (3 + 5 * (a * b + a * c + b * c)) = 0 := by
    nlinarith
  have hq : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
  have hp : a * b + a * c + b * c = -3 / 5 := by
    have hfac := (mul_eq_zero.mp hz).resolve_left hq
    linarith
  have hs : a ^ 2 + b ^ 2 + c ^ 2 = -2 * (a * b + a * c + b * c) := by
    rw [show c = -a - b by linarith]
    ring
  rw [hs, hp]
  norm_num
example (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : (a^2 + b^2 + c^2 = 6 / 5) := @DtrGoal a b c ha hb hc h1 h2
#print axioms DtrGoal
end S2Run_F3822_prefix_2_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3822_prefix_2_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3822_prefix_2_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3822_prefix_2_4_lemma
theorem DtrLemma24 (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : a * b * (-a - b) * (3 + 5 * (a * b + b * (-a - b) + (-a - b) * a)) = 0 := by
  have hc' : c = -(a + b) := by linarith
  subst c
  linear_combination h2
example (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : (a * b * (-a - b) * (3 + 5 * (a * b + b * (-a - b) + (-a - b) * a)) = 0) := @DtrLemma24 a b c ha hb hc h1 h2
#print axioms DtrLemma24
end S2Run_F3822_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3822_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3822_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3822_prefix_3_1_full
theorem DtrGoal (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : a^2 + b^2 + c^2 = 6 / 5 := by
  have hc' : c = -(a + b) := by linarith
  rw [hc'] at h2 hc ⊢
  have hp : a * b * (-(a + b)) * (3 + 5 * (a * b + b * (-(a + b)) + (-(a + b)) * a)) = 0 := by
    nlinarith [h2]
  rcases mul_eq_zero.mp hp with hr | hq
  · exfalso
    rcases mul_eq_zero.mp hr with hr | hr
    · rcases mul_eq_zero.mp hr with hr | hr
      · exact ha hr
      · exact hb hr
    · exact hc hr
  · have hs : a * b + b * (-(a + b)) + (-(a + b)) * a = -(3 / 5) := by linarith
    nlinarith
example (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : (a^2 + b^2 + c^2 = 6 / 5) := @DtrGoal a b c ha hb hc h1 h2
#print axioms DtrGoal
end S2Run_F3822_prefix_3_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3822_prefix_3_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3822_prefix_3_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3822_prefix_3_2_lemma
theorem DtrLemma32 (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : a ^ 2 + a * b + b ^ 2 - 3 / 5 = 0 := by
  have hc' : c = -a - b := by linarith
  subst c
  have hab : a + b ≠ 0 := by
    intro h
    apply hc
    linarith
  have hf : a * b * (a + b) * (a ^ 2 + a * b + b ^ 2 - 3 / 5) = 0 := by
    nlinarith [h2]
  simp only [mul_eq_zero, or_assoc] at hf
  rcases hf with h | h | h | h
  · exact (ha h).elim
  · exact (hb h).elim
  · exact (hab h).elim
  · exact h
example (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : (a ^ 2 + a * b + b ^ 2 - 3 / 5 = 0) := @DtrLemma32 a b c ha hb hc h1 h2
#print axioms DtrLemma32
end S2Run_F3822_prefix_3_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3822_prefix_3_2_lemma.DtrLemma32".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3822_prefix_3_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3822_prefix_3_2_full
theorem DtrGoal (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : a^2 + b^2 + c^2 = 6 / 5 := by
  have hc' : c = -a - b := by linarith
  subst c
  have hab : a + b ≠ 0 := by
    intro h
    apply hc
    linarith
  have hf : a * b * (a + b) * (a ^ 2 + a * b + b ^ 2 - 3 / 5) = 0 := by
    nlinarith [h2]
  simp only [mul_eq_zero, or_assoc] at hf
  have hz : a ^ 2 + a * b + b ^ 2 - 3 / 5 = 0 := by
    rcases hf with h | h | h | h
    · exact (ha h).elim
    · exact (hb h).elim
    · exact (hab h).elim
    · exact h
  nlinarith [hz]
example (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : (a^2 + b^2 + c^2 = 6 / 5) := @DtrGoal a b c ha hb hc h1 h2
#print axioms DtrGoal
end S2Run_F3822_prefix_3_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3822_prefix_3_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3822_prefix_3_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3822_prefix_3_3_lemma
theorem DtrLemma33 (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : a * b * c * (3 + 5 * (a * b + a * c + b * c)) = 0 := by
  have h3 : a ^ 3 + b ^ 3 + c ^ 3 = 3 * (a * b * c) := by
    rw [show c = -a - b by linarith]
    ring
  have h5 : a ^ 5 + b ^ 5 + c ^ 5 = -5 * (a * b + a * c + b * c) * (a * b * c) := by
    rw [show c = -a - b by linarith]
    ring
  rw [h3, h5] at h2
  nlinarith
example (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : (a * b * c * (3 + 5 * (a * b + a * c + b * c)) = 0) := @DtrLemma33 a b c ha hb hc h1 h2
#print axioms DtrLemma33
end S2Run_F3822_prefix_3_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3822_prefix_3_3_lemma.DtrLemma33".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3822_prefix_3_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3822_prefix_3_3_full
theorem DtrGoal (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : a^2 + b^2 + c^2 = 6 / 5 := by
  have h3 : a ^ 3 + b ^ 3 + c ^ 3 = 3 * (a * b * c) := by
    rw [show c = -a - b by linarith]
    ring
  have h5 : a ^ 5 + b ^ 5 + c ^ 5 = -5 * (a * b + a * c + b * c) * (a * b * c) := by
    rw [show c = -a - b by linarith]
    ring
  rw [h3, h5] at h2
  have hz : a * b * c * (3 + 5 * (a * b + a * c + b * c)) = 0 := by
    nlinarith
  have hq : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
  have hp : a * b + a * c + b * c = -3 / 5 := by
    have hfac := (mul_eq_zero.mp hz).resolve_left hq
    linarith
  have hs : a ^ 2 + b ^ 2 + c ^ 2 = -2 * (a * b + a * c + b * c) := by
    rw [show c = -a - b by linarith]
    ring
  rw [hs, hp]
  norm_num
example (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : (a^2 + b^2 + c^2 = 6 / 5) := @DtrGoal a b c ha hb hc h1 h2
#print axioms DtrGoal
end S2Run_F3822_prefix_3_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3822_prefix_3_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3822_prefix_3_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F3822_prefix_3_4_full
theorem DtrGoal (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : a^2 + b^2 + c^2 = 6 / 5 := by
  have hc' : c = -(a + b) := by linarith
  subst c
  have hf : a * b * (-a - b) * (3 + 5 * (a * b + b * (-a - b) + (-a - b) * a)) = 0 := by
    linear_combination h2
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have hnab : -a - b ≠ 0 := by
    intro h
    apply hc
    linarith
  have hlast : a * b * (-a - b) ≠ 0 := mul_ne_zero hab hnab
  have hq := (mul_eq_zero.mp hf).resolve_left hlast
  nlinarith
example (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : (a^2 + b^2 + c^2 = 6 / 5) := @DtrGoal a b c ha hb hc h1 h2
#print axioms DtrGoal
end S2Run_F3822_prefix_3_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F3822_prefix_3_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F3822_prefix_3_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0960_prefix_3_4_lemma
theorem DtrLemma34 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : ∀ a b : ℝ, 4 * a * b ^ 3 ≤ a ^ 4 + 3 * b ^ 4 := by
  intro a b
  have h : 0 ≤ (a - b) ^ 2 * (a ^ 2 + 2 * a * b + 3 * b ^ 2) := by
    apply mul_nonneg (sq_nonneg _)
    nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg (sq_nonneg a) (sq_nonneg b)]
  nlinarith
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (∀ a b : ℝ, 4 * a * b ^ 3 ≤ a ^ 4 + 3 * b ^ 4) := @DtrLemma34 x y z hx hy hz
#print axioms DtrLemma34
end S2Run_F0960_prefix_3_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0960_prefix_3_4_lemma.DtrLemma34".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0960_prefix_3_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_prefix_1_1_lemma
theorem DtrLemma11 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ n ∈ (10 ^ 2020).divisors, (Nat.factorization n 2) % 2 < 2 ∧ (Nat.factorization n 5) % 2 < 2 := by
  intro n hn
  constructor <;> omega
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ n ∈ (10 ^ 2020).divisors, (Nat.factorization n 2) % 2 < 2 ∧ (Nat.factorization n 5) % 2 < 2) := @DtrLemma11 s h₀ h₁
#print axioms DtrLemma11
end S2Run_F1097_prefix_1_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_prefix_1_1_lemma.DtrLemma11".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_prefix_1_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_prefix_1_2_lemma
theorem DtrLemma12 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → Even (a + b) := by
  intro a b h
  rw [Nat.even_add, Nat.even_iff, Nat.even_iff, h]
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → Even (a + b)) := @DtrLemma12 s h₀ h₁
#print axioms DtrLemma12
end S2Run_F1097_prefix_1_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_prefix_1_2_lemma.DtrLemma12".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_prefix_1_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_prefix_3_1_lemma
theorem DtrLemma31 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ p : ℕ, p.Prime → p ∣ 10 → p = 2 ∨ p = 5 := by
  intro p hp hd
  have hle : p ≤ 10 := Nat.le_of_dvd (by norm_num) hd
  interval_cases p <;> norm_num at *
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ p : ℕ, p.Prime → p ∣ 10 → p = 2 ∨ p = 5) := @DtrLemma31 s h₀ h₁
#print axioms DtrLemma31
end S2Run_F1097_prefix_3_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_prefix_3_1_lemma.DtrLemma31".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_prefix_3_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M196_prefix_1_2_lemma
theorem DtrLemma12 (x : NNReal) (u : ℕ → NNReal) (h₀ : ∀ n, u (n + 1) = NNReal.sqrt (x + u n)) (h₁ : Filter.Tendsto u Filter.atTop (𝓝 9)) : ∀ x : NNReal, Continuous (fun y : NNReal => NNReal.sqrt (x + y)) := by
  intro x
  fun_prop
example (x : NNReal) (u : ℕ → NNReal) (h₀ : ∀ n, u (n + 1) = NNReal.sqrt (x + u n)) (h₁ : Filter.Tendsto u Filter.atTop (𝓝 9)) : (∀ x : NNReal, Continuous (fun y : NNReal => NNReal.sqrt (x + y))) := @DtrLemma12 x u h₀ h₁
#print axioms DtrLemma12
end S2Run_M196_prefix_1_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M196_prefix_1_2_lemma.DtrLemma12".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M196_prefix_1_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M196_prefix_1_4_lemma
theorem DtrLemma14 (x : NNReal) (u : ℕ → NNReal) (h₀ : ∀ n, u (n + 1) = NNReal.sqrt (x + u n)) (h₁ : Filter.Tendsto u Filter.atTop (𝓝 9)) : Filter.Tendsto (fun n => NNReal.sqrt (x + u n)) Filter.atTop (𝓝 (NNReal.sqrt (x + 9))) := by
  have hc := NNReal.continuous_sqrt.continuousAt.tendsto.comp (h₁.const_add x)
  exact hc
example (x : NNReal) (u : ℕ → NNReal) (h₀ : ∀ n, u (n + 1) = NNReal.sqrt (x + u n)) (h₁ : Filter.Tendsto u Filter.atTop (𝓝 9)) : (Filter.Tendsto (fun n => NNReal.sqrt (x + u n)) Filter.atTop (𝓝 (NNReal.sqrt (x + 9)))) := @DtrLemma14 x u h₀ h₁
#print axioms DtrLemma14
end S2Run_M196_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M196_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M196_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M196_prefix_2_1_lemma
theorem DtrLemma21 (x : NNReal) (u : ℕ → NNReal) (h₀ : ∀ n, u (n + 1) = NNReal.sqrt (x + u n)) (h₁ : Filter.Tendsto u Filter.atTop (𝓝 9)) : Filter.Tendsto (fun n => NNReal.sqrt (x + u n)) Filter.atTop (𝓝 9) := by
  have ht := h₁.comp (Filter.tendsto_add_atTop_nat 1)
  exact ht.congr' (Filter.Eventually.of_forall fun n => h₀ n)
example (x : NNReal) (u : ℕ → NNReal) (h₀ : ∀ n, u (n + 1) = NNReal.sqrt (x + u n)) (h₁ : Filter.Tendsto u Filter.atTop (𝓝 9)) : (Filter.Tendsto (fun n => NNReal.sqrt (x + u n)) Filter.atTop (𝓝 9)) := @DtrLemma21 x u h₀ h₁
#print axioms DtrLemma21
end S2Run_M196_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M196_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M196_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M196_prefix_2_2_lemma
theorem DtrLemma22 (x : NNReal) (u : ℕ → NNReal) (h₀ : ∀ n, u (n + 1) = NNReal.sqrt (x + u n)) (h₁ : Filter.Tendsto u Filter.atTop (𝓝 9)) : ∀ x : NNReal, Continuous (fun y : NNReal => NNReal.sqrt (x + y)) := by
  intro x
  exact NNReal.continuous_sqrt.comp (continuous_const.add continuous_id)
example (x : NNReal) (u : ℕ → NNReal) (h₀ : ∀ n, u (n + 1) = NNReal.sqrt (x + u n)) (h₁ : Filter.Tendsto u Filter.atTop (𝓝 9)) : (∀ x : NNReal, Continuous (fun y : NNReal => NNReal.sqrt (x + y))) := @DtrLemma22 x u h₀ h₁
#print axioms DtrLemma22
end S2Run_M196_prefix_2_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M196_prefix_2_2_lemma.DtrLemma22".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M196_prefix_2_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M196_prefix_2_3_lemma
theorem DtrLemma23 (x : NNReal) (u : ℕ → NNReal) (h₀ : ∀ n, u (n + 1) = NNReal.sqrt (x + u n)) (h₁ : Filter.Tendsto u Filter.atTop (𝓝 9)) : Continuous (fun y : NNReal => NNReal.sqrt (x + y)) := by
  exact NNReal.continuous_sqrt.comp (continuous_const.add continuous_id)
example (x : NNReal) (u : ℕ → NNReal) (h₀ : ∀ n, u (n + 1) = NNReal.sqrt (x + u n)) (h₁ : Filter.Tendsto u Filter.atTop (𝓝 9)) : (Continuous (fun y : NNReal => NNReal.sqrt (x + y))) := @DtrLemma23 x u h₀ h₁
#print axioms DtrLemma23
end S2Run_M196_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M196_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M196_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M196_prefix_2_4_lemma
theorem DtrLemma24 (x : NNReal) (u : ℕ → NNReal) (h₀ : ∀ n, u (n + 1) = NNReal.sqrt (x + u n)) (h₁ : Filter.Tendsto u Filter.atTop (𝓝 9)) : Filter.Tendsto (fun n => u (n + 1)) Filter.atTop (𝓝 9) := by
  exact Filter.Tendsto.comp h₁ (Filter.tendsto_add_atTop_nat 1)
example (x : NNReal) (u : ℕ → NNReal) (h₀ : ∀ n, u (n + 1) = NNReal.sqrt (x + u n)) (h₁ : Filter.Tendsto u Filter.atTop (𝓝 9)) : (Filter.Tendsto (fun n => u (n + 1)) Filter.atTop (𝓝 9)) := @DtrLemma24 x u h₀ h₁
#print axioms DtrLemma24
end S2Run_M196_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M196_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M196_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M196_prefix_2_4_full
theorem DtrGoal (x : NNReal) (u : ℕ → NNReal) (h₀ : ∀ n, u (n + 1) = NNReal.sqrt (x + u n)) (h₁ : Filter.Tendsto u Filter.atTop (𝓝 9)) : 9 = NNReal.sqrt (x + 9) := by
  have ht : Filter.Tendsto (fun n => u (n + 1)) Filter.atTop (𝓝 9) :=
    h₁.comp (Filter.tendsto_add_atTop_nat 1)
  have hs : Filter.Tendsto (fun n => NNReal.sqrt (x + u n)) Filter.atTop (𝓝 9) := by
    simpa only [h₀] using ht
  have hc : Filter.Tendsto (fun n => NNReal.sqrt (x + u n)) Filter.atTop
      (𝓝 (NNReal.sqrt (x + 9))) :=
    NNReal.continuous_sqrt.continuousAt.tendsto.comp (h₁.const_add x)
  exact (tendsto_nhds_unique hc hs).symm
example (x : NNReal) (u : ℕ → NNReal) (h₀ : ∀ n, u (n + 1) = NNReal.sqrt (x + u n)) (h₁ : Filter.Tendsto u Filter.atTop (𝓝 9)) : (9 = NNReal.sqrt (x + 9)) := @DtrGoal x u h₀ h₁
#print axioms DtrGoal
end S2Run_M196_prefix_2_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M196_prefix_2_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M196_prefix_2_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M196_prefix_3_1_full
theorem DtrGoal (x : NNReal) (u : ℕ → NNReal) (h₀ : ∀ n, u (n + 1) = NNReal.sqrt (x + u n)) (h₁ : Filter.Tendsto u Filter.atTop (𝓝 9)) : 9 = NNReal.sqrt (x + 9) := by
  have ht := h₁.comp (Filter.tendsto_add_atTop_nat 1)
  have hs := ht.congr' (Filter.Eventually.of_forall fun n => h₀ n)
  have ha : Filter.Tendsto (fun n => x + u n) Filter.atTop (𝓝 (x + 9)) :=
    (continuous_const.add continuous_id).tendsto 9 |>.comp h₁
  have hc := (NNReal.continuous_sqrt.tendsto (x + 9)).comp ha
  exact (tendsto_nhds_unique hc hs).symm
example (x : NNReal) (u : ℕ → NNReal) (h₀ : ∀ n, u (n + 1) = NNReal.sqrt (x + u n)) (h₁ : Filter.Tendsto u Filter.atTop (𝓝 9)) : (9 = NNReal.sqrt (x + 9)) := @DtrGoal x u h₀ h₁
#print axioms DtrGoal
end S2Run_M196_prefix_3_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M196_prefix_3_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M196_prefix_3_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M196_prefix_3_2_lemma
theorem DtrLemma32 (x : NNReal) (u : ℕ → NNReal) (h₀ : ∀ n, u (n + 1) = NNReal.sqrt (x + u n)) (h₁ : Filter.Tendsto u Filter.atTop (𝓝 9)) : Filter.Tendsto (fun n => NNReal.sqrt (x + u n)) Filter.atTop (𝓝 (NNReal.sqrt (x + 9))) := by
  exact (NNReal.continuous_sqrt.tendsto (x + 9)).comp
    ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => x) Filter.atTop (𝓝 x)).add h₁)
example (x : NNReal) (u : ℕ → NNReal) (h₀ : ∀ n, u (n + 1) = NNReal.sqrt (x + u n)) (h₁ : Filter.Tendsto u Filter.atTop (𝓝 9)) : (Filter.Tendsto (fun n => NNReal.sqrt (x + u n)) Filter.atTop (𝓝 (NNReal.sqrt (x + 9)))) := @DtrLemma32 x u h₀ h₁
#print axioms DtrLemma32
end S2Run_M196_prefix_3_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M196_prefix_3_2_lemma.DtrLemma32".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M196_prefix_3_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M196_prefix_3_3_lemma
theorem DtrLemma33 (x : NNReal) (u : ℕ → NNReal) (h₀ : ∀ n, u (n + 1) = NNReal.sqrt (x + u n)) (h₁ : Filter.Tendsto u Filter.atTop (𝓝 9)) : Filter.Tendsto (fun n => NNReal.sqrt (x + u n)) Filter.atTop (𝓝 (NNReal.sqrt (x + 9))) := by
  have hc : Continuous (fun y : NNReal => NNReal.sqrt (x + y)) :=
    NNReal.continuous_sqrt.comp (continuous_const.add continuous_id)
  simpa only [h₀, Function.comp_def] using (hc.tendsto 9).comp h₁
example (x : NNReal) (u : ℕ → NNReal) (h₀ : ∀ n, u (n + 1) = NNReal.sqrt (x + u n)) (h₁ : Filter.Tendsto u Filter.atTop (𝓝 9)) : (Filter.Tendsto (fun n => NNReal.sqrt (x + u n)) Filter.atTop (𝓝 (NNReal.sqrt (x + 9)))) := @DtrLemma33 x u h₀ h₁
#print axioms DtrLemma33
end S2Run_M196_prefix_3_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M196_prefix_3_3_lemma.DtrLemma33".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M196_prefix_3_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M196_prefix_3_4_full
theorem DtrGoal (x : NNReal) (u : ℕ → NNReal) (h₀ : ∀ n, u (n + 1) = NNReal.sqrt (x + u n)) (h₁ : Filter.Tendsto u Filter.atTop (𝓝 9)) : 9 = NNReal.sqrt (x + 9) := by
  have ht : Filter.Tendsto (fun n => u (n + 1)) Filter.atTop (𝓝 9) :=
    h₁.comp (Filter.tendsto_add_atTop_nat 1)
  have hs : Filter.Tendsto (fun n => NNReal.sqrt (x + u n)) Filter.atTop (𝓝 9) := by
    simpa only [h₀] using ht
  have hc : Filter.Tendsto (fun n => NNReal.sqrt (x + u n)) Filter.atTop
      (𝓝 (NNReal.sqrt (x + 9))) :=
    NNReal.continuous_sqrt.continuousAt.tendsto.comp (h₁.const_add x)
  exact (tendsto_nhds_unique hc hs).symm
example (x : NNReal) (u : ℕ → NNReal) (h₀ : ∀ n, u (n + 1) = NNReal.sqrt (x + u n)) (h₁ : Filter.Tendsto u Filter.atTop (𝓝 9)) : (9 = NNReal.sqrt (x + 9)) := @DtrGoal x u h₀ h₁
#print axioms DtrGoal
end S2Run_M196_prefix_3_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M196_prefix_3_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M196_prefix_3_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5359_prefix_1_1_lemma
theorem DtrLemma11 (f : ℝ → ℝ) (h : ∀ x, f (2 * x - 1) = x ^ 2) : ∀ x : ℝ, f x = (x + 1) ^ 2 / 4 := by
  intro x
  have hx := h ((x + 1) / 2)
  convert hx using 1 <;> ring
example (f : ℝ → ℝ) (h : ∀ x, f (2 * x - 1) = x ^ 2) : (∀ x : ℝ, f x = (x + 1) ^ 2 / 4) := @DtrLemma11 f h
#print axioms DtrLemma11
end S2Run_F5359_prefix_1_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5359_prefix_1_1_lemma.DtrLemma11".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5359_prefix_1_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5359_prefix_1_2_lemma
theorem DtrLemma12 (f : ℝ → ℝ) (h : ∀ x, f (2 * x - 1) = x ^ 2) : ∀ x : ℝ, f x = ((x + 1) / 2) ^ 2 := by
  intro x
  calc
    f x = f (2 * ((x + 1) / 2) - 1) := by ring_nf
    _ = ((x + 1) / 2) ^ 2 := h _
example (f : ℝ → ℝ) (h : ∀ x, f (2 * x - 1) = x ^ 2) : (∀ x : ℝ, f x = ((x + 1) / 2) ^ 2) := @DtrLemma12 f h
#print axioms DtrLemma12
end S2Run_F5359_prefix_1_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5359_prefix_1_2_lemma.DtrLemma12".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5359_prefix_1_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5359_prefix_1_3_lemma
theorem DtrLemma13 (f : ℝ → ℝ) (h : ∀ x, f (2 * x - 1) = x ^ 2) : ∀ x : ℝ, f x = ((x + 1) / 2) ^ 2 := by
  intro x
  have hx := h ((x + 1) / 2)
  convert hx using 1 <;> ring
example (f : ℝ → ℝ) (h : ∀ x, f (2 * x - 1) = x ^ 2) : (∀ x : ℝ, f x = ((x + 1) / 2) ^ 2) := @DtrLemma13 f h
#print axioms DtrLemma13
end S2Run_F5359_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5359_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5359_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5359_prefix_1_4_lemma
theorem DtrLemma14 (f : ℝ → ℝ) (h : ∀ x, f (2 * x - 1) = x ^ 2) : ∀ x : ℝ, f x = ((x + 1) / 2) ^ 2 := by
  intro x
  have hh := h ((x + 1) / 2)
  convert hh using 1 <;> ring
example (f : ℝ → ℝ) (h : ∀ x, f (2 * x - 1) = x ^ 2) : (∀ x : ℝ, f x = ((x + 1) / 2) ^ 2) := @DtrLemma14 f h
#print axioms DtrLemma14
end S2Run_F5359_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5359_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5359_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5359_prefix_2_1_lemma
theorem DtrLemma21 (f : ℝ → ℝ) (h : ∀ x, f (2 * x - 1) = x ^ 2) : ∀ x : ℝ, f (f x) = (f x + 1) ^ 2 / 4 := by
  intro x
  have hf : ∀ z : ℝ, f z = (z + 1) ^ 2 / 4 := by
    intro z
    have hz := h ((z + 1) / 2)
    convert hz using 1 <;> ring
  rw [hf]
example (f : ℝ → ℝ) (h : ∀ x, f (2 * x - 1) = x ^ 2) : (∀ x : ℝ, f (f x) = (f x + 1) ^ 2 / 4) := @DtrLemma21 f h
#print axioms DtrLemma21
end S2Run_F5359_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5359_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5359_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5359_prefix_2_3_lemma
theorem DtrLemma23 (f : ℝ → ℝ) (h : ∀ x, f (2 * x - 1) = x ^ 2) : ∀ x : ℝ, f x = ((x + 1) / 2) ^ 2 := by
  intro x
  have hx := h ((x + 1) / 2)
  convert hx using 1 <;> ring
example (f : ℝ → ℝ) (h : ∀ x, f (2 * x - 1) = x ^ 2) : (∀ x : ℝ, f x = ((x + 1) / 2) ^ 2) := @DtrLemma23 f h
#print axioms DtrLemma23
end S2Run_F5359_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5359_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5359_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5359_prefix_2_4_lemma
theorem DtrLemma24 (f : ℝ → ℝ) (h : ∀ x, f (2 * x - 1) = x ^ 2) : ∀ x : ℝ, f x = ((x + 1) / 2) ^ 2 := by
  intro x
  have hh := h ((x + 1) / 2)
  convert hh using 1 <;> ring
example (f : ℝ → ℝ) (h : ∀ x, f (2 * x - 1) = x ^ 2) : (∀ x : ℝ, f x = ((x + 1) / 2) ^ 2) := @DtrLemma24 f h
#print axioms DtrLemma24
end S2Run_F5359_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5359_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5359_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5359_prefix_2_4_full
theorem DtrGoal (f : ℝ → ℝ) (h : ∀ x, f (2 * x - 1) = x ^ 2) : Set.range (fun x => f (f x)) = {y | 1 / 4 ≤ y} := by
  have hf (x : ℝ) : f x = ((x + 1) / 2) ^ 2 := by
    have hh := h ((x + 1) / 2)
    convert hh using 1 <;> ring
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    change 1 / 4 ≤ f (f x)
    rw [hf, hf]
    have ha : 0 ≤ f x := by rw [hf]; positivity
    nlinarith [sq_nonneg (f x)]
  · intro hy
    change 1 / 4 ≤ y at hy
    let s := Real.sqrt y
    have hs : s ^ 2 = y := Real.sq_sqrt (by linarith)
    have hs' : 1 / 2 ≤ s := by
      nlinarith [Real.sqrt_nonneg y]
    let t := 2 * s - 1
    have ht : 0 ≤ t := by dsimp [t]; linarith
    let x := 2 * Real.sqrt t - 1
    have hx : f x = t := by
      rw [hf]
      have hst : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht
      dsimp [x]
      nlinarith
    refine ⟨x, ?_⟩
    change f (f x) = y
    rw [hx, hf]
    have hst : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht
    dsimp [t]
    nlinarith [hs]
example (f : ℝ → ℝ) (h : ∀ x, f (2 * x - 1) = x ^ 2) : (Set.range (fun x => f (f x)) = {y | 1 / 4 ≤ y}) := @DtrGoal f h
#print axioms DtrGoal
end S2Run_F5359_prefix_2_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5359_prefix_2_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5359_prefix_2_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5359_prefix_3_1_lemma
theorem DtrLemma31 (f : ℝ → ℝ) (h : ∀ x, f (2 * x - 1) = x ^ 2) : ∀ y : ℝ, 1 / 4 ≤ y → 0 ≤ y := by
  intro y hy
  linarith
example (f : ℝ → ℝ) (h : ∀ x, f (2 * x - 1) = x ^ 2) : (∀ y : ℝ, 1 / 4 ≤ y → 0 ≤ y) := @DtrLemma31 f h
#print axioms DtrLemma31
end S2Run_F5359_prefix_3_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5359_prefix_3_1_lemma.DtrLemma31".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5359_prefix_3_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5359_prefix_3_1_full
theorem DtrGoal (f : ℝ → ℝ) (h : ∀ x, f (2 * x - 1) = x ^ 2) : Set.range (fun x => f (f x)) = {y | 1 / 4 ≤ y} := by
  have hf : ∀ x : ℝ, f x = (x + 1) ^ 2 / 4 := by
    intro x
    have hx := h ((x + 1) / 2)
    convert hx using 1 <;> ring
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    change 1 / 4 ≤ f (f x)
    rw [hf, hf]
    nlinarith [sq_nonneg (f x + 1)]
  · intro hy
    change 1 / 4 ≤ y at hy
    have hy0 : 0 ≤ y := by linarith
    have hs0 : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
    have hssq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy0
    have hs : 1 / 2 ≤ Real.sqrt y := by nlinarith
    have hinner : 0 ≤ 2 * Real.sqrt y - 1 := by linarith
    let t := Real.sqrt (2 * Real.sqrt y - 1)
    have htsq : t ^ 2 = 2 * Real.sqrt y - 1 := Real.sq_sqrt hinner
    refine ⟨2 * t - 1, ?_⟩
    change f (f (2 * t - 1)) = y
    rw [hf, hf]
    ring_nf
    nlinarith [htsq, hssq]
example (f : ℝ → ℝ) (h : ∀ x, f (2 * x - 1) = x ^ 2) : (Set.range (fun x => f (f x)) = {y | 1 / 4 ≤ y}) := @DtrGoal f h
#print axioms DtrGoal
end S2Run_F5359_prefix_3_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5359_prefix_3_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5359_prefix_3_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5359_prefix_3_4_full
theorem DtrGoal (f : ℝ → ℝ) (h : ∀ x, f (2 * x - 1) = x ^ 2) : Set.range (fun x => f (f x)) = {y | 1 / 4 ≤ y} := by
  have hf (x : ℝ) : f x = ((x + 1) / 2) ^ 2 := by
    have hh := h ((x + 1) / 2)
    convert hh using 1 <;> ring
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    change 1 / 4 ≤ f (f x)
    rw [hf, hf]
    have ha : 0 ≤ f x := by rw [hf]; positivity
    nlinarith [sq_nonneg (f x)]
  · intro hy
    change 1 / 4 ≤ y at hy
    let s := Real.sqrt y
    have hs : s ^ 2 = y := Real.sq_sqrt (by linarith)
    have hs' : 1 / 2 ≤ s := by
      nlinarith [Real.sqrt_nonneg y]
    let t := 2 * s - 1
    have ht : 0 ≤ t := by dsimp [t]; linarith
    let x := 2 * Real.sqrt t - 1
    have hx : f x = t := by
      rw [hf]
      have hst : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht
      dsimp [x]
      nlinarith
    refine ⟨x, ?_⟩
    change f (f x) = y
    rw [hx, hf]
    have hst : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht
    dsimp [t]
    nlinarith [hs]
example (f : ℝ → ℝ) (h : ∀ x, f (2 * x - 1) = x ^ 2) : (Set.range (fun x => f (f x)) = {y | 1 / 4 ≤ y}) := @DtrGoal f h
#print axioms DtrGoal
end S2Run_F5359_prefix_3_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5359_prefix_3_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5359_prefix_3_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M124_prefix_1_3_lemma
theorem DtrLemma13 (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : Real.log (x * y ^ 3) = 1) (h₂ : Real.log (x ^ 2 * y) = 1) : Real.log x + 3 * Real.log y = 1 := by
  have h := Real.log_mul (ne_of_gt h₀.1) (pow_ne_zero 3 (ne_of_gt h₀.2))
  rw [Real.log_pow] at h
  exact h.symm.trans h₁
example (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : Real.log (x * y ^ 3) = 1) (h₂ : Real.log (x ^ 2 * y) = 1) : (Real.log x + 3 * Real.log y = 1) := @DtrLemma13 x y h₀ h₁ h₂
#print axioms DtrLemma13
end S2Run_M124_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M124_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M124_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M124_prefix_1_3_full
theorem DtrGoal (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : Real.log (x * y ^ 3) = 1) (h₂ : Real.log (x ^ 2 * y) = 1) : Real.log (x * y) = (3 / 5) := by
  have hx : 0 < x := h₀.1
  have hy : 0 < y := h₀.2
  have h₃ := Real.log_mul (ne_of_gt hx) (pow_ne_zero 3 (ne_of_gt hy))
  rw [Real.log_pow] at h₃
  have h₄ := Real.log_mul (pow_ne_zero 2 (ne_of_gt hx)) (ne_of_gt hy)
  rw [Real.log_pow] at h₄
  have h₅ : Real.log x + 3 * Real.log y = 1 := h₃.symm.trans h₁
  have h₆ : 2 * Real.log x + Real.log y = 1 := h₄.symm.trans h₂
  have h₇ := Real.log_mul (ne_of_gt hx) (ne_of_gt hy)
  rw [h₇]
  linarith
example (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : Real.log (x * y ^ 3) = 1) (h₂ : Real.log (x ^ 2 * y) = 1) : (Real.log (x * y) = (3 / 5)) := @DtrGoal x y h₀ h₁ h₂
#print axioms DtrGoal
end S2Run_M124_prefix_1_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M124_prefix_1_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M124_prefix_1_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M124_prefix_2_1_lemma
theorem DtrLemma21 (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : Real.log (x * y ^ 3) = 1) (h₂ : Real.log (x ^ 2 * y) = 1) : Real.log x + 3 * Real.log y = 1 → 2 * Real.log x + Real.log y = 1 → Real.log x = 2 / 5 := by
  intro h₁ h₂
  linarith
example (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : Real.log (x * y ^ 3) = 1) (h₂ : Real.log (x ^ 2 * y) = 1) : (Real.log x + 3 * Real.log y = 1 → 2 * Real.log x + Real.log y = 1 → Real.log x = 2 / 5) := @DtrLemma21 x y h₀ h₁ h₂
#print axioms DtrLemma21
end S2Run_M124_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M124_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M124_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M124_prefix_2_3_lemma
theorem DtrLemma23 (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : Real.log (x * y ^ 3) = 1) (h₂ : Real.log (x ^ 2 * y) = 1) : Real.log x + 3 * Real.log y = 1 := by
  have hx : 0 < x := h₀.1
  have hy : 0 < y := h₀.2
  have h₃ := Real.log_mul (ne_of_gt hx) (pow_ne_zero 3 (ne_of_gt hy))
  rw [Real.log_pow] at h₃
  exact h₃.symm.trans h₁
example (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : Real.log (x * y ^ 3) = 1) (h₂ : Real.log (x ^ 2 * y) = 1) : (Real.log x + 3 * Real.log y = 1) := @DtrLemma23 x y h₀ h₁ h₂
#print axioms DtrLemma23
end S2Run_M124_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M124_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M124_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M124_prefix_2_3_full
theorem DtrGoal (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : Real.log (x * y ^ 3) = 1) (h₂ : Real.log (x ^ 2 * y) = 1) : Real.log (x * y) = (3 / 5) := by
  have hx : 0 < x := h₀.1
  have hy : 0 < y := h₀.2
  have h₃ := Real.log_mul (ne_of_gt hx) (pow_ne_zero 3 (ne_of_gt hy))
  rw [Real.log_pow] at h₃
  have h₄ := Real.log_mul (pow_ne_zero 2 (ne_of_gt hx)) (ne_of_gt hy)
  rw [Real.log_pow] at h₄
  have h₅ : Real.log x + 3 * Real.log y = 1 := h₃.symm.trans h₁
  have h₆ : 2 * Real.log x + Real.log y = 1 := h₄.symm.trans h₂
  have h₇ := Real.log_mul (ne_of_gt hx) (ne_of_gt hy)
  rw [h₇]
  linarith
example (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : Real.log (x * y ^ 3) = 1) (h₂ : Real.log (x ^ 2 * y) = 1) : (Real.log (x * y) = (3 / 5)) := @DtrGoal x y h₀ h₁ h₂
#print axioms DtrGoal
end S2Run_M124_prefix_2_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M124_prefix_2_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M124_prefix_2_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M124_prefix_3_1_lemma
theorem DtrLemma31 (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : Real.log (x * y ^ 3) = 1) (h₂ : Real.log (x ^ 2 * y) = 1) : Real.log x + 3 * Real.log y = 1 → 2 * Real.log x + Real.log y = 1 → Real.log y = 1 / 5 := by
  intro h₁ h₂
  norm_num at h₁ h₂
  linarith
example (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : Real.log (x * y ^ 3) = 1) (h₂ : Real.log (x ^ 2 * y) = 1) : (Real.log x + 3 * Real.log y = 1 → 2 * Real.log x + Real.log y = 1 → Real.log y = 1 / 5) := @DtrLemma31 x y h₀ h₁ h₂
#print axioms DtrLemma31
end S2Run_M124_prefix_3_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M124_prefix_3_1_lemma.DtrLemma31".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M124_prefix_3_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M124_prefix_3_1_full
theorem DtrGoal (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : Real.log (x * y ^ 3) = 1) (h₂ : Real.log (x ^ 2 * y) = 1) : Real.log (x * y) = (3 / 5) := by
  have hx : x ≠ 0 := ne_of_gt h₀.1
  have hy : y ≠ 0 := ne_of_gt h₀.2
  rw [Real.log_mul hx (pow_ne_zero 3 hy), Real.log_pow] at h₁
  rw [Real.log_mul (pow_ne_zero 2 hx) hy, Real.log_pow] at h₂
  norm_num at h₁ h₂
  have hlogx : Real.log x = 2 / 5 := by linarith
  have hlogy : Real.log y = 1 / 5 := by linarith
  rw [Real.log_mul hx hy, hlogx, hlogy]
  norm_num
example (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : Real.log (x * y ^ 3) = 1) (h₂ : Real.log (x ^ 2 * y) = 1) : (Real.log (x * y) = (3 / 5)) := @DtrGoal x y h₀ h₁ h₂
#print axioms DtrGoal
end S2Run_M124_prefix_3_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M124_prefix_3_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M124_prefix_3_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M124_prefix_3_2_lemma
theorem DtrLemma32 (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : Real.log (x * y ^ 3) = 1) (h₂ : Real.log (x ^ 2 * y) = 1) : Real.log x + 3 * Real.log y = 1 → 2 * Real.log x + Real.log y = 1 → Real.log y = 1 / 5 := by
  intro ha hb
  linarith
example (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : Real.log (x * y ^ 3) = 1) (h₂ : Real.log (x ^ 2 * y) = 1) : (Real.log x + 3 * Real.log y = 1 → 2 * Real.log x + Real.log y = 1 → Real.log y = 1 / 5) := @DtrLemma32 x y h₀ h₁ h₂
#print axioms DtrLemma32
end S2Run_M124_prefix_3_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M124_prefix_3_2_lemma.DtrLemma32".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M124_prefix_3_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M124_prefix_3_3_lemma
theorem DtrLemma33 (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : Real.log (x * y ^ 3) = 1) (h₂ : Real.log (x ^ 2 * y) = 1) : Real.log x = 2 / 5 := by
  have hx : 0 < x := h₀.1
  have hy : 0 < y := h₀.2
  have h₃ := Real.log_mul (ne_of_gt hx) (pow_ne_zero 3 (ne_of_gt hy))
  rw [Real.log_pow] at h₃
  have h₄ := Real.log_mul (pow_ne_zero 2 (ne_of_gt hx)) (ne_of_gt hy)
  rw [Real.log_pow] at h₄
  have h₅ : Real.log x + 3 * Real.log y = 1 := h₃.symm.trans h₁
  have h₆ : 2 * Real.log x + Real.log y = 1 := h₄.symm.trans h₂
  linarith
example (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : Real.log (x * y ^ 3) = 1) (h₂ : Real.log (x ^ 2 * y) = 1) : (Real.log x = 2 / 5) := @DtrLemma33 x y h₀ h₁ h₂
#print axioms DtrLemma33
end S2Run_M124_prefix_3_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M124_prefix_3_3_lemma.DtrLemma33".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M124_prefix_3_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M124_prefix_3_3_full
theorem DtrGoal (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : Real.log (x * y ^ 3) = 1) (h₂ : Real.log (x ^ 2 * y) = 1) : Real.log (x * y) = (3 / 5) := by
  have hx : 0 < x := h₀.1
  have hy : 0 < y := h₀.2
  have h₃ := Real.log_mul (ne_of_gt hx) (pow_ne_zero 3 (ne_of_gt hy))
  rw [Real.log_pow] at h₃
  have h₄ := Real.log_mul (pow_ne_zero 2 (ne_of_gt hx)) (ne_of_gt hy)
  rw [Real.log_pow] at h₄
  have h₅ : Real.log x + 3 * Real.log y = 1 := h₃.symm.trans h₁
  have h₆ : 2 * Real.log x + Real.log y = 1 := h₄.symm.trans h₂
  have h₇ := Real.log_mul (ne_of_gt hx) (ne_of_gt hy)
  rw [h₇]
  linarith
example (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : Real.log (x * y ^ 3) = 1) (h₂ : Real.log (x ^ 2 * y) = 1) : (Real.log (x * y) = (3 / 5)) := @DtrGoal x y h₀ h₁ h₂
#print axioms DtrGoal
end S2Run_M124_prefix_3_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M124_prefix_3_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M124_prefix_3_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M124_prefix_3_4_full
theorem DtrGoal (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : Real.log (x * y ^ 3) = 1) (h₂ : Real.log (x ^ 2 * y) = 1) : Real.log (x * y) = (3 / 5) := by
  have hx : x ≠ 0 := ne_of_gt h₀.1
  have hy : y ≠ 0 := ne_of_gt h₀.2
  rw [Real.log_mul hx (pow_ne_zero 3 hy), Real.log_pow] at h₁
  rw [Real.log_mul (pow_ne_zero 2 hx) hy, Real.log_pow] at h₂
  rw [Real.log_mul hx hy]
  linear_combination (1 / 5 : ℝ) * h₁ + (2 / 5 : ℝ) * h₂
example (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : Real.log (x * y ^ 3) = 1) (h₂ : Real.log (x ^ 2 * y) = 1) : (Real.log (x * y) = (3 / 5)) := @DtrGoal x y h₀ h₁ h₂
#print axioms DtrGoal
end S2Run_M124_prefix_3_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M124_prefix_3_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M124_prefix_3_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M136_prefix_2_1_lemma
theorem DtrLemma21 (f : ℝ → ℝ) (h₀ : ∀ x < -5, f x = x ^ 2 + 5) (h₁ : ∀ x ≥ -5, f x = 3 * x - 8) (h₂ : Fintype (f ⁻¹' {10})) : ∀ x, f x = 10 ↔ x = 6 := by
  intro x
  by_cases hneg : x < -5
  · rw [h₀ x hneg]
    constructor
    · intro hx
      have hp : 0 < (-x - 5) * (-x + 5) := by
        apply mul_pos <;> linarith
      nlinarith
    · intro hx
      subst x
      norm_num at hneg
  · rw [h₁ x (le_of_not_gt hneg)]
    constructor <;> intro hx <;> linarith
example (f : ℝ → ℝ) (h₀ : ∀ x < -5, f x = x ^ 2 + 5) (h₁ : ∀ x ≥ -5, f x = 3 * x - 8) (h₂ : Fintype (f ⁻¹' {10})) : (∀ x, f x = 10 ↔ x = 6) := @DtrLemma21 f h₀ h₁ h₂
#print axioms DtrLemma21
end S2Run_M136_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M136_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M136_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M136_prefix_2_1_full
theorem DtrGoal (f : ℝ → ℝ) (h₀ : ∀ x < -5, f x = x ^ 2 + 5) (h₁ : ∀ x ≥ -5, f x = 3 * x - 8) (h₂ : Fintype (f ⁻¹' {10})) : ∑ k ∈ (f ⁻¹' {10}).toFinset, k = (6) := by
  have hset : (f ⁻¹' {10}).toFinset = {6} := by
    ext x
    simp only [Set.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.mem_singleton]
    by_cases hneg : x < -5
    · rw [h₀ x hneg]
      constructor
      · intro hx
        have hp : 0 < (-x - 5) * (-x + 5) := by
          apply mul_pos <;> linarith
        nlinarith
      · intro hx
        subst x
        norm_num at hneg
    · rw [h₁ x (le_of_not_gt hneg)]
      constructor <;> intro hx <;> linarith
  rw [hset]
  simp
example (f : ℝ → ℝ) (h₀ : ∀ x < -5, f x = x ^ 2 + 5) (h₁ : ∀ x ≥ -5, f x = 3 * x - 8) (h₂ : Fintype (f ⁻¹' {10})) : (∑ k ∈ (f ⁻¹' {10}).toFinset, k = (6)) := @DtrGoal f h₀ h₁ h₂
#print axioms DtrGoal
end S2Run_M136_prefix_2_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M136_prefix_2_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M136_prefix_2_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M136_prefix_2_2_lemma
theorem DtrLemma22 (f : ℝ → ℝ) (h₀ : ∀ x < -5, f x = x ^ 2 + 5) (h₁ : ∀ x ≥ -5, f x = 3 * x - 8) (h₂ : Fintype (f ⁻¹' {10})) : (f ⁻¹' {10}) = {6} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro hx
    by_cases h : x < -5
    · rw [h₀ x h] at hx
      nlinarith [sq_nonneg (x + 5)]
    · rw [h₁ x (le_of_not_gt h)] at hx
      linarith
  · intro hx
    subst x
    norm_num [h₁ 6 (by norm_num)]
example (f : ℝ → ℝ) (h₀ : ∀ x < -5, f x = x ^ 2 + 5) (h₁ : ∀ x ≥ -5, f x = 3 * x - 8) (h₂ : Fintype (f ⁻¹' {10})) : ((f ⁻¹' {10}) = {6}) := @DtrLemma22 f h₀ h₁ h₂
#print axioms DtrLemma22
end S2Run_M136_prefix_2_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M136_prefix_2_2_lemma.DtrLemma22".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M136_prefix_2_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M136_prefix_2_2_full
theorem DtrGoal (f : ℝ → ℝ) (h₀ : ∀ x < -5, f x = x ^ 2 + 5) (h₁ : ∀ x ≥ -5, f x = 3 * x - 8) (h₂ : Fintype (f ⁻¹' {10})) : ∑ k ∈ (f ⁻¹' {10}).toFinset, k = (6) := by
  have hs : f ⁻¹' {10} = {6} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_cases h : x < -5
      · rw [h₀ x h] at hx
        nlinarith [sq_nonneg (x + 5)]
      · rw [h₁ x (le_of_not_gt h)] at hx
        linarith
    · intro hx
      subst x
      norm_num [h₁ 6 (by norm_num)]
  have hf : (f ⁻¹' {10}).toFinset = {6} := by
    ext x
    simp [hs]
  simp [hf]
example (f : ℝ → ℝ) (h₀ : ∀ x < -5, f x = x ^ 2 + 5) (h₁ : ∀ x ≥ -5, f x = 3 * x - 8) (h₂ : Fintype (f ⁻¹' {10})) : (∑ k ∈ (f ⁻¹' {10}).toFinset, k = (6)) := @DtrGoal f h₀ h₁ h₂
#print axioms DtrGoal
end S2Run_M136_prefix_2_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M136_prefix_2_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M136_prefix_2_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M136_prefix_3_1_full
theorem DtrGoal (f : ℝ → ℝ) (h₀ : ∀ x < -5, f x = x ^ 2 + 5) (h₁ : ∀ x ≥ -5, f x = 3 * x - 8) (h₂ : Fintype (f ⁻¹' {10})) : ∑ k ∈ (f ⁻¹' {10}).toFinset, k = (6) := by
  have hset : (f ⁻¹' {10}).toFinset = {6} := by
    ext x
    simp only [Set.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.mem_singleton]
    by_cases hneg : x < -5
    · rw [h₀ x hneg]
      constructor
      · intro hx
        have hp : 0 < (-x - 5) * (-x + 5) := by
          apply mul_pos <;> linarith
        nlinarith
      · intro hx
        subst x
        norm_num at hneg
    · rw [h₁ x (le_of_not_gt hneg)]
      constructor <;> intro hx <;> linarith
  rw [hset]
  simp
example (f : ℝ → ℝ) (h₀ : ∀ x < -5, f x = x ^ 2 + 5) (h₁ : ∀ x ≥ -5, f x = 3 * x - 8) (h₂ : Fintype (f ⁻¹' {10})) : (∑ k ∈ (f ⁻¹' {10}).toFinset, k = (6)) := @DtrGoal f h₀ h₁ h₂
#print axioms DtrGoal
end S2Run_M136_prefix_3_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M136_prefix_3_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M136_prefix_3_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M136_prefix_3_2_lemma
theorem DtrLemma32 (f : ℝ → ℝ) (h₀ : ∀ x < -5, f x = x ^ 2 + 5) (h₁ : ∀ x ≥ -5, f x = 3 * x - 8) (h₂ : Fintype (f ⁻¹' {10})) : (f ⁻¹' {10}).toFinset = {6} := by
  have hs : f ⁻¹' {10} = {6} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_cases h : x < -5
      · rw [h₀ x h] at hx
        nlinarith [sq_nonneg (x + 5)]
      · rw [h₁ x (le_of_not_gt h)] at hx
        linarith
    · intro hx
      subst x
      norm_num [h₁ 6 (by norm_num)]
  ext x
  simp [hs]
example (f : ℝ → ℝ) (h₀ : ∀ x < -5, f x = x ^ 2 + 5) (h₁ : ∀ x ≥ -5, f x = 3 * x - 8) (h₂ : Fintype (f ⁻¹' {10})) : ((f ⁻¹' {10}).toFinset = {6}) := @DtrLemma32 f h₀ h₁ h₂
#print axioms DtrLemma32
end S2Run_M136_prefix_3_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M136_prefix_3_2_lemma.DtrLemma32".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M136_prefix_3_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M136_prefix_3_2_full
theorem DtrGoal (f : ℝ → ℝ) (h₀ : ∀ x < -5, f x = x ^ 2 + 5) (h₁ : ∀ x ≥ -5, f x = 3 * x - 8) (h₂ : Fintype (f ⁻¹' {10})) : ∑ k ∈ (f ⁻¹' {10}).toFinset, k = (6) := by
  have hs : f ⁻¹' {10} = {6} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_cases h : x < -5
      · rw [h₀ x h] at hx
        nlinarith [sq_nonneg (x + 5)]
      · rw [h₁ x (le_of_not_gt h)] at hx
        linarith
    · intro hx
      subst x
      norm_num [h₁ 6 (by norm_num)]
  have hf : (f ⁻¹' {10}).toFinset = {6} := by
    ext x
    simp [hs]
  simp [hf]
example (f : ℝ → ℝ) (h₀ : ∀ x < -5, f x = x ^ 2 + 5) (h₁ : ∀ x ≥ -5, f x = 3 * x - 8) (h₂ : Fintype (f ⁻¹' {10})) : (∑ k ∈ (f ⁻¹' {10}).toFinset, k = (6)) := @DtrGoal f h₀ h₁ h₂
#print axioms DtrGoal
end S2Run_M136_prefix_3_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M136_prefix_3_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M136_prefix_3_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M136_prefix_3_3_lemma
theorem DtrLemma33 (f : ℝ → ℝ) (h₀ : ∀ x < -5, f x = x ^ 2 + 5) (h₁ : ∀ x ≥ -5, f x = 3 * x - 8) (h₂ : Fintype (f ⁻¹' {10})) : ∀ x, x ∈ (f ⁻¹' {10}).toFinset ↔ f x = 10 := by
  letI := h₂
  intro x
  simp [Set.Finite.mem_toFinset]
example (f : ℝ → ℝ) (h₀ : ∀ x < -5, f x = x ^ 2 + 5) (h₁ : ∀ x ≥ -5, f x = 3 * x - 8) (h₂ : Fintype (f ⁻¹' {10})) : (∀ x, x ∈ (f ⁻¹' {10}).toFinset ↔ f x = 10) := @DtrLemma33 f h₀ h₁ h₂
#print axioms DtrLemma33
end S2Run_M136_prefix_3_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M136_prefix_3_3_lemma.DtrLemma33".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M136_prefix_3_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M136_prefix_3_3_full
theorem DtrGoal (f : ℝ → ℝ) (h₀ : ∀ x < -5, f x = x ^ 2 + 5) (h₁ : ∀ x ≥ -5, f x = 3 * x - 8) (h₂ : Fintype (f ⁻¹' {10})) : ∑ k ∈ (f ⁻¹' {10}).toFinset, k = (6) := by
  classical
    letI := h₂
    have hm : ∀ x, x ∈ (f ⁻¹' {10}).toFinset ↔ f x = 10 := by
      intro x
      simp [Set.Finite.mem_toFinset]
    have hs : (f ⁻¹' {10}).toFinset = {6} := by
      ext x
      rw [hm, Finset.mem_singleton]
      constructor
      · intro hx
        by_cases h : x < -5
        · rw [h₀ x h] at hx
          nlinarith [sq_nonneg (x + 5)]
        · rw [h₁ x (le_of_not_gt h)] at hx
          linarith
      · intro hx
        subst x
        rw [h₁ 6 (by norm_num)]
        norm_num
    rw [hs]
    simp
example (f : ℝ → ℝ) (h₀ : ∀ x < -5, f x = x ^ 2 + 5) (h₁ : ∀ x ≥ -5, f x = 3 * x - 8) (h₂ : Fintype (f ⁻¹' {10})) : (∑ k ∈ (f ⁻¹' {10}).toFinset, k = (6)) := @DtrGoal f h₀ h₁ h₂
#print axioms DtrGoal
end S2Run_M136_prefix_3_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M136_prefix_3_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M136_prefix_3_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0426_prefix_1_3_lemma
theorem DtrLemma13 {f : ℝ → ℝ} (hf : ∃ a b, ∀ x, f x = a * b ^ x) (hf1 : f 1 = 10) (hf2 : f 2 = 20) (hf3 : f 3 = 40) (hf4 : f 4 = 80) : ∀ a b : ℝ, a * b = 10 → a * b ^ 2 = 20 → b = 2 := by
  intro a b h1 h2
  have h : a * b ^ 2 = 10 * b := by
    calc
      a * b ^ 2 = (a * b) * b := by ring
      _ = 10 * b := by rw [h1]
  linarith
example {f : ℝ → ℝ} (hf : ∃ a b, ∀ x, f x = a * b ^ x) (hf1 : f 1 = 10) (hf2 : f 2 = 20) (hf3 : f 3 = 40) (hf4 : f 4 = 80) : (∀ a b : ℝ, a * b = 10 → a * b ^ 2 = 20 → b = 2) := @DtrLemma13 f hf hf1 hf2 hf3 hf4
#print axioms DtrLemma13
end S2Run_F0426_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0426_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0426_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0426_prefix_1_4_lemma
theorem DtrLemma14 {f : ℝ → ℝ} (hf : ∃ a b, ∀ x, f x = a * b ^ x) (hf1 : f 1 = 10) (hf2 : f 2 = 20) (hf3 : f 3 = 40) (hf4 : f 4 = 80) : ∀ a b : ℝ, a * b = 10 → a * b ^ 2 = 20 → b = 2 := by
  intro a b h1 h2
  have h : b * (a * b) = a * b ^ 2 := by ring
  rw [h1, h2] at h
  linarith
example {f : ℝ → ℝ} (hf : ∃ a b, ∀ x, f x = a * b ^ x) (hf1 : f 1 = 10) (hf2 : f 2 = 20) (hf3 : f 3 = 40) (hf4 : f 4 = 80) : (∀ a b : ℝ, a * b = 10 → a * b ^ 2 = 20 → b = 2) := @DtrLemma14 f hf hf1 hf2 hf3 hf4
#print axioms DtrLemma14
end S2Run_F0426_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0426_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0426_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0426_prefix_2_3_lemma
theorem DtrLemma23 {f : ℝ → ℝ} (hf : ∃ a b, ∀ x, f x = a * b ^ x) (hf1 : f 1 = 10) (hf2 : f 2 = 20) (hf3 : f 3 = 40) (hf4 : f 4 = 80) : ∀ a b : ℝ, a * b = 10 → a * b ^ 2 = 20 → b = 2 := by
  intro a b h1 h2
  have hh : a * b ^ 2 = 10 * b := by
    calc
      a * b ^ 2 = (a * b) * b := by ring
      _ = 10 * b := by rw [h1]
  linarith
example {f : ℝ → ℝ} (hf : ∃ a b, ∀ x, f x = a * b ^ x) (hf1 : f 1 = 10) (hf2 : f 2 = 20) (hf3 : f 3 = 40) (hf4 : f 4 = 80) : (∀ a b : ℝ, a * b = 10 → a * b ^ 2 = 20 → b = 2) := @DtrLemma23 f hf hf1 hf2 hf3 hf4
#print axioms DtrLemma23
end S2Run_F0426_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0426_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0426_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0426_prefix_2_3_full
theorem DtrGoal {f : ℝ → ℝ} (hf : ∃ a b, ∀ x, f x = a * b ^ x) (hf1 : f 1 = 10) (hf2 : f 2 = 20) (hf3 : f 3 = 40) (hf4 : f 4 = 80) : ∀ x, f x = 5 * 2 ^ x := by
  rcases hf with ⟨a, b, h⟩
  have h1 : a * b = 10 := by
    rw [h] at hf1
    simpa using hf1
  have h2 : a * b ^ 2 = 20 := by
    rw [h] at hf2
    simpa [pow_succ] using hf2
  have hb : b = 2 := by
    have hh : a * b ^ 2 = 10 * b := by
      calc
        a * b ^ 2 = (a * b) * b := by ring
        _ = 10 * b := by rw [h1]
    linarith
  have ha : a = 5 := by rw [hb] at h1; linarith
  intro x
  rw [h x, ha, hb]
example {f : ℝ → ℝ} (hf : ∃ a b, ∀ x, f x = a * b ^ x) (hf1 : f 1 = 10) (hf2 : f 2 = 20) (hf3 : f 3 = 40) (hf4 : f 4 = 80) : (∀ x, f x = 5 * 2 ^ x) := @DtrGoal f hf hf1 hf2 hf3 hf4
#print axioms DtrGoal
end S2Run_F0426_prefix_2_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0426_prefix_2_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0426_prefix_2_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0426_prefix_2_4_lemma
theorem DtrLemma24 {f : ℝ → ℝ} (hf : ∃ a b, ∀ x, f x = a * b ^ x) (hf1 : f 1 = 10) (hf2 : f 2 = 20) (hf3 : f 3 = 40) (hf4 : f 4 = 80) : ∀ a b : ℝ, a * b = 10 → a * b ^ 2 = 20 → a = 5 := by
  intro a b h1 h2
  have hb : b = 2 := by
    have h : b * (a * b) = a * b ^ 2 := by ring
    rw [h1, h2] at h
    linarith
  rw [hb] at h1
  norm_num at h1
  linarith
example {f : ℝ → ℝ} (hf : ∃ a b, ∀ x, f x = a * b ^ x) (hf1 : f 1 = 10) (hf2 : f 2 = 20) (hf3 : f 3 = 40) (hf4 : f 4 = 80) : (∀ a b : ℝ, a * b = 10 → a * b ^ 2 = 20 → a = 5) := @DtrLemma24 f hf hf1 hf2 hf3 hf4
#print axioms DtrLemma24
end S2Run_F0426_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0426_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0426_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0426_prefix_3_1_lemma
theorem DtrLemma31 {f : ℝ → ℝ} (hf : ∃ a b, ∀ x, f x = a * b ^ x) (hf1 : f 1 = 10) (hf2 : f 2 = 20) (hf3 : f 3 = 40) (hf4 : f 4 = 80) : ∀ a b : ℝ, a * b = 10 → a * b ^ 2 = 20 → a * b ^ 3 = 40 := by
  intro a b h1 h2
  have hb : b = 2 := by
    have h2' : (a * b) * b = 20 := by simpa [pow_two, mul_assoc] using h2
    rw [h1] at h2'
    linarith
  rw [hb]
  nlinarith
example {f : ℝ → ℝ} (hf : ∃ a b, ∀ x, f x = a * b ^ x) (hf1 : f 1 = 10) (hf2 : f 2 = 20) (hf3 : f 3 = 40) (hf4 : f 4 = 80) : (∀ a b : ℝ, a * b = 10 → a * b ^ 2 = 20 → a * b ^ 3 = 40) := @DtrLemma31 f hf hf1 hf2 hf3 hf4
#print axioms DtrLemma31
end S2Run_F0426_prefix_3_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0426_prefix_3_1_lemma.DtrLemma31".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0426_prefix_3_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0426_prefix_3_1_full
theorem DtrGoal {f : ℝ → ℝ} (hf : ∃ a b, ∀ x, f x = a * b ^ x) (hf1 : f 1 = 10) (hf2 : f 2 = 20) (hf3 : f 3 = 40) (hf4 : f 4 = 80) : ∀ x, f x = 5 * 2 ^ x := by
  rcases hf with ⟨a, b, hf⟩
  rw [hf 1] at hf1
  rw [hf 2] at hf2
  have h1 : a * b = 10 := by simpa using hf1
  have h2' : a * b ^ 2 = 20 := by simpa using hf2
  have hb : b = 2 := by
    have h2'' : (a * b) * b = 20 := by simpa [pow_two, mul_assoc] using h2'
    rw [h1] at h2''
    linarith
  have ha : a = 5 := by
    rw [hb] at h1
    linarith
  intro x
  rw [hf x, ha, hb]
example {f : ℝ → ℝ} (hf : ∃ a b, ∀ x, f x = a * b ^ x) (hf1 : f 1 = 10) (hf2 : f 2 = 20) (hf3 : f 3 = 40) (hf4 : f 4 = 80) : (∀ x, f x = 5 * 2 ^ x) := @DtrGoal f hf hf1 hf2 hf3 hf4
#print axioms DtrGoal
end S2Run_F0426_prefix_3_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0426_prefix_3_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0426_prefix_3_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0426_prefix_3_3_lemma
theorem DtrLemma33 {f : ℝ → ℝ} (hf : ∃ a b, ∀ x, f x = a * b ^ x) (hf1 : f 1 = 10) (hf2 : f 2 = 20) (hf3 : f 3 = 40) (hf4 : f 4 = 80) : ∀ a b : ℝ, a * b = 10 → a * b ^ 2 = 20 → a = 5 := by
  intro a b h1 h2
  have hb : b = 2 := by
    have hh : a * b ^ 2 = 10 * b := by
      calc
        a * b ^ 2 = (a * b) * b := by ring
        _ = 10 * b := by rw [h1]
    linarith
  rw [hb] at h1
  linarith
example {f : ℝ → ℝ} (hf : ∃ a b, ∀ x, f x = a * b ^ x) (hf1 : f 1 = 10) (hf2 : f 2 = 20) (hf3 : f 3 = 40) (hf4 : f 4 = 80) : (∀ a b : ℝ, a * b = 10 → a * b ^ 2 = 20 → a = 5) := @DtrLemma33 f hf hf1 hf2 hf3 hf4
#print axioms DtrLemma33
end S2Run_F0426_prefix_3_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0426_prefix_3_3_lemma.DtrLemma33".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0426_prefix_3_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0426_prefix_3_3_full
theorem DtrGoal {f : ℝ → ℝ} (hf : ∃ a b, ∀ x, f x = a * b ^ x) (hf1 : f 1 = 10) (hf2 : f 2 = 20) (hf3 : f 3 = 40) (hf4 : f 4 = 80) : ∀ x, f x = 5 * 2 ^ x := by
  rcases hf with ⟨a, b, h⟩
  have h1 : a * b = 10 := by
    rw [h] at hf1
    simpa using hf1
  have h2 : a * b ^ 2 = 20 := by
    rw [h] at hf2
    simpa [pow_succ] using hf2
  have hb : b = 2 := by
    have hh : a * b ^ 2 = 10 * b := by
      calc
        a * b ^ 2 = (a * b) * b := by ring
        _ = 10 * b := by rw [h1]
    linarith
  have ha : a = 5 := by
    rw [hb] at h1
    linarith
  intro x
  rw [h x, ha, hb]
example {f : ℝ → ℝ} (hf : ∃ a b, ∀ x, f x = a * b ^ x) (hf1 : f 1 = 10) (hf2 : f 2 = 20) (hf3 : f 3 = 40) (hf4 : f 4 = 80) : (∀ x, f x = 5 * 2 ^ x) := @DtrGoal f hf hf1 hf2 hf3 hf4
#print axioms DtrGoal
end S2Run_F0426_prefix_3_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0426_prefix_3_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0426_prefix_3_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M167_prefix_1_2_lemma
theorem DtrLemma12 (x : ℝ) (h₀ : 1 < x) (h₁ : Real.logb 2 (Real.logb 8 x) = Real.logb 8 (Real.logb 2 x)) : Real.log (Real.log x) = Real.log (3 * Real.sqrt 3 * Real.log 2) := by
  have hx : 0 < Real.log x := Real.log_pos h₀
  have h2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h8 : Real.log 8 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h8e : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  unfold Real.logb at h₁
  rw [Real.log_div hx.ne' h8, Real.log_div hx.ne' h2, h8e,
    Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) h2] at h₁
  have he : Real.log (Real.log x) = Real.log (3 * Real.sqrt 3 * Real.log 2) := by
    rw [Real.log_mul (by positivity : (3 * Real.sqrt 3 : ℝ) ≠ 0) h2,
      Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity : Real.sqrt 3 ≠ 0),
      Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    field_simp [h2] at h₁
    linarith
  exact he
example (x : ℝ) (h₀ : 1 < x) (h₁ : Real.logb 2 (Real.logb 8 x) = Real.logb 8 (Real.logb 2 x)) : (Real.log (Real.log x) = Real.log (3 * Real.sqrt 3 * Real.log 2)) := @DtrLemma12 x h₀ h₁
#print axioms DtrLemma12
end S2Run_M167_prefix_1_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M167_prefix_1_2_lemma.DtrLemma12".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M167_prefix_1_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M167_prefix_1_2_full
theorem DtrGoal (x : ℝ) (h₀ : 1 < x) (h₁ : Real.logb 2 (Real.logb 8 x) = Real.logb 8 (Real.logb 2 x)) : Real.logb 2 x ^ 2 = (27) := by
  have hx : 0 < Real.log x := Real.log_pos h₀
  have h2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h8 : Real.log 8 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h8e : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  unfold Real.logb at h₁ ⊢
  rw [Real.log_div hx.ne' h8, Real.log_div hx.ne' h2, h8e,
    Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) h2] at h₁
  have he : Real.log (Real.log x) = Real.log (3 * Real.sqrt 3 * Real.log 2) := by
    rw [Real.log_mul (by positivity : (3 * Real.sqrt 3 : ℝ) ≠ 0) h2,
      Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity : Real.sqrt 3 ≠ 0),
      Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    field_simp [h2] at h₁
    linarith
  have hp : 0 < 3 * Real.sqrt 3 * Real.log 2 := by positivity
  have hy : Real.log x = 3 * Real.sqrt 3 * Real.log 2 := by
    have hh := congrArg Real.exp he
    rwa [Real.exp_log hx, Real.exp_log hp] at hh
  rw [hy]
  field_simp [h2]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
example (x : ℝ) (h₀ : 1 < x) (h₁ : Real.logb 2 (Real.logb 8 x) = Real.logb 8 (Real.logb 2 x)) : (Real.logb 2 x ^ 2 = (27)) := @DtrGoal x h₀ h₁
#print axioms DtrGoal
end S2Run_M167_prefix_1_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M167_prefix_1_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M167_prefix_1_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M167_prefix_2_1_lemma
theorem DtrLemma21 (x : ℝ) (h₀ : 1 < x) (h₁ : Real.logb 2 (Real.logb 8 x) = Real.logb 8 (Real.logb 2 x)) : Real.log 8 = 3 * Real.log 2 := by
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
  norm_num
example (x : ℝ) (h₀ : 1 < x) (h₁ : Real.logb 2 (Real.logb 8 x) = Real.logb 8 (Real.logb 2 x)) : (Real.log 8 = 3 * Real.log 2) := @DtrLemma21 x h₀ h₁
#print axioms DtrLemma21
end S2Run_M167_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M167_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M167_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M167_prefix_2_2_full
theorem DtrLemma12 (x : ℝ) (h₀ : 1 < x) (h₁ : Real.logb 2 (Real.logb 8 x) = Real.logb 8 (Real.logb 2 x)) : Real.log (Real.log x) = Real.log (3 * Real.sqrt 3 * Real.log 2) := by
  have hx : 0 < Real.log x := Real.log_pos h₀
  have h2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h8 : Real.log 8 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h8e : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  unfold Real.logb at h₁
  rw [Real.log_div hx.ne' h8, Real.log_div hx.ne' h2, h8e,
    Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) h2] at h₁
  have he : Real.log (Real.log x) = Real.log (3 * Real.sqrt 3 * Real.log 2) := by
    rw [Real.log_mul (by positivity : (3 * Real.sqrt 3 : ℝ) ≠ 0) h2,
      Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity : Real.sqrt 3 ≠ 0),
      Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    field_simp [h2] at h₁
    linarith
  exact he
theorem DtrGoal (x : ℝ) (h₀ : 1 < x) (h₁ : Real.logb 2 (Real.logb 8 x) = Real.logb 8 (Real.logb 2 x)) : Real.logb 2 x ^ 2 = (27) := by
  have hx : 0 < Real.log x := Real.log_pos h₀
  have h2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hy : Real.log x = 3 * Real.sqrt 3 * Real.log 2 := by
    have he := (@DtrLemma12 x h₀ h₁)
    have hp : 0 < 3 * Real.sqrt 3 * Real.log 2 := by positivity
    have hh := congrArg Real.exp he
    rwa [Real.exp_log hx, Real.exp_log hp] at hh
  unfold Real.logb
  rw [hy]
  field_simp [h2]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
example (x : ℝ) (h₀ : 1 < x) (h₁ : Real.logb 2 (Real.logb 8 x) = Real.logb 8 (Real.logb 2 x)) : (Real.logb 2 x ^ 2 = (27)) := @DtrGoal x h₀ h₁
#print axioms DtrGoal
end S2Run_M167_prefix_2_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M167_prefix_2_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M167_prefix_2_2_full.DtrLemma12".toName]
  logInfo ("S2PASS/M167_prefix_2_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M167_prefix_3_2_lemma
theorem DtrLemma12 (x : ℝ) (h₀ : 1 < x) (h₁ : Real.logb 2 (Real.logb 8 x) = Real.logb 8 (Real.logb 2 x)) : Real.log (Real.log x) = Real.log (3 * Real.sqrt 3 * Real.log 2) := by
  have hx : 0 < Real.log x := Real.log_pos h₀
  have h2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h8 : Real.log 8 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h8e : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  unfold Real.logb at h₁
  rw [Real.log_div hx.ne' h8, Real.log_div hx.ne' h2, h8e,
    Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) h2] at h₁
  have he : Real.log (Real.log x) = Real.log (3 * Real.sqrt 3 * Real.log 2) := by
    rw [Real.log_mul (by positivity : (3 * Real.sqrt 3 : ℝ) ≠ 0) h2,
      Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity : Real.sqrt 3 ≠ 0),
      Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    field_simp [h2] at h₁
    linarith
  exact he
theorem DtrLemma32 (x : ℝ) (h₀ : 1 < x) (h₁ : Real.logb 2 (Real.logb 8 x) = Real.logb 8 (Real.logb 2 x)) : Real.log x = 3 * Real.sqrt 3 * Real.log 2 := by
  have hx : 0 < Real.log x := Real.log_pos h₀
  have hp : 0 < 3 * Real.sqrt 3 * Real.log 2 := by positivity
  have hh := congrArg Real.exp (@DtrLemma12 x h₀ h₁)
  rwa [Real.exp_log hx, Real.exp_log hp] at hh
example (x : ℝ) (h₀ : 1 < x) (h₁ : Real.logb 2 (Real.logb 8 x) = Real.logb 8 (Real.logb 2 x)) : (Real.log x = 3 * Real.sqrt 3 * Real.log 2) := @DtrLemma32 x h₀ h₁
#print axioms DtrLemma32
end S2Run_M167_prefix_3_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M167_prefix_3_2_lemma.DtrLemma32".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M167_prefix_3_2_lemma.DtrLemma12".toName]
  logInfo ("S2PASS/M167_prefix_3_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M167_prefix_3_2_full
theorem DtrLemma12 (x : ℝ) (h₀ : 1 < x) (h₁ : Real.logb 2 (Real.logb 8 x) = Real.logb 8 (Real.logb 2 x)) : Real.log (Real.log x) = Real.log (3 * Real.sqrt 3 * Real.log 2) := by
  have hx : 0 < Real.log x := Real.log_pos h₀
  have h2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h8 : Real.log 8 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h8e : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  unfold Real.logb at h₁
  rw [Real.log_div hx.ne' h8, Real.log_div hx.ne' h2, h8e,
    Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) h2] at h₁
  have he : Real.log (Real.log x) = Real.log (3 * Real.sqrt 3 * Real.log 2) := by
    rw [Real.log_mul (by positivity : (3 * Real.sqrt 3 : ℝ) ≠ 0) h2,
      Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity : Real.sqrt 3 ≠ 0),
      Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    field_simp [h2] at h₁
    linarith
  exact he
theorem DtrGoal (x : ℝ) (h₀ : 1 < x) (h₁ : Real.logb 2 (Real.logb 8 x) = Real.logb 8 (Real.logb 2 x)) : Real.logb 2 x ^ 2 = (27) := by
  have hx : 0 < Real.log x := Real.log_pos h₀
  have h2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hy : Real.log x = 3 * Real.sqrt 3 * Real.log 2 := by
    have hp : 0 < 3 * Real.sqrt 3 * Real.log 2 := by positivity
    have hh := congrArg Real.exp (@DtrLemma12 x h₀ h₁)
    rwa [Real.exp_log hx, Real.exp_log hp] at hh
  unfold Real.logb
  rw [hy]
  field_simp [h2]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
example (x : ℝ) (h₀ : 1 < x) (h₁ : Real.logb 2 (Real.logb 8 x) = Real.logb 8 (Real.logb 2 x)) : (Real.logb 2 x ^ 2 = (27)) := @DtrGoal x h₀ h₁
#print axioms DtrGoal
end S2Run_M167_prefix_3_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M167_prefix_3_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M167_prefix_3_2_full.DtrLemma12".toName]
  logInfo ("S2PASS/M167_prefix_3_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_prefix_1_1_lemma
theorem DtrLemma11 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : 1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4 := by
  have hz : 1 - Real.sin x ^ 2 - Real.cos x ^ 2 = 0 := by
    linarith [Real.sin_sq_add_cos_sq x]
  have hf : (1 + Real.cos x ^ 2 + Real.sin x ^ 4) -
      (1 + Real.sin x ^ 2 + Real.cos x ^ 4) =
      (Real.cos x ^ 2 - Real.sin x ^ 2) *
        (1 - Real.sin x ^ 2 - Real.cos x ^ 2) := by ring
  rw [hz, mul_zero] at hf
  linarith
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4) := @DtrLemma11 x h
#print axioms DtrLemma11
end S2Run_F2070_prefix_1_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_prefix_1_1_lemma.DtrLemma11".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_prefix_1_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_prefix_1_3_lemma
theorem DtrLemma13 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  exact Real.sin_sq_add_cos_sq x
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.sin x ^ 2 + Real.cos x ^ 2 = 1) := @DtrLemma13 x h
#print axioms DtrLemma13
end S2Run_F2070_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_prefix_1_4_lemma
theorem DtrLemma14 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  exact Real.sin_sq_add_cos_sq x
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.sin x ^ 2 + Real.cos x ^ 2 = 1) := @DtrLemma14 x h
#print axioms DtrLemma14
end S2Run_F2070_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_prefix_2_3_lemma
theorem DtrLemma23 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  exact Real.sin_sq_add_cos_sq x
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.sin x ^ 2 + Real.cos x ^ 2 = 1) := @DtrLemma23 x h
#print axioms DtrLemma23
end S2Run_F2070_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_prefix_3_3_lemma
theorem DtrLemma33 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  exact Real.sin_sq_add_cos_sq x
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.sin x ^ 2 + Real.cos x ^ 2 = 1) := @DtrLemma33 x h
#print axioms DtrLemma33
end S2Run_F2070_prefix_3_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_prefix_3_3_lemma.DtrLemma33".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_prefix_3_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_prefix_1_3_lemma
theorem DtrLemma13 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : a ^ 2 + k > 0 := by
  omega
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a ^ 2 + k > 0) := @DtrLemma13 a k h₀ h₁ h₂
#print axioms DtrLemma13
end S2Run_F4581_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4581_prefix_2_1_lemma
theorem DtrLemma21 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : (a : ℤ) - 1 = ((a - 1 : ℕ) : ℤ) := by
  omega
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : ((a : ℤ) - 1 = ((a - 1 : ℕ) : ℤ)) := @DtrLemma21 a k h₀ h₁ h₂
#print axioms DtrLemma21
end S2Run_F4581_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4581_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4581_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0688_prefix_1_1_lemma
theorem DtrLemma11 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : ∀ x c : ℝ, 0 ≤ x → 0 ≤ c → x * x * c ≤ ((2 * x + c) / 3) ^ 3 := by
  intro x c hx hc
  have h := mul_nonneg (sq_nonneg (x - c)) (show 0 ≤ 8 * x + c by positivity)
  nlinarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : (∀ x c : ℝ, 0 ≤ x → 0 ≤ c → x * x * c ≤ ((2 * x + c) / 3) ^ 3) := @DtrLemma11 a b c ha hb hc
#print axioms DtrLemma11
end S2Run_F0688_prefix_1_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0688_prefix_1_1_lemma.DtrLemma11".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0688_prefix_1_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0688_prefix_1_3_lemma
theorem DtrLemma13 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + 2 * y) ^ 3 - 27 * x * y ^ 2 = (x - y) ^ 2 * (x + 8 * y) := by
  intro x y hx hy
  have h : 0 ≤ (x - y) ^ 2 * (x + 8 * y) := mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + 2 * y) ^ 3 - 27 * x * y ^ 2 = (x - y) ^ 2 * (x + 8 * y)) := @DtrLemma13 a b c ha hb hc
#print axioms DtrLemma13
end S2Run_F0688_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0688_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0688_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0688_prefix_2_1_lemma
theorem DtrLemma21 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a * b) * Real.sqrt (a * b) = a * b := by
  intro a b ha hb
  have h := Real.sq_sqrt (mul_nonneg ha hb)
  nlinarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a * b) * Real.sqrt (a * b) = a * b) := @DtrLemma21 a b c ha hb hc
#print axioms DtrLemma21
end S2Run_F0688_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0688_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0688_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0688_prefix_2_1_full
theorem DtrGoal (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a + b + c - 3 * (a * b * c) ^ ((1 : ℝ) / 3) ≥ a + b - 2 * Real.sqrt (a * b) := by
  let x := Real.sqrt (a * b)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x * x = a * b := by
    dsimp [x]
    nlinarith [Real.sq_sqrt (show 0 ≤ a * b by positivity)]
  have hc0 : 0 ≤ c := le_of_lt hc
  have hcube : x * x * c ≤ ((2 * x + c) / 3) ^ 3 := by
    have h := mul_nonneg (sq_nonneg (x - c)) (show 0 ≤ 8 * x + c by positivity)
    nlinarith
  have hs : 0 ≤ (2 * x + c) / 3 := by positivity
  have hroot : (x * x * c) ^ ((1 : ℝ) / 3) ≤ (2 * x + c) / 3 := by
    calc
      (x * x * c) ^ ((1 : ℝ) / 3) ≤ (((2 * x + c) / 3) ^ 3) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) hcube (by norm_num)
      _ = (2 * x + c) / 3 := by
        rw [← Real.rpow_natCast ((2 * x + c) / 3) 3, ← Real.rpow_mul hs]
        norm_num
  have hprod : (a * b * c) ^ ((1 : ℝ) / 3) = (x * x * c) ^ ((1 : ℝ) / 3) := by
    rw [hx2]
  rw [hprod] at *
  dsimp [x] at hroot
  linarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : (a + b + c - 3 * (a * b * c) ^ ((1 : ℝ) / 3) ≥ a + b - 2 * Real.sqrt (a * b)) := @DtrGoal a b c ha hb hc
#print axioms DtrGoal
end S2Run_F0688_prefix_2_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0688_prefix_2_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0688_prefix_2_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0688_prefix_2_2_lemma
theorem DtrLemma22 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → ((a * b * c) ^ ((1 : ℝ) / 3)) ^ 3 = a * b * c := by
  intro a b c ha hb hc
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul (by positivity : 0 ≤ a * b * c)]
  norm_num
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → ((a * b * c) ^ ((1 : ℝ) / 3)) ^ 3 = a * b * c) := @DtrLemma22 a b c ha hb hc
#print axioms DtrLemma22
end S2Run_F0688_prefix_2_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0688_prefix_2_2_lemma.DtrLemma22".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0688_prefix_2_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0688_prefix_2_4_lemma
theorem DtrLemma24 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 0 ≤ 2 * Real.sqrt (a * b) + c - 3 * (a * b * c) ^ ((1 : ℝ) / 3) := by
  intro a b c ha hb hc
  let x := Real.sqrt (a * b)
  let t := (a * b * c) ^ ((1 : ℝ) / 3)
  have hx : 0 < x := Real.sqrt_pos.mpr (mul_pos ha hb)
  have ht : 0 < t := Real.rpow_pos_of_pos (mul_pos (mul_pos ha hb) hc) _
  have hx2 : x ^ 2 = a * b := Real.sq_sqrt (le_of_lt (mul_pos ha hb))
  have ht3 : t ^ 3 = a * b * c := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (mul_pos (mul_pos ha hb) hc))]
    norm_num
  have hrel : t ^ 3 = c * x ^ 2 := by rw [ht3, hx2]; ring
  have hfac : 0 ≤ (x - t) ^ 2 * (2 * x + t) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have heq : (x - t) ^ 2 * (2 * x + t) = x ^ 2 * (2 * x + c - 3 * t) := by
    nlinarith [hrel]
  have hmain : 0 ≤ 2 * x + c - 3 * t := by
    apply (mul_nonneg_iff_of_pos_right (sq_pos_of_pos hx)).mp
    rw [mul_comm]
    rw [← heq]
    exact hfac
  dsimp [x, t] at hmain ⊢
  exact hmain
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 0 ≤ 2 * Real.sqrt (a * b) + c - 3 * (a * b * c) ^ ((1 : ℝ) / 3)) := @DtrLemma24 a b c ha hb hc
#print axioms DtrLemma24
end S2Run_F0688_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0688_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0688_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0688_prefix_3_2_lemma
theorem DtrLemma32 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : ∀ c s : ℝ, (c + 8 * s) * (c - s) ^ 2 = (c + 2 * s) ^ 3 - 27 * c * s ^ 2 := by
  intro c s
  ring
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : (∀ c s : ℝ, (c + 8 * s) * (c - s) ^ 2 = (c + 2 * s) ^ 3 - 27 * c * s ^ 2) := @DtrLemma32 a b c ha hb hc
#print axioms DtrLemma32
end S2Run_F0688_prefix_3_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0688_prefix_3_2_lemma.DtrLemma32".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0688_prefix_3_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0688_prefix_3_2_full
theorem DtrGoal (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a + b + c - 3 * (a * b * c) ^ ((1 : ℝ) / 3) ≥ a + b - 2 * Real.sqrt (a * b) := by
  let x := (a * b * c) ^ ((1 : ℝ) / 3)
  let s := Real.sqrt (a * b)
  have hx : x ^ 3 = a * b * c := by
    dsimp [x]
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul (by positivity : 0 ≤ a * b * c)]
    norm_num
  have hs : s ^ 2 = a * b := by
    exact Real.sq_sqrt (by positivity)
  have hx0 : 0 ≤ x := by
    dsimp [x]
    positivity
  have hs0 : 0 ≤ s := by
    dsimp [s]
    positivity
  have hfactor : (c + 8 * s) * (c - s) ^ 2 =
      (c + 2 * s) ^ 3 - 27 * c * s ^ 2 := by
    ring
  have hnonneg : 0 ≤ (c + 8 * s) * (c - s) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg (c - s))
  have hcub : (3 * x) ^ 3 ≤ (c + 2 * s) ^ 3 := by
    rw [hfactor] at hnonneg
    nlinarith [hx, hs]
  have hA : 0 ≤ c + 2 * s := by positivity
  have hB : 0 ≤ 3 * x := by positivity
  change a + b + c - 3 * x ≥ a + b - 2 * s
  by_contra h
  have hlt : c + 2 * s < 3 * x := by linarith
  have hsq : 0 < (3 * x) ^ 2 + (3 * x) * (c + 2 * s) + (c + 2 * s) ^ 2 := by
    nlinarith [mul_nonneg hB hA, sq_nonneg (3 * x), sq_nonneg (c + 2 * s)]
  have hneg : (c + 2 * s - 3 * x) *
      ((3 * x) ^ 2 + (3 * x) * (c + 2 * s) + (c + 2 * s) ^ 2) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hsq
  nlinarith [hcub]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : (a + b + c - 3 * (a * b * c) ^ ((1 : ℝ) / 3) ≥ a + b - 2 * Real.sqrt (a * b)) := @DtrGoal a b c ha hb hc
#print axioms DtrGoal
end S2Run_F0688_prefix_3_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0688_prefix_3_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0688_prefix_3_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0688_prefix_3_3_full
theorem DtrLemma24 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 0 ≤ 2 * Real.sqrt (a * b) + c - 3 * (a * b * c) ^ ((1 : ℝ) / 3) := by
  intro a b c ha hb hc
  let x := Real.sqrt (a * b)
  let t := (a * b * c) ^ ((1 : ℝ) / 3)
  have hx : 0 < x := Real.sqrt_pos.mpr (mul_pos ha hb)
  have ht : 0 < t := Real.rpow_pos_of_pos (mul_pos (mul_pos ha hb) hc) _
  have hx2 : x ^ 2 = a * b := Real.sq_sqrt (le_of_lt (mul_pos ha hb))
  have ht3 : t ^ 3 = a * b * c := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (mul_pos (mul_pos ha hb) hc))]
    norm_num
  have hrel : t ^ 3 = c * x ^ 2 := by rw [ht3, hx2]; ring
  have hfac : 0 ≤ (x - t) ^ 2 * (2 * x + t) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have heq : (x - t) ^ 2 * (2 * x + t) = x ^ 2 * (2 * x + c - 3 * t) := by
    nlinarith [hrel]
  have hmain : 0 ≤ 2 * x + c - 3 * t := by
    apply (mul_nonneg_iff_of_pos_right (sq_pos_of_pos hx)).mp
    rw [mul_comm]
    rw [← heq]
    exact hfac
  dsimp [x, t] at hmain ⊢
  exact hmain
theorem DtrGoal (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a + b + c - 3 * (a * b * c) ^ ((1 : ℝ) / 3) ≥ a + b - 2 * Real.sqrt (a * b) := by
  have h := (@DtrLemma24 a b c ha hb hc) a b c ha hb hc
  linarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : (a + b + c - 3 * (a * b * c) ^ ((1 : ℝ) / 3) ≥ a + b - 2 * Real.sqrt (a * b)) := @DtrGoal a b c ha hb hc
#print axioms DtrGoal
end S2Run_F0688_prefix_3_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0688_prefix_3_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0688_prefix_3_3_full.DtrLemma24".toName]
  logInfo ("S2PASS/F0688_prefix_3_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0688_prefix_3_4_full
theorem DtrGoal (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a + b + c - 3 * (a * b * c) ^ ((1 : ℝ) / 3) ≥ a + b - 2 * Real.sqrt (a * b) := by
  let x := Real.sqrt (a * b)
  let t := (a * b * c) ^ ((1 : ℝ) / 3)
  have hx : 0 < x := Real.sqrt_pos.mpr (mul_pos ha hb)
  have ht : 0 < t := Real.rpow_pos_of_pos (mul_pos (mul_pos ha hb) hc) _
  have hx2 : x ^ 2 = a * b := Real.sq_sqrt (le_of_lt (mul_pos ha hb))
  have ht3 : t ^ 3 = a * b * c := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (mul_pos (mul_pos ha hb) hc))]
    norm_num
  have hrel : t ^ 3 = c * x ^ 2 := by rw [ht3, hx2]; ring
  have hfac : 0 ≤ (x - t) ^ 2 * (2 * x + t) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have heq : (x - t) ^ 2 * (2 * x + t) = x ^ 2 * (2 * x + c - 3 * t) := by
    nlinarith [hrel]
  have hmain : 0 ≤ 2 * x + c - 3 * t := by
    apply (mul_nonneg_iff_of_pos_right (sq_pos_of_pos hx)).mp
    rw [mul_comm]
    rw [← heq]
    exact hfac
  dsimp [x, t] at hmain ⊢
  linarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : (a + b + c - 3 * (a * b * c) ^ ((1 : ℝ) / 3) ≥ a + b - 2 * Real.sqrt (a * b)) := @DtrGoal a b c ha hb hc
#print axioms DtrGoal
end S2Run_F0688_prefix_3_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0688_prefix_3_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0688_prefix_3_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2006_prefix_1_1_lemma
theorem DtrLemma11 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1) : 7 / 27 - (1 + z ^ 2 - 2 * z ^ 3) / 4 = (3 * z - 1) ^ 2 * (6 * z + 1) / 108 := by
  ring
example (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1) : (7 / 27 - (1 + z ^ 2 - 2 * z ^ 3) / 4 = (3 * z - 1) ^ 2 * (6 * z + 1) / 108) := @DtrLemma11 x y z hx hy hz hsum
#print axioms DtrLemma11
end S2Run_F2006_prefix_1_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2006_prefix_1_1_lemma.DtrLemma11".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2006_prefix_1_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2006_prefix_1_3_lemma
theorem DtrLemma13 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1) : x ^ 3 + y ^ 3 + z ^ 3 + 3 * x * y * z ≥ x ^ 2 * y + x * y ^ 2 + y ^ 2 * z + y * z ^ 2 + z ^ 2 * x + z * x ^ 2 := by
  rcases le_total x y with hxy | hyx <;>
  rcases le_total y z with hyz | hzy <;>
  rcases le_total x z with hxz | hzx
  all_goals
    first
    | nlinarith [mul_nonneg (sq_nonneg (x - y)) (show 0 ≤ x + y - z by linarith),
        mul_nonneg hz (mul_nonneg (show 0 ≤ x - z by linarith) (show 0 ≤ y - z by linarith))]
    | nlinarith [mul_nonneg (sq_nonneg (x - z)) (show 0 ≤ x + z - y by linarith),
        mul_nonneg hy (mul_nonneg (show 0 ≤ x - y by linarith) (show 0 ≤ z - y by linarith))]
    | nlinarith [mul_nonneg (sq_nonneg (y - x)) (show 0 ≤ y + x - z by linarith),
        mul_nonneg hz (mul_nonneg (show 0 ≤ y - z by linarith) (show 0 ≤ x - z by linarith))]
    | nlinarith [mul_nonneg (sq_nonneg (y - z)) (show 0 ≤ y + z - x by linarith),
        mul_nonneg hx (mul_nonneg (show 0 ≤ y - x by linarith) (show 0 ≤ z - x by linarith))]
    | nlinarith [mul_nonneg (sq_nonneg (z - x)) (show 0 ≤ z + x - y by linarith),
        mul_nonneg hy (mul_nonneg (show 0 ≤ z - y by linarith) (show 0 ≤ x - y by linarith))]
    | nlinarith [mul_nonneg (sq_nonneg (z - y)) (show 0 ≤ z + y - x by linarith),
        mul_nonneg hx (mul_nonneg (show 0 ≤ z - x by linarith) (show 0 ≤ y - x by linarith))]
example (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1) : (x ^ 3 + y ^ 3 + z ^ 3 + 3 * x * y * z ≥ x ^ 2 * y + x * y ^ 2 + y ^ 2 * z + y * z ^ 2 + z ^ 2 * x + z * x ^ 2) := @DtrLemma13 x y z hx hy hz hsum
#print axioms DtrLemma13
end S2Run_F2006_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2006_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2006_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2006_prefix_1_4_lemma
theorem DtrLemma14 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1) : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → b ≤ a → c ≤ a → c ≤ b → 0 ≤ a ^ 3 + b ^ 3 + c ^ 3 + 3 * a * b * c - (a ^ 2 * b + a ^ 2 * c + b ^ 2 * a + b ^ 2 * c + c ^ 2 * a + c ^ 2 * b) := by
  intro a b c ha hb hc hab hac hbc
  have h1 : 0 ≤ (a - b) ^ 2 * (a + b - c) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have h2 : 0 ≤ c * (a - c) * (b - c) := by positivity
  nlinarith
example (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1) : (∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → b ≤ a → c ≤ a → c ≤ b → 0 ≤ a ^ 3 + b ^ 3 + c ^ 3 + 3 * a * b * c - (a ^ 2 * b + a ^ 2 * c + b ^ 2 * a + b ^ 2 * c + c ^ 2 * a + c ^ 2 * b)) := @DtrLemma14 x y z hx hy hz hsum
#print axioms DtrLemma14
end S2Run_F2006_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2006_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2006_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2006_prefix_2_1_lemma
theorem DtrLemma21 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1) : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x + y + z = 1 → z ≤ 1 / 2 → x * y + y * z + z * x - 2 * x * y * z ≤ 7 / 27 := by
  intro x y z hx hy hz hsum hz'
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hc : 0 ≤ 1 - 2 * z := by linarith
  have hm := mul_le_mul_of_nonneg_left hxy hc
  have hs : x + y = 1 - z := by linarith
  have he : x * y + y * z + z * x - 2 * x * y * z
      = (1 - 2 * z) * (x * y) + z * (1 - z) := by
    nlinarith [hsum]
  rw [he]
  rw [hs] at hm
  have hm' : (1 - 2 * z) * (x * y) + z * (1 - z) ≤
      (1 - 2 * z) * ((1 - z) ^ 2 / 4) + z * (1 - z) := by linarith
  have hfinal : (1 - 2 * z) * ((1 - z) ^ 2 / 4) + z * (1 - z)
      = (1 + z ^ 2 - 2 * z ^ 3) / 4 := by ring
  rw [hfinal] at hm'
  have hf : 0 ≤ (3 * z - 1) ^ 2 * (6 * z + 1) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith
example (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1) : (∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x + y + z = 1 → z ≤ 1 / 2 → x * y + y * z + z * x - 2 * x * y * z ≤ 7 / 27) := @DtrLemma21 x y z hx hy hz hsum
#print axioms DtrLemma21
end S2Run_F2006_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2006_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2006_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2006_prefix_2_1_full
theorem DtrGoal (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1) : x * y + y * z + z * x - 2 * x * y * z ≤ 7 / 27 := by
  by_cases hz' : z ≤ 1 / 2
  · have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
      nlinarith [sq_nonneg (x - y)]
    have hc : 0 ≤ 1 - 2 * z := by linarith
    have hm := mul_le_mul_of_nonneg_left hxy hc
    have hs : x + y = 1 - z := by linarith
    have he : x * y + y * z + z * x - 2 * x * y * z
        = (1 - 2 * z) * (x * y) + z * (1 - z) := by
      nlinarith [hsum]
    rw [he]
    rw [hs] at hm
    have hm' : (1 - 2 * z) * (x * y) + z * (1 - z) ≤
        (1 - 2 * z) * ((1 - z) ^ 2 / 4) + z * (1 - z) := by linarith
    have hfinal : (1 - 2 * z) * ((1 - z) ^ 2 / 4) + z * (1 - z)
        = (1 + z ^ 2 - 2 * z ^ 3) / 4 := by ring
    rw [hfinal] at hm'
    have hf : 0 ≤ (3 * z - 1) ^ 2 * (6 * z + 1) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith
  · have hc : 1 - 2 * z ≤ 0 := by linarith
    have hm : (1 - 2 * z) * (x * y) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc (mul_nonneg hx hy)
    have hs : x + y = 1 - z := by linarith
    have he : x * y + y * z + z * x - 2 * x * y * z
        = (1 - 2 * z) * (x * y) + z * (1 - z) := by
      nlinarith [hsum]
    rw [he]
    have hz1 : z ≤ 1 := by linarith
    nlinarith [mul_nonneg hz (sub_nonneg.mpr hz1)]
example (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1) : (x * y + y * z + z * x - 2 * x * y * z ≤ 7 / 27) := @DtrGoal x y z hx hy hz hsum
#print axioms DtrGoal
end S2Run_F2006_prefix_2_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2006_prefix_2_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2006_prefix_2_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2006_prefix_2_4_lemma
theorem DtrLemma24 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1) : x * y + y * z + z * x ≤ 1 / 3 := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
example (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1) : (x * y + y * z + z * x ≤ 1 / 3) := @DtrLemma24 x y z hx hy hz hsum
#print axioms DtrLemma24
end S2Run_F2006_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2006_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2006_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2006_prefix_3_2_full
theorem DtrLemma21 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1) : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x + y + z = 1 → z ≤ 1 / 2 → x * y + y * z + z * x - 2 * x * y * z ≤ 7 / 27 := by
  intro x y z hx hy hz hsum hz'
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hc : 0 ≤ 1 - 2 * z := by linarith
  have hm := mul_le_mul_of_nonneg_left hxy hc
  have hs : x + y = 1 - z := by linarith
  have he : x * y + y * z + z * x - 2 * x * y * z
      = (1 - 2 * z) * (x * y) + z * (1 - z) := by
    nlinarith [hsum]
  rw [he]
  rw [hs] at hm
  have hm' : (1 - 2 * z) * (x * y) + z * (1 - z) ≤
      (1 - 2 * z) * ((1 - z) ^ 2 / 4) + z * (1 - z) := by linarith
  have hfinal : (1 - 2 * z) * ((1 - z) ^ 2 / 4) + z * (1 - z)
      = (1 + z ^ 2 - 2 * z ^ 3) / 4 := by ring
  rw [hfinal] at hm'
  have hf : 0 ≤ (3 * z - 1) ^ 2 * (6 * z + 1) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith
theorem DtrGoal (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1) : x * y + y * z + z * x - 2 * x * y * z ≤ 7 / 27 := by
  by_cases hz' : z ≤ 1 / 2
  · exact (@DtrLemma21 x y z hx hy hz hsum) x y z hx hy hz hsum hz'
  · have hxy : x + y ≤ 1 / 2 := by linarith
    have hp : 0 ≤ x * y * (2 * z - 1) := mul_nonneg (mul_nonneg hx hy) (by linarith)
    have hz'' : 0 ≤ z * (1 / 2 - (x + y)) := mul_nonneg hz (by linarith)
    have hs : 0 ≤ (1 / 2 - (x + y)) ^ 2 := sq_nonneg _
    nlinarith
example (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1) : (x * y + y * z + z * x - 2 * x * y * z ≤ 7 / 27) := @DtrGoal x y z hx hy hz hsum
#print axioms DtrGoal
end S2Run_F2006_prefix_3_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2006_prefix_3_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2006_prefix_3_2_full.DtrLemma21".toName]
  logInfo ("S2PASS/F2006_prefix_3_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2006_prefix_3_4_lemma
theorem DtrLemma34 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1) : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x + y + z = 1 → 1 / 2 ≤ z → x * y + y * z + z * x - 2 * x * y * z ≤ 7 / 27 := by
  intro x y z hx hy hz hsum hz'
  have hs : x + y = 1 - z := by linarith
  have hxy : x * y * (1 - 2 * z) ≤ 0 := by
    have h₁ : 0 ≤ x * y := mul_nonneg hx hy
    have h₂ : 1 - 2 * z ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos h₁ h₂
  have hquad : z * (1 - z) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (z - (1 - z))]
  nlinarith
example (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1) : (∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x + y + z = 1 → 1 / 2 ≤ z → x * y + y * z + z * x - 2 * x * y * z ≤ 7 / 27) := @DtrLemma34 x y z hx hy hz hsum
#print axioms DtrLemma34
end S2Run_F2006_prefix_3_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2006_prefix_3_4_lemma.DtrLemma34".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2006_prefix_3_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2006_prefix_3_4_full
theorem DtrLemma21 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1) : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x + y + z = 1 → z ≤ 1 / 2 → x * y + y * z + z * x - 2 * x * y * z ≤ 7 / 27 := by
  intro x y z hx hy hz hsum hz'
  have hxy : x * y ≤ (x + y) ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - y)]
  have hc : 0 ≤ 1 - 2 * z := by linarith
  have hm := mul_le_mul_of_nonneg_left hxy hc
  have hs : x + y = 1 - z := by linarith
  have he : x * y + y * z + z * x - 2 * x * y * z
      = (1 - 2 * z) * (x * y) + z * (1 - z) := by
    nlinarith [hsum]
  rw [he]
  rw [hs] at hm
  have hm' : (1 - 2 * z) * (x * y) + z * (1 - z) ≤
      (1 - 2 * z) * ((1 - z) ^ 2 / 4) + z * (1 - z) := by linarith
  have hfinal : (1 - 2 * z) * ((1 - z) ^ 2 / 4) + z * (1 - z)
      = (1 + z ^ 2 - 2 * z ^ 3) / 4 := by ring
  rw [hfinal] at hm'
  have hf : 0 ≤ (3 * z - 1) ^ 2 * (6 * z + 1) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith
theorem DtrGoal (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1) : x * y + y * z + z * x - 2 * x * y * z ≤ 7 / 27 := by
  by_cases hz' : z ≤ 1 / 2
  · exact (@DtrLemma21 x y z hx hy hz hsum) x y z hx hy hz hsum hz'
  · have hs : x + y = 1 - z := by linarith
    have hxy : x * y * (1 - 2 * z) ≤ 0 := by
      have h₁ : 0 ≤ x * y := mul_nonneg hx hy
      have h₂ : 1 - 2 * z ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos h₁ h₂
    have hquad : z * (1 - z) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (z - (1 - z))]
    nlinarith
example (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1) : (x * y + y * z + z * x - 2 * x * y * z ≤ 7 / 27) := @DtrGoal x y z hx hy hz hsum
#print axioms DtrGoal
end S2Run_F2006_prefix_3_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2006_prefix_3_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2006_prefix_3_4_full.DtrLemma21".toName]
  logInfo ("S2PASS/F2006_prefix_3_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_prefix_1_1_lemma
theorem DtrLemma11 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y z : ℝ, 0 ≤ z → x + y + z ≤ 2 → 0 ≤ x → 0 ≤ y → x * y * (x + y) ≤ 2 := by
  intro x y z hz hsum hx hy
  have hs : 0 ≤ x + y := add_nonneg hx hy
  have hcube : (x + y) ^ 3 ≤ 8 := by
    have hp : 0 ≤ (2 - (x + y)) * ((x + y) ^ 2 + 2 * (x + y) + 4) :=
      mul_nonneg (by linarith) (by nlinarith [sq_nonneg (x + y)])
    nlinarith
  nlinarith [sq_nonneg (x - y)]
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y z : ℝ, 0 ≤ z → x + y + z ≤ 2 → 0 ≤ x → 0 ≤ y → x * y * (x + y) ≤ 2) := @DtrLemma11 a b c h₀ h₁ h₂
#print axioms DtrLemma11
end S2Run_F2351_prefix_1_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_prefix_1_1_lemma.DtrLemma11".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2351_prefix_1_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_prefix_1_3_lemma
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
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma13 a b c h₀ h₁ h₂
#print axioms DtrLemma13
end S2Run_F2351_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2351_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_prefix_2_1_lemma
theorem DtrLemma11 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y z : ℝ, 0 ≤ z → x + y + z ≤ 2 → 0 ≤ x → 0 ≤ y → x * y * (x + y) ≤ 2 := by
  intro x y z hz hsum hx hy
  have hs : 0 ≤ x + y := add_nonneg hx hy
  have hcube : (x + y) ^ 3 ≤ 8 := by
    have hp : 0 ≤ (2 - (x + y)) * ((x + y) ^ 2 + 2 * (x + y) + 4) :=
      mul_nonneg (by linarith) (by nlinarith [sq_nonneg (x + y)])
    nlinarith
  nlinarith [sq_nonneg (x - y)]
theorem DtrLemma21 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y z : ℝ, 0 ≤ z → x + y + z ≤ 2 → 0 ≤ x → 0 ≤ y → x * y * (x + y) ≤ 2 := by
  exact (@DtrLemma11 a b c h₀ h₁ h₂)
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y z : ℝ, 0 ≤ z → x + y + z ≤ 2 → 0 ≤ x → 0 ≤ y → x * y * (x + y) ≤ 2) := @DtrLemma21 a b c h₀ h₁ h₂
#print axioms DtrLemma21
end S2Run_F2351_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_prefix_2_1_lemma.DtrLemma11".toName]
  logInfo ("S2PASS/F2351_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_prefix_2_3_lemma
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
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → x * y * (x + y) ≤ 2) := @DtrLemma23 a b c h₀ h₁ h₂
#print axioms DtrLemma23
end S2Run_F2351_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2351_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2351_prefix_3_1_lemma
theorem DtrLemma11 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y z : ℝ, 0 ≤ z → x + y + z ≤ 2 → 0 ≤ x → 0 ≤ y → x * y * (x + y) ≤ 2 := by
  intro x y z hz hsum hx hy
  have hs : 0 ≤ x + y := add_nonneg hx hy
  have hcube : (x + y) ^ 3 ≤ 8 := by
    have hp : 0 ≤ (2 - (x + y)) * ((x + y) ^ 2 + 2 * (x + y) + 4) :=
      mul_nonneg (by linarith) (by nlinarith [sq_nonneg (x + y)])
    nlinarith
  nlinarith [sq_nonneg (x - y)]
theorem DtrLemma31 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : ∀ x y z : ℝ, (0 ≤ x ∧ x ≤ 2) → (0 ≤ y ∧ y ≤ 2) → (0 ≤ z ∧ z ≤ 2) → y ≤ x → z ≤ y → (x - y) * (y - z) * (x - z) ≤ 2 := by
  intro x y z hx hy hz hxy hyz
  have h := (@DtrLemma11 a b c h₀ h₁ h₂) (x - y) (y - z) z hz.1 (by linarith) (by linarith) (by linarith)
  convert h using 1 <;> ring
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : (∀ x y z : ℝ, (0 ≤ x ∧ x ≤ 2) → (0 ≤ y ∧ y ≤ 2) → (0 ≤ z ∧ z ≤ 2) → y ≤ x → z ≤ y → (x - y) * (y - z) * (x - z) ≤ 2) := @DtrLemma31 a b c h₀ h₁ h₂
#print axioms DtrLemma31
end S2Run_F2351_prefix_3_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2351_prefix_3_1_lemma.DtrLemma31".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2351_prefix_3_1_lemma.DtrLemma11".toName]
  logInfo ("S2PASS/F2351_prefix_3_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M043_prefix_1_2_lemma
theorem DtrLemma12 (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : x ^ 3 + y ^ 3 + z ^ 3 = (x + y + z + 6) * ((x + y + z) ^ 2 - 3 * (x * y + y * z + z * x)) := by
  nlinarith [h₀]
example (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : (x ^ 3 + y ^ 3 + z ^ 3 = (x + y + z + 6) * ((x + y + z) ^ 2 - 3 * (x * y + y * z + z * x))) := @DtrLemma12 x y z h₀
#print axioms DtrLemma12
end S2Run_M043_prefix_1_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M043_prefix_1_2_lemma.DtrLemma12".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M043_prefix_1_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M043_prefix_1_2_full
theorem DtrGoal (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : x + y + z + 6 ∣ x ^ 3 + y ^ 3 + z ^ 3 := by
  have H : x ^ 3 + y ^ 3 + z ^ 3 = (x + y + z + 6) * ((x + y + z) ^ 2 - 3 * (x * y + y * z + z * x)) := by
    nlinarith [h₀]
  rw [H]
  exact dvd_mul_right _ _
example (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : (x + y + z + 6 ∣ x ^ 3 + y ^ 3 + z ^ 3) := @DtrGoal x y z h₀
#print axioms DtrGoal
end S2Run_M043_prefix_1_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M043_prefix_1_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M043_prefix_1_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M043_prefix_1_4_lemma
theorem DtrLemma14 (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : x * y * z = 2 * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) := by
  nlinarith [h₀]
example (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : (x * y * z = 2 * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x)) := @DtrLemma14 x y z h₀
#print axioms DtrLemma14
end S2Run_M043_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M043_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M043_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M043_prefix_1_4_full
theorem DtrGoal (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : x + y + z + 6 ∣ x ^ 3 + y ^ 3 + z ^ 3 := by
  have hQ : x * y * z = 2 * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) := by
    nlinarith [h₀]
  have hc : x ^ 3 + y ^ 3 + z ^ 3 =
      (x + y + z + 6) * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) := by
    calc
      x ^ 3 + y ^ 3 + z ^ 3 =
          (x + y + z) * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) +
            3 * (x * y * z) := by ring
      _ = (x + y + z + 6) * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) := by
        rw [hQ]
        ring
  rw [hc]
  exact dvd_mul_right _ _
example (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : (x + y + z + 6 ∣ x ^ 3 + y ^ 3 + z ^ 3) := @DtrGoal x y z h₀
#print axioms DtrGoal
end S2Run_M043_prefix_1_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M043_prefix_1_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M043_prefix_1_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M043_prefix_2_1_lemma
theorem DtrLemma21 (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : x ^ 3 + y ^ 3 + z ^ 3 = (x + y + z + 6) * ((x + y + z) ^ 2 - 3 * (x * y + y * z + z * x)) := by
  have hp : x * y * z = 2 * (x + y + z) ^ 2 - 6 * (x * y + y * z + z * x) := by
    nlinarith [h₀]
  have hi : x ^ 3 + y ^ 3 + z ^ 3 = (x + y + z) * ((x + y + z) ^ 2 - 3 * (x * y + y * z + z * x)) + 3 * (x * y * z) := by
    ring
  rw [hi, hp]
  ring
example (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : (x ^ 3 + y ^ 3 + z ^ 3 = (x + y + z + 6) * ((x + y + z) ^ 2 - 3 * (x * y + y * z + z * x))) := @DtrLemma21 x y z h₀
#print axioms DtrLemma21
end S2Run_M043_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M043_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M043_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M043_prefix_2_2_lemma
theorem DtrLemma22 (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : x ^ 3 + y ^ 3 + z ^ 3 = (x + y + z + 6) * ((x + y + z) ^ 2 - 3 * (x * y + y * z + z * x)) := by
  nlinarith [h₀]
example (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : (x ^ 3 + y ^ 3 + z ^ 3 = (x + y + z + 6) * ((x + y + z) ^ 2 - 3 * (x * y + y * z + z * x))) := @DtrLemma22 x y z h₀
#print axioms DtrLemma22
end S2Run_M043_prefix_2_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M043_prefix_2_2_lemma.DtrLemma22".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M043_prefix_2_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M043_prefix_2_2_full
theorem DtrGoal (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : x + y + z + 6 ∣ x ^ 3 + y ^ 3 + z ^ 3 := by
  have H : x ^ 3 + y ^ 3 + z ^ 3 = (x + y + z + 6) * ((x + y + z) ^ 2 - 3 * (x * y + y * z + z * x)) := by
    nlinarith [h₀]
  rw [H]
  exact dvd_mul_right _ _
example (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : (x + y + z + 6 ∣ x ^ 3 + y ^ 3 + z ^ 3) := @DtrGoal x y z h₀
#print axioms DtrGoal
end S2Run_M043_prefix_2_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M043_prefix_2_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M043_prefix_2_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M043_prefix_2_3_lemma
theorem DtrLemma23 (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : ∀ x y z : ℤ, (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z → 2 ∣ x * y * z := by
  intro x y z h₀
  by_contra hn
  have hx : Odd x := by
    rcases Int.even_or_odd x with he | ho
    · rcases he with ⟨a, rfl⟩
      exact False.elim (hn ⟨a * y * z, by ring⟩)
    · exact ho
  have hy : Odd y := by
    rcases Int.even_or_odd y with he | ho
    · rcases he with ⟨b, rfl⟩
      exact False.elim (hn ⟨x * b * z, by ring⟩)
    · exact ho
  have hz : Odd z := by
    rcases Int.even_or_odd z with he | ho
    · rcases he with ⟨c, rfl⟩
      exact False.elim (hn ⟨x * y * c, by ring⟩)
    · exact ho
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  rcases hz with ⟨c, rfl⟩
  have hd₁ : Even ((2 * a + 1) - (2 * b + 1)) := ⟨a - b, by ring⟩
  have hd₂ : Even ((2 * b + 1) - (2 * c + 1)) := ⟨b - c, by ring⟩
  have hd₃ : Even ((2 * c + 1) - (2 * a + 1)) := ⟨c - a, by ring⟩
  rcases hd₁ with ⟨d, hd₁⟩
  rcases hd₂ with ⟨e, hd₂⟩
  rcases hd₃ with ⟨f, hd₃⟩
  rw [hd₁, hd₂, hd₃] at h₀
  ring_nf at h₀
  omega
example (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : (∀ x y z : ℤ, (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z → 2 ∣ x * y * z) := @DtrLemma23 x y z h₀
#print axioms DtrLemma23
end S2Run_M043_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M043_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M043_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M043_prefix_2_3_full
theorem DtrGoal (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : x + y + z + 6 ∣ x ^ 3 + y ^ 3 + z ^ 3 := by
  have hid : x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * y * z =
      (x + y + z) * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) := by
    ring
  have hq : 2 * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) = x * y * z := by
    linear_combination h₀
  have heven : 2 ∣ x * y * z := by
    by_contra hn
    have hx : Odd x := by
      rcases Int.even_or_odd x with he | ho
      · rcases he with ⟨a, rfl⟩
        exact False.elim (hn ⟨a * y * z, by ring⟩)
      · exact ho
    have hy : Odd y := by
      rcases Int.even_or_odd y with he | ho
      · rcases he with ⟨b, rfl⟩
        exact False.elim (hn ⟨x * b * z, by ring⟩)
      · exact ho
    have hz : Odd z := by
      rcases Int.even_or_odd z with he | ho
      · rcases he with ⟨c, rfl⟩
        exact False.elim (hn ⟨x * y * c, by ring⟩)
      · exact ho
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨b, rfl⟩
    rcases hz with ⟨c, rfl⟩
    have hd₁ : Even ((2 * a + 1) - (2 * b + 1)) := ⟨a - b, by ring⟩
    have hd₂ : Even ((2 * b + 1) - (2 * c + 1)) := ⟨b - c, by ring⟩
    have hd₃ : Even ((2 * c + 1) - (2 * a + 1)) := ⟨c - a, by ring⟩
    rcases hd₁ with ⟨d, hd₁⟩
    rcases hd₂ with ⟨e, hd₂⟩
    rcases hd₃ with ⟨f, hd₃⟩
    rw [hd₁, hd₂, hd₃] at h₀
    ring_nf at h₀
    omega
  rcases heven with ⟨k, hk⟩
  refine ⟨x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x, ?_⟩
  nlinarith [hid, hq, hk]
example (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : (x + y + z + 6 ∣ x ^ 3 + y ^ 3 + z ^ 3) := @DtrGoal x y z h₀
#print axioms DtrGoal
end S2Run_M043_prefix_2_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M043_prefix_2_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M043_prefix_2_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M043_prefix_2_4_lemma
theorem DtrLemma24 (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : x ^ 3 + y ^ 3 + z ^ 3 = (x + y + z + 6) * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) := by
  have hQ : x * y * z = 2 * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) := by
    nlinarith [h₀]
  calc
    x ^ 3 + y ^ 3 + z ^ 3 =
        (x + y + z) * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) +
          3 * (x * y * z) := by ring
    _ = (x + y + z + 6) * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) := by
      rw [hQ]
      ring
example (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : (x ^ 3 + y ^ 3 + z ^ 3 = (x + y + z + 6) * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x)) := @DtrLemma24 x y z h₀
#print axioms DtrLemma24
end S2Run_M043_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M043_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M043_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M043_prefix_2_4_full
theorem DtrGoal (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : x + y + z + 6 ∣ x ^ 3 + y ^ 3 + z ^ 3 := by
  have hQ : x * y * z = 2 * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) := by
    nlinarith [h₀]
  have hc : x ^ 3 + y ^ 3 + z ^ 3 =
      (x + y + z + 6) * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) := by
    calc
      x ^ 3 + y ^ 3 + z ^ 3 =
          (x + y + z) * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) +
            3 * (x * y * z) := by ring
      _ = (x + y + z + 6) * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) := by
        rw [hQ]
        ring
  rw [hc]
  exact dvd_mul_right _ _
example (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : (x + y + z + 6 ∣ x ^ 3 + y ^ 3 + z ^ 3) := @DtrGoal x y z h₀
#print axioms DtrGoal
end S2Run_M043_prefix_2_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M043_prefix_2_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M043_prefix_2_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M043_prefix_3_1_lemma
theorem DtrLemma31 (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : x * y * z = 2 * (x + y + z) ^ 2 - 6 * (x * y + y * z + z * x) := by
  nlinarith [h₀]
example (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : (x * y * z = 2 * (x + y + z) ^ 2 - 6 * (x * y + y * z + z * x)) := @DtrLemma31 x y z h₀
#print axioms DtrLemma31
end S2Run_M043_prefix_3_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M043_prefix_3_1_lemma.DtrLemma31".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M043_prefix_3_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M043_prefix_3_1_full
theorem DtrLemma21 (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : x ^ 3 + y ^ 3 + z ^ 3 = (x + y + z + 6) * ((x + y + z) ^ 2 - 3 * (x * y + y * z + z * x)) := by
  have hp : x * y * z = 2 * (x + y + z) ^ 2 - 6 * (x * y + y * z + z * x) := by
    nlinarith [h₀]
  have hi : x ^ 3 + y ^ 3 + z ^ 3 = (x + y + z) * ((x + y + z) ^ 2 - 3 * (x * y + y * z + z * x)) + 3 * (x * y * z) := by
    ring
  rw [hi, hp]
  ring
theorem DtrGoal (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : x + y + z + 6 ∣ x ^ 3 + y ^ 3 + z ^ 3 := by
  rw [(@DtrLemma21 x y z h₀)]
  exact dvd_mul_right _ _
example (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : (x + y + z + 6 ∣ x ^ 3 + y ^ 3 + z ^ 3) := @DtrGoal x y z h₀
#print axioms DtrGoal
end S2Run_M043_prefix_3_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M043_prefix_3_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M043_prefix_3_1_full.DtrLemma21".toName]
  logInfo ("S2PASS/M043_prefix_3_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M043_prefix_3_2_lemma
theorem DtrLemma32 (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : x ^ 3 + y ^ 3 + z ^ 3 = (x + y + z + 6) * ((x + y + z) ^ 2 - 3 * (x * y + y * z + z * x)) := by
  nlinarith [h₀]
example (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : (x ^ 3 + y ^ 3 + z ^ 3 = (x + y + z + 6) * ((x + y + z) ^ 2 - 3 * (x * y + y * z + z * x))) := @DtrLemma32 x y z h₀
#print axioms DtrLemma32
end S2Run_M043_prefix_3_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M043_prefix_3_2_lemma.DtrLemma32".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M043_prefix_3_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M043_prefix_3_2_full
theorem DtrGoal (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : x + y + z + 6 ∣ x ^ 3 + y ^ 3 + z ^ 3 := by
  have H : x ^ 3 + y ^ 3 + z ^ 3 = (x + y + z + 6) * ((x + y + z) ^ 2 - 3 * (x * y + y * z + z * x)) := by
    nlinarith [h₀]
  rw [H]
  exact dvd_mul_right _ _
example (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : (x + y + z + 6 ∣ x ^ 3 + y ^ 3 + z ^ 3) := @DtrGoal x y z h₀
#print axioms DtrGoal
end S2Run_M043_prefix_3_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M043_prefix_3_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M043_prefix_3_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M043_prefix_3_3_lemma
theorem DtrLemma33 (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : 2 * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) = x * y * z := by
  linear_combination h₀
example (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : (2 * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) = x * y * z) := @DtrLemma33 x y z h₀
#print axioms DtrLemma33
end S2Run_M043_prefix_3_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M043_prefix_3_3_lemma.DtrLemma33".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M043_prefix_3_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M043_prefix_3_4_lemma
theorem DtrLemma34 (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : x * y * z = 2 * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) := by
  nlinarith [h₀]
example (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : (x * y * z = 2 * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x)) := @DtrLemma34 x y z h₀
#print axioms DtrLemma34
end S2Run_M043_prefix_3_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M043_prefix_3_4_lemma.DtrLemma34".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M043_prefix_3_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M043_prefix_3_4_full
theorem DtrGoal (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : x + y + z + 6 ∣ x ^ 3 + y ^ 3 + z ^ 3 := by
  have hQ : x * y * z = 2 * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) := by
    nlinarith [h₀]
  have hc : x ^ 3 + y ^ 3 + z ^ 3 =
      (x + y + z + 6) * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) := by
    calc
      x ^ 3 + y ^ 3 + z ^ 3 =
          (x + y + z) * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) +
            3 * (x * y * z) := by ring
      _ = (x + y + z + 6) * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) := by
        rw [hQ]
        ring
  rw [hc]
  exact dvd_mul_right _ _
example (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : (x + y + z + 6 ∣ x ^ 3 + y ^ 3 + z ^ 3) := @DtrGoal x y z h₀
#print axioms DtrGoal
end S2Run_M043_prefix_3_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M043_prefix_3_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M043_prefix_3_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M178_prefix_1_1_lemma
theorem DtrLemma11  : 314 % 3 = 2 ∧ 314 % 5 = 4 ∧ 314 % 7 = 6 ∧ 314 % 9 = 8 := by
  norm_num
example  : (314 % 3 = 2 ∧ 314 % 5 = 4 ∧ 314 % 7 = 6 ∧ 314 % 9 = 8) := @DtrLemma11 
#print axioms DtrLemma11
end S2Run_M178_prefix_1_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M178_prefix_1_1_lemma.DtrLemma11".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M178_prefix_1_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M178_prefix_1_3_lemma
theorem DtrLemma13  : ∀ a : ℕ, a ≡ 2 [MOD 3] → a ≡ 4 [MOD 5] → a ≡ 6 [MOD 7] → a ≡ 8 [MOD 9] → 314 ≤ a := by
  intro a h3 h5 h7 h9
  simp only [Nat.ModEq] at h3 h5 h7 h9
  omega
example  : (∀ a : ℕ, a ≡ 2 [MOD 3] → a ≡ 4 [MOD 5] → a ≡ 6 [MOD 7] → a ≡ 8 [MOD 9] → 314 ≤ a) := @DtrLemma13 
#print axioms DtrLemma13
end S2Run_M178_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M178_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M178_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M178_prefix_1_3_full
theorem DtrGoal  : IsLeast {a : ℕ | 0 < a ∧ a ≡ 2 [MOD 3] ∧ a ≡ 4 [MOD 5] ∧ a ≡ 6 [MOD 7] ∧ a ≡ 8 [MOD 9]} (314) := by
  constructor
  · norm_num [Nat.ModEq]
  · intro a ha
    rcases ha with ⟨_, h3, h5, h7, h9⟩
    simp only [Nat.ModEq] at h3 h5 h7 h9
    omega
example  : (IsLeast {a : ℕ | 0 < a ∧ a ≡ 2 [MOD 3] ∧ a ≡ 4 [MOD 5] ∧ a ≡ 6 [MOD 7] ∧ a ≡ 8 [MOD 9]} (314)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M178_prefix_1_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M178_prefix_1_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M178_prefix_1_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M178_prefix_1_4_lemma
theorem DtrLemma14  : 314 % 3 = 2 ∧ 314 % 5 = 4 ∧ 314 % 7 = 6 ∧ 314 % 9 = 8 := by
  norm_num
example  : (314 % 3 = 2 ∧ 314 % 5 = 4 ∧ 314 % 7 = 6 ∧ 314 % 9 = 8) := @DtrLemma14 
#print axioms DtrLemma14
end S2Run_M178_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M178_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M178_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M178_prefix_2_1_lemma
theorem DtrLemma21  : 314 % 3 = 2 ∧ 314 % 5 = 4 ∧ 314 % 7 = 6 ∧ 314 % 9 = 8 := by
  decide
example  : (314 % 3 = 2 ∧ 314 % 5 = 4 ∧ 314 % 7 = 6 ∧ 314 % 9 = 8) := @DtrLemma21 
#print axioms DtrLemma21
end S2Run_M178_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M178_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M178_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M178_prefix_2_2_lemma
theorem DtrLemma22  : ∀ a : ℕ, a % 3 = 2 → a % 5 = 4 → a % 7 = 6 → a % 9 = 8 → 314 ≤ a := by
  intro a h3 h5 h7 h9
  have e3 := Nat.mod_add_div a 3
  have e5 := Nat.mod_add_div a 5
  have e7 := Nat.mod_add_div a 7
  have e9 := Nat.mod_add_div a 9
  by_contra h
  have hlt : a < 314 := by omega
  omega
example  : (∀ a : ℕ, a % 3 = 2 → a % 5 = 4 → a % 7 = 6 → a % 9 = 8 → 314 ≤ a) := @DtrLemma22 
#print axioms DtrLemma22
end S2Run_M178_prefix_2_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M178_prefix_2_2_lemma.DtrLemma22".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M178_prefix_2_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M178_prefix_2_2_full
theorem DtrGoal  : IsLeast {a : ℕ | 0 < a ∧ a ≡ 2 [MOD 3] ∧ a ≡ 4 [MOD 5] ∧ a ≡ 6 [MOD 7] ∧ a ≡ 8 [MOD 9]} (314) := by
  constructor
  · norm_num [Nat.ModEq]
  · intro a ha
    rcases ha with ⟨ha, h3, h5, h7, h9⟩
    norm_num [Nat.ModEq] at h3 h5 h7 h9
    have e3 := Nat.mod_add_div a 3
    have e5 := Nat.mod_add_div a 5
    have e7 := Nat.mod_add_div a 7
    have e9 := Nat.mod_add_div a 9
    by_contra h
    have hlt : a < 314 := by omega
    omega
example  : (IsLeast {a : ℕ | 0 < a ∧ a ≡ 2 [MOD 3] ∧ a ≡ 4 [MOD 5] ∧ a ≡ 6 [MOD 7] ∧ a ≡ 8 [MOD 9]} (314)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M178_prefix_2_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M178_prefix_2_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M178_prefix_2_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M178_prefix_2_3_lemma
theorem DtrLemma23  : ∀ a : ℕ, a ≡ 2 [MOD 3] → a ≡ 4 [MOD 5] → a ≡ 6 [MOD 7] → a ≡ 8 [MOD 9] → 314 ≤ a := by
  intro a h3 h5 h7 h9
  simp only [Nat.ModEq] at h3 h5 h7 h9
  omega
example  : (∀ a : ℕ, a ≡ 2 [MOD 3] → a ≡ 4 [MOD 5] → a ≡ 6 [MOD 7] → a ≡ 8 [MOD 9] → 314 ≤ a) := @DtrLemma23 
#print axioms DtrLemma23
end S2Run_M178_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M178_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M178_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M178_prefix_2_3_full
theorem DtrLemma13  : ∀ a : ℕ, a ≡ 2 [MOD 3] → a ≡ 4 [MOD 5] → a ≡ 6 [MOD 7] → a ≡ 8 [MOD 9] → 314 ≤ a := by
  intro a h3 h5 h7 h9
  simp only [Nat.ModEq] at h3 h5 h7 h9
  omega
theorem DtrGoal  : IsLeast {a : ℕ | 0 < a ∧ a ≡ 2 [MOD 3] ∧ a ≡ 4 [MOD 5] ∧ a ≡ 6 [MOD 7] ∧ a ≡ 8 [MOD 9]} (314) := by
  constructor
  · norm_num [Nat.ModEq]
  · intro a ha
    rcases ha with ⟨_, h3, h5, h7, h9⟩
    exact (@DtrLemma13) a h3 h5 h7 h9
example  : (IsLeast {a : ℕ | 0 < a ∧ a ≡ 2 [MOD 3] ∧ a ≡ 4 [MOD 5] ∧ a ≡ 6 [MOD 7] ∧ a ≡ 8 [MOD 9]} (314)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M178_prefix_2_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M178_prefix_2_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M178_prefix_2_3_full.DtrLemma13".toName]
  logInfo ("S2PASS/M178_prefix_2_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M178_prefix_2_4_lemma
theorem DtrLemma24  : 314 % 3 = 2 ∧ 314 % 5 = 4 ∧ 314 % 7 = 6 ∧ 314 % 9 = 8 := by
  norm_num
example  : (314 % 3 = 2 ∧ 314 % 5 = 4 ∧ 314 % 7 = 6 ∧ 314 % 9 = 8) := @DtrLemma24 
#print axioms DtrLemma24
end S2Run_M178_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M178_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M178_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M178_prefix_3_1_lemma
theorem DtrLemma31  : 0 < 314 ∧ 314 ≡ 2 [MOD 3] ∧ 314 ≡ 4 [MOD 5] ∧ 314 ≡ 6 [MOD 7] ∧ 314 ≡ 8 [MOD 9] := by
  decide
example  : (0 < 314 ∧ 314 ≡ 2 [MOD 3] ∧ 314 ≡ 4 [MOD 5] ∧ 314 ≡ 6 [MOD 7] ∧ 314 ≡ 8 [MOD 9]) := @DtrLemma31 
#print axioms DtrLemma31
end S2Run_M178_prefix_3_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M178_prefix_3_1_lemma.DtrLemma31".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M178_prefix_3_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M178_prefix_3_2_full
theorem DtrLemma22  : ∀ a : ℕ, a % 3 = 2 → a % 5 = 4 → a % 7 = 6 → a % 9 = 8 → 314 ≤ a := by
  intro a h3 h5 h7 h9
  have e3 := Nat.mod_add_div a 3
  have e5 := Nat.mod_add_div a 5
  have e7 := Nat.mod_add_div a 7
  have e9 := Nat.mod_add_div a 9
  by_contra h
  have hlt : a < 314 := by omega
  omega
theorem DtrGoal  : IsLeast {a : ℕ | 0 < a ∧ a ≡ 2 [MOD 3] ∧ a ≡ 4 [MOD 5] ∧ a ≡ 6 [MOD 7] ∧ a ≡ 8 [MOD 9]} (314) := by
  constructor
  · norm_num [Nat.ModEq]
  · intro a ha
    rcases ha with ⟨ha, h3, h5, h7, h9⟩
    exact (@DtrLemma22) a h3 h5 h7 h9
example  : (IsLeast {a : ℕ | 0 < a ∧ a ≡ 2 [MOD 3] ∧ a ≡ 4 [MOD 5] ∧ a ≡ 6 [MOD 7] ∧ a ≡ 8 [MOD 9]} (314)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M178_prefix_3_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M178_prefix_3_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M178_prefix_3_2_full.DtrLemma22".toName]
  logInfo ("S2PASS/M178_prefix_3_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M178_prefix_3_3_full
theorem DtrLemma13  : ∀ a : ℕ, a ≡ 2 [MOD 3] → a ≡ 4 [MOD 5] → a ≡ 6 [MOD 7] → a ≡ 8 [MOD 9] → 314 ≤ a := by
  intro a h3 h5 h7 h9
  simp only [Nat.ModEq] at h3 h5 h7 h9
  omega
theorem DtrGoal  : IsLeast {a : ℕ | 0 < a ∧ a ≡ 2 [MOD 3] ∧ a ≡ 4 [MOD 5] ∧ a ≡ 6 [MOD 7] ∧ a ≡ 8 [MOD 9]} (314) := by
  constructor
  · norm_num [Nat.ModEq]
  · intro a ha
    rcases ha with ⟨_, h3, h5, h7, h9⟩
    exact (@DtrLemma13) a h3 h5 h7 h9
example  : (IsLeast {a : ℕ | 0 < a ∧ a ≡ 2 [MOD 3] ∧ a ≡ 4 [MOD 5] ∧ a ≡ 6 [MOD 7] ∧ a ≡ 8 [MOD 9]} (314)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M178_prefix_3_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M178_prefix_3_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M178_prefix_3_3_full.DtrLemma13".toName]
  logInfo ("S2PASS/M178_prefix_3_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M178_prefix_3_4_lemma
theorem DtrLemma34  : 314 ∈ {a : ℕ | 0 < a ∧ a ≡ 2 [MOD 3] ∧ a ≡ 4 [MOD 5] ∧ a ≡ 6 [MOD 7] ∧ a ≡ 8 [MOD 9]} := by
  decide
example  : (314 ∈ {a : ℕ | 0 < a ∧ a ≡ 2 [MOD 3] ∧ a ≡ 4 [MOD 5] ∧ a ≡ 6 [MOD 7] ∧ a ≡ 8 [MOD 9]}) := @DtrLemma34 
#print axioms DtrLemma34
end S2Run_M178_prefix_3_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M178_prefix_3_4_lemma.DtrLemma34".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M178_prefix_3_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M178_prefix_3_4_full
theorem DtrLemma22  : ∀ a : ℕ, a % 3 = 2 → a % 5 = 4 → a % 7 = 6 → a % 9 = 8 → 314 ≤ a := by
  intro a h3 h5 h7 h9
  have e3 := Nat.mod_add_div a 3
  have e5 := Nat.mod_add_div a 5
  have e7 := Nat.mod_add_div a 7
  have e9 := Nat.mod_add_div a 9
  by_contra h
  have hlt : a < 314 := by omega
  omega
theorem DtrGoal  : IsLeast {a : ℕ | 0 < a ∧ a ≡ 2 [MOD 3] ∧ a ≡ 4 [MOD 5] ∧ a ≡ 6 [MOD 7] ∧ a ≡ 8 [MOD 9]} (314) := by
  constructor
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · intro a ha
    exact (@DtrLemma22) a ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
example  : (IsLeast {a : ℕ | 0 < a ∧ a ≡ 2 [MOD 3] ∧ a ≡ 4 [MOD 5] ∧ a ≡ 6 [MOD 7] ∧ a ≡ 8 [MOD 9]} (314)) := @DtrGoal 
#print axioms DtrGoal
end S2Run_M178_prefix_3_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M178_prefix_3_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M178_prefix_3_4_full.DtrLemma22".toName]
  logInfo ("S2PASS/M178_prefix_3_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_prefix_2_1_lemma
theorem DtrLemma21 (p : ℕ) (hp : Nat.Prime p) : p * (p - 1) ≥ 1 := by
  have hp' : 2 ≤ p := hp.two_le
  have hpos : 0 < p - 1 := by omega
  nlinarith
example (p : ℕ) (hp : Nat.Prime p) : (p * (p - 1) ≥ 1) := @DtrLemma21 p hp
#print axioms DtrLemma21
end S2Run_F0130_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0130_prefix_3_2_lemma
theorem DtrLemma32 (p : ℕ) (hp : Nat.Prime p) : ∀ a b : ℕ, a ∣ b → a ∣ a - b := by
  intro a b h
  simpa using Nat.dvd_sub (dvd_refl a) h
example (p : ℕ) (hp : Nat.Prime p) : (∀ a b : ℕ, a ∣ b → a ∣ a - b) := @DtrLemma32 p hp
#print axioms DtrLemma32
end S2Run_F0130_prefix_3_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0130_prefix_3_2_lemma.DtrLemma32".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0130_prefix_3_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_prefix_1_1_lemma
theorem DtrLemma11 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x y : ℕ, 0 < x → 0 < y → x < y → x + y ∉ ({x, y} : Finset ℕ) := by
  intro x y hx hy hxy
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x y : ℕ, 0 < x → 0 < y → x < y → x + y ∉ ({x, y} : Finset ℕ)) := @DtrLemma11 n hn A hA hA1
#print axioms DtrLemma11
end S2Run_F0149_prefix_1_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_prefix_1_1_lemma.DtrLemma11".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_prefix_1_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_prefix_1_3_lemma
theorem DtrLemma13 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ) := by
  intro x hx a ha b hb
  simp only [Finset.mem_singleton] at ha hb ⊢
  subst a
  subst b
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ)) := @DtrLemma13 n hn A hA hA1
#print axioms DtrLemma13
end S2Run_F0149_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_prefix_1_4_lemma
theorem DtrLemma14 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x y : ℕ, x % 2 = 1 → y % 2 = 1 → (x + y) % 2 = 0 := by
  intro x y hx hy
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x y : ℕ, x % 2 = 1 → y % 2 = 1 → (x + y) % 2 = 0) := @DtrLemma14 n hn A hA hA1
#print axioms DtrLemma14
end S2Run_F0149_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_prefix_2_2_lemma
theorem DtrLemma22 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → x + x ≠ x := by
  intro x hx
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, 0 < x → x + x ≠ x) := @DtrLemma22 n hn A hA hA1
#print axioms DtrLemma22
end S2Run_F0149_prefix_2_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_prefix_2_2_lemma.DtrLemma22".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_prefix_2_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_prefix_2_3_lemma
theorem DtrLemma23 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ) := by
  intro x hx a ha b hb
  simp only [Finset.mem_singleton] at ha hb ⊢
  subst a
  subst b
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x : ℕ, 0 < x → ∀ a ∈ ({x} : Finset ℕ), ∀ b ∈ ({x} : Finset ℕ), a + b ∉ ({x} : Finset ℕ)) := @DtrLemma23 n hn A hA hA1
#print axioms DtrLemma23
end S2Run_F0149_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0149_prefix_2_4_lemma
theorem DtrLemma24 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x y : ℕ, x % 2 = 1 → y % 2 = 1 → (x + y) % 2 = 0 := by
  intro x y hx hy
  omega
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : (∀ x y : ℕ, x % 2 = 1 → y % 2 = 1 → (x + y) % 2 = 0) := @DtrLemma24 n hn A hA hA1
#print axioms DtrLemma24
end S2Run_F0149_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0149_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0149_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M093_prefix_1_2_lemma
theorem DtrLemma12 (S : Finset ℕ) (h₀ : ∀ n : ℕ, n ∈ S ↔ 2 ≤ n ∧ 171 ≡ 80 [MOD n] ∧ 468 ≡ 13 [MOD n]) : ∀ n : ℕ, n ∣ 91 → n ≤ 91 := by
  intro n hn
  exact Nat.le_of_dvd (by norm_num) hn
example (S : Finset ℕ) (h₀ : ∀ n : ℕ, n ∈ S ↔ 2 ≤ n ∧ 171 ≡ 80 [MOD n] ∧ 468 ≡ 13 [MOD n]) : (∀ n : ℕ, n ∣ 91 → n ≤ 91) := @DtrLemma12 S h₀
#print axioms DtrLemma12
end S2Run_M093_prefix_1_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M093_prefix_1_2_lemma.DtrLemma12".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M093_prefix_1_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M093_prefix_1_3_lemma
theorem DtrLemma13 (S : Finset ℕ) (h₀ : ∀ n : ℕ, n ∈ S ↔ 2 ≤ n ∧ 171 ≡ 80 [MOD n] ∧ 468 ≡ 13 [MOD n]) : ∀ n : ℕ, n ∣ 91 → 2 ≤ n → n = 7 ∨ n = 13 ∨ n = 91 := by
  intro n hd hn
  have hle : n ≤ 91 := Nat.le_of_dvd (by norm_num) hd
  interval_cases n <;> norm_num at *
example (S : Finset ℕ) (h₀ : ∀ n : ℕ, n ∈ S ↔ 2 ≤ n ∧ 171 ≡ 80 [MOD n] ∧ 468 ≡ 13 [MOD n]) : (∀ n : ℕ, n ∣ 91 → 2 ≤ n → n = 7 ∨ n = 13 ∨ n = 91) := @DtrLemma13 S h₀
#print axioms DtrLemma13
end S2Run_M093_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M093_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M093_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M093_prefix_2_2_lemma
theorem DtrLemma22 (S : Finset ℕ) (h₀ : ∀ n : ℕ, n ∈ S ↔ 2 ≤ n ∧ 171 ≡ 80 [MOD n] ∧ 468 ≡ 13 [MOD n]) : ∀ n : ℕ, n ∣ 91 → n ≤ 91 := by
  intro n hn
  exact Nat.le_of_dvd (by norm_num) hn
example (S : Finset ℕ) (h₀ : ∀ n : ℕ, n ∈ S ↔ 2 ≤ n ∧ 171 ≡ 80 [MOD n] ∧ 468 ≡ 13 [MOD n]) : (∀ n : ℕ, n ∣ 91 → n ≤ 91) := @DtrLemma22 S h₀
#print axioms DtrLemma22
end S2Run_M093_prefix_2_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M093_prefix_2_2_lemma.DtrLemma22".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M093_prefix_2_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M093_prefix_2_3_full
theorem DtrLemma13 (S : Finset ℕ) (h₀ : ∀ n : ℕ, n ∈ S ↔ 2 ≤ n ∧ 171 ≡ 80 [MOD n] ∧ 468 ≡ 13 [MOD n]) : ∀ n : ℕ, n ∣ 91 → 2 ≤ n → n = 7 ∨ n = 13 ∨ n = 91 := by
  intro n hd hn
  have hle : n ≤ 91 := Nat.le_of_dvd (by norm_num) hd
  interval_cases n <;> norm_num at *
theorem DtrGoal (S : Finset ℕ) (h₀ : ∀ n : ℕ, n ∈ S ↔ 2 ≤ n ∧ 171 ≡ 80 [MOD n] ∧ 468 ≡ 13 [MOD n]) : ∑ k ∈ S, k = (111) := by
  have hS : S = {7, 13, 91} := by
    apply Finset.ext
    intro n
    rw [h₀]
    constructor
    · rintro ⟨hn, h1, h2⟩
      have hd : n ∣ 91 := by
        have hh := Nat.modEq_iff_dvd.mp h1
        norm_num at hh
        exact_mod_cast hh
      rcases (@DtrLemma13 S h₀) n hd hn with rfl | rfl | rfl <;> norm_num [Nat.ModEq]
    · intro hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl | rfl <;> norm_num [Nat.ModEq]
  rw [hS]
  norm_num
example (S : Finset ℕ) (h₀ : ∀ n : ℕ, n ∈ S ↔ 2 ≤ n ∧ 171 ≡ 80 [MOD n] ∧ 468 ≡ 13 [MOD n]) : (∑ k ∈ S, k = (111)) := @DtrGoal S h₀
#print axioms DtrGoal
end S2Run_M093_prefix_2_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M093_prefix_2_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M093_prefix_2_3_full.DtrLemma13".toName]
  logInfo ("S2PASS/M093_prefix_2_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M093_prefix_3_1_lemma
theorem DtrLemma31 (S : Finset ℕ) (h₀ : ∀ n : ℕ, n ∈ S ↔ 2 ≤ n ∧ 171 ≡ 80 [MOD n] ∧ 468 ≡ 13 [MOD n]) : ∀ n : ℕ, 2 ≤ n → 171 ≡ 80 [MOD n] → n ∣ 91 := by
  intro n hn h
  have hm : 171 % n = 80 % n := h
  have h₁ := Nat.mod_add_div 171 n
  have h₂ := Nat.mod_add_div 80 n
  have hnpos : 0 < n := by omega
  have hq : 80 / n ≤ 171 / n := by nlinarith
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hq
  refine ⟨c, ?_⟩
  nlinarith
example (S : Finset ℕ) (h₀ : ∀ n : ℕ, n ∈ S ↔ 2 ≤ n ∧ 171 ≡ 80 [MOD n] ∧ 468 ≡ 13 [MOD n]) : (∀ n : ℕ, 2 ≤ n → 171 ≡ 80 [MOD n] → n ∣ 91) := @DtrLemma31 S h₀
#print axioms DtrLemma31
end S2Run_M093_prefix_3_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M093_prefix_3_1_lemma.DtrLemma31".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M093_prefix_3_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M093_prefix_3_3_full
theorem DtrLemma13 (S : Finset ℕ) (h₀ : ∀ n : ℕ, n ∈ S ↔ 2 ≤ n ∧ 171 ≡ 80 [MOD n] ∧ 468 ≡ 13 [MOD n]) : ∀ n : ℕ, n ∣ 91 → 2 ≤ n → n = 7 ∨ n = 13 ∨ n = 91 := by
  intro n hd hn
  have hle : n ≤ 91 := Nat.le_of_dvd (by norm_num) hd
  interval_cases n <;> norm_num at *
theorem DtrGoal (S : Finset ℕ) (h₀ : ∀ n : ℕ, n ∈ S ↔ 2 ≤ n ∧ 171 ≡ 80 [MOD n] ∧ 468 ≡ 13 [MOD n]) : ∑ k ∈ S, k = (111) := by
  have hS : S = {7, 13, 91} := by
    apply Finset.ext
    intro n
    rw [h₀]
    constructor
    · rintro ⟨hn, h1, h2⟩
      have hd : n ∣ 91 := by
        have hh := Nat.modEq_iff_dvd.mp h1
        norm_num at hh
        exact_mod_cast hh
      rcases (@DtrLemma13 S h₀) n hd hn with rfl | rfl | rfl <;> norm_num [Nat.ModEq]
    · intro hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl | rfl <;> norm_num [Nat.ModEq]
  rw [hS]
  norm_num
example (S : Finset ℕ) (h₀ : ∀ n : ℕ, n ∈ S ↔ 2 ≤ n ∧ 171 ≡ 80 [MOD n] ∧ 468 ≡ 13 [MOD n]) : (∑ k ∈ S, k = (111)) := @DtrGoal S h₀
#print axioms DtrGoal
end S2Run_M093_prefix_3_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M093_prefix_3_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M093_prefix_3_3_full.DtrLemma13".toName]
  logInfo ("S2PASS/M093_prefix_3_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M093_prefix_3_4_lemma
theorem DtrLemma34 (S : Finset ℕ) (h₀ : ∀ n : ℕ, n ∈ S ↔ 2 ≤ n ∧ 171 ≡ 80 [MOD n] ∧ 468 ≡ 13 [MOD n]) : ∀ n : ℕ, n ∈ S → n ∣ 91 := by
  intro n hn
  have h₁ := ((h₀ n).mp hn).2.1
  have hi : (n : ℤ) ∣ (80 - 171 : ℤ) :=
    Int.modEq_iff_dvd.mp (by exact_mod_cast h₁)
  have h' : (n : ℤ) ∣ (91 : ℤ) := by norm_num at hi ⊢; exact hi
  exact_mod_cast h'
example (S : Finset ℕ) (h₀ : ∀ n : ℕ, n ∈ S ↔ 2 ≤ n ∧ 171 ≡ 80 [MOD n] ∧ 468 ≡ 13 [MOD n]) : (∀ n : ℕ, n ∈ S → n ∣ 91) := @DtrLemma34 S h₀
#print axioms DtrLemma34
end S2Run_M093_prefix_3_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M093_prefix_3_4_lemma.DtrLemma34".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M093_prefix_3_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_prefix_1_4_lemma
theorem DtrLemma14 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by
  norm_num
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (0 ≤ 1) := @DtrLemma14 m n hmpos hnpos hdiv
#print axioms DtrLemma14
end S2Run_F0143_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_prefix_2_4_lemma
theorem DtrLemma24 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by
  norm_num
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (0 ≤ 1) := @DtrLemma24 m n hmpos hnpos hdiv
#print axioms DtrLemma24
end S2Run_F0143_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0143_prefix_3_2_lemma
theorem DtrLemma32 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : ∀ a b : ℕ, Nat.Coprime a b → a ∣ b ^ 2 → a = 1 := by
  intro a b hc hd
  apply hc.eq_one_of_dvd
  exact hc.dvd_of_dvd_mul_left (by simpa [pow_two] using hd)
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : (∀ a b : ℕ, Nat.Coprime a b → a ∣ b ^ 2 → a = 1) := @DtrLemma32 m n hmpos hnpos hdiv
#print axioms DtrLemma32
end S2Run_F0143_prefix_3_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0143_prefix_3_2_lemma.DtrLemma32".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0143_prefix_3_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0378_prefix_1_3_lemma
theorem DtrLemma13 (f : ℝ → ℝ) (hf : f = fun x => 1 / x) (b : ℝ) (h : (f b - f 2) / (b - 2) = -1 / 10) : b ≠ 2 := by
  intro hb
  subst b
  norm_num [hf] at h
example (f : ℝ → ℝ) (hf : f = fun x => 1 / x) (b : ℝ) (h : (f b - f 2) / (b - 2) = -1 / 10) : (b ≠ 2) := @DtrLemma13 f hf b h
#print axioms DtrLemma13
end S2Run_F0378_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0378_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0378_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0378_prefix_2_4_full
theorem DtrGoal (f : ℝ → ℝ) (hf : f = fun x => 1 / x) (b : ℝ) (h : (f b - f 2) / (b - 2) = -1 / 10) : b = 5 := by
  rw [hf] at h
  have hb2 : b ≠ 2 := by
    intro hb
    subst b
    norm_num at h
  have hb0 : b ≠ 0 := by
    intro hb
    subst b
    norm_num [hf] at h
  have he : -1 / (2 * b) = -1 / 10 := by
    convert h using 1 <;> field_simp [hb2, hb0] <;> ring
  field_simp at he
  linarith
example (f : ℝ → ℝ) (hf : f = fun x => 1 / x) (b : ℝ) (h : (f b - f 2) / (b - 2) = -1 / 10) : (b = 5) := @DtrGoal f hf b h
#print axioms DtrGoal
end S2Run_F0378_prefix_2_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0378_prefix_2_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0378_prefix_2_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0378_prefix_3_1_lemma
theorem DtrLemma31 (f : ℝ → ℝ) (hf : f = fun x => 1 / x) (b : ℝ) (h : (f b - f 2) / (b - 2) = -1 / 10) : b ≠ 0 := by
  intro hb
  subst f
  simp [hb] at h
  norm_num at h
example (f : ℝ → ℝ) (hf : f = fun x => 1 / x) (b : ℝ) (h : (f b - f 2) / (b - 2) = -1 / 10) : (b ≠ 0) := @DtrLemma31 f hf b h
#print axioms DtrLemma31
end S2Run_F0378_prefix_3_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0378_prefix_3_1_lemma.DtrLemma31".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0378_prefix_3_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0378_prefix_3_3_lemma
theorem DtrLemma33 (f : ℝ → ℝ) (hf : f = fun x => 1 / x) (b : ℝ) (h : (f b - f 2) / (b - 2) = -1 / 10) : (b - 5) * (b - 2) = 0 := by
  have hb2 : b ≠ 2 := by
    intro hb
    subst b
    norm_num [hf] at h
  have hb0 : b ≠ 0 := by
    intro hb
    subst b
    norm_num [hf] at h
  simp only [hf] at h
  field_simp [hb0, hb2] at h
  nlinarith
example (f : ℝ → ℝ) (hf : f = fun x => 1 / x) (b : ℝ) (h : (f b - f 2) / (b - 2) = -1 / 10) : ((b - 5) * (b - 2) = 0) := @DtrLemma33 f hf b h
#print axioms DtrLemma33
end S2Run_F0378_prefix_3_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0378_prefix_3_3_lemma.DtrLemma33".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0378_prefix_3_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0378_prefix_3_3_full
theorem DtrGoal (f : ℝ → ℝ) (hf : f = fun x => 1 / x) (b : ℝ) (h : (f b - f 2) / (b - 2) = -1 / 10) : b = 5 := by
  have hb2 : b ≠ 2 := by
    intro hb
    subst b
    norm_num [hf] at h
  have hb0 : b ≠ 0 := by
    intro hb
    subst b
    norm_num [hf] at h
  simp only [hf] at h
  field_simp [hb0, hb2] at h
  have hfac : (b - 5) * (b - 2) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfac with h5 | h2
  · exact sub_eq_zero.mp h5
  · exact False.elim (hb2 (sub_eq_zero.mp h2))
example (f : ℝ → ℝ) (hf : f = fun x => 1 / x) (b : ℝ) (h : (f b - f 2) / (b - 2) = -1 / 10) : (b = 5) := @DtrGoal f hf b h
#print axioms DtrGoal
end S2Run_F0378_prefix_3_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0378_prefix_3_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0378_prefix_3_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0378_prefix_3_4_full
theorem DtrGoal (f : ℝ → ℝ) (hf : f = fun x => 1 / x) (b : ℝ) (h : (f b - f 2) / (b - 2) = -1 / 10) : b = 5 := by
  rw [hf] at h
  have hb2 : b ≠ 2 := by
    intro hb
    subst b
    norm_num at h
  have hb0 : b ≠ 0 := by
    intro hb
    subst b
    norm_num at h
  have he : -1 / (2 * b) = -1 / 10 := by
    convert h using 1 <;> field_simp [hb2, hb0] <;> ring
  field_simp at he
  linarith
example (f : ℝ → ℝ) (hf : f = fun x => 1 / x) (b : ℝ) (h : (f b - f 2) / (b - 2) = -1 / 10) : (b = 5) := @DtrGoal f hf b h
#print axioms DtrGoal
end S2Run_F0378_prefix_3_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0378_prefix_3_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0378_prefix_3_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_prefix_1_2_lemma
theorem DtrLemma12 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (3 * (x * Real.sin x) - 2) ^ 2 ≥ 0 := by
  exact sq_nonneg (3 * (x * Real.sin x) - 2)
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ((3 * (x * Real.sin x) - 2) ^ 2 ≥ 0) := @DtrLemma12 x h₀
#print axioms DtrLemma12
end S2Run_M139_prefix_1_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_prefix_1_2_lemma.DtrLemma12".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_prefix_1_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_prefix_1_3_lemma
theorem DtrLemma13 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  intro z hz hzpi
  have ht : 0 < z * Real.sin z := mul_pos hz (Real.sin_pos_of_pos_of_lt_pi hz hzpi)
  rw [le_div_iff₀ ht]
  nlinarith [sq_nonneg (3 * (z * Real.sin z) - 2)]
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z)) := @DtrLemma13 x h₀
#print axioms DtrLemma13
end S2Run_M139_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_prefix_1_4_lemma
theorem DtrLemma14 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  intro x hx₀ hxπ
  have hd : 0 < x * Real.sin x := mul_pos hx₀ (Real.sin_pos_of_pos_of_lt_pi hx₀ hxπ)
  rw [le_div_iff₀ hd]
  nlinarith [sq_nonneg (3 * x * Real.sin x - 2)]
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x)) := @DtrLemma14 x h₀
#print axioms DtrLemma14
end S2Run_M139_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_prefix_2_1_lemma
theorem DtrLemma21 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (2 : ℝ) / 3 < Real.sin (Real.pi / 2) := by
  rw [Real.sin_pi_div_two]
  norm_num
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ((2 : ℝ) / 3 < Real.sin (Real.pi / 2)) := @DtrLemma21 x h₀
#print axioms DtrLemma21
end S2Run_M139_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_prefix_2_2_lemma
theorem DtrLemma22 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (3 * (x * Real.sin x) - 2) ^ 2 ≥ 0 := by
  exact sq_nonneg _
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ((3 * (x * Real.sin x) - 2) ^ 2 ≥ 0) := @DtrLemma22 x h₀
#print axioms DtrLemma22
end S2Run_M139_prefix_2_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_prefix_2_2_lemma.DtrLemma22".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_prefix_2_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_prefix_2_3_lemma
theorem DtrLemma23 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z) := by
  intro z hz hzpi
  have hs : 0 < Real.sin z := Real.sin_pos_of_pos_of_lt_pi hz hzpi
  have hd : 0 < z * Real.sin z := mul_pos hz hs
  have hn : 0 ≤ (3 * (z * Real.sin z) - 2) ^ 2 := sq_nonneg _
  rw [le_div_iff₀ hd]
  nlinarith
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ z : ℝ, 0 < z → z < Real.pi → 12 ≤ (9 * (z ^ 2 * Real.sin z ^ 2) + 4) / (z * Real.sin z)) := @DtrLemma23 x h₀
#print axioms DtrLemma23
end S2Run_M139_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_prefix_2_4_lemma
theorem DtrLemma24 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) := by
  intro x hx₀ hxπ
  have hd : 0 < x * Real.sin x := mul_pos hx₀ (Real.sin_pos_of_pos_of_lt_pi hx₀ hxπ)
  rw [le_div_iff₀ hd]
  nlinarith [sq_nonneg (3 * x * Real.sin x - 2)]
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (∀ x : ℝ, 0 < x → x < Real.pi → 12 ≤ (9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x)) := @DtrLemma24 x h₀
#print axioms DtrLemma24
end S2Run_M139_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M139_prefix_3_4_lemma
theorem DtrLemma34 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : ContinuousOn (fun c : ℝ => c * Real.sin c) (Set.Icc 0 (Real.pi / 2)) := by
  exact (continuous_id.mul Real.continuous_sin).continuousOn
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (ContinuousOn (fun c : ℝ => c * Real.sin c) (Set.Icc 0 (Real.pi / 2))) := @DtrLemma34 x h₀
#print axioms DtrLemma34
end S2Run_M139_prefix_3_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M139_prefix_3_4_lemma.DtrLemma34".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M139_prefix_3_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M123_prefix_1_2_lemma
theorem DtrLemma12 (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : a + b = 7 / 2 ∧ a * b = 1 := by
  have hz : (a - b) * (2 * (a + b) - 7) = 0 := by
    nlinarith [h₀ a, h₀ b, h₁, h₂]
  have hs : a + b = 7 / 2 := by
    rcases mul_eq_zero.mp hz with h | h
    · exact False.elim (h₃ (sub_eq_zero.mp h))
    · linarith
  constructor
  · exact hs
  · nlinarith [h₀ a, h₁, hs]
example (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : (a + b = 7 / 2 ∧ a * b = 1) := @DtrLemma12 a b f h₀ h₁ h₂ h₃
#print axioms DtrLemma12
end S2Run_M123_prefix_1_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M123_prefix_1_2_lemma.DtrLemma12".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M123_prefix_1_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M123_prefix_1_3_lemma
theorem DtrLemma13 (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : a + b = 7 / 2 ∧ a * b = 1 := by
  have ha : 2 * a ^ 2 - 7 * a + 2 = 0 := by simpa [h₀] using h₁
  have hb : 2 * b ^ 2 - 7 * b + 2 = 0 := by simpa [h₀] using h₂
  have hf : (a - b) * (2 * (a + b) - 7) = 0 := by nlinarith [ha, hb]
  have hs : a + b = 7 / 2 := by
    rcases mul_eq_zero.mp hf with h | h
    · exact False.elim (h₃ (sub_eq_zero.mp h))
    · linarith
  exact ⟨hs, by nlinarith [ha]⟩
example (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : (a + b = 7 / 2 ∧ a * b = 1) := @DtrLemma13 a b f h₀ h₁ h₂ h₃
#print axioms DtrLemma13
end S2Run_M123_prefix_1_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M123_prefix_1_3_lemma.DtrLemma13".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M123_prefix_1_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M123_prefix_1_4_lemma
theorem DtrLemma14 (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : a * b = 1 := by
  have ha : 2 * a ^ 2 - 7 * a + 2 = 0 := by rw [← h₀]; exact h₁
  have hb : 2 * b ^ 2 - 7 * b + 2 = 0 := by rw [← h₀]; exact h₂
  have hf : (a - b) * (2 * (a + b) - 7) = 0 := by nlinarith [ha, hb]
  have hs : 2 * (a + b) - 7 = 0 := by
    rcases mul_eq_zero.mp hf with h | h
    · exact False.elim (h₃ (sub_eq_zero.mp h))
    · exact h
  nlinarith [ha, hs]
example (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : (a * b = 1) := @DtrLemma14 a b f h₀ h₁ h₂ h₃
#print axioms DtrLemma14
end S2Run_M123_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M123_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M123_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M123_prefix_1_4_full
theorem DtrGoal (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : 1 / (a - 1) + 1 / (b - 1) = (-1) := by
  have ha : 2 * a ^ 2 - 7 * a + 2 = 0 := by rw [← h₀]; exact h₁
  have hb : 2 * b ^ 2 - 7 * b + 2 = 0 := by rw [← h₀]; exact h₂
  have hf : (a - b) * (2 * (a + b) - 7) = 0 := by nlinarith [ha, hb]
  have hs : 2 * (a + b) - 7 = 0 := by
    rcases mul_eq_zero.mp hf with h | h
    · exact False.elim (h₃ (sub_eq_zero.mp h))
    · exact h
  have hab : a * b = 1 := by nlinarith [ha, hs]
  have ha1 : a - 1 ≠ 0 := by
    intro h
    have hae : a = 1 := sub_eq_zero.mp h
    subst a
    norm_num [h₀] at h₁
  have hb1 : b - 1 ≠ 0 := by
    intro h
    have hbe : b = 1 := sub_eq_zero.mp h
    subst b
    norm_num [h₀] at h₂
  field_simp
  nlinarith [hab, hs]
example (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : (1 / (a - 1) + 1 / (b - 1) = (-1)) := @DtrGoal a b f h₀ h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_M123_prefix_1_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M123_prefix_1_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M123_prefix_1_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M123_prefix_2_2_lemma
theorem DtrLemma22 (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : a - 1 ≠ 0 ∧ b - 1 ≠ 0 := by
  have ha : a - 1 ≠ 0 := by
    intro h
    have ha' : a = 1 := sub_eq_zero.mp h
    rw [ha', h₀] at h₁
    norm_num at h₁
  have hb : b - 1 ≠ 0 := by
    intro h
    have hb' : b = 1 := sub_eq_zero.mp h
    rw [hb', h₀] at h₂
    norm_num at h₂
  exact ⟨ha, hb⟩
example (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : (a - 1 ≠ 0 ∧ b - 1 ≠ 0) := @DtrLemma22 a b f h₀ h₁ h₂ h₃
#print axioms DtrLemma22
end S2Run_M123_prefix_2_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M123_prefix_2_2_lemma.DtrLemma22".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M123_prefix_2_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M123_prefix_2_2_full
theorem DtrGoal (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : 1 / (a - 1) + 1 / (b - 1) = (-1) := by
  have hz : (a - b) * (2 * (a + b) - 7) = 0 := by
    nlinarith [h₀ a, h₀ b, h₁, h₂]
  have hs : a + b = 7 / 2 := by
    rcases mul_eq_zero.mp hz with h | h
    · exact False.elim (h₃ (sub_eq_zero.mp h))
    · linarith
  have hp : a * b = 1 := by nlinarith [h₀ a, h₁, hs]
  have ha : a - 1 ≠ 0 := by
    intro h
    have ha' : a = 1 := sub_eq_zero.mp h
    rw [ha', h₀] at h₁
    norm_num at h₁
  have hb : b - 1 ≠ 0 := by
    intro h
    have hb' : b = 1 := sub_eq_zero.mp h
    rw [hb', h₀] at h₂
    norm_num at h₂
  field_simp [ha, hb]
  nlinarith [hs, hp]
example (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : (1 / (a - 1) + 1 / (b - 1) = (-1)) := @DtrGoal a b f h₀ h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_M123_prefix_2_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M123_prefix_2_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M123_prefix_2_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M123_prefix_2_3_lemma
theorem DtrLemma13 (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : a + b = 7 / 2 ∧ a * b = 1 := by
  have ha : 2 * a ^ 2 - 7 * a + 2 = 0 := by simpa [h₀] using h₁
  have hb : 2 * b ^ 2 - 7 * b + 2 = 0 := by simpa [h₀] using h₂
  have hf : (a - b) * (2 * (a + b) - 7) = 0 := by nlinarith [ha, hb]
  have hs : a + b = 7 / 2 := by
    rcases mul_eq_zero.mp hf with h | h
    · exact False.elim (h₃ (sub_eq_zero.mp h))
    · linarith
  exact ⟨hs, by nlinarith [ha]⟩
theorem DtrLemma23 (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : a + b = 7 / 2 ∧ a * b = 1 := by
  exact (@DtrLemma13 a b f h₀ h₁ h₂ h₃)
example (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : (a + b = 7 / 2 ∧ a * b = 1) := @DtrLemma23 a b f h₀ h₁ h₂ h₃
#print axioms DtrLemma23
end S2Run_M123_prefix_2_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M123_prefix_2_3_lemma.DtrLemma23".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M123_prefix_2_3_lemma.DtrLemma13".toName]
  logInfo ("S2PASS/M123_prefix_2_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M123_prefix_2_4_lemma
theorem DtrLemma14 (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : a * b = 1 := by
  have ha : 2 * a ^ 2 - 7 * a + 2 = 0 := by rw [← h₀]; exact h₁
  have hb : 2 * b ^ 2 - 7 * b + 2 = 0 := by rw [← h₀]; exact h₂
  have hf : (a - b) * (2 * (a + b) - 7) = 0 := by nlinarith [ha, hb]
  have hs : 2 * (a + b) - 7 = 0 := by
    rcases mul_eq_zero.mp hf with h | h
    · exact False.elim (h₃ (sub_eq_zero.mp h))
    · exact h
  nlinarith [ha, hs]
theorem DtrLemma24 (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : a * b = 1 := by
  exact (@DtrLemma14 a b f h₀ h₁ h₂ h₃)
example (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : (a * b = 1) := @DtrLemma24 a b f h₀ h₁ h₂ h₃
#print axioms DtrLemma24
end S2Run_M123_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M123_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M123_prefix_2_4_lemma.DtrLemma14".toName]
  logInfo ("S2PASS/M123_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M123_prefix_2_4_full
theorem DtrLemma14 (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : a * b = 1 := by
  have ha : 2 * a ^ 2 - 7 * a + 2 = 0 := by rw [← h₀]; exact h₁
  have hb : 2 * b ^ 2 - 7 * b + 2 = 0 := by rw [← h₀]; exact h₂
  have hf : (a - b) * (2 * (a + b) - 7) = 0 := by nlinarith [ha, hb]
  have hs : 2 * (a + b) - 7 = 0 := by
    rcases mul_eq_zero.mp hf with h | h
    · exact False.elim (h₃ (sub_eq_zero.mp h))
    · exact h
  nlinarith [ha, hs]
theorem DtrGoal (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : 1 / (a - 1) + 1 / (b - 1) = (-1) := by
  have ha : 2 * a ^ 2 - 7 * a + 2 = 0 := by rw [← h₀]; exact h₁
  have hb : 2 * b ^ 2 - 7 * b + 2 = 0 := by rw [← h₀]; exact h₂
  have hf : (a - b) * (2 * (a + b) - 7) = 0 := by nlinarith [ha, hb]
  have hs : 2 * (a + b) - 7 = 0 := by
    rcases mul_eq_zero.mp hf with h | h
    · exact False.elim (h₃ (sub_eq_zero.mp h))
    · exact h
  have ha1 : a - 1 ≠ 0 := by
    intro h
    have hae : a = 1 := sub_eq_zero.mp h
    subst a
    norm_num [h₀] at h₁
  have hb1 : b - 1 ≠ 0 := by
    intro h
    have hbe : b = 1 := sub_eq_zero.mp h
    subst b
    norm_num [h₀] at h₂
  field_simp
  nlinarith [(@DtrLemma14 a b f h₀ h₁ h₂ h₃), hs]
example (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : (1 / (a - 1) + 1 / (b - 1) = (-1)) := @DtrGoal a b f h₀ h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_M123_prefix_2_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M123_prefix_2_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M123_prefix_2_4_full.DtrLemma14".toName]
  logInfo ("S2PASS/M123_prefix_2_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M123_prefix_3_1_lemma
theorem DtrLemma31 (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : (a - 1) * (b - 1) = (-3 / 2 : ℝ) := by
  have ha : 2 * a ^ 2 - 7 * a + 2 = 0 := by simpa [h₀] using h₁
  have hb : 2 * b ^ 2 - 7 * b + 2 = 0 := by simpa [h₀] using h₂
  have hd : (a - b) * (2 * (a + b) - 7) = 0 := by nlinarith [ha, hb]
  have hs : a + b = 7 / 2 := by
    rcases mul_eq_zero.mp hd with h | h
    · exact False.elim (h₃ (sub_eq_zero.mp h))
    · linarith
  have hab : a * b = 1 := by nlinarith [ha, hs]
  calc
    (a - 1) * (b - 1) = a * b - (a + b) + 1 := by ring
    _ = -3 / 2 := by rw [hab, hs]; norm_num
example (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : ((a - 1) * (b - 1) = (-3 / 2 : ℝ)) := @DtrLemma31 a b f h₀ h₁ h₂ h₃
#print axioms DtrLemma31
end S2Run_M123_prefix_3_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M123_prefix_3_1_lemma.DtrLemma31".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M123_prefix_3_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M123_prefix_3_1_full
theorem DtrGoal (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : 1 / (a - 1) + 1 / (b - 1) = (-1) := by
  have ha : 2 * a ^ 2 - 7 * a + 2 = 0 := by simpa [h₀] using h₁
  have hb : 2 * b ^ 2 - 7 * b + 2 = 0 := by simpa [h₀] using h₂
  have hd : (a - b) * (2 * (a + b) - 7) = 0 := by nlinarith [ha, hb]
  have hs : a + b = 7 / 2 := by
    rcases mul_eq_zero.mp hd with h | h
    · exact False.elim (h₃ (sub_eq_zero.mp h))
    · linarith
  have hab : a * b = 1 := by nlinarith [ha, hs]
  have hden : (a - 1) * (b - 1) ≠ 0 := by
    have he : (a - 1) * (b - 1) = (-3 / 2 : ℝ) := by
      calc
        (a - 1) * (b - 1) = a * b - (a + b) + 1 := by ring
        _ = -3 / 2 := by rw [hab, hs]; norm_num
    rw [he]
    norm_num
  have ha1 : a - 1 ≠ 0 := by
    intro h
    apply hden
    rw [h]
    ring
  have hb1 : b - 1 ≠ 0 := by
    intro h
    apply hden
    rw [h]
    ring
  field_simp [ha1, hb1]
  nlinarith [hab, hs]
example (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : (1 / (a - 1) + 1 / (b - 1) = (-1)) := @DtrGoal a b f h₀ h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_M123_prefix_3_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M123_prefix_3_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M123_prefix_3_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M123_prefix_3_2_lemma
theorem DtrLemma12 (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : a + b = 7 / 2 ∧ a * b = 1 := by
  have hz : (a - b) * (2 * (a + b) - 7) = 0 := by
    nlinarith [h₀ a, h₀ b, h₁, h₂]
  have hs : a + b = 7 / 2 := by
    rcases mul_eq_zero.mp hz with h | h
    · exact False.elim (h₃ (sub_eq_zero.mp h))
    · linarith
  constructor
  · exact hs
  · nlinarith [h₀ a, h₁, hs]
theorem DtrLemma32 (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : (a - 1) * (b - 1) = -(a + b) + 2 := by
  nlinarith [(@DtrLemma12 a b f h₀ h₁ h₂ h₃).2]
example (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : ((a - 1) * (b - 1) = -(a + b) + 2) := @DtrLemma32 a b f h₀ h₁ h₂ h₃
#print axioms DtrLemma32
end S2Run_M123_prefix_3_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M123_prefix_3_2_lemma.DtrLemma32".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M123_prefix_3_2_lemma.DtrLemma12".toName]
  logInfo ("S2PASS/M123_prefix_3_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M123_prefix_3_2_full
theorem DtrLemma12 (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : a + b = 7 / 2 ∧ a * b = 1 := by
  have hz : (a - b) * (2 * (a + b) - 7) = 0 := by
    nlinarith [h₀ a, h₀ b, h₁, h₂]
  have hs : a + b = 7 / 2 := by
    rcases mul_eq_zero.mp hz with h | h
    · exact False.elim (h₃ (sub_eq_zero.mp h))
    · linarith
  constructor
  · exact hs
  · nlinarith [h₀ a, h₁, hs]
theorem DtrGoal (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : 1 / (a - 1) + 1 / (b - 1) = (-1) := by
  have ha : a - 1 ≠ 0 := by
    intro h
    have ha' : a = 1 := sub_eq_zero.mp h
    rw [ha', h₀] at h₁
    norm_num at h₁
  have hb : b - 1 ≠ 0 := by
    intro h
    have hb' : b = 1 := sub_eq_zero.mp h
    rw [hb', h₀] at h₂
    norm_num at h₂
  field_simp [ha, hb]
  nlinarith [(@DtrLemma12 a b f h₀ h₁ h₂ h₃).1, (@DtrLemma12 a b f h₀ h₁ h₂ h₃).2]
example (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : (1 / (a - 1) + 1 / (b - 1) = (-1)) := @DtrGoal a b f h₀ h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_M123_prefix_3_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M123_prefix_3_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M123_prefix_3_2_full.DtrLemma12".toName]
  logInfo ("S2PASS/M123_prefix_3_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M123_prefix_3_3_lemma
theorem DtrLemma33 (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : (a - 1) * (b - 1) ≠ 0 := by
  have ha : 2 * a ^ 2 - 7 * a + 2 = 0 := by simpa [h₀] using h₁
  have hb : 2 * b ^ 2 - 7 * b + 2 = 0 := by simpa [h₀] using h₂
  have ha1 : a - 1 ≠ 0 := by
    intro h
    have : a = 1 := by linarith
    subst a
    norm_num at ha
  have hb1 : b - 1 ≠ 0 := by
    intro h
    have : b = 1 := by linarith
    subst b
    norm_num at hb
  exact mul_ne_zero ha1 hb1
example (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : ((a - 1) * (b - 1) ≠ 0) := @DtrLemma33 a b f h₀ h₁ h₂ h₃
#print axioms DtrLemma33
end S2Run_M123_prefix_3_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M123_prefix_3_3_lemma.DtrLemma33".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M123_prefix_3_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M123_prefix_3_4_lemma
theorem DtrLemma34 (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : 2 * (a + b) - 7 = 0 := by
  have ha : 2 * a ^ 2 - 7 * a + 2 = 0 := by rw [← h₀]; exact h₁
  have hb : 2 * b ^ 2 - 7 * b + 2 = 0 := by rw [← h₀]; exact h₂
  have hf : (a - b) * (2 * (a + b) - 7) = 0 := by nlinarith [ha, hb]
  rcases mul_eq_zero.mp hf with h | h
  · exact False.elim (h₃ (sub_eq_zero.mp h))
  · exact h
example (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : (2 * (a + b) - 7 = 0) := @DtrLemma34 a b f h₀ h₁ h₂ h₃
#print axioms DtrLemma34
end S2Run_M123_prefix_3_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M123_prefix_3_4_lemma.DtrLemma34".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M123_prefix_3_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M123_prefix_3_4_full
theorem DtrLemma14 (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : a * b = 1 := by
  have ha : 2 * a ^ 2 - 7 * a + 2 = 0 := by rw [← h₀]; exact h₁
  have hb : 2 * b ^ 2 - 7 * b + 2 = 0 := by rw [← h₀]; exact h₂
  have hf : (a - b) * (2 * (a + b) - 7) = 0 := by nlinarith [ha, hb]
  have hs : 2 * (a + b) - 7 = 0 := by
    rcases mul_eq_zero.mp hf with h | h
    · exact False.elim (h₃ (sub_eq_zero.mp h))
    · exact h
  nlinarith [ha, hs]
theorem DtrGoal (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : 1 / (a - 1) + 1 / (b - 1) = (-1) := by
  have ha : 2 * a ^ 2 - 7 * a + 2 = 0 := by rw [← h₀]; exact h₁
  have hb : 2 * b ^ 2 - 7 * b + 2 = 0 := by rw [← h₀]; exact h₂
  have hf : (a - b) * (2 * (a + b) - 7) = 0 := by nlinarith [ha, hb]
  have hs : 2 * (a + b) - 7 = 0 := by
    rcases mul_eq_zero.mp hf with h | h
    · exact False.elim (h₃ (sub_eq_zero.mp h))
    · exact h
  have ha1 : a - 1 ≠ 0 := by
    intro h
    have hae : a = 1 := sub_eq_zero.mp h
    subst a
    norm_num [h₀] at h₁
  have hb1 : b - 1 ≠ 0 := by
    intro h
    have hbe : b = 1 := sub_eq_zero.mp h
    subst b
    norm_num [h₀] at h₂
  field_simp
  nlinarith [(@DtrLemma14 a b f h₀ h₁ h₂ h₃), hs]
example (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : (1 / (a - 1) + 1 / (b - 1) = (-1)) := @DtrGoal a b f h₀ h₁ h₂ h₃
#print axioms DtrGoal
end S2Run_M123_prefix_3_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M123_prefix_3_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M123_prefix_3_4_full.DtrLemma14".toName]
  logInfo ("S2PASS/M123_prefix_3_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_prefix_1_4_lemma
theorem DtrLemma14 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by
  exact_mod_cast h₀
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∏ i ∈ Finset.range n, (a i : ℝ) = 1) := @DtrLemma14 a n h₀
#print axioms DtrLemma14
end S2Run_M047_prefix_1_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_prefix_1_4_lemma.DtrLemma14".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_prefix_1_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_prefix_2_1_lemma
theorem DtrLemma21 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∀ i ∈ Finset.range n, a i ≠ 0 := by
  intro i hi
  have hp : (∏ j ∈ Finset.range n, a j) ≠ 0 := by rw [h₀]; exact one_ne_zero
  exact (Finset.prod_ne_zero_iff.mp hp) i hi
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∀ i ∈ Finset.range n, a i ≠ 0) := @DtrLemma21 a n h₀
#print axioms DtrLemma21
end S2Run_M047_prefix_2_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_prefix_2_1_lemma.DtrLemma21".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_prefix_2_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_prefix_2_4_lemma
theorem DtrLemma24 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by
  exact_mod_cast h₀
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∏ i ∈ Finset.range n, (a i : ℝ) = 1) := @DtrLemma24 a n h₀
#print axioms DtrLemma24
end S2Run_M047_prefix_2_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_prefix_2_4_lemma.DtrLemma24".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_prefix_2_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_prefix_3_3_lemma
theorem DtrLemma33 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∀ i ∈ Finset.range n, 0 < a i := by
  intro i hi
  have hp : ∏ j ∈ Finset.range n, a j ≠ 0 := by rw [h₀]; exact one_ne_zero
  have ha := (Finset.prod_ne_zero_iff.mp hp) i hi
  exact lt_of_le_of_ne (zero_le) (Ne.symm ha)
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∀ i ∈ Finset.range n, 0 < a i) := @DtrLemma33 a n h₀
#print axioms DtrLemma33
end S2Run_M047_prefix_3_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_prefix_3_3_lemma.DtrLemma33".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_prefix_3_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M047_prefix_3_4_lemma
theorem DtrLemma34 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by
  exact_mod_cast h₀
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : (∏ i ∈ Finset.range n, (a i : ℝ) = 1) := @DtrLemma34 a n h₀
#print axioms DtrLemma34
end S2Run_M047_prefix_3_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M047_prefix_3_4_lemma.DtrLemma34".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M047_prefix_3_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
