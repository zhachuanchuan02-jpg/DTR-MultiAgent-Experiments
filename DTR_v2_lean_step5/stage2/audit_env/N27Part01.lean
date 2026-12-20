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
namespace S2Run_F0141_on0_4_1_lemma
theorem DtrLemma41 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < g + z ∧ 1 < x + y := by
  intro x y z g hx hy hz hg
  omega
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < g + z ∧ 1 < x + y) := @DtrLemma41 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma41
end S2Run_F0141_on0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_on0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_on0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_on0_5_1_lemma
theorem DtrLemma51 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < g + z ∧ 1 < x + y := by
  intro x y z g hx hy hz hg
  omega
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < g + z ∧ 1 < x + y) := @DtrLemma51 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma51
end S2Run_F0141_on0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_on0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_on0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_on0_5_2_lemma
theorem DtrLemma52 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : Nat.Coprime (a / Nat.gcd a c) (c / Nat.gcd a c) := by
  apply Nat.coprime_div_gcd_div_gcd
  rw [Nat.gcd_comm]
  exact Nat.gcd_pos_of_pos_right c h₀
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (Nat.Coprime (a / Nat.gcd a c) (c / Nat.gcd a c)) := @DtrLemma52 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma52
end S2Run_F0141_on0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_on0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_on0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_on0_5_3_lemma
theorem DtrLemma53 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ x y k g : ℕ, 0 < x → 0 < y → 0 < k → 0 < g → 1 < g + k ∧ 1 < x + y := by
  intro x y k g hx hy hk hg
  omega
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ x y k g : ℕ, 0 < x → 0 < y → 0 < k → 0 < g → 1 < g + k ∧ 1 < x + y) := @DtrLemma53 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma53
end S2Run_F0141_on0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_on0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_on0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_on0_5_4_lemma
theorem DtrLemma54 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < g + z ∧ 1 < x + y := by
  intro x y z g hx hy hz hg
  constructor <;> omega
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < g + z ∧ 1 < x + y) := @DtrLemma54 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma54
end S2Run_F0141_on0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_on0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_on0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_on0_6_3_lemma
theorem DtrLemma63 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ x y k g : ℕ, 0 < x → 0 < y → 0 < k → 0 < g → 1 < g + k ∧ 1 < x + y := by
  intro x y k g hx hy hk hg
  omega
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ x y k g : ℕ, 0 < x → 0 < y → 0 < k → 0 < g → 1 < g + k ∧ 1 < x + y) := @DtrLemma63 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma63
end S2Run_F0141_on0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_on0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_on0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_on0_6_4_lemma
theorem DtrLemma64 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < g + z ∧ 1 < x + y := by
  intro x y z g hx hy hz hg
  omega
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < g + z ∧ 1 < x + y) := @DtrLemma64 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma64
end S2Run_F0141_on0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_on0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_on0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_on2_4_1_lemma
theorem DtrLemma41 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < g + z ∧ 1 < x + y := by
  intro x y z g hx hy hz hg
  constructor <;> omega
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < g + z ∧ 1 < x + y) := @DtrLemma41 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma41
end S2Run_F0141_on2_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_on2_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_on2_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_on2_4_2_lemma
theorem DtrLemma42 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (a + b + c + d) * (a + b + c + d) = (a + b + c + d) * (a + b + c + d) := by
  rfl
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ((a + b + c + d) * (a + b + c + d) = (a + b + c + d) * (a + b + c + d)) := @DtrLemma42 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma42
end S2Run_F0141_on2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_on2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_on2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_on2_5_1_lemma
theorem DtrLemma51 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < g + z ∧ 1 < x + y := by
  intro x y z g hx hy hz hg
  omega
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < g + z ∧ 1 < x + y) := @DtrLemma51 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma51
end S2Run_F0141_on2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_on2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_on2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_on2_5_2_lemma
theorem DtrLemma52 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (a + b + c + d) * (a + b + c + d) = (a + b + c + d) * (a + b + c + d) := by
  rfl
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ((a + b + c + d) * (a + b + c + d) = (a + b + c + d) * (a + b + c + d)) := @DtrLemma52 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma52
end S2Run_F0141_on2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_on2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_on2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_on2_5_3_lemma
theorem DtrLemma53 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ g x y k : ℕ, g * x + y * k + g * y + x * k = (g + k) * (x + y) := by
  intro g x y k
  ring
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ g x y k : ℕ, g * x + y * k + g * y + x * k = (g + k) * (x + y)) := @DtrLemma53 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma53
end S2Run_F0141_on2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_on2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_on2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_on2_6_2_lemma
theorem DtrLemma62 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ g x y k : ℕ, g * x + y * k + g * y + x * k = (g + k) * (x + y) := by
  intro g x y k
  ring
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ g x y k : ℕ, g * x + y * k + g * y + x * k = (g + k) * (x + y)) := @DtrLemma62 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma62
end S2Run_F0141_on2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_on2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_on2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_on2_6_4_lemma
theorem DtrLemma64 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ g x y k : ℕ, 0 < g → 0 < k → 0 < x → 0 < y → 1 < (g + k) * (x + y) := by
  intro g x y k hg hk hx hy
  by_cases h : x + y = 1
  · have hx1 : x = 1 := by omega
    have hy1 : y = 1 := by omega
    subst x
    subst y
    nlinarith
  · have hxy : 1 < x + y := by omega
    have hgk : 1 < g + k := by omega
    nlinarith
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ g x y k : ℕ, 0 < g → 0 < k → 0 < x → 0 < y → 1 < (g + k) * (x + y)) := @DtrLemma64 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma64
end S2Run_F0141_on2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_on2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_on2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_on1_4_1_lemma
theorem DtrLemma41 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < g + z ∧ 1 < x + y := by
  intro x y z g hx hy hz hg
  omega
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < g + z ∧ 1 < x + y) := @DtrLemma41 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma41
end S2Run_F0141_on1_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_on1_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_on1_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_on1_5_1_lemma
theorem DtrLemma51 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < g + z ∧ 1 < x + y := by
  intro x y z g hx hy hz hg
  constructor <;> omega
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < g + z ∧ 1 < x + y) := @DtrLemma51 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma51
end S2Run_F0141_on1_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_on1_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_on1_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_on1_6_1_lemma
theorem DtrLemma61 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < g + z ∧ 1 < x + y := by
  intro x y z g hx hy hz hg
  constructor <;> omega
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < g + z ∧ 1 < x + y) := @DtrLemma61 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma61
end S2Run_F0141_on1_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_on1_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_on1_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_on4_4_3_lemma
theorem DtrLemma43 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ g x y k : ℕ, Nat.Coprime x y → g * x * (y * k) = g * y * (x * k) → (g + k) * (x + y) = g * x + y * k + (g * y + x * k) := by
  intro g x y k hc h
  ring
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ g x y k : ℕ, Nat.Coprime x y → g * x * (y * k) = g * y * (x * k) → (g + k) * (x + y) = g * x + y * k + (g * y + x * k)) := @DtrLemma43 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma43
end S2Run_F0141_on4_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_on4_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_on4_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_on4_5_3_lemma
theorem DtrLemma53 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ g x y k : ℕ, Nat.Coprime x y → g * x * (y * k) = g * y * (x * k) → (g + k) * (x + y) = g * x + y * k + (g * y + x * k) := by
  intro g x y k hcop heq
  calc
    (g + k) * (x + y) = g * x + y * k + (g * y + x * k) := by ring
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ g x y k : ℕ, Nat.Coprime x y → g * x * (y * k) = g * y * (x * k) → (g + k) * (x + y) = g * x + y * k + (g * y + x * k)) := @DtrLemma53 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma53
end S2Run_F0141_on4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_on4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_on4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_on4_6_2_lemma
theorem DtrLemma53 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ g x y k : ℕ, Nat.Coprime x y → g * x * (y * k) = g * y * (x * k) → (g + k) * (x + y) = g * x + y * k + (g * y + x * k) := by
  intro g x y k hcop heq
  calc
    (g + k) * (x + y) = g * x + y * k + (g * y + x * k) := by ring
theorem DtrLemma62 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ g x y k : ℕ, Nat.Coprime x y → g * x * (y * k) = g * y * (x * k) → (g + k) * (x + y) = g * x + y * k + (g * y + x * k) := by
  exact (@DtrLemma53 a b c d h₀ h₁ h₂ h₃ h₄)
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ g x y k : ℕ, Nat.Coprime x y → g * x * (y * k) = g * y * (x * k) → (g + k) * (x + y) = g * x + y * k + (g * y + x * k)) := @DtrLemma62 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma62
end S2Run_F0141_on4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_on4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0141_on4_6_2_lemma.DtrLemma53".toName]
  logInfo ("S2PASS/F0141_on4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_on4_6_3_lemma
theorem DtrLemma43 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ g x y k : ℕ, Nat.Coprime x y → g * x * (y * k) = g * y * (x * k) → (g + k) * (x + y) = g * x + y * k + (g * y + x * k) := by
  intro g x y k hc h
  ring
theorem DtrLemma63 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ g x y k : ℕ, Nat.Coprime x y → g * x * (y * k) = g * y * (x * k) → (g + k) * (x + y) = g * x + y * k + (g * y + x * k) := by
  exact (@DtrLemma43 a b c d h₀ h₁ h₂ h₃ h₄)
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ g x y k : ℕ, Nat.Coprime x y → g * x * (y * k) = g * y * (x * k) → (g + k) * (x + y) = g * x + y * k + (g * y + x * k)) := @DtrLemma63 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma63
end S2Run_F0141_on4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_on4_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0141_on4_6_3_lemma.DtrLemma43".toName]
  logInfo ("S2PASS/F0141_on4_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_on4_6_4_lemma
theorem DtrLemma64 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ a c : ℕ, 0 < a → 0 < c → Nat.Coprime (a / Nat.gcd a c) (c / Nat.gcd a c) := by
  intro a c ha hc
  exact Nat.coprime_div_gcd_div_gcd (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left a c) ha)
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ a c : ℕ, 0 < a → 0 < c → Nat.Coprime (a / Nat.gcd a c) (c / Nat.gcd a c)) := @DtrLemma64 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma64
end S2Run_F0141_on4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_on4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_on4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_off2_4_1_lemma
theorem DtrLemma41 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < g + z ∧ 1 < x + y := by
  intro x y z g hx hy hz hg
  omega
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < g + z ∧ 1 < x + y) := @DtrLemma41 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma41
end S2Run_F0141_off2_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_off2_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_off2_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_off2_5_1_lemma
theorem DtrLemma51 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < g + z ∧ 1 < x + y := by
  intro x y z g hx hy hz hg
  constructor <;> omega
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < g + z ∧ 1 < x + y) := @DtrLemma51 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma51
end S2Run_F0141_off2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_off2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_off2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_off2_5_3_lemma
theorem DtrLemma53 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : a + b + c + d ≥ 4 := by
  omega
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (a + b + c + d ≥ 4) := @DtrLemma53 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma53
end S2Run_F0141_off2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_off2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_off2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0141_off2_6_3_lemma
theorem DtrLemma63 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : a + b + c + d ≥ 4 := by
  omega
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : (a + b + c + d ≥ 4) := @DtrLemma63 a b c d h₀ h₁ h₂ h₃ h₄
#print axioms DtrLemma63
end S2Run_F0141_off2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0141_off2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0141_off2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0960_on3_4_2_lemma
theorem DtrLemma42 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 0 < x ^ 2 + y ^ 2 := by
  positivity
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (0 < x ^ 2 + y ^ 2) := @DtrLemma42 x y z hx hy hz
#print axioms DtrLemma42
end S2Run_F0960_on3_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0960_on3_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0960_on3_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0960_on3_5_2_lemma
theorem DtrLemma52 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 2 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 - (x + y + z) * (x * (y ^ 2 + z ^ 2) + y * (z ^ 2 + x ^ 2) + z * (x ^ 2 + y ^ 2)) = (x-y)^2*(x^2+x*y+y^2) + (y-z)^2*(y^2+y*z+z^2) + (z-x)^2*(z^2+z*x+x^2) + (x*y-y*z)^2 + (y*z-z*x)^2 + (z*x-x*y)^2 := by
  ring
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (2 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 - (x + y + z) * (x * (y ^ 2 + z ^ 2) + y * (z ^ 2 + x ^ 2) + z * (x ^ 2 + y ^ 2)) = (x-y)^2*(x^2+x*y+y^2) + (y-z)^2*(y^2+y*z+z^2) + (z-x)^2*(z^2+z*x+x^2) + (x*y-y*z)^2 + (y*z-z*x)^2 + (z*x-x*y)^2) := @DtrLemma52 x y z hx hy hz
#print axioms DtrLemma52
end S2Run_F0960_on3_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0960_on3_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0960_on3_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0960_on3_5_4_lemma
theorem DtrLemma54 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : ∀ x y z : ℝ, 2 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 ≥ (x + y + z) * (x * (y ^ 2 + z ^ 2) + y * (z ^ 2 + x ^ 2) + z * (x ^ 2 + y ^ 2)) := by
  intro x y z
  nlinarith [mul_nonneg (sq_nonneg (x - y)) (sq_nonneg (x + y)),
    mul_nonneg (sq_nonneg (y - z)) (sq_nonneg (y + z)),
    mul_nonneg (sq_nonneg (z - x)) (sq_nonneg (z + x)),
    sq_nonneg (x * y - y * z), sq_nonneg (y * z - z * x),
    sq_nonneg (z * x - x * y)]
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (∀ x y z : ℝ, 2 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 ≥ (x + y + z) * (x * (y ^ 2 + z ^ 2) + y * (z ^ 2 + x ^ 2) + z * (x ^ 2 + y ^ 2))) := @DtrLemma54 x y z hx hy hz
#print axioms DtrLemma54
end S2Run_F0960_on3_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0960_on3_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0960_on3_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0960_on3_6_2_lemma
theorem DtrLemma62 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 2 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 - (x + y + z) * (x * (y ^ 2 + z ^ 2) + y * (z ^ 2 + x ^ 2) + z * (x ^ 2 + y ^ 2)) = (x-y)^2*(x^2+x*y+y^2) + (y-z)^2*(y^2+y*z+z^2) + (z-x)^2*(z^2+z*x+x^2) + (x*y-y*z)^2 + (y*z-z*x)^2 + (z*x-x*y)^2 := by
  ring
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (2 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 - (x + y + z) * (x * (y ^ 2 + z ^ 2) + y * (z ^ 2 + x ^ 2) + z * (x ^ 2 + y ^ 2)) = (x-y)^2*(x^2+x*y+y^2) + (y-z)^2*(y^2+y*z+z^2) + (z-x)^2*(z^2+z*x+x^2) + (x*y-y*z)^2 + (y*z-z*x)^2 + (z*x-x*y)^2) := @DtrLemma62 x y z hx hy hz
#print axioms DtrLemma62
end S2Run_F0960_on3_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0960_on3_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0960_on3_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0960_on0_4_2_lemma
theorem DtrLemma42 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : x ^ 4 + 4 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) ≥ 4 * x * y * z * (x + y + z) := by
  have h1 : x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 ≤ x ^ 4 + y ^ 4 + z ^ 4 := by
    nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (y ^ 2 - z ^ 2), sq_nonneg (z ^ 2 - x ^ 2)]
  have h2 : x * y * z * (x + y + z) ≤ x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 := by
    nlinarith [sq_nonneg (x * y - y * z), sq_nonneg (y * z - z * x), sq_nonneg (z * x - x * y)]
  nlinarith
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (x ^ 4 + 4 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) ≥ 4 * x * y * z * (x + y + z)) := @DtrLemma42 x y z hx hy hz
#print axioms DtrLemma42
end S2Run_F0960_on0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0960_on0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0960_on0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0960_on0_5_4_lemma
theorem DtrLemma54 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 2 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 ≥ (x + y + z) * (x ^ 2 * y + x ^ 2 * z + y ^ 2 * x + y ^ 2 * z + z ^ 2 * x + z ^ 2 * y) := by
  have hxy : 0 ≤ (x - y) ^ 2 * (x ^ 2 + x * y + y ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have hxz : 0 ≤ (x - z) ^ 2 * (x ^ 2 + x * z + z ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have hyz : 0 ≤ (y - z) ^ 2 * (y ^ 2 + y * z + z ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have hp : x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 ≥ x * y * z * (x + y + z) := by
    nlinarith [mul_nonneg (mul_nonneg hx.le hy.le) hz.le,
      mul_nonneg (mul_nonneg hy.le hz.le) hx.le,
      mul_nonneg (mul_nonneg hz.le hx.le) hy.le]
  nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (y ^ 2 - z ^ 2),
    sq_nonneg (z ^ 2 - x ^ 2)]
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (2 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 ≥ (x + y + z) * (x ^ 2 * y + x ^ 2 * z + y ^ 2 * x + y ^ 2 * z + z ^ 2 * x + z ^ 2 * y)) := @DtrLemma54 x y z hx hy hz
#print axioms DtrLemma54
end S2Run_F0960_on0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0960_on0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0960_on0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0960_on0_6_2_lemma
theorem DtrLemma54 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 2 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 ≥ (x + y + z) * (x ^ 2 * y + x ^ 2 * z + y ^ 2 * x + y ^ 2 * z + z ^ 2 * x + z ^ 2 * y) := by
  have hxy : 0 ≤ (x - y) ^ 2 * (x ^ 2 + x * y + y ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have hxz : 0 ≤ (x - z) ^ 2 * (x ^ 2 + x * z + z ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have hyz : 0 ≤ (y - z) ^ 2 * (y ^ 2 + y * z + z ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have hp : x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 ≥ x * y * z * (x + y + z) := by
    nlinarith [mul_nonneg (mul_nonneg hx.le hy.le) hz.le,
      mul_nonneg (mul_nonneg hy.le hz.le) hx.le,
      mul_nonneg (mul_nonneg hz.le hx.le) hy.le]
  nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (y ^ 2 - z ^ 2),
    sq_nonneg (z ^ 2 - x ^ 2)]
theorem DtrLemma62 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 2 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 ≥ (x + y + z) * (x ^ 2 * y + x ^ 2 * z + y ^ 2 * x + y ^ 2 * z + z ^ 2 * x + z ^ 2 * y) := by
  exact (@DtrLemma54 x y z hx hy hz)
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (2 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 ≥ (x + y + z) * (x ^ 2 * y + x ^ 2 * z + y ^ 2 * x + y ^ 2 * z + z ^ 2 * x + z ^ 2 * y)) := @DtrLemma62 x y z hx hy hz
#print axioms DtrLemma62
end S2Run_F0960_on0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0960_on0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0960_on0_6_2_lemma.DtrLemma54".toName]
  logInfo ("S2PASS/F0960_on0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0960_on0_6_3_lemma
theorem DtrLemma54 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 2 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 ≥ (x + y + z) * (x ^ 2 * y + x ^ 2 * z + y ^ 2 * x + y ^ 2 * z + z ^ 2 * x + z ^ 2 * y) := by
  have hxy : 0 ≤ (x - y) ^ 2 * (x ^ 2 + x * y + y ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have hxz : 0 ≤ (x - z) ^ 2 * (x ^ 2 + x * z + z ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have hyz : 0 ≤ (y - z) ^ 2 * (y ^ 2 + y * z + z ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have hp : x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 ≥ x * y * z * (x + y + z) := by
    nlinarith [mul_nonneg (mul_nonneg hx.le hy.le) hz.le,
      mul_nonneg (mul_nonneg hy.le hz.le) hx.le,
      mul_nonneg (mul_nonneg hz.le hx.le) hy.le]
  nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (y ^ 2 - z ^ 2),
    sq_nonneg (z ^ 2 - x ^ 2)]
theorem DtrLemma63 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 2 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 ≥ (x + y + z) * (x ^ 2 * y + x ^ 2 * z + y ^ 2 * x + y ^ 2 * z + z ^ 2 * x + z ^ 2 * y) := by
  exact (@DtrLemma54 x y z hx hy hz)
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (2 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 ≥ (x + y + z) * (x ^ 2 * y + x ^ 2 * z + y ^ 2 * x + y ^ 2 * z + z ^ 2 * x + z ^ 2 * y)) := @DtrLemma63 x y z hx hy hz
#print axioms DtrLemma63
end S2Run_F0960_on0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0960_on0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0960_on0_6_3_lemma.DtrLemma54".toName]
  logInfo ("S2PASS/F0960_on0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0960_on0_6_4_lemma
theorem DtrLemma54 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 2 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 ≥ (x + y + z) * (x ^ 2 * y + x ^ 2 * z + y ^ 2 * x + y ^ 2 * z + z ^ 2 * x + z ^ 2 * y) := by
  have hxy : 0 ≤ (x - y) ^ 2 * (x ^ 2 + x * y + y ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have hxz : 0 ≤ (x - z) ^ 2 * (x ^ 2 + x * z + z ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have hyz : 0 ≤ (y - z) ^ 2 * (y ^ 2 + y * z + z ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have hp : x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 ≥ x * y * z * (x + y + z) := by
    nlinarith [mul_nonneg (mul_nonneg hx.le hy.le) hz.le,
      mul_nonneg (mul_nonneg hy.le hz.le) hx.le,
      mul_nonneg (mul_nonneg hz.le hx.le) hy.le]
  nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (y ^ 2 - z ^ 2),
    sq_nonneg (z ^ 2 - x ^ 2)]
theorem DtrLemma64 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 2 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 ≥ (x + y + z) * (x ^ 2 * y + x ^ 2 * z + y ^ 2 * x + y ^ 2 * z + z ^ 2 * x + z ^ 2 * y) := by
  exact (@DtrLemma54 x y z hx hy hz)
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (2 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 ≥ (x + y + z) * (x ^ 2 * y + x ^ 2 * z + y ^ 2 * x + y ^ 2 * z + z ^ 2 * x + z ^ 2 * y)) := @DtrLemma64 x y z hx hy hz
#print axioms DtrLemma64
end S2Run_F0960_on0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0960_on0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0960_on0_6_4_lemma.DtrLemma54".toName]
  logInfo ("S2PASS/F0960_on0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0960_off0_4_1_lemma
theorem DtrLemma41 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 2 * (x^2 + y^2 + z^2)^2 - (x + y + z) * (x^2*y + x^2*z + y^2*x + y^2*z + z^2*x + z^2*y) = (x^2 + y^2 + z^2)^2 - 3*x*y*z*(x+y+z) + (x^4+y^4+z^4+x*y*z*(x+y+z) - (x^3*y+x^3*z+y^3*x+y^3*z+z^3*x+z^3*y)) := by
  ring
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (2 * (x^2 + y^2 + z^2)^2 - (x + y + z) * (x^2*y + x^2*z + y^2*x + y^2*z + z^2*x + z^2*y) = (x^2 + y^2 + z^2)^2 - 3*x*y*z*(x+y+z) + (x^4+y^4+z^4+x*y*z*(x+y+z) - (x^3*y+x^3*z+y^3*x+y^3*z+z^3*x+z^3*y))) := @DtrLemma41 x y z hx hy hz
#print axioms DtrLemma41
end S2Run_F0960_off0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0960_off0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0960_off0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0960_off0_6_4_lemma
theorem DtrLemma64 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 2 * a - b - c ≤ 4 * a ^ 3 / (b ^ 2 + c ^ 2) := by
  intro a b c ha hb hc
  have hd : 0 < b ^ 2 + c ^ 2 := by positivity
  rw [le_div_iff₀ hd]
  by_cases h : 2 * a ≤ b + c
  · nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  · have hs : 0 < b + c := by positivity
    have hs2 : b + c ≤ 2 * a := by linarith
    have hq : b ^ 2 + c ^ 2 ≤ (b + c) ^ 2 := by nlinarith [sq_nonneg (b - c)]
    have hp : (2 * a - (b + c)) * (b ^ 2 + c ^ 2) ≤
        (2 * a - (b + c)) * (b + c) ^ 2 :=
      mul_le_mul_of_nonneg_left hq (by linarith)
    have h1 : (b + c) * (2 * a - (b + c)) ≤ a ^ 2 := by
      nlinarith [sq_nonneg (b + c - a)]
    have h2 : (b + c) ^ 2 * (2 * a - (b + c)) ≤ a ^ 2 * (b + c) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (b + c))]
    have h3 : a ^ 2 * (b + c) ≤ 2 * a ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left hs2 (sq_nonneg a)]
    nlinarith
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 2 * a - b - c ≤ 4 * a ^ 3 / (b ^ 2 + c ^ 2)) := @DtrLemma64 x y z hx hy hz
#print axioms DtrLemma64
end S2Run_F0960_off0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0960_off0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0960_off0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0960_on4_4_3_lemma
theorem DtrLemma43 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 2 * (x^2 + y^2 + z^2)^2 ≥ (x + y + z) * (x * (y^2 + z^2) + y * (z^2 + x^2) + z * (x^2 + y^2)) := by
  have h1 := sq_nonneg (x^2 - y*z)
  have h2 := sq_nonneg (y^2 - z*x)
  have h3 := sq_nonneg (z^2 - x*y)
  have h4 := sq_nonneg (x*y)
  have h5 := sq_nonneg (y*z)
  have h6 := sq_nonneg (z*x)
  nlinarith
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (2 * (x^2 + y^2 + z^2)^2 ≥ (x + y + z) * (x * (y^2 + z^2) + y * (z^2 + x^2) + z * (x^2 + y^2))) := @DtrLemma43 x y z hx hy hz
#print axioms DtrLemma43
end S2Run_F0960_on4_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0960_on4_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0960_on4_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0960_on4_4_4_lemma
theorem DtrLemma44 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 2 * (x^4 + y^4 + z^4 + x^2*y^2 + y^2*z^2 + z^2*x^2) ≥ 3*x*y*z*(x+y+z) := by
  nlinarith [sq_nonneg (x^2-y*z), sq_nonneg (y^2-z*x), sq_nonneg (z^2-x*y)]
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (2 * (x^4 + y^4 + z^4 + x^2*y^2 + y^2*z^2 + z^2*x^2) ≥ 3*x*y*z*(x+y+z)) := @DtrLemma44 x y z hx hy hz
#print axioms DtrLemma44
end S2Run_F0960_on4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0960_on4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0960_on4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0960_on4_5_1_lemma
theorem DtrLemma43 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 2 * (x^2 + y^2 + z^2)^2 ≥ (x + y + z) * (x * (y^2 + z^2) + y * (z^2 + x^2) + z * (x^2 + y^2)) := by
  have h1 := sq_nonneg (x^2 - y*z)
  have h2 := sq_nonneg (y^2 - z*x)
  have h3 := sq_nonneg (z^2 - x*y)
  have h4 := sq_nonneg (x*y)
  have h5 := sq_nonneg (y*z)
  have h6 := sq_nonneg (z*x)
  nlinarith
theorem DtrLemma51 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 2 * (x^2 + y^2 + z^2)^2 ≥ (x + y + z) * (x * (y^2 + z^2) + y * (z^2 + x^2) + z * (x^2 + y^2)) := by
  exact (@DtrLemma43 x y z hx hy hz)
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (2 * (x^2 + y^2 + z^2)^2 ≥ (x + y + z) * (x * (y^2 + z^2) + y * (z^2 + x^2) + z * (x^2 + y^2))) := @DtrLemma51 x y z hx hy hz
#print axioms DtrLemma51
end S2Run_F0960_on4_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0960_on4_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0960_on4_5_1_lemma.DtrLemma43".toName]
  logInfo ("S2PASS/F0960_on4_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0960_on4_5_3_lemma
theorem DtrLemma53 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 2 * (x^2 + y^2 + z^2)^2 ≥ (x + y + z) * (x * (y^2 + z^2) + y * (z^2 + x^2) + z * (x^2 + y^2)) := by
  nlinarith [sq_nonneg (x^2-y*z), sq_nonneg (y^2-z*x), sq_nonneg (z^2-x*y)]
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (2 * (x^2 + y^2 + z^2)^2 ≥ (x + y + z) * (x * (y^2 + z^2) + y * (z^2 + x^2) + z * (x^2 + y^2))) := @DtrLemma53 x y z hx hy hz
#print axioms DtrLemma53
end S2Run_F0960_on4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0960_on4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0960_on4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0960_on4_5_4_lemma
theorem DtrLemma54 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 2 * (x^2 + y^2 + z^2)^2 ≥ (x + y + z) * (x * (y^2 + z^2) + y * (z^2 + x^2) + z * (x^2 + y^2)) := by
  nlinarith [sq_nonneg (x^2-y*z), sq_nonneg (y^2-z*x), sq_nonneg (z^2-x*y)]
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (2 * (x^2 + y^2 + z^2)^2 ≥ (x + y + z) * (x * (y^2 + z^2) + y * (z^2 + x^2) + z * (x^2 + y^2))) := @DtrLemma54 x y z hx hy hz
#print axioms DtrLemma54
end S2Run_F0960_on4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0960_on4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0960_on4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0960_on4_6_1_lemma
theorem DtrLemma43 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 2 * (x^2 + y^2 + z^2)^2 ≥ (x + y + z) * (x * (y^2 + z^2) + y * (z^2 + x^2) + z * (x^2 + y^2)) := by
  have h1 := sq_nonneg (x^2 - y*z)
  have h2 := sq_nonneg (y^2 - z*x)
  have h3 := sq_nonneg (z^2 - x*y)
  have h4 := sq_nonneg (x*y)
  have h5 := sq_nonneg (y*z)
  have h6 := sq_nonneg (z*x)
  nlinarith
theorem DtrLemma51 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 2 * (x^2 + y^2 + z^2)^2 ≥ (x + y + z) * (x * (y^2 + z^2) + y * (z^2 + x^2) + z * (x^2 + y^2)) := by
  exact (@DtrLemma43 x y z hx hy hz)
theorem DtrLemma61 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 2 * (x^2 + y^2 + z^2)^2 ≥ (x + y + z) * (x * (y^2 + z^2) + y * (z^2 + x^2) + z * (x^2 + y^2)) := by
  exact (@DtrLemma51 x y z hx hy hz)
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (2 * (x^2 + y^2 + z^2)^2 ≥ (x + y + z) * (x * (y^2 + z^2) + y * (z^2 + x^2) + z * (x^2 + y^2))) := @DtrLemma61 x y z hx hy hz
#print axioms DtrLemma61
end S2Run_F0960_on4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0960_on4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0960_on4_6_1_lemma.DtrLemma43".toName,"S2Run_F0960_on4_6_1_lemma.DtrLemma51".toName]
  logInfo ("S2PASS/F0960_on4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0960_on4_6_4_lemma
theorem DtrLemma64 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 2 * (x^2 + y^2 + z^2)^2 ≥ (x + y + z) * (x * (y^2 + z^2) + y * (z^2 + x^2) + z * (x^2 + y^2)) := by
  nlinarith [sq_nonneg (x^2-y*z), sq_nonneg (y^2-z*x), sq_nonneg (z^2-x*y)]
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (2 * (x^2 + y^2 + z^2)^2 ≥ (x + y + z) * (x * (y^2 + z^2) + y * (z^2 + x^2) + z * (x^2 + y^2))) := @DtrLemma64 x y z hx hy hz
#print axioms DtrLemma64
end S2Run_F0960_on4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0960_on4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0960_on4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0960_on2_4_4_lemma
theorem DtrLemma44 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 4 * x * y * z * (x + y + z) ≤ 4 * (x ^ 4 + y ^ 4 + z ^ 4) := by
  have h1 : 4 * x ^ 2 * (y * z) ≤ 2 * x ^ 4 + y ^ 4 + z ^ 4 := by
    nlinarith [sq_nonneg (y ^ 2 - z ^ 2), sq_nonneg (x ^ 2 - y * z)]
  have h2 : 4 * y ^ 2 * (z * x) ≤ 2 * y ^ 4 + z ^ 4 + x ^ 4 := by
    nlinarith [sq_nonneg (z ^ 2 - x ^ 2), sq_nonneg (y ^ 2 - z * x)]
  have h3 : 4 * z ^ 2 * (x * y) ≤ 2 * z ^ 4 + x ^ 4 + y ^ 4 := by
    nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (z ^ 2 - x * y)]
  nlinarith
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (4 * x * y * z * (x + y + z) ≤ 4 * (x ^ 4 + y ^ 4 + z ^ 4)) := @DtrLemma44 x y z hx hy hz
#print axioms DtrLemma44
end S2Run_F0960_on2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0960_on2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0960_on2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0960_on2_5_3_lemma
theorem DtrLemma53 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : x ^ 3 / (y ^ 2 + z ^ 2) ≥ x - (y + z) / 2 := by
  have hd : 0 < y ^ 2 + z ^ 2 := by positivity
  by_cases h : y + z ≤ 2 * x
  · apply (le_div_iff₀ hd).2
    have hs : 0 ≤ x - (y + z) / 2 := by linarith
    have hD : y ^ 2 + z ^ 2 ≤ 2 * x * (y + z) := by
      nlinarith [sq_nonneg (y - z), mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ y + z)]
    have hm := mul_le_mul_of_nonneg_left hD hs
    have hp : 0 ≤ x * (x - (y + z)) ^ 2 := mul_nonneg (le_of_lt hx) (sq_nonneg _)
    nlinarith
  · have hr : x - (y + z) / 2 ≤ 0 := by linarith
    have hl : 0 ≤ x ^ 3 / (y ^ 2 + z ^ 2) := by positivity
    linarith
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (x ^ 3 / (y ^ 2 + z ^ 2) ≥ x - (y + z) / 2) := @DtrLemma53 x y z hx hy hz
#print axioms DtrLemma53
end S2Run_F0960_on2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0960_on2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0960_on2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0960_on2_6_4_lemma
theorem DtrLemma64 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a ^ 3 / (b ^ 2 + c ^ 2) ≥ a - (b + c) / 2 := by
  intro a b c ha hb hc
  have hd : 0 < b ^ 2 + c ^ 2 := by positivity
  by_cases h : 2 * a ≤ b + c
  · have hq : 0 ≤ a ^ 3 / (b ^ 2 + c ^ 2) := by positivity
    linarith
  · have hs : b + c ≤ 2 * a := by linarith
    have hs0 : 0 ≤ b + c := by linarith
    have h1 : b ^ 2 + c ^ 2 ≤ (b + c) ^ 2 := by
      nlinarith [sq_nonneg b, sq_nonneg c]
    have h2 : (b + c) ^ 2 ≤ 2 * a * (b + c) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hs) hs0]
    have h3 : 2 * a * (b + c) * (2 * a - (b + c)) ≤ 2 * a ^ 3 := by
      nlinarith [mul_nonneg (le_of_lt ha) (sq_nonneg (b + c - a))]
    have h4 : (2 * a - (b + c)) * (b ^ 2 + c ^ 2) ≤ 2 * a ^ 3 := by
      have ht : 0 ≤ 2 * a - (b + c) := by linarith
      nlinarith [mul_nonneg ht (sub_nonneg.mpr h1),
        mul_nonneg ht (sub_nonneg.mpr h2)]
    apply (le_div_iff₀ hd).2
    nlinarith
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a ^ 3 / (b ^ 2 + c ^ 2) ≥ a - (b + c) / 2) := @DtrLemma64 x y z hx hy hz
#print axioms DtrLemma64
end S2Run_F0960_on2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0960_on2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0960_on2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0960_off2_4_2_lemma
theorem DtrLemma42 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (x^2+y^2+z^2)^2 ≥ (x+y+z)*(x*y^2+y*z^2+z*x^2) := by
  have hB : x^2*y^2 + y^2*z^2 + z^2*x^2 ≥ x*y*z*(x+y+z) := by
    nlinarith [sq_nonneg (x*y-x*z), sq_nonneg (y*z-x*y), sq_nonneg (z*x-y*z)]
  have h1 : 4*x*y^3 ≤ x^4+3*y^4 := by
    have h := mul_nonneg (sq_nonneg (x-y))
      (show 0 ≤ x^2+2*x*y+3*y^2 by nlinarith [sq_nonneg x, sq_nonneg y])
    nlinarith
  have h2 : 4*y*z^3 ≤ y^4+3*z^4 := by
    have h := mul_nonneg (sq_nonneg (y-z))
      (show 0 ≤ y^2+2*y*z+3*z^2 by nlinarith [sq_nonneg y, sq_nonneg z])
    nlinarith
  have h3 : 4*z*x^3 ≤ z^4+3*x^4 := by
    have h := mul_nonneg (sq_nonneg (z-x))
      (show 0 ≤ z^2+2*z*x+3*x^2 by nlinarith [sq_nonneg z, sq_nonneg x])
    nlinarith
  nlinarith
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : ((x^2+y^2+z^2)^2 ≥ (x+y+z)*(x*y^2+y*z^2+z*x^2)) := @DtrLemma42 x y z hx hy hz
#print axioms DtrLemma42
end S2Run_F0960_off2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0960_off2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0960_off2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0960_off2_5_2_lemma
theorem DtrLemma52 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 2 * (x^2 + y^2 + z^2)^2 ≥ (x + y + z) * (x*y^2 + y*z^2 + z*x^2) := by
  have h1 : 0 ≤ (x-y)^2 * ((x+y)^2 + 2*y^2) :=
    mul_nonneg (sq_nonneg (x-y)) (by positivity)
  have h2 : 0 ≤ (y-z)^2 * ((y+z)^2 + 2*z^2) :=
    mul_nonneg (sq_nonneg (y-z)) (by positivity)
  have h3 : 0 ≤ (z-x)^2 * ((z+x)^2 + 2*x^2) :=
    mul_nonneg (sq_nonneg (z-x)) (by positivity)
  have h4 : 0 ≤ x^2 * (y-z)^2 := mul_nonneg (sq_nonneg x) (sq_nonneg (y-z))
  have h5 : 0 ≤ y^2 * (z-x)^2 := mul_nonneg (sq_nonneg y) (sq_nonneg (z-x))
  have h6 : 0 ≤ z^2 * (x-y)^2 := mul_nonneg (sq_nonneg z) (sq_nonneg (x-y))
  nlinarith
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (2 * (x^2 + y^2 + z^2)^2 ≥ (x + y + z) * (x*y^2 + y*z^2 + z*x^2)) := @DtrLemma52 x y z hx hy hz
#print axioms DtrLemma52
end S2Run_F0960_off2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0960_off2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0960_off2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0960_off2_6_2_lemma
theorem DtrLemma62 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 2 * (x^2 + y^2 + z^2)^2 ≥ (x + y + z) * (x*(y^2+z^2) + y*(z^2+x^2) + z*(x^2+y^2)) := by
  have h1 : 0 ≤ (x-y)^2 * ((x+y)^2 + 2*y^2) := mul_nonneg (sq_nonneg (x-y)) (by positivity)
  have h2 : 0 ≤ (y-z)^2 * ((y+z)^2 + 2*z^2) := mul_nonneg (sq_nonneg (y-z)) (by positivity)
  have h3 : 0 ≤ (z-x)^2 * ((z+x)^2 + 2*x^2) := mul_nonneg (sq_nonneg (z-x)) (by positivity)
  have h4 : 0 ≤ x^2 * (y-z)^2 := mul_nonneg (sq_nonneg x) (sq_nonneg (y-z))
  have h5 : 0 ≤ y^2 * (z-x)^2 := mul_nonneg (sq_nonneg y) (sq_nonneg (z-x))
  have h6 : 0 ≤ z^2 * (x-y)^2 := mul_nonneg (sq_nonneg z) (sq_nonneg (x-y))
  nlinarith
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (2 * (x^2 + y^2 + z^2)^2 ≥ (x + y + z) * (x*(y^2+z^2) + y*(z^2+x^2) + z*(x^2+y^2))) := @DtrLemma62 x y z hx hy hz
#print axioms DtrLemma62
end S2Run_F0960_off2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0960_off2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0960_off2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0960_off2_6_3_lemma
theorem DtrLemma63 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : ∀ x y z : ℝ, 0 ≤ (x-y)^2*(x^2+x*y+y^2) + (y-z)^2*(y^2+y*z+z^2) + (z-x)^2*(z^2+z*x+x^2) := by
  intro x y z
  have h₁ : 0 ≤ (x-y)^2*(x^2+x*y+y^2) := mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x+y)])
  have h₂ : 0 ≤ (y-z)^2*(y^2+y*z+z^2) := mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg (y+z)])
  have h₃ : 0 ≤ (z-x)^2*(z^2+z*x+x^2) := mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg z, sq_nonneg x, sq_nonneg (z+x)])
  positivity
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (∀ x y z : ℝ, 0 ≤ (x-y)^2*(x^2+x*y+y^2) + (y-z)^2*(y^2+y*z+z^2) + (z-x)^2*(z^2+z*x+x^2)) := @DtrLemma63 x y z hx hy hz
#print axioms DtrLemma63
end S2Run_F0960_off2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0960_off2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0960_off2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_on4_5_3_lemma
theorem DtrLemma53 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, (a % 2 = b % 2) → (a + b) % 2 = 0 := by
  intro a b h
  omega
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, (a % 2 = b % 2) → (a + b) % 2 = 0) := @DtrLemma53 s h₀ h₁
#print axioms DtrLemma53
end S2Run_F1097_on4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_on4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_on4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_on4_5_4_lemma
theorem DtrLemma54 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → Even (a + b) := by
  intro a b h
  rcases Nat.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨k + b / 2, ?_⟩
    omega
  · refine ⟨k + b / 2 + 1, ?_⟩
    omega
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → Even (a + b)) := @DtrLemma54 s h₀ h₁
#print axioms DtrLemma54
end S2Run_F1097_on4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_on4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_on4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_on4_6_2_lemma
theorem DtrLemma62 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → (a + b) % 2 = 0 := by
  intro a b h
  omega
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → (a + b) % 2 = 0) := @DtrLemma62 s h₀ h₁
#print axioms DtrLemma62
end S2Run_F1097_on4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_on4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_on4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_off4_4_4_lemma
theorem DtrLemma44 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → Even (a + b) := by
  intro a b h
  rw [Nat.even_iff]
  omega
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → Even (a + b)) := @DtrLemma44 s h₀ h₁
#print axioms DtrLemma44
end S2Run_F1097_off4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_off4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_off4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_off4_6_1_lemma
theorem DtrLemma61 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → Even (a + b) := by
  intro a b h
  rcases Nat.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
    rcases Nat.even_or_odd b with ⟨l, hl⟩ | ⟨l, hl⟩ <;>
    simp only [Nat.even_iff, Nat.odd_iff] at h ⊢ <;>
    omega
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → Even (a + b)) := @DtrLemma61 s h₀ h₁
#print axioms DtrLemma61
end S2Run_F1097_off4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_off4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_off4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_on2_5_1_lemma
theorem DtrLemma51 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → Even (a + b) := by
  intro a b h
  use (a + b) / 2
  omega
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → Even (a + b)) := @DtrLemma51 s h₀ h₁
#print axioms DtrLemma51
end S2Run_F1097_on2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_on2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_on2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_on2_5_2_lemma
theorem DtrLemma52 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → Even (a + b) := by
  intro a b h
  rw [Nat.even_iff]
  omega
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → Even (a + b)) := @DtrLemma52 s h₀ h₁
#print axioms DtrLemma52
end S2Run_F1097_on2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_on2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_on2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_on2_6_2_lemma
theorem DtrLemma12 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → Even (a + b) := by
  intro a b h
  rw [Nat.even_add, Nat.even_iff, Nat.even_iff, h]
theorem DtrLemma62 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → Even (a + b) := by
  exact (@DtrLemma12 s h₀ h₁)
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → Even (a + b)) := @DtrLemma62 s h₀ h₁
#print axioms DtrLemma62
end S2Run_F1097_on2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_on2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F1097_on2_6_2_lemma.DtrLemma12".toName]
  logInfo ("S2PASS/F1097_on2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_on2_6_3_lemma
theorem DtrLemma63 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → Even (a + b) := by
  intro a b h
  rcases Nat.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rcases Nat.even_or_odd b with ⟨l, hl⟩ | ⟨l, hl⟩ <;> simp only [Nat.even_iff, hk, hl] at h ⊢ <;> omega
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → Even (a + b)) := @DtrLemma63 s h₀ h₁
#print axioms DtrLemma63
end S2Run_F1097_on2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_on2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_on2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_on2_6_4_lemma
theorem DtrLemma64 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → (a + b) % 2 = 0 := by
  intro a b h
  omega
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → (a + b) % 2 = 0) := @DtrLemma64 s h₀ h₁
#print axioms DtrLemma64
end S2Run_F1097_on2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_on2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_on2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_on3_4_2_lemma
theorem DtrLemma42 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → Even (a + b) := by
  intro a b h
  rw [Nat.even_iff]
  omega
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → Even (a + b)) := @DtrLemma42 s h₀ h₁
#print axioms DtrLemma42
end S2Run_F1097_on3_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_on3_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_on3_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_on3_5_1_lemma
theorem DtrLemma51 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → Even (a + b) := by
  intro a b h
  rw [Nat.even_iff]
  omega
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → Even (a + b)) := @DtrLemma51 s h₀ h₁
#print axioms DtrLemma51
end S2Run_F1097_on3_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_on3_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_on3_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_on3_6_1_lemma
theorem DtrLemma51 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → Even (a + b) := by
  intro a b h
  rw [Nat.even_iff]
  omega
theorem DtrLemma61 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → Even (a + b) := by
  exact (@DtrLemma51 s h₀ h₁)
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → Even (a + b)) := @DtrLemma61 s h₀ h₁
#print axioms DtrLemma61
end S2Run_F1097_on3_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_on3_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F1097_on3_6_1_lemma.DtrLemma51".toName]
  logInfo ("S2PASS/F1097_on3_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_on3_6_4_lemma
theorem DtrLemma64 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → Even (a + b) := by
  intro a b h
  rw [Nat.even_iff]
  omega
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → Even (a + b)) := @DtrLemma64 s h₀ h₁
#print axioms DtrLemma64
end S2Run_F1097_on3_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_on3_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_on3_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_off0_4_1_lemma
theorem DtrLemma11 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ n ∈ (10 ^ 2020).divisors, (Nat.factorization n 2) % 2 < 2 ∧ (Nat.factorization n 5) % 2 < 2 := by
  intro n hn
  constructor <;> omega
theorem DtrLemma41 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ n ∈ (10 ^ 2020).divisors, (Nat.factorization n 2) % 2 < 2 ∧ (Nat.factorization n 5) % 2 < 2 := by
  exact (@DtrLemma11 s h₀ h₁)
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ n ∈ (10 ^ 2020).divisors, (Nat.factorization n 2) % 2 < 2 ∧ (Nat.factorization n 5) % 2 < 2) := @DtrLemma41 s h₀ h₁
#print axioms DtrLemma41
end S2Run_F1097_off0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_off0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F1097_off0_4_1_lemma.DtrLemma11".toName]
  logInfo ("S2PASS/F1097_off0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_off0_5_2_lemma
theorem DtrLemma52 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → Even (a + b) := by
  intro a b h
  rw [Nat.even_iff]
  omega
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → Even (a + b)) := @DtrLemma52 s h₀ h₁
#print axioms DtrLemma52
end S2Run_F1097_off0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_off0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_off0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_on1_4_1_lemma
theorem DtrLemma41 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → Even (a + b) := by
  intro a b h
  rw [Nat.even_iff]
  omega
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → Even (a + b)) := @DtrLemma41 s h₀ h₁
#print axioms DtrLemma41
end S2Run_F1097_on1_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_on1_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_on1_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_on1_4_2_lemma
theorem DtrLemma42 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → Even (a + b) := by
  intro a b h
  rw [Nat.even_iff]
  omega
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → Even (a + b)) := @DtrLemma42 s h₀ h₁
#print axioms DtrLemma42
end S2Run_F1097_on1_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_on1_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_on1_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_on1_4_4_lemma
theorem DtrLemma44 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ (s : Finset ℕ) (h₁ : s.card = 5), ∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ (Nat.factorization m 2 % 2 = 0) = (Nat.factorization n 2 % 2 = 0) ∧ (Nat.factorization m 5 % 2 = 0) = (Nat.factorization n 5 % 2 = 0) := by
  intro s h₁
  classical
  let f : ℕ → Bool × Bool := fun d =>
    (Nat.factorization d 2 % 2 == 0, Nat.factorization d 5 % 2 == 0)
  have hm : ∀ d ∈ s, f d ∈ (Finset.univ : Finset (Bool × Bool)) := by
    intro d hd
    simp
  have hc : (Finset.univ : Finset (Bool × Bool)).card < s.card := by
    simp [h₁]
  obtain ⟨m, hm, n, hn, hmn, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hm
  refine ⟨m, hm, n, hn, hmn, ?_, ?_⟩
  · simpa [f] using congrArg Prod.fst heq
  · simpa [f] using congrArg Prod.snd heq
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ (s : Finset ℕ) (h₁ : s.card = 5), ∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ (Nat.factorization m 2 % 2 = 0) = (Nat.factorization n 2 % 2 = 0) ∧ (Nat.factorization m 5 % 2 = 0) = (Nat.factorization n 5 % 2 = 0)) := @DtrLemma44 s h₀ h₁
#print axioms DtrLemma44
end S2Run_F1097_on1_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_on1_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_on1_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_on1_5_1_lemma
theorem DtrLemma51 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → Even (a + b) := by
  intro a b h
  rw [Nat.even_iff]
  omega
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → Even (a + b)) := @DtrLemma51 s h₀ h₁
#print axioms DtrLemma51
end S2Run_F1097_on1_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_on1_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_on1_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_on1_5_3_lemma
theorem DtrLemma53 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → (a + b) % 2 = 0 := by
  intro a b h
  omega
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → (a + b) % 2 = 0) := @DtrLemma53 s h₀ h₁
#print axioms DtrLemma53
end S2Run_F1097_on1_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_on1_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_on1_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_on1_5_4_lemma
theorem DtrLemma54 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → (a + b) % 2 = 0 := by
  intro a b h
  omega
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → (a + b) % 2 = 0) := @DtrLemma54 s h₀ h₁
#print axioms DtrLemma54
end S2Run_F1097_on1_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_on1_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_on1_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_on1_6_1_lemma
theorem DtrLemma41 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → Even (a + b) := by
  intro a b h
  rw [Nat.even_iff]
  omega
theorem DtrLemma61 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → Even (a + b) := by
  exact (@DtrLemma41 s h₀ h₁)
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → Even (a + b)) := @DtrLemma61 s h₀ h₁
#print axioms DtrLemma61
end S2Run_F1097_on1_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_on1_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F1097_on1_6_1_lemma.DtrLemma41".toName]
  logInfo ("S2PASS/F1097_on1_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_on1_6_2_lemma
theorem DtrLemma62 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → (a + b) % 2 = 0 := by
  intro a b h
  omega
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → (a + b) % 2 = 0) := @DtrLemma62 s h₀ h₁
#print axioms DtrLemma62
end S2Run_F1097_on1_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_on1_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_on1_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_on1_6_3_lemma
theorem DtrLemma63 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → (a + b) % 2 = 0 := by
  intro a b h
  omega
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → (a + b) % 2 = 0) := @DtrLemma63 s h₀ h₁
#print axioms DtrLemma63
end S2Run_F1097_on1_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_on1_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_on1_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_on1_6_4_lemma
theorem DtrLemma64 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → (a + b) % 2 = 0 := by
  intro a b h
  omega
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → (a + b) % 2 = 0) := @DtrLemma64 s h₀ h₁
#print axioms DtrLemma64
end S2Run_F1097_on1_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_on1_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_on1_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_on0_4_1_lemma
theorem DtrLemma41 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ n : ℕ, (Nat.factorization n 2) % 2 < 2 ∧ (Nat.factorization n 5) % 2 < 2 := by
  intro n
  exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ n : ℕ, (Nat.factorization n 2) % 2 < 2 ∧ (Nat.factorization n 5) % 2 < 2) := @DtrLemma41 s h₀ h₁
#print axioms DtrLemma41
end S2Run_F1097_on0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_on0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_on0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_on0_4_2_lemma
theorem DtrLemma42 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → (a + b) % 2 = 0 := by
  intro a b h
  omega
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → (a + b) % 2 = 0) := @DtrLemma42 s h₀ h₁
#print axioms DtrLemma42
end S2Run_F1097_on0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_on0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_on0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_on0_5_1_lemma
theorem DtrLemma51 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → (a + b) % 2 = 0 := by
  intro a b h
  omega
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → (a + b) % 2 = 0) := @DtrLemma51 s h₀ h₁
#print axioms DtrLemma51
end S2Run_F1097_on0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_on0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_on0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_on0_5_4_lemma
theorem DtrLemma54 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → (a + b) % 2 = 0 := by
  intro a b h
  omega
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → (a + b) % 2 = 0) := @DtrLemma54 s h₀ h₁
#print axioms DtrLemma54
end S2Run_F1097_on0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_on0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_on0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_on0_6_4_lemma
theorem DtrLemma64 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ (s : Finset ℕ) (h : s.card = 5) (f : ℕ → Fin 2 × Fin 2), ∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ f m = f n := by
  intro s h f
  let g : {x // x ∈ s} → Fin 2 × Fin 2 := fun x => f x
  have hc : Fintype.card (Fin 2 × Fin 2) < Fintype.card {x // x ∈ s} := by
    simp [h]
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt g hc
  exact ⟨x, x.property, y, y.property, fun he => hxy (Subtype.ext he), hf⟩
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ (s : Finset ℕ) (h : s.card = 5) (f : ℕ → Fin 2 × Fin 2), ∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ f m = f n) := @DtrLemma64 s h₀ h₁
#print axioms DtrLemma64
end S2Run_F1097_on0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_on0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_on0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_off2_4_2_lemma
theorem DtrLemma42 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → (a + b) % 2 = 0 := by
  intro a b h
  omega
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → (a + b) % 2 = 0) := @DtrLemma42 s h₀ h₁
#print axioms DtrLemma42
end S2Run_F1097_off2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_off2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_off2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_off2_4_4_lemma
theorem DtrLemma44 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, (a % 2 == 0) = (b % 2 == 0) → a % 2 = b % 2 := by
  intro a b h
  have h' : (a % 2 = 0) ↔ (b % 2 = 0) := by simpa using h
  omega
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, (a % 2 == 0) = (b % 2 == 0) → a % 2 = b % 2) := @DtrLemma44 s h₀ h₁
#print axioms DtrLemma44
end S2Run_F1097_off2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_off2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_off2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_off2_5_1_lemma
theorem DtrLemma51 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ (s : Finset ℕ), s.card = 5 → Fintype.card (Fin 2 × Fin 2) < s.card := by
  intro s hs
  simp [hs]
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ (s : Finset ℕ), s.card = 5 → Fintype.card (Fin 2 × Fin 2) < s.card) := @DtrLemma51 s h₀ h₁
#print axioms DtrLemma51
end S2Run_F1097_off2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_off2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_off2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_off2_5_4_lemma
theorem DtrLemma54 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → (a % 2 == 0) = (b % 2 == 0) := by
  intro a b h
  rw [h]
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → (a % 2 == 0) = (b % 2 == 0)) := @DtrLemma54 s h₀ h₁
#print axioms DtrLemma54
end S2Run_F1097_off2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_off2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_off2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_off2_6_1_lemma
theorem DtrLemma61 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ (s : Finset ℕ), s.card = 5 → Fintype.card (Fin 2 × Fin 2) < Fintype.card s := by
  intro s hs
  simpa [hs] using (show Fintype.card (Fin 2 × Fin 2) < 5 by decide)
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ (s : Finset ℕ), s.card = 5 → Fintype.card (Fin 2 × Fin 2) < Fintype.card s) := @DtrLemma61 s h₀ h₁
#print axioms DtrLemma61
end S2Run_F1097_off2_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_off2_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_off2_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F1097_off2_6_4_lemma
theorem DtrLemma64 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ a b : ℕ, a % 2 = b % 2 → a % 2 + b % 2 = 0 ∨ a % 2 + b % 2 = 2 := by
  intro a b h
  omega
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : (∀ a b : ℕ, a % 2 = b % 2 → a % 2 + b % 2 = 0 ∨ a % 2 + b % 2 = 2) := @DtrLemma64 s h₀ h₁
#print axioms DtrLemma64
end S2Run_F1097_off2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F1097_off2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F1097_off2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_on0_4_3_lemma
theorem DtrLemma43 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  exact Real.sin_sq_add_cos_sq x
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.sin x ^ 2 + Real.cos x ^ 2 = 1) := @DtrLemma43 x h
#print axioms DtrLemma43
end S2Run_F2070_on0_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_on0_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_on0_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_on0_4_4_lemma
theorem DtrLemma44 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (7 : ℝ) / 4 ≤ 1 + Real.cos x ^ 2 + Real.sin x ^ 4 ∧ 1 + Real.cos x ^ 2 + Real.sin x ^ 4 ≤ 2 := by
  have hs := Real.sin_sq_add_cos_sq x
  constructor
  · nlinarith [sq_nonneg (Real.sin x ^ 2 - Real.cos x ^ 2)]
  · nlinarith [sq_nonneg (Real.sin x ^ 2 - 1)]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : ((7 : ℝ) / 4 ≤ 1 + Real.cos x ^ 2 + Real.sin x ^ 4 ∧ 1 + Real.cos x ^ 2 + Real.sin x ^ 4 ≤ 2) := @DtrLemma44 x h
#print axioms DtrLemma44
end S2Run_F2070_on0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_on0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_on0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_on0_6_1_lemma
theorem DtrLemma61 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.cos (1 + Real.cos x ^ 2 + Real.sin x ^ 4) ^ 2 = 27 / 196 := by
  nlinarith [Real.sin_sq_add_cos_sq (1 + Real.cos x ^ 2 + Real.sin x ^ 4)]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.cos (1 + Real.cos x ^ 2 + Real.sin x ^ 4) ^ 2 = 27 / 196) := @DtrLemma61 x h
#print axioms DtrLemma61
end S2Run_F2070_on0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_on0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_on0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_on0_6_4_lemma
theorem DtrLemma64 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.cos (1 + Real.cos x ^ 2 + Real.sin x ^ 4) ^ 2 = (3 * Real.sqrt 3 / 14) ^ 2 := by
  have hs := Real.sin_sq_add_cos_sq (1 + Real.cos x ^ 2 + Real.sin x ^ 4)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.cos (1 + Real.cos x ^ 2 + Real.sin x ^ 4) ^ 2 = (3 * Real.sqrt 3 / 14) ^ 2) := @DtrLemma64 x h
#print axioms DtrLemma64
end S2Run_F2070_on0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_on0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_on0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_off2_5_1_lemma
theorem DtrLemma51 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : 1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4 := by
  have hz : 1 - Real.sin x ^ 2 - Real.cos x ^ 2 = 0 := by
    linarith [Real.sin_sq_add_cos_sq x]
  have hf : (1 + Real.cos x ^ 2 + Real.sin x ^ 4) -
      (1 + Real.sin x ^ 2 + Real.cos x ^ 4) =
      (Real.cos x ^ 2 - Real.sin x ^ 2) *
        (1 - Real.sin x ^ 2 - Real.cos x ^ 2) := by ring
  rw [hz, mul_zero] at hf
  linarith
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4) := @DtrLemma51 x h
#print axioms DtrLemma51
end S2Run_F2070_off2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_off2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_off2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_off2_5_3_lemma
theorem DtrLemma53 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : 1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4 := by
  have hc : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq x]
  have hc4 : Real.cos x ^ 4 = (Real.cos x ^ 2) ^ 2 := by ring
  rw [hc4, hc]
  ring
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4) := @DtrLemma53 x h
#print axioms DtrLemma53
end S2Run_F2070_off2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_off2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_off2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_off2_6_3_lemma
theorem DtrLemma63 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : 1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4 := by
  have hc : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq x]
  have hc4 : Real.cos x ^ 4 = (Real.cos x ^ 2) ^ 2 := by ring
  rw [hc4, hc]
  ring
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4) := @DtrLemma63 x h
#print axioms DtrLemma63
end S2Run_F2070_off2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_off2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_off2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_off0_4_3_lemma
theorem DtrLemma43 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 ≤ 1 := by
  have h := Real.sin_sq_add_cos_sq x
  nlinarith [sq_nonneg (Real.cos x)]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.sin x ^ 2 ≤ 1) := @DtrLemma43 x h
#print axioms DtrLemma43
end S2Run_F2070_off0_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_off0_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_off0_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_off0_4_4_lemma
theorem DtrLemma44 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.pi / 2 < (7 : ℝ) / 4 := by
  have hp := Real.pi_lt_d2
  linarith
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.pi / 2 < (7 : ℝ) / 4) := @DtrLemma44 x h
#print axioms DtrLemma44
end S2Run_F2070_off0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_off0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_off0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_off0_5_3_lemma
theorem DtrLemma53 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  exact Real.sin_sq_add_cos_sq x
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.sin x ^ 2 + Real.cos x ^ 2 = 1) := @DtrLemma53 x h
#print axioms DtrLemma53
end S2Run_F2070_off0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_off0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_off0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_off0_5_4_lemma
theorem DtrLemma54 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  exact Real.sin_sq_add_cos_sq x
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.sin x ^ 2 + Real.cos x ^ 2 = 1) := @DtrLemma54 x h
#print axioms DtrLemma54
end S2Run_F2070_off0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_off0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_off0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_off0_6_3_lemma
theorem DtrLemma63 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  exact Real.sin_sq_add_cos_sq x
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.sin x ^ 2 + Real.cos x ^ 2 = 1) := @DtrLemma63 x h
#print axioms DtrLemma63
end S2Run_F2070_off0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_off0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_off0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_off0_6_4_lemma
theorem DtrLemma64 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  exact Real.sin_sq_add_cos_sq x
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.sin x ^ 2 + Real.cos x ^ 2 = 1) := @DtrLemma64 x h
#print axioms DtrLemma64
end S2Run_F2070_off0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_off0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_off0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_off4_4_2_lemma
theorem DtrLemma42 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : ∀ x : ℝ, 1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4 := by
  intro x
  have h := Real.sin_sq_add_cos_sq x
  have h2 := congrArg (fun z : ℝ => z ^ 2) h
  nlinarith [h2]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (∀ x : ℝ, 1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4) := @DtrLemma42 x h
#print axioms DtrLemma42
end S2Run_F2070_off4_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_off4_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_off4_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_off4_6_1_lemma
theorem DtrLemma61 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : ∀ x : ℝ, 1 + Real.sin x ^ 2 + Real.cos x ^ 4 = 1 + Real.cos x ^ 2 + Real.sin x ^ 4 := by
  intro x
  rw [show Real.sin x ^ 4 = (Real.sin x ^ 2) ^ 2 by ring,
      show Real.cos x ^ 4 = (Real.cos x ^ 2) ^ 2 by ring]
  nlinarith [Real.sin_sq_add_cos_sq x]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (∀ x : ℝ, 1 + Real.sin x ^ 2 + Real.cos x ^ 4 = 1 + Real.cos x ^ 2 + Real.sin x ^ 4) := @DtrLemma61 x h
#print axioms DtrLemma61
end S2Run_F2070_off4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_off4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_off4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_off4_6_2_lemma
theorem DtrLemma62 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : ∀ x : ℝ, Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  intro x
  exact Real.sin_sq_add_cos_sq x
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (∀ x : ℝ, Real.sin x ^ 2 + Real.cos x ^ 2 = 1) := @DtrLemma62 x h
#print axioms DtrLemma62
end S2Run_F2070_off4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_off4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_off4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_on4_4_1_lemma
theorem DtrLemma41 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  exact Real.sin_sq_add_cos_sq x
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.sin x ^ 2 + Real.cos x ^ 2 = 1) := @DtrLemma41 x h
#print axioms DtrLemma41
end S2Run_F2070_on4_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_on4_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_on4_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_on4_4_2_lemma
theorem DtrLemma42 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : 1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4 := by
  have h : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  linear_combination -(Real.cos x ^ 2 - Real.sin x ^ 2) * h
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4) := @DtrLemma42 x h
#print axioms DtrLemma42
end S2Run_F2070_on4_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_on4_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_on4_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_on4_4_4_lemma
theorem DtrLemma44 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : 1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4 := by
  have h := Real.sin_sq_add_cos_sq x
  nlinarith [h]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4) := @DtrLemma44 x h
#print axioms DtrLemma44
end S2Run_F2070_on4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_on4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_on4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_on4_5_2_lemma
theorem DtrLemma52 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : 1 + Real.sin x ^ 2 + Real.cos x ^ 4 ≤ 2 := by
  have h := Real.sin_sq_add_cos_sq x
  have hc : Real.cos x ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.sin x)]
  have hc0 : 0 ≤ Real.cos x ^ 2 := sq_nonneg _
  have hc4 : Real.cos x ^ 4 ≤ Real.cos x ^ 2 := by
    nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hc)]
  nlinarith
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (1 + Real.sin x ^ 2 + Real.cos x ^ 4 ≤ 2) := @DtrLemma52 x h
#print axioms DtrLemma52
end S2Run_F2070_on4_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_on4_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_on4_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_on4_6_4_lemma
theorem DtrLemma64 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : ∀ x : ℝ, Real.cos x ^ 2 ≤ 1 := by
  intro x
  nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x)]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (∀ x : ℝ, Real.cos x ^ 2 ≤ 1) := @DtrLemma64 x h
#print axioms DtrLemma64
end S2Run_F2070_on4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_on4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_on4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_on3_4_2_lemma
theorem DtrLemma42 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : ∀ x : ℝ, 1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4 := by
  intro x
  have hs : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  have hc : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith
  have hc4 : Real.cos x ^ 4 = (1 - Real.sin x ^ 2) ^ 2 := by
    calc
      Real.cos x ^ 4 = (Real.cos x ^ 2) ^ 2 := by ring
      _ = (1 - Real.sin x ^ 2) ^ 2 := by rw [hc]
  rw [hc, hc4]
  ring
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (∀ x : ℝ, 1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4) := @DtrLemma42 x h
#print axioms DtrLemma42
end S2Run_F2070_on3_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_on3_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_on3_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_on3_4_3_lemma
theorem DtrLemma43 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : 1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4 := by
  nlinarith [Real.sin_sq_add_cos_sq x]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4) := @DtrLemma43 x h
#print axioms DtrLemma43
end S2Run_F2070_on3_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_on3_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_on3_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_on3_5_1_lemma
theorem DtrLemma51 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : ∀ x : ℝ, 1 + Real.cos x ^ 2 + Real.sin x ^ 4 < Real.pi := by
  intro x
  have hz := Real.sin_sq_add_cos_sq x
  have hs : Real.sin x ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.cos x)]
  have hA : 1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 2 - Real.sin x ^ 2 + Real.sin x ^ 4 := by
    nlinarith
  have hu : 1 + Real.cos x ^ 2 + Real.sin x ^ 4 ≤ 2 := by
    rw [hA]
    nlinarith
  linarith [Real.pi_gt_three]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (∀ x : ℝ, 1 + Real.cos x ^ 2 + Real.sin x ^ 4 < Real.pi) := @DtrLemma51 x h
#print axioms DtrLemma51
end S2Run_F2070_on3_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_on3_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_on3_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_on3_5_3_lemma
theorem DtrLemma53 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : 1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 2 - Real.sin x ^ 2 + Real.sin x ^ 4 := by
  have h := Real.sin_sq_add_cos_sq x
  nlinarith
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 2 - Real.sin x ^ 2 + Real.sin x ^ 4) := @DtrLemma53 x h
#print axioms DtrLemma53
end S2Run_F2070_on3_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_on3_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_on3_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_on3_6_1_lemma
theorem DtrLemma61 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : 1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4 := by
  have hz : 1 - Real.sin x ^ 2 - Real.cos x ^ 2 = 0 := by
    linarith [Real.sin_sq_add_cos_sq x]
  have hf : (1 + Real.cos x ^ 2 + Real.sin x ^ 4) -
      (1 + Real.sin x ^ 2 + Real.cos x ^ 4) =
      (Real.cos x ^ 2 - Real.sin x ^ 2) *
        (1 - Real.sin x ^ 2 - Real.cos x ^ 2) := by ring
  rw [hz, mul_zero] at hf
  linarith
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4) := @DtrLemma61 x h
#print axioms DtrLemma61
end S2Run_F2070_on3_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_on3_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_on3_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_on3_6_3_lemma
theorem DtrLemma63 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : 1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 2 - Real.sin x ^ 2 + Real.sin x ^ 4 := by
  nlinarith [Real.sin_sq_add_cos_sq x]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 2 - Real.sin x ^ 2 + Real.sin x ^ 4) := @DtrLemma63 x h
#print axioms DtrLemma63
end S2Run_F2070_on3_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_on3_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_on3_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_on3_6_4_lemma
theorem DtrLemma64 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : ∀ x : ℝ, 7 / 4 ≤ 1 + Real.cos x ^ 2 + Real.sin x ^ 4 := by
  intro x
  have hp := Real.sin_sq_add_cos_sq x
  nlinarith [sq_nonneg (Real.sin x ^ 2 - 1 / 2)]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (∀ x : ℝ, 7 / 4 ≤ 1 + Real.cos x ^ 2 + Real.sin x ^ 4) := @DtrLemma64 x h
#print axioms DtrLemma64
end S2Run_F2070_on3_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_on3_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_on3_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_on2_4_3_lemma
theorem DtrLemma43 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : 1 + Real.sin x ^ 2 + Real.cos x ^ 4 = 1 + Real.cos x ^ 2 + Real.sin x ^ 4 := by
  have hs : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq x]
  have h1 : Real.sin x ^ 4 = (Real.sin x ^ 2) ^ 2 := by ring
  have h2 : Real.cos x ^ 4 = (Real.cos x ^ 2) ^ 2 := by ring
  rw [h1, h2, hs]
  ring
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (1 + Real.sin x ^ 2 + Real.cos x ^ 4 = 1 + Real.cos x ^ 2 + Real.sin x ^ 4) := @DtrLemma43 x h
#print axioms DtrLemma43
end S2Run_F2070_on2_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_on2_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_on2_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_on2_5_1_lemma
theorem DtrLemma51 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : 1 + Real.sin x ^ 2 + Real.cos x ^ 4 = 2 - Real.sin x ^ 2 + Real.sin x ^ 4 := by
  nlinarith [Real.sin_sq_add_cos_sq x]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (1 + Real.sin x ^ 2 + Real.cos x ^ 4 = 2 - Real.sin x ^ 2 + Real.sin x ^ 4) := @DtrLemma51 x h
#print axioms DtrLemma51
end S2Run_F2070_on2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_on2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_on2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_on2_5_3_lemma
theorem DtrLemma53 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.pi > 2 := by
  linarith [Real.pi_gt_three]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.pi > 2) := @DtrLemma53 x h
#print axioms DtrLemma53
end S2Run_F2070_on2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_on2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_on2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_on1_4_4_lemma
theorem DtrLemma44 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  exact Real.sin_sq_add_cos_sq x
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.sin x ^ 2 + Real.cos x ^ 2 = 1) := @DtrLemma44 x h
#print axioms DtrLemma44
end S2Run_F2070_on1_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_on1_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_on1_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_on1_5_3_lemma
theorem DtrLemma53 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : 1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4 := by
  nlinarith [Real.sin_sq_add_cos_sq x]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4) := @DtrLemma53 x h
#print axioms DtrLemma53
end S2Run_F2070_on1_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_on1_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_on1_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_on1_6_3_lemma
theorem DtrLemma63 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.cos (1 + Real.sin x ^ 2 + Real.cos x ^ 4) ^ 2 = 27 / 196 := by
  have hs : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  have harg : 1 + Real.cos x ^ 2 + Real.sin x ^ 4 =
      1 + Real.sin x ^ 2 + Real.cos x ^ 4 := by nlinarith [hs]
  have hsin : Real.sin (1 + Real.sin x ^ 2 + Real.cos x ^ 4) = 13 / 14 := by
    rw [← harg]
    exact h
  nlinarith [Real.sin_sq_add_cos_sq (1 + Real.sin x ^ 2 + Real.cos x ^ 4), hsin]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.cos (1 + Real.sin x ^ 2 + Real.cos x ^ 4) ^ 2 = 27 / 196) := @DtrLemma63 x h
#print axioms DtrLemma63
end S2Run_F2070_on1_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_on1_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_on1_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_on1_6_4_lemma
theorem DtrLemma64 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.pi / 2 < (1 + Real.cos x ^ 2 + Real.sin x ^ 4) ∧ (1 + Real.cos x ^ 2 + Real.sin x ^ 4) < Real.pi := by
  constructor
  · have hs := Real.sin_sq_add_cos_sq x
    have hlo : (7 : ℝ) / 4 ≤ 1 + Real.cos x ^ 2 + Real.sin x ^ 4 := by
      nlinarith [sq_nonneg (Real.sin x ^ 2 - Real.cos x ^ 2)]
    have hp := Real.pi_lt_d2
    linarith
  · have hs := Real.sin_sq_add_cos_sq x
    have hhi : 1 + Real.cos x ^ 2 + Real.sin x ^ 4 ≤ 2 := by
      nlinarith [sq_nonneg (Real.sin x ^ 2 - 1)]
    linarith [Real.pi_gt_three]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.pi / 2 < (1 + Real.cos x ^ 2 + Real.sin x ^ 4) ∧ (1 + Real.cos x ^ 2 + Real.sin x ^ 4) < Real.pi) := @DtrLemma64 x h
#print axioms DtrLemma64
end S2Run_F2070_on1_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_on1_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_on1_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_roff0_4_2_lemma
theorem DtrLemma42 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  exact Real.sin_sq_add_cos_sq x
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.sin x ^ 2 + Real.cos x ^ 2 = 1) := @DtrLemma42 x h
#print axioms DtrLemma42
end S2Run_F2070_roff0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_roff0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_roff0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_roff0_5_1_lemma
theorem DtrLemma51 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : 7 / 4 ≤ 1 + Real.cos x ^ 2 + Real.sin x ^ 4 ∧ 1 + Real.cos x ^ 2 + Real.sin x ^ 4 ≤ 2 := by
  have h := Real.sin_sq_add_cos_sq x
  have he : 1 + Real.cos x ^ 2 + Real.sin x ^ 4 =
      2 - Real.sin x ^ 2 + Real.sin x ^ 4 := by nlinarith
  rw [he]
  constructor <;> nlinarith [sq_nonneg (Real.sin x ^ 2 - 1 / 2)]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (7 / 4 ≤ 1 + Real.cos x ^ 2 + Real.sin x ^ 4 ∧ 1 + Real.cos x ^ 2 + Real.sin x ^ 4 ≤ 2) := @DtrLemma51 x h
#print axioms DtrLemma51
end S2Run_F2070_roff0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_roff0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_roff0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_roff0_5_3_lemma
theorem DtrLemma53 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sqrt (27 / 196 : ℝ) = 3 * Real.sqrt 3 / 14 := by
  rw [Real.sqrt_div (by norm_num)]
  have h196 : Real.sqrt (196 : ℝ) = 14 := by norm_num
  rw [h196]
  have h27 : Real.sqrt (27 : ℝ) = 3 * Real.sqrt 3 := by
    rw [show (27 : ℝ) = 3 ^ 2 * 3 by norm_num]
    rw [Real.sqrt_mul (by norm_num)]
    rw [Real.sqrt_sq (by norm_num)]
  rw [h27]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.sqrt (27 / 196 : ℝ) = 3 * Real.sqrt 3 / 14) := @DtrLemma53 x h
#print axioms DtrLemma53
end S2Run_F2070_roff0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_roff0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_roff0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_roff0_5_4_lemma
theorem DtrLemma54 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : ∀ x : ℝ, Real.cos (1 + Real.cos x ^ 2 + Real.sin x ^ 4) < 0 := by
  intro x
  have hs := Real.sin_sq_add_cos_sq x
  have hlo : (7 : ℝ) / 4 ≤ 1 + Real.cos x ^ 2 + Real.sin x ^ 4 := by
    nlinarith [sq_nonneg (Real.sin x ^ 2 - Real.cos x ^ 2)]
  have hhi : 1 + Real.cos x ^ 2 + Real.sin x ^ 4 ≤ 2 := by
    nlinarith [sq_nonneg (Real.sin x ^ 2 - 1)]
  have hp₁ : Real.pi / 2 < (7 : ℝ) / 4 := by
    have hp := Real.pi_lt_d2
    norm_num at hp ⊢
    linarith
  have hp₂ : (2 : ℝ) < Real.pi := by
    have hp := Real.pi_gt_three
    linarith
  have hm := Real.cos_lt_cos_of_nonneg_of_le_pi
    (show (0 : ℝ) ≤ Real.pi / 2 by positivity)
    (show 1 + Real.cos x ^ 2 + Real.sin x ^ 4 ≤ Real.pi by linarith)
    (show Real.pi / 2 < 1 + Real.cos x ^ 2 + Real.sin x ^ 4 by linarith)
  simpa using hm
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (∀ x : ℝ, Real.cos (1 + Real.cos x ^ 2 + Real.sin x ^ 4) < 0) := @DtrLemma54 x h
#print axioms DtrLemma54
end S2Run_F2070_roff0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_roff0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_roff0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_roff0_6_4_lemma
theorem DtrLemma64 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  exact Real.sin_sq_add_cos_sq x
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.sin x ^ 2 + Real.cos x ^ 2 = 1) := @DtrLemma64 x h
#print axioms DtrLemma64
end S2Run_F2070_roff0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_roff0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_roff0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_roff4_4_1_lemma
theorem DtrLemma41 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  exact Real.sin_sq_add_cos_sq x
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.sin x ^ 2 + Real.cos x ^ 2 = 1) := @DtrLemma41 x h
#print axioms DtrLemma41
end S2Run_F2070_roff4_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_roff4_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_roff4_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_roff4_4_3_lemma
theorem DtrLemma43 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  exact Real.sin_sq_add_cos_sq x
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.sin x ^ 2 + Real.cos x ^ 2 = 1) := @DtrLemma43 x h
#print axioms DtrLemma43
end S2Run_F2070_roff4_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_roff4_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_roff4_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_roff4_6_1_lemma
theorem DtrLemma61 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  exact Real.sin_sq_add_cos_sq x
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.sin x ^ 2 + Real.cos x ^ 2 = 1) := @DtrLemma61 x h
#print axioms DtrLemma61
end S2Run_F2070_roff4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_roff4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_roff4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_roff4_6_3_lemma
theorem DtrLemma63 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := by
  linarith [Real.sin_sq_add_cos_sq x]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.cos x ^ 2 + Real.sin x ^ 2 = 1) := @DtrLemma63 x h
#print axioms DtrLemma63
end S2Run_F2070_roff4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_roff4_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_roff4_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_ron1_4_2_lemma
theorem DtrLemma42 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : 1 + Real.sin x ^ 2 + Real.cos x ^ 4 = 1 + Real.cos x ^ 2 + Real.sin x ^ 4 := by
  have hs : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  nlinarith [sq_nonneg (Real.sin x ^ 2 - Real.cos x ^ 2)]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (1 + Real.sin x ^ 2 + Real.cos x ^ 4 = 1 + Real.cos x ^ 2 + Real.sin x ^ 4) := @DtrLemma42 x h
#print axioms DtrLemma42
end S2Run_F2070_ron1_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_ron1_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_ron1_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_ron1_5_1_lemma
theorem DtrLemma51 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : ∀ x : ℝ, Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by
  intro x
  nlinarith [Real.sin_sq_add_cos_sq x]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (∀ x : ℝ, Real.cos x ^ 2 = 1 - Real.sin x ^ 2) := @DtrLemma51 x h
#print axioms DtrLemma51
end S2Run_F2070_ron1_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_ron1_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_ron1_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_ron1_5_2_lemma
theorem DtrLemma52 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.pi < 4 := by
  exact Real.pi_lt_four
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.pi < 4) := @DtrLemma52 x h
#print axioms DtrLemma52
end S2Run_F2070_ron1_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_ron1_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_ron1_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_ron1_6_1_lemma
theorem DtrLemma61 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by
  have h := Real.sin_sq_add_cos_sq x
  nlinarith
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.cos x ^ 2 = 1 - Real.sin x ^ 2) := @DtrLemma61 x h
#print axioms DtrLemma61
end S2Run_F2070_ron1_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_ron1_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_ron1_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_ron1_6_2_lemma
theorem DtrLemma62 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : 1 + Real.sin x ^ 2 + Real.cos x ^ 4 = 1 + Real.cos x ^ 2 + Real.sin x ^ 4 := by
  nlinarith [Real.sin_sq_add_cos_sq x]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (1 + Real.sin x ^ 2 + Real.cos x ^ 4 = 1 + Real.cos x ^ 2 + Real.sin x ^ 4) := @DtrLemma62 x h
#print axioms DtrLemma62
end S2Run_F2070_ron1_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_ron1_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_ron1_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_ron3_4_2_lemma
theorem DtrLemma23 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  exact Real.sin_sq_add_cos_sq x
theorem DtrLemma42 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : 1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4 := by
  have hh := congrArg (fun t : ℝ => t * (Real.sin x ^ 2 - Real.cos x ^ 2)) (@DtrLemma23 x h)
  nlinarith [hh]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4) := @DtrLemma42 x h
#print axioms DtrLemma42
end S2Run_F2070_ron3_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_ron3_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2070_ron3_4_2_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F2070_ron3_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_ron3_4_4_lemma
theorem DtrLemma44 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : 1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4 := by
  have h := Real.sin_sq_add_cos_sq x
  nlinarith
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4) := @DtrLemma44 x h
#print axioms DtrLemma44
end S2Run_F2070_ron3_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_ron3_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_ron3_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_ron3_5_2_lemma
theorem DtrLemma23 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  exact Real.sin_sq_add_cos_sq x
theorem DtrLemma52 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : 1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4 := by
  have hh := congrArg (fun t : ℝ => t * (Real.sin x ^ 2 - Real.cos x ^ 2)) (@DtrLemma23 x h)
  nlinarith [hh]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4) := @DtrLemma52 x h
#print axioms DtrLemma52
end S2Run_F2070_ron3_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_ron3_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2070_ron3_5_2_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F2070_ron3_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_ron3_5_4_lemma
theorem DtrLemma54 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : ∀ x : ℝ, 7 / 4 ≤ 1 + Real.cos x ^ 2 + Real.sin x ^ 4 := by
  intro x
  have hc : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq x]
  rw [hc]
  nlinarith [sq_nonneg (Real.sin x ^ 2 - 1 / 2)]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (∀ x : ℝ, 7 / 4 ≤ 1 + Real.cos x ^ 2 + Real.sin x ^ 4) := @DtrLemma54 x h
#print axioms DtrLemma54
end S2Run_F2070_ron3_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_ron3_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_ron3_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_ron3_6_1_lemma
theorem DtrLemma61 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.pi > 3 := by
  exact Real.pi_gt_three
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.pi > 3) := @DtrLemma61 x h
#print axioms DtrLemma61
end S2Run_F2070_ron3_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_ron3_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_ron3_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_ron3_6_2_lemma
theorem DtrLemma62 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.cos (1 + Real.cos x ^ 2 + Real.sin x ^ 4) ^ 2 = 27 / 196 := by
  have hid := Real.cos_sq_add_sin_sq (1 + Real.cos x ^ 2 + Real.sin x ^ 4)
  rw [h] at hid
  nlinarith
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.cos (1 + Real.cos x ^ 2 + Real.sin x ^ 4) ^ 2 = 27 / 196) := @DtrLemma62 x h
#print axioms DtrLemma62
end S2Run_F2070_ron3_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_ron3_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_ron3_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_roff2_4_3_lemma
theorem DtrLemma43 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  exact Real.sin_sq_add_cos_sq x
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.sin x ^ 2 + Real.cos x ^ 2 = 1) := @DtrLemma43 x h
#print axioms DtrLemma43
end S2Run_F2070_roff2_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_roff2_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_roff2_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_roff2_4_4_lemma
theorem DtrLemma44 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : 1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4 := by
  nlinarith [Real.sin_sq_add_cos_sq x]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4) := @DtrLemma44 x h
#print axioms DtrLemma44
end S2Run_F2070_roff2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_roff2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_roff2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_roff2_5_4_lemma
theorem DtrLemma54 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  exact Real.sin_sq_add_cos_sq x
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.sin x ^ 2 + Real.cos x ^ 2 = 1) := @DtrLemma54 x h
#print axioms DtrLemma54
end S2Run_F2070_roff2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_roff2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_roff2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_roff2_6_2_lemma
theorem DtrLemma62 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.pi < 4 := by
  exact Real.pi_lt_four
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.pi < 4) := @DtrLemma62 x h
#print axioms DtrLemma62
end S2Run_F2070_roff2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_roff2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_roff2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_roff2_6_4_lemma
theorem DtrLemma64 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sqrt 3 > 0 := by
  exact Real.sqrt_pos.2 (by norm_num)
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.sqrt 3 > 0) := @DtrLemma64 x h
#print axioms DtrLemma64
end S2Run_F2070_roff2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_roff2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_roff2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_ron0_4_2_lemma
theorem DtrLemma42 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : 1 + Real.sin x ^ 2 + Real.cos x ^ 4 = 1 + Real.cos x ^ 2 + Real.sin x ^ 4 := by
  have hs : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  nlinarith [sq_nonneg (Real.sin x ^ 2 - Real.cos x ^ 2)]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (1 + Real.sin x ^ 2 + Real.cos x ^ 4 = 1 + Real.cos x ^ 2 + Real.sin x ^ 4) := @DtrLemma42 x h
#print axioms DtrLemma42
end S2Run_F2070_ron0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_ron0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_ron0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_ron0_4_3_lemma
theorem DtrLemma43 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  exact Real.sin_sq_add_cos_sq x
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.sin x ^ 2 + Real.cos x ^ 2 = 1) := @DtrLemma43 x h
#print axioms DtrLemma43
end S2Run_F2070_ron0_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_ron0_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_ron0_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_ron0_4_4_lemma
theorem DtrLemma44 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.pi / 2 < (1 + Real.cos x ^ 2 + Real.sin x ^ 4) := by
  have hs := Real.sin_sq_add_cos_sq x
  have hlo : (7 : ℝ) / 4 ≤ 1 + Real.cos x ^ 2 + Real.sin x ^ 4 := by
    nlinarith [sq_nonneg (Real.sin x ^ 2 - Real.cos x ^ 2)]
  have hp := Real.pi_lt_d2
  norm_num at hp
  linarith
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.pi / 2 < (1 + Real.cos x ^ 2 + Real.sin x ^ 4)) := @DtrLemma44 x h
#print axioms DtrLemma44
end S2Run_F2070_ron0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_ron0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_ron0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_ron0_4_4_full
theorem DtrGoal (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.cos (1 + Real.sin x ^ 2 + Real.cos x ^ 4) = -3 * Real.sqrt 3 / 14 := by
  have hid : 1 + Real.cos x ^ 2 + Real.sin x ^ 4 =
      1 + Real.sin x ^ 2 + Real.cos x ^ 4 := by
    have hs := Real.sin_sq_add_cos_sq x
    nlinarith
  rw [← hid]
  have hlo : (7 : ℝ) / 4 ≤ 1 + Real.cos x ^ 2 + Real.sin x ^ 4 := by
    have hs := Real.sin_sq_add_cos_sq x
    nlinarith [sq_nonneg (Real.sin x ^ 2 - Real.cos x ^ 2)]
  have hhi : 1 + Real.cos x ^ 2 + Real.sin x ^ 4 ≤ 2 := by
    have hs := Real.sin_sq_add_cos_sq x
    nlinarith [sq_nonneg (Real.sin x ^ 2 - 1)]
  have hpi₁ : Real.pi / 2 < (7 : ℝ) / 4 := by
    have hp := Real.pi_lt_d2
    norm_num at hp
    linarith
  have hpi₂ : (2 : ℝ) < Real.pi := by
    have hp := Real.pi_gt_three
    linarith
  have hneg : Real.cos (1 + Real.cos x ^ 2 + Real.sin x ^ 4) < 0 := by
    have hm := Real.cos_lt_cos_of_nonneg_of_le_pi
      (show (0 : ℝ) ≤ Real.pi / 2 by positivity)
      (show 1 + Real.cos x ^ 2 + Real.sin x ^ 4 ≤ Real.pi by linarith)
      (show Real.pi / 2 < 1 + Real.cos x ^ 2 + Real.sin x ^ 4 by linarith)
    simpa using hm
  have hid2 := Real.sin_sq_add_cos_sq (1 + Real.cos x ^ 2 + Real.sin x ^ 4)
  have hc2 : Real.cos (1 + Real.cos x ^ 2 + Real.sin x ^ 4) ^ 2 =
      (3 * Real.sqrt 3 / 14) ^ 2 := by
    rw [h] at hid2
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have habs : |Real.cos (1 + Real.cos x ^ 2 + Real.sin x ^ 4)| =
      3 * Real.sqrt 3 / 14 := by
    have ht : Real.sqrt (Real.cos (1 + Real.cos x ^ 2 + Real.sin x ^ 4) ^ 2) =
        3 * Real.sqrt 3 / 14 := by
      rw [hc2, Real.sqrt_sq (by positivity)]
    rwa [Real.sqrt_sq_eq_abs] at ht
  rw [abs_of_neg hneg] at habs
  linarith
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.cos (1 + Real.sin x ^ 2 + Real.cos x ^ 4) = -3 * Real.sqrt 3 / 14) := @DtrGoal x h
#print axioms DtrGoal
end S2Run_F2070_ron0_4_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_ron0_4_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_ron0_4_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_ron0_5_2_lemma
theorem DtrLemma52 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 4 + Real.cos x ^ 4 ≥ 1 / 2 := by
  have hs : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  nlinarith [sq_nonneg (Real.sin x ^ 2 - Real.cos x ^ 2)]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.sin x ^ 4 + Real.cos x ^ 4 ≥ 1 / 2) := @DtrLemma52 x h
#print axioms DtrLemma52
end S2Run_F2070_ron0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_ron0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_ron0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_ron0_5_4_lemma
theorem DtrLemma54 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.cos (1 + Real.cos x ^ 2 + Real.sin x ^ 4) ^ 2 = (3 * Real.sqrt 3 / 14) ^ 2 := by
  have hs := Real.sin_sq_add_cos_sq (1 + Real.cos x ^ 2 + Real.sin x ^ 4)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  nlinarith
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.cos (1 + Real.cos x ^ 2 + Real.sin x ^ 4) ^ 2 = (3 * Real.sqrt 3 / 14) ^ 2) := @DtrLemma54 x h
#print axioms DtrLemma54
end S2Run_F2070_ron0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_ron0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_ron0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_ron0_5_4_full
theorem DtrGoal (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.cos (1 + Real.sin x ^ 2 + Real.cos x ^ 4) = -3 * Real.sqrt 3 / 14 := by
  have hid : 1 + Real.cos x ^ 2 + Real.sin x ^ 4 =
      1 + Real.sin x ^ 2 + Real.cos x ^ 4 := by
    have hs := Real.sin_sq_add_cos_sq x
    nlinarith
  rw [← hid]
  have hlo : (7 : ℝ) / 4 ≤ 1 + Real.cos x ^ 2 + Real.sin x ^ 4 := by
    have hs := Real.sin_sq_add_cos_sq x
    nlinarith [sq_nonneg (Real.sin x ^ 2 - Real.cos x ^ 2)]
  have hhi : 1 + Real.cos x ^ 2 + Real.sin x ^ 4 ≤ 2 := by
    have hs := Real.sin_sq_add_cos_sq x
    nlinarith [sq_nonneg (Real.sin x ^ 2 - 1)]
  have hpi₁ : Real.pi / 2 < (7 : ℝ) / 4 := by
    have hp := Real.pi_lt_d2
    norm_num at hp
    linarith
  have hpi₂ : (2 : ℝ) < Real.pi := by
    have hp := Real.pi_gt_three
    linarith
  have hneg : Real.cos (1 + Real.cos x ^ 2 + Real.sin x ^ 4) < 0 := by
    have hm := Real.cos_lt_cos_of_nonneg_of_le_pi
      (show (0 : ℝ) ≤ Real.pi / 2 by positivity)
      (show 1 + Real.cos x ^ 2 + Real.sin x ^ 4 ≤ Real.pi by linarith)
      (show Real.pi / 2 < 1 + Real.cos x ^ 2 + Real.sin x ^ 4 by linarith)
    simpa using hm
  have hs := Real.sin_sq_add_cos_sq (1 + Real.cos x ^ 2 + Real.sin x ^ 4)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hc2 : Real.cos (1 + Real.cos x ^ 2 + Real.sin x ^ 4) ^ 2 =
      (3 * Real.sqrt 3 / 14) ^ 2 := by nlinarith
  have hd : (0 : ℝ) < 3 * Real.sqrt 3 / 14 := by positivity
  have hp : (Real.cos (1 + Real.cos x ^ 2 + Real.sin x ^ 4) - 3 * Real.sqrt 3 / 14) *
      (Real.cos (1 + Real.cos x ^ 2 + Real.sin x ^ 4) + 3 * Real.sqrt 3 / 14) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hp with h | h <;> linarith
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.cos (1 + Real.sin x ^ 2 + Real.cos x ^ 4) = -3 * Real.sqrt 3 / 14) := @DtrGoal x h
#print axioms DtrGoal
end S2Run_F2070_ron0_5_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_ron0_5_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_ron0_5_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_ron0_6_1_lemma
theorem DtrLemma61 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.cos (1 + Real.sin x ^ 2 + Real.cos x ^ 4) ^ 2 = (3 * Real.sqrt 3 / 14) ^ 2 := by
  have hid : 1 + Real.cos x ^ 2 + Real.sin x ^ 4 =
      1 + Real.sin x ^ 2 + Real.cos x ^ 4 := by
    have hz : 1 - Real.sin x ^ 2 - Real.cos x ^ 2 = 0 := by
      linarith [Real.sin_sq_add_cos_sq x]
    have hf : (1 + Real.cos x ^ 2 + Real.sin x ^ 4) -
        (1 + Real.sin x ^ 2 + Real.cos x ^ 4) =
        (Real.cos x ^ 2 - Real.sin x ^ 2) *
          (1 - Real.sin x ^ 2 - Real.cos x ^ 2) := by ring
    rw [hz, mul_zero] at hf
    linarith
  rw [← hid]
  have hs := Real.sin_sq_add_cos_sq
    (1 + Real.cos x ^ 2 + Real.sin x ^ 4)
  have hsq : Real.sqrt 3 ^ 2 = 3 := by
    rw [Real.sq_sqrt]
    norm_num
  nlinarith
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.cos (1 + Real.sin x ^ 2 + Real.cos x ^ 4) ^ 2 = (3 * Real.sqrt 3 / 14) ^ 2) := @DtrLemma61 x h
#print axioms DtrLemma61
end S2Run_F2070_ron0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_ron0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_ron0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_ron2_4_4_lemma
theorem DtrLemma44 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : ∀ x : ℝ, 1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4 := by
  intro x
  have hs : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq x]
  have hs4 : Real.sin x ^ 4 = (1 - Real.cos x ^ 2) ^ 2 := by
    rw [← hs]
    ring
  rw [hs, hs4]
  ring
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (∀ x : ℝ, 1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4) := @DtrLemma44 x h
#print axioms DtrLemma44
end S2Run_F2070_ron2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_ron2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_ron2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_ron2_5_3_lemma
theorem DtrLemma53 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : ∀ x : ℝ, 1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4 := by
  intro x
  have h := Real.sin_sq_add_cos_sq x
  nlinarith
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (∀ x : ℝ, 1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4) := @DtrLemma53 x h
#print axioms DtrLemma53
end S2Run_F2070_ron2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_ron2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_ron2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_ron2_6_2_lemma
theorem DtrLemma62 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.pi > 3 := by
  exact Real.pi_gt_three
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.pi > 3) := @DtrLemma62 x h
#print axioms DtrLemma62
end S2Run_F2070_ron2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_ron2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_ron2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_ron2_6_4_lemma
theorem DtrLemma64 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : ∀ x : ℝ, Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  intro x
  exact Real.sin_sq_add_cos_sq x
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (∀ x : ℝ, Real.sin x ^ 2 + Real.cos x ^ 2 = 1) := @DtrLemma64 x h
#print axioms DtrLemma64
end S2Run_F2070_ron2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_ron2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_ron2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_ron4_4_4_lemma
theorem DtrLemma44 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  exact Real.sin_sq_add_cos_sq x
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.sin x ^ 2 + Real.cos x ^ 2 = 1) := @DtrLemma44 x h
#print axioms DtrLemma44
end S2Run_F2070_ron4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_ron4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_ron4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_ron4_5_1_lemma
theorem DtrLemma51 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  exact Real.sin_sq_add_cos_sq x
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.sin x ^ 2 + Real.cos x ^ 2 = 1) := @DtrLemma51 x h
#print axioms DtrLemma51
end S2Run_F2070_ron4_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_ron4_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_ron4_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_ron4_5_2_lemma
theorem DtrLemma52 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : 1 + Real.sin x ^ 2 + Real.cos x ^ 4 = 1 + Real.cos x ^ 2 + Real.sin x ^ 4 := by
  nlinarith [Real.sin_sq_add_cos_sq x]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (1 + Real.sin x ^ 2 + Real.cos x ^ 4 = 1 + Real.cos x ^ 2 + Real.sin x ^ 4) := @DtrLemma52 x h
#print axioms DtrLemma52
end S2Run_F2070_ron4_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_ron4_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_ron4_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_ron4_5_3_lemma
theorem DtrLemma53 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 4 = (1 - Real.cos x ^ 2) ^ 2 := by
  have hs : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq x]
  rw [show Real.sin x ^ 4 = (Real.sin x ^ 2) ^ 2 by ring, hs]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.sin x ^ 4 = (1 - Real.cos x ^ 2) ^ 2) := @DtrLemma53 x h
#print axioms DtrLemma53
end S2Run_F2070_ron4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_ron4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_ron4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_ron4_5_4_lemma
theorem DtrLemma54 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  exact Real.sin_sq_add_cos_sq x
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (Real.sin x ^ 2 + Real.cos x ^ 2 = 1) := @DtrLemma54 x h
#print axioms DtrLemma54
end S2Run_F2070_ron4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_ron4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_ron4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2070_ron4_6_2_lemma
theorem DtrLemma62 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : 1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4 := by
  nlinarith [Real.sin_sq_add_cos_sq x]
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : (1 + Real.cos x ^ 2 + Real.sin x ^ 4 = 1 + Real.sin x ^ 2 + Real.cos x ^ 4) := @DtrLemma62 x h
#print axioms DtrLemma62
end S2Run_F2070_ron4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2070_ron4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2070_ron4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
