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

namespace S2Run_F5020_on1_4_4_lemma
theorem DtrLemma44 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : ∀ k : ℕ, k % 2 = 1 → k / 2 < (2 * k + 1) / 2 := by
  intro k hk
  omega
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (∀ k : ℕ, k % 2 = 1 → k / 2 < (2 * k + 1) / 2) := @DtrLemma44 n h₀ h₁
#print axioms DtrLemma44
end S2Run_F5020_on1_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_on1_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_on1_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_on1_5_1_lemma
theorem DtrLemma23 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : ∀ m : ℕ, Odd m → Nat.totient (2 * m) ≤ m := by
  intro m hm
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr hm), Nat.totient_two, one_mul]
  exact Nat.totient_le m
theorem DtrLemma51 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : ∀ m : ℕ, Odd m → Nat.totient (2 * m) ≤ m := by
  exact (@DtrLemma23 n h₀ h₁)
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (∀ m : ℕ, Odd m → Nat.totient (2 * m) ≤ m) := @DtrLemma51 n h₀ h₁
#print axioms DtrLemma51
end S2Run_F5020_on1_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_on1_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F5020_on1_5_1_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F5020_on1_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_on1_5_4_lemma
theorem DtrLemma54 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : ∀ k : ℕ, k % 2 = 1 → k = 2 * (k / 2) + 1 := by
  intro k hk
  omega
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (∀ k : ℕ, k % 2 = 1 → k = 2 * (k / 2) + 1) := @DtrLemma54 n h₀ h₁
#print axioms DtrLemma54
end S2Run_F5020_on1_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_on1_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_on1_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_on1_6_3_lemma
theorem DtrLemma23 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : ∀ m : ℕ, Odd m → Nat.totient (2 * m) ≤ m := by
  intro m hm
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr hm), Nat.totient_two, one_mul]
  exact Nat.totient_le m
theorem DtrLemma63 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : ∀ m : ℕ, Odd m → Nat.totient (2 * m) ≤ m := by
  intro m hm
  exact (@DtrLemma23 n h₀ h₁) m hm
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (∀ m : ℕ, Odd m → Nat.totient (2 * m) ≤ m) := @DtrLemma63 n h₀ h₁
#print axioms DtrLemma63
end S2Run_F5020_on1_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_on1_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F5020_on1_6_3_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F5020_on1_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_off0_4_1_lemma
theorem DtrLemma23 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : ∀ m : ℕ, Odd m → Nat.totient (2 * m) ≤ m := by
  intro m hm
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr hm), Nat.totient_two, one_mul]
  exact Nat.totient_le m
theorem DtrLemma41 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : ∀ m : ℕ, Odd m → Nat.totient (2 * m) ≤ m := by
  exact (@DtrLemma23 n h₀ h₁)
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (∀ m : ℕ, Odd m → Nat.totient (2 * m) ≤ m) := @DtrLemma41 n h₀ h₁
#print axioms DtrLemma41
end S2Run_F5020_off0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_off0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F5020_off0_4_1_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F5020_off0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_off0_4_2_lemma
theorem DtrLemma42 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : ∀ m : ℕ, Nat.totient m ≤ m := by
  intro m
  exact Nat.totient_le m
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (∀ m : ℕ, Nat.totient m ≤ m) := @DtrLemma42 n h₀ h₁
#print axioms DtrLemma42
end S2Run_F5020_off0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_off0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_off0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_off0_4_3_lemma
theorem DtrLemma43 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : ∀ m : ℕ, Odd m → Nat.totient (2 * m) ≤ m := by
  intro m hm
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr hm), Nat.totient_two, one_mul]
  exact Nat.totient_le m
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (∀ m : ℕ, Odd m → Nat.totient (2 * m) ≤ m) := @DtrLemma43 n h₀ h₁
#print axioms DtrLemma43
end S2Run_F5020_off0_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_off0_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_off0_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_off0_4_4_lemma
theorem DtrLemma44 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : n % 2 = 0 := by
  exact Nat.even_iff.mp h₀
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (n % 2 = 0) := @DtrLemma44 n h₀ h₁
#print axioms DtrLemma44
end S2Run_F5020_off0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_off0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_off0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_off0_5_1_lemma
theorem DtrLemma51 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : n % 2 = 0 := by
  rcases h₀ with ⟨m, rfl⟩
  omega
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (n % 2 = 0) := @DtrLemma51 n h₀ h₁
#print axioms DtrLemma51
end S2Run_F5020_off0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_off0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_off0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_off0_5_3_lemma
theorem DtrLemma53 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : ∀ m : ℕ, Odd m → Nat.totient (2 * m) ≤ m := by
  intro m hm
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr hm), Nat.totient_two, one_mul]
  exact Nat.totient_le m
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (∀ m : ℕ, Odd m → Nat.totient (2 * m) ≤ m) := @DtrLemma53 n h₀ h₁
#print axioms DtrLemma53
end S2Run_F5020_off0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_off0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_off0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_off0_5_4_lemma
theorem DtrLemma54 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : n % 2 = 0 := by
  exact Nat.even_iff.mp h₀
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (n % 2 = 0) := @DtrLemma54 n h₀ h₁
#print axioms DtrLemma54
end S2Run_F5020_off0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_off0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_off0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_off0_6_2_lemma
theorem DtrLemma62 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : Nat.totient 4 = 2 := by
  decide
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (Nat.totient 4 = 2) := @DtrLemma62 n h₀ h₁
#print axioms DtrLemma62
end S2Run_F5020_off0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_off0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_off0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_off0_6_4_lemma
theorem DtrLemma64 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : n % 2 = 0 := by
  exact Nat.even_iff.mp h₀
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (n % 2 = 0) := @DtrLemma64 n h₀ h₁
#print axioms DtrLemma64
end S2Run_F5020_off0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_off0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_off0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_off2_4_2_lemma
theorem DtrLemma42 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : ∀ m : ℕ, Nat.totient m ≤ m := by
  intro m
  exact Nat.totient_le m
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (∀ m : ℕ, Nat.totient m ≤ m) := @DtrLemma42 n h₀ h₁
#print axioms DtrLemma42
end S2Run_F5020_off2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_off2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_off2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_off2_5_4_lemma
theorem DtrLemma54 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : n / 2 * 2 = n := by
  have hn2 : n % 2 = 0 := Nat.even_iff.mp h₀
  have hd : 2 ∣ n := Nat.dvd_of_mod_eq_zero hn2
  have h := Nat.div_mul_cancel hd
  omega
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (n / 2 * 2 = n) := @DtrLemma54 n h₀ h₁
#print axioms DtrLemma54
end S2Run_F5020_off2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_off2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_off2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_off2_6_4_lemma
theorem DtrLemma64 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : ∀ a b : ℕ, a % 2 = 1 → b % 2 = 1 → a / 2 = b / 2 → a = b := by
  intro a b ha hb h
  have ha' : a / 2 * 2 + 1 = a := by omega
  have hb' : b / 2 * 2 + 1 = b := by omega
  omega
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (∀ a b : ℕ, a % 2 = 1 → b % 2 = 1 → a / 2 = b / 2 → a = b) := @DtrLemma64 n h₀ h₁
#print axioms DtrLemma64
end S2Run_F5020_off2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_off2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_off2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_on4_4_1_lemma
theorem DtrLemma41 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : ∀ n : ℕ, Even n → ∃ m : ℕ, n = 2 * m := by
  rintro n ⟨m, rfl⟩
  exact ⟨m, by omega⟩
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (∀ n : ℕ, Even n → ∃ m : ℕ, n = 2 * m) := @DtrLemma41 n h₀ h₁
#print axioms DtrLemma41
end S2Run_F5020_on4_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_on4_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_on4_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_on0_4_2_lemma
theorem DtrLemma42 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : ∀ m : ℕ, Nat.totient m ≤ m := by
  exact Nat.totient_le
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (∀ m : ℕ, Nat.totient m ≤ m) := @DtrLemma42 n h₀ h₁
#print axioms DtrLemma42
end S2Run_F5020_on0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_on0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_on0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_on0_4_3_lemma
theorem DtrLemma43 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : ∀ m : ℕ, Odd m → Nat.totient (2 * m) ≤ m := by
  intro m hm
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr hm), Nat.totient_two, one_mul]
  simpa using Nat.totient_le m
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (∀ m : ℕ, Odd m → Nat.totient (2 * m) ≤ m) := @DtrLemma43 n h₀ h₁
#print axioms DtrLemma43
end S2Run_F5020_on0_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_on0_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_on0_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_on0_4_4_lemma
theorem DtrLemma44 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : n % 2 = 0 := by
  exact Nat.even_iff.mp h₀
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (n % 2 = 0) := @DtrLemma44 n h₀ h₁
#print axioms DtrLemma44
end S2Run_F5020_on0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_on0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_on0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_on0_5_4_lemma
theorem DtrLemma54 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : n % 2 = 0 := by
  exact Nat.even_iff.mp h₀
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (n % 2 = 0) := @DtrLemma54 n h₀ h₁
#print axioms DtrLemma54
end S2Run_F5020_on0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_on0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_on0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_on0_6_1_lemma
theorem DtrLemma61 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : Nat.totient 2 = 1 := by
  norm_num [Nat.totient] <;> decide
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (Nat.totient 2 = 1) := @DtrLemma61 n h₀ h₁
#print axioms DtrLemma61
end S2Run_F5020_on0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_on0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_on0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_on0_6_4_lemma
theorem DtrLemma64 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : n % 2 = 0 := by
  exact Nat.even_iff.mp h₀
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (n % 2 = 0) := @DtrLemma64 n h₀ h₁
#print axioms DtrLemma64
end S2Run_F5020_on0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_on0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_on0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_off4_4_1_lemma
theorem DtrLemma41 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : ∀ n : ℕ, n % 2 = 0 → n = 2 * (n / 2) := by
  intro n hn
  omega
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (∀ n : ℕ, n % 2 = 0 → n = 2 * (n / 2)) := @DtrLemma41 n h₀ h₁
#print axioms DtrLemma41
end S2Run_F5020_off4_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_off4_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_off4_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_off4_6_1_lemma
theorem DtrLemma41 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : ∀ n : ℕ, n % 2 = 0 → n = 2 * (n / 2) := by
  intro n hn
  omega
theorem DtrLemma61 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : ∀ n : ℕ, n % 2 = 0 → n = 2 * (n / 2) := by
  exact (@DtrLemma41 n h₀ h₁)
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (∀ n : ℕ, n % 2 = 0 → n = 2 * (n / 2)) := @DtrLemma61 n h₀ h₁
#print axioms DtrLemma61
end S2Run_F5020_off4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_off4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F5020_off4_6_1_lemma.DtrLemma41".toName]
  logInfo ("S2PASS/F5020_off4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_on3_4_2_lemma
theorem DtrLemma42 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : Nat.totient 2 = 1 := by
  decide
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (Nat.totient 2 = 1) := @DtrLemma42 n h₀ h₁
#print axioms DtrLemma42
end S2Run_F5020_on3_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_on3_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_on3_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_on3_4_4_lemma
theorem DtrLemma44 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : n % 2 = 0 := by
  exact Nat.even_iff.mp h₀
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (n % 2 = 0) := @DtrLemma44 n h₀ h₁
#print axioms DtrLemma44
end S2Run_F5020_on3_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_on3_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_on3_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_on3_5_3_lemma
theorem DtrLemma23 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : ∀ m : ℕ, Odd m → Nat.totient (2 * m) ≤ m := by
  intro m hm
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr hm), Nat.totient_two, one_mul]
  exact Nat.totient_le m
theorem DtrLemma53 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : ∀ m : ℕ, Odd m → Nat.totient (2 * m) ≤ m := by
  exact (@DtrLemma23 n h₀ h₁)
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (∀ m : ℕ, Odd m → Nat.totient (2 * m) ≤ m) := @DtrLemma53 n h₀ h₁
#print axioms DtrLemma53
end S2Run_F5020_on3_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_on3_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F5020_on3_5_3_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F5020_on3_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_on3_5_4_lemma
theorem DtrLemma54 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : ∀ k l : ℕ, k % 2 = 1 → l % 2 = 1 → k / 2 = l / 2 → k = l := by
  intro k l hk hl h
  omega
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (∀ k l : ℕ, k % 2 = 1 → l % 2 = 1 → k / 2 = l / 2 → k = l) := @DtrLemma54 n h₀ h₁
#print axioms DtrLemma54
end S2Run_F5020_on3_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_on3_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_on3_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_on2_4_2_lemma
theorem DtrLemma42 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : ∀ m : ℕ, Nat.totient m ≤ m := by
  exact fun m => Nat.totient_le m
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (∀ m : ℕ, Nat.totient m ≤ m) := @DtrLemma42 n h₀ h₁
#print axioms DtrLemma42
end S2Run_F5020_on2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_on2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_on2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_on2_4_4_lemma
theorem DtrLemma44 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : n % 2 = 0 := by
  exact Nat.even_iff.mp h₀
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (n % 2 = 0) := @DtrLemma44 n h₀ h₁
#print axioms DtrLemma44
end S2Run_F5020_on2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_on2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_on2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_on2_5_4_lemma
theorem DtrLemma54 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : ∀ k : ℕ, k % 2 = 1 → k / 2 < k := by
  intro k hk
  omega
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (∀ k : ℕ, k % 2 = 1 → k / 2 < k) := @DtrLemma54 n h₀ h₁
#print axioms DtrLemma54
end S2Run_F5020_on2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_on2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_on2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F5020_on2_6_4_lemma
theorem DtrLemma64 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : ∀ (n k : ℕ), k < n → k % 2 = 1 → k / 2 < n / 2 := by
  intro n k hkn hk
  omega
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : (∀ (n k : ℕ), k < n → k % 2 = 1 → k / 2 < n / 2) := @DtrLemma64 n h₀ h₁
#print axioms DtrLemma64
end S2Run_F5020_on2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F5020_on2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F5020_on2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
