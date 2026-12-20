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

namespace S2Run_M021_on3_4_3_lemma
theorem DtrLemma43 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ∀ x : ℕ, x ∈ S → x < 1000 := by
  intro x hx
  rw [h₀] at hx
  exact hx.2.1
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (∀ x : ℕ, x ∈ S → x < 1000) := @DtrLemma43 S h₀
#print axioms DtrLemma43
end S2Run_M021_on3_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_on3_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_on3_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_on3_4_4_lemma
theorem DtrLemma44 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : S = (Finset.range 1000).filter (fun x => 0 < x ∧ x.divisors.card = 3) := by
  ext x
  rw [h₀]
  simp only [Finset.mem_filter, Finset.mem_range]
  tauto
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (S = (Finset.range 1000).filter (fun x => 0 < x ∧ x.divisors.card = 3)) := @DtrLemma44 S h₀
#print axioms DtrLemma44
end S2Run_M021_on3_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_on3_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_on3_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_on3_5_3_lemma
theorem DtrLemma53 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ∀ x : ℕ, x.divisors.card = 3 → 0 < x := by
  intro x hx
  by_contra h
  have hz : x = 0 := by omega
  subst x
  simp at hx
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (∀ x : ℕ, x.divisors.card = 3 → 0 < x) := @DtrLemma53 S h₀
#print axioms DtrLemma53
end S2Run_M021_on3_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_on3_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_on3_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_on3_5_4_lemma
theorem DtrLemma54 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : S = (Finset.range 1000).filter (fun x => 0 < x ∧ x.divisors.card = 3) := by
  ext x
  rw [h₀]
  simp only [Finset.mem_filter, Finset.mem_range]
  tauto
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (S = (Finset.range 1000).filter (fun x => 0 < x ∧ x.divisors.card = 3)) := @DtrLemma54 S h₀
#print axioms DtrLemma54
end S2Run_M021_on3_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_on3_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_on3_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_on3_6_1_lemma
theorem DtrLemma61 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : S = (Finset.range 1000).filter (fun x => 0 < x ∧ x.divisors.card = 3) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, h₀]
  omega
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (S = (Finset.range 1000).filter (fun x => 0 < x ∧ x.divisors.card = 3)) := @DtrLemma61 S h₀
#print axioms DtrLemma61
end S2Run_M021_on3_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_on3_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_on3_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_on3_6_3_lemma
theorem DtrLemma63 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : S = (Finset.range 1000).filter (fun x : ℕ => x.divisors.card = 3) := by
  ext x
  rw [h₀]
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hx
    exact ⟨hx.2.1, hx.2.2⟩
  · intro hx
    have hpos : 0 < x := by
      by_contra h
      have hz : x = 0 := by omega
      subst x
      simp at hx
    exact ⟨hpos, hx.1, hx.2⟩
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (S = (Finset.range 1000).filter (fun x : ℕ => x.divisors.card = 3)) := @DtrLemma63 S h₀
#print axioms DtrLemma63
end S2Run_M021_on3_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_on3_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_on3_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_off0_4_2_lemma
theorem DtrLemma42 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11 := by
  decide
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11) := @DtrLemma42 S h₀
#print axioms DtrLemma42
end S2Run_M021_off0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_off0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_off0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_off0_5_1_lemma
theorem DtrLemma51 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ∀ x : ℕ, x ∈ S → x < 1000 := by
  intro x hx
  exact ((h₀ x).mp hx).2.1
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (∀ x : ℕ, x ∈ S → x < 1000) := @DtrLemma51 S h₀
#print axioms DtrLemma51
end S2Run_M021_off0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_off0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_off0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_off0_5_4_lemma
theorem DtrLemma54 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : S = (Finset.range 1000).filter (fun x : ℕ => 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) := by
  ext x
  simp [h₀]
  omega
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (S = (Finset.range 1000).filter (fun x : ℕ => 0 < x ∧ x < 1000 ∧ x.divisors.card = 3)) := @DtrLemma54 S h₀
#print axioms DtrLemma54
end S2Run_M021_off0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_off0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_off0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_off0_6_3_lemma
theorem DtrLemma63 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11 := by
  decide
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11) := @DtrLemma63 S h₀
#print axioms DtrLemma63
end S2Run_M021_off0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_off0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_off0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_off4_6_4_lemma
theorem DtrLemma64 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ∀ x : ℕ, x ∈ S → x < 1000 := by
  intro x hx
  have h := (h₀ x).mp hx
  exact h.2.1
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (∀ x : ℕ, x ∈ S → x < 1000) := @DtrLemma64 S h₀
#print axioms DtrLemma64
end S2Run_M021_off4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_off4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_off4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_off2_4_2_lemma
theorem DtrLemma42 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11 := by
  decide
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11) := @DtrLemma42 S h₀
#print axioms DtrLemma42
end S2Run_M021_off2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_off2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_off2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_off2_4_4_lemma
theorem DtrLemma44 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ∀ S : Finset ℕ, (∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) → S = (Finset.range 1000).filter (fun x => 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) := by
  intro S h₀
  ext x
  simp only [h₀, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hpos, hlt, hcard⟩
    exact ⟨hlt, hpos, hlt, hcard⟩
  · rintro ⟨hlt, hpos, hlt', hcard⟩
    exact ⟨hpos, hlt', hcard⟩
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (∀ S : Finset ℕ, (∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) → S = (Finset.range 1000).filter (fun x => 0 < x ∧ x < 1000 ∧ x.divisors.card = 3)) := @DtrLemma44 S h₀
#print axioms DtrLemma44
end S2Run_M021_off2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_off2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_off2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_off2_5_3_lemma
theorem DtrLemma53 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ∀ x : ℕ, x ∈ ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ) → 0 < x ∧ x < 1000 ∧ x.divisors.card = 3 := by
  intro x h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (∀ x : ℕ, x ∈ ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ) → 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) := @DtrLemma53 S h₀
#print axioms DtrLemma53
end S2Run_M021_off2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_off2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_off2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_off2_5_4_lemma
theorem DtrLemma54 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : 4 ∈ S := by
  rw [h₀]
  decide
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (4 ∈ S) := @DtrLemma54 S h₀
#print axioms DtrLemma54
end S2Run_M021_off2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_off2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_off2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_off2_6_1_lemma
theorem DtrLemma11 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ∀ x : ℕ, x ∈ S → x < 1000 := by
  intro x hx
  exact ((h₀ x).mp hx).2.1
theorem DtrLemma61 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ∀ x : ℕ, x ∈ S → x ∈ Finset.range 1000 := by
  intro x hx
  exact Finset.mem_range.mpr ((@DtrLemma11 S h₀) x hx)
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (∀ x : ℕ, x ∈ S → x ∈ Finset.range 1000) := @DtrLemma61 S h₀
#print axioms DtrLemma61
end S2Run_M021_off2_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_off2_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M021_off2_6_1_lemma.DtrLemma11".toName]
  logInfo ("S2PASS/M021_off2_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_off2_6_3_lemma
theorem DtrLemma63 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ∀ x : ℕ, x ∈ ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ) → 0 < x ∧ x < 1000 ∧ x.divisors.card = 3 := by
  intro x h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (∀ x : ℕ, x ∈ ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ) → 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) := @DtrLemma63 S h₀
#print axioms DtrLemma63
end S2Run_M021_off2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_off2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_off2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_on1_4_2_lemma
theorem DtrLemma42 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11 := by
  decide
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11) := @DtrLemma42 S h₀
#print axioms DtrLemma42
end S2Run_M021_on1_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_on1_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_on1_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_on1_4_3_lemma
theorem DtrLemma43 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (4 : ℕ).divisors.card = 3 := by
  decide
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ((4 : ℕ).divisors.card = 3) := @DtrLemma43 S h₀
#print axioms DtrLemma43
end S2Run_M021_on1_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_on1_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_on1_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_on1_5_2_lemma
theorem DtrLemma52 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11 := by
  decide
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11) := @DtrLemma52 S h₀
#print axioms DtrLemma52
end S2Run_M021_on1_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_on1_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_on1_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_on1_5_3_lemma
theorem DtrLemma53 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (4 : ℕ).divisors.card = 3 := by
  decide
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ((4 : ℕ).divisors.card = 3) := @DtrLemma53 S h₀
#print axioms DtrLemma53
end S2Run_M021_on1_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_on1_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_on1_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_on1_5_4_lemma
theorem DtrLemma54 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11 := by
  decide
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11) := @DtrLemma54 S h₀
#print axioms DtrLemma54
end S2Run_M021_on1_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_on1_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_on1_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_on1_6_4_lemma
theorem DtrLemma64 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11 := by
  decide
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11) := @DtrLemma64 S h₀
#print axioms DtrLemma64
end S2Run_M021_on1_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_on1_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_on1_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_on2_4_2_lemma
theorem DtrLemma42 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : S = (Finset.range 1000).filter (fun x => 0 < x ∧ x.divisors.card = 3) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_range]
  rw [h₀]
  omega
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (S = (Finset.range 1000).filter (fun x => 0 < x ∧ x.divisors.card = 3)) := @DtrLemma42 S h₀
#print axioms DtrLemma42
end S2Run_M021_on2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_on2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_on2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_on2_5_2_lemma
theorem DtrLemma52 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3 := by
  intro x
  exact h₀ x
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) := @DtrLemma52 S h₀
#print axioms DtrLemma52
end S2Run_M021_on2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_on2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_on2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_on2_5_4_lemma
theorem DtrLemma42 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : S = (Finset.range 1000).filter (fun x => 0 < x ∧ x.divisors.card = 3) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_range]
  rw [h₀]
  omega
theorem DtrLemma54 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : S.card = ((Finset.range 1000).filter (fun x => 0 < x ∧ x.divisors.card = 3)).card := by
  rw [(@DtrLemma42 S h₀)]
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (S.card = ((Finset.range 1000).filter (fun x => 0 < x ∧ x.divisors.card = 3)).card) := @DtrLemma54 S h₀
#print axioms DtrLemma54
end S2Run_M021_on2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_on2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M021_on2_5_4_lemma.DtrLemma42".toName]
  logInfo ("S2PASS/M021_on2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_on4_4_2_lemma
theorem DtrLemma42 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11 := by
  decide
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11) := @DtrLemma42 S h₀
#print axioms DtrLemma42
end S2Run_M021_on4_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_on4_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_on4_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_on4_5_1_lemma
theorem DtrLemma51 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11 := by
  decide
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11) := @DtrLemma51 S h₀
#print axioms DtrLemma51
end S2Run_M021_on4_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_on4_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_on4_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_on4_5_2_lemma
theorem DtrLemma52 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11 := by
  decide
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11) := @DtrLemma52 S h₀
#print axioms DtrLemma52
end S2Run_M021_on4_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_on4_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_on4_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_on4_5_3_lemma
theorem DtrLemma53 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : S = (Finset.range 1000).filter (fun x : ℕ => 0 < x ∧ x.divisors.card = 3) := by
  ext x
  rw [h₀, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hx, hlt, hcard⟩
    exact ⟨hlt, hx, hcard⟩
  · rintro ⟨hlt, hx, hcard⟩
    exact ⟨hx, hlt, hcard⟩
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (S = (Finset.range 1000).filter (fun x : ℕ => 0 < x ∧ x.divisors.card = 3)) := @DtrLemma53 S h₀
#print axioms DtrLemma53
end S2Run_M021_on4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_on4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_on4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_on0_5_1_lemma
theorem DtrLemma51 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : S ⊆ Finset.range 1000 := by
  intro x hx
  exact Finset.mem_range.mpr ((h₀ x).mp hx).2.1
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (S ⊆ Finset.range 1000) := @DtrLemma51 S h₀
#print axioms DtrLemma51
end S2Run_M021_on0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_on0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_on0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_on0_6_1_lemma
theorem DtrLemma61 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ∀ x : ℕ, x ∈ (Finset.range 1000).filter (fun x => 0 < x ∧ x.divisors.card = 3) ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3 := by
  intro x
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h
    exact ⟨h.2.1, h.1, h.2.2⟩
  · intro h
    exact ⟨h.2.1, h.1, h.2.2⟩
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (∀ x : ℕ, x ∈ (Finset.range 1000).filter (fun x => 0 < x ∧ x.divisors.card = 3) ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) := @DtrLemma61 S h₀
#print axioms DtrLemma61
end S2Run_M021_on0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_on0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_on0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_on0_6_2_lemma
theorem DtrLemma62 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (4 : ℕ).divisors.card = 3 := by
  decide
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ((4 : ℕ).divisors.card = 3) := @DtrLemma62 S h₀
#print axioms DtrLemma62
end S2Run_M021_on0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_on0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_on0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_roff2_4_3_lemma
theorem DtrLemma43 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ∀ x : ℕ, x ∈ ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ) → 0 < x ∧ x < 1000 ∧ x.divisors.card = 3 := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (∀ x : ℕ, x ∈ ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ) → 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) := @DtrLemma43 S h₀
#print axioms DtrLemma43
end S2Run_M021_roff2_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_roff2_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_roff2_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_roff2_4_4_lemma
theorem DtrLemma44 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ∀ x : ℕ, x ∈ S → x < 1000 := by
  intro x hx
  exact ((h₀ x).mp hx).2.1
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (∀ x : ℕ, x ∈ S → x < 1000) := @DtrLemma44 S h₀
#print axioms DtrLemma44
end S2Run_M021_roff2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_roff2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_roff2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_roff2_5_2_lemma
theorem DtrLemma52 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ∀ x : ℕ, x ∈ S → x < 1000 := by
  intro x hx
  rw [h₀] at hx
  exact hx.2.1
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (∀ x : ℕ, x ∈ S → x < 1000) := @DtrLemma52 S h₀
#print axioms DtrLemma52
end S2Run_M021_roff2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_roff2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_roff2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_roff2_5_3_lemma
theorem DtrLemma43 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ∀ x : ℕ, x ∈ ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ) → 0 < x ∧ x < 1000 ∧ x.divisors.card = 3 := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem DtrLemma53 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ∀ x : ℕ, x ∈ ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ) → 0 < x ∧ x < 1000 ∧ x.divisors.card = 3 := by
  exact (@DtrLemma43 S h₀)
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (∀ x : ℕ, x ∈ ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ) → 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) := @DtrLemma53 S h₀
#print axioms DtrLemma53
end S2Run_M021_roff2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_roff2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M021_roff2_5_3_lemma.DtrLemma43".toName]
  logInfo ("S2PASS/M021_roff2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_ron2_4_1_lemma
theorem DtrLemma41 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : 4 ∈ S := by
  rw [h₀]
  decide
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (4 ∈ S) := @DtrLemma41 S h₀
#print axioms DtrLemma41
end S2Run_M021_ron2_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_ron2_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_ron2_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_ron2_4_2_lemma
theorem DtrLemma42 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11 := by
  decide
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11) := @DtrLemma42 S h₀
#print axioms DtrLemma42
end S2Run_M021_ron2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_ron2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_ron2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_ron2_5_1_lemma
theorem DtrLemma51 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : 961 ∈ S := by
  rw [h₀]
  decide
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (961 ∈ S) := @DtrLemma51 S h₀
#print axioms DtrLemma51
end S2Run_M021_ron2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_ron2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_ron2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_ron2_5_4_lemma
theorem DtrLemma54 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ∀ x : ℕ, x ∈ (Finset.range 1000).filter (fun x => 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) ↔ x ∈ S := by
  intro x
  constructor
  · intro hx
    exact (h₀ x).mpr (Finset.mem_filter.mp hx).2
  · intro hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((h₀ x).mp hx).2.1, (h₀ x).mp hx⟩
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (∀ x : ℕ, x ∈ (Finset.range 1000).filter (fun x => 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) ↔ x ∈ S) := @DtrLemma54 S h₀
#print axioms DtrLemma54
end S2Run_M021_ron2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_ron2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_ron2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_ron1_4_2_lemma
theorem DtrLemma42 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11 := by
  decide
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11) := @DtrLemma42 S h₀
#print axioms DtrLemma42
end S2Run_M021_ron1_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_ron1_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_ron1_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_ron1_4_4_lemma
theorem DtrLemma44 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11 := by
  decide
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11) := @DtrLemma44 S h₀
#print axioms DtrLemma44
end S2Run_M021_ron1_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_ron1_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_ron1_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_ron1_5_2_lemma
theorem DtrLemma52 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (4 : ℕ) ∈ ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ) := by
  decide
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ((4 : ℕ) ∈ ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ)) := @DtrLemma52 S h₀
#print axioms DtrLemma52
end S2Run_M021_ron1_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_ron1_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_ron1_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_ron1_6_4_lemma
theorem DtrLemma64 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11 := by
  decide
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11) := @DtrLemma64 S h₀
#print axioms DtrLemma64
end S2Run_M021_ron1_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_ron1_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_ron1_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_roff4_5_4_lemma
theorem DtrLemma21 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ∀ x : ℕ, x ∈ S → x < 1000 := by
  intro x hx
  exact ((h₀ x).mp hx).2.1
theorem DtrLemma54 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ∀ x : ℕ, x ∈ S → x < 1000 := by
  exact (@DtrLemma21 S h₀)
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (∀ x : ℕ, x ∈ S → x < 1000) := @DtrLemma54 S h₀
#print axioms DtrLemma54
end S2Run_M021_roff4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_roff4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M021_roff4_5_4_lemma.DtrLemma21".toName]
  logInfo ("S2PASS/M021_roff4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_ron4_4_3_lemma
theorem DtrLemma43 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ∀ x : ℕ, x ∈ S → x < 1000 := by
  intro x hx
  exact ((h₀ x).mp hx).2.1
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (∀ x : ℕ, x ∈ S → x < 1000) := @DtrLemma43 S h₀
#print axioms DtrLemma43
end S2Run_M021_ron4_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_ron4_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_ron4_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_ron4_4_4_lemma
theorem DtrLemma44 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : S ⊆ Finset.range 1000 := by
  intro x hx
  exact Finset.mem_range.mpr ((h₀ x).mp hx).2.1
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (S ⊆ Finset.range 1000) := @DtrLemma44 S h₀
#print axioms DtrLemma44
end S2Run_M021_ron4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_ron4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_ron4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_ron4_5_1_lemma
theorem DtrLemma51 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : S ⊆ Finset.range 1000 := by
  intro x hx
  rw [Finset.mem_range]
  exact (h₀ x).mp hx |>.2.1
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (S ⊆ Finset.range 1000) := @DtrLemma51 S h₀
#print axioms DtrLemma51
end S2Run_M021_ron4_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_ron4_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_ron4_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_ron4_5_3_lemma
theorem DtrLemma53 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : S = (Finset.range 1000).filter (fun x => 0 < x ∧ x.divisors.card = 3) := by
  ext x
  rw [h₀]
  constructor
  · rintro ⟨hpos, hlt, hcard⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hpos, hcard⟩
  · intro hx
    rcases Finset.mem_filter.mp hx with ⟨hr, hpos, hcard⟩
    exact ⟨hpos, Finset.mem_range.mp hr, hcard⟩
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (S = (Finset.range 1000).filter (fun x => 0 < x ∧ x.divisors.card = 3)) := @DtrLemma53 S h₀
#print axioms DtrLemma53
end S2Run_M021_ron4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_ron4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_ron4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_ron4_6_4_lemma
theorem DtrLemma64 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ∀ x : ℕ, x ∈ (Finset.range 1000).filter (fun x => 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3 := by
  intro x
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hx, h⟩
    exact h
  · intro h
    exact ⟨h.2.1, h⟩
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (∀ x : ℕ, x ∈ (Finset.range 1000).filter (fun x => 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) := @DtrLemma64 S h₀
#print axioms DtrLemma64
end S2Run_M021_ron4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_ron4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_ron4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_roff0_4_1_lemma
theorem DtrLemma41 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ∀ x : ℕ, x ∈ ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ) → x < 1000 := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (∀ x : ℕ, x ∈ ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ) → x < 1000) := @DtrLemma41 S h₀
#print axioms DtrLemma41
end S2Run_M021_roff0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_roff0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_roff0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_roff0_4_2_lemma
theorem DtrLemma42 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11 := by
  decide
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11) := @DtrLemma42 S h₀
#print axioms DtrLemma42
end S2Run_M021_roff0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_roff0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_roff0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_roff0_4_4_lemma
theorem DtrLemma44 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ∀ x : ℕ, x ∈ S → x < 1000 := by
  intro x hx
  exact ((h₀ x).mp hx).2.1
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (∀ x : ℕ, x ∈ S → x < 1000) := @DtrLemma44 S h₀
#print axioms DtrLemma44
end S2Run_M021_roff0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_roff0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_roff0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_roff0_5_3_lemma
theorem DtrLemma53 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ∀ x : ℕ, x ∈ S → x < 1000 := by
  intro x hx
  exact ((h₀ x).mp hx).2.1
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (∀ x : ℕ, x ∈ S → x < 1000) := @DtrLemma53 S h₀
#print axioms DtrLemma53
end S2Run_M021_roff0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_roff0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_roff0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_roff0_6_3_lemma
theorem DtrLemma63 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ∀ x : ℕ, x ∈ S → x < 1000 := by
  intro x hx
  exact (h₀ x).mp hx |>.2.1
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (∀ x : ℕ, x ∈ S → x < 1000) := @DtrLemma63 S h₀
#print axioms DtrLemma63
end S2Run_M021_roff0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_roff0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_roff0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_ron3_4_2_lemma
theorem DtrLemma42 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11 := by
  norm_num
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11) := @DtrLemma42 S h₀
#print axioms DtrLemma42
end S2Run_M021_ron3_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_ron3_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_ron3_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_ron3_4_3_lemma
theorem DtrLemma43 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11 := by
  decide
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11) := @DtrLemma43 S h₀
#print axioms DtrLemma43
end S2Run_M021_ron3_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_ron3_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_ron3_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_ron3_5_3_lemma
theorem DtrLemma53 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11 := by
  decide
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11) := @DtrLemma53 S h₀
#print axioms DtrLemma53
end S2Run_M021_ron3_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_ron3_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_ron3_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_ron3_5_4_lemma
theorem DtrLemma54 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : S = (Finset.range 1000).filter (fun x : ℕ => 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, h₀]
  tauto
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (S = (Finset.range 1000).filter (fun x : ℕ => 0 < x ∧ x < 1000 ∧ x.divisors.card = 3)) := @DtrLemma54 S h₀
#print axioms DtrLemma54
end S2Run_M021_ron3_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_ron3_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_ron3_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_ron0_4_2_lemma
theorem DtrLemma42 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ∀ x : ℕ, x ∈ S → x ∈ Finset.range 1000 := by
  intro x hx
  rw [Finset.mem_range]
  exact ((h₀ x).mp hx).2.1
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (∀ x : ℕ, x ∈ S → x ∈ Finset.range 1000) := @DtrLemma42 S h₀
#print axioms DtrLemma42
end S2Run_M021_ron0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_ron0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_ron0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M021_ron0_5_1_lemma
theorem DtrLemma51 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11 := by
  norm_num
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : (({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11) := @DtrLemma51 S h₀
#print axioms DtrLemma51
end S2Run_M021_ron0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M021_ron0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M021_ron0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0025_off2_4_1_full
theorem DtrGoal (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∃ i j, i < j ∧ a j - a i < ((1 + a i) * (1 + a j)) / 2010 := by
  by_contra h
  push_neg at h
  have gap : ∀ i j : Fin 2011, i < j →
      2010 / (1 + a j) + 1 ≤ 2010 / (1 + a i) := by
    intro i j hij
    have hx : 0 < 1 + a i := by linarith [ha' i]
    have hy : 0 < 1 + a j := by linarith [ha' j]
    have hh := h i j hij
    have h' : (1 + a i) * (1 + a j) ≤ (a j - a i) * 2010 :=
      (div_le_iff₀ (by norm_num : (0:ℝ) < 2010)).mp hh
    have hd : 2010 / (1 + a j) ≤ 2010 / (1 + a i) := by
      apply (div_le_div_iff₀ hy hx).2
      nlinarith [ha.monotone (le_of_lt hij)]
    have hd' : 1 ≤ 2010 / (1 + a i) - 2010 / (1 + a j) := by
      have hp : 0 < (1 + a i) * (1 + a j) := mul_pos hx hy
      have he : 2010 / (1 + a i) - 2010 / (1 + a j) =
          ((a j - a i) * 2010) / ((1 + a i) * (1 + a j)) := by
        field_simp
        <;> ring
      rw [he]
      exact (le_div_iff₀ hp).2 (by nlinarith [h'])
    linarith
  have chain : ∀ n (hn : n < 2011),
      2010 / (1 + a ⟨n, hn⟩) ≤ 2010 / (1 + a 0) - n := by
    intro n
    induction n with
    | zero => intro hn; simp
    | succ n ih =>
        intro hn
        have hn' : n < 2011 := Nat.lt_of_succ_lt hn
        have hs := gap ⟨n, hn'⟩ ⟨n + 1, hn⟩ (by simp)
        have hi := ih hn'
        norm_num at hs ⊢
        linarith
  have hc := chain 2010 (by norm_num)
  have hp : 0 < 2010 / (1 + a ⟨2010, by norm_num⟩) :=
    div_pos (by norm_num) (by linarith [ha' ⟨2010, by norm_num⟩])
  have hb : 2010 / (1 + a 0) < 2010 := by
    apply (div_lt_iff₀ (by linarith [ha' 0])).2
    nlinarith [ha' 0]
  linarith
example (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : (∃ i j, i < j ∧ a j - a i < ((1 + a i) * (1 + a j)) / 2010) := @DtrGoal a ha ha'
#print axioms DtrGoal
end S2Run_F0025_off2_4_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0025_off2_4_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0025_off2_4_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0025_off2_4_3_lemma
theorem DtrLemma43 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∀ (x y : ℝ), 0 < x → 0 < y → x * y ≤ 2010 * (y - x) → 1 / y ≤ 1 / x - 1 / 2010 := by
  intro x y hx hy h
  have hx' : x ≠ 0 := ne_of_gt hx
  have hy' : y ≠ 0 := ne_of_gt hy
  field_simp
  nlinarith
example (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : (∀ (x y : ℝ), 0 < x → 0 < y → x * y ≤ 2010 * (y - x) → 1 / y ≤ 1 / x - 1 / 2010) := @DtrLemma43 a ha ha'
#print axioms DtrLemma43
end S2Run_F0025_off2_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0025_off2_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0025_off2_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0025_off2_4_4_lemma
theorem DtrLemma44 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∀ (x y : ℝ), 0 < 1 + x → 0 < 1 + y → (y - x) / ((1 + x) * (1 + y)) = 1 / (1 + x) - 1 / (1 + y) := by
  intro x y hx hy
  field_simp
  ring
example (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : (∀ (x y : ℝ), 0 < 1 + x → 0 < 1 + y → (y - x) / ((1 + x) * (1 + y)) = 1 / (1 + x) - 1 / (1 + y)) := @DtrLemma44 a ha ha'
#print axioms DtrLemma44
end S2Run_F0025_off2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0025_off2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0025_off2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0025_off2_5_4_lemma
theorem DtrLemma54 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∀ x : ℝ, 0 < x → 1 / (1 + x) < 1 := by
  intro x hx
  exact (div_lt_one (by linarith)).2 (by linarith)
example (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : (∀ x : ℝ, 0 < x → 1 / (1 + x) < 1) := @DtrLemma54 a ha ha'
#print axioms DtrLemma54
end S2Run_F0025_off2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0025_off2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0025_off2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0025_off0_5_1_lemma
theorem DtrLemma51 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∀ a : Fin 2011 → ℝ, (∀ i, 0 < a i) → (∀ i j, i < j → ((1 + a i) * (1 + a j)) / 2010 ≤ a j - a i) → ∀ i j, i < j → 2010 / (1 + a j) + 1 ≤ 2010 / (1 + a i) := by
  intro a ha h i j hij
  have hx : 0 < 1 + a i := by linarith [ha i]
  have hy : 0 < 1 + a j := by linarith [ha j]
  have hh := (div_le_iff₀ (by norm_num : (0:ℝ) < 2010)).mp (h i j hij)
  have heq : 2010 / (1 + a i) - 2010 / (1 + a j) =
      2010 * (a j - a i) / ((1 + a i) * (1 + a j)) := by
    field_simp
    ring
  have hd : 1 ≤ 2010 / (1 + a i) - 2010 / (1 + a j) := by
    rw [heq]
    apply (le_div_iff₀ (mul_pos hx hy)).2
    nlinarith
  linarith
example (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : (∀ a : Fin 2011 → ℝ, (∀ i, 0 < a i) → (∀ i j, i < j → ((1 + a i) * (1 + a j)) / 2010 ≤ a j - a i) → ∀ i j, i < j → 2010 / (1 + a j) + 1 ≤ 2010 / (1 + a i)) := @DtrLemma51 a ha ha'
#print axioms DtrLemma51
end S2Run_F0025_off0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0025_off0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0025_off0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0025_off0_6_3_lemma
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
theorem DtrLemma63 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∀ a : Fin 2011 → ℝ, (∀ i, 0 < a i) → ∀ i j : Fin 2011, i < j → ((1 + a i) * (1 + a j)) / 2010 ≤ a j - a i → 1 / 2010 ≤ a j / (1 + a j) - a i / (1 + a i) := by
  exact (@DtrLemma13 a ha ha')
example (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : (∀ a : Fin 2011 → ℝ, (∀ i, 0 < a i) → ∀ i j : Fin 2011, i < j → ((1 + a i) * (1 + a j)) / 2010 ≤ a j - a i → 1 / 2010 ≤ a j / (1 + a j) - a i / (1 + a i)) := @DtrLemma63 a ha ha'
#print axioms DtrLemma63
end S2Run_F0025_off0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0025_off0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0025_off0_6_3_lemma.DtrLemma13".toName]
  logInfo ("S2PASS/F0025_off0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0025_off4_4_2_lemma
theorem DtrLemma42 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∀ x y : ℝ, 0 < x → 0 < y → 0 < (1 + x) * (1 + y) → ((1 + x) * (1 + y)) / 2010 ≤ y - x → 1 / 2010 ≤ 1 / (1 + x) - 1 / (1 + y) := by
  intro x y hx hy hp h
  have he : 1 / (1 + x) - 1 / (1 + y) = (y - x) / ((1 + x) * (1 + y)) := by
    field_simp
    ring
  rw [he, le_div_iff₀ hp]
  nlinarith
example (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : (∀ x y : ℝ, 0 < x → 0 < y → 0 < (1 + x) * (1 + y) → ((1 + x) * (1 + y)) / 2010 ≤ y - x → 1 / 2010 ≤ 1 / (1 + x) - 1 / (1 + y)) := @DtrLemma42 a ha ha'
#print axioms DtrLemma42
end S2Run_F0025_off4_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0025_off4_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0025_off4_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0025_off4_5_2_lemma
theorem DtrLemma52 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∀ x : ℝ, 0 < x → 0 < 1 / (1 + x) := by
  intro x hx
  exact div_pos zero_lt_one (by linarith)
example (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : (∀ x : ℝ, 0 < x → 0 < 1 / (1 + x)) := @DtrLemma52 a ha ha'
#print axioms DtrLemma52
end S2Run_F0025_off4_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0025_off4_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0025_off4_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0025_off4_5_3_lemma
theorem DtrLemma53 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∀ x y : ℝ, 0 < x → 0 < y → x * y / 2010 ≤ y - x → 2010 / x - 2010 / y ≥ 1 := by
  intro x y hx hy h
  have h' := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2010)).1 h
  rw [div_sub_div _ _ (ne_of_gt hx) (ne_of_gt hy)]
  apply (le_div_iff₀ (mul_pos hx hy)).2
  nlinarith
example (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : (∀ x y : ℝ, 0 < x → 0 < y → x * y / 2010 ≤ y - x → 2010 / x - 2010 / y ≥ 1) := @DtrLemma53 a ha ha'
#print axioms DtrLemma53
end S2Run_F0025_off4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0025_off4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0025_off4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0025_off4_5_4_lemma
theorem DtrLemma54 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∀ x y : ℝ, 0 < 1 + x → 0 < 1 + y → ((1 + x) * (1 + y)) / 2010 ≤ y - x → (1 : ℝ) / 2010 ≤ (y - x) / ((1 + x) * (1 + y)) := by
  intro x y hx hy h
  have hp : 0 < (1 + x) * (1 + y) := mul_pos hx hy
  rw [le_div_iff₀ hp]
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2010)] at h
  nlinarith
example (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : (∀ x y : ℝ, 0 < 1 + x → 0 < 1 + y → ((1 + x) * (1 + y)) / 2010 ≤ y - x → (1 : ℝ) / 2010 ≤ (y - x) / ((1 + x) * (1 + y))) := @DtrLemma54 a ha ha'
#print axioms DtrLemma54
end S2Run_F0025_off4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0025_off4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0025_off4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0025_off4_6_4_lemma
theorem DtrLemma64 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∀ x y : ℝ, 0 < 1 + x → 0 < 1 + y → ((1 + x) * (1 + y)) / 2010 ≤ y - x → (1 : ℝ) / 2010 ≤ (y - x) / ((1 + x) * (1 + y)) := by
  intro x y hx hy h
  rw [le_div_iff₀ (mul_pos hx hy)]
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2010)] at h
  nlinarith
example (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : (∀ x y : ℝ, 0 < 1 + x → 0 < 1 + y → ((1 + x) * (1 + y)) / 2010 ≤ y - x → (1 : ℝ) / 2010 ≤ (y - x) / ((1 + x) * (1 + y))) := @DtrLemma64 a ha ha'
#print axioms DtrLemma64
end S2Run_F0025_off4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0025_off4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0025_off4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0025_on1_5_1_lemma
theorem DtrLemma51 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∀ (a : Fin 2011 → ℝ), (∀ i, 0 < a i) → (∀ i j, i < j → ((1 + a i) * (1 + a j)) / 2010 ≤ a j - a i) → ∀ i j, i < j → 2010 / (1 + a j) + 1 ≤ 2010 / (1 + a i) := by
  intro a ha hh i j hij
  have hx : 0 < 1 + a i := by linarith [ha i]
  have hy : 0 < 1 + a j := by linarith [ha j]
  have h' : (1 + a i) * (1 + a j) ≤ (a j - a i) * 2010 :=
    (div_le_iff₀ (by norm_num : (0 : ℝ) < 2010)).mp (hh i j hij)
  have hm : 2010 * (1 + a i) ≤ (2009 - a i) * (1 + a j) := by nlinarith
  have hd : 2010 / (1 + a j) ≤ (2009 - a i) / (1 + a i) :=
    (div_le_div_iff₀ hy hx).2 hm
  have he : (2009 - a i) / (1 + a i) + 1 = 2010 / (1 + a i) := by
    field_simp
    ring
  linarith
example (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : (∀ (a : Fin 2011 → ℝ), (∀ i, 0 < a i) → (∀ i j, i < j → ((1 + a i) * (1 + a j)) / 2010 ≤ a j - a i) → ∀ i j, i < j → 2010 / (1 + a j) + 1 ≤ 2010 / (1 + a i)) := @DtrLemma51 a ha ha'
#print axioms DtrLemma51
end S2Run_F0025_on1_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0025_on1_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0025_on1_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0025_on1_6_1_full
theorem DtrGoal (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∃ i j, i < j ∧ a j - a i < ((1 + a i) * (1 + a j)) / 2010 := by
  by_contra h
  push_neg at h
  have gap : ∀ i j : Fin 2011, i < j → 2010 / (1 + a j) + 1 ≤ 2010 / (1 + a i) := by
    intro i j hij
    have hx : 0 < 1 + a i := by linarith [ha' i]
    have hy : 0 < 1 + a j := by linarith [ha' j]
    have h' : (1 + a i) * (1 + a j) ≤ (a j - a i) * 2010 :=
      (div_le_iff₀ (by norm_num : (0 : ℝ) < 2010)).mp (h i j hij)
    have hm : 2010 * (1 + a i) ≤ (2009 - a i) * (1 + a j) := by nlinarith
    have hd : 2010 / (1 + a j) ≤ (2009 - a i) / (1 + a i) :=
      (div_le_div_iff₀ hy hx).2 hm
    have he : (2009 - a i) / (1 + a i) + 1 = 2010 / (1 + a i) := by
      field_simp
      ring
    linarith
  have chain : ∀ n (hn : n < 2011), 2010 / (1 + a ⟨n, hn⟩) ≤ 2010 / (1 + a 0) - n := by
    intro n
    induction n with
    | zero => intro hn; simp
    | succ n ih =>
        intro hn
        have hn' : n < 2011 := Nat.lt_of_succ_lt hn
        have hs := gap ⟨n, hn'⟩ ⟨n + 1, hn⟩ (by exact Nat.lt_succ_self n)
        have hi := ih hn'
        simp only [Nat.cast_add, Nat.cast_one] at *
        linarith
  have hx : 0 < 1 + a 0 := by linarith [ha' 0]
  have hy : 0 < 1 + a ⟨2010, by norm_num⟩ := by linarith [ha' ⟨2010, by norm_num⟩]
  have hb0 : 2010 / (1 + a 0) < 2010 :=
    (div_lt_iff₀ hx).2 (by linarith [ha' 0])
  have hbp : 0 < 2010 / (1 + a ⟨2010, by norm_num⟩) := div_pos (by norm_num) hy
  have hc := chain 2010 (by norm_num)
  norm_num at hc
  linarith
example (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : (∃ i j, i < j ∧ a j - a i < ((1 + a i) * (1 + a j)) / 2010) := @DtrGoal a ha ha'
#print axioms DtrGoal
end S2Run_F0025_on1_6_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0025_on1_6_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0025_on1_6_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0025_on2_4_4_lemma
theorem DtrLemma44 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∀ x y : ℝ, 0 < x → 0 < y → ((1 + x) * (1 + y)) / 2010 ≤ y - x → 1 / 2010 ≤ 1 / (1 + x) - 1 / (1 + y) := by
  intro x y hx hy h
  have hp : 0 < (1 + x) * (1 + y) := mul_pos (by linarith) (by linarith)
  have he : 1 / (1 + x) - 1 / (1 + y) = (y - x) / ((1 + x) * (1 + y)) := by
    field_simp
    ring
  rw [he]
  apply (le_div_iff₀ hp).2
  nlinarith
example (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : (∀ x y : ℝ, 0 < x → 0 < y → ((1 + x) * (1 + y)) / 2010 ≤ y - x → 1 / 2010 ≤ 1 / (1 + x) - 1 / (1 + y)) := @DtrLemma44 a ha ha'
#print axioms DtrLemma44
end S2Run_F0025_on2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0025_on2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0025_on2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0025_on2_5_1_lemma
theorem DtrLemma51 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∀ x : ℝ, 0 < x → 0 < 1 / (1 + x) ∧ 1 / (1 + x) < 1 := by
  intro x hx
  have hp : 0 < 1 + x := by linarith
  constructor
  · exact div_pos zero_lt_one hp
  · rw [div_lt_one hp]
    linarith
example (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : (∀ x : ℝ, 0 < x → 0 < 1 / (1 + x) ∧ 1 / (1 + x) < 1) := @DtrLemma51 a ha ha'
#print axioms DtrLemma51
end S2Run_F0025_on2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0025_on2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0025_on2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0025_on2_5_1_full
theorem DtrLemma44 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∀ x y : ℝ, 0 < x → 0 < y → ((1 + x) * (1 + y)) / 2010 ≤ y - x → 1 / 2010 ≤ 1 / (1 + x) - 1 / (1 + y) := by
  intro x y hx hy h
  have hp : 0 < (1 + x) * (1 + y) := mul_pos (by linarith) (by linarith)
  have he : 1 / (1 + x) - 1 / (1 + y) = (y - x) / ((1 + x) * (1 + y)) := by
    field_simp
    ring
  rw [he]
  apply (le_div_iff₀ hp).2
  nlinarith
theorem DtrGoal (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∃ i j, i < j ∧ a j - a i < ((1 + a i) * (1 + a j)) / 2010 := by
  by_contra h
  push_neg at h
  let b : Fin 2011 → ℝ := fun i => 1 / (1 + a i)
  have hb : ∀ i, 0 < b i ∧ b i < 1 := by
    intro i
    have hp : 0 < 1 + a i := by linarith [ha' i]
    constructor
    · exact div_pos zero_lt_one hp
    · rw [div_lt_one hp]
      linarith [ha' i]
  have gap : ∀ i j : Fin 2011, i < j → 1 / 2010 ≤ b i - b j := by
    intro i j hij
    exact (@DtrLemma44 a ha ha') (a i) (a j) (ha' i) (ha' j) (h i j hij)
  have chain : ∀ n (hn : n < 2011), b ⟨n, hn⟩ + n / 2010 ≤ b 0 := by
    intro n
    induction n with
    | zero =>
        intro hn
        simp
    | succ n ih =>
        intro hn
        have hn' : n < 2011 := Nat.lt_of_succ_lt hn
        have hs := gap ⟨n, hn'⟩ ⟨n + 1, hn⟩ (by simp)
        have hi := ih hn'
        push_cast
        linarith
  have hc := chain 2010 (by norm_num)
  have hp := (hb ⟨2010, by norm_num⟩).1
  have hz := (hb 0).2
  norm_num at hc
  linarith
example (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : (∃ i j, i < j ∧ a j - a i < ((1 + a i) * (1 + a j)) / 2010) := @DtrGoal a ha ha'
#print axioms DtrGoal
end S2Run_F0025_on2_5_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0025_on2_5_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0025_on2_5_1_full.DtrLemma44".toName]
  logInfo ("S2PASS/F0025_on2_5_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0025_on2_5_3_lemma
theorem DtrLemma44 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∀ x y : ℝ, 0 < x → 0 < y → ((1 + x) * (1 + y)) / 2010 ≤ y - x → 1 / 2010 ≤ 1 / (1 + x) - 1 / (1 + y) := by
  intro x y hx hy h
  have hp : 0 < (1 + x) * (1 + y) := mul_pos (by linarith) (by linarith)
  have he : 1 / (1 + x) - 1 / (1 + y) = (y - x) / ((1 + x) * (1 + y)) := by
    field_simp
    ring
  rw [he]
  apply (le_div_iff₀ hp).2
  nlinarith
theorem DtrLemma53 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∀ x y : ℝ, 0 < x → 0 < y → ((1 + x) * (1 + y)) / 2010 ≤ y - x → 1 / 2010 ≤ 1 / (1 + x) - 1 / (1 + y) := by
  exact (@DtrLemma44 a ha ha')
example (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : (∀ x y : ℝ, 0 < x → 0 < y → ((1 + x) * (1 + y)) / 2010 ≤ y - x → 1 / 2010 ≤ 1 / (1 + x) - 1 / (1 + y)) := @DtrLemma53 a ha ha'
#print axioms DtrLemma53
end S2Run_F0025_on2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0025_on2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0025_on2_5_3_lemma.DtrLemma44".toName]
  logInfo ("S2PASS/F0025_on2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0025_on2_6_1_lemma
theorem DtrLemma61 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∀ x y : ℝ, 0 < x → 0 < y → x < y → 1 / (1 + y) < 1 / (1 + x) := by
  intro x y hx hy hxy
  apply one_div_lt_one_div_of_lt
  · linarith
  · linarith
example (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : (∀ x y : ℝ, 0 < x → 0 < y → x < y → 1 / (1 + y) < 1 / (1 + x)) := @DtrLemma61 a ha ha'
#print axioms DtrLemma61
end S2Run_F0025_on2_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0025_on2_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0025_on2_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0025_on2_6_1_full
theorem DtrLemma44 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∀ x y : ℝ, 0 < x → 0 < y → ((1 + x) * (1 + y)) / 2010 ≤ y - x → 1 / 2010 ≤ 1 / (1 + x) - 1 / (1 + y) := by
  intro x y hx hy h
  have hp : 0 < (1 + x) * (1 + y) := mul_pos (by linarith) (by linarith)
  have he : 1 / (1 + x) - 1 / (1 + y) = (y - x) / ((1 + x) * (1 + y)) := by
    field_simp
    ring
  rw [he]
  apply (le_div_iff₀ hp).2
  nlinarith
theorem DtrGoal (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∃ i j, i < j ∧ a j - a i < ((1 + a i) * (1 + a j)) / 2010 := by
  by_contra h
  push_neg at h
  let b : Fin 2011 → ℝ := fun i => 1 / (1 + a i)
  have hb : ∀ i, 0 < b i ∧ b i < 1 := by
    intro i
    have hp : 0 < 1 + a i := by linarith [ha' i]
    constructor
    · exact div_pos zero_lt_one hp
    · rw [div_lt_one hp]
      linarith [ha' i]
  have gap : ∀ i j : Fin 2011, i < j → 1 / 2010 ≤ b i - b j := by
    intro i j hij
    exact (@DtrLemma44 a ha ha') (a i) (a j) (ha' i) (ha' j) (h i j hij)
  have chain : ∀ n (hn : n < 2011), b ⟨n, hn⟩ + n / 2010 ≤ b 0 := by
    intro n
    induction n with
    | zero =>
        intro hn
        simp
    | succ n ih =>
        intro hn
        have hn' : n < 2011 := Nat.lt_of_succ_lt hn
        have hs := gap ⟨n, hn'⟩ ⟨n + 1, hn⟩ (by simp)
        have hi := ih hn'
        push_cast
        linarith
  have hc := chain 2010 (by norm_num)
  have hp := (hb ⟨2010, by norm_num⟩).1
  have hz := (hb 0).2
  norm_num at hc
  linarith
example (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : (∃ i j, i < j ∧ a j - a i < ((1 + a i) * (1 + a j)) / 2010) := @DtrGoal a ha ha'
#print axioms DtrGoal
end S2Run_F0025_on2_6_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0025_on2_6_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0025_on2_6_1_full.DtrLemma44".toName]
  logInfo ("S2PASS/F0025_on2_6_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0025_on2_6_3_lemma
theorem DtrLemma44 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∀ x y : ℝ, 0 < x → 0 < y → ((1 + x) * (1 + y)) / 2010 ≤ y - x → 1 / 2010 ≤ 1 / (1 + x) - 1 / (1 + y) := by
  intro x y hx hy h
  have hp : 0 < (1 + x) * (1 + y) := mul_pos (by linarith) (by linarith)
  have he : 1 / (1 + x) - 1 / (1 + y) = (y - x) / ((1 + x) * (1 + y)) := by
    field_simp
    ring
  rw [he]
  apply (le_div_iff₀ hp).2
  nlinarith
theorem DtrLemma63 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∀ x y : ℝ, 0 < x → 0 < y → ((1 + x) * (1 + y)) / 2010 ≤ y - x → 1 / 2010 ≤ 1 / (1 + x) - 1 / (1 + y) := by
  exact (@DtrLemma44 a ha ha')
example (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : (∀ x y : ℝ, 0 < x → 0 < y → ((1 + x) * (1 + y)) / 2010 ≤ y - x → 1 / 2010 ≤ 1 / (1 + x) - 1 / (1 + y)) := @DtrLemma63 a ha ha'
#print axioms DtrLemma63
end S2Run_F0025_on2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0025_on2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0025_on2_6_3_lemma.DtrLemma44".toName]
  logInfo ("S2PASS/F0025_on2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0025_on2_6_4_lemma
theorem DtrLemma44 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∀ x y : ℝ, 0 < x → 0 < y → ((1 + x) * (1 + y)) / 2010 ≤ y - x → 1 / 2010 ≤ 1 / (1 + x) - 1 / (1 + y) := by
  intro x y hx hy h
  have hp : 0 < (1 + x) * (1 + y) := mul_pos (by linarith) (by linarith)
  have he : 1 / (1 + x) - 1 / (1 + y) = (y - x) / ((1 + x) * (1 + y)) := by
    field_simp
    ring
  rw [he]
  apply (le_div_iff₀ hp).2
  nlinarith
theorem DtrLemma64 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∀ x y : ℝ, 0 < x → 0 < y → ((1 + x) * (1 + y)) / 2010 ≤ y - x → 1 / 2010 ≤ 1 / (1 + x) - 1 / (1 + y) := by
  exact (@DtrLemma44 a ha ha')
example (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : (∀ x y : ℝ, 0 < x → 0 < y → ((1 + x) * (1 + y)) / 2010 ≤ y - x → 1 / 2010 ≤ 1 / (1 + x) - 1 / (1 + y)) := @DtrLemma64 a ha ha'
#print axioms DtrLemma64
end S2Run_F0025_on2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0025_on2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0025_on2_6_4_lemma.DtrLemma44".toName]
  logInfo ("S2PASS/F0025_on2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0025_on0_6_2_lemma
theorem DtrLemma62 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∀ x y : ℝ, 0 < 1 + x → 0 < 1 + y → ((1 + x) * (1 + y)) / 2010 ≤ y - x → 1 / (1 + y) ≤ 1 / (1 + x) - 1 / 2010 := by
  intro x y hx hy h
  have hx' : 1 + x ≠ 0 := ne_of_gt hx
  have hy' : 1 + y ≠ 0 := ne_of_gt hy
  field_simp
  nlinarith [h]
example (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : (∀ x y : ℝ, 0 < 1 + x → 0 < 1 + y → ((1 + x) * (1 + y)) / 2010 ≤ y - x → 1 / (1 + y) ≤ 1 / (1 + x) - 1 / 2010) := @DtrLemma62 a ha ha'
#print axioms DtrLemma62
end S2Run_F0025_on0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0025_on0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0025_on0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0025_on0_6_3_lemma
theorem DtrLemma63 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∀ x : ℝ, 0 < x → x / (1 + x) < 1 := by
  intro x hx
  rw [div_lt_one (by linarith : 0 < 1 + x)]
  linarith
example (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : (∀ x : ℝ, 0 < x → x / (1 + x) < 1) := @DtrLemma63 a ha ha'
#print axioms DtrLemma63
end S2Run_F0025_on0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0025_on0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0025_on0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0025_on4_5_1_lemma
theorem DtrLemma51 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∀ x y : ℝ, 0 < x → 0 < y → ((1 + x) * (1 + y)) / 2010 ≤ y - x → 2010 / (1 + y) ≤ 2010 / (1 + x) - 1 := by
  intro x y hx hy h
  have hx' : 0 < 1 + x := by linarith
  have hy' : 0 < 1 + y := by linarith
  have hp : (1 + x) * (1 + y) ≤ (y - x) * 2010 := by
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2010)).mp h
  have hm := mul_le_mul_of_nonneg_left hp hx'.le
  apply (div_le_iff₀ hy').2
  have he : (2010 / (1 + x) - 1) * (1 + y) =
      (2010 - (1 + x)) * (1 + y) / (1 + x) := by
    field_simp
  rw [he]
  apply (le_div_iff₀ hx').2
  nlinarith
example (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : (∀ x y : ℝ, 0 < x → 0 < y → ((1 + x) * (1 + y)) / 2010 ≤ y - x → 2010 / (1 + y) ≤ 2010 / (1 + x) - 1) := @DtrLemma51 a ha ha'
#print axioms DtrLemma51
end S2Run_F0025_on4_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0025_on4_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0025_on4_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0025_on4_6_3_lemma
theorem DtrLemma63 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∀ x y : ℝ, 0 < x → 0 < y → ((1 + x) * (1 + y)) / 2010 ≤ y - x → (1 : ℝ) / 2010 ≤ 1 / (1 + x) - 1 / (1 + y) := by
  intro x y hx hy h
  have hx' : 0 < 1 + x := by linarith
  have hy' : 0 < 1 + y := by linarith
  have hp : 0 < (1 + x) * (1 + y) := mul_pos hx' hy'
  have he : 1 / (1 + x) - 1 / (1 + y) = (y - x) / ((1 + x) * (1 + y)) := by
    field_simp [ne_of_gt hx', ne_of_gt hy']
    ring
  rw [he, le_div_iff₀ hp]
  have hh := (div_le_iff₀ (show (0 : ℝ) < 2010 by norm_num)).mp h
  nlinarith
example (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : (∀ x y : ℝ, 0 < x → 0 < y → ((1 + x) * (1 + y)) / 2010 ≤ y - x → (1 : ℝ) / 2010 ≤ 1 / (1 + x) - 1 / (1 + y)) := @DtrLemma63 a ha ha'
#print axioms DtrLemma63
end S2Run_F0025_on4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0025_on4_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0025_on4_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0025_on4_6_4_lemma
theorem DtrLemma64 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∀ x y : ℝ, 0 < x → 0 < y → ((1 + x) * (1 + y)) / 2010 ≤ y - x → (1 : ℝ) / 2010 ≤ 1 / (1 + x) - 1 / (1 + y) := by
  intro x y hx hy h
  have hp₁ : 0 < 1 + x := by linarith
  have hp₂ : 0 < 1 + y := by linarith
  have he : 1 / (1 + x) - 1 / (1 + y) =
      (y - x) / ((1 + x) * (1 + y)) := by
    field_simp [ne_of_gt hp₁, ne_of_gt hp₂]
    <;> ring
  rw [he, div_le_div_iff₀ (by norm_num) (mul_pos hp₁ hp₂)]
  nlinarith
example (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : (∀ x y : ℝ, 0 < x → 0 < y → ((1 + x) * (1 + y)) / 2010 ≤ y - x → (1 : ℝ) / 2010 ≤ 1 / (1 + x) - 1 / (1 + y)) := @DtrLemma64 a ha ha'
#print axioms DtrLemma64
end S2Run_F0025_on4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0025_on4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0025_on4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0025_on3_5_4_lemma
theorem DtrLemma54 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : ∀ x y : ℝ, 0 < x → 0 < y → (y - x) * 2010 ≥ (1 + x) * (1 + y) → 1 / 2010 ≤ 1 / (1 + x) - 1 / (1 + y) := by
  intro x y hx hy h
  have hx' : 1 + x ≠ 0 := by linarith
  have hy' : 1 + y ≠ 0 := by linarith
  field_simp
  nlinarith [h]
example (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : (∀ x y : ℝ, 0 < x → 0 < y → (y - x) * 2010 ≥ (1 + x) * (1 + y) → 1 / 2010 ≤ 1 / (1 + x) - 1 / (1 + y)) := @DtrLemma54 a ha ha'
#print axioms DtrLemma54
end S2Run_F0025_on3_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0025_on3_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0025_on3_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off4_4_2_lemma
theorem DtrLemma42 (a b c : ℝ) : a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 = (1 / 3) * (a + b + c) ^ 2 := by
  ring
example (a b c : ℝ) : (a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 = (1 / 3) * (a + b + c) ^ 2) := @DtrLemma42 a b c
#print axioms DtrLemma42
end S2Run_F0996_off4_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off4_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_off4_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off4_4_3_lemma
theorem DtrLemma43 (a b c : ℝ) : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2 - (a * b + b * c + c * a)) := by
  ring
example (a b c : ℝ) : ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2 - (a * b + b * c + c * a))) := @DtrLemma43 a b c
#print axioms DtrLemma43
end S2Run_F0996_off4_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off4_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_off4_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off4_5_3_lemma
theorem DtrLemma53 (a b c : ℝ) : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2 - (a * b + b * c + c * a)) := by
  ring
example (a b c : ℝ) : ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2 - (a * b + b * c + c * a))) := @DtrLemma53 a b c
#print axioms DtrLemma53
end S2Run_F0996_off4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_off4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off4_5_4_lemma
theorem DtrLemma54 (a b c : ℝ) : a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 = (1 / 3) * (a + b + c) ^ 2 := by
  ring
example (a b c : ℝ) : (a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 = (1 / 3) * (a + b + c) ^ 2) := @DtrLemma54 a b c
#print axioms DtrLemma54
end S2Run_F0996_off4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_off4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off4_5_4_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    apply max_le
    · apply max_le
      · exact (@DtrLemma23 a b c) a b c
      · have h' := (@DtrLemma23 a b c) b c a
        nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    · have h' := (@DtrLemma23 a b c) c a b
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hid : a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 =
      (1 / 3) * (a + b + c) ^ 2 := by
    ring
  linarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_off4_5_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off4_5_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_off4_5_4_full.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_off4_5_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off4_6_2_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma62 (a b c : ℝ) : max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  apply max_le
  · apply max_le
    · exact (@DtrLemma23 a b c) a b c
    · have h := (@DtrLemma23 a b c) b c a
      nlinarith
  · have h := (@DtrLemma23 a b c) c a b
    nlinarith
example (a b c : ℝ) : (max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma62 a b c
#print axioms DtrLemma62
end S2Run_F0996_off4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_off4_6_2_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_off4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off4_6_2_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma42 (a b c : ℝ) : a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 = (1 / 3) * (a + b + c) ^ 2 := by
  ring
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    apply max_le
    · apply max_le
      · exact (@DtrLemma23 a b c) a b c
      · have h := (@DtrLemma23 a b c) b c a
        nlinarith
    · have h := (@DtrLemma23 a b c) c a b
      nlinarith
  linarith [(@DtrLemma42 a b c)]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_off4_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off4_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_off4_6_2_full.DtrLemma23".toName,"S2Run_F0996_off4_6_2_full.DtrLemma42".toName]
  logInfo ("S2PASS/F0996_off4_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off4_6_3_lemma
theorem DtrLemma63 (a b c : ℝ) : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2 - (a * b + b * c + c * a)) := by
  ring
example (a b c : ℝ) : ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2 - (a * b + b * c + c * a))) := @DtrLemma63 a b c
#print axioms DtrLemma63
end S2Run_F0996_off4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off4_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_off4_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off4_6_4_lemma
theorem DtrLemma64 (a b c : ℝ) : a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 = (1 / 3) * (a + b + c) ^ 2 := by
  ring
example (a b c : ℝ) : (a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 = (1 / 3) * (a + b + c) ^ 2) := @DtrLemma64 a b c
#print axioms DtrLemma64
end S2Run_F0996_off4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_off4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off4_6_4_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    apply max_le
    · apply max_le
      · exact (@DtrLemma23 a b c) a b c
      · have h' := (@DtrLemma23 a b c) b c a
        nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    · have h' := (@DtrLemma23 a b c) c a b
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hid : a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 =
      (1 / 3) * (a + b + c) ^ 2 := by
    ring
  linarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_off4_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off4_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_off4_6_4_full.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_off4_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on0_4_4_lemma
theorem DtrLemma44 (a b c : ℝ) : ∀ x y z : ℝ, |x - y| ≤ 1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by
  intro x y z
  have h1 : |x - y| ≤ 1 + (x - y) ^ 2 / 4 := by
    have hs := sq_nonneg (|x - y| - 2)
    nlinarith [sq_abs (x - y)]
  have h2 : (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 ≥
      3 / 2 * (x - y) ^ 2 := by
    nlinarith [sq_nonneg (x + y - 2 * z)]
  nlinarith
example (a b c : ℝ) : (∀ x y z : ℝ, |x - y| ≤ 1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6) := @DtrLemma44 a b c
#print axioms DtrLemma44
end S2Run_F0996_on0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_on0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on0_4_4_full
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have hp (x y z : ℝ) : |x - y| ≤
      1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by
    have h1 : |x - y| ≤ 1 + (x - y) ^ 2 / 4 := by
      have hs := sq_nonneg (|x - y| - 2)
      nlinarith [sq_abs (x - y)]
    have h2 : (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 ≥
        3 / 2 * (x - y) ^ 2 := by
      nlinarith [sq_nonneg (x + y - 2 * z)]
    nlinarith
  have hm : max (max |a - b| |b - c|) |c - a| ≤
      1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6 := by
    apply max_le
    · apply max_le
      · nlinarith [hp a b c]
      · nlinarith [hp b c a]
    · nlinarith [hp c a b]
  nlinarith [hm]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_on0_4_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on0_4_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_on0_4_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on0_5_4_full
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have hp (x y z : ℝ) : |x - y| ≤
      1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by
    have h1 : |x - y| ≤ 1 + (x - y) ^ 2 / 4 := by
      have hs := sq_nonneg (|x - y| - 2)
      nlinarith [sq_abs (x - y)]
    have h2 : (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 ≥
        3 / 2 * (x - y) ^ 2 := by
      nlinarith [sq_nonneg (x + y - 2 * z)]
    nlinarith
  have hm : max (max |a - b| |b - c|) |c - a| ≤
      1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6 := by
    apply max_le
    · apply max_le
      · nlinarith [hp a b c]
      · nlinarith [hp b c a]
    · nlinarith [hp c a b]
  nlinarith [hm]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_on0_5_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on0_5_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_on0_5_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on0_6_1_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma61 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 6) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by
  intro a b c
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  apply max_le
  · apply max_le
    · nlinarith [h1]
    · nlinarith [h2]
  · nlinarith [h3]
example (a b c : ℝ) : (∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 6) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2)) := @DtrLemma61 a b c
#print axioms DtrLemma61
end S2Run_F0996_on0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on0_6_1_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_on0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on0_6_3_lemma
theorem DtrLemma13 (a b c : ℝ) : ∀ x y z : ℝ, |x - y| ≤ 1 + ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 6 := by
  intro x y z
  nlinarith [sq_abs (x - y), sq_nonneg (|x - y| - 2), sq_nonneg (2 * (y - z) + (x - y))]
theorem DtrLemma63 (a b c : ℝ) : max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  apply max_le
  · apply max_le
    · exact (@DtrLemma13 a b c) a b c
    · calc
        |b - c| ≤ 1 + ((b - c) ^ 2 + (c - a) ^ 2 + (a - b) ^ 2) / 6 := (@DtrLemma13 a b c) b c a
        _ = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by ring
  · calc
      |c - a| ≤ 1 + ((c - a) ^ 2 + (a - b) ^ 2 + (b - c) ^ 2) / 6 := (@DtrLemma13 a b c) c a b
      _ = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by ring
example (a b c : ℝ) : (max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma63 a b c
#print axioms DtrLemma63
end S2Run_F0996_on0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on0_6_3_lemma.DtrLemma13".toName]
  logInfo ("S2PASS/F0996_on0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on0_6_3_full
theorem DtrLemma13 (a b c : ℝ) : ∀ x y z : ℝ, |x - y| ≤ 1 + ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 6 := by
  intro x y z
  nlinarith [sq_abs (x - y), sq_nonneg (|x - y| - 2), sq_nonneg (2 * (y - z) + (x - y))]
theorem DtrLemma33 (a b c : ℝ) : 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  ring
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have hm : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    apply max_le
    · apply max_le
      · exact (@DtrLemma13 a b c) a b c
      · calc
          |b - c| ≤ 1 + ((b - c) ^ 2 + (c - a) ^ 2 + (a - b) ^ 2) / 6 := (@DtrLemma13 a b c) b c a
          _ = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by ring
    · calc
        |c - a| ≤ 1 + ((c - a) ^ 2 + (a - b) ^ 2 + (b - c) ^ 2) / 6 := (@DtrLemma13 a b c) c a b
        _ = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by ring
  linarith [(@DtrLemma33 a b c)]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_on0_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on0_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on0_6_3_full.DtrLemma13".toName,"S2Run_F0996_on0_6_3_full.DtrLemma33".toName]
  logInfo ("S2PASS/F0996_on0_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on0_6_4_lemma
theorem DtrLemma64 (a b c : ℝ) : ∀ a b c : ℝ, max (max |a - b| |b - c|) |c - a| ≤ 1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6 := by
  intro a b c
  have hp (x y z : ℝ) : |x - y| ≤ 1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by
    have h1 : |x - y| ≤ 1 + (x - y) ^ 2 / 4 := by
      have hs := sq_nonneg (|x - y| - 2)
      nlinarith [sq_abs (x - y)]
    have h2 : (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 ≥ 3 / 2 * (x - y) ^ 2 := by
      nlinarith [sq_nonneg (x + y - 2 * z)]
    nlinarith
  apply max_le
  · apply max_le
    · nlinarith [hp a b c]
    · nlinarith [hp b c a]
  · nlinarith [hp c a b]
example (a b c : ℝ) : (∀ a b c : ℝ, max (max |a - b| |b - c|) |c - a| ≤ 1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6) := @DtrLemma64 a b c
#print axioms DtrLemma64
end S2Run_F0996_on0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_on0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on0_6_4_full
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have hp (x y z : ℝ) : |x - y| ≤ 1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by
    have h1 : |x - y| ≤ 1 + (x - y) ^ 2 / 4 := by
      have hs := sq_nonneg (|x - y| - 2)
      nlinarith [sq_abs (x - y)]
    have h2 : (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 ≥ 3 / 2 * (x - y) ^ 2 := by
      nlinarith [sq_nonneg (x + y - 2 * z)]
    nlinarith
  have hm : max (max |a - b| |b - c|) |c - a| ≤ 1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6 := by
    apply max_le
    · apply max_le
      · nlinarith [hp a b c]
      · nlinarith [hp b c a]
    · nlinarith [hp c a b]
  nlinarith [hm]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_on0_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on0_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_on0_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off2_4_1_lemma
theorem DtrLemma41 (a b c : ℝ) : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 2 * ((a + b + c) ^ 2 - 3 * (a * b + b * c + c * a)) := by
  ring
example (a b c : ℝ) : ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 2 * ((a + b + c) ^ 2 - 3 * (a * b + b * c + c * a))) := @DtrLemma41 a b c
#print axioms DtrLemma41
end S2Run_F0996_off2_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off2_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_off2_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off2_4_2_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma42 (a b c : ℝ) : max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  have h₁ := (@DtrLemma23 a b c) a b c
  have h₂ := (@DtrLemma23 a b c) b c a
  have h₃ := (@DtrLemma23 a b c) c a b
  apply max_le
  · apply max_le <;> linarith
  · linarith
example (a b c : ℝ) : (max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma42 a b c
#print axioms DtrLemma42
end S2Run_F0996_off2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_off2_4_2_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_off2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off2_4_2_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h₁ := (@DtrLemma23 a b c) a b c
  have h₂ := (@DtrLemma23 a b c) b c a
  have h₃ := (@DtrLemma23 a b c) c a b
  have hm : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    apply max_le
    · apply max_le <;> linarith
    · linarith
  nlinarith [sq_nonneg (a + b + c)]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_off2_4_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off2_4_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_off2_4_2_full.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_off2_4_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off2_4_4_lemma
theorem DtrLemma44 (a b c : ℝ) : ∀ x y z : ℝ, |x - y| ≤ 1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by
  intro x y z
  have h1 : |x - y| ≤ 1 + (x - y) ^ 2 / 4 := by
    have hs := sq_nonneg (|x - y| - 2)
    nlinarith [sq_abs (x - y)]
  have h2 : (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 ≥
      3 / 2 * (x - y) ^ 2 := by
    nlinarith [sq_nonneg (x + y - 2 * z)]
  nlinarith
example (a b c : ℝ) : (∀ x y z : ℝ, |x - y| ≤ 1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6) := @DtrLemma44 a b c
#print axioms DtrLemma44
end S2Run_F0996_off2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_off2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off2_4_4_full
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have hp (x y z : ℝ) : |x - y| ≤
      1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by
    have h1 : |x - y| ≤ 1 + (x - y) ^ 2 / 4 := by
      have hs := sq_nonneg (|x - y| - 2)
      nlinarith [sq_abs (x - y)]
    have h2 : (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 ≥
        3 / 2 * (x - y) ^ 2 := by
      nlinarith [sq_nonneg (x + y - 2 * z)]
    nlinarith
  have hm : max (max |a - b| |b - c|) |c - a| ≤
      1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6 := by
    apply max_le
    · apply max_le
      · exact hp a b c
      · have h := hp b c a
        ring_nf at h ⊢
        linarith
    · have h := hp c a b
      ring_nf at h ⊢
      linarith
  nlinarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_off2_4_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off2_4_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_off2_4_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off2_5_1_lemma
theorem DtrLemma51 (a b c : ℝ) : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 2 * ((a + b + c) ^ 2 - 3 * (a * b + b * c + c * a)) := by
  ring
example (a b c : ℝ) : ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 2 * ((a + b + c) ^ 2 - 3 * (a * b + b * c + c * a))) := @DtrLemma51 a b c
#print axioms DtrLemma51
end S2Run_F0996_off2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_off2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off2_5_2_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma52 (a b c : ℝ) : max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  have h₁ := (@DtrLemma23 a b c) a b c
  have h₂ := (@DtrLemma23 a b c) b c a
  have h₃ := (@DtrLemma23 a b c) c a b
  apply max_le
  · apply max_le <;> linarith
  · linarith
example (a b c : ℝ) : (max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma52 a b c
#print axioms DtrLemma52
end S2Run_F0996_off2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_off2_5_2_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_off2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off2_5_2_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h₁ := (@DtrLemma23 a b c) a b c
  have h₂ := (@DtrLemma23 a b c) b c a
  have h₃ := (@DtrLemma23 a b c) c a b
  have hm : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    apply max_le
    · apply max_le <;> linarith
    · linarith
  nlinarith [sq_nonneg (a + b + c)]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_off2_5_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off2_5_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_off2_5_2_full.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_off2_5_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off2_5_3_lemma
theorem DtrLemma53 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  apply max_le
  · apply max_le
    · nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
    · nlinarith [sq_abs (b - c), sq_nonneg (|b - c| - 2), sq_nonneg (2 * (c - a) + (b - c))]
  · nlinarith [sq_abs (c - a), sq_nonneg (|c - a| - 2), sq_nonneg (2 * (a - b) + (c - a))]
example (a b c : ℝ) : (∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma53 a b c
#print axioms DtrLemma53
end S2Run_F0996_off2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_off2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off2_6_1_lemma
theorem DtrLemma61 (a b c : ℝ) : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 2 * ((a + b + c) ^ 2 - 3 * (a * b + b * c + c * a)) := by
  ring
example (a b c : ℝ) : ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 2 * ((a + b + c) ^ 2 - 3 * (a * b + b * c + c * a))) := @DtrLemma61 a b c
#print axioms DtrLemma61
end S2Run_F0996_off2_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off2_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_off2_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off2_6_1_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma41 (a b c : ℝ) : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 2 * ((a + b + c) ^ 2 - 3 * (a * b + b * c + c * a)) := by
  ring
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  have h : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    apply max_le
    · apply max_le
      · nlinarith [h1]
      · nlinarith [h2]
    · nlinarith [h3]
  nlinarith [h, (@DtrLemma41 a b c)]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_off2_6_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off2_6_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_off2_6_1_full.DtrLemma23".toName,"S2Run_F0996_off2_6_1_full.DtrLemma41".toName]
  logInfo ("S2PASS/F0996_off2_6_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off2_6_2_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma62 (a b c : ℝ) : max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  apply max_le
  · apply max_le <;> linarith [(@DtrLemma23 a b c) a b c, (@DtrLemma23 a b c) b c a]
  · linarith [(@DtrLemma23 a b c) c a b]
example (a b c : ℝ) : (max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma62 a b c
#print axioms DtrLemma62
end S2Run_F0996_off2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_off2_6_2_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_off2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off2_6_2_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h₁ := (@DtrLemma23 a b c) a b c
  have h₂ := (@DtrLemma23 a b c) b c a
  have h₃ := (@DtrLemma23 a b c) c a b
  have hm : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    apply max_le
    · apply max_le <;> linarith
    · linarith
  nlinarith [sq_nonneg (a + b + c)]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_off2_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off2_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_off2_6_2_full.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_off2_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on2_4_4_full
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have hp (x y z : ℝ) : |x - y| ≤ 1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by
    have h1 : |x - y| ≤ 1 + (x - y) ^ 2 / 4 := by
      have hs := sq_nonneg (|x - y| - 2)
      nlinarith [sq_abs (x - y)]
    have h2 : (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 ≥ 3 / 2 * (x - y) ^ 2 := by
      nlinarith [sq_nonneg (x + y - 2 * z)]
    nlinarith
  have hm : max (max |a - b| |b - c|) |c - a| ≤
      1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6 := by
    apply max_le
    · apply max_le
      · exact hp a b c
      · calc
          |b - c| ≤ 1 + ((b - a) ^ 2 + (c - a) ^ 2 + (b - c) ^ 2) / 6 := hp b c a
          _ = 1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6 := by ring
    · calc
        |c - a| ≤ 1 + ((c - b) ^ 2 + (a - b) ^ 2 + (c - a) ^ 2) / 6 := hp c a b
        _ = 1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6 := by ring
  nlinarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_on2_4_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on2_4_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_on2_4_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on2_5_1_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma51 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  have h2' : |b - c| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    nlinarith [h2]
  have h3' : |c - a| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    nlinarith [h3]
  exact max_le (max_le h1 h2') h3'
example (a b c : ℝ) : (∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma51 a b c
#print axioms DtrLemma51
end S2Run_F0996_on2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on2_5_1_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_on2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on2_5_1_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  have h2' : |b - c| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    nlinarith [h2]
  have h3' : |c - a| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    nlinarith [h3]
  have h : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 :=
    max_le (max_le h1 h2') h3'
  nlinarith [h]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_on2_5_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on2_5_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on2_5_1_full.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_on2_5_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on2_5_2_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma52 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  apply max_le
  · apply max_le
    · calc
        |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := (@DtrLemma23 a b c) a b c
        _ = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := rfl
    · calc
        |b - c| ≤ 1 + ((b - c) ^ 2 + (c - a) ^ 2 + (a - b) ^ 2) / 6 := (@DtrLemma23 a b c) b c a
        _ = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by ring
  · calc
      |c - a| ≤ 1 + ((c - a) ^ 2 + (a - b) ^ 2 + (b - c) ^ 2) / 6 := (@DtrLemma23 a b c) c a b
      _ = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by ring
example (a b c : ℝ) : (∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma52 a b c
#print axioms DtrLemma52
end S2Run_F0996_on2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on2_5_2_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_on2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on2_5_2_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h : max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    apply max_le
    · apply max_le
      · exact (@DtrLemma23 a b c) a b c
      · calc
          |b - c| ≤ 1 + ((b - c) ^ 2 + (c - a) ^ 2 + (a - b) ^ 2) / 6 := (@DtrLemma23 a b c) b c a
          _ = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by ring
    · calc
        |c - a| ≤ 1 + ((c - a) ^ 2 + (a - b) ^ 2 + (b - c) ^ 2) / 6 := (@DtrLemma23 a b c) c a b
        _ = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by ring
  nlinarith [h]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_on2_5_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on2_5_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on2_5_2_full.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_on2_5_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on2_5_3_lemma
theorem DtrLemma53 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  apply max_le
  · apply max_le
    · nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
    · nlinarith [sq_abs (b - c), sq_nonneg (|b - c| - 2), sq_nonneg (2 * (c - a) + (b - c))]
  · nlinarith [sq_abs (c - a), sq_nonneg (|c - a| - 2), sq_nonneg (2 * (a - b) + (c - a))]
example (a b c : ℝ) : (∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma53 a b c
#print axioms DtrLemma53
end S2Run_F0996_on2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_on2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on2_5_4_lemma
theorem DtrLemma54 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6 := by
  intro a b c
  have h1 : |a - b| ≤ 1 + (a - b) ^ 2 / 4 := by
    have hs := sq_nonneg (|a - b| - 2)
    nlinarith [sq_abs (a - b)]
  have h2 : (a - b) ^ 2 + (b - c) ^ 2 + (a - c) ^ 2 ≥ 3 / 2 * (a - b) ^ 2 := by
    nlinarith [sq_nonneg (a + b - 2 * c)]
  nlinarith
example (a b c : ℝ) : (∀ a b c : ℝ, |a - b| ≤ 1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6) := @DtrLemma54 a b c
#print axioms DtrLemma54
end S2Run_F0996_on2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_on2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on2_5_4_full
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have hp (x y z : ℝ) : |x - y| ≤ 1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by
    have h1 : |x - y| ≤ 1 + (x - y) ^ 2 / 4 := by
      have hs := sq_nonneg (|x - y| - 2)
      nlinarith [sq_abs (x - y)]
    have h2 : (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 ≥ 3 / 2 * (x - y) ^ 2 := by
      nlinarith [sq_nonneg (x + y - 2 * z)]
    nlinarith
  have hm : max (max |a - b| |b - c|) |c - a| ≤
      1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6 := by
    apply max_le
    · apply max_le
      · exact hp a b c
      · calc
          |b - c| ≤ 1 + ((b - a) ^ 2 + (c - a) ^ 2 + (b - c) ^ 2) / 6 := hp b c a
          _ = 1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6 := by ring
    · calc
        |c - a| ≤ 1 + ((c - b) ^ 2 + (a - b) ^ 2 + (c - a) ^ 2) / 6 := hp c a b
        _ = 1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6 := by ring
  nlinarith [sq_nonneg (a + b + c)]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_on2_5_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on2_5_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_on2_5_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on2_6_1_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  have h2' : |b - c| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    nlinarith [h2]
  have h3' : |c - a| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    nlinarith [h3]
  have h : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 :=
    max_le (max_le h1 h2') h3'
  nlinarith [h]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_on2_6_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on2_6_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on2_6_1_full.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_on2_6_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on2_6_2_lemma
theorem DtrLemma62 (a b c : ℝ) : ∀ a b c : ℝ, a * b + b * c + c * a + 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 = 1 + (1 / 3) * (a + b + c) ^ 2 := by
  intro a b c
  ring
example (a b c : ℝ) : (∀ a b c : ℝ, a * b + b * c + c * a + 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 = 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrLemma62 a b c
#print axioms DtrLemma62
end S2Run_F0996_on2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_on2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on2_6_2_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma51 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  have h2' : |b - c| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    nlinarith [h2]
  have h3' : |c - a| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    nlinarith [h3]
  exact max_le (max_le h1 h2') h3'
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h : max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := (@DtrLemma51 a b c) a b c
  nlinarith [h]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_on2_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on2_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on2_6_2_full.DtrLemma23".toName,"S2Run_F0996_on2_6_2_full.DtrLemma51".toName]
  logInfo ("S2PASS/F0996_on2_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on2_6_3_full
theorem DtrLemma53 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  apply max_le
  · apply max_le
    · nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
    · nlinarith [sq_abs (b - c), sq_nonneg (|b - c| - 2), sq_nonneg (2 * (c - a) + (b - c))]
  · nlinarith [sq_abs (c - a), sq_nonneg (|c - a| - 2), sq_nonneg (2 * (a - b) + (c - a))]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have hm := (@DtrLemma53 a b c) a b c
  have he : 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) =
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    ring
  linarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_on2_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on2_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on2_6_3_full.DtrLemma53".toName]
  logInfo ("S2PASS/F0996_on2_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on2_6_4_lemma
theorem DtrLemma64 (a b c : ℝ) : ∀ a b c : ℝ, a * b + b * c + c * a + 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  intro a b c
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
example (a b c : ℝ) : (∀ a b c : ℝ, a * b + b * c + c * a + 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrLemma64 a b c
#print axioms DtrLemma64
end S2Run_F0996_on2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_on2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on2_6_4_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma51 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  have h2' : |b - c| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    nlinarith [h2]
  have h3' : |c - a| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    nlinarith [h3]
  exact max_le (max_le h1 h2') h3'
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have hm := (@DtrLemma51 a b c) a b c
  nlinarith [hm]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_on2_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on2_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on2_6_4_full.DtrLemma23".toName,"S2Run_F0996_on2_6_4_full.DtrLemma51".toName]
  logInfo ("S2PASS/F0996_on2_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on3_4_1_lemma
theorem DtrLemma41 (a b c : ℝ) : ∀ a b c : ℝ, a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 = (a + b + c) ^ 2 / 3 := by
  intro a b c
  ring
example (a b c : ℝ) : (∀ a b c : ℝ, a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 = (a + b + c) ^ 2 / 3) := @DtrLemma41 a b c
#print axioms DtrLemma41
end S2Run_F0996_on3_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on3_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_on3_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on3_4_3_lemma
theorem DtrLemma43 (a b c : ℝ) : 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  ring
example (a b c : ℝ) : (1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma43 a b c
#print axioms DtrLemma43
end S2Run_F0996_on3_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on3_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_on3_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on3_5_1_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma51 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  apply max_le
  · apply max_le
    · calc
        |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := (@DtrLemma23 a b c) a b c
        _ = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := rfl
    · calc
        |b - c| ≤ 1 + ((b - c) ^ 2 + (c - a) ^ 2 + (a - b) ^ 2) / 6 := (@DtrLemma23 a b c) b c a
        _ = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by ring
  · calc
      |c - a| ≤ 1 + ((c - a) ^ 2 + (a - b) ^ 2 + (b - c) ^ 2) / 6 := (@DtrLemma23 a b c) c a b
      _ = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by ring
example (a b c : ℝ) : (∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma51 a b c
#print axioms DtrLemma51
end S2Run_F0996_on3_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on3_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on3_5_1_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_on3_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on3_6_1_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma51 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  apply max_le
  · apply max_le
    · calc
        |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := (@DtrLemma23 a b c) a b c
        _ = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := rfl
    · calc
        |b - c| ≤ 1 + ((b - c) ^ 2 + (c - a) ^ 2 + (a - b) ^ 2) / 6 := (@DtrLemma23 a b c) b c a
        _ = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by ring
  · calc
      |c - a| ≤ 1 + ((c - a) ^ 2 + (a - b) ^ 2 + (b - c) ^ 2) / 6 := (@DtrLemma23 a b c) c a b
      _ = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by ring
theorem DtrLemma41 (a b c : ℝ) : ∀ a b c : ℝ, a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 = (a + b + c) ^ 2 / 3 := by
  intro a b c
  ring
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h := (@DtrLemma51 a b c) a b c
  calc
    a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|)
        ≤ a * b + b * c + c * a +
          (1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) :=
      add_le_add_right h _
    _ = 1 + (1 / 3) * (a + b + c) ^ 2 := by
      have h' := (@DtrLemma41 a b c) a b c
      linarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_on3_6_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on3_6_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on3_6_1_full.DtrLemma23".toName,"S2Run_F0996_on3_6_1_full.DtrLemma51".toName,"S2Run_F0996_on3_6_1_full.DtrLemma41".toName]
  logInfo ("S2PASS/F0996_on3_6_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on3_6_3_lemma
theorem DtrLemma63 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  have h (x y z : ℝ) : |x - y| ≤ 1 + ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 6 := by
    nlinarith [sq_abs (x - y), sq_nonneg (|x - y| - 2), sq_nonneg (2 * (y - z) + (x - y))]
  apply max_le
  · apply max_le
    · linarith [h a b c]
    · linarith [h b c a]
  · linarith [h c a b]
example (a b c : ℝ) : (∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma63 a b c
#print axioms DtrLemma63
end S2Run_F0996_on3_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on3_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_on3_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on1_4_3_lemma
theorem DtrLemma43 (a b c : ℝ) : ∀ a b c : ℝ, 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  ring
example (a b c : ℝ) : (∀ a b c : ℝ, 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma43 a b c
#print axioms DtrLemma43
end S2Run_F0996_on1_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on1_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_on1_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on1_5_1_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma43 (a b c : ℝ) : ∀ a b c : ℝ, 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  ring
theorem DtrLemma51 (a b c : ℝ) : ∀ a b c : ℝ, a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  intro a b c
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  have e2 : (b - c) ^ 2 + (c - a) ^ 2 + (a - b) ^ 2 = (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by ring
  have e3 : (c - a) ^ 2 + (a - b) ^ 2 + (b - c) ^ 2 = (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by ring
  rw [e2] at h2
  rw [e3] at h3
  have hm : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 :=
    max_le (max_le h1 h2) h3
  have hid := (@DtrLemma43 a b c) a b c
  nlinarith [hm, hid]
example (a b c : ℝ) : (∀ a b c : ℝ, a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrLemma51 a b c
#print axioms DtrLemma51
end S2Run_F0996_on1_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on1_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on1_5_1_lemma.DtrLemma23".toName,"S2Run_F0996_on1_5_1_lemma.DtrLemma43".toName]
  logInfo ("S2PASS/F0996_on1_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on1_5_1_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma43 (a b c : ℝ) : ∀ a b c : ℝ, 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  ring
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  have e2 : (b - c) ^ 2 + (c - a) ^ 2 + (a - b) ^ 2 = (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by ring
  have e3 : (c - a) ^ 2 + (a - b) ^ 2 + (b - c) ^ 2 = (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by ring
  rw [e2] at h2
  rw [e3] at h3
  have hm : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 :=
    max_le (max_le h1 h2) h3
  have hid := (@DtrLemma43 a b c) a b c
  nlinarith [hm, hid]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_on1_5_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on1_5_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on1_5_1_full.DtrLemma23".toName,"S2Run_F0996_on1_5_1_full.DtrLemma43".toName]
  logInfo ("S2PASS/F0996_on1_5_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on1_5_2_lemma
theorem DtrLemma43 (a b c : ℝ) : ∀ a b c : ℝ, 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  ring
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma52 (a b c : ℝ) : max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) := by
  have h := (@DtrLemma43 a b c) a b c
  apply max_le
  · apply max_le
    · linarith [(@DtrLemma23 a b c) a b c]
    · linarith [(@DtrLemma23 a b c) b c a]
  · linarith [(@DtrLemma23 a b c) c a b]
example (a b c : ℝ) : (max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a)) := @DtrLemma52 a b c
#print axioms DtrLemma52
end S2Run_F0996_on1_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on1_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on1_5_2_lemma.DtrLemma43".toName,"S2Run_F0996_on1_5_2_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_on1_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on1_5_2_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma43 (a b c : ℝ) : ∀ a b c : ℝ, 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  ring
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have hm : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) := by
    apply max_le
    · apply max_le
      · linarith [(@DtrLemma23 a b c) a b c, (@DtrLemma43 a b c) a b c]
      · linarith [(@DtrLemma23 a b c) b c a, (@DtrLemma43 a b c) a b c]
    · linarith [(@DtrLemma23 a b c) c a b, (@DtrLemma43 a b c) a b c]
  linarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_on1_5_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on1_5_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on1_5_2_full.DtrLemma23".toName,"S2Run_F0996_on1_5_2_full.DtrLemma43".toName]
  logInfo ("S2PASS/F0996_on1_5_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on1_6_1_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma43 (a b c : ℝ) : ∀ a b c : ℝ, 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  ring
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  have e2 : (b - c) ^ 2 + (c - a) ^ 2 + (a - b) ^ 2 = (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by ring
  have e3 : (c - a) ^ 2 + (a - b) ^ 2 + (b - c) ^ 2 = (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by ring
  rw [e2] at h2
  rw [e3] at h3
  have hm : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 :=
    max_le (max_le h1 h2) h3
  have hid := (@DtrLemma43 a b c) a b c
  nlinarith [hm, hid]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_on1_6_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on1_6_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on1_6_1_full.DtrLemma23".toName,"S2Run_F0996_on1_6_1_full.DtrLemma43".toName]
  logInfo ("S2PASS/F0996_on1_6_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on1_6_2_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma43 (a b c : ℝ) : ∀ a b c : ℝ, 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  ring
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have hm : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) := by
    apply max_le
    · apply max_le
      · linarith [(@DtrLemma23 a b c) a b c, (@DtrLemma43 a b c) a b c]
      · linarith [(@DtrLemma23 a b c) b c a, (@DtrLemma43 a b c) a b c]
    · linarith [(@DtrLemma23 a b c) c a b, (@DtrLemma43 a b c) a b c]
  linarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_on1_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on1_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on1_6_2_full.DtrLemma23".toName,"S2Run_F0996_on1_6_2_full.DtrLemma43".toName]
  logInfo ("S2PASS/F0996_on1_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off0_5_2_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma52 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) := by
  intro a b c
  have h := (@DtrLemma23 a b c) a b c
  nlinarith
example (a b c : ℝ) : (∀ a b c : ℝ, |a - b| ≤ 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a)) := @DtrLemma52 a b c
#print axioms DtrLemma52
end S2Run_F0996_off0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_off0_5_2_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_off0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off0_5_2_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have hd (x y z : ℝ) : |x - y| ≤ 1 + (1 / 3) * (x + y + z) ^ 2 - (x * y + y * z + z * x) := by
    have h := (@DtrLemma23 a b c) x y z
    nlinarith
  have hab := hd a b c
  have hbc := hd b c a
  have hca := hd c a b
  have hm : max (max |a - b| |b - c|) |c - a| ≤
      1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) := by
    apply max_le
    · apply max_le <;> nlinarith
    · nlinarith
  linarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_off0_5_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off0_5_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_off0_5_2_full.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_off0_5_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off0_5_4_lemma
theorem DtrLemma54 (a b c : ℝ) : ∀ a b c : ℝ, max (max |a - b| |b - c|) |c - a| ≤ 1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6 := by
  intro a b c
  have hp (x y z : ℝ) : |x - y| ≤ 1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by
    have h1 : |x - y| ≤ 1 + (x - y) ^ 2 / 4 := by
      have hs := sq_nonneg (|x - y| - 2)
      nlinarith [sq_abs (x - y)]
    have h2 : (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 ≥ 3 / 2 * (x - y) ^ 2 := by
      nlinarith [sq_nonneg (x + y - 2 * z)]
    nlinarith
  apply max_le
  · apply max_le
    · exact hp a b c
    · have h := hp b c a
      nlinarith
  · rw [abs_sub_comm c a]
    have h := hp a c b
    nlinarith
example (a b c : ℝ) : (∀ a b c : ℝ, max (max |a - b| |b - c|) |c - a| ≤ 1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6) := @DtrLemma54 a b c
#print axioms DtrLemma54
end S2Run_F0996_off0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_off0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off0_5_4_full
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have hp (x y z : ℝ) : |x - y| ≤ 1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by
    have h1 : |x - y| ≤ 1 + (x - y) ^ 2 / 4 := by
      have hs := sq_nonneg (|x - y| - 2)
      nlinarith [sq_abs (x - y)]
    have h2 : (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 ≥ 3 / 2 * (x - y) ^ 2 := by
      nlinarith [sq_nonneg (x + y - 2 * z)]
    nlinarith
  have hm : max (max |a - b| |b - c|) |c - a| ≤
      1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6 := by
    apply max_le
    · apply max_le
      · exact hp a b c
      · have h := hp b c a
        nlinarith
    · rw [abs_sub_comm c a]
      have h := hp a c b
      nlinarith
  nlinarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_off0_5_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off0_5_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_off0_5_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off0_6_2_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma62 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) := by
  intro a b c
  have h := (@DtrLemma23 a b c) a b c
  nlinarith
example (a b c : ℝ) : (∀ a b c : ℝ, |a - b| ≤ 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a)) := @DtrLemma62 a b c
#print axioms DtrLemma62
end S2Run_F0996_off0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_off0_6_2_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_off0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off0_6_2_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have hd (x y z : ℝ) : |x - y| ≤ 1 + (1 / 3) * (x + y + z) ^ 2 - (x * y + y * z + z * x) := by
    have h := (@DtrLemma23 a b c) x y z
    nlinarith
  have hab := hd a b c
  have hbc := hd b c a
  have hca := hd c a b
  have hm : max (max |a - b| |b - c|) |c - a| ≤
      1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) := by
    apply max_le
    · apply max_le <;> nlinarith
    · nlinarith
  linarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_off0_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off0_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_off0_6_2_full.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_off0_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off0_6_3_lemma
theorem DtrLemma63 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  have h (x y z : ℝ) : |x - y| ≤ 1 + ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 6 := by
    nlinarith [sq_abs (x - y), sq_nonneg (|x - y| - 2), sq_nonneg (2 * (y - z) + (x - y))]
  apply max_le
  · apply max_le
    · exact h a b c
    · have h' := h b c a
      ring_nf at h' ⊢
      exact h'
  · have h' := h c a b
    ring_nf at h' ⊢
    exact h'
example (a b c : ℝ) : (∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma63 a b c
#print axioms DtrLemma63
end S2Run_F0996_off0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_off0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off0_6_3_full
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h (x y z : ℝ) : |x - y| ≤ 1 + ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 6 := by
    nlinarith [sq_abs (x - y), sq_nonneg (|x - y| - 2), sq_nonneg (2 * (y - z) + (x - y))]
  have hb : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    apply max_le
    · apply max_le
      · exact h a b c
      · have h' := h b c a
        ring_nf at h' ⊢
        exact h'
    · have h' := h c a b
      ring_nf at h' ⊢
      exact h'
  have he : 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) =
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    ring
  rw [← le_sub_iff_add_le]
  linarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_off0_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off0_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_off0_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off0_6_4_lemma
theorem DtrLemma64 (a b c : ℝ) : ∀ a b c : ℝ, a * b + b * c + c * a + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6 ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  intro a b c
  nlinarith [sq_nonneg (a + b + c - 3)]
example (a b c : ℝ) : (∀ a b c : ℝ, a * b + b * c + c * a + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6 ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrLemma64 a b c
#print axioms DtrLemma64
end S2Run_F0996_off0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_off0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_off0_6_4_full
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have hp (x y z : ℝ) : |x - y| ≤ 1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by
    have h1 : |x - y| ≤ 1 + (x - y) ^ 2 / 4 := by
      have hs := sq_nonneg (|x - y| - 2)
      nlinarith [sq_abs (x - y)]
    have h2 : (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 ≥ 3 / 2 * (x - y) ^ 2 := by
      nlinarith [sq_nonneg (x + y - 2 * z)]
    nlinarith
  have hm : max (max |a - b| |b - c|) |c - a| ≤
      1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6 := by
    apply max_le
    · apply max_le
      · exact hp a b c
      · have h := hp b c a
        nlinarith
    · rw [abs_sub_comm c a]
      have h := hp a c b
      nlinarith
  nlinarith [sq_nonneg (a + b + c - 3)]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_off0_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_off0_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_off0_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on4_4_1_lemma
theorem DtrLemma41 (a b c : ℝ) : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 2 * ((a + b + c) ^ 2 - 3 * (a * b + b * c + c * a)) := by
  ring
example (a b c : ℝ) : ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 2 * ((a + b + c) ^ 2 - 3 * (a * b + b * c + c * a))) := @DtrLemma41 a b c
#print axioms DtrLemma41
end S2Run_F0996_on4_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on4_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_on4_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on4_4_2_lemma
theorem DtrLemma42 (a b c : ℝ) : ∀ a b c : ℝ, (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) = ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  ring
example (a b c : ℝ) : (∀ a b c : ℝ, (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) = ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma42 a b c
#print axioms DtrLemma42
end S2Run_F0996_on4_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on4_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_on4_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on4_4_2_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    apply max_le
    · apply max_le <;> linarith [(@DtrLemma23 a b c) a b c, (@DtrLemma23 a b c) b c a]
    · linarith [(@DtrLemma23 a b c) c a b]
  have he : (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) =
      ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    ring
  linarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_on4_4_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on4_4_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on4_4_2_full.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_on4_4_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on4_4_4_lemma
theorem DtrLemma44 (a b c : ℝ) : a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 = (1 / 3) * (a + b + c) ^ 2 := by
  ring
example (a b c : ℝ) : (a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 = (1 / 3) * (a + b + c) ^ 2) := @DtrLemma44 a b c
#print axioms DtrLemma44
end S2Run_F0996_on4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_on4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on4_5_1_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h1 : |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := (@DtrLemma23 a b c) a b c
  have h2 : |b - c| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma23 a b c) b c a
    nlinarith [h]
  have h3 : |c - a| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma23 a b c) c a b
    nlinarith [h]
  have hm : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 :=
    max_le (max_le h1 h2) h3
  nlinarith [hm]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_on4_5_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on4_5_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on4_5_1_full.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_on4_5_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on4_5_2_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma52 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  apply max_le
  · apply max_le <;> linarith [(@DtrLemma23 a b c) a b c, (@DtrLemma23 a b c) b c a]
  · linarith [(@DtrLemma23 a b c) c a b]
example (a b c : ℝ) : (∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma52 a b c
#print axioms DtrLemma52
end S2Run_F0996_on4_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on4_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on4_5_2_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_on4_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on4_5_2_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    apply max_le
    · apply max_le <;> linarith [(@DtrLemma23 a b c) a b c, (@DtrLemma23 a b c) b c a]
    · linarith [(@DtrLemma23 a b c) c a b]
  have he : (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) =
      ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    ring
  linarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_on4_5_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on4_5_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on4_5_2_full.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_on4_5_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on4_6_1_lemma
theorem DtrLemma41 (a b c : ℝ) : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 2 * ((a + b + c) ^ 2 - 3 * (a * b + b * c + c * a)) := by
  ring
theorem DtrLemma61 (a b c : ℝ) : a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 = (1 / 3) * (a + b + c) ^ 2 := by
  have h := (@DtrLemma41 a b c)
  nlinarith [h]
example (a b c : ℝ) : (a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 = (1 / 3) * (a + b + c) ^ 2) := @DtrLemma61 a b c
#print axioms DtrLemma61
end S2Run_F0996_on4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on4_6_1_lemma.DtrLemma41".toName]
  logInfo ("S2PASS/F0996_on4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on4_6_1_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma44 (a b c : ℝ) : a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 = (1 / 3) * (a + b + c) ^ 2 := by
  ring
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h1 : |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := (@DtrLemma23 a b c) a b c
  have h2 : |b - c| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma23 a b c) b c a
    nlinarith [h]
  have h3 : |c - a| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma23 a b c) c a b
    nlinarith [h]
  have hm : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 :=
    max_le (max_le h1 h2) h3
  have hid := (@DtrLemma44 a b c)
  nlinarith [hm, hid]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_on4_6_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on4_6_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on4_6_1_full.DtrLemma23".toName,"S2Run_F0996_on4_6_1_full.DtrLemma44".toName]
  logInfo ("S2PASS/F0996_on4_6_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on4_6_2_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma62 (a b c : ℝ) : max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  apply max_le
  · apply max_le <;> linarith [(@DtrLemma23 a b c) a b c, (@DtrLemma23 a b c) b c a]
  · linarith [(@DtrLemma23 a b c) c a b]
example (a b c : ℝ) : (max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma62 a b c
#print axioms DtrLemma62
end S2Run_F0996_on4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on4_6_2_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_on4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on4_6_2_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    apply max_le
    · apply max_le <;> linarith [(@DtrLemma23 a b c) a b c, (@DtrLemma23 a b c) b c a]
    · linarith [(@DtrLemma23 a b c) c a b]
  have he : (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) =
      ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    ring
  linarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_on4_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on4_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on4_6_2_full.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_on4_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on4_6_3_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    apply max_le
    · apply max_le
      · have h := (@DtrLemma23 a b c) a b c
        linarith
      · have h := (@DtrLemma23 a b c) b c a
        linarith
    · have h := (@DtrLemma23 a b c) c a b
      linarith
  have heq : 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 =
      1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) := by
    ring
  linarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_on4_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on4_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on4_6_3_full.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_on4_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on4_6_4_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma64 (a b c : ℝ) : max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  apply max_le
  · apply max_le
    · nlinarith [h1]
    · nlinarith [h2]
  · nlinarith [h3]
example (a b c : ℝ) : (max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma64 a b c
#print axioms DtrLemma64
end S2Run_F0996_on4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on4_6_4_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_on4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_on4_6_4_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma44 (a b c : ℝ) : a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 = (1 / 3) * (a + b + c) ^ 2 := by
  ring
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  have hm : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    apply max_le
    · apply max_le
      · nlinarith [h1]
      · nlinarith [h2]
    · nlinarith [h3]
  linarith [hm, (@DtrLemma44 a b c)]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_on4_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_on4_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_on4_6_4_full.DtrLemma23".toName,"S2Run_F0996_on4_6_4_full.DtrLemma44".toName]
  logInfo ("S2PASS/F0996_on4_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron4_4_2_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma24 (a b c : ℝ) : ∀ x y z : ℝ, |x - y| ≤ 1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by
  intro x y z
  have h1 : |x - y| ≤ 1 + (x - y) ^ 2 / 4 := by
    have hs := sq_nonneg (|x - y| - 2)
    nlinarith [sq_abs (x - y)]
  have h2 : (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 ≥ 3 / 2 * (x - y) ^ 2 := by
    nlinarith [sq_nonneg (x + y - 2 * z)]
  nlinarith
theorem DtrLemma42 (a b c : ℝ) : max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  have h₁ : |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := (@DtrLemma23 a b c) a b c
  have h₂ : |b - c| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma24 a b c) b c a
    convert h using 1 <;> ring
  have h₃ : |c - a| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma24 a b c) c a b
    convert h using 1 <;> ring
  exact max_le (max_le h₁ h₂) h₃
example (a b c : ℝ) : (max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma42 a b c
#print axioms DtrLemma42
end S2Run_F0996_ron4_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron4_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron4_4_2_lemma.DtrLemma23".toName,"S2Run_F0996_ron4_4_2_lemma.DtrLemma24".toName]
  logInfo ("S2PASS/F0996_ron4_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron4_4_2_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma24 (a b c : ℝ) : ∀ x y z : ℝ, |x - y| ≤ 1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by
  intro x y z
  have h1 : |x - y| ≤ 1 + (x - y) ^ 2 / 4 := by
    have hs := sq_nonneg (|x - y| - 2)
    nlinarith [sq_abs (x - y)]
  have h2 : (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 ≥ 3 / 2 * (x - y) ^ 2 := by
    nlinarith [sq_nonneg (x + y - 2 * z)]
  nlinarith
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h₁ : |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := (@DtrLemma23 a b c) a b c
  have h₂ : |b - c| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma24 a b c) b c a
    convert h using 1 <;> ring
  have h₃ : |c - a| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma24 a b c) c a b
    convert h using 1 <;> ring
  have hm : max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 :=
    max_le (max_le h₁ h₂) h₃
  nlinarith [hm]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_ron4_4_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron4_4_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron4_4_2_full.DtrLemma23".toName,"S2Run_F0996_ron4_4_2_full.DtrLemma24".toName]
  logInfo ("S2PASS/F0996_ron4_4_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron4_5_2_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma24 (a b c : ℝ) : ∀ x y z : ℝ, |x - y| ≤ 1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by
  intro x y z
  have h1 : |x - y| ≤ 1 + (x - y) ^ 2 / 4 := by
    have hs := sq_nonneg (|x - y| - 2)
    nlinarith [sq_abs (x - y)]
  have h2 : (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 ≥ 3 / 2 * (x - y) ^ 2 := by
    nlinarith [sq_nonneg (x + y - 2 * z)]
  nlinarith
theorem DtrLemma52 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  have h₁ : |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := (@DtrLemma23 a b c) a b c
  have h₂ : |b - c| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma24 a b c) b c a
    convert h using 1 <;> ring
  have h₃ : |c - a| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma24 a b c) c a b
    convert h using 1 <;> ring
  exact max_le (max_le h₁ h₂) h₃
example (a b c : ℝ) : (∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma52 a b c
#print axioms DtrLemma52
end S2Run_F0996_ron4_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron4_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron4_5_2_lemma.DtrLemma23".toName,"S2Run_F0996_ron4_5_2_lemma.DtrLemma24".toName]
  logInfo ("S2PASS/F0996_ron4_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron4_5_2_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma24 (a b c : ℝ) : ∀ x y z : ℝ, |x - y| ≤ 1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by
  intro x y z
  have h1 : |x - y| ≤ 1 + (x - y) ^ 2 / 4 := by
    have hs := sq_nonneg (|x - y| - 2)
    nlinarith [sq_abs (x - y)]
  have h2 : (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 ≥ 3 / 2 * (x - y) ^ 2 := by
    nlinarith [sq_nonneg (x + y - 2 * z)]
  nlinarith
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h₁ : |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := (@DtrLemma23 a b c) a b c
  have h₂ : |b - c| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma24 a b c) b c a
    convert h using 1 <;> ring
  have h₃ : |c - a| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma24 a b c) c a b
    convert h using 1 <;> ring
  have hm : max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 :=
    max_le (max_le h₁ h₂) h₃
  nlinarith [hm]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_ron4_5_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron4_5_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron4_5_2_full.DtrLemma23".toName,"S2Run_F0996_ron4_5_2_full.DtrLemma24".toName]
  logInfo ("S2PASS/F0996_ron4_5_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron4_6_1_lemma
theorem DtrLemma61 (a b c : ℝ) : a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 = (1 / 3) * (a + b + c) ^ 2 := by
  ring
example (a b c : ℝ) : (a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 = (1 / 3) * (a + b + c) ^ 2) := @DtrLemma61 a b c
#print axioms DtrLemma61
end S2Run_F0996_ron4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_ron4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron4_6_1_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma24 (a b c : ℝ) : ∀ x y z : ℝ, |x - y| ≤ 1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by
  intro x y z
  have h1 : |x - y| ≤ 1 + (x - y) ^ 2 / 4 := by
    have hs := sq_nonneg (|x - y| - 2)
    nlinarith [sq_abs (x - y)]
  have h2 : (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 ≥ 3 / 2 * (x - y) ^ 2 := by
    nlinarith [sq_nonneg (x + y - 2 * z)]
  nlinarith
theorem DtrLemma52 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  have h₁ : |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := (@DtrLemma23 a b c) a b c
  have h₂ : |b - c| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma24 a b c) b c a
    convert h using 1 <;> ring
  have h₃ : |c - a| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma24 a b c) c a b
    convert h using 1 <;> ring
  exact max_le (max_le h₁ h₂) h₃
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := (@DtrLemma52 a b c) a b c
  have hid : a * b + b * c + c * a +
      ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 =
      (1 / 3) * (a + b + c) ^ 2 := by ring
  nlinarith [h, hid]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_ron4_6_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron4_6_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron4_6_1_full.DtrLemma23".toName,"S2Run_F0996_ron4_6_1_full.DtrLemma24".toName,"S2Run_F0996_ron4_6_1_full.DtrLemma52".toName]
  logInfo ("S2PASS/F0996_ron4_6_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron4_6_2_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma24 (a b c : ℝ) : ∀ x y z : ℝ, |x - y| ≤ 1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by
  intro x y z
  have h1 : |x - y| ≤ 1 + (x - y) ^ 2 / 4 := by
    have hs := sq_nonneg (|x - y| - 2)
    nlinarith [sq_abs (x - y)]
  have h2 : (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 ≥ 3 / 2 * (x - y) ^ 2 := by
    nlinarith [sq_nonneg (x + y - 2 * z)]
  nlinarith
theorem DtrLemma52 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  have h₁ : |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := (@DtrLemma23 a b c) a b c
  have h₂ : |b - c| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma24 a b c) b c a
    convert h using 1 <;> ring
  have h₃ : |c - a| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma24 a b c) c a b
    convert h using 1 <;> ring
  exact max_le (max_le h₁ h₂) h₃
theorem DtrLemma62 (a b c : ℝ) : max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  exact (@DtrLemma52 a b c) a b c
example (a b c : ℝ) : (max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma62 a b c
#print axioms DtrLemma62
end S2Run_F0996_ron4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron4_6_2_lemma.DtrLemma23".toName,"S2Run_F0996_ron4_6_2_lemma.DtrLemma24".toName,"S2Run_F0996_ron4_6_2_lemma.DtrLemma52".toName]
  logInfo ("S2PASS/F0996_ron4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron4_6_2_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma24 (a b c : ℝ) : ∀ x y z : ℝ, |x - y| ≤ 1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by
  intro x y z
  have h1 : |x - y| ≤ 1 + (x - y) ^ 2 / 4 := by
    have hs := sq_nonneg (|x - y| - 2)
    nlinarith [sq_abs (x - y)]
  have h2 : (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 ≥ 3 / 2 * (x - y) ^ 2 := by
    nlinarith [sq_nonneg (x + y - 2 * z)]
  nlinarith
theorem DtrLemma52 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  have h₁ : |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := (@DtrLemma23 a b c) a b c
  have h₂ : |b - c| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma24 a b c) b c a
    convert h using 1 <;> ring
  have h₃ : |c - a| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma24 a b c) c a b
    convert h using 1 <;> ring
  exact max_le (max_le h₁ h₂) h₃
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have hm := (@DtrLemma52 a b c) a b c
  nlinarith [hm]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_ron4_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron4_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron4_6_2_full.DtrLemma23".toName,"S2Run_F0996_ron4_6_2_full.DtrLemma24".toName,"S2Run_F0996_ron4_6_2_full.DtrLemma52".toName]
  logInfo ("S2PASS/F0996_ron4_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron4_6_3_lemma
theorem DtrLemma63 (a b c : ℝ) : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 2 * ((a + b + c) ^ 2 - 3 * (a * b + b * c + c * a)) := by
  ring
example (a b c : ℝ) : ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 2 * ((a + b + c) ^ 2 - 3 * (a * b + b * c + c * a))) := @DtrLemma63 a b c
#print axioms DtrLemma63
end S2Run_F0996_ron4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron4_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_ron4_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron4_6_3_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma24 (a b c : ℝ) : ∀ x y z : ℝ, |x - y| ≤ 1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by
  intro x y z
  have h1 : |x - y| ≤ 1 + (x - y) ^ 2 / 4 := by
    have hs := sq_nonneg (|x - y| - 2)
    nlinarith [sq_abs (x - y)]
  have h2 : (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 ≥ 3 / 2 * (x - y) ^ 2 := by
    nlinarith [sq_nonneg (x + y - 2 * z)]
  nlinarith
theorem DtrLemma52 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  have h₁ : |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := (@DtrLemma23 a b c) a b c
  have h₂ : |b - c| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma24 a b c) b c a
    convert h using 1 <;> ring
  have h₃ : |c - a| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma24 a b c) c a b
    convert h using 1 <;> ring
  exact max_le (max_le h₁ h₂) h₃
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h := (@DtrLemma52 a b c) a b c
  have hid : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 2 * ((a + b + c) ^ 2 - 3 * (a * b + b * c + c * a)) := by ring
  rw [hid] at h
  linarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_ron4_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron4_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron4_6_3_full.DtrLemma23".toName,"S2Run_F0996_ron4_6_3_full.DtrLemma24".toName,"S2Run_F0996_ron4_6_3_full.DtrLemma52".toName]
  logInfo ("S2PASS/F0996_ron4_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron4_6_4_lemma
theorem DtrLemma64 (a b c : ℝ) : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2) - 2 * (a * b + b * c + c * a) := by
  ring
example (a b c : ℝ) : ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2) - 2 * (a * b + b * c + c * a)) := @DtrLemma64 a b c
#print axioms DtrLemma64
end S2Run_F0996_ron4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_ron4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron4_6_4_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma24 (a b c : ℝ) : ∀ x y z : ℝ, |x - y| ≤ 1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by
  intro x y z
  have h1 : |x - y| ≤ 1 + (x - y) ^ 2 / 4 := by
    have hs := sq_nonneg (|x - y| - 2)
    nlinarith [sq_abs (x - y)]
  have h2 : (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 ≥ 3 / 2 * (x - y) ^ 2 := by
    nlinarith [sq_nonneg (x + y - 2 * z)]
  nlinarith
theorem DtrLemma52 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  have h₁ : |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := (@DtrLemma23 a b c) a b c
  have h₂ : |b - c| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma24 a b c) b c a
    convert h using 1 <;> ring
  have h₃ : |c - a| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma24 a b c) c a b
    convert h using 1 <;> ring
  exact max_le (max_le h₁ h₂) h₃
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have hm := (@DtrLemma52 a b c) a b c
  nlinarith [sq_abs (a - b), sq_abs (b - c), sq_abs (c - a)]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_ron4_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron4_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron4_6_4_full.DtrLemma23".toName,"S2Run_F0996_ron4_6_4_full.DtrLemma24".toName,"S2Run_F0996_ron4_6_4_full.DtrLemma52".toName]
  logInfo ("S2PASS/F0996_ron4_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron2_4_2_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma42 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  have h₁ := (@DtrLemma23 a b c) a b c
  have h₂ := (@DtrLemma23 a b c) b c a
  have h₃ := (@DtrLemma23 a b c) c a b
  apply max_le
  · apply max_le <;> linarith
  · linarith
example (a b c : ℝ) : (∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma42 a b c
#print axioms DtrLemma42
end S2Run_F0996_ron2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron2_4_2_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_ron2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron2_4_4_lemma
theorem DtrLemma44 (a b c : ℝ) : ∀ a b c : ℝ, max (max |a - b| |b - c|) |c - a| ≤ 1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6 := by
  intro a b c
  have hp (x y z : ℝ) : |x - y| ≤ 1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by
    have h1 : |x - y| ≤ 1 + (x - y) ^ 2 / 4 := by
      have hs := sq_nonneg (|x - y| - 2)
      nlinarith [sq_abs (x - y)]
    have h2 : 3 / 2 * (x - y) ^ 2 ≤ (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 := by
      nlinarith [sq_nonneg (x + y - 2 * z)]
    nlinarith
  apply max_le
  · apply max_le
    · exact hp a b c
    · calc
        |b - c| ≤ 1 + ((b - a) ^ 2 + (c - a) ^ 2 + (b - c) ^ 2) / 6 := hp b c a
        _ = 1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6 := by ring
  · calc
      |c - a| ≤ 1 + ((c - b) ^ 2 + (a - b) ^ 2 + (c - a) ^ 2) / 6 := hp c a b
      _ = 1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6 := by ring
example (a b c : ℝ) : (∀ a b c : ℝ, max (max |a - b| |b - c|) |c - a| ≤ 1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6) := @DtrLemma44 a b c
#print axioms DtrLemma44
end S2Run_F0996_ron2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_ron2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron2_4_4_full
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have hp (x y z : ℝ) : |x - y| ≤ 1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by
    have h1 : |x - y| ≤ 1 + (x - y) ^ 2 / 4 := by
      have hs := sq_nonneg (|x - y| - 2)
      nlinarith [sq_abs (x - y)]
    have h2 : 3 / 2 * (x - y) ^ 2 ≤ (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 := by
      nlinarith [sq_nonneg (x + y - 2 * z)]
    nlinarith
  have hm : max (max |a - b| |b - c|) |c - a| ≤
      1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6 := by
    apply max_le
    · apply max_le
      · exact hp a b c
      · calc
          |b - c| ≤ 1 + ((b - a) ^ 2 + (c - a) ^ 2 + (b - c) ^ 2) / 6 := hp b c a
          _ = 1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6 := by ring
    · calc
        |c - a| ≤ 1 + ((c - b) ^ 2 + (a - b) ^ 2 + (c - a) ^ 2) / 6 := hp c a b
        _ = 1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6 := by ring
  nlinarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_ron2_4_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron2_4_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_ron2_4_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron2_5_1_lemma
theorem DtrLemma51 (a b c : ℝ) : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a) := by
  ring
example (a b c : ℝ) : ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a)) := @DtrLemma51 a b c
#print axioms DtrLemma51
end S2Run_F0996_ron2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_ron2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron2_5_4_lemma
theorem DtrLemma54 (a b c : ℝ) : ∀ a b c : ℝ, a * b + b * c + c * a + 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  intro a b c
  nlinarith
example (a b c : ℝ) : (∀ a b c : ℝ, a * b + b * c + c * a + 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrLemma54 a b c
#print axioms DtrLemma54
end S2Run_F0996_ron2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_ron2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron2_5_4_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma42 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  have h₁ := (@DtrLemma23 a b c) a b c
  have h₂ := (@DtrLemma23 a b c) b c a
  have h₃ := (@DtrLemma23 a b c) c a b
  apply max_le
  · apply max_le <;> linarith
  · linarith
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h := (@DtrLemma42 a b c) a b c
  nlinarith [h]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_ron2_5_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron2_5_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron2_5_4_full.DtrLemma23".toName,"S2Run_F0996_ron2_5_4_full.DtrLemma42".toName]
  logInfo ("S2PASS/F0996_ron2_5_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron2_6_2_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma42 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  have h₁ := (@DtrLemma23 a b c) a b c
  have h₂ := (@DtrLemma23 a b c) b c a
  have h₃ := (@DtrLemma23 a b c) c a b
  apply max_le
  · apply max_le <;> linarith
  · linarith
theorem DtrLemma54 (a b c : ℝ) : ∀ a b c : ℝ, a * b + b * c + c * a + 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  intro a b c
  nlinarith
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have hm := (@DtrLemma42 a b c) a b c
  have h := (@DtrLemma54 a b c) a b c
  linarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_ron2_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron2_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron2_6_2_full.DtrLemma23".toName,"S2Run_F0996_ron2_6_2_full.DtrLemma42".toName,"S2Run_F0996_ron2_6_2_full.DtrLemma54".toName]
  logInfo ("S2PASS/F0996_ron2_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron2_6_3_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma42 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  have h₁ := (@DtrLemma23 a b c) a b c
  have h₂ := (@DtrLemma23 a b c) b c a
  have h₃ := (@DtrLemma23 a b c) c a b
  apply max_le
  · apply max_le <;> linarith
  · linarith
theorem DtrLemma63 (a b c : ℝ) : max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  exact (@DtrLemma42 a b c) a b c
example (a b c : ℝ) : (max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma63 a b c
#print axioms DtrLemma63
end S2Run_F0996_ron2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron2_6_3_lemma.DtrLemma23".toName,"S2Run_F0996_ron2_6_3_lemma.DtrLemma42".toName]
  logInfo ("S2PASS/F0996_ron2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron2_6_3_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma42 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  have h₁ := (@DtrLemma23 a b c) a b c
  have h₂ := (@DtrLemma23 a b c) b c a
  have h₃ := (@DtrLemma23 a b c) c a b
  apply max_le
  · apply max_le <;> linarith
  · linarith
theorem DtrLemma54 (a b c : ℝ) : ∀ a b c : ℝ, a * b + b * c + c * a + 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  intro a b c
  nlinarith
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h := (@DtrLemma42 a b c) a b c
  have hp := (@DtrLemma54 a b c) a b c
  linarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_ron2_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron2_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron2_6_3_full.DtrLemma23".toName,"S2Run_F0996_ron2_6_3_full.DtrLemma42".toName,"S2Run_F0996_ron2_6_3_full.DtrLemma54".toName]
  logInfo ("S2PASS/F0996_ron2_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron2_6_4_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma42 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  have h₁ := (@DtrLemma23 a b c) a b c
  have h₂ := (@DtrLemma23 a b c) b c a
  have h₃ := (@DtrLemma23 a b c) c a b
  apply max_le
  · apply max_le <;> linarith
  · linarith
theorem DtrLemma54 (a b c : ℝ) : ∀ a b c : ℝ, a * b + b * c + c * a + 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  intro a b c
  nlinarith
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h := (@DtrLemma42 a b c) a b c
  have k := (@DtrLemma54 a b c) a b c
  linarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_ron2_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron2_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron2_6_4_full.DtrLemma23".toName,"S2Run_F0996_ron2_6_4_full.DtrLemma42".toName,"S2Run_F0996_ron2_6_4_full.DtrLemma54".toName]
  logInfo ("S2PASS/F0996_ron2_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron1_4_2_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma42 (a b c : ℝ) : ∀ x y z : ℝ, |x - y| ≤ 1 + (1 / 3) * (x + y + z) ^ 2 - (x * y + y * z + z * x) := by
  intro x y z
  nlinarith [(@DtrLemma23 a b c) x y z]
example (a b c : ℝ) : (∀ x y z : ℝ, |x - y| ≤ 1 + (1 / 3) * (x + y + z) ^ 2 - (x * y + y * z + z * x)) := @DtrLemma42 a b c
#print axioms DtrLemma42
end S2Run_F0996_ron1_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron1_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron1_4_2_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_ron1_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron1_4_3_lemma
theorem DtrLemma43 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
example (a b c : ℝ) : (∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma43 a b c
#print axioms DtrLemma43
end S2Run_F0996_ron1_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron1_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_ron1_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron1_6_1_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma42 (a b c : ℝ) : ∀ x y z : ℝ, |x - y| ≤ 1 + (1 / 3) * (x + y + z) ^ 2 - (x * y + y * z + z * x) := by
  intro x y z
  nlinarith [(@DtrLemma23 a b c) x y z]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h₁ := (@DtrLemma42 a b c) a b c
  have h₂ := (@DtrLemma42 a b c) b c a
  have h₃ := (@DtrLemma42 a b c) c a b
  have h₁' : |a - b| ≤ 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) := by
    convert h₁ using 1 <;> ring
  have h₂' : |b - c| ≤ 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) := by
    convert h₂ using 1 <;> ring
  have h₃' : |c - a| ≤ 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) := by
    convert h₃ using 1 <;> ring
  have h := max_le (max_le h₁' h₂') h₃'
  linarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_ron1_6_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron1_6_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron1_6_1_full.DtrLemma23".toName,"S2Run_F0996_ron1_6_1_full.DtrLemma42".toName]
  logInfo ("S2PASS/F0996_ron1_6_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron1_6_2_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma62 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) := by
  intro a b c
  nlinarith [(@DtrLemma23 a b c) a b c]
example (a b c : ℝ) : (∀ a b c : ℝ, |a - b| ≤ 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a)) := @DtrLemma62 a b c
#print axioms DtrLemma62
end S2Run_F0996_ron1_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron1_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron1_6_2_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_ron1_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron1_6_2_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have hd (x y z : ℝ) : |x - y| ≤ 1 + (1 / 3) * (x + y + z) ^ 2 - (x * y + y * z + z * x) := by
    nlinarith [(@DtrLemma23 a b c) x y z]
  have hm : max (max |a - b| |b - c|) |c - a| ≤
      1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) := by
    apply max_le
    · apply max_le
      · exact hd a b c
      · nlinarith [hd b c a]
    · nlinarith [hd c a b]
  linarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_ron1_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron1_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron1_6_2_full.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_ron1_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron1_6_3_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma42 (a b c : ℝ) : ∀ x y z : ℝ, |x - y| ≤ 1 + (1 / 3) * (x + y + z) ^ 2 - (x * y + y * z + z * x) := by
  intro x y z
  nlinarith [(@DtrLemma23 a b c) x y z]
theorem DtrLemma63 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) := by
  exact (@DtrLemma42 a b c)
example (a b c : ℝ) : (∀ a b c : ℝ, |a - b| ≤ 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a)) := @DtrLemma63 a b c
#print axioms DtrLemma63
end S2Run_F0996_ron1_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron1_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron1_6_3_lemma.DtrLemma23".toName,"S2Run_F0996_ron1_6_3_lemma.DtrLemma42".toName]
  logInfo ("S2PASS/F0996_ron1_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_roff4_4_3_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma43 (a b c : ℝ) : ∀ a b c : ℝ, a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  intro a b c
  have h1 : |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma23 a b c) a b c
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have h2 : |b - c| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma23 a b c) b c a
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have h3 : |c - a| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma23 a b c) c a b
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hm : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 :=
    max_le (max_le h1 h2) h3
  nlinarith
example (a b c : ℝ) : (∀ a b c : ℝ, a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrLemma43 a b c
#print axioms DtrLemma43
end S2Run_F0996_roff4_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_roff4_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_roff4_4_3_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_roff4_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_roff4_4_3_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h1 : |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma23 a b c) a b c
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have h2 : |b - c| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma23 a b c) b c a
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have h3 : |c - a| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma23 a b c) c a b
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hm : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 :=
    max_le (max_le h1 h2) h3
  nlinarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_roff4_4_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_roff4_4_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_roff4_4_3_full.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_roff4_4_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_roff4_5_1_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma51 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  have h2' : |b - c| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    convert h2 using 1 <;> ring
  have h3' : |c - a| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    convert h3 using 1 <;> ring
  exact max_le (max_le h1 h2') h3'
example (a b c : ℝ) : (∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma51 a b c
#print axioms DtrLemma51
end S2Run_F0996_roff4_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_roff4_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_roff4_5_1_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_roff4_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_roff4_5_1_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  have h2' : |b - c| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    convert h2 using 1 <;> ring
  have h3' : |c - a| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    convert h3 using 1 <;> ring
  have hm : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 :=
    max_le (max_le h1 h2') h3'
  nlinarith [hm]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_roff4_5_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_roff4_5_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_roff4_5_1_full.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_roff4_5_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_roff4_5_3_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h1 : |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma23 a b c) a b c
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have h2 : |b - c| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma23 a b c) b c a
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have h3 : |c - a| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    have h := (@DtrLemma23 a b c) c a b
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hm : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 :=
    max_le (max_le h1 h2) h3
  nlinarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_roff4_5_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_roff4_5_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_roff4_5_3_full.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_roff4_5_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_roff4_5_4_lemma
theorem DtrLemma24 (a b c : ℝ) : ∀ x y z : ℝ, |x - y| ≤ 1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by
  intro x y z
  have h1 : |x - y| ≤ 1 + (x - y) ^ 2 / 4 := by
    have hs := sq_nonneg (|x - y| - 2)
    nlinarith [sq_abs (x - y)]
  have h2 : (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 ≥ 3 / 2 * (x - y) ^ 2 := by
    nlinarith [sq_nonneg (x + y - 2 * z)]
  nlinarith
theorem DtrLemma54 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  apply max_le
  · apply max_le
    · linarith [(@DtrLemma24 a b c) a b c]
    · linarith [(@DtrLemma24 a b c) b c a]
  · linarith [(@DtrLemma24 a b c) c a b]
example (a b c : ℝ) : (∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma54 a b c
#print axioms DtrLemma54
end S2Run_F0996_roff4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_roff4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_roff4_5_4_lemma.DtrLemma24".toName]
  logInfo ("S2PASS/F0996_roff4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_roff4_6_1_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma51 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  have h2' : |b - c| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    convert h2 using 1 <;> ring
  have h3' : |c - a| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    convert h3 using 1 <;> ring
  exact max_le (max_le h1 h2') h3'
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have hm := (@DtrLemma51 a b c) a b c
  nlinarith [hm]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_roff4_6_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_roff4_6_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_roff4_6_1_full.DtrLemma23".toName,"S2Run_F0996_roff4_6_1_full.DtrLemma51".toName]
  logInfo ("S2PASS/F0996_roff4_6_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_roff4_6_2_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma62 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  apply max_le
  · apply max_le
    · simpa only [add_comm, add_left_comm, add_assoc] using (@DtrLemma23 a b c) a b c
    · simpa only [add_comm, add_left_comm, add_assoc] using (@DtrLemma23 a b c) b c a
  · simpa only [add_comm, add_left_comm, add_assoc] using (@DtrLemma23 a b c) c a b
example (a b c : ℝ) : (∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma62 a b c
#print axioms DtrLemma62
end S2Run_F0996_roff4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_roff4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_roff4_6_2_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_roff4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_roff4_6_2_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    apply max_le
    · apply max_le
      · simpa only [add_comm, add_left_comm, add_assoc] using (@DtrLemma23 a b c) a b c
      · simpa only [add_comm, add_left_comm, add_assoc] using (@DtrLemma23 a b c) b c a
    · simpa only [add_comm, add_left_comm, add_assoc] using (@DtrLemma23 a b c) c a b
  nlinarith [h]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_roff4_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_roff4_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_roff4_6_2_full.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_roff4_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_roff4_6_3_lemma
theorem DtrLemma63 (a b c : ℝ) : (a + b + c) ^ 2 = 3 * (a * b + b * c + c * a) + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by
  ring
example (a b c : ℝ) : ((a + b + c) ^ 2 = 3 * (a * b + b * c + c * a) + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2) := @DtrLemma63 a b c
#print axioms DtrLemma63
end S2Run_F0996_roff4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_roff4_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_roff4_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_roff4_6_4_lemma
theorem DtrLemma64 (a b c : ℝ) : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 2 * (a + b + c) ^ 2 - 6 * (a * b + b * c + c * a) := by
  ring
example (a b c : ℝ) : ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 2 * (a + b + c) ^ 2 - 6 * (a * b + b * c + c * a)) := @DtrLemma64 a b c
#print axioms DtrLemma64
end S2Run_F0996_roff4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_roff4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_roff4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_roff4_6_4_full
theorem DtrLemma24 (a b c : ℝ) : ∀ x y z : ℝ, |x - y| ≤ 1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by
  intro x y z
  have h1 : |x - y| ≤ 1 + (x - y) ^ 2 / 4 := by
    have hs := sq_nonneg (|x - y| - 2)
    nlinarith [sq_abs (x - y)]
  have h2 : (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 ≥ 3 / 2 * (x - y) ^ 2 := by
    nlinarith [sq_nonneg (x + y - 2 * z)]
  nlinarith
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    apply max_le
    · apply max_le
      · linarith [(@DtrLemma24 a b c) a b c]
      · linarith [(@DtrLemma24 a b c) b c a]
    · linarith [(@DtrLemma24 a b c) c a b]
  have hid : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 =
      2 * (a + b + c) ^ 2 - 6 * (a * b + b * c + c * a) := by ring
  rw [hid] at h
  linarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_roff4_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_roff4_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_roff4_6_4_full.DtrLemma24".toName]
  logInfo ("S2PASS/F0996_roff4_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron0_4_3_lemma
theorem DtrLemma43 (a b c : ℝ) : ∀ a b c : ℝ, 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  ring
example (a b c : ℝ) : (∀ a b c : ℝ, 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma43 a b c
#print axioms DtrLemma43
end S2Run_F0996_ron0_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron0_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_ron0_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron0_4_4_lemma
theorem DtrLemma44 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6 := by
  intro a b c
  have h1 : |a - b| ≤ 1 + (a - b) ^ 2 / 4 := by
    have hs := sq_nonneg (|a - b| - 2)
    nlinarith [sq_abs (a - b)]
  have h2 : (a - b) ^ 2 + (b - c) ^ 2 + (a - c) ^ 2 ≥ 3 / 2 * (a - b) ^ 2 := by
    nlinarith [sq_nonneg (a + b - 2 * c)]
  nlinarith
example (a b c : ℝ) : (∀ a b c : ℝ, |a - b| ≤ 1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6) := @DtrLemma44 a b c
#print axioms DtrLemma44
end S2Run_F0996_ron0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_ron0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron0_5_1_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma51 (a b c : ℝ) : ∀ a b c : ℝ, max (max |a - b| |b - c|) |c - a| ≤ 1 + (1 / 6) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by
  intro a b c
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  have h1' : |a - b| ≤ 1 + (1 / 6) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by
    convert h1 using 1 <;> ring
  have h2' : |b - c| ≤ 1 + (1 / 6) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by
    convert h2 using 1 <;> ring
  have h3' : |c - a| ≤ 1 + (1 / 6) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by
    convert h3 using 1 <;> ring
  exact max_le (max_le h1' h2') h3'
example (a b c : ℝ) : (∀ a b c : ℝ, max (max |a - b| |b - c|) |c - a| ≤ 1 + (1 / 6) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2)) := @DtrLemma51 a b c
#print axioms DtrLemma51
end S2Run_F0996_ron0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron0_5_1_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_ron0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron0_5_3_lemma
theorem DtrLemma53 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  apply max_le
  · apply max_le
    · nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
    · nlinarith [sq_abs (b - c), sq_nonneg (|b - c| - 2), sq_nonneg (2 * (c - a) + (b - c))]
  · nlinarith [sq_abs (c - a), sq_nonneg (|c - a| - 2), sq_nonneg (2 * (a - b) + (c - a))]
example (a b c : ℝ) : (∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma53 a b c
#print axioms DtrLemma53
end S2Run_F0996_ron0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_ron0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron0_6_2_lemma
theorem DtrLemma62 (a b c : ℝ) : a * b + b * c + c * a + (1 / 6) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) ≤ (1 / 3) * (a + b + c) ^ 2 := by
  nlinarith
example (a b c : ℝ) : (a * b + b * c + c * a + (1 / 6) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) ≤ (1 / 3) * (a + b + c) ^ 2) := @DtrLemma62 a b c
#print axioms DtrLemma62
end S2Run_F0996_ron0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_ron0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron0_6_2_full
theorem DtrLemma53 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  apply max_le
  · apply max_le
    · nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
    · nlinarith [sq_abs (b - c), sq_nonneg (|b - c| - 2), sq_nonneg (2 * (c - a) + (b - c))]
  · nlinarith [sq_abs (c - a), sq_nonneg (|c - a| - 2), sq_nonneg (2 * (a - b) + (c - a))]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have hm : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    exact (@DtrLemma53 a b c) a b c
  nlinarith [hm]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_ron0_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron0_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron0_6_2_full.DtrLemma53".toName]
  logInfo ("S2PASS/F0996_ron0_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron0_6_3_full
theorem DtrLemma53 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  apply max_le
  · apply max_le
    · nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
    · nlinarith [sq_abs (b - c), sq_nonneg (|b - c| - 2), sq_nonneg (2 * (c - a) + (b - c))]
  · nlinarith [sq_abs (c - a), sq_nonneg (|c - a| - 2), sq_nonneg (2 * (a - b) + (c - a))]
theorem DtrLemma43 (a b c : ℝ) : ∀ a b c : ℝ, 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  ring
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have hm := (@DtrLemma53 a b c) a b c
  have he := (@DtrLemma43 a b c) a b c
  linarith [he]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_ron0_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron0_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron0_6_3_full.DtrLemma53".toName,"S2Run_F0996_ron0_6_3_full.DtrLemma43".toName]
  logInfo ("S2PASS/F0996_ron0_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron0_6_4_lemma
theorem DtrLemma64 (a b c : ℝ) : a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
example (a b c : ℝ) : (a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrLemma64 a b c
#print axioms DtrLemma64
end S2Run_F0996_ron0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_ron0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron0_6_4_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma51 (a b c : ℝ) : ∀ a b c : ℝ, max (max |a - b| |b - c|) |c - a| ≤ 1 + (1 / 6) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by
  intro a b c
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  have h1' : |a - b| ≤ 1 + (1 / 6) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by
    convert h1 using 1 <;> ring
  have h2' : |b - c| ≤ 1 + (1 / 6) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by
    convert h2 using 1 <;> ring
  have h3' : |c - a| ≤ 1 + (1 / 6) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by
    convert h3 using 1 <;> ring
  exact max_le (max_le h1' h2') h3'
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h := (@DtrLemma51 a b c) a b c
  nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_ron0_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron0_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron0_6_4_full.DtrLemma23".toName,"S2Run_F0996_ron0_6_4_full.DtrLemma51".toName]
  logInfo ("S2PASS/F0996_ron0_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_roff0_4_4_lemma
theorem DtrLemma44 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6 := by
  intro a b c
  have h1 : |a - b| ≤ 1 + (a - b) ^ 2 / 4 := by
    have hs := sq_nonneg (|a - b| - 2)
    nlinarith [sq_abs (a - b)]
  have h2 : (a - b) ^ 2 + (b - c) ^ 2 + (a - c) ^ 2 ≥ 3 / 2 * (a - b) ^ 2 := by
    nlinarith [sq_nonneg (a + b - 2 * c)]
  nlinarith
example (a b c : ℝ) : (∀ a b c : ℝ, |a - b| ≤ 1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6) := @DtrLemma44 a b c
#print axioms DtrLemma44
end S2Run_F0996_roff0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_roff0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_roff0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_roff0_6_3_lemma
theorem DtrLemma63 (a b c : ℝ) : max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  have h (x y z : ℝ) : |x - y| ≤ 1 + ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 6 := by
    nlinarith [sq_abs (x - y), sq_nonneg (|x - y| - 2), sq_nonneg (2 * (y - z) + (x - y))]
  apply max_le
  · apply max_le
    · exact h a b c
    · simpa only [add_comm, add_left_comm, add_assoc] using h b c a
  · simpa only [add_comm, add_left_comm, add_assoc] using h c a b
example (a b c : ℝ) : (max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma63 a b c
#print axioms DtrLemma63
end S2Run_F0996_roff0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_roff0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_roff0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_roff0_6_3_full
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h (x y z : ℝ) : |x - y| ≤ 1 + ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 6 := by
    nlinarith [sq_abs (x - y), sq_nonneg (|x - y| - 2), sq_nonneg (2 * (y - z) + (x - y))]
  have he : 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) =
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    ring
  have hm : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    apply max_le
    · apply max_le
      · exact h a b c
      · simpa only [add_comm, add_left_comm, add_assoc] using h b c a
    · simpa only [add_comm, add_left_comm, add_assoc] using h c a b
  linarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_roff0_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_roff0_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_roff0_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_roff0_6_4_full
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have hp (x y z : ℝ) : |x - y| ≤ 1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by
    have h1 : |x - y| ≤ 1 + (x - y) ^ 2 / 4 := by
      have hs := sq_nonneg (|x - y| - 2)
      nlinarith [sq_abs (x - y)]
    have h2 : (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 ≥ 3 / 2 * (x - y) ^ 2 := by
      nlinarith [sq_nonneg (x + y - 2 * z)]
    nlinarith
  have hm : max (max |a - b| |b - c|) |c - a| ≤
      1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6 := by
    apply max_le
    · apply max_le
      · exact hp a b c
      · have h := hp b c a
        nlinarith [h]
    · have h := hp c a b
      have habs : |c - a| = |a - c| := abs_sub_comm c a
      rw [habs]
      nlinarith [h]
  nlinarith [sq_nonneg (a + b + c)]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_roff0_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_roff0_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_roff0_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron3_4_1_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma41 (a b c : ℝ) : max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  apply max_le
  · apply max_le <;> nlinarith
  · nlinarith
example (a b c : ℝ) : (max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma41 a b c
#print axioms DtrLemma41
end S2Run_F0996_ron3_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron3_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron3_4_1_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_ron3_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron3_4_1_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  have hm : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    apply max_le
    · apply max_le <;> nlinarith
    · nlinarith
  nlinarith [hm]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_ron3_4_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron3_4_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron3_4_1_full.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_ron3_4_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron3_4_2_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma42 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (a + b + c) ^ 2 / 3 - (a * b + b * c + c * a) := by
  intro a b c
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  have he : ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 =
      (a + b + c) ^ 2 / 3 - (a * b + b * c + c * a) := by ring
  apply max_le
  · apply max_le <;> linarith
  · linarith
example (a b c : ℝ) : (∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (a + b + c) ^ 2 / 3 - (a * b + b * c + c * a)) := @DtrLemma42 a b c
#print axioms DtrLemma42
end S2Run_F0996_ron3_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron3_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron3_4_2_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_ron3_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron3_4_2_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  have he : ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 =
      (a + b + c) ^ 2 / 3 - (a * b + b * c + c * a) := by ring
  have hm : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + (a + b + c) ^ 2 / 3 - (a * b + b * c + c * a) := by
    apply max_le
    · apply max_le <;> linarith
    · linarith
  linarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_ron3_4_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron3_4_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron3_4_2_full.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_ron3_4_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron3_4_3_lemma
theorem DtrLemma43 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  apply max_le
  · apply max_le
    · nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
    · nlinarith [sq_abs (b - c), sq_nonneg (|b - c| - 2), sq_nonneg (2 * (c - a) + (b - c))]
  · nlinarith [sq_abs (c - a), sq_nonneg (|c - a| - 2), sq_nonneg (2 * (a - b) + (c - a))]
example (a b c : ℝ) : (∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma43 a b c
#print axioms DtrLemma43
end S2Run_F0996_ron3_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron3_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_ron3_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron3_4_4_lemma
theorem DtrLemma44 (a b c : ℝ) : a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 = (a + b + c) ^ 2 / 3 := by
  ring
example (a b c : ℝ) : (a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 = (a + b + c) ^ 2 / 3) := @DtrLemma44 a b c
#print axioms DtrLemma44
end S2Run_F0996_ron3_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron3_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_ron3_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron3_5_1_lemma
theorem DtrLemma51 (a b c : ℝ) : a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 = (a + b + c) ^ 2 / 3 := by
  ring
example (a b c : ℝ) : (a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 = (a + b + c) ^ 2 / 3) := @DtrLemma51 a b c
#print axioms DtrLemma51
end S2Run_F0996_ron3_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron3_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_ron3_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron3_5_1_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  have hm : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    apply max_le
    · apply max_le <;> nlinarith
    · nlinarith
  have hid : a * b + b * c + c * a +
      ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 =
      (a + b + c) ^ 2 / 3 := by
    ring
  nlinarith [hm, hid]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_ron3_5_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron3_5_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron3_5_1_full.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_ron3_5_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron3_5_2_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma52 (a b c : ℝ) : max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (a + b + c) ^ 2 / 3 - (a * b + b * c + c * a) := by
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  have he : ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 =
      (a + b + c) ^ 2 / 3 - (a * b + b * c + c * a) := by ring
  apply max_le
  · apply max_le <;> linarith
  · linarith
example (a b c : ℝ) : (max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (a + b + c) ^ 2 / 3 - (a * b + b * c + c * a)) := @DtrLemma52 a b c
#print axioms DtrLemma52
end S2Run_F0996_ron3_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron3_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron3_5_2_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_ron3_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron3_5_2_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  have he : ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 =
      (a + b + c) ^ 2 / 3 - (a * b + b * c + c * a) := by ring
  have hm : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + (a + b + c) ^ 2 / 3 - (a * b + b * c + c * a) := by
    apply max_le
    · apply max_le <;> linarith
    · linarith
  linarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_ron3_5_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron3_5_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron3_5_2_full.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_ron3_5_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron3_5_4_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma42 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (a + b + c) ^ 2 / 3 - (a * b + b * c + c * a) := by
  intro a b c
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  have he : ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 =
      (a + b + c) ^ 2 / 3 - (a * b + b * c + c * a) := by ring
  apply max_le
  · apply max_le <;> linarith
  · linarith
theorem DtrLemma54 (a b c : ℝ) : max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (a + b + c) ^ 2 / 3 - (a * b + b * c + c * a) := by
  exact (@DtrLemma42 a b c) a b c
example (a b c : ℝ) : (max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (a + b + c) ^ 2 / 3 - (a * b + b * c + c * a)) := @DtrLemma54 a b c
#print axioms DtrLemma54
end S2Run_F0996_ron3_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron3_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron3_5_4_lemma.DtrLemma23".toName,"S2Run_F0996_ron3_5_4_lemma.DtrLemma42".toName]
  logInfo ("S2PASS/F0996_ron3_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron3_5_4_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma42 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (a + b + c) ^ 2 / 3 - (a * b + b * c + c * a) := by
  intro a b c
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  have he : ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 =
      (a + b + c) ^ 2 / 3 - (a * b + b * c + c * a) := by ring
  apply max_le
  · apply max_le <;> linarith
  · linarith
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h := (@DtrLemma42 a b c) a b c
  linarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_ron3_5_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron3_5_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron3_5_4_full.DtrLemma23".toName,"S2Run_F0996_ron3_5_4_full.DtrLemma42".toName]
  logInfo ("S2PASS/F0996_ron3_5_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron3_6_1_lemma
theorem DtrLemma61 (a b c : ℝ) : a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 = (a + b + c) ^ 2 / 3 := by
  ring
example (a b c : ℝ) : (a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 = (a + b + c) ^ 2 / 3) := @DtrLemma61 a b c
#print axioms DtrLemma61
end S2Run_F0996_ron3_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron3_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_ron3_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron3_6_2_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma42 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (a + b + c) ^ 2 / 3 - (a * b + b * c + c * a) := by
  intro a b c
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  have he : ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 =
      (a + b + c) ^ 2 / 3 - (a * b + b * c + c * a) := by ring
  apply max_le
  · apply max_le <;> linarith
  · linarith
theorem DtrLemma54 (a b c : ℝ) : max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (a + b + c) ^ 2 / 3 - (a * b + b * c + c * a) := by
  exact (@DtrLemma42 a b c) a b c
theorem DtrLemma62 (a b c : ℝ) : max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (a + b + c) ^ 2 / 3 - (a * b + b * c + c * a) := by
  exact (@DtrLemma54 a b c)
example (a b c : ℝ) : (max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (a + b + c) ^ 2 / 3 - (a * b + b * c + c * a)) := @DtrLemma62 a b c
#print axioms DtrLemma62
end S2Run_F0996_ron3_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron3_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron3_6_2_lemma.DtrLemma23".toName,"S2Run_F0996_ron3_6_2_lemma.DtrLemma42".toName,"S2Run_F0996_ron3_6_2_lemma.DtrLemma54".toName]
  logInfo ("S2PASS/F0996_ron3_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron3_6_2_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma42 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (a + b + c) ^ 2 / 3 - (a * b + b * c + c * a) := by
  intro a b c
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  have he : ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 =
      (a + b + c) ^ 2 / 3 - (a * b + b * c + c * a) := by ring
  apply max_le
  · apply max_le <;> linarith
  · linarith
theorem DtrLemma54 (a b c : ℝ) : max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (a + b + c) ^ 2 / 3 - (a * b + b * c + c * a) := by
  exact (@DtrLemma42 a b c) a b c
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h := (@DtrLemma54 a b c)
  linarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_ron3_6_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron3_6_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron3_6_2_full.DtrLemma23".toName,"S2Run_F0996_ron3_6_2_full.DtrLemma42".toName,"S2Run_F0996_ron3_6_2_full.DtrLemma54".toName]
  logInfo ("S2PASS/F0996_ron3_6_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron3_6_3_lemma
theorem DtrLemma13 (a b c : ℝ) : ∀ x y z : ℝ, |x - y| ≤ 1 + ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 6 := by
  intro x y z
  nlinarith [sq_abs (x - y), sq_nonneg (|x - y| - 2), sq_nonneg (2 * (y - z) + (x - y))]
theorem DtrLemma63 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  apply max_le
  · apply max_le
    · exact (@DtrLemma13 a b c) a b c
    · calc
        |b - c| ≤ 1 + ((b - c) ^ 2 + (c - a) ^ 2 + (a - b) ^ 2) / 6 := (@DtrLemma13 a b c) b c a
        _ = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by ring
  · calc
      |c - a| ≤ 1 + ((c - a) ^ 2 + (a - b) ^ 2 + (b - c) ^ 2) / 6 := (@DtrLemma13 a b c) c a b
      _ = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by ring
example (a b c : ℝ) : (∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma63 a b c
#print axioms DtrLemma63
end S2Run_F0996_ron3_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron3_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron3_6_3_lemma.DtrLemma13".toName]
  logInfo ("S2PASS/F0996_ron3_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron3_6_3_full
theorem DtrLemma13 (a b c : ℝ) : ∀ x y z : ℝ, |x - y| ≤ 1 + ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 6 := by
  intro x y z
  nlinarith [sq_abs (x - y), sq_nonneg (|x - y| - 2), sq_nonneg (2 * (y - z) + (x - y))]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have hm : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + a * c) := by
    have he : 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + a * c) =
        1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by ring
    rw [he]
    apply max_le
    · apply max_le
      · exact (@DtrLemma13 a b c) a b c
      · calc
          |b - c| ≤ 1 + ((b - c) ^ 2 + (c - a) ^ 2 + (a - b) ^ 2) / 6 := (@DtrLemma13 a b c) b c a
          _ = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by ring
    · calc
        |c - a| ≤ 1 + ((c - a) ^ 2 + (a - b) ^ 2 + (b - c) ^ 2) / 6 := (@DtrLemma13 a b c) c a b
        _ = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by ring
  linarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_ron3_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron3_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron3_6_3_full.DtrLemma13".toName]
  logInfo ("S2PASS/F0996_ron3_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron3_6_4_lemma
theorem DtrLemma64 (a b c : ℝ) : a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 = (a + b + c) ^ 2 / 3 := by
  ring
example (a b c : ℝ) : (a * b + b * c + c * a + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 = (a + b + c) ^ 2 / 3) := @DtrLemma64 a b c
#print axioms DtrLemma64
end S2Run_F0996_ron3_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron3_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_ron3_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_ron3_6_4_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma42 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (a + b + c) ^ 2 / 3 - (a * b + b * c + c * a) := by
  intro a b c
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  have he : ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 =
      (a + b + c) ^ 2 / 3 - (a * b + b * c + c * a) := by ring
  apply max_le
  · apply max_le <;> linarith
  · linarith
theorem DtrLemma54 (a b c : ℝ) : max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (a + b + c) ^ 2 / 3 - (a * b + b * c + c * a) := by
  exact (@DtrLemma42 a b c) a b c
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  linarith [(@DtrLemma54 a b c)]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_ron3_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_ron3_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_ron3_6_4_full.DtrLemma23".toName,"S2Run_F0996_ron3_6_4_full.DtrLemma42".toName,"S2Run_F0996_ron3_6_4_full.DtrLemma54".toName]
  logInfo ("S2PASS/F0996_ron3_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_roff2_4_1_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma41 (a b c : ℝ) : max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  apply max_le
  · apply max_le <;> nlinarith
  · nlinarith
example (a b c : ℝ) : (max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma41 a b c
#print axioms DtrLemma41
end S2Run_F0996_roff2_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_roff2_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_roff2_4_1_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_roff2_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_roff2_4_1_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  have h : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    apply max_le
    · apply max_le <;> nlinarith
    · nlinarith
  nlinarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_roff2_4_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_roff2_4_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_roff2_4_1_full.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_roff2_4_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_roff2_4_3_lemma
theorem DtrLemma43 (a b c : ℝ) : 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  ring
example (a b c : ℝ) : (1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma43 a b c
#print axioms DtrLemma43
end S2Run_F0996_roff2_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_roff2_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_roff2_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_roff2_5_1_lemma
theorem DtrLemma51 (a b c : ℝ) : a * b + b * c + c * a + 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  nlinarith [sq_nonneg (a + b + c), sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
example (a b c : ℝ) : (a * b + b * c + c * a + 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrLemma51 a b c
#print axioms DtrLemma51
end S2Run_F0996_roff2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_roff2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_roff2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_roff2_5_1_full
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h1 := (@DtrLemma23 a b c) a b c
  have h2 := (@DtrLemma23 a b c) b c a
  have h3 := (@DtrLemma23 a b c) c a b
  have h : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    apply max_le
    · apply max_le <;> nlinarith
    · nlinarith
  nlinarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_roff2_5_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_roff2_5_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_roff2_5_1_full.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_roff2_5_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_roff2_5_2_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma52 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  exact (@DtrLemma23 a b c)
example (a b c : ℝ) : (∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma52 a b c
#print axioms DtrLemma52
end S2Run_F0996_roff2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_roff2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_roff2_5_2_lemma.DtrLemma23".toName]
  logInfo ("S2PASS/F0996_roff2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_roff2_5_3_lemma
theorem DtrLemma53 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  apply max_le
  · apply max_le
    · nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
    · nlinarith [sq_abs (b - c), sq_nonneg (|b - c| - 2), sq_nonneg (2 * (c - a) + (b - c))]
  · nlinarith [sq_abs (c - a), sq_nonneg (|c - a| - 2), sq_nonneg (2 * (a - b) + (c - a))]
example (a b c : ℝ) : (∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma53 a b c
#print axioms DtrLemma53
end S2Run_F0996_roff2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_roff2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_roff2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_roff2_5_4_lemma
theorem DtrLemma54 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6 := by
  intro a b c
  have h1 : |a - b| ≤ 1 + (a - b) ^ 2 / 4 := by
    have hs := sq_nonneg (|a - b| - 2)
    nlinarith [sq_abs (a - b)]
  have h2 : (a - b) ^ 2 + (b - c) ^ 2 + (a - c) ^ 2 ≥
      3 / 2 * (a - b) ^ 2 := by
    nlinarith [sq_nonneg (a + b - 2 * c)]
  nlinarith
example (a b c : ℝ) : (∀ a b c : ℝ, |a - b| ≤ 1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6) := @DtrLemma54 a b c
#print axioms DtrLemma54
end S2Run_F0996_roff2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_roff2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_roff2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_roff2_5_4_full
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have hp (x y z : ℝ) : |x - y| ≤
      1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by
    have h1 : |x - y| ≤ 1 + (x - y) ^ 2 / 4 := by
      have hs := sq_nonneg (|x - y| - 2)
      nlinarith [sq_abs (x - y)]
    have h2 : (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 ≥
        3 / 2 * (x - y) ^ 2 := by
      nlinarith [sq_nonneg (x + y - 2 * z)]
    nlinarith
  have hm : max (max |a - b| |b - c|) |c - a| ≤
      1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6 := by
    apply max_le
    · apply max_le
      · exact hp a b c
      · have h := hp b c a
        ring_nf at h ⊢
        exact h
    · have h := hp c a b
      ring_nf at h ⊢
      exact h
  nlinarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_roff2_5_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_roff2_5_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_roff2_5_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_roff2_6_2_lemma
theorem DtrLemma23 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  nlinarith [sq_abs (a - b), sq_nonneg (|a - b| - 2), sq_nonneg (2 * (b - c) + (a - b))]
theorem DtrLemma52 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  exact (@DtrLemma23 a b c)
theorem DtrLemma62 (a b c : ℝ) : ∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  exact (@DtrLemma52 a b c)
example (a b c : ℝ) : (∀ a b c : ℝ, |a - b| ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma62 a b c
#print axioms DtrLemma62
end S2Run_F0996_roff2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_roff2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0996_roff2_6_2_lemma.DtrLemma23".toName,"S2Run_F0996_roff2_6_2_lemma.DtrLemma52".toName]
  logInfo ("S2PASS/F0996_roff2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_roff2_6_3_lemma
theorem DtrLemma63 (a b c : ℝ) : ∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  intro a b c
  have h (x y z : ℝ) : |x - y| ≤ 1 + ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 6 := by
    nlinarith [sq_abs (x - y), sq_nonneg (|x - y| - 2), sq_nonneg (2 * (y - z) + (x - y))]
  apply max_le
  · apply max_le
    · exact h a b c
    · simpa only [add_comm, add_left_comm, add_assoc] using h b c a
  · simpa only [add_comm, add_left_comm, add_assoc] using h c a b
example (a b c : ℝ) : (∀ a b c : ℝ, max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6) := @DtrLemma63 a b c
#print axioms DtrLemma63
end S2Run_F0996_roff2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_roff2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_roff2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_roff2_6_3_full
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have h (x y z : ℝ) : |x - y| ≤ 1 + ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 6 := by
    nlinarith [sq_abs (x - y), sq_nonneg (|x - y| - 2), sq_nonneg (2 * (y - z) + (x - y))]
  have hm : max (max (|a - b|) (|b - c|)) (|c - a|) ≤
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    apply max_le
    · apply max_le
      · exact h a b c
      · simpa only [add_comm, add_left_comm, add_assoc] using h b c a
    · simpa only [add_comm, add_left_comm, add_assoc] using h c a b
  have he : 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) =
      1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
    ring
  linarith
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_roff2_6_3_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_roff2_6_3_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_roff2_6_3_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0996_roff2_6_4_full
theorem DtrGoal (a b c : ℝ) : a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by
  have hp (x y z : ℝ) : |x - y| ≤
      1 + ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by
    have h1 : |x - y| ≤ 1 + (x - y) ^ 2 / 4 := by
      have hs := sq_nonneg (|x - y| - 2)
      nlinarith [sq_abs (x - y)]
    have h2 : (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 ≥
        3 / 2 * (x - y) ^ 2 := by
      nlinarith [sq_nonneg (x + y - 2 * z)]
    nlinarith
  have hm : max (max |a - b| |b - c|) |c - a| ≤
      1 + ((a - c) ^ 2 + (b - c) ^ 2 + (a - b) ^ 2) / 6 := by
    apply max_le
    · apply max_le
      · exact hp a b c
      · have h := hp b c a
        ring_nf at h ⊢
        exact h
    · have h := hp c a b
      ring_nf at h ⊢
      exact h
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
example (a b c : ℝ) : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := @DtrGoal a b c
#print axioms DtrGoal
end S2Run_F0996_roff2_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0996_roff2_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0996_roff2_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_on2_4_1_lemma
theorem DtrLemma24 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  intro i j h
  calc
    2 ^ i * 2 = 2 ^ (i + 1) := by ring
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
theorem DtrLemma41 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ a b c : ℕ, a < b → b < c → (∃ i, a + c = 2 ^ i) → (∃ j, b + c = 2 ^ j) → False := by
  intro a b c hab hbc hac hbc'
  obtain ⟨i, hi⟩ := hac
  obtain ⟨j, hj⟩ := hbc'
  have hlt : a + c < b + c := Nat.add_lt_add_right hab c
  have hij : i < j := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (by omega)
  have hgap := (@DtrLemma24 S hS) i j hij
  have hsmall : b + c < 2 * (a + c) := by omega
  omega
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ a b c : ℕ, a < b → b < c → (∃ i, a + c = 2 ^ i) → (∃ j, b + c = 2 ^ j) → False) := @DtrLemma41 S hS
#print axioms DtrLemma41
end S2Run_F2742_on2_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_on2_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2742_on2_4_1_lemma.DtrLemma24".toName]
  logInfo ("S2PASS/F2742_on2_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_on2_4_4_lemma
theorem DtrLemma44 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ a b c i j : ℕ, a < b → b < c → a + c = 2 ^ i → b + c = 2 ^ j → False := by
  intro a b c i j hab hbc hi hj
  have hij : i < j :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (by omega)
  have hlt : 2 ^ j < 2 ^ (i + 1) := by
    rw [pow_succ]
    omega
  have hnot : ¬ i + 1 < j := by
    intro hh
    have hp := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mpr hh
    omega
  have hji : j = i + 1 := by omega
  rw [hji, pow_succ] at hj
  omega
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ a b c i j : ℕ, a < b → b < c → a + c = 2 ^ i → b + c = 2 ^ j → False) := @DtrLemma44 S hS
#print axioms DtrLemma44
end S2Run_F2742_on2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_on2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2742_on2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_on2_5_1_lemma
theorem DtrLemma24 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  intro i j h
  calc
    2 ^ i * 2 = 2 ^ (i + 1) := by ring
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
theorem DtrLemma41 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ a b c : ℕ, a < b → b < c → (∃ i, a + c = 2 ^ i) → (∃ j, b + c = 2 ^ j) → False := by
  intro a b c hab hbc hac hbc'
  obtain ⟨i, hi⟩ := hac
  obtain ⟨j, hj⟩ := hbc'
  have hlt : a + c < b + c := Nat.add_lt_add_right hab c
  have hij : i < j := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (by omega)
  have hgap := (@DtrLemma24 S hS) i j hij
  have hsmall : b + c < 2 * (a + c) := by omega
  omega
theorem DtrLemma51 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ a b c : ℕ, a < b → b < c → (∃ i, a + c = 2 ^ i) → (∃ j, b + c = 2 ^ j) → False := by
  exact (@DtrLemma41 S hS)
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ a b c : ℕ, a < b → b < c → (∃ i, a + c = 2 ^ i) → (∃ j, b + c = 2 ^ j) → False) := @DtrLemma51 S hS
#print axioms DtrLemma51
end S2Run_F2742_on2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_on2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2742_on2_5_1_lemma.DtrLemma24".toName,"S2Run_F2742_on2_5_1_lemma.DtrLemma41".toName]
  logInfo ("S2PASS/F2742_on2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_on2_6_1_lemma
theorem DtrLemma24 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  intro i j h
  calc
    2 ^ i * 2 = 2 ^ (i + 1) := by ring
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
theorem DtrLemma41 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ a b c : ℕ, a < b → b < c → (∃ i, a + c = 2 ^ i) → (∃ j, b + c = 2 ^ j) → False := by
  intro a b c hab hbc hac hbc'
  obtain ⟨i, hi⟩ := hac
  obtain ⟨j, hj⟩ := hbc'
  have hlt : a + c < b + c := Nat.add_lt_add_right hab c
  have hij : i < j := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (by omega)
  have hgap := (@DtrLemma24 S hS) i j hij
  have hsmall : b + c < 2 * (a + c) := by omega
  omega
theorem DtrLemma61 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ a b c : ℕ, a < b → b < c → (∃ i, a + c = 2 ^ i) → (∃ j, b + c = 2 ^ j) → False := by
  exact (@DtrLemma41 S hS)
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ a b c : ℕ, a < b → b < c → (∃ i, a + c = 2 ^ i) → (∃ j, b + c = 2 ^ j) → False) := @DtrLemma61 S hS
#print axioms DtrLemma61
end S2Run_F2742_on2_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_on2_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2742_on2_6_1_lemma.DtrLemma24".toName,"S2Run_F2742_on2_6_1_lemma.DtrLemma41".toName]
  logInfo ("S2PASS/F2742_on2_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_on2_6_2_lemma
theorem DtrLemma44 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ a b c i j : ℕ, a < b → b < c → a + c = 2 ^ i → b + c = 2 ^ j → False := by
  intro a b c i j hab hbc hi hj
  have hij : i < j :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (by omega)
  have hlt : 2 ^ j < 2 ^ (i + 1) := by
    rw [pow_succ]
    omega
  have hnot : ¬ i + 1 < j := by
    intro hh
    have hp := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mpr hh
    omega
  have hji : j = i + 1 := by omega
  rw [hji, pow_succ] at hj
  omega
theorem DtrLemma62 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ a b c : ℕ, a < b → b < c → (∃ i, a + c = 2 ^ i) → (∃ j, b + c = 2 ^ j) → False := by
  intro a b c hab hbc h₁ h₂
  obtain ⟨i, hi⟩ := h₁
  obtain ⟨j, hj⟩ := h₂
  exact (@DtrLemma44 S hS) a b c i j hab hbc hi hj
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ a b c : ℕ, a < b → b < c → (∃ i, a + c = 2 ^ i) → (∃ j, b + c = 2 ^ j) → False) := @DtrLemma62 S hS
#print axioms DtrLemma62
end S2Run_F2742_on2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_on2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2742_on2_6_2_lemma.DtrLemma44".toName]
  logInfo ("S2PASS/F2742_on2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_on2_6_3_lemma
theorem DtrLemma24 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  intro i j h
  calc
    2 ^ i * 2 = 2 ^ (i + 1) := by ring
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
theorem DtrLemma41 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ a b c : ℕ, a < b → b < c → (∃ i, a + c = 2 ^ i) → (∃ j, b + c = 2 ^ j) → False := by
  intro a b c hab hbc hac hbc'
  obtain ⟨i, hi⟩ := hac
  obtain ⟨j, hj⟩ := hbc'
  have hlt : a + c < b + c := Nat.add_lt_add_right hab c
  have hij : i < j := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (by omega)
  have hgap := (@DtrLemma24 S hS) i j hij
  have hsmall : b + c < 2 * (a + c) := by omega
  omega
theorem DtrLemma63 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ a b c : ℕ, a < b → b < c → (∃ i, a + c = 2 ^ i) → (∃ j, b + c = 2 ^ j) → False := by
  exact (@DtrLemma41 S hS)
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ a b c : ℕ, a < b → b < c → (∃ i, a + c = 2 ^ i) → (∃ j, b + c = 2 ^ j) → False) := @DtrLemma63 S hS
#print axioms DtrLemma63
end S2Run_F2742_on2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_on2_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2742_on2_6_3_lemma.DtrLemma24".toName,"S2Run_F2742_on2_6_3_lemma.DtrLemma41".toName]
  logInfo ("S2PASS/F2742_on2_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_on4_4_2_lemma
theorem DtrLemma24 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  intro i j h
  calc
    2 ^ i * 2 = 2 ^ (i + 1) := by ring
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
theorem DtrLemma42 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ j < 2 ^ i * 2 → False := by
  intro i j hij h
  have hgap := (@DtrLemma24 S hS) i j hij
  omega
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ i j : ℕ, i < j → 2 ^ j < 2 ^ i * 2 → False) := @DtrLemma42 S hS
#print axioms DtrLemma42
end S2Run_F2742_on4_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_on4_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2742_on4_4_2_lemma.DtrLemma24".toName]
  logInfo ("S2PASS/F2742_on4_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_on4_4_4_lemma
theorem DtrLemma44 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ a b c : ℕ, a < b → b < c → 2 * (a + c) ≤ b + c → False := by
  intro a b c hab hbc h
  omega
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ a b c : ℕ, a < b → b < c → 2 * (a + c) ≤ b + c → False) := @DtrLemma44 S hS
#print axioms DtrLemma44
end S2Run_F2742_on4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_on4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2742_on4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_on4_5_2_lemma
theorem DtrLemma24 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  intro i j h
  calc
    2 ^ i * 2 = 2 ^ (i + 1) := by ring
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
theorem DtrLemma52 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ x y z : ℕ, x < y → y < z → (∃ i, x + y = 2 ^ i) → (∃ j, x + z = 2 ^ j) → (∃ k, y + z = 2 ^ k) → False := by
  intro x y z hxy hyz ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩
  have hij : i < j := by
    by_contra h
    have hji : j ≤ i := by omega
    have hle := Nat.pow_le_pow_right (by norm_num : 0 < 2) hji
    rw [← hj, ← hi] at hle
    omega
  have hjk : j < k := by
    by_contra h
    have hkj : k ≤ j := by omega
    have hle := Nat.pow_le_pow_right (by norm_num : 0 < 2) hkj
    rw [← hk, ← hj] at hle
    omega
  have hgap1 := (@DtrLemma24 S hS) i j hij
  have hgap2 := (@DtrLemma24 S hS) j k hjk
  rw [← hj, ← hi] at hgap1
  rw [← hk, ← hj] at hgap2
  omega
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ x y z : ℕ, x < y → y < z → (∃ i, x + y = 2 ^ i) → (∃ j, x + z = 2 ^ j) → (∃ k, y + z = 2 ^ k) → False) := @DtrLemma52 S hS
#print axioms DtrLemma52
end S2Run_F2742_on4_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_on4_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2742_on4_5_2_lemma.DtrLemma24".toName]
  logInfo ("S2PASS/F2742_on4_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_on4_5_3_lemma
theorem DtrLemma24 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  intro i j h
  calc
    2 ^ i * 2 = 2 ^ (i + 1) := by ring
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
theorem DtrLemma42 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ j < 2 ^ i * 2 → False := by
  intro i j hij h
  have hgap := (@DtrLemma24 S hS) i j hij
  omega
theorem DtrLemma53 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ j < 2 ^ i * 2 → False := by
  intro i j hij h
  exact (@DtrLemma42 S hS) i j hij h
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ i j : ℕ, i < j → 2 ^ j < 2 ^ i * 2 → False) := @DtrLemma53 S hS
#print axioms DtrLemma53
end S2Run_F2742_on4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_on4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2742_on4_5_3_lemma.DtrLemma24".toName,"S2Run_F2742_on4_5_3_lemma.DtrLemma42".toName]
  logInfo ("S2PASS/F2742_on4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_on4_6_1_lemma
theorem DtrLemma24 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  intro i j h
  calc
    2 ^ i * 2 = 2 ^ (i + 1) := by ring
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
theorem DtrLemma52 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ x y z : ℕ, x < y → y < z → (∃ i, x + y = 2 ^ i) → (∃ j, x + z = 2 ^ j) → (∃ k, y + z = 2 ^ k) → False := by
  intro x y z hxy hyz ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩
  have hij : i < j := by
    by_contra h
    have hji : j ≤ i := by omega
    have hle := Nat.pow_le_pow_right (by norm_num : 0 < 2) hji
    rw [← hj, ← hi] at hle
    omega
  have hjk : j < k := by
    by_contra h
    have hkj : k ≤ j := by omega
    have hle := Nat.pow_le_pow_right (by norm_num : 0 < 2) hkj
    rw [← hk, ← hj] at hle
    omega
  have hgap1 := (@DtrLemma24 S hS) i j hij
  have hgap2 := (@DtrLemma24 S hS) j k hjk
  rw [← hj, ← hi] at hgap1
  rw [← hk, ← hj] at hgap2
  omega
theorem DtrLemma61 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ x y z : ℕ, x < y → y < z → (∃ i, x + y = 2 ^ i) → (∃ j, x + z = 2 ^ j) → (∃ k, y + z = 2 ^ k) → False := by
  exact (@DtrLemma52 S hS)
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ x y z : ℕ, x < y → y < z → (∃ i, x + y = 2 ^ i) → (∃ j, x + z = 2 ^ j) → (∃ k, y + z = 2 ^ k) → False) := @DtrLemma61 S hS
#print axioms DtrLemma61
end S2Run_F2742_on4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_on4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2742_on4_6_1_lemma.DtrLemma24".toName,"S2Run_F2742_on4_6_1_lemma.DtrLemma52".toName]
  logInfo ("S2PASS/F2742_on4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_on4_6_4_lemma
theorem DtrLemma24 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  intro i j h
  calc
    2 ^ i * 2 = 2 ^ (i + 1) := by ring
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
theorem DtrLemma52 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ x y z : ℕ, x < y → y < z → (∃ i, x + y = 2 ^ i) → (∃ j, x + z = 2 ^ j) → (∃ k, y + z = 2 ^ k) → False := by
  intro x y z hxy hyz ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩
  have hij : i < j := by
    by_contra h
    have hji : j ≤ i := by omega
    have hle := Nat.pow_le_pow_right (by norm_num : 0 < 2) hji
    rw [← hj, ← hi] at hle
    omega
  have hjk : j < k := by
    by_contra h
    have hkj : k ≤ j := by omega
    have hle := Nat.pow_le_pow_right (by norm_num : 0 < 2) hkj
    rw [← hk, ← hj] at hle
    omega
  have hgap1 := (@DtrLemma24 S hS) i j hij
  have hgap2 := (@DtrLemma24 S hS) j k hjk
  rw [← hj, ← hi] at hgap1
  rw [← hk, ← hj] at hgap2
  omega
theorem DtrLemma64 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ a b c : ℕ, a < b → b < c → (∃ i, a + b = 2 ^ i) → (∃ j, a + c = 2 ^ j) → (∃ k, b + c = 2 ^ k) → False := by
  exact (@DtrLemma52 S hS)
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ a b c : ℕ, a < b → b < c → (∃ i, a + b = 2 ^ i) → (∃ j, a + c = 2 ^ j) → (∃ k, b + c = 2 ^ k) → False) := @DtrLemma64 S hS
#print axioms DtrLemma64
end S2Run_F2742_on4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_on4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2742_on4_6_4_lemma.DtrLemma24".toName,"S2Run_F2742_on4_6_4_lemma.DtrLemma52".toName]
  logInfo ("S2PASS/F2742_on4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_off2_5_1_lemma
theorem DtrLemma51 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ p q r : ℕ, p < q → q < r → 2 ^ p + 2 ^ q < 2 ^ r := by
  intro p q r hpq hqr
  have h₁ : 2 ^ p < 2 ^ q := pow_lt_pow_right₀ (by norm_num : 1 < 2) hpq
  have h₂ : 2 ^ (q + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ] at h₂
  nlinarith
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ p q r : ℕ, p < q → q < r → 2 ^ p + 2 ^ q < 2 ^ r) := @DtrLemma51 S hS
#print axioms DtrLemma51
end S2Run_F2742_off2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_off2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2742_off2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_off2_5_4_lemma
theorem DtrLemma54 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ j * 2 ≤ 2 ^ (j + 1) := by
  intro i j hij
  simpa [pow_succ] using Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.succ_le_of_lt hij)
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ i j : ℕ, i < j → 2 ^ j * 2 ≤ 2 ^ (j + 1)) := @DtrLemma54 S hS
#print axioms DtrLemma54
end S2Run_F2742_off2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_off2_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2742_off2_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_off2_6_4_lemma
theorem DtrLemma64 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ x y z : ℕ, x < y → y < z → 2 ^ 1 * 2 ≤ 2 ^ 2 → x + y = 2 ^ 1 → x + z = 2 ^ 2 → y + z = 2 ^ 3 → False := by
  intro x y z hxy hyz hle hxy' hxz' hyz'
  omega
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ x y z : ℕ, x < y → y < z → 2 ^ 1 * 2 ≤ 2 ^ 2 → x + y = 2 ^ 1 → x + z = 2 ^ 2 → y + z = 2 ^ 3 → False) := @DtrLemma64 S hS
#print axioms DtrLemma64
end S2Run_F2742_off2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_off2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2742_off2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_on0_4_1_lemma
theorem DtrLemma24 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  intro i j h
  calc
    2 ^ i * 2 = 2 ^ (i + 1) := by ring
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
theorem DtrLemma41 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  exact (@DtrLemma24 S hS)
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j) := @DtrLemma41 S hS
#print axioms DtrLemma41
end S2Run_F2742_on0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_on0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2742_on0_4_1_lemma.DtrLemma24".toName]
  logInfo ("S2PASS/F2742_on0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_on0_6_1_lemma
theorem DtrLemma24 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  intro i j h
  calc
    2 ^ i * 2 = 2 ^ (i + 1) := by ring
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
theorem DtrLemma41 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  exact (@DtrLemma24 S hS)
theorem DtrLemma61 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  exact (@DtrLemma41 S hS)
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j) := @DtrLemma61 S hS
#print axioms DtrLemma61
end S2Run_F2742_on0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_on0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2742_on0_6_1_lemma.DtrLemma24".toName,"S2Run_F2742_on0_6_1_lemma.DtrLemma41".toName]
  logInfo ("S2PASS/F2742_on0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_on0_6_2_lemma
theorem DtrLemma24 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  intro i j h
  calc
    2 ^ i * 2 = 2 ^ (i + 1) := by ring
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
theorem DtrLemma62 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  exact (@DtrLemma24 S hS)
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j) := @DtrLemma62 S hS
#print axioms DtrLemma62
end S2Run_F2742_on0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_on0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2742_on0_6_2_lemma.DtrLemma24".toName]
  logInfo ("S2PASS/F2742_on0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_on3_4_3_lemma
theorem DtrLemma43 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ k l : ℕ, 2 ^ k < 2 ^ l → k < l := by
  intro k l h
  by_contra hn
  have hle : 2 ^ l ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ k l : ℕ, 2 ^ k < 2 ^ l → k < l) := @DtrLemma43 S hS
#print axioms DtrLemma43
end S2Run_F2742_on3_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_on3_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2742_on3_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_on3_5_3_lemma
theorem DtrLemma53 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ k l : ℕ, 2 ^ k < 2 ^ l → k < l := by
  intro k l h
  by_contra hn
  have hle : 2 ^ l ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ k l : ℕ, 2 ^ k < 2 ^ l → k < l) := @DtrLemma53 S hS
#print axioms DtrLemma53
end S2Run_F2742_on3_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_on3_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2742_on3_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_on3_6_1_lemma
theorem DtrLemma53 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ k l : ℕ, 2 ^ k < 2 ^ l → k < l := by
  intro k l h
  by_contra hn
  have hle : 2 ^ l ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega
theorem DtrLemma61 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, 2 ^ i < 2 ^ j → i < j := by
  exact (@DtrLemma53 S hS)
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ i j : ℕ, 2 ^ i < 2 ^ j → i < j) := @DtrLemma61 S hS
#print axioms DtrLemma61
end S2Run_F2742_on3_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_on3_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2742_on3_6_1_lemma.DtrLemma53".toName]
  logInfo ("S2PASS/F2742_on3_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_on3_6_4_lemma
theorem DtrLemma24 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  intro i j h
  calc
    2 ^ i * 2 = 2 ^ (i + 1) := by ring
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
theorem DtrLemma64 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  exact (@DtrLemma24 S hS)
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j) := @DtrLemma64 S hS
#print axioms DtrLemma64
end S2Run_F2742_on3_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_on3_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2742_on3_6_4_lemma.DtrLemma24".toName]
  logInfo ("S2PASS/F2742_on3_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_on1_4_1_lemma
theorem DtrLemma41 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ a b c x y z : ℕ, a < b → b < c → x < y → y < z → 2 ^ x = a + b → 2 ^ y = a + c → 2 ^ z = b + c → False := by
  intro a b c x y z hab hbc hxy hyz hx hy hz
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show y + 1 ≤ z by omega)
  rw [pow_succ] at hp
  omega
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ a b c x y z : ℕ, a < b → b < c → x < y → y < z → 2 ^ x = a + b → 2 ^ y = a + c → 2 ^ z = b + c → False) := @DtrLemma41 S hS
#print axioms DtrLemma41
end S2Run_F2742_on1_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_on1_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2742_on1_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_on1_4_3_lemma
theorem DtrLemma43 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ k l : ℕ, 2 ^ k < 2 ^ l → k < l := by
  intro k l h
  by_contra hn
  have hle : 2 ^ l ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ k l : ℕ, 2 ^ k < 2 ^ l → k < l) := @DtrLemma43 S hS
#print axioms DtrLemma43
end S2Run_F2742_on1_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_on1_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2742_on1_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_on1_4_4_lemma
theorem DtrLemma44 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  intro i j hij
  calc
    2 ^ i * 2 = 2 ^ (i + 1) := by ring
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j) := @DtrLemma44 S hS
#print axioms DtrLemma44
end S2Run_F2742_on1_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_on1_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2742_on1_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_on1_5_1_lemma
theorem DtrLemma51 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ a b c x y z : ℕ, a < b → b < c → x < y → y < z → 2 ^ x = a + b → 2 ^ y = a + c → 2 ^ z = b + c → False := by
  intro a b c x y z hab hbc hxy hyz hx hy hz
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show y + 1 ≤ z by omega)
  rw [pow_succ] at hp
  omega
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ a b c x y z : ℕ, a < b → b < c → x < y → y < z → 2 ^ x = a + b → 2 ^ y = a + c → 2 ^ z = b + c → False) := @DtrLemma51 S hS
#print axioms DtrLemma51
end S2Run_F2742_on1_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_on1_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2742_on1_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_on1_5_2_lemma
theorem DtrLemma41 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ a b c x y z : ℕ, a < b → b < c → x < y → y < z → 2 ^ x = a + b → 2 ^ y = a + c → 2 ^ z = b + c → False := by
  intro a b c x y z hab hbc hxy hyz hx hy hz
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show y + 1 ≤ z by omega)
  rw [pow_succ] at hp
  omega
theorem DtrLemma52 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ a b c x y z : ℕ, a < b → b < c → x < y → y < z → 2 ^ x = a + b → 2 ^ y = a + c → 2 ^ z = b + c → False := by
  exact (@DtrLemma41 S hS)
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ a b c x y z : ℕ, a < b → b < c → x < y → y < z → 2 ^ x = a + b → 2 ^ y = a + c → 2 ^ z = b + c → False) := @DtrLemma52 S hS
#print axioms DtrLemma52
end S2Run_F2742_on1_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_on1_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2742_on1_5_2_lemma.DtrLemma41".toName]
  logInfo ("S2PASS/F2742_on1_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_on1_5_3_lemma
theorem DtrLemma41 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ a b c x y z : ℕ, a < b → b < c → x < y → y < z → 2 ^ x = a + b → 2 ^ y = a + c → 2 ^ z = b + c → False := by
  intro a b c x y z hab hbc hxy hyz hx hy hz
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show y + 1 ≤ z by omega)
  rw [pow_succ] at hp
  omega
theorem DtrLemma53 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ a b c x y z : ℕ, a < b → b < c → x < y → y < z → 2 ^ x = a + b → 2 ^ y = a + c → 2 ^ z = b + c → False := by
  exact (@DtrLemma41 S hS)
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ a b c x y z : ℕ, a < b → b < c → x < y → y < z → 2 ^ x = a + b → 2 ^ y = a + c → 2 ^ z = b + c → False) := @DtrLemma53 S hS
#print axioms DtrLemma53
end S2Run_F2742_on1_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_on1_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2742_on1_5_3_lemma.DtrLemma41".toName]
  logInfo ("S2PASS/F2742_on1_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_on1_5_4_lemma
theorem DtrLemma41 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ a b c x y z : ℕ, a < b → b < c → x < y → y < z → 2 ^ x = a + b → 2 ^ y = a + c → 2 ^ z = b + c → False := by
  intro a b c x y z hab hbc hxy hyz hx hy hz
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show y + 1 ≤ z by omega)
  rw [pow_succ] at hp
  omega
theorem DtrLemma54 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ a b c x y z : ℕ, a < b → b < c → x < y → y < z → 2 ^ x = a + b → 2 ^ y = a + c → 2 ^ z = b + c → False := by
  exact (@DtrLemma41 S hS)
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ a b c x y z : ℕ, a < b → b < c → x < y → y < z → 2 ^ x = a + b → 2 ^ y = a + c → 2 ^ z = b + c → False) := @DtrLemma54 S hS
#print axioms DtrLemma54
end S2Run_F2742_on1_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_on1_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2742_on1_5_4_lemma.DtrLemma41".toName]
  logInfo ("S2PASS/F2742_on1_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_on1_6_1_lemma
theorem DtrLemma41 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ a b c x y z : ℕ, a < b → b < c → x < y → y < z → 2 ^ x = a + b → 2 ^ y = a + c → 2 ^ z = b + c → False := by
  intro a b c x y z hab hbc hxy hyz hx hy hz
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show y + 1 ≤ z by omega)
  rw [pow_succ] at hp
  omega
theorem DtrLemma52 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ a b c x y z : ℕ, a < b → b < c → x < y → y < z → 2 ^ x = a + b → 2 ^ y = a + c → 2 ^ z = b + c → False := by
  exact (@DtrLemma41 S hS)
theorem DtrLemma61 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ a b c x y z : ℕ, a < b → b < c → x < y → y < z → 2 ^ x = a + b → 2 ^ y = a + c → 2 ^ z = b + c → False := by
  exact (@DtrLemma52 S hS)
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ a b c x y z : ℕ, a < b → b < c → x < y → y < z → 2 ^ x = a + b → 2 ^ y = a + c → 2 ^ z = b + c → False) := @DtrLemma61 S hS
#print axioms DtrLemma61
end S2Run_F2742_on1_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_on1_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2742_on1_6_1_lemma.DtrLemma41".toName,"S2Run_F2742_on1_6_1_lemma.DtrLemma52".toName]
  logInfo ("S2PASS/F2742_on1_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_on1_6_2_lemma
theorem DtrLemma41 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ a b c x y z : ℕ, a < b → b < c → x < y → y < z → 2 ^ x = a + b → 2 ^ y = a + c → 2 ^ z = b + c → False := by
  intro a b c x y z hab hbc hxy hyz hx hy hz
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show y + 1 ≤ z by omega)
  rw [pow_succ] at hp
  omega
theorem DtrLemma52 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ a b c x y z : ℕ, a < b → b < c → x < y → y < z → 2 ^ x = a + b → 2 ^ y = a + c → 2 ^ z = b + c → False := by
  exact (@DtrLemma41 S hS)
theorem DtrLemma62 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ a b c x y z : ℕ, a < b → b < c → x < y → y < z → 2 ^ x = a + b → 2 ^ y = a + c → 2 ^ z = b + c → False := by
  exact (@DtrLemma52 S hS)
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ a b c x y z : ℕ, a < b → b < c → x < y → y < z → 2 ^ x = a + b → 2 ^ y = a + c → 2 ^ z = b + c → False) := @DtrLemma62 S hS
#print axioms DtrLemma62
end S2Run_F2742_on1_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_on1_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2742_on1_6_2_lemma.DtrLemma41".toName,"S2Run_F2742_on1_6_2_lemma.DtrLemma52".toName]
  logInfo ("S2PASS/F2742_on1_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_off4_4_4_lemma
theorem DtrLemma24 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  intro i j h
  calc
    2 ^ i * 2 = 2 ^ (i + 1) := by ring
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
theorem DtrLemma44 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ a b c i j k : ℕ, a < b → b < c → a + b = 2 ^ i → a + c = 2 ^ j → b + c = 2 ^ k → i < j → j < k → False := by
  intro a b c i j k hab hbc hi hj hk hij hjk
  have hgap : 2 ^ j + 2 ^ j ≤ 2 ^ k := by
    nlinarith [(@DtrLemma24 S hS) j k hjk]
  omega
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ a b c i j k : ℕ, a < b → b < c → a + b = 2 ^ i → a + c = 2 ^ j → b + c = 2 ^ k → i < j → j < k → False) := @DtrLemma44 S hS
#print axioms DtrLemma44
end S2Run_F2742_off4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_off4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2742_off4_4_4_lemma.DtrLemma24".toName]
  logInfo ("S2PASS/F2742_off4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_off4_5_2_lemma
theorem DtrLemma24 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  intro i j h
  calc
    2 ^ i * 2 = 2 ^ (i + 1) := by ring
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
theorem DtrLemma52 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  exact (@DtrLemma24 S hS)
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j) := @DtrLemma52 S hS
#print axioms DtrLemma52
end S2Run_F2742_off4_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_off4_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2742_off4_5_2_lemma.DtrLemma24".toName]
  logInfo ("S2PASS/F2742_off4_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_off4_5_3_lemma
theorem DtrLemma53 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ x y z i j k : ℕ, x < y → y < z → x + y = 2 ^ i → x + z = 2 ^ j → y + z = 2 ^ k → i < j → j < k → False := by
  intro x y z i j k hxy hyz hi hj hk hij hjk
  have h1 : y + z < 2 ^ (j + 1) := by
    rw [pow_succ]
    omega
  have h2 : 2 ^ (j + 1) ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by norm_num) (by omega : j + 1 ≤ k)
  have hkj : k = j + 1 := by omega
  rw [hkj, pow_succ] at hk
  omega
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ x y z i j k : ℕ, x < y → y < z → x + y = 2 ^ i → x + z = 2 ^ j → y + z = 2 ^ k → i < j → j < k → False) := @DtrLemma53 S hS
#print axioms DtrLemma53
end S2Run_F2742_off4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_off4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2742_off4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_off4_5_4_lemma
theorem DtrLemma24 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  intro i j h
  calc
    2 ^ i * 2 = 2 ^ (i + 1) := by ring
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
theorem DtrLemma44 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ a b c i j k : ℕ, a < b → b < c → a + b = 2 ^ i → a + c = 2 ^ j → b + c = 2 ^ k → i < j → j < k → False := by
  intro a b c i j k hab hbc hi hj hk hij hjk
  have hgap : 2 ^ j + 2 ^ j ≤ 2 ^ k := by
    nlinarith [(@DtrLemma24 S hS) j k hjk]
  omega
theorem DtrLemma54 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ a b c i j k : ℕ, a < b → b < c → a + b = 2 ^ i → a + c = 2 ^ j → b + c = 2 ^ k → i < j → j < k → False := by
  exact (@DtrLemma44 S hS)
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ a b c i j k : ℕ, a < b → b < c → a + b = 2 ^ i → a + c = 2 ^ j → b + c = 2 ^ k → i < j → j < k → False) := @DtrLemma54 S hS
#print axioms DtrLemma54
end S2Run_F2742_off4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_off4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2742_off4_5_4_lemma.DtrLemma24".toName,"S2Run_F2742_off4_5_4_lemma.DtrLemma44".toName]
  logInfo ("S2PASS/F2742_off4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_off4_6_1_lemma
theorem DtrLemma24 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  intro i j h
  calc
    2 ^ i * 2 = 2 ^ (i + 1) := by ring
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
theorem DtrLemma61 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  exact (@DtrLemma24 S hS)
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j) := @DtrLemma61 S hS
#print axioms DtrLemma61
end S2Run_F2742_off4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_off4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2742_off4_6_1_lemma.DtrLemma24".toName]
  logInfo ("S2PASS/F2742_off4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_off4_6_2_lemma
theorem DtrLemma62 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i < 2 ^ j := by
  intro i j h
  exact Nat.pow_lt_pow_right (by omega) h
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ i j : ℕ, i < j → 2 ^ i < 2 ^ j) := @DtrLemma62 S hS
#print axioms DtrLemma62
end S2Run_F2742_off4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_off4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2742_off4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_off4_6_3_lemma
theorem DtrLemma63 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ x y z i j k : ℕ, x < y → y < z → x + y = 2 ^ i → x + z = 2 ^ j → y + z = 2 ^ k → i < j → j < k → False := by
  intro x y z i j k hxy hyz hi hj hk hij hjk
  have h1 : y + z < 2 ^ (j + 1) := by
    rw [pow_succ]
    omega
  have h2 : 2 ^ (j + 1) ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by norm_num) (by omega : j + 1 ≤ k)
  have hkj : k = j + 1 := by omega
  rw [hkj, pow_succ] at hk
  omega
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ x y z i j k : ℕ, x < y → y < z → x + y = 2 ^ i → x + z = 2 ^ j → y + z = 2 ^ k → i < j → j < k → False) := @DtrLemma63 S hS
#print axioms DtrLemma63
end S2Run_F2742_off4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_off4_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2742_off4_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_off0_4_4_lemma
theorem DtrLemma24 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  intro i j h
  calc
    2 ^ i * 2 = 2 ^ (i + 1) := by ring
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
theorem DtrLemma44 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  exact (@DtrLemma24 S hS)
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j) := @DtrLemma44 S hS
#print axioms DtrLemma44
end S2Run_F2742_off0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_off0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2742_off0_4_4_lemma.DtrLemma24".toName]
  logInfo ("S2PASS/F2742_off0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_off0_6_1_lemma
theorem DtrLemma61 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ x y z : ℕ, x < y → y < z → 2 ^ x + 2 ^ y = 2 * y + 2 ^ z → 2 ^ y * 2 ≤ 2 ^ z → False := by
  intro x y z hxy hyz hid hle
  have hlt : 2 ^ x < 2 ^ y := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ x y z : ℕ, x < y → y < z → 2 ^ x + 2 ^ y = 2 * y + 2 ^ z → 2 ^ y * 2 ≤ 2 ^ z → False) := @DtrLemma61 S hS
#print axioms DtrLemma61
end S2Run_F2742_off0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_off0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F2742_off0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F2742_off0_6_4_lemma
theorem DtrLemma24 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  intro i j h
  calc
    2 ^ i * 2 = 2 ^ (i + 1) := by ring
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
theorem DtrLemma64 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : ∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j := by
  exact (@DtrLemma24 S hS)
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : (∀ i j : ℕ, i < j → 2 ^ i * 2 ≤ 2 ^ j) := @DtrLemma64 S hS
#print axioms DtrLemma64
end S2Run_F2742_off0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F2742_off0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F2742_off0_6_4_lemma.DtrLemma24".toName]
  logInfo ("S2PASS/F2742_off0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_on1_4_1_lemma
theorem DtrLemma41 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c) := by
  nlinarith [sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b), habc]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c)) := @DtrLemma41 a b c ha hb hc habc
#print axioms DtrLemma41
end S2Run_F0686_on1_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_on1_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_on1_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_on1_5_1_lemma
theorem DtrLemma51 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ¬ ((10 : ℝ) + 1 / 10) * (1 / 10 + 1 / 10) * (1 / 10 + 10) ≥ 4 * (10 + 1 / 10 + 1 / 10 - 1) := by
  norm_num
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (¬ ((10 : ℝ) + 1 / 10) * (1 / 10 + 1 / 10) * (1 / 10 + 10) ≥ 4 * (10 + 1 / 10 + 1 / 10 - 1)) := @DtrLemma51 a b c ha hb hc habc
#print axioms DtrLemma51
end S2Run_F0686_on1_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_on1_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_on1_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_on1_6_2_lemma
theorem DtrLemma62 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ¬ ((10 : ℝ) + 1 / 10) * (1 / 10 + 1 / 10) * (1 / 10 + 10) ≥ 4 * (10 + 1 / 10 + 1 / 10 - 1) := by
  norm_num
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (¬ ((10 : ℝ) + 1 / 10) * (1 / 10 + 1 / 10) * (1 / 10 + 10) ≥ 4 * (10 + 1 / 10 + 1 / 10 - 1)) := @DtrLemma62 a b c ha hb hc habc
#print axioms DtrLemma62
end S2Run_F0686_on1_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_on1_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_on1_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_on1_6_3_lemma
theorem DtrLemma63 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ¬ ((10 : ℝ) + 1 / 10) * (1 / 10 + 1 / 10) * (1 / 10 + 10) ≥ 4 * (10 + 1 / 10 + 1 / 10 - 1) := by
  norm_num
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (¬ ((10 : ℝ) + 1 / 10) * (1 / 10 + 1 / 10) * (1 / 10 + 10) ≥ 4 * (10 + 1 / 10 + 1 / 10 - 1)) := @DtrLemma63 a b c ha hb hc habc
#print axioms DtrLemma63
end S2Run_F0686_on1_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_on1_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_on1_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_on1_6_4_lemma
theorem DtrLemma22 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a + b) * (b + c) * (c + a) = (a + b + c) * (a * b + b * c + c * a) - a * b * c := by
  ring
theorem DtrLemma64 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a + b) * (b + c) * (c + a) = (a + b + c) * (a * b + b * c + c * a) - 1 := by
  rw [(@DtrLemma22 a b c ha hb hc habc), habc]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a + b) * (b + c) * (c + a) = (a + b + c) * (a * b + b * c + c * a) - 1) := @DtrLemma64 a b c ha hb hc habc
#print axioms DtrLemma64
end S2Run_F0686_on1_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_on1_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0686_on1_6_4_lemma.DtrLemma22".toName]
  logInfo ("S2PASS/F0686_on1_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_on3_4_2_lemma
theorem DtrLemma42 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c) := by
  have h1 : 0 ≤ (a * b - b * c) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (b * c - c * a) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (c * a - a * b) ^ 2 := sq_nonneg _
  nlinarith [habc]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c)) := @DtrLemma42 a b c ha hb hc habc
#print axioms DtrLemma42
end S2Run_F0686_on3_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_on3_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_on3_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_on3_5_3_lemma
theorem DtrLemma53 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c) := by
  nlinarith [sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b)]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c)) := @DtrLemma53 a b c ha hb hc habc
#print axioms DtrLemma53
end S2Run_F0686_on3_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_on3_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_on3_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_on3_6_2_lemma
theorem DtrLemma53 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c) := by
  nlinarith [sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b)]
theorem DtrLemma62 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c) := by
  exact (@DtrLemma53 a b c ha hb hc habc)
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c)) := @DtrLemma62 a b c ha hb hc habc
#print axioms DtrLemma62
end S2Run_F0686_on3_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_on3_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0686_on3_6_2_lemma.DtrLemma53".toName]
  logInfo ("S2PASS/F0686_on3_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_on3_6_3_lemma
theorem DtrLemma63 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c) := by
  nlinarith [sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b)]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c)) := @DtrLemma63 a b c ha hb hc habc
#print axioms DtrLemma63
end S2Run_F0686_on3_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_on3_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_on3_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_off4_4_2_lemma
theorem DtrLemma42 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a * b + b * c + c * a) ^ 2 ≥ 3 * a * b * c * (a + b + c) := by
  nlinarith [sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b)]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a * b + b * c + c * a) ^ 2 ≥ 3 * a * b * c * (a + b + c)) := @DtrLemma42 a b c ha hb hc habc
#print axioms DtrLemma42
end S2Run_F0686_off4_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_off4_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_off4_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_off4_6_1_lemma
theorem DtrLemma61 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a * b - b * c) ^ 2 + (b * c - c * a) ^ 2 + (c * a - a * b) ^ 2 + 6 * a * b * c * (a + b + c) = 2 * (a * b + b * c + c * a) ^ 2 := by
  ring
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a * b - b * c) ^ 2 + (b * c - c * a) ^ 2 + (c * a - a * b) ^ 2 + 6 * a * b * c * (a + b + c) = 2 * (a * b + b * c + c * a) ^ 2) := @DtrLemma61 a b c ha hb hc habc
#print axioms DtrLemma61
end S2Run_F0686_off4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_off4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_off4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_off4_6_4_lemma
theorem DtrLemma64 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : 3 * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (3 * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2) := @DtrLemma64 a b c ha hb hc habc
#print axioms DtrLemma64
end S2Run_F0686_off4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_off4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_off4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_off4_6_4_full
theorem DtrLemma22 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a + b) * (b + c) * (c + a) = (a + b + c) * (a * b + b * c + c * a) - a * b * c := by
  ring
theorem DtrGoal (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a + b) * (b + c) * (c + a) ≥ 4 * (a + b + c - 1) := by
  have h1 : 3 * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have h2 : 3 * (a + b + c) ≤ (a * b + b * c + c * a) ^ 2 := by
    nlinarith [sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a),
      sq_nonneg (c * a - a * b), habc]
  have hs : 0 < a + b + c := by positivity
  have hq : 0 < a * b + b * c + c * a := by positivity
  have h1sq := mul_le_mul h1 h1 (by positivity) (by positivity)
  have h2sq := mul_le_mul h2 h2 (by positivity) (by positivity)
  have hscube : 27 ≤ (a + b + c) ^ 3 := by
    have hd : 27 ≤ (a + b + c) ^ 4 / (a + b + c) :=
      (le_div_iff₀ hs).2 (by nlinarith [h1sq, h2])
    have he : (a + b + c) ^ 4 / (a + b + c) = (a + b + c) ^ 3 := by
      field_simp
    rwa [he] at hd
  have hqcube : 27 ≤ (a * b + b * c + c * a) ^ 3 := by
    have hd : 27 ≤ (a * b + b * c + c * a) ^ 4 / (a * b + b * c + c * a) :=
      (le_div_iff₀ hq).2 (by nlinarith [h2sq, h1])
    have he : (a * b + b * c + c * a) ^ 4 / (a * b + b * c + c * a) =
        (a * b + b * c + c * a) ^ 3 := by
      field_simp
    rwa [he] at hd
  have hs3 : 3 ≤ a + b + c := by
    by_contra hn
    have hlt : a + b + c < 3 := lt_of_not_ge hn
    have hp := mul_nonneg (sub_nonneg.mpr hlt.le)
      (by positivity : 0 ≤ (a + b + c) ^ 2 + 3 * (a + b + c) + 9)
    nlinarith [hscube]
  have hq3 : 3 ≤ a * b + b * c + c * a := by
    by_contra hn
    have hlt : a * b + b * c + c * a < 3 := lt_of_not_ge hn
    have hp := mul_nonneg (sub_nonneg.mpr hlt.le)
      (by positivity : 0 ≤ (a * b + b * c + c * a) ^ 2 +
        3 * (a * b + b * c + c * a) + 9)
    nlinarith [hqcube]
  have hfinal : 4 * (a + b + c) - 3 ≤
      (a + b + c) * (a * b + b * c + c * a) := by
    have hm := mul_le_mul_of_nonneg_left hq3 hs.le
    nlinarith
  rw [(@DtrLemma22 a b c ha hb hc habc), habc]
  linarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a + b) * (b + c) * (c + a) ≥ 4 * (a + b + c - 1)) := @DtrGoal a b c ha hb hc habc
#print axioms DtrGoal
end S2Run_F0686_off4_6_4_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_off4_6_4_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0686_off4_6_4_full.DtrLemma22".toName]
  logInfo ("S2PASS/F0686_off4_6_4_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_off2_4_1_lemma
theorem DtrLemma41 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a + b + c) ^ 2 ≥ 3 * (a * b + b * c + c * a) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a + b + c) ^ 2 ≥ 3 * (a * b + b * c + c * a)) := @DtrLemma41 a b c ha hb hc habc
#print axioms DtrLemma41
end S2Run_F0686_off2_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_off2_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_off2_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_off2_4_2_lemma
theorem DtrLemma42 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c) := by
  have h : a * b * c * (a + b + c) = a + b + c := by
    rw [habc]
    ring
  nlinarith [sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b)]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c)) := @DtrLemma42 a b c ha hb hc habc
#print axioms DtrLemma42
end S2Run_F0686_off2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_off2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_off2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_off2_5_1_lemma
theorem DtrLemma51 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a + b + c) * (a * b + b * c + c * a) ≥ 9 := by
  have hs2 : (a + b + c) ^ 2 ≥ 3 * (a * b + b * c + c * a) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hq2 : (a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c) := by
    have h := congrArg (fun x : ℝ => x * (a + b + c)) habc
    nlinarith [sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b)]
  have hspos : 0 < a + b + c := by positivity
  have hqpos : 0 < a * b + b * c + c * a := by positivity
  have h1 := mul_nonneg (sub_nonneg.mpr hs2) (sub_nonneg.mpr hq2)
  have h2 : 3 * (a + b + c) * (a * b + b * c + c * a) ≤
      (a + b + c) ^ 2 * (a * b + b * c + c * a) ^ 2 := by nlinarith
  have h3 : 0 < (a + b + c) * (a * b + b * c + c * a) := mul_pos hspos hqpos
  nlinarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a + b + c) * (a * b + b * c + c * a) ≥ 9) := @DtrLemma51 a b c ha hb hc habc
#print axioms DtrLemma51
end S2Run_F0686_off2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_off2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_off2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_off2_5_1_full
theorem DtrLemma22 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a + b) * (b + c) * (c + a) = (a + b + c) * (a * b + b * c + c * a) - a * b * c := by
  ring
theorem DtrGoal (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a + b) * (b + c) * (c + a) ≥ 4 * (a + b + c - 1) := by
  have hs2 : (a + b + c) ^ 2 ≥ 3 * (a * b + b * c + c * a) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hq2 : (a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c) := by
    have h := congrArg (fun x : ℝ => x * (a + b + c)) habc
    nlinarith [sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b)]
  have hspos : 0 < a + b + c := by positivity
  have hqpos : 0 < a * b + b * c + c * a := by positivity
  have hsq : 9 ≤ (a + b + c) * (a * b + b * c + c * a) := by
    have h1 := mul_nonneg (sub_nonneg.mpr hs2) (sub_nonneg.mpr hq2)
    nlinarith
  have hs : 3 ≤ a + b + c := by
    have h := mul_nonneg (sq_nonneg (a + b + c)) (sub_nonneg.mpr hs2)
    nlinarith
  have hq : 3 ≤ a * b + b * c + c * a := by
    nlinarith [sq_nonneg (a * b + b * c + c * a - 3)]
  have hfinal : 3 * (a + b + c) ≤ (a + b + c) * (a * b + b * c + c * a) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hq)]
  rw [(@DtrLemma22 a b c ha hb hc habc)]
  nlinarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a + b) * (b + c) * (c + a) ≥ 4 * (a + b + c - 1)) := @DtrGoal a b c ha hb hc habc
#print axioms DtrGoal
end S2Run_F0686_off2_5_1_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_off2_5_1_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0686_off2_5_1_full.DtrLemma22".toName]
  logInfo ("S2PASS/F0686_off2_5_1_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_off2_5_3_lemma
theorem DtrLemma53 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c) * (a * b * c) := by
  nlinarith [sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a),
    sq_nonneg (c * a - a * b)]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c) * (a * b * c)) := @DtrLemma53 a b c ha hb hc habc
#print axioms DtrLemma53
end S2Run_F0686_off2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_off2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_off2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_off2_6_1_lemma
theorem DtrLemma61 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c) := by
  have h := congrArg (fun x : ℝ => x * (a + b + c)) habc
  nlinarith [sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b)]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c)) := @DtrLemma61 a b c ha hb hc habc
#print axioms DtrLemma61
end S2Run_F0686_off2_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_off2_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_off2_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_off2_6_4_lemma
theorem DtrLemma64 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x * y * z = 1 → 3 ≤ x + y + z := by
  intro x y z hx hy hz hxyz
  have h1 : 0 ≤ (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by
    positivity
  have h2 : 0 ≤ z * (x - y) ^ 2 + x * (y - z) ^ 2 + y * (z - x) ^ 2 := by
    positivity
  have hcube : 27 ≤ (x + y + z) ^ 3 := by
    nlinarith
  have hpos : 0 < x + y + z := by positivity
  by_contra h
  have hlt : x + y + z < 3 := lt_of_not_ge h
  have hp : 0 < (x + y + z) ^ 2 + 3 * (x + y + z) + 9 := by nlinarith
  nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hp]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x * y * z = 1 → 3 ≤ x + y + z) := @DtrLemma64 a b c ha hb hc habc
#print axioms DtrLemma64
end S2Run_F0686_off2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_off2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_off2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_on2_4_2_lemma
theorem DtrLemma42 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c) := by
  nlinarith [sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b)]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c)) := @DtrLemma42 a b c ha hb hc habc
#print axioms DtrLemma42
end S2Run_F0686_on2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_on2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_on2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_on2_5_3_lemma
theorem DtrLemma53 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c) := by
  nlinarith [sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b)]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c)) := @DtrLemma53 a b c ha hb hc habc
#print axioms DtrLemma53
end S2Run_F0686_on2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_on2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_on2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_on2_6_1_lemma
theorem DtrLemma61 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a * b + b * c + c * a - 3) ^ 2 * (a * b + b * c + c * a + 3) ≥ 0 := by
  exact mul_nonneg (sq_nonneg _) (by positivity)
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a * b + b * c + c * a - 3) ^ 2 * (a * b + b * c + c * a + 3) ≥ 0) := @DtrLemma61 a b c ha hb hc habc
#print axioms DtrLemma61
end S2Run_F0686_on2_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_on2_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_on2_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_on4_4_2_lemma
theorem DtrLemma42 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a + b + c) * (a + b + c) ≥ 3 * (a * b + b * c + c * a) ∧ (a * b + b * c + c * a) * (a * b + b * c + c * a) ≥ 3 * (a + b + c) := by
  have h1 : 0 ≤ (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by positivity
  have h2 : 0 ≤ (a * b - b * c) ^ 2 + (b * c - c * a) ^ 2 + (c * a - a * b) ^ 2 := by positivity
  constructor <;> nlinarith [h1, h2, habc]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a + b + c) * (a + b + c) ≥ 3 * (a * b + b * c + c * a) ∧ (a * b + b * c + c * a) * (a * b + b * c + c * a) ≥ 3 * (a + b + c)) := @DtrLemma42 a b c ha hb hc habc
#print axioms DtrLemma42
end S2Run_F0686_on4_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_on4_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_on4_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_on4_4_3_lemma
theorem DtrLemma43 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c) := by
  have h : 0 ≤ (a * b - b * c) ^ 2 + (b * c - c * a) ^ 2 + (c * a - a * b) ^ 2 := by positivity
  nlinarith [habc]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c)) := @DtrLemma43 a b c ha hb hc habc
#print axioms DtrLemma43
end S2Run_F0686_on4_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_on4_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_on4_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_on4_4_4_lemma
theorem DtrLemma44 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c) := by
  have h : (a * b) * (b * c) + (b * c) * (c * a) + (c * a) * (a * b) = a + b + c := by
    nlinarith [habc]
  nlinarith [sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b)]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c)) := @DtrLemma44 a b c ha hb hc habc
#print axioms DtrLemma44
end S2Run_F0686_on4_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_on4_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_on4_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_on4_5_2_lemma
theorem DtrLemma52 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : 9 ≤ (a + b + c) * (a * b + b * c + c * a) := by
  set s := a + b + c
  set q := a * b + b * c + c * a
  have hs : 0 < s := by dsimp [s]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have h1 : 3 * q ≤ s * s := by
    have h : 0 ≤ (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by positivity
    dsimp [s, q]
    nlinarith [h]
  have h2 : 3 * s ≤ q * q := by
    have h : 0 ≤ (a * b - b * c) ^ 2 + (b * c - c * a) ^ 2 + (c * a - a * b) ^ 2 := by positivity
    dsimp [s, q]
    nlinarith [h, habc]
  have h := mul_le_mul h1 h2 (by positivity) (by positivity)
  have hsq : 9 ≤ s * q := by nlinarith [h]
  have hs3 : 27 ≤ s ^ 3 := by nlinarith [h, hsq]
  have hsge : 3 ≤ s := by
    by_contra hn
    have hlt : s < 3 := lt_of_not_ge hn
    have hp : 0 ≤ (3 - s) * (s * s + 3 * s + 9) :=
      mul_nonneg (by linarith) (by nlinarith [sq_nonneg s])
    nlinarith [hp]
  have hm := mul_le_mul_of_nonneg_left hsq hs.le
  nlinarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (9 ≤ (a + b + c) * (a * b + b * c + c * a)) := @DtrLemma52 a b c ha hb hc habc
#print axioms DtrLemma52
end S2Run_F0686_on4_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_on4_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_on4_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_on4_5_2_full
theorem DtrLemma22 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a + b) * (b + c) * (c + a) = (a + b + c) * (a * b + b * c + c * a) - a * b * c := by
  ring
theorem DtrGoal (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a + b) * (b + c) * (c + a) ≥ 4 * (a + b + c - 1) := by
  set s := a + b + c
  set q := a * b + b * c + c * a
  have hs : 0 < s := by dsimp [s]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have h1 : 3 * q ≤ s * s := by
    have h : 0 ≤ (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by positivity
    dsimp [s, q]
    nlinarith [h]
  have h2 : 3 * s ≤ q * q := by
    have h : 0 ≤ (a * b - b * c) ^ 2 + (b * c - c * a) ^ 2 + (c * a - a * b) ^ 2 := by positivity
    dsimp [s, q]
    nlinarith [h, habc]
  have h := mul_le_mul h1 h2 (by positivity) (by positivity)
  have hsq : 9 ≤ s * q := by nlinarith [h]
  have hs3 : 27 ≤ s ^ 3 := by nlinarith [h, hsq]
  have hsge : 3 ≤ s := by
    by_contra hn
    have hlt : s < 3 := lt_of_not_ge hn
    have hp : 0 ≤ (3 - s) * (s * s + 3 * s + 9) :=
      mul_nonneg (by linarith) (by nlinarith [sq_nonneg s])
    nlinarith [hp]
  have hm := mul_le_mul_of_nonneg_left hsq hs.le
  have hfinal : 4 * s - 3 ≤ s * q := by nlinarith
  rw [(@DtrLemma22 a b c ha hb hc habc)]
  dsimp [s, q]
  nlinarith [hfinal]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a + b) * (b + c) * (c + a) ≥ 4 * (a + b + c - 1)) := @DtrGoal a b c ha hb hc habc
#print axioms DtrGoal
end S2Run_F0686_on4_5_2_full
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_on4_5_2_full.DtrGoal".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0686_on4_5_2_full.DtrLemma22".toName]
  logInfo ("S2PASS/F0686_on4_5_2_full/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_on4_5_4_lemma
theorem DtrLemma54 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : 3 ≤ a + b + c := by
  have h := Real.geom_mean_le_arith_mean3_weighted
    (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    ha.le hb.le hc.le
    (show (1 : ℝ) / 3 + 1 / 3 + 1 / 3 = 1 by norm_num)
  have hp : a ^ (1 / 3 : ℝ) * b ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ) = 1 := by
    rw [← Real.mul_rpow ha.le hb.le,
      ← Real.mul_rpow (mul_nonneg ha.le hb.le) hc.le, habc]
    norm_num
  rw [hp] at h
  norm_num at h
  linarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (3 ≤ a + b + c) := @DtrLemma54 a b c ha hb hc habc
#print axioms DtrLemma54
end S2Run_F0686_on4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_on4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_on4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_on4_6_1_lemma
theorem DtrLemma43 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c) := by
  have h : 0 ≤ (a * b - b * c) ^ 2 + (b * c - c * a) ^ 2 + (c * a - a * b) ^ 2 := by positivity
  nlinarith [habc]
theorem DtrLemma54 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : 3 ≤ a + b + c := by
  have h := Real.geom_mean_le_arith_mean3_weighted
    (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    ha.le hb.le hc.le
    (show (1 : ℝ) / 3 + 1 / 3 + 1 / 3 = 1 by norm_num)
  have hp : a ^ (1 / 3 : ℝ) * b ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ) = 1 := by
    rw [← Real.mul_rpow ha.le hb.le,
      ← Real.mul_rpow (mul_nonneg ha.le hb.le) hc.le, habc]
    norm_num
  rw [hp] at h
  norm_num at h
  linarith
theorem DtrLemma61 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : 3 ≤ a * b + b * c + c * a := by
  have hq : 0 < a * b + b * c + c * a := by positivity
  have h := (@DtrLemma43 a b c ha hb hc habc)
  have hs := (@DtrLemma54 a b c ha hb hc habc)
  nlinarith [sq_nonneg (a * b + b * c + c * a - 3)]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (3 ≤ a * b + b * c + c * a) := @DtrLemma61 a b c ha hb hc habc
#print axioms DtrLemma61
end S2Run_F0686_on4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_on4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0686_on4_6_1_lemma.DtrLemma43".toName,"S2Run_F0686_on4_6_1_lemma.DtrLemma54".toName]
  logInfo ("S2PASS/F0686_on4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_on4_6_4_lemma
theorem DtrLemma64 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a * b + b * c + c * a) ≥ 3 := by
  have hp : (a * b) ^ (1 / 3 : ℝ) * (b * c) ^ (1 / 3 : ℝ) * (c * a) ^ (1 / 3 : ℝ) = 1 := by
    rw [← Real.mul_rpow (mul_pos ha hb).le (mul_pos hb hc).le,
      ← Real.mul_rpow (mul_nonneg (mul_pos ha hb).le (mul_pos hb hc).le) (mul_pos hc ha).le]
    have he : (a * b) * (b * c) * (c * a) = 1 := by nlinarith [habc]
    rw [he]
    norm_num
  have h := Real.geom_mean_le_arith_mean3_weighted
    (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    (mul_pos ha hb).le (mul_pos hb hc).le (mul_pos hc ha).le
    (show (1 : ℝ) / 3 + 1 / 3 + 1 / 3 = 1 by norm_num)
  rw [hp] at h
  norm_num at h
  linarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a * b + b * c + c * a) ≥ 3) := @DtrLemma64 a b c ha hb hc habc
#print axioms DtrLemma64
end S2Run_F0686_on4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_on4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_on4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_on0_4_1_lemma
theorem DtrLemma41 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a * b - b * c) ^ 2 + (b * c - c * a) ^ 2 + (c * a - a * b) ^ 2 + 6 * (a + b + c) * (a * b * c - 1) = 2 * ((a * b + b * c + c * a) ^ 2 - 3 * (a + b + c)) := by
  ring
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a * b - b * c) ^ 2 + (b * c - c * a) ^ 2 + (c * a - a * b) ^ 2 + 6 * (a + b + c) * (a * b * c - 1) = 2 * ((a * b + b * c + c * a) ^ 2 - 3 * (a + b + c))) := @DtrLemma41 a b c ha hb hc habc
#print axioms DtrLemma41
end S2Run_F0686_on0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_on0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_on0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_on0_4_3_lemma
theorem DtrLemma43 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : 3 * (a + b + c) ^ 3 ≤ ((a + b + c) * (a * b + b * c + c * a)) ^ 2 := by
  let s := a + b + c
  let q := a * b + b * c + c * a
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hq : 3 * s ≤ q ^ 2 := by
    have h := sq_nonneg (a * b - b * c)
    have h' := sq_nonneg (b * c - c * a)
    have h'' := sq_nonneg (c * a - a * b)
    dsimp [s, q] at *
    nlinarith [habc]
  have h := mul_le_mul_of_nonneg_right hq (sq_nonneg s)
  dsimp [s, q] at *
  nlinarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (3 * (a + b + c) ^ 3 ≤ ((a + b + c) * (a * b + b * c + c * a)) ^ 2) := @DtrLemma43 a b c ha hb hc habc
#print axioms DtrLemma43
end S2Run_F0686_on0_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_on0_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_on0_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_on0_5_2_lemma
theorem DtrLemma52 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a + b + c) ^ 2 ≥ 3 * (a * b + b * c + c * a) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a + b + c) ^ 2 ≥ 3 * (a * b + b * c + c * a)) := @DtrLemma52 a b c ha hb hc habc
#print axioms DtrLemma52
end S2Run_F0686_on0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_on0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_on0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_on0_5_4_lemma
theorem DtrLemma54 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a * b * c - 1) ^ 2 ≥ 0 := by
  exact sq_nonneg (a * b * c - 1)
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a * b * c - 1) ^ 2 ≥ 0) := @DtrLemma54 a b c ha hb hc habc
#print axioms DtrLemma54
end S2Run_F0686_on0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_on0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_on0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_on0_6_2_lemma
theorem DtrLemma41 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a * b - b * c) ^ 2 + (b * c - c * a) ^ 2 + (c * a - a * b) ^ 2 + 6 * (a + b + c) * (a * b * c - 1) = 2 * ((a * b + b * c + c * a) ^ 2 - 3 * (a + b + c)) := by
  ring
theorem DtrLemma62 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c) := by
  nlinarith [(@DtrLemma41 a b c ha hb hc habc), habc, sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b)]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c)) := @DtrLemma62 a b c ha hb hc habc
#print axioms DtrLemma62
end S2Run_F0686_on0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_on0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0686_on0_6_2_lemma.DtrLemma41".toName]
  logInfo ("S2PASS/F0686_on0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_on0_6_4_lemma
theorem DtrLemma41 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a * b - b * c) ^ 2 + (b * c - c * a) ^ 2 + (c * a - a * b) ^ 2 + 6 * (a + b + c) * (a * b * c - 1) = 2 * ((a * b + b * c + c * a) ^ 2 - 3 * (a + b + c)) := by
  ring
theorem DtrLemma64 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : a * b * c = 1 → 3 * (a + b + c) ≤ (a * b + b * c + c * a) ^ 2 := by
  intro h
  have H := (@DtrLemma41 a b c ha hb hc habc)
  rw [h] at H
  nlinarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a * b * c = 1 → 3 * (a + b + c) ≤ (a * b + b * c + c * a) ^ 2) := @DtrLemma64 a b c ha hb hc habc
#print axioms DtrLemma64
end S2Run_F0686_on0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_on0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_F0686_on0_6_4_lemma.DtrLemma41".toName]
  logInfo ("S2PASS/F0686_on0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_off0_4_2_lemma
theorem DtrLemma42 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a + b + c) ^ 2 ≥ 3 * (a * b + b * c + c * a) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a + b + c) ^ 2 ≥ 3 * (a * b + b * c + c * a)) := @DtrLemma42 a b c ha hb hc habc
#print axioms DtrLemma42
end S2Run_F0686_off0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_off0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_off0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_off0_5_1_lemma
theorem DtrLemma51 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c) * (a * b * c) := by
  nlinarith [sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b)]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c) * (a * b * c)) := @DtrLemma51 a b c ha hb hc habc
#print axioms DtrLemma51
end S2Run_F0686_off0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_off0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_off0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_off0_5_2_lemma
theorem DtrLemma52 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a + b + c) ^ 2 ≥ 3 * (a * b + b * c + c * a) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a + b + c) ^ 2 ≥ 3 * (a * b + b * c + c * a)) := @DtrLemma52 a b c ha hb hc habc
#print axioms DtrLemma52
end S2Run_F0686_off0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_off0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_off0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_off0_6_2_lemma
theorem DtrLemma62 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c) := by
  have h : (a * b + b * c + c * a) ^ 2 ≥
      3 * (a + b + c) * (a * b * c) := by
    nlinarith [sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a),
      sq_nonneg (c * a - a * b)]
  simpa [habc] using h
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : ((a * b + b * c + c * a) ^ 2 ≥ 3 * (a + b + c)) := @DtrLemma62 a b c ha hb hc habc
#print axioms DtrLemma62
end S2Run_F0686_off0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_off0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_off0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0686_off0_6_4_lemma
theorem DtrLemma64 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : 3 * (a + b + c) ≤ (a * b + b * c + c * a) ^ 2 := by
  nlinarith [sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b)]
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (3 * (a + b + c) ≤ (a * b + b * c + c * a) ^ 2) := @DtrLemma64 a b c ha hb hc habc
#print axioms DtrLemma64
end S2Run_F0686_off0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0686_off0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0686_off0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0890_off0_6_1_lemma
theorem DtrLemma61 (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : -16 / 3 ≠ (20 : ℝ) := by
  norm_num
example (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : (-16 / 3 ≠ (20 : ℝ)) := @DtrLemma61 f hf c
#print axioms DtrLemma61
end S2Run_F0890_off0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0890_off0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0890_off0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0890_off4_6_4_lemma
theorem DtrLemma64 (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : ∀ x : ℝ, -(x - 20) + -(x + 18) = x + 60 → x = -58 / 3 := by
  intro x hx
  ring_nf at hx
  linarith
example (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : (∀ x : ℝ, -(x - 20) + -(x + 18) = x + 60 → x = -58 / 3) := @DtrLemma64 f hf c
#print axioms DtrLemma64
end S2Run_F0890_off4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0890_off4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0890_off4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0890_on0_5_1_lemma
theorem DtrLemma51 (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : ∀ x : ℝ, x + 18 ≤ abs (x - 20) + abs (x + 18) := by
  intro x
  by_cases h : x ≤ 20
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [le_abs_self (x + 18)]
  · rw [abs_of_nonneg (by linarith : 0 ≤ x - 20),
      abs_of_nonneg (by linarith : 0 ≤ x + 18)]
    linarith
example (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : (∀ x : ℝ, x + 18 ≤ abs (x - 20) + abs (x + 18)) := @DtrLemma51 f hf c
#print axioms DtrLemma51
end S2Run_F0890_on0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0890_on0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0890_on0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0890_on0_5_2_lemma
theorem DtrLemma52 (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : ∀ x : ℝ, abs (x - 20) + abs (x + 18) ≥ 38 := by
  intro x
  have h₁ : 20 - x ≤ abs (x - 20) := by
    simpa using neg_le_abs (x - 20)
  have h₂ : x + 18 ≤ abs (x + 18) := le_abs_self (x + 18)
  linarith
example (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : (∀ x : ℝ, abs (x - 20) + abs (x + 18) ≥ 38) := @DtrLemma52 f hf c
#print axioms DtrLemma52
end S2Run_F0890_on0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0890_on0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0890_on0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0890_on3_6_4_lemma
theorem DtrLemma64 (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : ∀ x : ℝ, -18 ≤ x → x ≤ 20 → |x - 20| + |x + 18| = 38 := by
  intro x h1 h2
  rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonneg (by linarith : 0 ≤ x + 18)]
  ring
example (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : (∀ x : ℝ, -18 ≤ x → x ≤ 20 → |x - 20| + |x + 18| = 38) := @DtrLemma64 f hf c
#print axioms DtrLemma64
end S2Run_F0890_on3_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0890_on3_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0890_on3_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0890_on1_4_2_lemma
theorem DtrLemma42 (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : (60 : ℝ) = 18 → False := by
  norm_num
example (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : ((60 : ℝ) = 18 → False) := @DtrLemma42 f hf c
#print axioms DtrLemma42
end S2Run_F0890_on1_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0890_on1_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0890_on1_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0890_on1_5_1_lemma
theorem DtrLemma51 (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : (60 : ℝ) = 18 → False := by
  norm_num
example (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : ((60 : ℝ) = 18 → False) := @DtrLemma51 f hf c
#print axioms DtrLemma51
end S2Run_F0890_on1_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0890_on1_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0890_on1_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0890_on1_5_2_lemma
theorem DtrLemma52 (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : (60 : ℝ) = 18 → False := by
  norm_num
example (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : ((60 : ℝ) = 18 → False) := @DtrLemma52 f hf c
#print axioms DtrLemma52
end S2Run_F0890_on1_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0890_on1_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0890_on1_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0890_on1_5_3_lemma
theorem DtrLemma53 (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : (60 : ℝ) = 18 → False := by
  norm_num
example (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : ((60 : ℝ) = 18 → False) := @DtrLemma53 f hf c
#print axioms DtrLemma53
end S2Run_F0890_on1_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0890_on1_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0890_on1_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0890_on1_5_4_lemma
theorem DtrLemma54 (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : (20 : ℝ) = -16 → False := by
  norm_num
example (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : ((20 : ℝ) = -16 → False) := @DtrLemma54 f hf c
#print axioms DtrLemma54
end S2Run_F0890_on1_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0890_on1_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0890_on1_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0890_on1_6_1_lemma
theorem DtrLemma61 (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : (60 : ℝ) = 18 → False := by
  norm_num
example (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : ((60 : ℝ) = 18 → False) := @DtrLemma61 f hf c
#print axioms DtrLemma61
end S2Run_F0890_on1_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0890_on1_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0890_on1_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0890_on1_6_2_lemma
theorem DtrLemma62 (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : (60 : ℝ) = 18 → False := by
  norm_num
example (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : ((60 : ℝ) = 18 → False) := @DtrLemma62 f hf c
#print axioms DtrLemma62
end S2Run_F0890_on1_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0890_on1_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0890_on1_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0890_on1_6_3_lemma
theorem DtrLemma63 (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : (60 : ℝ) = 18 → False := by
  norm_num
example (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : ((60 : ℝ) = 18 → False) := @DtrLemma63 f hf c
#print axioms DtrLemma63
end S2Run_F0890_on1_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0890_on1_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0890_on1_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0890_on1_6_4_lemma
theorem DtrLemma64 (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : (20 : ℝ) = -16 → False := by
  norm_num
example (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : ((20 : ℝ) = -16 → False) := @DtrLemma64 f hf c
#print axioms DtrLemma64
end S2Run_F0890_on1_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0890_on1_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0890_on1_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F0890_off2_4_2_lemma
theorem DtrLemma42 (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : ∀ x : ℝ, abs (x - 20) + abs (x + 18) ≥ 38 ∧ abs (x - 20) + abs (x + 18) ≥ 2*x - 2 := by
  intro x
  constructor
  · have h₁ := le_abs_self (20 - x)
    have h₂ := le_abs_self (x + 18)
    rw [abs_sub_comm 20 x] at h₁
    linarith
  · have h₁ := le_abs_self (x - 20)
    have h₂ := le_abs_self (x + 18)
    linarith
example (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : (∀ x : ℝ, abs (x - 20) + abs (x + 18) ≥ 38 ∧ abs (x - 20) + abs (x + 18) ≥ 2*x - 2) := @DtrLemma42 f hf c
#print axioms DtrLemma42
end S2Run_F0890_off2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F0890_off2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F0890_off2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4755_off4_5_4_lemma
theorem DtrLemma54 (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : (4 : ZMod (4 * n + 1)) * (n : ZMod (4 * n + 1)) = -1 := by
  have hz : ((4 * n + 1 : ℕ) : ZMod (4 * n + 1)) = 0 := ZMod.natCast_self _
  push_cast at hz
  linear_combination hz
example (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : ((4 : ZMod (4 * n + 1)) * (n : ZMod (4 * n + 1)) = -1) := @DtrLemma54 n h h1
#print axioms DtrLemma54
end S2Run_F4755_off4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4755_off4_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4755_off4_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4755_on0_4_1_lemma
theorem DtrLemma41 (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : (4 : ZMod (4 * n + 1)) * (n : ZMod (4 * n + 1)) + 1 = 0 := by
  rw [show (4 : ZMod (4 * n + 1)) * (n : ZMod (4 * n + 1)) + 1 =
      ((4 * n + 1 : ℕ) : ZMod (4 * n + 1)) by push_cast; rfl]
  exact ZMod.natCast_self (4 * n + 1)
example (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : ((4 : ZMod (4 * n + 1)) * (n : ZMod (4 * n + 1)) + 1 = 0) := @DtrLemma41 n h h1
#print axioms DtrLemma41
end S2Run_F4755_on0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4755_on0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4755_on0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4755_on0_4_4_lemma
theorem DtrLemma44 (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : (4 : ℕ) ∣ 2 → False := by
  omega
example (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : ((4 : ℕ) ∣ 2 → False) := @DtrLemma44 n h h1
#print axioms DtrLemma44
end S2Run_F4755_on0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4755_on0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4755_on0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4755_on0_5_1_lemma
theorem DtrLemma51 (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : (4 : ZMod (4 * n + 1)) * (n : ZMod (4 * n + 1)) = -1 := by
  have hh : (4 : ZMod (4 * n + 1)) * (n : ZMod (4 * n + 1)) + 1 = 0 := by
    rw [show (4 : ZMod (4 * n + 1)) * (n : ZMod (4 * n + 1)) + 1 =
        ((4 * n + 1 : ℕ) : ZMod (4 * n + 1)) by push_cast; rfl]
    exact ZMod.natCast_self (4 * n + 1)
  linear_combination hh
example (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : ((4 : ZMod (4 * n + 1)) * (n : ZMod (4 * n + 1)) = -1) := @DtrLemma51 n h h1
#print axioms DtrLemma51
end S2Run_F4755_on0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4755_on0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4755_on0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4755_on0_5_2_lemma
theorem DtrLemma52 (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : ((4 * n : ℕ) : ZMod (4 * n + 1)) = -1 := by
  have hh := ZMod.natCast_self (4 * n + 1)
  push_cast at hh ⊢
  linear_combination hh
example (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : (((4 * n : ℕ) : ZMod (4 * n + 1)) = -1) := @DtrLemma52 n h h1
#print axioms DtrLemma52
end S2Run_F4755_on0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4755_on0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4755_on0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4755_on0_5_3_lemma
theorem DtrLemma53 (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : (4 : ZMod (4 * n + 1)) * (n : ZMod (4 * n + 1)) = -1 := by
  have hz : (((4 * n + 1 : ℕ)) : ZMod (4 * n + 1)) = 0 := by simp
  push_cast at hz
  exact eq_neg_of_add_eq_zero_left hz
example (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : ((4 : ZMod (4 * n + 1)) * (n : ZMod (4 * n + 1)) = -1) := @DtrLemma53 n h h1
#print axioms DtrLemma53
end S2Run_F4755_on0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4755_on0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4755_on0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4755_on0_5_4_lemma
theorem DtrLemma54 (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : (4 : ℕ) ∣ 2 → False := by
  omega
example (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : ((4 : ℕ) ∣ 2 → False) := @DtrLemma54 n h h1
#print axioms DtrLemma54
end S2Run_F4755_on0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4755_on0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4755_on0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4755_on0_6_2_lemma
theorem DtrLemma62 (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : ((4 * n : ℕ) : ZMod (4 * n + 1)) ^ (2 * n) = 1 := by
  letI : Fact (4 * n + 1).Prime := ⟨h1⟩
  have hc : ((4 * n : ℕ) : ZMod (4 * n + 1)) = -1 := by
    have hh := ZMod.natCast_self (4 * n + 1)
    push_cast at hh ⊢
    linear_combination hh
  rw [hc]
  norm_num [pow_mul]
example (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : (((4 * n : ℕ) : ZMod (4 * n + 1)) ^ (2 * n) = 1) := @DtrLemma62 n h h1
#print axioms DtrLemma62
end S2Run_F4755_on0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4755_on0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4755_on0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4755_on0_6_3_lemma
theorem DtrLemma63 (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : (4 : ZMod (4 * n + 1)) ^ (2 * n) * (n : ZMod (4 * n + 1)) ^ (2 * n) = 1 := by
  let p := 4 * n + 1
  have h4n : (4 : ZMod p) * (n : ZMod p) = -1 := by
    have hz : (((4 * n + 1 : ℕ)) : ZMod p) = 0 := by simp
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  calc
    (4 : ZMod p) ^ (2 * n) * (n : ZMod p) ^ (2 * n) =
        ((4 : ZMod p) * (n : ZMod p)) ^ (2 * n) := (mul_pow _ _ _).symm
    _ = (-1) ^ (2 * n) := by rw [h4n]
    _ = 1 := by simp [pow_mul]
example (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : ((4 : ZMod (4 * n + 1)) ^ (2 * n) * (n : ZMod (4 * n + 1)) ^ (2 * n) = 1) := @DtrLemma63 n h h1
#print axioms DtrLemma63
end S2Run_F4755_on0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4755_on0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4755_on0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4755_on4_6_2_lemma
theorem DtrLemma62 (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : ((4 : ZMod (4 * n + 1)) * (n : ZMod (4 * n + 1))) ^ (2 * n) = 1 := by
  let p := 4 * n + 1
  haveI : Fact p.Prime := ⟨h1⟩
  have hz : ((4 * n + 1 : ℕ) : ZMod p) = 0 := by simp [p]
  push_cast at hz
  have he : (4 : ZMod p) * n = -1 := by linear_combination hz
  rw [he]
  simp [pow_mul]
example (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : (((4 : ZMod (4 * n + 1)) * (n : ZMod (4 * n + 1))) ^ (2 * n) = 1) := @DtrLemma62 n h h1
#print axioms DtrLemma62
end S2Run_F4755_on4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4755_on4_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4755_on4_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4755_on2_4_1_lemma
theorem DtrLemma41 (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : (4 : ZMod (4 * n + 1)) * (n : ZMod (4 * n + 1)) = -1 := by
  have hc : ((4 * n + 1 : ℕ) : ZMod (4 * n + 1)) = 0 := ZMod.natCast_self _
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hc
  linear_combination hc
example (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : ((4 : ZMod (4 * n + 1)) * (n : ZMod (4 * n + 1)) = -1) := @DtrLemma41 n h h1
#print axioms DtrLemma41
end S2Run_F4755_on2_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4755_on2_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4755_on2_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4755_on2_4_4_lemma
theorem DtrLemma44 (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : (7:ℕ) ^ 14 % 29 = 1 := by
  norm_num
example (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : ((7:ℕ) ^ 14 % 29 = 1) := @DtrLemma44 n h h1
#print axioms DtrLemma44
end S2Run_F4755_on2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4755_on2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4755_on2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4755_off2_5_2_lemma
theorem DtrLemma52 (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : (4 : ℕ) * n + 1 ∣ 2 → 4 * n + 1 ≤ 2 := by
  intro hd
  exact Nat.le_of_dvd (by norm_num) hd
example (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : ((4 : ℕ) * n + 1 ∣ 2 → 4 * n + 1 ≤ 2) := @DtrLemma52 n h h1
#print axioms DtrLemma52
end S2Run_F4755_off2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4755_off2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4755_off2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4755_off2_5_3_lemma
theorem DtrLemma53 (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : ∀ n : ℕ, 3 ≤ n → ((n ^ (2 * n) - 1 : ℕ) : ZMod (4 * n + 1)) = 0 → (4 * n + 1) ∣ (n ^ (2 * n) - 1) := by
  intro n hn hz
  exact (ZMod.natCast_eq_zero_iff _ _).mp hz
example (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : (∀ n : ℕ, 3 ≤ n → ((n ^ (2 * n) - 1 : ℕ) : ZMod (4 * n + 1)) = 0 → (4 * n + 1) ∣ (n ^ (2 * n) - 1)) := @DtrLemma53 n h h1
#print axioms DtrLemma53
end S2Run_F4755_off2_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4755_off2_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4755_off2_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4755_off0_4_2_lemma
theorem DtrLemma42 (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : ((4 * n : ℕ) : ZMod (4 * n + 1)) = -1 := by
  have hh := ZMod.natCast_self (4 * n + 1)
  push_cast at hh ⊢
  linear_combination hh
example (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : (((4 * n : ℕ) : ZMod (4 * n + 1)) = -1) := @DtrLemma42 n h h1
#print axioms DtrLemma42
end S2Run_F4755_off0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4755_off0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4755_off0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4755_off0_4_4_lemma
theorem DtrLemma44 (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : (4 : ℤ) ^ 2 = 16 := by
  norm_num
example (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : ((4 : ℤ) ^ 2 = 16) := @DtrLemma44 n h h1
#print axioms DtrLemma44
end S2Run_F4755_off0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4755_off0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4755_off0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4755_off0_5_1_lemma
theorem DtrLemma51 (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : (4 : ZMod (4 * n + 1)) * (n : ZMod (4 * n + 1)) = -1 := by
  have hc : (((4 * n + 1 : ℕ)) : ZMod (4 * n + 1)) = 0 := ZMod.natCast_self _
  have hh : (4 : ZMod (4 * n + 1)) * (n : ZMod (4 * n + 1)) + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hc
  linear_combination hh
example (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : ((4 : ZMod (4 * n + 1)) * (n : ZMod (4 * n + 1)) = -1) := @DtrLemma51 n h h1
#print axioms DtrLemma51
end S2Run_F4755_off0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4755_off0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4755_off0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4755_off0_5_2_lemma
theorem DtrLemma52 (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : ((4 * n : ℕ) : ZMod (4 * n + 1)) = -1 := by
  have hh := ZMod.natCast_self (4 * n + 1)
  push_cast at hh ⊢
  linear_combination hh
example (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : (((4 * n : ℕ) : ZMod (4 * n + 1)) = -1) := @DtrLemma52 n h h1
#print axioms DtrLemma52
end S2Run_F4755_off0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4755_off0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4755_off0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4755_off0_5_3_lemma
theorem DtrLemma53 (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : (4 : ZMod (4 * n + 1)) * (n : ZMod (4 * n + 1)) = -1 := by
  letI : Fact (Nat.Prime (4 * n + 1)) := ⟨h1⟩
  have hz : (((4 * n + 1 : ℕ)) : ZMod (4 * n + 1)) = 0 := by simp
  push_cast at hz
  linear_combination hz
example (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : ((4 : ZMod (4 * n + 1)) * (n : ZMod (4 * n + 1)) = -1) := @DtrLemma53 n h h1
#print axioms DtrLemma53
end S2Run_F4755_off0_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4755_off0_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4755_off0_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4755_off0_5_4_lemma
theorem DtrLemma54 (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : (4 : ℤ) ^ 2 = 16 := by
  norm_num
example (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : ((4 : ℤ) ^ 2 = 16) := @DtrLemma54 n h h1
#print axioms DtrLemma54
end S2Run_F4755_off0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4755_off0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4755_off0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4755_off0_6_1_lemma
theorem DtrLemma61 (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : (4 : ZMod (4 * n + 1)) * (n : ZMod (4 * n + 1)) = -1 := by
  let p := 4 * n + 1
  have hc : ((4 * n + 1 : ℕ) : ZMod p) = 0 := ZMod.natCast_self _
  have hh : (4 : ZMod p) * (n : ZMod p) + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hc
  linear_combination hh
example (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : ((4 : ZMod (4 * n + 1)) * (n : ZMod (4 * n + 1)) = -1) := @DtrLemma61 n h h1
#print axioms DtrLemma61
end S2Run_F4755_off0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4755_off0_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4755_off0_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4755_off0_6_2_lemma
theorem DtrLemma62 (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : ((4 * n : ℕ) : ZMod (4 * n + 1)) = -1 := by
  have hh := ZMod.natCast_self (4 * n + 1)
  push_cast at hh ⊢
  linear_combination hh
example (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : (((4 * n : ℕ) : ZMod (4 * n + 1)) = -1) := @DtrLemma62 n h h1
#print axioms DtrLemma62
end S2Run_F4755_off0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4755_off0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4755_off0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4755_off0_6_3_lemma
theorem DtrLemma63 (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : (4 : ZMod (4 * n + 1)) * (n : ZMod (4 * n + 1)) = -1 := by
  have hz : (((4 * n + 1 : ℕ)) : ZMod (4 * n + 1)) = 0 := by simp
  push_cast at hz
  linear_combination hz
example (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : ((4 : ZMod (4 * n + 1)) * (n : ZMod (4 * n + 1)) = -1) := @DtrLemma63 n h h1
#print axioms DtrLemma63
end S2Run_F4755_off0_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4755_off0_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4755_off0_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4755_off0_6_4_lemma
theorem DtrLemma64 (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : (4 : ℤ) ^ 2 = 16 := by
  norm_num
example (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : ((4 : ℤ) ^ 2 = 16) := @DtrLemma64 n h h1
#print axioms DtrLemma64
end S2Run_F4755_off0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4755_off0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4755_off0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4755_on1_4_1_lemma
theorem DtrLemma41 (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : (4 : ZMod (4 * n + 1)) * (n : ZMod (4 * n + 1)) = -1 := by
  have hc := ZMod.natCast_self (4 * n + 1)
  push_cast at hc
  linear_combination hc
example (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : ((4 : ZMod (4 * n + 1)) * (n : ZMod (4 * n + 1)) = -1) := @DtrLemma41 n h h1
#print axioms DtrLemma41
end S2Run_F4755_on1_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4755_on1_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4755_on1_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_F4755_on1_6_2_lemma
theorem DtrLemma62 (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : (1 : ℕ) ≤ n ^ (2 * n) := by
  exact Nat.one_le_pow _ _ (by omega)
example (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : ((1 : ℕ) ≤ n ^ (2 * n)) := @DtrLemma62 n h h1
#print axioms DtrLemma62
end S2Run_F4755_on1_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_F4755_on1_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/F4755_on1_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_off4_4_3_lemma
theorem DtrLemma43 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := by
  intro x
  have h₁ := Real.cos_two_mul x
  have h₂ := Real.sin_sq x
  nlinarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1) := @DtrLemma43 S h₀
#print axioms DtrLemma43
end S2Run_M044_off4_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_off4_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_off4_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_off4_5_3_lemma
theorem DtrLemma21 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  intro x
  rw [Real.cos_two_mul, Real.cos_three_mul]
  constructor <;> intro h <;> nlinarith [h]
theorem DtrLemma53 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  exact (@DtrLemma21 S h₀)
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0) := @DtrLemma53 S h₀
#print axioms DtrLemma53
end S2Run_M044_off4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_off4_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M044_off4_5_3_lemma.DtrLemma21".toName]
  logInfo ("S2PASS/M044_off4_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_off4_6_1_lemma
theorem DtrLemma21 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  intro x
  rw [Real.cos_two_mul, Real.cos_three_mul]
  constructor <;> intro h <;> nlinarith [h]
theorem DtrLemma61 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  exact (@DtrLemma21 S h₀)
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0) := @DtrLemma61 S h₀
#print axioms DtrLemma61
end S2Run_M044_off4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_off4_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M044_off4_6_1_lemma.DtrLemma21".toName]
  logInfo ("S2PASS/M044_off4_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_off4_6_3_lemma
theorem DtrLemma63 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := by
  intro x
  have h₁ := Real.cos_two_mul x
  have h₂ := Real.sin_sq x
  nlinarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1) := @DtrLemma63 S h₀
#print axioms DtrLemma63
end S2Run_M044_off4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_off4_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_off4_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_on4_4_1_lemma
theorem DtrLemma41 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := by
  intro x
  exact Real.cos_two_mul x
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1) := @DtrLemma41 S h₀
#print axioms DtrLemma41
end S2Run_M044_on4_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_on4_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_on4_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_on4_6_4_lemma
theorem DtrLemma41 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := by
  intro x
  exact Real.cos_two_mul x
theorem DtrLemma64 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x = 0 ∨ Real.cos (2 * x) = 0 ∨ Real.cos (2 * x) = 1 / 2 → 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  intro x h
  have h₂ := (@DtrLemma41 S h₀) x
  rcases h with h | h | h
  · have hz : Real.cos x ^ 2 = 0 := by nlinarith
    rw [hz]
    ring
  · have hz : 2 * Real.cos x ^ 2 - 1 = 0 := by nlinarith
    rw [hz]
    ring
  · have hz : 4 * Real.cos x ^ 2 - 3 = 0 := by nlinarith
    rw [hz]
    ring
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x = 0 ∨ Real.cos (2 * x) = 0 ∨ Real.cos (2 * x) = 1 / 2 → 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0) := @DtrLemma64 S h₀
#print axioms DtrLemma64
end S2Run_M044_on4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_on4_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M044_on4_6_4_lemma.DtrLemma41".toName]
  logInfo ("S2PASS/M044_on4_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_off0_4_4_lemma
theorem DtrLemma44 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 = 3 / 4 ↔ Real.cos (2 * x) = 1 / 2 := by
  intro x
  rw [Real.cos_two_mul]
  constructor <;> intro h <;> nlinarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 = 3 / 4 ↔ Real.cos (2 * x) = 1 / 2) := @DtrLemma44 S h₀
#print axioms DtrLemma44
end S2Run_M044_off0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_off0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_off0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_off0_5_1_lemma
theorem DtrLemma51 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x = 0 ↔ ∃ m : ℤ, x = π / 2 + m * π := by
  intro x
  rw [Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    linarith
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    linarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x = 0 ↔ ∃ m : ℤ, x = π / 2 + m * π) := @DtrLemma51 S h₀
#print axioms DtrLemma51
end S2Run_M044_off0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_off0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_off0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_off0_5_2_lemma
theorem DtrLemma52 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 0 → Real.cos x ^ 2 = 1 / 2 := by
  intro x h
  have h2 := Real.cos_two_mul x
  nlinarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos (2 * x) = 0 → Real.cos x ^ 2 = 1 / 2) := @DtrLemma52 S h₀
#print axioms DtrLemma52
end S2Run_M044_off0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_off0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_off0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_off0_6_2_lemma
theorem DtrLemma62 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 0 ↔ ∃ m : ℤ, x = Real.pi / 4 + m * Real.pi / 2 := by
  intro x
  rw [Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    linarith
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    linarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos (2 * x) = 0 ↔ ∃ m : ℤ, x = Real.pi / 4 + m * Real.pi / 2) := @DtrLemma62 S h₀
#print axioms DtrLemma62
end S2Run_M044_off0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_off0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_off0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_on2_4_2_lemma
theorem DtrLemma42 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 0 → Real.cos x ^ 2 = 1 / 2 := by
  intro x h
  have h2 := Real.cos_two_mul x
  linarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos (2 * x) = 0 → Real.cos x ^ 2 = 1 / 2) := @DtrLemma42 S h₀
#print axioms DtrLemma42
end S2Run_M044_on2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_on2_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_on2_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_on2_5_2_lemma
theorem DtrLemma12 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 - 1 = 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) := by
  intro x
  have h2 : Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := Real.cos_two_mul x
  have h3 : Real.cos (3 * x) = 4 * Real.cos x ^ 3 - 3 * Real.cos x := Real.cos_three_mul x
  rw [h2, h3]
  ring
theorem DtrLemma52 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  intro x
  have h := (@DtrLemma12 S h₀) x
  constructor <;> intro hx <;> nlinarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0) := @DtrLemma52 S h₀
#print axioms DtrLemma52
end S2Run_M044_on2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_on2_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M044_on2_5_2_lemma.DtrLemma12".toName]
  logInfo ("S2PASS/M044_on2_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_on3_4_1_lemma
theorem DtrLemma41 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x = 0 ↔ ∃ m : ℤ, x = π / 2 + m * π := by
  intro x
  constructor
  · intro hx
    obtain ⟨m, hm⟩ := (Real.cos_eq_zero_iff).mp hx
    refine ⟨m, ?_⟩
    nlinarith [hm]
  · rintro ⟨m, rfl⟩
    simp [Real.cos_add_int_mul_pi]
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x = 0 ↔ ∃ m : ℤ, x = π / 2 + m * π) := @DtrLemma41 S h₀
#print axioms DtrLemma41
end S2Run_M044_on3_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_on3_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_on3_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_on3_4_3_lemma
theorem DtrLemma43 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 = 0 ↔ Real.cos x = 0 := by
  intro x
  constructor
  · intro h
    have hx : Real.cos x = 0 := by nlinarith [sq_nonneg (Real.cos x)]
    exact hx
  · intro h
    simp [h]
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 = 0 ↔ Real.cos x = 0) := @DtrLemma43 S h₀
#print axioms DtrLemma43
end S2Run_M044_on3_4_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_on3_4_3_lemma.DtrLemma43".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_on3_4_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_on3_5_1_lemma
theorem DtrLemma51 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 = 1 / 2 ↔ Real.cos (2 * x) = 0 := by
  intro x
  rw [Real.cos_two_mul]
  constructor <;> intro h <;> nlinarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 = 1 / 2 ↔ Real.cos (2 * x) = 0) := @DtrLemma51 S h₀
#print axioms DtrLemma51
end S2Run_M044_on3_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_on3_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_on3_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_on3_5_2_lemma
theorem DtrLemma52 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := by
  exact Real.cos_two_mul
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1) := @DtrLemma52 S h₀
#print axioms DtrLemma52
end S2Run_M044_on3_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_on3_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_on3_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_on3_5_4_lemma
theorem DtrLemma41 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x = 0 ↔ ∃ m : ℤ, x = π / 2 + m * π := by
  intro x
  constructor
  · intro hx
    obtain ⟨m, hm⟩ := (Real.cos_eq_zero_iff).mp hx
    refine ⟨m, ?_⟩
    nlinarith [hm]
  · rintro ⟨m, rfl⟩
    simp [Real.cos_add_int_mul_pi]
theorem DtrLemma54 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 0 ↔ ∃ m : ℤ, x = π / 4 + m * π / 2 := by
  intro x
  rw [(@DtrLemma41 S h₀)]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    linarith
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    linarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos (2 * x) = 0 ↔ ∃ m : ℤ, x = π / 4 + m * π / 2) := @DtrLemma54 S h₀
#print axioms DtrLemma54
end S2Run_M044_on3_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_on3_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M044_on3_5_4_lemma.DtrLemma41".toName]
  logInfo ("S2PASS/M044_on3_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_on0_4_1_lemma
theorem DtrLemma41 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 = 1 / 2 ↔ Real.cos (2 * x) = 0 := by
  intro x
  rw [Real.cos_two_mul]
  constructor <;> intro h <;> nlinarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 = 1 / 2 ↔ Real.cos (2 * x) = 0) := @DtrLemma41 S h₀
#print axioms DtrLemma41
end S2Run_M044_on0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_on0_4_1_lemma.DtrLemma41".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_on0_4_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_on0_4_4_lemma
theorem DtrLemma21 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  intro x
  rw [Real.cos_two_mul, Real.cos_three_mul]
  constructor <;> intro h <;> nlinarith [h]
theorem DtrLemma44 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  exact (@DtrLemma21 S h₀)
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0) := @DtrLemma44 S h₀
#print axioms DtrLemma44
end S2Run_M044_on0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_on0_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M044_on0_4_4_lemma.DtrLemma21".toName]
  logInfo ("S2PASS/M044_on0_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_on0_5_1_lemma
theorem DtrLemma51 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 = 3 / 4 ↔ Real.cos (2 * x) = 1 / 2 := by
  intro x
  rw [Real.cos_two_mul]
  constructor <;> intro h <;> nlinarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 = 3 / 4 ↔ Real.cos (2 * x) = 1 / 2) := @DtrLemma51 S h₀
#print axioms DtrLemma51
end S2Run_M044_on0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_on0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_on0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_on0_5_4_lemma
theorem DtrLemma54 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ (a : ℝ) (m : ℤ), Real.cos (a + (m : ℝ) * Real.pi / 2) ^ 2 = Real.cos (a + (m : ℝ) * Real.pi / 2) ^ 2 := by
  intro a m; rfl
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ (a : ℝ) (m : ℤ), Real.cos (a + (m : ℝ) * Real.pi / 2) ^ 2 = Real.cos (a + (m : ℝ) * Real.pi / 2) ^ 2) := @DtrLemma54 S h₀
#print axioms DtrLemma54
end S2Run_M044_on0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_on0_5_4_lemma.DtrLemma54".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_on0_5_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_on0_6_2_lemma
theorem DtrLemma32 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 0 → Real.cos x ^ 2 = 1 / 2 := by
  intro x h
  rw [Real.cos_two_mul] at h
  linarith
theorem DtrLemma62 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 0 → Real.cos x ^ 2 = 1 / 2 := by
  exact (@DtrLemma32 S h₀)
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos (2 * x) = 0 → Real.cos x ^ 2 = 1 / 2) := @DtrLemma62 S h₀
#print axioms DtrLemma62
end S2Run_M044_on0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_on0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M044_on0_6_2_lemma.DtrLemma32".toName]
  logInfo ("S2PASS/M044_on0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_on0_6_4_lemma
theorem DtrLemma21 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  intro x
  rw [Real.cos_two_mul, Real.cos_three_mul]
  constructor <;> intro h <;> nlinarith [h]
theorem DtrLemma44 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  exact (@DtrLemma21 S h₀)
theorem DtrLemma64 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  exact (@DtrLemma44 S h₀)
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0) := @DtrLemma64 S h₀
#print axioms DtrLemma64
end S2Run_M044_on0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_on0_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M044_on0_6_4_lemma.DtrLemma21".toName,"S2Run_M044_on0_6_4_lemma.DtrLemma44".toName]
  logInfo ("S2PASS/M044_on0_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_on1_4_4_lemma
theorem DtrLemma44 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 = 1 / 2 ↔ Real.cos (2 * x) = 0 := by
  intro x
  rw [Real.cos_two_mul]
  constructor <;> intro h <;> nlinarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 = 1 / 2 ↔ Real.cos (2 * x) = 0) := @DtrLemma44 S h₀
#print axioms DtrLemma44
end S2Run_M044_on1_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_on1_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_on1_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_on1_5_2_lemma
theorem DtrLemma52 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 = 3 / 4 → Real.cos (2 * x) = 1 / 2 := by
  intro x h
  rw [Real.cos_two_mul x]
  nlinarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 = 3 / 4 → Real.cos (2 * x) = 1 / 2) := @DtrLemma52 S h₀
#print axioms DtrLemma52
end S2Run_M044_on1_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_on1_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_on1_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_on1_5_3_lemma
theorem DtrLemma53 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) = 0 → Real.cos x = 0 ∨ Real.cos x ^ 2 = 3 / 4 := by
  intro x h
  rcases mul_eq_zero.mp h with h | h
  · left
    nlinarith [sq_nonneg (Real.cos x)]
  · right
    nlinarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) = 0 → Real.cos x = 0 ∨ Real.cos x ^ 2 = 3 / 4) := @DtrLemma53 S h₀
#print axioms DtrLemma53
end S2Run_M044_on1_5_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_on1_5_3_lemma.DtrLemma53".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_on1_5_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_on1_6_2_lemma
theorem DtrLemma62 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 1 / 2 → Real.cos x ^ 2 = 3 / 4 := by
  intro x h
  have hd := Real.cos_two_mul x
  nlinarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos (2 * x) = 1 / 2 → Real.cos x ^ 2 = 3 / 4) := @DtrLemma62 S h₀
#print axioms DtrLemma62
end S2Run_M044_on1_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_on1_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_on1_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_on1_6_4_lemma
theorem DtrLemma64 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 = 1 / 2 ↔ Real.cos (2 * x) = 0 := by
  intro x
  rw [Real.cos_two_mul]
  constructor <;> intro h <;> nlinarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 = 1 / 2 ↔ Real.cos (2 * x) = 0) := @DtrLemma64 S h₀
#print axioms DtrLemma64
end S2Run_M044_on1_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_on1_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_on1_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_off2_4_4_lemma
theorem DtrLemma44 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := by
  exact Real.cos_two_mul
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1) := @DtrLemma44 S h₀
#print axioms DtrLemma44
end S2Run_M044_off2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_off2_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_off2_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_off2_5_1_lemma
theorem DtrLemma51 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x = 0 ↔ ∃ m : ℤ, x = π / 2 + m * π := by
  intro x
  rw [Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, by linarith⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, by linarith⟩
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x = 0 ↔ ∃ m : ℤ, x = π / 2 + m * π) := @DtrLemma51 S h₀
#print axioms DtrLemma51
end S2Run_M044_off2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_off2_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_off2_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_off2_6_2_lemma
theorem DtrLemma62 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 0 → Real.cos x ^ 2 = 1 / 2 := by
  intro x h
  have h2 := Real.cos_two_mul x
  nlinarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos (2 * x) = 0 → Real.cos x ^ 2 = 1 / 2) := @DtrLemma62 S h₀
#print axioms DtrLemma62
end S2Run_M044_off2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_off2_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_off2_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_off2_6_4_lemma
theorem DtrLemma64 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, 4 * Real.cos x ^ 2 - 3 = 0 → Real.cos (2 * x) = 1 / 2 := by
  intro x h
  rw [Real.cos_two_mul]
  nlinarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, 4 * Real.cos x ^ 2 - 3 = 0 → Real.cos (2 * x) = 1 / 2) := @DtrLemma64 S h₀
#print axioms DtrLemma64
end S2Run_M044_off2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_off2_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_off2_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron1_4_2_lemma
theorem DtrLemma42 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 0 → Real.cos x ^ 2 = 1 / 2 := by
  intro x h
  rw [Real.cos_two_mul] at h
  nlinarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos (2 * x) = 0 → Real.cos x ^ 2 = 1 / 2) := @DtrLemma42 S h₀
#print axioms DtrLemma42
end S2Run_M044_ron1_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron1_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_ron1_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron1_4_4_lemma
theorem DtrLemma44 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x = 0 → ∃ m : ℤ, x = π / 2 + m * π := by
  intro x hx
  obtain ⟨m, hm⟩ := (Real.cos_eq_zero_iff).mp hx
  refine ⟨m, ?_⟩
  linarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x = 0 → ∃ m : ℤ, x = π / 2 + m * π) := @DtrLemma44 S h₀
#print axioms DtrLemma44
end S2Run_M044_ron1_4_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron1_4_4_lemma.DtrLemma44".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_ron1_4_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron1_5_2_lemma
theorem DtrLemma12 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 - 1 = 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) := by
  intro x
  have h2 : Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := Real.cos_two_mul x
  have h3 : Real.cos (3 * x) = 4 * Real.cos x ^ 3 - 3 * Real.cos x := Real.cos_three_mul x
  rw [h2, h3]
  ring
theorem DtrLemma52 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  intro x
  have h := (@DtrLemma12 S h₀) x
  constructor <;> intro hh <;> nlinarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0) := @DtrLemma52 S h₀
#print axioms DtrLemma52
end S2Run_M044_ron1_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron1_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M044_ron1_5_2_lemma.DtrLemma12".toName]
  logInfo ("S2PASS/M044_ron1_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron1_6_1_lemma
theorem DtrLemma61 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 = 3 / 4 → Real.cos (2 * x) = 1 / 2 := by
  intro x h
  rw [Real.cos_two_mul]
  nlinarith [h]
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 = 3 / 4 → Real.cos (2 * x) = 1 / 2) := @DtrLemma61 S h₀
#print axioms DtrLemma61
end S2Run_M044_ron1_6_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron1_6_1_lemma.DtrLemma61".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_ron1_6_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron1_6_2_lemma
theorem DtrLemma62 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 1 / 2 → 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  intro x h
  have hs : Real.cos x ^ 2 = 3 / 4 := by
    rw [Real.cos_two_mul] at h
    nlinarith
  rw [hs]
  ring
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos (2 * x) = 1 / 2 → 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0) := @DtrLemma62 S h₀
#print axioms DtrLemma62
end S2Run_M044_ron1_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron1_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_ron1_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron1_6_3_lemma
theorem DtrLemma63 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 = 0 → Real.cos x = 0 := by
  intro x h
  exact sq_eq_zero_iff.mp h
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 = 0 → Real.cos x = 0) := @DtrLemma63 S h₀
#print axioms DtrLemma63
end S2Run_M044_ron1_6_3_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron1_6_3_lemma.DtrLemma63".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_ron1_6_3_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron1_6_4_lemma
theorem DtrLemma64 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 = 3 / 4 → Real.cos (2 * x) = 1 / 2 := by
  intro x h
  rw [Real.cos_two_mul]
  nlinarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 = 3 / 4 → Real.cos (2 * x) = 1 / 2) := @DtrLemma64 S h₀
#print axioms DtrLemma64
end S2Run_M044_ron1_6_4_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron1_6_4_lemma.DtrLemma64".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_ron1_6_4_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron0_4_2_lemma
theorem DtrLemma12 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 - 1 = 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) := by
  intro x
  have h2 : Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := Real.cos_two_mul x
  have h3 : Real.cos (3 * x) = 4 * Real.cos x ^ 3 - 3 * Real.cos x := Real.cos_three_mul x
  rw [h2, h3]
  ring
theorem DtrLemma42 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  intro x
  have h := (@DtrLemma12 S h₀) x
  constructor <;> intro hx <;> nlinarith [h]
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0) := @DtrLemma42 S h₀
#print axioms DtrLemma42
end S2Run_M044_ron0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron0_4_2_lemma.DtrLemma42".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M044_ron0_4_2_lemma.DtrLemma12".toName]
  logInfo ("S2PASS/M044_ron0_4_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron0_5_1_lemma
theorem DtrLemma21 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  intro x
  rw [Real.cos_two_mul, Real.cos_three_mul]
  constructor <;> intro h <;> nlinarith [h]
theorem DtrLemma51 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0 := by
  exact (@DtrLemma21 S h₀)
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 ↔ 2 * Real.cos x ^ 2 * (4 * Real.cos x ^ 2 - 3) * (2 * Real.cos x ^ 2 - 1) = 0) := @DtrLemma51 S h₀
#print axioms DtrLemma51
end S2Run_M044_ron0_5_1_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron0_5_1_lemma.DtrLemma51".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #["S2Run_M044_ron0_5_1_lemma.DtrLemma21".toName]
  logInfo ("S2PASS/M044_ron0_5_1_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron0_5_2_lemma
theorem DtrLemma52 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 0 → Real.cos x ^ 2 = 1 / 2 := by
  intro x h
  have h2 := Real.cos_two_mul x
  nlinarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos (2 * x) = 0 → Real.cos x ^ 2 = 1 / 2) := @DtrLemma52 S h₀
#print axioms DtrLemma52
end S2Run_M044_ron0_5_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron0_5_2_lemma.DtrLemma52".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_ron0_5_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
namespace S2Run_M044_ron0_6_2_lemma
theorem DtrLemma62 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : ∀ x : ℝ, Real.cos (2 * x) = 1 / 2 → 4 * Real.cos x ^ 2 - 3 = 0 := by
  intro x h
  rw [Real.cos_two_mul x] at h
  nlinarith
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : (∀ x : ℝ, Real.cos (2 * x) = 1 / 2 → 4 * Real.cos x ^ 2 - 3 = 0) := @DtrLemma62 S h₀
#print axioms DtrLemma62
end S2Run_M044_ron0_6_2_lemma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := "S2Run_M044_ron0_6_2_lemma.DtrLemma62".toName
  let some (.thmInfo info) := env.find? name | throwError "not a theorem"
  if info.value.hasSorry || info.type.hasSorry || info.value.hasMVar || info.value.hasLooseBVars then throwError "invalid term"
  let used := auditDirect env name #[]
  logInfo ("S2PASS/M044_ron0_6_2_lemma/" ++ toString (hash info.type) ++ "/" ++ String.intercalate "," (used.toList.map toString))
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
