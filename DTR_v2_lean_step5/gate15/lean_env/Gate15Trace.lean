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

namespace TraceF0137_off2_6_2_full
theorem DtrLemma52 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (Finset.Icc 1 50).card = 50 := by
  simp
theorem DtrGoal (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ Nat.Coprime m n := by
  by_contra h
  push_neg at h
  let f : ℕ → ℕ := fun n => (n + 1) / 2
  have hf : ∀ n ∈ s, f n ∈ Finset.Icc 1 50 := by
    intro n hn
    have hn' := h₀ hn
    simp only [Finset.mem_Icc] at hn' ⊢
    dsimp [f]
    omega
  have hinj : Set.InjOn f (↑s : Set ℕ) := by
    intro a ha b hb hab
    by_contra hne
    have ha' := h₀ ha
    have hb' := h₀ hb
    simp only [Finset.mem_Icc] at ha' hb'
    have hpair : a + 1 = b ∨ b + 1 = a := by
      dsimp [f] at hab
      omega
    have hcop : Nat.Coprime a b := by
      rcases hpair with hp | hp
      · subst b
        simpa [Nat.add_comm] using
          (Nat.coprime_add_self_right.mpr (Nat.coprime_one_right a))
      · subst a
        simpa using (Nat.coprime_add_self_right.mpr (Nat.coprime_one_right b))
    exact h a ha b hb hne hcop
  have hc : (s.image f).card = s.card := Finset.card_image_of_injOn hinj
  have himg : s.image f ⊆ Finset.Icc 1 50 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
    exact hf n hn
  have hcard : (s.image f).card ≤ 50 := by
    calc
      (s.image f).card ≤ (Finset.Icc 1 50).card := Finset.card_le_card himg
      _ = 50 := (@DtrLemma52 s h₀ h₁)
  omega
#print axioms DtrGoal
end TraceF0137_off2_6_2_full
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF0137_off2_6_2_full.DtrGoal".toName #["TraceF0137_off2_6_2_full.DtrLemma52".toName]
  logInfo ("CHECKED/F0137_off2_6_2_full/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF0137_off2_6_3_full
theorem DtrLemma13 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, a + 1 = b → Nat.Coprime a b := by
  intro a b h
  subst b
  simpa [Nat.add_comm] using (Nat.coprime_add_self_left 1 a).symm
theorem DtrGoal (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ Nat.Coprime m n := by
  by_contra hc
  push_neg at hc
  let f : ℕ → ℕ := fun n => (n + 1) / 2
  have hinj : Set.InjOn f (↑s) := by
    intro a ha b hb hab
    have ha' := Finset.mem_Icc.mp (h₀ ha)
    have hb' := Finset.mem_Icc.mp (h₀ hb)
    change (a + 1) / 2 = (b + 1) / 2 at hab
    by_cases heq : a = b
    · exact heq
    · have hh : a + 1 = b ∨ b + 1 = a := by omega
      have hcop : Nat.Coprime a b := by
        rcases hh with hh | hh
        · exact (@DtrLemma13 s h₀ h₁) a b hh
        · exact ((@DtrLemma13 s h₀ h₁) b a hh).symm
      exact (hc a ha b hb heq hcop).elim
  have hsub : s.image f ⊆ Finset.Icc 1 50 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
    have hn' := Finset.mem_Icc.mp (h₀ hn)
    simp only [Finset.mem_Icc]
    change 1 ≤ (n + 1) / 2 ∧ (n + 1) / 2 ≤ 50
    omega
  have hcard : (s.image f).card = s.card := Finset.card_image_of_injOn hinj
  have hle := Finset.card_le_card hsub
  rw [hcard, h₁] at hle
  simp at hle
#print axioms DtrGoal
end TraceF0137_off2_6_3_full
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF0137_off2_6_3_full.DtrGoal".toName #["TraceF0137_off2_6_3_full.DtrLemma13".toName]
  logInfo ("CHECKED/F0137_off2_6_3_full/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF0137_off4_5_3_full
theorem DtrLemma53 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, 1 ≤ a → a ≤ 100 → 1 ≤ b → b ≤ 100 → a ≠ b → (a + 1) / 2 = (b + 1) / 2 → Nat.Coprime a b := by
  intro a b ha ha' hb hb' hne he
  rcases lt_or_gt_of_ne hne with hab | hba
  · have hstep : b = a + 1 := by omega
    rw [hstep]
    simpa [Nat.add_comm] using
      (Nat.coprime_add_self_right (m := 1) (n := a))
  · have hstep : a = b + 1 := by omega
    rw [hstep]
    simpa [Nat.add_comm] using
      (Nat.coprime_add_self_right (m := 1) (n := b))
theorem DtrLemma23 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ n : ℕ, 1 ≤ n → n ≤ 100 → 1 ≤ (n + 1) / 2 ∧ (n + 1) / 2 ≤ 50 := by
  intro n h₁ h₂
  omega
theorem DtrGoal (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ Nat.Coprime m n := by
  classical
  by_contra h
  push_neg at h
  have hinj : Set.InjOn (fun n => (n + 1) / 2) (↑s) := by
    intro a ha b hb he
    by_contra hne
    have ha' := Finset.mem_Icc.mp (h₀ ha)
    have hb' := Finset.mem_Icc.mp (h₀ hb)
    exact h a ha b hb hne ((@DtrLemma53 s h₀ h₁) a b ha'.1 ha'.2 hb'.1 hb'.2 hne he)
  have himage : (s.image (fun n => (n + 1) / 2)).card = s.card :=
    Finset.card_image_of_injOn hinj
  have hle : (s.image (fun n => (n + 1) / 2)).card ≤ 50 := by
    calc
      (s.image (fun n => (n + 1) / 2)).card ≤ (Finset.Icc 1 50).card := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_Icc.mpr ((@DtrLemma23 s h₀ h₁) n (Finset.mem_Icc.mp (h₀ hn)).1
          (Finset.mem_Icc.mp (h₀ hn)).2)
      _ = 50 := by simp
  omega
#print axioms DtrGoal
end TraceF0137_off4_5_3_full
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF0137_off4_5_3_full.DtrGoal".toName #["TraceF0137_off4_5_3_full.DtrLemma53".toName,"TraceF0137_off4_5_3_full.DtrLemma23".toName]
  logInfo ("CHECKED/F0137_off4_5_3_full/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF0137_off4_6_1_lemma
theorem DtrLemma41 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ m n : ℕ, 1 ≤ m → m ≤ 100 → 1 ≤ n → n ≤ 100 → (m + 1) / 2 = (n + 1) / 2 → m = n ∨ m + 1 = n ∨ n + 1 = m := by
  intro m n hm hm' hn hn' h
  have hmdiv : (m + 1) / 2 ≤ 50 := by omega
  have hndiv : (n + 1) / 2 ≤ 50 := by omega
  omega
theorem DtrLemma61 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ m n : ℕ, 1 ≤ m → m ≤ 100 → 1 ≤ n → n ≤ 100 → (m + 1) / 2 = (n + 1) / 2 → m = n ∨ m + 1 = n ∨ n + 1 = m := by
  exact (@DtrLemma41 s h₀ h₁)
#print axioms DtrLemma61
end TraceF0137_off4_6_1_lemma
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF0137_off4_6_1_lemma.DtrLemma61".toName #["TraceF0137_off4_6_1_lemma.DtrLemma41".toName]
  logInfo ("CHECKED/F0137_off4_6_1_lemma/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF0137_off4_6_3_lemma
theorem DtrLemma53 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, 1 ≤ a → a ≤ 100 → 1 ≤ b → b ≤ 100 → a ≠ b → (a + 1) / 2 = (b + 1) / 2 → Nat.Coprime a b := by
  intro a b ha ha' hb hb' hne he
  rcases lt_or_gt_of_ne hne with hab | hba
  · have hstep : b = a + 1 := by omega
    rw [hstep]
    simpa [Nat.add_comm] using
      (Nat.coprime_add_self_right (m := 1) (n := a))
  · have hstep : a = b + 1 := by omega
    rw [hstep]
    simpa [Nat.add_comm] using
      (Nat.coprime_add_self_right (m := 1) (n := b))
theorem DtrLemma63 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, 1 ≤ a → a ≤ 100 → 1 ≤ b → b ≤ 100 → a ≠ b → (a + 1) / 2 = (b + 1) / 2 → Nat.Coprime a b := by
  exact (@DtrLemma53 s h₀ h₁)
#print axioms DtrLemma63
end TraceF0137_off4_6_3_lemma
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF0137_off4_6_3_lemma.DtrLemma63".toName #["TraceF0137_off4_6_3_lemma.DtrLemma53".toName]
  logInfo ("CHECKED/F0137_off4_6_3_lemma/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF0137_off4_6_3_full
theorem DtrLemma53 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, 1 ≤ a → a ≤ 100 → 1 ≤ b → b ≤ 100 → a ≠ b → (a + 1) / 2 = (b + 1) / 2 → Nat.Coprime a b := by
  intro a b ha ha' hb hb' hne he
  rcases lt_or_gt_of_ne hne with hab | hba
  · have hstep : b = a + 1 := by omega
    rw [hstep]
    simpa [Nat.add_comm] using
      (Nat.coprime_add_self_right (m := 1) (n := a))
  · have hstep : a = b + 1 := by omega
    rw [hstep]
    simpa [Nat.add_comm] using
      (Nat.coprime_add_self_right (m := 1) (n := b))
theorem DtrLemma23 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ n : ℕ, 1 ≤ n → n ≤ 100 → 1 ≤ (n + 1) / 2 ∧ (n + 1) / 2 ≤ 50 := by
  intro n h₁ h₂
  omega
theorem DtrGoal (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ Nat.Coprime m n := by
  classical
  by_contra h
  push_neg at h
  have hinj : Set.InjOn (fun n => (n + 1) / 2) (↑s) := by
    intro a ha b hb he
    by_contra hne
    have ha' := Finset.mem_Icc.mp (h₀ ha)
    have hb' := Finset.mem_Icc.mp (h₀ hb)
    exact h a ha b hb hne ((@DtrLemma53 s h₀ h₁) a b ha'.1 ha'.2 hb'.1 hb'.2 hne he)
  have himage : (s.image (fun n => (n + 1) / 2)).card = s.card :=
    Finset.card_image_of_injOn hinj
  have hle : (s.image (fun n => (n + 1) / 2)).card ≤ 50 := by
    calc
      (s.image (fun n => (n + 1) / 2)).card ≤ (Finset.Icc 1 50).card := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_Icc.mpr ((@DtrLemma23 s h₀ h₁) n (Finset.mem_Icc.mp (h₀ hn)).1
          (Finset.mem_Icc.mp (h₀ hn)).2)
      _ = 50 := by simp
  omega
#print axioms DtrGoal
end TraceF0137_off4_6_3_full
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF0137_off4_6_3_full.DtrGoal".toName #["TraceF0137_off4_6_3_full.DtrLemma53".toName,"TraceF0137_off4_6_3_full.DtrLemma23".toName]
  logInfo ("CHECKED/F0137_off4_6_3_full/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF0137_on0_6_3_full
theorem DtrLemma13 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, a + 1 = b → Nat.Coprime a b := by
  intro a b h
  subst b
  simpa [Nat.add_comm] using (Nat.coprime_add_self_left 1 a).symm
theorem DtrLemma23 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ n : ℕ, 1 ≤ n → n ≤ 100 → 1 ≤ (n + 1) / 2 ∧ (n + 1) / 2 ≤ 50 := by
  intro n h₁ h₂
  omega
theorem DtrGoal (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ Nat.Coprime m n := by
  by_contra hc
  push_neg at hc
  let f : ℕ → ℕ := fun n => (n + 1) / 2
  have hinj : Set.InjOn f (↑s) := by
    intro a ha b hb hab
    have ha' := Finset.mem_Icc.mp (h₀ ha)
    have hb' := Finset.mem_Icc.mp (h₀ hb)
    change (a + 1) / 2 = (b + 1) / 2 at hab
    by_cases heq : a = b
    · exact heq
    · have hh : a + 1 = b ∨ b + 1 = a := by omega
      have hcop : Nat.Coprime a b := by
        rcases hh with hh | hh
        · exact (@DtrLemma13 s h₀ h₁) a b hh
        · exact ((@DtrLemma13 s h₀ h₁) b a hh).symm
      exact (hc a ha b hb heq hcop).elim
  have hsub : s.image f ⊆ Finset.Icc 1 50 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
    have hn' := Finset.mem_Icc.mp (h₀ hn)
    exact Finset.mem_Icc.mpr ((@DtrLemma23 s h₀ h₁) n hn'.1 hn'.2)
  have hcard : (s.image f).card = s.card := Finset.card_image_of_injOn hinj
  have hle := Finset.card_le_card hsub
  rw [hcard, h₁] at hle
  simp at hle
#print axioms DtrGoal
end TraceF0137_on0_6_3_full
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF0137_on0_6_3_full.DtrGoal".toName #["TraceF0137_on0_6_3_full.DtrLemma13".toName,"TraceF0137_on0_6_3_full.DtrLemma23".toName]
  logInfo ("CHECKED/F0137_on0_6_3_full/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF0137_on2_6_1_full
theorem DtrLemma41 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, 1 ≤ a → a ≤ 100 → 1 ≤ b → b ≤ 100 → (a + 1) / 2 = (b + 1) / 2 → a ≠ b → Nat.Coprime a b := by
  intro a b ha ha' hb hb' h hab
  have hc : a + 1 = b ∨ b + 1 = a := by omega
  rcases hc with hc | hc
  · subst b
    simpa [Nat.add_comm] using (Nat.coprime_add_self_right 1 a).symm
  · subst a
    simpa [Nat.add_comm] using Nat.coprime_add_self_right 1 b
theorem DtrGoal (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ Nat.Coprime m n := by
  by_contra h
  have hnone : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ Nat.Coprime a b := by
    intro a ha b hb hne hc
    exact h ⟨a, ha, b, hb, hne, hc⟩
  have hinj : Set.InjOn (fun n => (n + 1) / 2) (↑s) := by
    intro a ha b hb hab
    by_contra hne
    have ha' := Finset.mem_Icc.mp (h₀ ha)
    have hb' := Finset.mem_Icc.mp (h₀ hb)
    exact hnone a ha b hb hne ((@DtrLemma41 s h₀ h₁) a b ha'.1 ha'.2 hb'.1 hb'.2 hab hne)
  have hcard : (s.image (fun n => (n + 1) / 2)).card = s.card :=
    Finset.card_image_of_injOn hinj
  have hsub : s.image (fun n => (n + 1) / 2) ⊆ Finset.Icc 1 50 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
    have hn' := Finset.mem_Icc.mp (h₀ hn)
    simp only [Finset.mem_Icc]
    constructor <;> omega
  have hle : (s.image (fun n => (n + 1) / 2)).card ≤ 50 := by
    calc
      (s.image (fun n => (n + 1) / 2)).card ≤ (Finset.Icc 1 50).card :=
        Finset.card_le_card hsub
      _ = 50 := by simp
  omega
#print axioms DtrGoal
end TraceF0137_on2_6_1_full
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF0137_on2_6_1_full.DtrGoal".toName #["TraceF0137_on2_6_1_full.DtrLemma41".toName]
  logInfo ("CHECKED/F0137_on2_6_1_full/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF0137_on4_5_2_lemma
theorem DtrLemma44 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, (a + 1) / 2 = (b + 1) / 2 → a = b ∨ a + 1 = b ∨ b + 1 = a := by
  intro a b h
  omega
theorem DtrLemma43 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ n : ℕ, Nat.Coprime n (n + 1) := by
  intro n
  simp [Nat.coprime_add_self_right, Nat.add_comm]
theorem DtrLemma52 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, (a + 1) / 2 = (b + 1) / 2 → a ≠ b → Nat.Coprime a b := by
  intro a b heq hne
  rcases (@DtrLemma44 s h₀ h₁) a b heq with h | h | h
  · exact (hne h).elim
  · subst b
    exact (@DtrLemma43 s h₀ h₁) a
  · subst a
    exact ((@DtrLemma43 s h₀ h₁) b).symm
#print axioms DtrLemma52
end TraceF0137_on4_5_2_lemma
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF0137_on4_5_2_lemma.DtrLemma52".toName #["TraceF0137_on4_5_2_lemma.DtrLemma44".toName,"TraceF0137_on4_5_2_lemma.DtrLemma43".toName]
  logInfo ("CHECKED/F0137_on4_5_2_lemma/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF0137_on4_5_3_lemma
theorem DtrLemma44 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, (a + 1) / 2 = (b + 1) / 2 → a = b ∨ a + 1 = b ∨ b + 1 = a := by
  intro a b h
  omega
theorem DtrLemma53 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, (a + 1) / 2 = (b + 1) / 2 → a = b ∨ a + 1 = b ∨ b + 1 = a := by
  exact (@DtrLemma44 s h₀ h₁)
#print axioms DtrLemma53
end TraceF0137_on4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF0137_on4_5_3_lemma.DtrLemma53".toName #["TraceF0137_on4_5_3_lemma.DtrLemma44".toName]
  logInfo ("CHECKED/F0137_on4_5_3_lemma/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF0137_on4_5_4_lemma
theorem DtrLemma44 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, (a + 1) / 2 = (b + 1) / 2 → a = b ∨ a + 1 = b ∨ b + 1 = a := by
  intro a b h
  omega
theorem DtrLemma54 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, (a + 1) / 2 = (b + 1) / 2 → a = b ∨ a + 1 = b ∨ b + 1 = a := by
  exact (@DtrLemma44 s h₀ h₁)
#print axioms DtrLemma54
end TraceF0137_on4_5_4_lemma
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF0137_on4_5_4_lemma.DtrLemma54".toName #["TraceF0137_on4_5_4_lemma.DtrLemma44".toName]
  logInfo ("CHECKED/F0137_on4_5_4_lemma/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF0137_on4_5_4_full
theorem DtrLemma44 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, (a + 1) / 2 = (b + 1) / 2 → a = b ∨ a + 1 = b ∨ b + 1 = a := by
  intro a b h
  omega
theorem DtrLemma43 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ n : ℕ, Nat.Coprime n (n + 1) := by
  intro n
  simp [Nat.coprime_add_self_right, Nat.add_comm]
theorem DtrGoal (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ Nat.Coprime m n := by
  by_contra hc
  push_neg at hc
  let f : ℕ → ℕ := fun n => (n + 1) / 2
  have hinj : Set.InjOn f (↑s) := by
    intro a ha b hb hab
    by_contra hne
    have hcop := hc a ha b hb hne
    rcases (@DtrLemma44 s h₀ h₁) a b hab with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact hcop ((@DtrLemma43 s h₀ h₁) a)
    · exact hcop ((@DtrLemma43 s h₀ h₁) b).symm
  have himg : s.image f ⊆ Finset.Icc 1 50 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
    have hb := h₀ hn
    simp only [Finset.mem_Icc] at hb ⊢
    dsimp [f]
    omega
  have hcard : s.card ≤ 50 := by
    calc
      s.card = (s.image f).card := (Finset.card_image_iff.mpr hinj).symm
      _ ≤ (Finset.Icc 1 50).card := Finset.card_le_card himg
      _ = 50 := by simp
  omega
#print axioms DtrGoal
end TraceF0137_on4_5_4_full
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF0137_on4_5_4_full.DtrGoal".toName #["TraceF0137_on4_5_4_full.DtrLemma44".toName,"TraceF0137_on4_5_4_full.DtrLemma43".toName]
  logInfo ("CHECKED/F0137_on4_5_4_full/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF0137_on4_6_4_lemma
theorem DtrLemma44 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, (a + 1) / 2 = (b + 1) / 2 → a = b ∨ a + 1 = b ∨ b + 1 = a := by
  intro a b h
  omega
theorem DtrLemma43 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ n : ℕ, Nat.Coprime n (n + 1) := by
  intro n
  simp [Nat.coprime_add_self_right, Nat.add_comm]
theorem DtrLemma52 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, (a + 1) / 2 = (b + 1) / 2 → a ≠ b → Nat.Coprime a b := by
  intro a b heq hne
  rcases (@DtrLemma44 s h₀ h₁) a b heq with h | h | h
  · exact (hne h).elim
  · subst b
    exact (@DtrLemma43 s h₀ h₁) a
  · subst a
    exact ((@DtrLemma43 s h₀ h₁) b).symm
theorem DtrLemma64 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, (a + 1) / 2 = (b + 1) / 2 → a ≠ b → Nat.Coprime a b := by
  exact (@DtrLemma52 s h₀ h₁)
#print axioms DtrLemma64
end TraceF0137_on4_6_4_lemma
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF0137_on4_6_4_lemma.DtrLemma64".toName #["TraceF0137_on4_6_4_lemma.DtrLemma44".toName,"TraceF0137_on4_6_4_lemma.DtrLemma43".toName,"TraceF0137_on4_6_4_lemma.DtrLemma52".toName]
  logInfo ("CHECKED/F0137_on4_6_4_lemma/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF2634_off0_4_2_lemma
theorem DtrLemma21 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a - b) ^ 2 + b ^ 2 = 1 → a = 1 ∧ b = 1 := by
  intro hx
  by_cases hab : a ≤ b
  · have hz : a - b = 0 := Nat.sub_eq_zero_of_le hab
    have hb : b = 1 := by nlinarith
    have ha : a = 1 := by omega
    exact ⟨ha, hb⟩
  · have hba : b ≤ a := by omega
    have hz : a - b = 0 := by nlinarith [sq_nonneg (a - b)]
    have heq : a = b := by omega
    have hb : b = 1 := by nlinarith
    exact ⟨by omega, hb⟩
theorem DtrLemma42 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a - b) ^ 2 + b ^ 2 = 1 → a = 1 ∧ b = 1 := by
  exact (@DtrLemma21 a b h)
#print axioms DtrLemma42
end TraceF2634_off0_4_2_lemma
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF2634_off0_4_2_lemma.DtrLemma42".toName #["TraceF2634_off0_4_2_lemma.DtrLemma21".toName]
  logInfo ("CHECKED/F2634_off0_4_2_lemma/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF2634_off0_4_4_lemma
theorem DtrLemma24 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  intro he
  have hz : ((a : ℤ) - b) ^ 2 + (b : ℤ) ^ 2 = 1 := by nlinarith
  have hb : (b : ℤ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  have hb0 : 0 ≤ (b : ℤ) := by positivity
  have hb1 : (b : ℤ) = 1 := by nlinarith
  have ha1 : (a : ℤ) = 1 := by nlinarith
  exact ⟨by exact_mod_cast ha1, by exact_mod_cast hb1⟩
theorem DtrLemma44 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  exact (@DtrLemma24 a b h)
#print axioms DtrLemma44
end TraceF2634_off0_4_4_lemma
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF2634_off0_4_4_lemma.DtrLemma44".toName #["TraceF2634_off0_4_4_lemma.DtrLemma24".toName]
  logInfo ("CHECKED/F2634_off0_4_4_lemma/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF2634_off0_5_4_lemma
theorem DtrLemma24 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  intro he
  have hz : ((a : ℤ) - b) ^ 2 + (b : ℤ) ^ 2 = 1 := by nlinarith
  have hb : (b : ℤ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  have hb0 : 0 ≤ (b : ℤ) := by positivity
  have hb1 : (b : ℤ) = 1 := by nlinarith
  have ha1 : (a : ℤ) = 1 := by nlinarith
  exact ⟨by exact_mod_cast ha1, by exact_mod_cast hb1⟩
theorem DtrLemma44 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  exact (@DtrLemma24 a b h)
theorem DtrLemma54 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  exact (@DtrLemma44 a b h)
#print axioms DtrLemma54
end TraceF2634_off0_5_4_lemma
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF2634_off0_5_4_lemma.DtrLemma54".toName #["TraceF2634_off0_5_4_lemma.DtrLemma24".toName,"TraceF2634_off0_5_4_lemma.DtrLemma44".toName]
  logInfo ("CHECKED/F2634_off0_5_4_lemma/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF2634_off0_6_1_lemma
theorem DtrLemma21 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a - b) ^ 2 + b ^ 2 = 1 → a = 1 ∧ b = 1 := by
  intro hx
  by_cases hab : a ≤ b
  · have hz : a - b = 0 := Nat.sub_eq_zero_of_le hab
    have hb : b = 1 := by nlinarith
    have ha : a = 1 := by omega
    exact ⟨ha, hb⟩
  · have hba : b ≤ a := by omega
    have hz : a - b = 0 := by nlinarith [sq_nonneg (a - b)]
    have heq : a = b := by omega
    have hb : b = 1 := by nlinarith
    exact ⟨by omega, hb⟩
theorem DtrLemma61 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a - b) ^ 2 + b ^ 2 = 1 → a = 1 ∧ b = 1 := by
  exact (@DtrLemma21 a b h)
#print axioms DtrLemma61
end TraceF2634_off0_6_1_lemma
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF2634_off0_6_1_lemma.DtrLemma61".toName #["TraceF2634_off0_6_1_lemma.DtrLemma21".toName]
  logInfo ("CHECKED/F2634_off0_6_1_lemma/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF2634_off0_6_4_lemma
theorem DtrLemma24 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  intro he
  have hz : ((a : ℤ) - b) ^ 2 + (b : ℤ) ^ 2 = 1 := by nlinarith
  have hb : (b : ℤ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  have hb0 : 0 ≤ (b : ℤ) := by positivity
  have hb1 : (b : ℤ) = 1 := by nlinarith
  have ha1 : (a : ℤ) = 1 := by nlinarith
  exact ⟨by exact_mod_cast ha1, by exact_mod_cast hb1⟩
theorem DtrLemma44 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  exact (@DtrLemma24 a b h)
theorem DtrLemma64 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  exact (@DtrLemma44 a b h)
#print axioms DtrLemma64
end TraceF2634_off0_6_4_lemma
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF2634_off0_6_4_lemma.DtrLemma64".toName #["TraceF2634_off0_6_4_lemma.DtrLemma24".toName,"TraceF2634_off0_6_4_lemma.DtrLemma44".toName]
  logInfo ("CHECKED/F2634_off0_6_4_lemma/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF2634_off2_4_2_lemma
theorem DtrLemma24 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  intro he
  have hz : ((a : ℤ) - b) ^ 2 + (b : ℤ) ^ 2 = 1 := by nlinarith
  have hb : (b : ℤ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  have hb0 : 0 ≤ (b : ℤ) := by positivity
  have hb1 : (b : ℤ) = 1 := by nlinarith
  have ha1 : (a : ℤ) = 1 := by nlinarith
  exact ⟨by exact_mod_cast ha1, by exact_mod_cast hb1⟩
theorem DtrLemma42 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  exact (@DtrLemma24 a b h)
#print axioms DtrLemma42
end TraceF2634_off2_4_2_lemma
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF2634_off2_4_2_lemma.DtrLemma42".toName #["TraceF2634_off2_4_2_lemma.DtrLemma24".toName]
  logInfo ("CHECKED/F2634_off2_4_2_lemma/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF2634_off2_4_4_lemma
theorem DtrLemma24 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  intro he
  have hz : ((a : ℤ) - b) ^ 2 + (b : ℤ) ^ 2 = 1 := by nlinarith
  have hb : (b : ℤ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  have hb0 : 0 ≤ (b : ℤ) := by positivity
  have hb1 : (b : ℤ) = 1 := by nlinarith
  have ha1 : (a : ℤ) = 1 := by nlinarith
  exact ⟨by exact_mod_cast ha1, by exact_mod_cast hb1⟩
theorem DtrLemma44 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  exact (@DtrLemma24 a b h)
#print axioms DtrLemma44
end TraceF2634_off2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF2634_off2_4_4_lemma.DtrLemma44".toName #["TraceF2634_off2_4_4_lemma.DtrLemma24".toName]
  logInfo ("CHECKED/F2634_off2_4_4_lemma/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF2634_off2_5_1_lemma
theorem DtrLemma24 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  intro he
  have hz : ((a : ℤ) - b) ^ 2 + (b : ℤ) ^ 2 = 1 := by nlinarith
  have hb : (b : ℤ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  have hb0 : 0 ≤ (b : ℤ) := by positivity
  have hb1 : (b : ℤ) = 1 := by nlinarith
  have ha1 : (a : ℤ) = 1 := by nlinarith
  exact ⟨by exact_mod_cast ha1, by exact_mod_cast hb1⟩
theorem DtrLemma51 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  exact (@DtrLemma24 a b h)
#print axioms DtrLemma51
end TraceF2634_off2_5_1_lemma
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF2634_off2_5_1_lemma.DtrLemma51".toName #["TraceF2634_off2_5_1_lemma.DtrLemma24".toName]
  logInfo ("CHECKED/F2634_off2_5_1_lemma/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF2634_off2_5_2_lemma
theorem DtrLemma21 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a - b) ^ 2 + b ^ 2 = 1 → a = 1 ∧ b = 1 := by
  intro hx
  by_cases hab : a ≤ b
  · have hz : a - b = 0 := Nat.sub_eq_zero_of_le hab
    have hb : b = 1 := by nlinarith
    have ha : a = 1 := by omega
    exact ⟨ha, hb⟩
  · have hba : b ≤ a := by omega
    have hz : a - b = 0 := by nlinarith [sq_nonneg (a - b)]
    have heq : a = b := by omega
    have hb : b = 1 := by nlinarith
    exact ⟨by omega, hb⟩
theorem DtrLemma52 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a - b) ^ 2 + b ^ 2 = 1 → a = 1 ∧ b = 1 := by
  exact (@DtrLemma21 a b h)
#print axioms DtrLemma52
end TraceF2634_off2_5_2_lemma
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF2634_off2_5_2_lemma.DtrLemma52".toName #["TraceF2634_off2_5_2_lemma.DtrLemma21".toName]
  logInfo ("CHECKED/F2634_off2_5_2_lemma/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF2634_off2_5_4_lemma
theorem DtrLemma24 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  intro he
  have hz : ((a : ℤ) - b) ^ 2 + (b : ℤ) ^ 2 = 1 := by nlinarith
  have hb : (b : ℤ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  have hb0 : 0 ≤ (b : ℤ) := by positivity
  have hb1 : (b : ℤ) = 1 := by nlinarith
  have ha1 : (a : ℤ) = 1 := by nlinarith
  exact ⟨by exact_mod_cast ha1, by exact_mod_cast hb1⟩
theorem DtrLemma44 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  exact (@DtrLemma24 a b h)
theorem DtrLemma54 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  exact (@DtrLemma44 a b h)
#print axioms DtrLemma54
end TraceF2634_off2_5_4_lemma
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF2634_off2_5_4_lemma.DtrLemma54".toName #["TraceF2634_off2_5_4_lemma.DtrLemma24".toName,"TraceF2634_off2_5_4_lemma.DtrLemma44".toName]
  logInfo ("CHECKED/F2634_off2_5_4_lemma/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF2634_off2_6_1_lemma
theorem DtrLemma24 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  intro he
  have hz : ((a : ℤ) - b) ^ 2 + (b : ℤ) ^ 2 = 1 := by nlinarith
  have hb : (b : ℤ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  have hb0 : 0 ≤ (b : ℤ) := by positivity
  have hb1 : (b : ℤ) = 1 := by nlinarith
  have ha1 : (a : ℤ) = 1 := by nlinarith
  exact ⟨by exact_mod_cast ha1, by exact_mod_cast hb1⟩
theorem DtrLemma61 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  exact (@DtrLemma24 a b h)
#print axioms DtrLemma61
end TraceF2634_off2_6_1_lemma
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF2634_off2_6_1_lemma.DtrLemma61".toName #["TraceF2634_off2_6_1_lemma.DtrLemma24".toName]
  logInfo ("CHECKED/F2634_off2_6_1_lemma/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF2634_off2_6_2_lemma
theorem DtrLemma24 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  intro he
  have hz : ((a : ℤ) - b) ^ 2 + (b : ℤ) ^ 2 = 1 := by nlinarith
  have hb : (b : ℤ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  have hb0 : 0 ≤ (b : ℤ) := by positivity
  have hb1 : (b : ℤ) = 1 := by nlinarith
  have ha1 : (a : ℤ) = 1 := by nlinarith
  exact ⟨by exact_mod_cast ha1, by exact_mod_cast hb1⟩
theorem DtrLemma42 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  exact (@DtrLemma24 a b h)
theorem DtrLemma62 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  exact (@DtrLemma42 a b h)
#print axioms DtrLemma62
end TraceF2634_off2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF2634_off2_6_2_lemma.DtrLemma62".toName #["TraceF2634_off2_6_2_lemma.DtrLemma24".toName,"TraceF2634_off2_6_2_lemma.DtrLemma42".toName]
  logInfo ("CHECKED/F2634_off2_6_2_lemma/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF2634_off2_6_3_lemma
theorem DtrLemma24 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  intro he
  have hz : ((a : ℤ) - b) ^ 2 + (b : ℤ) ^ 2 = 1 := by nlinarith
  have hb : (b : ℤ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  have hb0 : 0 ≤ (b : ℤ) := by positivity
  have hb1 : (b : ℤ) = 1 := by nlinarith
  have ha1 : (a : ℤ) = 1 := by nlinarith
  exact ⟨by exact_mod_cast ha1, by exact_mod_cast hb1⟩
theorem DtrLemma63 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  exact (@DtrLemma24 a b h)
#print axioms DtrLemma63
end TraceF2634_off2_6_3_lemma
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF2634_off2_6_3_lemma.DtrLemma63".toName #["TraceF2634_off2_6_3_lemma.DtrLemma24".toName]
  logInfo ("CHECKED/F2634_off2_6_3_lemma/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF2634_off2_6_4_lemma
theorem DtrLemma24 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  intro he
  have hz : ((a : ℤ) - b) ^ 2 + (b : ℤ) ^ 2 = 1 := by nlinarith
  have hb : (b : ℤ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  have hb0 : 0 ≤ (b : ℤ) := by positivity
  have hb1 : (b : ℤ) = 1 := by nlinarith
  have ha1 : (a : ℤ) = 1 := by nlinarith
  exact ⟨by exact_mod_cast ha1, by exact_mod_cast hb1⟩
theorem DtrLemma44 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  exact (@DtrLemma24 a b h)
theorem DtrLemma64 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  exact (@DtrLemma44 a b h)
#print axioms DtrLemma64
end TraceF2634_off2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF2634_off2_6_4_lemma.DtrLemma64".toName #["TraceF2634_off2_6_4_lemma.DtrLemma24".toName,"TraceF2634_off2_6_4_lemma.DtrLemma44".toName]
  logInfo ("CHECKED/F2634_off2_6_4_lemma/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF2634_off4_5_3_lemma
theorem DtrLemma24 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  intro he
  have hz : ((a : ℤ) - b) ^ 2 + (b : ℤ) ^ 2 = 1 := by nlinarith
  have hb : (b : ℤ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  have hb0 : 0 ≤ (b : ℤ) := by positivity
  have hb1 : (b : ℤ) = 1 := by nlinarith
  have ha1 : (a : ℤ) = 1 := by nlinarith
  exact ⟨by exact_mod_cast ha1, by exact_mod_cast hb1⟩
theorem DtrLemma53 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 - 2 * (a : ℤ) * (b : ℤ) = 1 → a = 1 ∧ b = 1 := by
  intro hz
  apply (@DtrLemma24 a b h)
  nlinarith
#print axioms DtrLemma53
end TraceF2634_off4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF2634_off4_5_3_lemma.DtrLemma53".toName #["TraceF2634_off4_5_3_lemma.DtrLemma24".toName]
  logInfo ("CHECKED/F2634_off4_5_3_lemma/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF2634_off4_6_2_lemma
theorem DtrLemma24 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  intro he
  have hz : ((a : ℤ) - b) ^ 2 + (b : ℤ) ^ 2 = 1 := by nlinarith
  have hb : (b : ℤ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  have hb0 : 0 ≤ (b : ℤ) := by positivity
  have hb1 : (b : ℤ) = 1 := by nlinarith
  have ha1 : (a : ℤ) = 1 := by nlinarith
  exact ⟨by exact_mod_cast ha1, by exact_mod_cast hb1⟩
theorem DtrLemma62 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  exact (@DtrLemma24 a b h)
#print axioms DtrLemma62
end TraceF2634_off4_6_2_lemma
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF2634_off4_6_2_lemma.DtrLemma62".toName #["TraceF2634_off4_6_2_lemma.DtrLemma24".toName]
  logInfo ("CHECKED/F2634_off4_6_2_lemma/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF2634_on0_4_1_lemma
theorem DtrLemma21 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a - b) ^ 2 + b ^ 2 = 1 → a = 1 ∧ b = 1 := by
  intro hx
  by_cases hab : a ≤ b
  · have hz : a - b = 0 := Nat.sub_eq_zero_of_le hab
    have hb : b = 1 := by nlinarith
    have ha : a = 1 := by omega
    exact ⟨ha, hb⟩
  · have hba : b ≤ a := by omega
    have hz : a - b = 0 := by nlinarith [sq_nonneg (a - b)]
    have heq : a = b := by omega
    have hb : b = 1 := by nlinarith
    exact ⟨by omega, hb⟩
theorem DtrLemma41 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a - b) ^ 2 + b ^ 2 = 1 → a = 1 ∧ b = 1 := by
  exact (@DtrLemma21 a b h)
#print axioms DtrLemma41
end TraceF2634_on0_4_1_lemma
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF2634_on0_4_1_lemma.DtrLemma41".toName #["TraceF2634_on0_4_1_lemma.DtrLemma21".toName]
  logInfo ("CHECKED/F2634_on0_4_1_lemma/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF2634_on2_4_4_lemma
theorem DtrLemma24 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  intro he
  have hz : ((a : ℤ) - b) ^ 2 + (b : ℤ) ^ 2 = 1 := by nlinarith
  have hb : (b : ℤ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  have hb0 : 0 ≤ (b : ℤ) := by positivity
  have hb1 : (b : ℤ) = 1 := by nlinarith
  have ha1 : (a : ℤ) = 1 := by nlinarith
  exact ⟨by exact_mod_cast ha1, by exact_mod_cast hb1⟩
theorem DtrLemma44 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  exact (@DtrLemma24 a b h)
#print axioms DtrLemma44
end TraceF2634_on2_4_4_lemma
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF2634_on2_4_4_lemma.DtrLemma44".toName #["TraceF2634_on2_4_4_lemma.DtrLemma24".toName]
  logInfo ("CHECKED/F2634_on2_4_4_lemma/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF2634_on2_6_2_lemma
theorem DtrLemma24 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  intro he
  have hz : ((a : ℤ) - b) ^ 2 + (b : ℤ) ^ 2 = 1 := by nlinarith
  have hb : (b : ℤ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  have hb0 : 0 ≤ (b : ℤ) := by positivity
  have hb1 : (b : ℤ) = 1 := by nlinarith
  have ha1 : (a : ℤ) = 1 := by nlinarith
  exact ⟨by exact_mod_cast ha1, by exact_mod_cast hb1⟩
theorem DtrLemma44 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  exact (@DtrLemma24 a b h)
theorem DtrLemma62 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  exact (@DtrLemma44 a b h)
#print axioms DtrLemma62
end TraceF2634_on2_6_2_lemma
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF2634_on2_6_2_lemma.DtrLemma62".toName #["TraceF2634_on2_6_2_lemma.DtrLemma24".toName,"TraceF2634_on2_6_2_lemma.DtrLemma44".toName]
  logInfo ("CHECKED/F2634_on2_6_2_lemma/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF2634_on2_6_4_lemma
theorem DtrLemma24 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  intro he
  have hz : ((a : ℤ) - b) ^ 2 + (b : ℤ) ^ 2 = 1 := by nlinarith
  have hb : (b : ℤ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  have hb0 : 0 ≤ (b : ℤ) := by positivity
  have hb1 : (b : ℤ) = 1 := by nlinarith
  have ha1 : (a : ℤ) = 1 := by nlinarith
  exact ⟨by exact_mod_cast ha1, by exact_mod_cast hb1⟩
theorem DtrLemma34 (a b : ℕ) (h : 0 < a ∧ 0 < b) : a ^ 2 + 2 * b ^ 2 - 2 * a * b = 1 → a = 1 ∧ b = 1 := by
  intro hx
  have hab : 2 * a * b ≤ a ^ 2 + 2 * b ^ 2 := by
    have hz : 0 ≤ ((a : ℤ) - b) ^ 2 := sq_nonneg _
    have hz' : (2 : ℤ) * a * b ≤ (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 := by nlinarith
    exact_mod_cast hz'
  have he : a ^ 2 + 2 * b ^ 2 = 1 + 2 * a * b := by
    have hh := Nat.sub_add_cancel hab
    omega
  apply (@DtrLemma24 a b h)
  exact_mod_cast he
theorem DtrLemma64 (a b : ℕ) (h : 0 < a ∧ 0 < b) : a ^ 2 + 2 * b ^ 2 - 2 * a * b = 1 → a = 1 ∧ b = 1 := by
  exact (@DtrLemma34 a b h)
#print axioms DtrLemma64
end TraceF2634_on2_6_4_lemma
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF2634_on2_6_4_lemma.DtrLemma64".toName #["TraceF2634_on2_6_4_lemma.DtrLemma24".toName,"TraceF2634_on2_6_4_lemma.DtrLemma34".toName]
  logInfo ("CHECKED/F2634_on2_6_4_lemma/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF2634_on4_5_3_lemma
theorem DtrLemma43 (a b : ℕ) (h : 0 < a ∧ 0 < b) : ∀ x y : ℕ, x ^ 2 + y ^ 2 = 1 → 0 < y → y = 1 ∧ x = 0 := by
  intro x y h hy
  have hy1 : y ≤ 1 := by nlinarith [sq_nonneg x]
  have hy' : y = 1 := by omega
  subst y
  constructor
  · rfl
  · have hx : x ^ 2 = 0 := by simpa using h
    nlinarith [sq_nonneg x]
theorem DtrLemma53 (a b : ℕ) (h : 0 < a ∧ 0 < b) : ∀ x y : ℕ, x ^ 2 + y ^ 2 = 1 → 0 < x → x = 1 ∧ y = 0 := by
  intro x y hs hx
  have h := (@DtrLemma43 a b h) y x (by omega) hx
  exact ⟨h.1, h.2⟩
#print axioms DtrLemma53
end TraceF2634_on4_5_3_lemma
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF2634_on4_5_3_lemma.DtrLemma53".toName #["TraceF2634_on4_5_3_lemma.DtrLemma43".toName]
  logInfo ("CHECKED/F2634_on4_5_3_lemma/:" ++ String.intercalate "," (used.toList.map toString))
namespace TraceF2634_prefix_3_4_lemma
theorem DtrLemma24 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  intro he
  have hz : ((a : ℤ) - b) ^ 2 + (b : ℤ) ^ 2 = 1 := by nlinarith
  have hb : (b : ℤ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  have hb0 : 0 ≤ (b : ℤ) := by positivity
  have hb1 : (b : ℤ) = 1 := by nlinarith
  have ha1 : (a : ℤ) = 1 := by nlinarith
  exact ⟨by exact_mod_cast ha1, by exact_mod_cast hb1⟩
theorem DtrLemma34 (a b : ℕ) (h : 0 < a ∧ 0 < b) : a ^ 2 + 2 * b ^ 2 - 2 * a * b = 1 → a = 1 ∧ b = 1 := by
  intro hx
  have hab : 2 * a * b ≤ a ^ 2 + 2 * b ^ 2 := by
    have hz : 0 ≤ ((a : ℤ) - b) ^ 2 := sq_nonneg _
    have hz' : (2 : ℤ) * a * b ≤ (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 := by nlinarith
    exact_mod_cast hz'
  have he : a ^ 2 + 2 * b ^ 2 = 1 + 2 * a * b := by
    have hh := Nat.sub_add_cancel hab
    omega
  apply (@DtrLemma24 a b h)
  exact_mod_cast he
#print axioms DtrLemma34
end TraceF2634_prefix_3_4_lemma
open Lean Elab Command in
run_cmd do
  let used := auditDirect (← getEnv) "TraceF2634_prefix_3_4_lemma.DtrLemma34".toName #["TraceF2634_prefix_3_4_lemma.DtrLemma24".toName]
  logInfo ("CHECKED/F2634_prefix_3_4_lemma/:" ++ String.intercalate "," (used.toList.map toString))
