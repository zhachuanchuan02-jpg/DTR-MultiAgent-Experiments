import Mathlib
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedVariables false
set_option maxHeartbeats 450000
set_option maxRecDepth 2000
open scoped Real Nat Topology Polynomial BigOperators
namespace G1_F0013_off0_5_4_lemma
theorem DtrLemma54 (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (a : ℝ) (h : a = ∑ i : Fin n, x i / n) : ∑ k : Fin n, (x k - (∑ i : Fin n, x i / n)) = 0 := by
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.sum_div]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  field_simp
  ring
example (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (a : ℝ) (h : a = ∑ i : Fin n, x i / n) : (∑ k : Fin n, (x k - (∑ i : Fin n, x i / n)) = 0) := @DtrLemma54 n hn x a h
#print axioms DtrLemma54
end G1_F0013_off0_5_4_lemma
namespace G1_F0013_off2_4_1_lemma
theorem DtrLemma41 (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (a : ℝ) (h : a = ∑ i : Fin n, x i / n) : ∑ i : Fin n, |x i - a| ≥ 0 := by
  exact Finset.sum_nonneg fun i _ => abs_nonneg (x i - a)
example (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (a : ℝ) (h : a = ∑ i : Fin n, x i / n) : (∑ i : Fin n, |x i - a| ≥ 0) := @DtrLemma41 n hn x a h
#print axioms DtrLemma41
end G1_F0013_off2_4_1_lemma
namespace G1_F0013_off2_5_2_full
theorem DtrGoal (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (a : ℝ) (h : a = ∑ i : Fin n, x i / n) : ∑ k : Fin n, (x k - a) ^ 2 ≤ ((1 : ℝ)/2) * (∑ k : Fin n, |x k - a|) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hz : ∑ k : Fin n, (x k - a) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    simp_rw [div_eq_mul_inv] at h
    rw [h, ← Finset.sum_mul]
    field_simp
    ring
  have hpoint : ∀ k : Fin n, (x k - a) ^ 2 ≤
      ((∑ j : Fin n, |x j - a|) / 2) * |x k - a| := by
    intro k
    have he : ∑ j ∈ Finset.univ.erase k, (x j - a) = -(x k - a) := by
      have hh := Finset.sum_erase_add (s := Finset.univ)
        (f := fun j => x j - a) (Finset.mem_univ k)
      rw [hz] at hh
      linarith
    have hb : |x k - a| ≤ ∑ j ∈ Finset.univ.erase k, |x j - a| := by
      calc
        |x k - a| = |∑ j ∈ Finset.univ.erase k, (x j - a)| := by rw [he, abs_neg]
        _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    have hs : ∑ j : Fin n, |x j - a| =
        |x k - a| + ∑ j ∈ Finset.univ.erase k, |x j - a| := by
      rw [← Finset.sum_erase_add (s := Finset.univ)
        (f := fun j => |x j - a|) (Finset.mem_univ k)]
      ring
    have hnonneg : 0 ≤ |x k - a| := abs_nonneg _
    nlinarith [sq_abs (x k - a)]
  calc
    ∑ k : Fin n, (x k - a) ^ 2 ≤
        ∑ k : Fin n, ((∑ j : Fin n, |x j - a|) / 2) * |x k - a| :=
      Finset.sum_le_sum fun k _ => hpoint k
    _ = ((1 : ℝ) / 2) * (∑ k : Fin n, |x k - a|) ^ 2 := by
      rw [← Finset.mul_sum]
      ring
example (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (a : ℝ) (h : a = ∑ i : Fin n, x i / n) : (∑ k : Fin n, (x k - a) ^ 2 ≤ ((1 : ℝ)/2) * (∑ k : Fin n, |x k - a|) ^ 2) := @DtrGoal n hn x a h
#print axioms DtrGoal
end G1_F0013_off2_5_2_full
namespace G1_F0013_off2_5_3_lemma
theorem DtrLemma53 (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (a : ℝ) (h : a = ∑ i : Fin n, x i / n) : ∑ k : Fin n, (x k - a) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, h, ← Finset.sum_div]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  field_simp
  ring
example (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (a : ℝ) (h : a = ∑ i : Fin n, x i / n) : (∑ k : Fin n, (x k - a) = 0) := @DtrLemma53 n hn x a h
#print axioms DtrLemma53
end G1_F0013_off2_5_3_lemma
namespace G1_F0013_on0_5_2_lemma
theorem DtrLemma52 (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (a : ℝ) (h : a = ∑ i : Fin n, x i / n) : ∑ k : Fin n, (x k - a) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  simp_rw [div_eq_mul_inv] at h
  rw [h, ← Finset.sum_mul]
  field_simp
  ring
example (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (a : ℝ) (h : a = ∑ i : Fin n, x i / n) : (∑ k : Fin n, (x k - a) = 0) := @DtrLemma52 n hn x a h
#print axioms DtrLemma52
end G1_F0013_on0_5_2_lemma
namespace G1_F0013_on0_6_1_lemma
theorem DtrLemma61 (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (a : ℝ) (h : a = ∑ i : Fin n, x i / n) : ∑ k : Fin n, (x k - a) = 0 := by
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h, ← Finset.sum_div]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  field_simp
  ring
example (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (a : ℝ) (h : a = ∑ i : Fin n, x i / n) : (∑ k : Fin n, (x k - a) = 0) := @DtrLemma61 n hn x a h
#print axioms DtrLemma61
end G1_F0013_on0_6_1_lemma
namespace G1_F0013_on2_5_1_lemma
theorem DtrLemma51 (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (a : ℝ) (h : a = ∑ i : Fin n, x i / n) : ∑ i : Fin n, (x i - a) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have ha : a * (n : ℝ) = ∑ i : Fin n, x i := by
    rw [h, ← Finset.sum_div]
    field_simp
  simp_rw [sub_eq_add_neg]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  nlinarith
example (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (a : ℝ) (h : a = ∑ i : Fin n, x i / n) : (∑ i : Fin n, (x i - a) = 0) := @DtrLemma51 n hn x a h
#print axioms DtrLemma51
end G1_F0013_on2_5_1_lemma
namespace G1_F0013_on2_5_2_lemma
theorem DtrLemma52 (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (a : ℝ) (h : a = ∑ i : Fin n, x i / n) : ∑ k : Fin n, (x k - a) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  simp_rw [div_eq_mul_inv] at h
  rw [h, ← Finset.sum_mul]
  field_simp
  ring
example (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (a : ℝ) (h : a = ∑ i : Fin n, x i / n) : (∑ k : Fin n, (x k - a) = 0) := @DtrLemma52 n hn x a h
#print axioms DtrLemma52
end G1_F0013_on2_5_2_lemma
namespace G1_F0013_on4_6_2_lemma
theorem DtrLemma62 (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (a : ℝ) (h : a = ∑ i : Fin n, x i / n) : ∑ k : Fin n, (x k - a) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hx : ∑ k : Fin n, x k = (n : ℝ) * a := by
    calc
      ∑ k : Fin n, x k = (∑ k : Fin n, x k / n) * n := by
        rw [← Finset.sum_div]
        field_simp
      _ = a * n := by rw [← h]
      _ = (n : ℝ) * a := mul_comm _ _
  rw [Finset.sum_sub_distrib, hx]
  simp
example (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (a : ℝ) (h : a = ∑ i : Fin n, x i / n) : (∑ k : Fin n, (x k - a) = 0) := @DtrLemma62 n hn x a h
#print axioms DtrLemma62
end G1_F0013_on4_6_2_lemma
namespace G1_F0137_off0_4_1_lemma
theorem DtrLemma41 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, b = a + 1 → Nat.Coprime a b := by
  intro a b h
  subst b
  simpa using (Nat.coprime_succ_self a).symm
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ a b : ℕ, b = a + 1 → Nat.Coprime a b) := @DtrLemma41 s h₀ h₁
#print axioms DtrLemma41
end G1_F0137_off0_4_1_lemma
namespace G1_F0137_off0_4_2_lemma
theorem DtrLemma42 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, Nat.Coprime a (a + 1) → Nat.Coprime (a + 1) a := by
  intro a b h
  simpa [Nat.add_comm] using h.symm
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ a b : ℕ, Nat.Coprime a (a + 1) → Nat.Coprime (a + 1) a) := @DtrLemma42 s h₀ h₁
#print axioms DtrLemma42
end G1_F0137_off0_4_2_lemma
namespace G1_F0137_off0_5_2_lemma
theorem DtrLemma52 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, Nat.Coprime a (a + 1) → Nat.Coprime (a + 1) a := by
  intro a b h
  exact h.symm
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ a b : ℕ, Nat.Coprime a (a + 1) → Nat.Coprime (a + 1) a) := @DtrLemma52 s h₀ h₁
#print axioms DtrLemma52
end G1_F0137_off0_5_2_lemma
namespace G1_F0137_off0_5_3_lemma
theorem DtrLemma53 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ (s : Finset ℕ) (f : ℕ → ℕ), Set.InjOn f (↑s) → (s.image f).card = s.card := by
  intro s f hinj
  exact Finset.card_image_of_injOn hinj
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ (s : Finset ℕ) (f : ℕ → ℕ), Set.InjOn f (↑s) → (s.image f).card = s.card) := @DtrLemma53 s h₀ h₁
#print axioms DtrLemma53
end G1_F0137_off0_5_3_lemma
namespace G1_F0137_off0_6_3_lemma
theorem DtrLemma63 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, 1 ≤ a → a ≤ 100 → 1 ≤ b → b ≤ 100 → (a + 1) / 2 = (b + 1) / 2 → a = b ∨ a + 1 = b ∨ b + 1 = a := by
  intro a b ha ha' hb hb' hab
  omega
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ a b : ℕ, 1 ≤ a → a ≤ 100 → 1 ≤ b → b ≤ 100 → (a + 1) / 2 = (b + 1) / 2 → a = b ∨ a + 1 = b ∨ b + 1 = a) := @DtrLemma63 s h₀ h₁
#print axioms DtrLemma63
end G1_F0137_off0_6_3_lemma
namespace G1_F0137_off0_6_4_lemma
theorem DtrLemma64 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ m n : ℕ, m + 1 = n ∨ n + 1 = m → Nat.Coprime m n := by
  intro m n h
  rcases h with h | h
  · subst n
    simpa [Nat.add_comm] using
      (Nat.coprime_add_self_right (m := m) (n := 1)).mpr (by simp)
  · subst m
    simpa [Nat.add_comm] using
      (Nat.coprime_add_self_right (m := n) (n := 1)).mpr (by simp)
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ m n : ℕ, m + 1 = n ∨ n + 1 = m → Nat.Coprime m n) := @DtrLemma64 s h₀ h₁
#print axioms DtrLemma64
end G1_F0137_off0_6_4_lemma
namespace G1_F0137_off2_4_1_lemma
theorem DtrLemma41 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ n : ℕ, Nat.Coprime n (n + 1) := by
  intro n
  simpa [Nat.add_comm] using (Nat.coprime_add_self_right (n := n) (m := 1)).2 (Nat.coprime_one_right n)
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ n : ℕ, Nat.Coprime n (n + 1)) := @DtrLemma41 s h₀ h₁
#print axioms DtrLemma41
end G1_F0137_off2_4_1_lemma
namespace G1_F0137_off2_4_2_lemma
theorem DtrLemma42 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, a + 1 = b → Nat.Coprime a b := by
  intro a b h
  subst b
  simpa [Nat.add_comm] using (Nat.coprime_add_self_right.mpr (Nat.coprime_one_right a))
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ a b : ℕ, a + 1 = b → Nat.Coprime a b) := @DtrLemma42 s h₀ h₁
#print axioms DtrLemma42
end G1_F0137_off2_4_2_lemma
namespace G1_F0137_off2_4_3_lemma
theorem DtrLemma43 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ n : ℕ, 1 ≤ n → n ≤ 100 → 1 ≤ (n + 1) / 2 ∧ (n + 1) / 2 ≤ 50 := by
  intro n h₁ h₂
  omega
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ n : ℕ, 1 ≤ n → n ≤ 100 → 1 ≤ (n + 1) / 2 ∧ (n + 1) / 2 ≤ 50) := @DtrLemma43 s h₀ h₁
#print axioms DtrLemma43
end G1_F0137_off2_4_3_lemma
namespace G1_F0137_off2_4_4_lemma
theorem DtrLemma44 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ k : ℕ, Nat.Coprime k (k + 1) := by
  intro k
  rw [Nat.add_comm k 1, Nat.coprime_add_self_right]
  exact Nat.coprime_one_right k
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ k : ℕ, Nat.Coprime k (k + 1)) := @DtrLemma44 s h₀ h₁
#print axioms DtrLemma44
end G1_F0137_off2_4_4_lemma
namespace G1_F0137_off2_5_2_lemma
theorem DtrLemma52 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (Finset.Icc 1 50).card = 50 := by
  simp
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ((Finset.Icc 1 50).card = 50) := @DtrLemma52 s h₀ h₁
#print axioms DtrLemma52
end G1_F0137_off2_5_2_lemma
namespace G1_F0137_off2_5_2_full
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
      _ = 50 := by simp
  omega
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ Nat.Coprime m n) := @DtrGoal s h₀ h₁
#print axioms DtrGoal
end G1_F0137_off2_5_2_full
namespace G1_F0137_off2_5_3_lemma
theorem DtrLemma53 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, 1 ≤ a → a ≤ 100 → 1 ≤ b → b ≤ 100 → (a + 1) / 2 = (b + 1) / 2 → a = b ∨ a + 1 = b ∨ b + 1 = a := by
  intro a b ha ha' hb hb' hab
  omega
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ a b : ℕ, 1 ≤ a → a ≤ 100 → 1 ≤ b → b ≤ 100 → (a + 1) / 2 = (b + 1) / 2 → a = b ∨ a + 1 = b ∨ b + 1 = a) := @DtrLemma53 s h₀ h₁
#print axioms DtrLemma53
end G1_F0137_off2_5_3_lemma
namespace G1_F0137_off2_6_1_lemma
theorem DtrLemma61 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, (a + 1) / 2 = (b + 1) / 2 → a ≤ b + 1 → b ≤ a + 1 → a = b ∨ a + 1 = b ∨ b + 1 = a := by
  intro a b h h₁ h₂
  by_cases hab : a = b
  · exact Or.inl hab
  · rcases lt_or_gt_of_ne hab with hlt | hgt
    · right; left; omega
    · right; right; omega
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ a b : ℕ, (a + 1) / 2 = (b + 1) / 2 → a ≤ b + 1 → b ≤ a + 1 → a = b ∨ a + 1 = b ∨ b + 1 = a) := @DtrLemma61 s h₀ h₁
#print axioms DtrLemma61
end G1_F0137_off2_6_1_lemma
namespace G1_F0137_off2_6_2_full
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
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ Nat.Coprime m n) := @DtrGoal s h₀ h₁
#print axioms DtrGoal
end G1_F0137_off2_6_2_full
namespace G1_F0137_off2_6_3_full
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
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ Nat.Coprime m n) := @DtrGoal s h₀ h₁
#print axioms DtrGoal
end G1_F0137_off2_6_3_full
namespace G1_F0137_off4_4_1_lemma
theorem DtrLemma41 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ m n : ℕ, 1 ≤ m → m ≤ 100 → 1 ≤ n → n ≤ 100 → (m + 1) / 2 = (n + 1) / 2 → m = n ∨ m + 1 = n ∨ n + 1 = m := by
  intro m n hm hm' hn hn' h
  have hmdiv : (m + 1) / 2 ≤ 50 := by omega
  have hndiv : (n + 1) / 2 ≤ 50 := by omega
  omega
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ m n : ℕ, 1 ≤ m → m ≤ 100 → 1 ≤ n → n ≤ 100 → (m + 1) / 2 = (n + 1) / 2 → m = n ∨ m + 1 = n ∨ n + 1 = m) := @DtrLemma41 s h₀ h₁
#print axioms DtrLemma41
end G1_F0137_off4_4_1_lemma
namespace G1_F0137_off4_4_2_lemma
theorem DtrLemma42 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ n : ℕ, 1 ≤ n → n ≤ 100 → 1 ≤ (n + 1) / 2 ∧ (n + 1) / 2 ≤ 50 := by
  intro n h₁ h₂
  omega
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ n : ℕ, 1 ≤ n → n ≤ 100 → 1 ≤ (n + 1) / 2 ∧ (n + 1) / 2 ≤ 50) := @DtrLemma42 s h₀ h₁
#print axioms DtrLemma42
end G1_F0137_off4_4_2_lemma
namespace G1_F0137_off4_4_4_lemma
theorem DtrLemma44 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ n : ℕ, Nat.Coprime n (n + 1) := by
  intro n
  simpa [Nat.add_comm] using (Nat.coprime_add_self_right n 1)
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ n : ℕ, Nat.Coprime n (n + 1)) := @DtrLemma44 s h₀ h₁
#print axioms DtrLemma44
end G1_F0137_off4_4_4_lemma
namespace G1_F0137_off4_5_1_lemma
theorem DtrLemma51 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ m n : ℕ, 1 ≤ m → m ≤ 100 → 1 ≤ n → n ≤ 100 → (m + 1) / 2 = (n + 1) / 2 → m = n ∨ m + 1 = n ∨ n + 1 = m := by
  intro m n hm hm' hn hn' h
  have hmdiv : (m + 1) / 2 ≤ 50 := by omega
  have hndiv : (n + 1) / 2 ≤ 50 := by omega
  omega
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ m n : ℕ, 1 ≤ m → m ≤ 100 → 1 ≤ n → n ≤ 100 → (m + 1) / 2 = (n + 1) / 2 → m = n ∨ m + 1 = n ∨ n + 1 = m) := @DtrLemma51 s h₀ h₁
#print axioms DtrLemma51
end G1_F0137_off4_5_1_lemma
namespace G1_F0137_off4_5_3_lemma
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
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ a b : ℕ, 1 ≤ a → a ≤ 100 → 1 ≤ b → b ≤ 100 → a ≠ b → (a + 1) / 2 = (b + 1) / 2 → Nat.Coprime a b) := @DtrLemma53 s h₀ h₁
#print axioms DtrLemma53
end G1_F0137_off4_5_3_lemma
namespace G1_F0137_off4_5_3_full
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
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ Nat.Coprime m n) := @DtrGoal s h₀ h₁
#print axioms DtrGoal
end G1_F0137_off4_5_3_full
namespace G1_F0137_off4_6_1_lemma
theorem DtrLemma41 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ m n : ℕ, 1 ≤ m → m ≤ 100 → 1 ≤ n → n ≤ 100 → (m + 1) / 2 = (n + 1) / 2 → m = n ∨ m + 1 = n ∨ n + 1 = m := by
  intro m n hm hm' hn hn' h
  have hmdiv : (m + 1) / 2 ≤ 50 := by omega
  have hndiv : (n + 1) / 2 ≤ 50 := by omega
  omega
theorem DtrLemma61 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ m n : ℕ, 1 ≤ m → m ≤ 100 → 1 ≤ n → n ≤ 100 → (m + 1) / 2 = (n + 1) / 2 → m = n ∨ m + 1 = n ∨ n + 1 = m := by
  exact (@DtrLemma41 s h₀ h₁)
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ m n : ℕ, 1 ≤ m → m ≤ 100 → 1 ≤ n → n ≤ 100 → (m + 1) / 2 = (n + 1) / 2 → m = n ∨ m + 1 = n ∨ n + 1 = m) := @DtrLemma61 s h₀ h₁
#print axioms DtrLemma61
end G1_F0137_off4_6_1_lemma
namespace G1_F0137_off4_6_3_lemma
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
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ a b : ℕ, 1 ≤ a → a ≤ 100 → 1 ≤ b → b ≤ 100 → a ≠ b → (a + 1) / 2 = (b + 1) / 2 → Nat.Coprime a b) := @DtrLemma63 s h₀ h₁
#print axioms DtrLemma63
end G1_F0137_off4_6_3_lemma
namespace G1_F0137_off4_6_3_full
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
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ Nat.Coprime m n) := @DtrGoal s h₀ h₁
#print axioms DtrGoal
end G1_F0137_off4_6_3_full
namespace G1_F0137_on0_4_2_full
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
      _ = 50 := by simp
  omega
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ Nat.Coprime m n) := @DtrGoal s h₀ h₁
#print axioms DtrGoal
end G1_F0137_on0_4_2_full
namespace G1_F0137_on0_5_2_lemma
theorem DtrLemma52 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ n : ℕ, 1 ≤ n → n ≤ 100 → 1 ≤ (n + 1) / 2 ∧ (n + 1) / 2 ≤ 50 := by
  intro n h₁ h₂
  omega
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ n : ℕ, 1 ≤ n → n ≤ 100 → 1 ≤ (n + 1) / 2 ∧ (n + 1) / 2 ≤ 50) := @DtrLemma52 s h₀ h₁
#print axioms DtrLemma52
end G1_F0137_on0_5_2_lemma
namespace G1_F0137_on0_5_2_full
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
      _ = 50 := by simp
  omega
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ Nat.Coprime m n) := @DtrGoal s h₀ h₁
#print axioms DtrGoal
end G1_F0137_on0_5_2_full
namespace G1_F0137_on0_6_2_lemma
theorem DtrLemma62 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ (s : Finset ℕ) (f : ℕ → ℕ), s.image f ⊆ Finset.Icc 1 50 → (s.image f).card ≤ 50 := by
  intro s f h
  have hc := Finset.card_le_card h
  simpa using hc
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ (s : Finset ℕ) (f : ℕ → ℕ), s.image f ⊆ Finset.Icc 1 50 → (s.image f).card ≤ 50) := @DtrLemma62 s h₀ h₁
#print axioms DtrLemma62
end G1_F0137_on0_6_2_lemma
namespace G1_F0137_on0_6_2_full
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
    have hc' := Finset.card_le_card himg
    simpa using hc'
  omega
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ Nat.Coprime m n) := @DtrGoal s h₀ h₁
#print axioms DtrGoal
end G1_F0137_on0_6_2_full
namespace G1_F0137_on0_6_3_full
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
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ Nat.Coprime m n) := @DtrGoal s h₀ h₁
#print axioms DtrGoal
end G1_F0137_on0_6_3_full
namespace G1_F0137_on2_4_1_lemma
theorem DtrLemma41 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, 1 ≤ a → a ≤ 100 → 1 ≤ b → b ≤ 100 → (a + 1) / 2 = (b + 1) / 2 → a ≠ b → Nat.Coprime a b := by
  intro a b ha ha' hb hb' h hab
  have hc : a + 1 = b ∨ b + 1 = a := by omega
  rcases hc with hc | hc
  · subst b
    simpa [Nat.add_comm] using (Nat.coprime_add_self_right 1 a).symm
  · subst a
    simpa [Nat.add_comm] using Nat.coprime_add_self_right 1 b
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ a b : ℕ, 1 ≤ a → a ≤ 100 → 1 ≤ b → b ≤ 100 → (a + 1) / 2 = (b + 1) / 2 → a ≠ b → Nat.Coprime a b) := @DtrLemma41 s h₀ h₁
#print axioms DtrLemma41
end G1_F0137_on2_4_1_lemma
namespace G1_F0137_on2_4_2_lemma
theorem DtrLemma42 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, a + 1 = b → Nat.Coprime a b := by
  intro a b h
  subst b
  simpa [Nat.add_comm] using
    (Nat.coprime_add_self_right.mpr (Nat.coprime_one_right a))
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ a b : ℕ, a + 1 = b → Nat.Coprime a b) := @DtrLemma42 s h₀ h₁
#print axioms DtrLemma42
end G1_F0137_on2_4_2_lemma
namespace G1_F0137_on2_4_3_lemma
theorem DtrLemma43 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ n : ℕ, 1 ≤ n → n ≤ 100 → 1 ≤ (n + 1) / 2 ∧ (n + 1) / 2 ≤ 50 := by
  intro n h₁ h₂
  omega
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ n : ℕ, 1 ≤ n → n ≤ 100 → 1 ≤ (n + 1) / 2 ∧ (n + 1) / 2 ≤ 50) := @DtrLemma43 s h₀ h₁
#print axioms DtrLemma43
end G1_F0137_on2_4_3_lemma
namespace G1_F0137_on2_4_4_lemma
theorem DtrLemma44 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ n : ℕ, n ∈ Finset.Icc 1 100 → (n + 1) / 2 ∈ Finset.Icc 1 50 := by
  intro n hn
  simp only [Finset.mem_Icc] at hn ⊢
  omega
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ n : ℕ, n ∈ Finset.Icc 1 100 → (n + 1) / 2 ∈ Finset.Icc 1 50) := @DtrLemma44 s h₀ h₁
#print axioms DtrLemma44
end G1_F0137_on2_4_4_lemma
namespace G1_F0137_on2_5_2_full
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
  have hc : s.card = (s.image f).card := (Finset.card_image_of_injOn hinj).symm
  have himg : s.image f ⊆ Finset.Icc 1 50 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
    exact hf n hn
  have hcard : (s.image f).card ≤ 50 := by
    have hle := Finset.card_le_card himg
    simpa using hle
  omega
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ Nat.Coprime m n) := @DtrGoal s h₀ h₁
#print axioms DtrGoal
end G1_F0137_on2_5_2_full
namespace G1_F0137_on2_5_3_lemma
theorem DtrLemma53 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ (s : Finset ℕ) (f : ℕ → ℕ), Set.InjOn f (↑s) → (Finset.image f s).card = s.card := by
  intro s f h
  exact Finset.card_image_of_injOn h
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ (s : Finset ℕ) (f : ℕ → ℕ), Set.InjOn f (↑s) → (Finset.image f s).card = s.card) := @DtrLemma53 s h₀ h₁
#print axioms DtrLemma53
end G1_F0137_on2_5_3_lemma
namespace G1_F0137_on2_6_1_full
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
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ Nat.Coprime m n) := @DtrGoal s h₀ h₁
#print axioms DtrGoal
end G1_F0137_on2_6_1_full
namespace G1_F0137_on4_4_3_lemma
theorem DtrLemma43 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ n : ℕ, Nat.Coprime n (n + 1) := by
  intro n
  simp [Nat.coprime_add_self_right, Nat.add_comm]
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ n : ℕ, Nat.Coprime n (n + 1)) := @DtrLemma43 s h₀ h₁
#print axioms DtrLemma43
end G1_F0137_on4_4_3_lemma
namespace G1_F0137_on4_4_4_lemma
theorem DtrLemma44 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, (a + 1) / 2 = (b + 1) / 2 → a = b ∨ a + 1 = b ∨ b + 1 = a := by
  intro a b h
  omega
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ a b : ℕ, (a + 1) / 2 = (b + 1) / 2 → a = b ∨ a + 1 = b ∨ b + 1 = a) := @DtrLemma44 s h₀ h₁
#print axioms DtrLemma44
end G1_F0137_on4_4_4_lemma
namespace G1_F0137_on4_5_1_lemma
theorem DtrLemma51 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, Nat.Coprime a b → Nat.Coprime b a := by
  intro a b h
  exact h.symm
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ a b : ℕ, Nat.Coprime a b → Nat.Coprime b a) := @DtrLemma51 s h₀ h₁
#print axioms DtrLemma51
end G1_F0137_on4_5_1_lemma
namespace G1_F0137_on4_5_2_lemma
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
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ a b : ℕ, (a + 1) / 2 = (b + 1) / 2 → a ≠ b → Nat.Coprime a b) := @DtrLemma52 s h₀ h₁
#print axioms DtrLemma52
end G1_F0137_on4_5_2_lemma
namespace G1_F0137_on4_5_3_lemma
theorem DtrLemma44 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, (a + 1) / 2 = (b + 1) / 2 → a = b ∨ a + 1 = b ∨ b + 1 = a := by
  intro a b h
  omega
theorem DtrLemma53 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, (a + 1) / 2 = (b + 1) / 2 → a = b ∨ a + 1 = b ∨ b + 1 = a := by
  exact (@DtrLemma44 s h₀ h₁)
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ a b : ℕ, (a + 1) / 2 = (b + 1) / 2 → a = b ∨ a + 1 = b ∨ b + 1 = a) := @DtrLemma53 s h₀ h₁
#print axioms DtrLemma53
end G1_F0137_on4_5_3_lemma
namespace G1_F0137_on4_5_4_lemma
theorem DtrLemma44 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, (a + 1) / 2 = (b + 1) / 2 → a = b ∨ a + 1 = b ∨ b + 1 = a := by
  intro a b h
  omega
theorem DtrLemma54 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, (a + 1) / 2 = (b + 1) / 2 → a = b ∨ a + 1 = b ∨ b + 1 = a := by
  exact (@DtrLemma44 s h₀ h₁)
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ a b : ℕ, (a + 1) / 2 = (b + 1) / 2 → a = b ∨ a + 1 = b ∨ b + 1 = a) := @DtrLemma54 s h₀ h₁
#print axioms DtrLemma54
end G1_F0137_on4_5_4_lemma
namespace G1_F0137_on4_5_4_full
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
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ Nat.Coprime m n) := @DtrGoal s h₀ h₁
#print axioms DtrGoal
end G1_F0137_on4_5_4_full
namespace G1_F0137_on4_6_4_lemma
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
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ a b : ℕ, (a + 1) / 2 = (b + 1) / 2 → a ≠ b → Nat.Coprime a b) := @DtrLemma64 s h₀ h₁
#print axioms DtrLemma64
end G1_F0137_on4_6_4_lemma
namespace G1_F0137_prefix_1_3_lemma
theorem DtrLemma13 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a b : ℕ, a + 1 = b → Nat.Coprime a b := by
  intro a b h
  subst b
  simpa [Nat.add_comm] using (Nat.coprime_add_self_left 1 a).symm
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ a b : ℕ, a + 1 = b → Nat.Coprime a b) := @DtrLemma13 s h₀ h₁
#print axioms DtrLemma13
end G1_F0137_prefix_1_3_lemma
namespace G1_F0137_prefix_2_3_lemma
theorem DtrLemma23 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ n : ℕ, 1 ≤ n → n ≤ 100 → 1 ≤ (n + 1) / 2 ∧ (n + 1) / 2 ≤ 50 := by
  intro n h₁ h₂
  omega
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ n : ℕ, 1 ≤ n → n ≤ 100 → 1 ≤ (n + 1) / 2 ∧ (n + 1) / 2 ≤ 50) := @DtrLemma23 s h₀ h₁
#print axioms DtrLemma23
end G1_F0137_prefix_2_3_lemma
namespace G1_F0137_prefix_3_2_lemma
theorem DtrLemma32 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∀ a : ℕ, Nat.Coprime a (a + 1) := by
  intro a
  simpa [Nat.add_comm] using (Nat.coprime_add_self_right.mpr (Nat.coprime_one_right a))
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : (∀ a : ℕ, Nat.Coprime a (a + 1)) := @DtrLemma32 s h₀ h₁
#print axioms DtrLemma32
end G1_F0137_prefix_3_2_lemma
namespace G1_F2634_off0_4_1_lemma
theorem DtrLemma41 (a b : ℕ) (h : 0 < a ∧ 0 < b) : 0 < b → 1 < (a + b) ^ 2 + b ^ 2 := by
  intro hb
  nlinarith [sq_nonneg b]
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : (0 < b → 1 < (a + b) ^ 2 + b ^ 2) := @DtrLemma41 a b h
#print axioms DtrLemma41
end G1_F2634_off0_4_1_lemma
namespace G1_F2634_off0_4_2_lemma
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
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : ((a - b) ^ 2 + b ^ 2 = 1 → a = 1 ∧ b = 1) := @DtrLemma42 a b h
#print axioms DtrLemma42
end G1_F2634_off0_4_2_lemma
namespace G1_F2634_off0_4_4_lemma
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
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : ((a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1) := @DtrLemma44 a b h
#print axioms DtrLemma44
end G1_F2634_off0_4_4_lemma
namespace G1_F2634_off0_5_1_lemma
theorem DtrLemma51 (a b : ℕ) (h : 0 < a ∧ 0 < b) : 0 < a → 0 < b → 1 < (a + b) ^ 2 + b ^ 2 := by
  intro ha hb
  nlinarith [sq_nonneg b]
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : (0 < a → 0 < b → 1 < (a + b) ^ 2 + b ^ 2) := @DtrLemma51 a b h
#print axioms DtrLemma51
end G1_F2634_off0_5_1_lemma
namespace G1_F2634_off0_5_3_lemma
theorem DtrLemma53 (a b : ℕ) (h : 0 < a ∧ 0 < b) : 2 * a * b ≤ a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : (2 * a * b ≤ a ^ 2 + 2 * b ^ 2) := @DtrLemma53 a b h
#print axioms DtrLemma53
end G1_F2634_off0_5_3_lemma
namespace G1_F2634_off0_5_4_lemma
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
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : ((a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1) := @DtrLemma54 a b h
#print axioms DtrLemma54
end G1_F2634_off0_5_4_lemma
namespace G1_F2634_off0_6_1_lemma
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
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : ((a - b) ^ 2 + b ^ 2 = 1 → a = 1 ∧ b = 1) := @DtrLemma61 a b h
#print axioms DtrLemma61
end G1_F2634_off0_6_1_lemma
namespace G1_F2634_off0_6_4_lemma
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
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : ((a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1) := @DtrLemma64 a b h
#print axioms DtrLemma64
end G1_F2634_off0_6_4_lemma
namespace G1_F2634_off2_4_2_lemma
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
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : ((a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1) := @DtrLemma42 a b h
#print axioms DtrLemma42
end G1_F2634_off2_4_2_lemma
namespace G1_F2634_off2_4_4_lemma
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
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : ((a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1) := @DtrLemma44 a b h
#print axioms DtrLemma44
end G1_F2634_off2_4_4_lemma
namespace G1_F2634_off2_5_1_lemma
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
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : ((a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1) := @DtrLemma51 a b h
#print axioms DtrLemma51
end G1_F2634_off2_5_1_lemma
namespace G1_F2634_off2_5_2_lemma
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
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : ((a - b) ^ 2 + b ^ 2 = 1 → a = 1 ∧ b = 1) := @DtrLemma52 a b h
#print axioms DtrLemma52
end G1_F2634_off2_5_2_lemma
namespace G1_F2634_off2_5_3_lemma
theorem DtrLemma53 (a b : ℕ) (h : 0 < a ∧ 0 < b) : 2 * a * b ≤ a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : (2 * a * b ≤ a ^ 2 + 2 * b ^ 2) := @DtrLemma53 a b h
#print axioms DtrLemma53
end G1_F2634_off2_5_3_lemma
namespace G1_F2634_off2_5_4_lemma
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
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : ((a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1) := @DtrLemma54 a b h
#print axioms DtrLemma54
end G1_F2634_off2_5_4_lemma
namespace G1_F2634_off2_6_1_lemma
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
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : ((a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1) := @DtrLemma61 a b h
#print axioms DtrLemma61
end G1_F2634_off2_6_1_lemma
namespace G1_F2634_off2_6_2_lemma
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
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : ((a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1) := @DtrLemma62 a b h
#print axioms DtrLemma62
end G1_F2634_off2_6_2_lemma
namespace G1_F2634_off2_6_3_lemma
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
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : ((a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1) := @DtrLemma63 a b h
#print axioms DtrLemma63
end G1_F2634_off2_6_3_lemma
namespace G1_F2634_off2_6_4_lemma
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
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : ((a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1) := @DtrLemma64 a b h
#print axioms DtrLemma64
end G1_F2634_off2_6_4_lemma
namespace G1_F2634_off4_5_1_lemma
theorem DtrLemma51 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → 0 < b → a = 1 ∧ b = 1 := by
  intro he hb
  have hs := sq_nonneg ((a : ℤ) - b)
  have hb1 : (1 : ℤ) ≤ b := by exact_mod_cast hb
  have hbs : (b : ℤ) ^ 2 ≤ 1 := by nlinarith
  have hb' : b = 1 := by nlinarith
  subst b
  have ha : a = 1 := by nlinarith [sq_nonneg ((a : ℤ) - 1)]
  exact ⟨ha, rfl⟩
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : ((a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → 0 < b → a = 1 ∧ b = 1) := @DtrLemma51 a b h
#print axioms DtrLemma51
end G1_F2634_off4_5_1_lemma
namespace G1_F2634_off4_5_2_lemma
theorem DtrLemma52 (a b : ℕ) (h : 0 < a ∧ 0 < b) : ∀ a b : ℕ, ∃ d : ℕ, (a = b + d ∨ b = a + d) ∧ a ^ 4 + 4 * b ^ 4 = (d ^ 2 + b ^ 2) * (a ^ 2 + 2 * a * b + 2 * b ^ 2) := by
  intro a b
  rcases le_total a b with hab | hba
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    refine ⟨d, Or.inr rfl, ?_⟩
    ring
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    refine ⟨d, Or.inl rfl, ?_⟩
    ring
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : (∀ a b : ℕ, ∃ d : ℕ, (a = b + d ∨ b = a + d) ∧ a ^ 4 + 4 * b ^ 4 = (d ^ 2 + b ^ 2) * (a ^ 2 + 2 * a * b + 2 * b ^ 2)) := @DtrLemma52 a b h
#print axioms DtrLemma52
end G1_F2634_off4_5_2_lemma
namespace G1_F2634_off4_5_3_lemma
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
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : ((a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 - 2 * (a : ℤ) * (b : ℤ) = 1 → a = 1 ∧ b = 1) := @DtrLemma53 a b h
#print axioms DtrLemma53
end G1_F2634_off4_5_3_lemma
namespace G1_F2634_off4_6_2_lemma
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
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : ((a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1) := @DtrLemma62 a b h
#print axioms DtrLemma62
end G1_F2634_off4_6_2_lemma
namespace G1_F2634_on0_4_1_lemma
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
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : ((a - b) ^ 2 + b ^ 2 = 1 → a = 1 ∧ b = 1) := @DtrLemma41 a b h
#print axioms DtrLemma41
end G1_F2634_on0_4_1_lemma
namespace G1_F2634_on0_5_4_lemma
theorem DtrLemma54 (a b : ℕ) (h : 0 < a ∧ 0 < b) : 2 * a * b ≤ a ^ 2 + 2 * b ^ 2 := by
  have hz : 0 ≤ ((a : ℤ) - b) ^ 2 := sq_nonneg _
  have hz' : (2 : ℤ) * a * b ≤ (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 := by
    nlinarith
  exact_mod_cast hz'
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : (2 * a * b ≤ a ^ 2 + 2 * b ^ 2) := @DtrLemma54 a b h
#print axioms DtrLemma54
end G1_F2634_on0_5_4_lemma
namespace G1_F2634_on0_6_1_lemma
theorem DtrLemma61 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a - b) ^ 2 + b ^ 2 = 1 → a = 1 ∧ b = 1 := by
  intro hh
  have hb : b ≤ 1 := by nlinarith [sq_nonneg b]
  have ha : a - b ≤ 1 := by nlinarith [sq_nonneg (a - b)]
  interval_cases b <;> simp_all <;> omega
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : ((a - b) ^ 2 + b ^ 2 = 1 → a = 1 ∧ b = 1) := @DtrLemma61 a b h
#print axioms DtrLemma61
end G1_F2634_on0_6_1_lemma
namespace G1_F2634_on2_4_3_lemma
theorem DtrLemma43 (a b : ℕ) (h : 0 < a ∧ 0 < b) : b ≤ a → a ^ 4 + 4 * b ^ 4 = ((a - b) ^ 2 + b ^ 2) * (a ^ 2 + 2 * a * b + 2 * b ^ 2) := by
  intro hba
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hba
  have hc : b + c - b = c := by omega
  simp only [hc]
  ring
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : (b ≤ a → a ^ 4 + 4 * b ^ 4 = ((a - b) ^ 2 + b ^ 2) * (a ^ 2 + 2 * a * b + 2 * b ^ 2)) := @DtrLemma43 a b h
#print axioms DtrLemma43
end G1_F2634_on2_4_3_lemma
namespace G1_F2634_on2_4_4_lemma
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
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : ((a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1) := @DtrLemma44 a b h
#print axioms DtrLemma44
end G1_F2634_on2_4_4_lemma
namespace G1_F2634_on2_5_3_lemma
theorem DtrLemma53 (a b : ℕ) (h : 0 < a ∧ 0 < b) : 0 < a → 0 < b → 1 < a ^ 2 + 2 * a * b + 2 * b ^ 2 := by
  intro ha hb
  have ha0 : 0 ≤ a := Nat.zero_le a
  have hb0 : 0 ≤ b := Nat.zero_le b
  have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
  nlinarith [sq_nonneg a, mul_nonneg ha0 hb0]
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : (0 < a → 0 < b → 1 < a ^ 2 + 2 * a * b + 2 * b ^ 2) := @DtrLemma53 a b h
#print axioms DtrLemma53
end G1_F2634_on2_5_3_lemma
namespace G1_F2634_on2_6_2_lemma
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
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : ((a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1) := @DtrLemma62 a b h
#print axioms DtrLemma62
end G1_F2634_on2_6_2_lemma
namespace G1_F2634_on2_6_4_lemma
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
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a ^ 2 + 2 * b ^ 2 - 2 * a * b = 1 → a = 1 ∧ b = 1) := @DtrLemma64 a b h
#print axioms DtrLemma64
end G1_F2634_on2_6_4_lemma
namespace G1_F2634_on4_4_3_lemma
theorem DtrLemma43 (a b : ℕ) (h : 0 < a ∧ 0 < b) : ∀ x y : ℕ, x ^ 2 + y ^ 2 = 1 → 0 < y → y = 1 ∧ x = 0 := by
  intro x y h hy
  have hy1 : y ≤ 1 := by nlinarith [sq_nonneg x]
  have hy' : y = 1 := by omega
  subst y
  constructor
  · rfl
  · have hx : x ^ 2 = 0 := by simpa using h
    nlinarith [sq_nonneg x]
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : (∀ x y : ℕ, x ^ 2 + y ^ 2 = 1 → 0 < y → y = 1 ∧ x = 0) := @DtrLemma43 a b h
#print axioms DtrLemma43
end G1_F2634_on4_4_3_lemma
namespace G1_F2634_on4_5_3_lemma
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
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : (∀ x y : ℕ, x ^ 2 + y ^ 2 = 1 → 0 < x → x = 1 ∧ y = 0) := @DtrLemma53 a b h
#print axioms DtrLemma53
end G1_F2634_on4_5_3_lemma
namespace G1_F2634_on4_6_2_lemma
theorem DtrLemma62 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a ^ 2 + 2 * b ^ 2 + 2 * a * b = 1) → False := by
  intro hh
  have ha := h.1
  have hb := h.2
  nlinarith
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : ((a ^ 2 + 2 * b ^ 2 + 2 * a * b = 1) → False) := @DtrLemma62 a b h
#print axioms DtrLemma62
end G1_F2634_on4_6_2_lemma
namespace G1_F2634_prefix_1_4_lemma
theorem DtrLemma14 (a b : ℕ) (h : 0 < a ∧ 0 < b) : Nat.Prime (1 ^ 4 + 4 * 1 ^ 4) := by
  norm_num [Nat.prime_def_lt]
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : (Nat.Prime (1 ^ 4 + 4 * 1 ^ 4)) := @DtrLemma14 a b h
#print axioms DtrLemma14
end G1_F2634_prefix_1_4_lemma
namespace G1_F2634_prefix_2_1_lemma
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
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : ((a - b) ^ 2 + b ^ 2 = 1 → a = 1 ∧ b = 1) := @DtrLemma21 a b h
#print axioms DtrLemma21
end G1_F2634_prefix_2_1_lemma
namespace G1_F2634_prefix_2_4_lemma
theorem DtrLemma24 (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1 := by
  intro he
  have hz : ((a : ℤ) - b) ^ 2 + (b : ℤ) ^ 2 = 1 := by nlinarith
  have hb : (b : ℤ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  have hb0 : 0 ≤ (b : ℤ) := by positivity
  have hb1 : (b : ℤ) = 1 := by nlinarith
  have ha1 : (a : ℤ) = 1 := by nlinarith
  exact ⟨by exact_mod_cast ha1, by exact_mod_cast hb1⟩
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : ((a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1) := @DtrLemma24 a b h
#print axioms DtrLemma24
end G1_F2634_prefix_2_4_lemma
namespace G1_F2634_prefix_3_4_lemma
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
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : (a ^ 2 + 2 * b ^ 2 - 2 * a * b = 1 → a = 1 ∧ b = 1) := @DtrLemma34 a b h
#print axioms DtrLemma34
end G1_F2634_prefix_3_4_lemma
namespace G1_F2864_prefix_3_3_lemma
theorem DtrLemma33 (a b : ℤ) (f : ℝ → ℝ) (hf : ∀ x, f x = x ^ 2 + a * x + b) (h : ∀ x : ℤ, f x > 0) : (a : ℝ) ^ 2 - 4 * (b : ℝ) ≤ 0 := by
  rcases Int.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn : f ((-k : ℤ) : ℝ) > 0 := h (-k)
    rw [hf] at hn
    push_cast at hn
    have hc : (a : ℝ) ^ 2 - 4 * (b : ℝ) < 1 := by
      rw [hk] at hn ⊢
      push_cast at hn ⊢
      nlinarith
    have hi : (a ^ 2 - 4 * b : ℤ) < 1 := by exact_mod_cast hc
    have hz : a ^ 2 - 4 * b ≤ 0 := by omega
    exact_mod_cast hz
  · have hn : f ((-k - 1 : ℤ) : ℝ) > 0 := h (-k - 1)
    rw [hf] at hn
    push_cast at hn
    have hc : (a : ℝ) ^ 2 - 4 * (b : ℝ) < 1 := by
      rw [hk] at hn ⊢
      push_cast at hn ⊢
      nlinarith
    have hi : (a ^ 2 - 4 * b : ℤ) < 1 := by exact_mod_cast hc
    have hz : a ^ 2 - 4 * b ≤ 0 := by omega
    exact_mod_cast hz
example (a b : ℤ) (f : ℝ → ℝ) (hf : ∀ x, f x = x ^ 2 + a * x + b) (h : ∀ x : ℤ, f x > 0) : ((a : ℝ) ^ 2 - 4 * (b : ℝ) ≤ 0) := @DtrLemma33 a b f hf h
#print axioms DtrLemma33
end G1_F2864_prefix_3_3_lemma
namespace G1_F2864_prefix_3_3_full
theorem DtrGoal (a b : ℤ) (f : ℝ → ℝ) (hf : ∀ x, f x = x ^ 2 + a * x + b) (h : ∀ x : ℤ, f x > 0) : ∀ x : ℝ, f x ≥ 0 := by
  have hc : (a : ℝ) ^ 2 - 4 * (b : ℝ) ≤ 0 := by
    rcases Int.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hn : f ((-k : ℤ) : ℝ) > 0 := h (-k)
      rw [hf] at hn
      push_cast at hn
      have hc : (a : ℝ) ^ 2 - 4 * (b : ℝ) < 1 := by
        rw [hk] at hn ⊢
        push_cast at hn ⊢
        nlinarith
      have hi : (a ^ 2 - 4 * b : ℤ) < 1 := by exact_mod_cast hc
      have hz : a ^ 2 - 4 * b ≤ 0 := by omega
      exact_mod_cast hz
    · have hn : f ((-k - 1 : ℤ) : ℝ) > 0 := h (-k - 1)
      rw [hf] at hn
      push_cast at hn
      have hc : (a : ℝ) ^ 2 - 4 * (b : ℝ) < 1 := by
        rw [hk] at hn ⊢
        push_cast at hn ⊢
        nlinarith
      have hi : (a ^ 2 - 4 * b : ℤ) < 1 := by exact_mod_cast hc
      have hz : a ^ 2 - 4 * b ≤ 0 := by omega
      exact_mod_cast hz
  intro x
  rw [hf]
  nlinarith [sq_nonneg (2 * x + (a : ℝ))]
example (a b : ℤ) (f : ℝ → ℝ) (hf : ∀ x, f x = x ^ 2 + a * x + b) (h : ∀ x : ℤ, f x > 0) : (∀ x : ℝ, f x ≥ 0) := @DtrGoal a b f hf h
#print axioms DtrGoal
end G1_F2864_prefix_3_3_full
namespace G1_M017_prefix_2_3_lemma
theorem DtrLemma23  : ∀ n : ℕ, ∏ k ∈ Finset.Icc (1 : ℕ) n, ((4 : ℝ) * k + 4) / (4 * k) = (n + 1 : ℝ) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    push_cast
    ring
example  : (∀ n : ℕ, ∏ k ∈ Finset.Icc (1 : ℕ) n, ((4 : ℝ) * k + 4) / (4 * k) = (n + 1 : ℝ)) := @DtrLemma23 
#print axioms DtrLemma23
end G1_M017_prefix_2_3_lemma
namespace G1_M017_prefix_3_2_lemma
theorem DtrLemma32  : ∀ n : ℕ, 1 ≤ 1 + n := by
  intro n
  omega
example  : (∀ n : ℕ, 1 ≤ 1 + n) := @DtrLemma32 
#print axioms DtrLemma32
end G1_M017_prefix_3_2_lemma
namespace G1_M017_prefix_3_3_lemma
theorem DtrLemma33  : (501 : ℝ) + 1 = 502 := by
  norm_num
example  : ((501 : ℝ) + 1 = 502) := @DtrLemma33 
#print axioms DtrLemma33
end G1_M017_prefix_3_3_lemma
namespace G1_M017_prefix_3_4_full
theorem DtrGoal  : ∏ k ∈ Finset.Icc (1 : ℕ) 501, ((4 : ℝ) * k + 4) / (4 * k) = (502) := by
  simpa using (by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
      push_cast
      field_simp : ∀ n : ℕ, ∏ k ∈ Finset.Icc 1 n, ((4 : ℝ) * k + 4) / (4 * k) = (n + 1 : ℕ)) 501
example  : (∏ k ∈ Finset.Icc (1 : ℕ) 501, ((4 : ℝ) * k + 4) / (4 * k) = (502)) := @DtrGoal 
#print axioms DtrGoal
end G1_M017_prefix_3_4_full
namespace G1_M095_prefix_3_4_full
theorem DtrGoal  : IsGreatest { x^2 - 6 * x + y^2 | (x : ℝ) (y : ℝ) (h₀ : abs (x + y) + abs (x - y) = 2)} (8) := by
  constructor
  · refine ⟨-1, 1, ?_, ?_⟩ <;> norm_num
  · rintro z ⟨x, y, h₀, rfl⟩
    have hx : 2 * |x| ≤ 2 := by
      calc
        2 * |x| = |(x + y) + (x - y)| := by
          rw [show x + y + (x - y) = 2 * x by ring, abs_mul]
          norm_num
        _ ≤ |x + y| + |x - y| := abs_add_le _ _
        _ = 2 := h₀
    have hy : 2 * |y| ≤ 2 := by
      calc
        2 * |y| = |(x + y) + -(x - y)| := by
          rw [show x + y + -(x - y) = 2 * y by ring, abs_mul]
          norm_num
        _ ≤ |x + y| + |-(x - y)| := abs_add_le _ _
        _ = |x + y| + |x - y| := by rw [abs_neg]
        _ = 2 := h₀
    have hxb := abs_le.mp (show |x| ≤ 1 by linarith)
    have hyb := abs_le.mp (show |y| ≤ 1 by linarith)
    have hxs : x ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hxb.2) (sub_nonneg.mpr hxb.1)]
    have hys : y ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hyb.2) (sub_nonneg.mpr hyb.1)]
    linarith
example  : (IsGreatest { x^2 - 6 * x + y^2 | (x : ℝ) (y : ℝ) (h₀ : abs (x + y) + abs (x - y) = 2)} (8)) := @DtrGoal 
#print axioms DtrGoal
end G1_M095_prefix_3_4_full
namespace G1_M159_off0_5_2_full
theorem DtrGoal  : IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13) := by
  constructor
  · exact ⟨6, by norm_num, by norm_num⟩
  · intro a ha
    rcases ha with ⟨n, hn, rfl⟩
    exact Nat.le_of_dvd (by norm_num) (by
      have h : Nat.gcd (n + 7) (2 * n + 1) ∣ (n + 7) * 2 :=
        dvd_mul_of_dvd_left (Nat.gcd_dvd_left (n + 7) (2 * n + 1)) 2
      have hs := Nat.dvd_sub h (Nat.gcd_dvd_right (n + 7) (2 * n + 1))
      convert hs using 1 <;> omega)
example  : (IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13)) := @DtrGoal 
#print axioms DtrGoal
end G1_M159_off0_5_2_full
namespace G1_M159_off0_6_1_lemma
theorem DtrLemma61  : ∀ n : ℕ, (n + 7).gcd (2 * n + 1) ∣ 13 := by
  intro n
  have h1 := Nat.gcd_dvd_left (n + 7) (2 * n + 1)
  have h2 := Nat.gcd_dvd_right (n + 7) (2 * n + 1)
  have h := Nat.dvd_sub (dvd_mul_of_dvd_left h1 2) h2
  have he : (n + 7) * 2 - (2 * n + 1) = 13 := by omega
  rwa [he] at h
example  : (∀ n : ℕ, (n + 7).gcd (2 * n + 1) ∣ 13) := @DtrLemma61 
#print axioms DtrLemma61
end G1_M159_off0_6_1_lemma
namespace G1_M159_off0_6_1_full
theorem DtrGoal  : IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13) := by
  constructor
  · refine ⟨6, by decide, ?_⟩
    simp
  · intro x hx
    rcases hx with ⟨n, hn, rfl⟩
    exact Nat.le_of_dvd (by decide) (by
      have h1 := Nat.gcd_dvd_left (n + 7) (2 * n + 1)
      have h2 := Nat.gcd_dvd_right (n + 7) (2 * n + 1)
      have h := Nat.dvd_sub (dvd_mul_of_dvd_left h1 2) h2
      have he : (n + 7) * 2 - (2 * n + 1) = 13 := by omega
      rwa [he] at h)
example  : (IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13)) := @DtrGoal 
#print axioms DtrGoal
end G1_M159_off0_6_1_full
namespace G1_M159_off0_6_2_lemma
theorem DtrLemma62  : ∀ n : ℕ, Nat.gcd (n + 7) (2 * n + 1) ∣ 13 := by
  intro n
  have h : Nat.gcd (n + 7) (2 * n + 1) ∣ (n + 7) * 2 :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_left (n + 7) (2 * n + 1)) 2
  have hs := Nat.dvd_sub h (Nat.gcd_dvd_right (n + 7) (2 * n + 1))
  convert hs using 1 <;> omega
example  : (∀ n : ℕ, Nat.gcd (n + 7) (2 * n + 1) ∣ 13) := @DtrLemma62 
#print axioms DtrLemma62
end G1_M159_off0_6_2_lemma
namespace G1_M159_off0_6_2_full
theorem DtrGoal  : IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13) := by
  constructor
  · exact ⟨6, by norm_num, by norm_num⟩
  · intro a ha
    rcases ha with ⟨n, hn, rfl⟩
    exact Nat.le_of_dvd (by norm_num) (by
      have h : Nat.gcd (n + 7) (2 * n + 1) ∣ (n + 7) * 2 :=
        dvd_mul_of_dvd_left (Nat.gcd_dvd_left (n + 7) (2 * n + 1)) 2
      have hs := Nat.dvd_sub h (Nat.gcd_dvd_right (n + 7) (2 * n + 1))
      convert hs using 1 <;> omega)
example  : (IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13)) := @DtrGoal 
#print axioms DtrGoal
end G1_M159_off0_6_2_full
namespace G1_M159_off2_4_2_full
theorem DtrGoal  : IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13) := by
  constructor
  · exact ⟨6, by norm_num, by norm_num⟩
  · intro a ha
    rcases ha with ⟨n, hn, rfl⟩
    exact Nat.le_of_dvd (by norm_num) (by
      have h : Nat.gcd (n + 7) (2 * n + 1) ∣ (n + 7) * 2 :=
        dvd_mul_of_dvd_left (Nat.gcd_dvd_left (n + 7) (2 * n + 1)) 2
      have hs := Nat.dvd_sub h (Nat.gcd_dvd_right (n + 7) (2 * n + 1))
      convert hs using 1 <;> omega)
example  : (IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13)) := @DtrGoal 
#print axioms DtrGoal
end G1_M159_off2_4_2_full
namespace G1_M159_off2_5_2_full
theorem DtrGoal  : IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13) := by
  constructor
  · exact ⟨6, by norm_num, by norm_num⟩
  · intro a ha
    rcases ha with ⟨n, hn, rfl⟩
    exact Nat.le_of_dvd (by norm_num) (by
      have h : Nat.gcd (n + 7) (2 * n + 1) ∣ (n + 7) * 2 :=
        dvd_mul_of_dvd_left (Nat.gcd_dvd_left (n + 7) (2 * n + 1)) 2
      have hs := Nat.dvd_sub h (Nat.gcd_dvd_right (n + 7) (2 * n + 1))
      convert hs using 1 <;> omega)
example  : (IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13)) := @DtrGoal 
#print axioms DtrGoal
end G1_M159_off2_5_2_full
namespace G1_M159_off2_6_2_lemma
theorem DtrLemma62  : ∀ n : ℕ, Nat.gcd (n + 7) (2 * n + 1) ∣ 13 := by
  intro n
  have h : Nat.gcd (n + 7) (2 * n + 1) ∣ (n + 7) * 2 :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_left (n + 7) (2 * n + 1)) 2
  have hs := Nat.dvd_sub h (Nat.gcd_dvd_right (n + 7) (2 * n + 1))
  convert hs using 1 <;> omega
example  : (∀ n : ℕ, Nat.gcd (n + 7) (2 * n + 1) ∣ 13) := @DtrLemma62 
#print axioms DtrLemma62
end G1_M159_off2_6_2_lemma
namespace G1_M159_off2_6_2_full
theorem DtrGoal  : IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13) := by
  constructor
  · exact ⟨6, by norm_num, by norm_num⟩
  · intro a ha
    rcases ha with ⟨n, hn, rfl⟩
    exact Nat.le_of_dvd (by norm_num) (by
      have h : Nat.gcd (n + 7) (2 * n + 1) ∣ (n + 7) * 2 :=
        dvd_mul_of_dvd_left (Nat.gcd_dvd_left (n + 7) (2 * n + 1)) 2
      have hs := Nat.dvd_sub h (Nat.gcd_dvd_right (n + 7) (2 * n + 1))
      convert hs using 1 <;> omega)
example  : (IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13)) := @DtrGoal 
#print axioms DtrGoal
end G1_M159_off2_6_2_full
namespace G1_M159_off4_6_4_lemma
theorem DtrLemma64  : ∀ n : ℕ, 2 * (n + 7) - (2 * n + 1) = 13 := by
  intro n
  omega
example  : (∀ n : ℕ, 2 * (n + 7) - (2 * n + 1) = 13) := @DtrLemma64 
#print axioms DtrLemma64
end G1_M159_off4_6_4_lemma
namespace G1_M159_on0_4_2_full
theorem DtrGoal  : IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13) := by
  constructor
  · exact ⟨6, by norm_num, by norm_num⟩
  · intro a ha
    rcases ha with ⟨n, hn, rfl⟩
    exact Nat.le_of_dvd (by norm_num) (by
      have h : Nat.gcd (n + 7) (2 * n + 1) ∣ (n + 7) * 2 :=
        dvd_mul_of_dvd_left (Nat.gcd_dvd_left (n + 7) (2 * n + 1)) 2
      have hs := Nat.dvd_sub h (Nat.gcd_dvd_right (n + 7) (2 * n + 1))
      convert hs using 1 <;> omega)
example  : (IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13)) := @DtrGoal 
#print axioms DtrGoal
end G1_M159_on0_4_2_full
namespace G1_M159_on0_5_2_lemma
theorem DtrLemma52  : ∀ n : ℕ, Nat.gcd (n + 7) (2 * n + 1) ∣ 13 := by
  intro n
  have h : Nat.gcd (n + 7) (2 * n + 1) ∣ (n + 7) * 2 :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_left (n + 7) (2 * n + 1)) 2
  have hs := Nat.dvd_sub h (Nat.gcd_dvd_right (n + 7) (2 * n + 1))
  convert hs using 1 <;> omega
example  : (∀ n : ℕ, Nat.gcd (n + 7) (2 * n + 1) ∣ 13) := @DtrLemma52 
#print axioms DtrLemma52
end G1_M159_on0_5_2_lemma
namespace G1_M159_on0_5_2_full
theorem DtrGoal  : IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13) := by
  constructor
  · exact ⟨6, by norm_num, by norm_num⟩
  · intro a ha
    rcases ha with ⟨n, hn, rfl⟩
    exact Nat.le_of_dvd (by norm_num) (by
      have h : Nat.gcd (n + 7) (2 * n + 1) ∣ (n + 7) * 2 :=
        dvd_mul_of_dvd_left (Nat.gcd_dvd_left (n + 7) (2 * n + 1)) 2
      have hs := Nat.dvd_sub h (Nat.gcd_dvd_right (n + 7) (2 * n + 1))
      convert hs using 1 <;> omega)
example  : (IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13)) := @DtrGoal 
#print axioms DtrGoal
end G1_M159_on0_5_2_full
namespace G1_M159_on0_6_2_lemma
theorem DtrLemma62  : ∀ n : ℕ, Nat.gcd (n + 7) (2 * n + 1) ∣ 13 := by
  intro n
  have h : Nat.gcd (n + 7) (2 * n + 1) ∣ (n + 7) * 2 :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_left (n + 7) (2 * n + 1)) 2
  have hs := Nat.dvd_sub h (Nat.gcd_dvd_right (n + 7) (2 * n + 1))
  convert hs using 1 <;> omega
example  : (∀ n : ℕ, Nat.gcd (n + 7) (2 * n + 1) ∣ 13) := @DtrLemma62 
#print axioms DtrLemma62
end G1_M159_on0_6_2_lemma
namespace G1_M159_on0_6_2_full
theorem DtrGoal  : IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13) := by
  constructor
  · exact ⟨6, by norm_num, by norm_num⟩
  · intro a ha
    rcases ha with ⟨n, hn, rfl⟩
    exact Nat.le_of_dvd (by norm_num) (by
      have h : Nat.gcd (n + 7) (2 * n + 1) ∣ (n + 7) * 2 :=
        dvd_mul_of_dvd_left (Nat.gcd_dvd_left (n + 7) (2 * n + 1)) 2
      have hs := Nat.dvd_sub h (Nat.gcd_dvd_right (n + 7) (2 * n + 1))
      convert hs using 1 <;> omega)
example  : (IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13)) := @DtrGoal 
#print axioms DtrGoal
end G1_M159_on0_6_2_full
namespace G1_M159_on0_6_3_lemma
theorem DtrLemma63  : ∀ n : ℕ, Nat.gcd (n + 7) (2 * n + 1) ∣ 13 := by
  intro n
  have h₁ : Nat.gcd (n + 7) (2 * n + 1) ∣ 2 * (n + 7) :=
    Nat.dvd_trans (Nat.gcd_dvd_left (n + 7) (2 * n + 1))
      (by simpa only [Nat.mul_comm] using Nat.dvd_mul_right (n + 7) 2)
  have h₂ : Nat.gcd (n + 7) (2 * n + 1) ∣ 2 * n + 1 :=
    Nat.gcd_dvd_right (n + 7) (2 * n + 1)
  have h := Nat.dvd_sub h₁ h₂
  simpa only [show 2 * (n + 7) - (2 * n + 1) = 13 by omega] using h
example  : (∀ n : ℕ, Nat.gcd (n + 7) (2 * n + 1) ∣ 13) := @DtrLemma63 
#print axioms DtrLemma63
end G1_M159_on0_6_3_lemma
namespace G1_M159_on0_6_3_full
theorem DtrGoal  : IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13) := by
  constructor
  · refine ⟨6, by norm_num, ?_⟩
    norm_num
  · intro y hy
    rcases hy with ⟨n, hn, rfl⟩
    exact Nat.le_of_dvd (by norm_num) (by
      have h₁ : Nat.gcd (n + 7) (2 * n + 1) ∣ 2 * (n + 7) :=
        Nat.dvd_trans (Nat.gcd_dvd_left (n + 7) (2 * n + 1))
          (by simpa only [Nat.mul_comm] using Nat.dvd_mul_right (n + 7) 2)
      have h₂ : Nat.gcd (n + 7) (2 * n + 1) ∣ 2 * n + 1 :=
        Nat.gcd_dvd_right (n + 7) (2 * n + 1)
      have h := Nat.dvd_sub h₁ h₂
      simpa only [show 2 * (n + 7) - (2 * n + 1) = 13 by omega] using h)
example  : (IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13)) := @DtrGoal 
#print axioms DtrGoal
end G1_M159_on0_6_3_full
namespace G1_M159_on2_4_2_full
theorem DtrGoal  : IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13) := by
  constructor
  · exact ⟨6, by norm_num, by norm_num⟩
  · intro a ha
    rcases ha with ⟨n, hn, rfl⟩
    exact Nat.le_of_dvd (by norm_num) (by
      have h : Nat.gcd (n + 7) (2 * n + 1) ∣ (n + 7) * 2 :=
        dvd_mul_of_dvd_left (Nat.gcd_dvd_left (n + 7) (2 * n + 1)) 2
      have hs := Nat.dvd_sub h (Nat.gcd_dvd_right (n + 7) (2 * n + 1))
      convert hs using 1 <;> omega)
example  : (IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13)) := @DtrGoal 
#print axioms DtrGoal
end G1_M159_on2_4_2_full
namespace G1_M159_on2_5_2_lemma
theorem DtrLemma52  : ∀ n : ℕ, Nat.gcd (n + 7) (2 * n + 1) ∣ 13 := by
  intro n
  have h : Nat.gcd (n + 7) (2 * n + 1) ∣ (n + 7) * 2 :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_left (n + 7) (2 * n + 1)) 2
  have hs := Nat.dvd_sub h (Nat.gcd_dvd_right (n + 7) (2 * n + 1))
  convert hs using 1 <;> omega
example  : (∀ n : ℕ, Nat.gcd (n + 7) (2 * n + 1) ∣ 13) := @DtrLemma52 
#print axioms DtrLemma52
end G1_M159_on2_5_2_lemma
namespace G1_M159_on2_5_2_full
theorem DtrGoal  : IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13) := by
  constructor
  · exact ⟨6, by norm_num, by norm_num⟩
  · intro a ha
    rcases ha with ⟨n, hn, rfl⟩
    exact Nat.le_of_dvd (by norm_num) (by
      have h : Nat.gcd (n + 7) (2 * n + 1) ∣ (n + 7) * 2 :=
        dvd_mul_of_dvd_left (Nat.gcd_dvd_left (n + 7) (2 * n + 1)) 2
      have hs := Nat.dvd_sub h (Nat.gcd_dvd_right (n + 7) (2 * n + 1))
      convert hs using 1 <;> omega)
example  : (IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13)) := @DtrGoal 
#print axioms DtrGoal
end G1_M159_on2_5_2_full
namespace G1_M159_on2_6_2_lemma
theorem DtrLemma62  : ∀ n : ℕ, Nat.gcd (n + 7) (2 * n + 1) ∣ 13 := by
  intro n
  have h : Nat.gcd (n + 7) (2 * n + 1) ∣ (n + 7) * 2 :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_left (n + 7) (2 * n + 1)) 2
  have hs := Nat.dvd_sub h (Nat.gcd_dvd_right (n + 7) (2 * n + 1))
  convert hs using 1 <;> omega
example  : (∀ n : ℕ, Nat.gcd (n + 7) (2 * n + 1) ∣ 13) := @DtrLemma62 
#print axioms DtrLemma62
end G1_M159_on2_6_2_lemma
namespace G1_M159_on2_6_2_full
theorem DtrGoal  : IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13) := by
  constructor
  · exact ⟨6, by norm_num, by norm_num⟩
  · intro a ha
    rcases ha with ⟨n, hn, rfl⟩
    exact Nat.le_of_dvd (by norm_num) (by
      have h : Nat.gcd (n + 7) (2 * n + 1) ∣ (n + 7) * 2 :=
        dvd_mul_of_dvd_left (Nat.gcd_dvd_left (n + 7) (2 * n + 1)) 2
      have hs := Nat.dvd_sub h (Nat.gcd_dvd_right (n + 7) (2 * n + 1))
      convert hs using 1 <;> omega)
example  : (IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13)) := @DtrGoal 
#print axioms DtrGoal
end G1_M159_on2_6_2_full
namespace G1_M224_prefix_2_1_full
theorem DtrGoal  : IsGreatest {y : ℝ | ∃ a b : ℝ, 1 < b ∧ b ≤ a ∧ y = Real.logb a (a / b) + Real.logb b (b / a)} (0) := by
  constructor
  · refine ⟨2, 2, by norm_num, le_rfl, ?_⟩
    norm_num
  · rintro y ⟨a, b, hb, hba, rfl⟩
    have hb0 : b ≠ 0 := ne_of_gt (lt_trans zero_lt_one hb)
    have ha0 : a ≠ 0 := ne_of_gt (lt_trans zero_lt_one (lt_of_lt_of_le hb hba))
    have hz : 0 < Real.log b := Real.log_pos hb
    have hx : Real.log b ≤ Real.log a := Real.log_le_log (lt_trans zero_lt_one hb) hba
    have hx0 : 0 < Real.log a := lt_of_lt_of_le hz hx
    rw [Real.logb, Real.logb, Real.log_div ha0 hb0, Real.log_div hb0 ha0]
    have heq :
        (Real.log a - Real.log b) / Real.log a +
          (Real.log b - Real.log a) / Real.log b =
        -(Real.log a - Real.log b) ^ 2 / (Real.log a * Real.log b) := by
      field_simp [ne_of_gt hx0, ne_of_gt hz]
      <;> ring
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _))
      (mul_nonneg (le_of_lt hx0) (le_of_lt hz))
example  : (IsGreatest {y : ℝ | ∃ a b : ℝ, 1 < b ∧ b ≤ a ∧ y = Real.logb a (a / b) + Real.logb b (b / a)} (0)) := @DtrGoal 
#print axioms DtrGoal
end G1_M224_prefix_2_1_full
namespace G1_M224_prefix_3_1_full
theorem DtrGoal  : IsGreatest {y : ℝ | ∃ a b : ℝ, 1 < b ∧ b ≤ a ∧ y = Real.logb a (a / b) + Real.logb b (b / a)} (0) := by
  constructor
  · refine ⟨2, 2, by norm_num, le_rfl, ?_⟩
    norm_num
  · rintro y ⟨a, b, hb, hba, rfl⟩
    have hb0 : b ≠ 0 := ne_of_gt (lt_trans zero_lt_one hb)
    have ha0 : a ≠ 0 := ne_of_gt (lt_trans zero_lt_one (lt_of_lt_of_le hb hba))
    have hz : 0 < Real.log b := Real.log_pos hb
    have hx : Real.log b ≤ Real.log a := Real.log_le_log (lt_trans zero_lt_one hb) hba
    have hx0 : 0 < Real.log a := lt_of_lt_of_le hz hx
    rw [Real.logb, Real.logb, Real.log_div ha0 hb0, Real.log_div hb0 ha0]
    have heq :
        (Real.log a - Real.log b) / Real.log a +
          (Real.log b - Real.log a) / Real.log b =
        -(Real.log a - Real.log b) ^ 2 / (Real.log a * Real.log b) := by
      field_simp [ne_of_gt hx0, ne_of_gt hz]
      <;> ring
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _))
      (mul_nonneg (le_of_lt hx0) (le_of_lt hz))
example  : (IsGreatest {y : ℝ | ∃ a b : ℝ, 1 < b ∧ b ≤ a ∧ y = Real.logb a (a / b) + Real.logb b (b / a)} (0)) := @DtrGoal 
#print axioms DtrGoal
end G1_M224_prefix_3_1_full
