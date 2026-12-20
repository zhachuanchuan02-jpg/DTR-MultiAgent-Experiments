import Mathlib
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedVariables false
set_option maxHeartbeats 450000
set_option maxRecDepth 2000
open scoped Real Nat Topology Polynomial BigOperators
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
