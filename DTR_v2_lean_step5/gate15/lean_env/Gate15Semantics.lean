import Mathlib
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 2000
open scoped Real Nat Topology Polynomial BigOperators
namespace CompareF0013
-- Formal rendering of the common public centering hint. No accepted private lemma.
theorem deviation_sum (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (a : ℝ) :
    (∑ i, (x i - a) = 0) ↔ a = ∑ i, x i / n := by
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_div, eq_div_iff h, mul_comm a, sub_eq_zero]
  exact eq_comm

#print axioms deviation_sum
end CompareF0013
namespace CompareF0137
-- Do not use the two truths to prove both sides. Vary the binary predicate.
theorem adj_forms (R : ℕ → ℕ → Prop) :
    (∀ a b : ℕ, a + 1 = b → R a b) ↔ (∀ a : ℕ, R a (a + 1)) := by
  constructor
  · intro h a
    exact h a _ rfl
  · rintro h a b rfl
    exact h a

theorem public_adj (R : ℕ → ℕ → Prop) (symm : ∀ m n, R m n → R n m) :
    (∀ m n, m + 1 = n ∨ n + 1 = m → R m n) ↔ (∀ a, R a (a+1)) := by
  constructor
  · intro h a
    exact h a _ (Or.inl rfl)
  · intro h m n hc
    rcases hc with rfl | rfl
    · exact h m
    · exact symm _ _ (h n)

theorem L13_L32 :
    (∀ a b : ℕ, a + 1 = b → Nat.Coprime a b) ↔
    (∀ a : ℕ, Nat.Coprime a (a + 1)) :=
  adj_forms Nat.Coprime

theorem L32_tip :
    (∀ m n : ℕ, m + 1 = n ∨ n + 1 = m → Nat.Coprime m n) ↔
    (∀ a : ℕ, Nat.Coprime a (a + 1)) :=
  public_adj Nat.Coprime (fun _ _ h => h.symm)

-- Distinct proof roles: preserve the index range predicate, vary R to false.
theorem range_does_not_encode_adj :
    ¬ (∀ R : ℕ → ℕ → Prop, (∀ n : ℕ, 1 ≤ n → n ≤ 100 → 1 ≤ (n+1)/2 ∧ (n+1)/2 ≤ 50)
      ↔ (∀ a : ℕ, R a (a + 1))) := by
  intro h
  exact (h (fun _ _ => False)).mp (by intro n hl hu; omega) 0

#print axioms adj_forms
#print axioms public_adj
#print axioms L13_L32
#print axioms L32_tip
#print axioms range_does_not_encode_adj
end CompareF0137
namespace CompareF2634
theorem factor24_34 (a b : ℕ) :
    (a ^ 2 + 2 * b ^ 2 - 2 * a * b = 1) ↔
      ((a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ)) := by
  have e : 2*a*b ≤ a^2 + 2*b^2 := by
    zify
    nlinarith [sq_nonneg ((a:ℤ) - (b:ℤ))]
  rw [Nat.sub_eq_iff_eq_add e]
  norm_cast

theorem consequence24_34 (a b : ℕ) (B : Prop) :
    (a ^ 2 + 2 * b ^ 2 - 2 * a * b = 1 → B) ↔
    ((a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → B) := by
  rw [factor24_34]

theorem L34_L24 (a b : ℕ) :
    (a ^ 2 + 2 * b ^ 2 - 2 * a * b = 1 → a = 1 ∧ b = 1) ↔
    ((a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ) → a = 1 ∧ b = 1) :=
  consequence24_34 a b _

theorem factor21_24 (a b : ℕ) (h : 0 < a ∧ 0 < b) :
    ((a - b) ^ 2 + b ^ 2 = 1) ↔
    ((a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 1 + 2 * (a : ℤ) * (b : ℤ)) := by
  by_cases hb : b ≤ a
  · rw [← Int.ofNat_inj, Nat.cast_add, Nat.cast_pow, Nat.cast_sub hb, Nat.cast_pow, Nat.cast_one]
    constructor <;> intro hh <;> nlinarith
  · have h2 : 2 ≤ b := by omega
    have h2' : (2:ℤ) ≤ b := by exact_mod_cast h2
    constructor
    · intro hy
      rw [Nat.sub_eq_zero_of_le (by omega : a ≤ b)] at hy
      norm_num at hy
      nlinarith
    · intro hz
      exfalso
      nlinarith [sq_nonneg ((a:ℤ) - (b:ℤ))]

theorem bad_extension :
    ( ((0:ℕ) - 1)^2 + 1^2 = 1) ∧ ¬ ((0:ℤ)^2 + 2*(1:ℤ)^2 = 1 + 2*0*1) := by
  norm_num

theorem L14_ground : Nat.Prime (1 ^ 4 + 4 * 1 ^ 4) := by norm_num

#print axioms factor24_34
#print axioms consequence24_34
#print axioms L34_L24
#print axioms factor21_24
#print axioms bad_extension
#print axioms L14_ground
end CompareF2634
namespace CompareF2864
theorem completion (a b x : ℝ) :
    4 * (x^2 + a*x + b) = (2*x+a)^2 - (a^2-4*b) := by ring
theorem discriminant_goal (a b : ℤ) (f : ℝ → ℝ) (hf : ∀ x, f x = x ^ 2 + a * x + b) :
    ((a : ℝ) ^ 2 - 4 * (b : ℝ) ≤ 0) ↔ ∀ x : ℝ, f x ≥ 0 := by
  constructor
  · intro h x
    rw [hf]
    nlinarith [completion a b x, sq_nonneg (2*x+(a:ℝ))]
  · intro h
    have hv := h (-(a:ℝ)/2)
    rw [hf] at hv
    nlinarith

#print axioms completion
#print axioms discriminant_goal
end CompareF2864
namespace CompareM017
theorem simple_order : ∀ n : ℕ, 1 ≤ 1 + n := by intro n; omega
theorem simple_cast : (501 : ℝ) + 1 = 502 := by norm_num

#print axioms simple_order
#print axioms simple_cast
end CompareM017
