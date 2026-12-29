import Mathlib
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedVariables false
set_option maxHeartbeats 450000
set_option maxRecDepth 2000
open scoped Real Nat Topology Polynomial BigOperators

namespace ControlF0013
theorem DtrGoal (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (a : ℝ) (h : a = ∑ i : Fin n, x i / n) : ∑ k : Fin n, (x k - a) ^ 2 ≤ ((1 : ℝ)/2) * (∑ k : Fin n, |x k - a|) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have ha : a * n = ∑ i, x i := by
    apply (eq_div_iff hn0).mp
    simpa only [Finset.sum_div] using h
  let y : Fin n → ℝ := fun i => x i - a
  have hy : ∑ i, y i = 0 := by
    dsimp [y]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ha, mul_comm, sub_self]
  let t := ∑ i, |y i|
  have bound (i : Fin n) : |y i| ≤ t / 2 := by
    have hp := Finset.single_le_sum (s := Finset.univ) (f := fun j => |y j| + y j)
      (fun j _ => by linarith [neg_le_abs (y j)]) (Finset.mem_univ i)
    have hm := Finset.single_le_sum (s := Finset.univ) (f := fun j => |y j| - y j)
      (fun j _ => sub_nonneg.mpr (le_abs_self _)) (Finset.mem_univ i)
    rw [Finset.sum_add_distrib, hy, add_zero] at hp
    rw [Finset.sum_sub_distrib, hy, sub_zero] at hm
    dsimp [t]
    rcases le_total 0 (y i) with hi|hi
    · rw [abs_of_nonneg hi] at hp ⊢
      linarith
    · rw [abs_of_nonpos hi] at hm ⊢
      linarith
  change ∑ i, y i ^ 2 ≤ 1 / 2 * t ^ 2
  calc
    _ ≤ ∑ i, |y i| * (t / 2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sq_abs (y i), pow_two]
      exact mul_le_mul_of_nonneg_left (bound i) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; change t * (t / 2) = _; ring

#print axioms DtrGoal
end ControlF0013
namespace ControlM159
theorem DtrGoal  : IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13) := by
  constructor
  · exact ⟨6, by decide, by decide⟩
  · rintro g ⟨n, _, rfl⟩
    have d : Nat.gcd (n+7) (2*n+1) ∣ 2*(n+7) - (2*n+1) :=
      Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)
    rw [show 2*(n+7) - (2*n+1) = 13 by omega] at d
    exact Nat.le_of_dvd (by decide) d

#print axioms DtrGoal
end ControlM159
namespace ControlF0137
theorem DtrGoal (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : ∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ Nat.Coprime m n := by
  have m : Set.MapsTo (fun i : ℕ => (i-1)/2) (s : Set ℕ) (Finset.range 50 : Set ℕ) := by
    intro i hi
    have hj := Finset.mem_Icc.mp (h₀ hi)
    exact Finset.mem_range.mpr (show (i-1)/2 < 50 by omega)
  obtain ⟨x,hx,y,hy,ne,hxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := s) (t := Finset.range 50) (by rw [Finset.card_range,h₁]; decide) m
  refine ⟨x,hx,y,hy,ne,?_⟩
  have ax := Finset.mem_Icc.mp (h₀ hx)
  have ay := Finset.mem_Icc.mp (h₀ hy)
  change (x-1)/2 = (y-1)/2 at hxy
  rcases (show y = x + 1 ∨ x = y + 1 by omega) with rfl|rfl
  · rw [Nat.coprime_self_add_right]; simp
  · rw [Nat.coprime_self_add_left]; simp

#print axioms DtrGoal
end ControlF0137
namespace ControlM224
theorem DtrGoal  : IsGreatest {y : ℝ | ∃ a b : ℝ, 1 < b ∧ b ≤ a ∧ y = Real.logb a (a / b) + Real.logb b (b / a)} (0) := by
  constructor
  · refine ⟨2,2,by norm_num, le_rfl, ?_⟩
    norm_num [Real.logb]
  · rintro y ⟨a,b,hb,hba,rfl⟩
    have ha := lt_of_lt_of_le hb hba
    have a0 : 0 < a := by linarith
    have b0 : 0 < b := by linarith
    have hla := Real.log_pos ha
    have hlb := Real.log_pos hb
    rw [Real.logb, Real.logb, Real.log_div a0.ne' b0.ne', Real.log_div b0.ne' a0.ne']
    field_simp
    nlinarith [sq_nonneg (Real.log a - Real.log b)]

#print axioms DtrGoal
end ControlM224
namespace ControlF2634
theorem DtrGoal (a b : ℕ) (h : 0 < a ∧ 0 < b) : Nat.Prime (a ^ 4 + 4 * b ^ 4) ↔ (a = 1 ∧ b = 1) := by
  constructor
  · intro hp
    let u : ℕ := Int.toNat (((a:ℤ) - b)^2 + (b:ℤ)^2)
    let v : ℕ := Int.toNat (((a:ℤ) + b)^2 + (b:ℤ)^2)
    have hu : (u:ℤ) = ((a:ℤ)-b)^2 + (b:ℤ)^2 := Int.toNat_of_nonneg (by positivity)
    have hv : (v:ℤ) = ((a:ℤ)+b)^2 + (b:ℤ)^2 := Int.toNat_of_nonneg (by positivity)
    have hu0 : 0 < u := by nlinarith [sq_nonneg ((a:ℤ)-b), show (1:ℤ) ≤ b by omega]
    have hv1 : 1 < v := by nlinarith [show (2:ℤ) ≤ a + b by omega, show (1:ℤ) ≤ b by omega]
    have fac : a^4 + 4*b^4 = u*v := by
      zify
      rw [hu,hv]
      ring
    rw [fac] at hp
    have eq : u = 1 := (hp.eq_one_or_self_of_dvd u (dvd_mul_right u v)).resolve_right
      (ne_of_lt (lt_mul_of_one_lt_right hu0 hv1))
    have bb : b = 1 := by
      by_contra hb
      have hb2 : (2:ℤ) ≤ b := by omega
      rw [eq] at hu
      norm_num at hu
      nlinarith [sq_nonneg ((a:ℤ) - b)]
    rw [eq,bb] at hu
    norm_num at hu
    refine ⟨?_,bb⟩
    by_contra ha
    have ha2 : (2:ℤ) ≤ a := by omega
    nlinarith
  · rintro ⟨rfl,rfl⟩
    norm_num

#print axioms DtrGoal
end ControlF2634
namespace ControlM017
theorem DtrGoal  : ∏ k ∈ Finset.Icc (1 : ℕ) 501, ((4 : ℝ) * k + 4) / (4 * k) = (502) := by
  have h (N : ℕ) : ∏ k ∈ Finset.Icc 1 N, ((4:ℝ)*k+4)/(4*k) = (N:ℝ) + 1 := by
    induction N with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.prod_Icc_succ_top (show 1 ≤ n+1 by omega), ih]
      push_cast
      field_simp
  rw [h]
  norm_num

#print axioms DtrGoal
end ControlM017
namespace ControlF2864
theorem DtrGoal (a b : ℤ) (f : ℝ → ℝ) (hf : ∀ x, f x = x ^ 2 + a * x + b) (h : ∀ x : ℤ, f x > 0) : ∀ x : ℝ, f x ≥ 0 := by
  intro x
  let k : ℤ := -(a / 2)
  have hk : -1 ≤ 2*k + a ∧ 2*k + a ≤ 1 := by dsimp [k]; omega
  have hy := h k
  rw [hf] at hy
  have hp : (0:ℤ) < k^2 + a*k + b := by exact_mod_cast hy
  have hp' : (1:ℤ) ≤ k^2 + a*k + b := by omega
  have hdisc : 3 ≤ 4*b - a^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk.2) (sub_nonneg.mpr hk.1)]
  have hr : (3:ℝ) ≤ 4*(b:ℝ) - (a:ℝ)^2 := by exact_mod_cast hdisc
  rw [hf]
  nlinarith [sq_nonneg (2*x+(a:ℝ))]

#print axioms DtrGoal
end ControlF2864
namespace ControlM095
theorem DtrGoal  : IsGreatest { x^2 - 6 * x + y^2 | (x : ℝ) (y : ℝ) (h₀ : abs (x + y) + abs (x - y) = 2)} (8) := by
  constructor
  · exact ⟨-1,1,by norm_num,by norm_num⟩
  · rintro z ⟨x,y,h,rfl⟩
    have a := le_abs_self (x+y)
    have b := le_abs_self (x-y)
    have c := neg_le_abs (x+y)
    have d := neg_le_abs (x-y)
    have x1 : -1 ≤ x := by linarith
    have x2 : x ≤ 1 := by linarith
    have y1 : -1 ≤ y := by linarith
    have y2 : y ≤ 1 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr x1) (sub_nonneg.mpr x2),
      mul_nonneg (sub_nonneg.mpr y1) (sub_nonneg.mpr y2)]

#print axioms DtrGoal
end ControlM095
