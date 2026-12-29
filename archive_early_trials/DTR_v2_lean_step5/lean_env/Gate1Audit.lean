import Mathlib
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedVariables false
set_option maxHeartbeats 450000
set_option maxRecDepth 2000
open scoped Real Nat Topology Polynomial BigOperators
namespace G1_F0186_prefix_1_1_lemma
theorem DtrLemma11 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : a * b = a + b := by
  rw [ha, hb]
  field_simp [ne_of_gt hx, ne_of_gt hy]
  ring
example (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : (a * b = a + b) := @DtrLemma11 x y hx hy a b ha hb h
#print axioms DtrLemma11
end G1_F0186_prefix_1_1_lemma
namespace G1_F0186_prefix_1_2_lemma
theorem DtrLemma12 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : a * b = a + b := by
  rw [ha, hb]
  field_simp
  ring
example (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : (a * b = a + b) := @DtrLemma12 x y hx hy a b ha hb h
#print axioms DtrLemma12
end G1_F0186_prefix_1_2_lemma
namespace G1_F0186_prefix_1_3_lemma
theorem DtrLemma13 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : a * b = a + b := by
  rw [ha, hb]
  field_simp
  ring
example (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : (a * b = a + b) := @DtrLemma13 x y hx hy a b ha hb h
#print axioms DtrLemma13
end G1_F0186_prefix_1_3_lemma
namespace G1_F0186_prefix_1_4_lemma
theorem DtrLemma14 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : a + b = 5 := by
  have hp : a * b = a + b := by
    rw [ha, hb]
    field_simp [ne_of_gt hx, ne_of_gt hy]
    ring
  have hapos : 0 < a := by
    rw [ha]
    have := div_pos hx hy
    linarith
  have hbpos : 0 < b := by
    rw [hb]
    have := div_pos hy hx
    linarith
  have hsum : 0 < a + b := by linarith
  have hf : (a + b - 5) * (a + b + 3) = 0 := by
    nlinarith [hp]
  have hne : a + b + 3 ≠ 0 := by linarith
  have hs : a + b - 5 = 0 := (mul_eq_zero.mp hf).resolve_right hne
  linarith
example (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : (a + b = 5) := @DtrLemma14 x y hx hy a b ha hb h
#print axioms DtrLemma14
end G1_F0186_prefix_1_4_lemma
namespace G1_F0186_prefix_2_1_lemma
theorem DtrLemma21 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : a * b = a + b := by
  rw [ha, hb]
  field_simp [ne_of_gt hx, ne_of_gt hy]
  ring
example (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : (a * b = a + b) := @DtrLemma21 x y hx hy a b ha hb h
#print axioms DtrLemma21
end G1_F0186_prefix_2_1_lemma
namespace G1_F0186_prefix_2_1_full
theorem DtrGoal (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : a^3 + b^3 = 50 := by
  have ha1 : 1 < a := by
    rw [ha]
    have hxy : 0 < x / y := div_pos hx hy
    linarith
  have hb1 : 1 < b := by
    rw [hb]
    have hyx : 0 < y / x := div_pos hy hx
    linarith
  have hab : a * b = a + b := by
    rw [ha, hb]
    field_simp [ne_of_gt hx, ne_of_gt hy]
    ring
  have hsum : a + b = 5 := by
    have hfac : (a + b - 5) * (a + b + 3) = 0 := by
      nlinarith [hab]
    have hpos : 0 < a + b + 3 := by linarith
    have hz := (mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos)
    linarith
  nlinarith [hab]
example (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : (a^3 + b^3 = 50) := @DtrGoal x y hx hy a b ha hb h
#print axioms DtrGoal
end G1_F0186_prefix_2_1_full
namespace G1_F0186_prefix_2_2_lemma
theorem DtrLemma22 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : a * b = a + b := by
  rw [ha, hb]
  field_simp
  ring
example (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : (a * b = a + b) := @DtrLemma22 x y hx hy a b ha hb h
#print axioms DtrLemma22
end G1_F0186_prefix_2_2_lemma
namespace G1_F0186_prefix_2_3_lemma
theorem DtrLemma23 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : (a + b) ^ 3 - 3 * (a * b) * (a + b) = 50 := by
  rw [show a * b = a + b from by rw [ha, hb]; field_simp; ring]
  have hs : a + b = 5 := by
    have hquad : (a + b) ^ 2 - 2 * (a + b) = 15 := by
      nlinarith [show a * b = a + b from by rw [ha, hb]; field_simp; ring]
    have hf : (a + b - 5) * (a + b + 3) = 0 := by nlinarith
    rcases mul_eq_zero.mp hf with h5 | h3
    · linarith
    · have ha' : 0 < a := by rw [ha]; positivity
      have hb' : 0 < b := by rw [hb]; positivity
      linarith
  rw [hs]
  norm_num
example (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : ((a + b) ^ 3 - 3 * (a * b) * (a + b) = 50) := @DtrLemma23 x y hx hy a b ha hb h
#print axioms DtrLemma23
end G1_F0186_prefix_2_3_lemma
namespace G1_F0186_prefix_2_3_full
theorem DtrGoal (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : a^3 + b^3 = 50 := by
  have hab : a * b = a + b := by
    rw [ha, hb]
    field_simp
    ring
  have hquad : (a + b) ^ 2 - 2 * (a + b) = 15 := by
    nlinarith [hab]
  have hs : a + b = 5 := by
    have hf : (a + b - 5) * (a + b + 3) = 0 := by nlinarith [hquad]
    rcases mul_eq_zero.mp hf with h5 | h3
    · linarith
    · have ha' : 0 < a := by rw [ha]; positivity
      have hb' : 0 < b := by rw [hb]; positivity
      linarith
  calc
    a ^ 3 + b ^ 3 = (a + b) ^ 3 - 3 * (a * b) * (a + b) := by ring
    _ = 50 := by rw [hab, hs]; norm_num
example (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : (a^3 + b^3 = 50) := @DtrGoal x y hx hy a b ha hb h
#print axioms DtrGoal
end G1_F0186_prefix_2_3_full
namespace G1_F0186_prefix_3_1_lemma
theorem DtrLemma31 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : a^3 + b^3 = (a + b)^3 - 3 * (a * b) * (a + b) := by
  ring
example (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : (a^3 + b^3 = (a + b)^3 - 3 * (a * b) * (a + b)) := @DtrLemma31 x y hx hy a b ha hb h
#print axioms DtrLemma31
end G1_F0186_prefix_3_1_lemma
namespace G1_F0186_prefix_3_1_full
theorem DtrGoal (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : a^3 + b^3 = 50 := by
  have hab : a * b = a + b := by
    rw [ha, hb]
    field_simp [ne_of_gt hx, ne_of_gt hy]
    ring
  have hsum : a + b = 5 := by
    have hfac : (a + b - 5) * (a + b + 3) = 0 := by
      nlinarith [hab]
    have hpos : 0 < a + b + 3 := by
      have ha1 : 1 < a := by
        rw [ha]
        have hxy : 0 < x / y := div_pos hx hy
        linarith
      have hb1 : 1 < b := by
        rw [hb]
        have hyx : 0 < y / x := div_pos hy hx
        linarith
      linarith
    have hz := (mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos)
    linarith
  nlinarith [hab, hsum]
example (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : (a^3 + b^3 = 50) := @DtrGoal x y hx hy a b ha hb h
#print axioms DtrGoal
end G1_F0186_prefix_3_1_full
namespace G1_F0186_prefix_3_2_lemma
theorem DtrLemma32 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : a ^ 3 + b ^ 3 = (a + b) ^ 3 - 3 * (a * b) * (a + b) := by
  ring
example (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : (a ^ 3 + b ^ 3 = (a + b) ^ 3 - 3 * (a * b) * (a + b)) := @DtrLemma32 x y hx hy a b ha hb h
#print axioms DtrLemma32
end G1_F0186_prefix_3_2_lemma
namespace G1_F0186_prefix_3_2_full
theorem DtrGoal (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : a^3 + b^3 = 50 := by
  have hab : a * b = a + b := by
    rw [ha, hb]
    field_simp
    ring
  have ha1 : 1 < a := by
    rw [ha]
    have := div_pos hx hy
    linarith
  have hb1 : 1 < b := by
    rw [hb]
    have := div_pos hy hx
    linarith
  have hs : a + b = 5 := by
    have hp : 0 < (a - 1) * (b - 1) := mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hb1)
    nlinarith
  calc
    a ^ 3 + b ^ 3 = (a + b) ^ 3 - 3 * (a * b) * (a + b) := by ring
    _ = 50 := by rw [hab, hs]; norm_num
example (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : (a^3 + b^3 = 50) := @DtrGoal x y hx hy a b ha hb h
#print axioms DtrGoal
end G1_F0186_prefix_3_2_full
namespace G1_F0186_prefix_3_3_lemma
theorem DtrLemma33 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : a * b = a + b := by
  rw [ha, hb]
  field_simp
  ring
example (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : (a * b = a + b) := @DtrLemma33 x y hx hy a b ha hb h
#print axioms DtrLemma33
end G1_F0186_prefix_3_3_lemma
namespace G1_F0186_prefix_3_3_full
theorem DtrGoal (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : a^3 + b^3 = 50 := by
  have hab : a * b = a + b := by
    rw [ha, hb]
    field_simp
    ring
  have hquad : (a + b) ^ 2 - 2 * (a + b) = 15 := by
    nlinarith [hab]
  have hs : a + b = 5 := by
    have hf : (a + b - 5) * (a + b + 3) = 0 := by nlinarith [hquad]
    rcases mul_eq_zero.mp hf with h5 | h3
    · linarith
    · have ha' : 0 < a := by rw [ha]; positivity
      have hb' : 0 < b := by rw [hb]; positivity
      linarith
  calc
    a ^ 3 + b ^ 3 = (a + b) ^ 3 - 3 * (a * b) * (a + b) := by ring
    _ = 50 := by rw [hab, hs]; norm_num
example (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : (a^3 + b^3 = 50) := @DtrGoal x y hx hy a b ha hb h
#print axioms DtrGoal
end G1_F0186_prefix_3_3_full
namespace G1_F0186_prefix_3_4_lemma
theorem DtrLemma34 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : a * b = a + b := by
  rw [ha, hb]
  field_simp [ne_of_gt hx, ne_of_gt hy]
  ring
example (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : (a * b = a + b) := @DtrLemma34 x y hx hy a b ha hb h
#print axioms DtrLemma34
end G1_F0186_prefix_3_4_lemma
namespace G1_F1746_prefix_1_1_lemma
theorem DtrLemma11 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : 9 * a * b ≤ 2 * a + b := by
  have hh : (a + 2 * b) * (a - b) = a - b := by rw [h]; ring
  nlinarith [sq_nonneg (a - b), hh]
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : (9 * a * b ≤ 2 * a + b) := @DtrLemma11 a b ha hb h
#print axioms DtrLemma11
end G1_F1746_prefix_1_1_lemma
namespace G1_F1746_prefix_1_1_full
theorem DtrGoal (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : 9 ≤ 1 / a + 2 / b := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  field_simp
  have hh : (a + 2 * b) * (a - b) = a - b := by rw [h]; ring
  nlinarith [sq_nonneg (a - b), hh]
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : (9 ≤ 1 / a + 2 / b) := @DtrGoal a b ha hb h
#print axioms DtrGoal
end G1_F1746_prefix_1_1_full
namespace G1_F1746_prefix_1_2_lemma
theorem DtrLemma12 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : 9 * a * b ≤ b + 2 * a := by
  have ha' : a = 1 - 2 * b := by linarith
  rw [ha']
  nlinarith [sq_nonneg (1 - 3 * b)]
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : (9 * a * b ≤ b + 2 * a) := @DtrLemma12 a b ha hb h
#print axioms DtrLemma12
end G1_F1746_prefix_1_2_lemma
namespace G1_F1746_prefix_1_3_lemma
theorem DtrLemma13 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : 9 * a * b ≤ b + 2 * a := by
  nlinarith [sq_nonneg (3 * b - 1)]
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : (9 * a * b ≤ b + 2 * a) := @DtrLemma13 a b ha hb h
#print axioms DtrLemma13
end G1_F1746_prefix_1_3_lemma
namespace G1_F1746_prefix_2_1_lemma
theorem DtrLemma21 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : 9 * a * b ≤ 2 * a + b := by
  nlinarith [sq_nonneg (a - b), h]
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : (9 * a * b ≤ 2 * a + b) := @DtrLemma21 a b ha hb h
#print axioms DtrLemma21
end G1_F1746_prefix_2_1_lemma
namespace G1_F1746_prefix_2_1_full
theorem DtrLemma11 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : 9 * a * b ≤ 2 * a + b := by
  have hh : (a + 2 * b) * (a - b) = a - b := by rw [h]; ring
  nlinarith [sq_nonneg (a - b), hh]
theorem DtrGoal (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : 9 ≤ 1 / a + 2 / b := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  field_simp
  nlinarith [(@DtrLemma11 a b ha hb h)]
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : (9 ≤ 1 / a + 2 / b) := @DtrGoal a b ha hb h
#print axioms DtrGoal
end G1_F1746_prefix_2_1_full
namespace G1_F1746_prefix_2_2_lemma
theorem DtrLemma22 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : 9 * (a * b) ≤ b + 2 * a := by
  have ha' : a = 1 - 2 * b := by linarith
  rw [ha']
  nlinarith [sq_nonneg (1 - 3 * b)]
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : (9 * (a * b) ≤ b + 2 * a) := @DtrLemma22 a b ha hb h
#print axioms DtrLemma22
end G1_F1746_prefix_2_2_lemma
namespace G1_F1746_prefix_2_2_full
theorem DtrGoal (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : 9 ≤ 1 / a + 2 / b := by
  have ha' : a = 1 - 2 * b := by linarith
  have hnum : 9 * (a * b) ≤ b + 2 * a := by
    rw [ha']
    nlinarith [sq_nonneg (1 - 3 * b)]
  have heq : 1 / a + 2 / b = (b + 2 * a) / (a * b) := by
    field_simp
    <;> ring
  rw [heq]
  exact (le_div_iff₀ (mul_pos ha hb)).2 hnum
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : (9 ≤ 1 / a + 2 / b) := @DtrGoal a b ha hb h
#print axioms DtrGoal
end G1_F1746_prefix_2_2_full
namespace G1_F1746_prefix_2_3_lemma
theorem DtrLemma23 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : 9 * a * b ≤ b + 2 * a := by
  nlinarith [sq_nonneg (3 * b - 1)]
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : (9 * a * b ≤ b + 2 * a) := @DtrLemma23 a b ha hb h
#print axioms DtrLemma23
end G1_F1746_prefix_2_3_lemma
namespace G1_F1746_prefix_2_3_full
theorem DtrGoal (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : 9 ≤ 1 / a + 2 / b := by
  have heq : (1 / a + 2 / b) * (a * b) = b + 2 * a := by
    field_simp
  have hpos : 0 < 1 / a + 2 / b := by positivity
  have hab : 0 < a * b := mul_pos ha hb
  have hkey : 9 * a * b ≤ b + 2 * a := by
    nlinarith [sq_nonneg (3 * b - 1)]
  nlinarith
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : (9 ≤ 1 / a + 2 / b) := @DtrGoal a b ha hb h
#print axioms DtrGoal
end G1_F1746_prefix_2_3_full
namespace G1_F1746_prefix_2_4_lemma
theorem DtrLemma24 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : 0 ≤ 9 * a ^ 2 - 7 * a + 2 := by
  nlinarith [sq_nonneg (18 * a - 7)]
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : (0 ≤ 9 * a ^ 2 - 7 * a + 2) := @DtrLemma24 a b ha hb h
#print axioms DtrLemma24
end G1_F1746_prefix_2_4_lemma
namespace G1_F1746_prefix_3_1_lemma
theorem DtrLemma11 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : 9 * a * b ≤ 2 * a + b := by
  have hh : (a + 2 * b) * (a - b) = a - b := by rw [h]; ring
  nlinarith [sq_nonneg (a - b), hh]
theorem DtrLemma31 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : 9 * a * b ≤ 2 * a + b := by
  exact (@DtrLemma11 a b ha hb h)
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : (9 * a * b ≤ 2 * a + b) := @DtrLemma31 a b ha hb h
#print axioms DtrLemma31
end G1_F1746_prefix_3_1_lemma
namespace G1_F1746_prefix_3_1_full
theorem DtrLemma11 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : 9 * a * b ≤ 2 * a + b := by
  have hh : (a + 2 * b) * (a - b) = a - b := by rw [h]; ring
  nlinarith [sq_nonneg (a - b), hh]
theorem DtrGoal (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : 9 ≤ 1 / a + 2 / b := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  field_simp
  nlinarith [(@DtrLemma11 a b ha hb h)]
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : (9 ≤ 1 / a + 2 / b) := @DtrGoal a b ha hb h
#print axioms DtrGoal
end G1_F1746_prefix_3_1_full
namespace G1_F1746_prefix_3_2_lemma
theorem DtrLemma32 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : 9 * (a * b) ≤ b + 2 * a := by
  have ha' : a = 1 - 2 * b := by linarith
  rw [ha']
  nlinarith [sq_nonneg (1 - 3 * b)]
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : (9 * (a * b) ≤ b + 2 * a) := @DtrLemma32 a b ha hb h
#print axioms DtrLemma32
end G1_F1746_prefix_3_2_lemma
namespace G1_F1746_prefix_3_2_full
theorem DtrGoal (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : 9 ≤ 1 / a + 2 / b := by
  have ha' : a = 1 - 2 * b := by linarith
  have hnum : 9 * (a * b) ≤ b + 2 * a := by
    rw [ha']
    nlinarith [sq_nonneg (1 - 3 * b)]
  have heq : 1 / a + 2 / b = (b + 2 * a) / (a * b) := by
    field_simp
    <;> ring
  rw [heq]
  exact (le_div_iff₀ (mul_pos ha hb)).2 hnum
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : (9 ≤ 1 / a + 2 / b) := @DtrGoal a b ha hb h
#print axioms DtrGoal
end G1_F1746_prefix_3_2_full
namespace G1_F1746_prefix_3_3_lemma
theorem DtrLemma33 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : 9 * (a * b) ≤ (1 / a + 2 / b) * (a * b) := by
  have heq : (1 / a + 2 / b) * (a * b) = b + 2 * a := by
    field_simp
  rw [heq]
  nlinarith [sq_nonneg (3 * b - 1)]
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : (9 * (a * b) ≤ (1 / a + 2 / b) * (a * b)) := @DtrLemma33 a b ha hb h
#print axioms DtrLemma33
end G1_F1746_prefix_3_3_lemma
namespace G1_F1746_prefix_3_4_lemma
theorem DtrLemma34 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : 0 ≤ 9 * a ^ 2 - 7 * a + 2 := by
  nlinarith [sq_nonneg (18 * a - 7)]
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : (0 ≤ 9 * a ^ 2 - 7 * a + 2) := @DtrLemma34 a b ha hb h
#print axioms DtrLemma34
end G1_F1746_prefix_3_4_lemma
namespace G1_F2423_off2_5_3_lemma
theorem DtrLemma53 (f : ℤ → ℤ) : ∀ a b : ℤ, -2*a*b+a = 1 → -2*a*b-b^2+a = 0 → b^2 = 1 := by
  intro a b h1 h2
  nlinarith
example (f : ℤ → ℤ) : (∀ a b : ℤ, -2*a*b+a = 1 → -2*a*b-b^2+a = 0 → b^2 = 1) := @DtrLemma53 f
#print axioms DtrLemma53
end G1_F2423_off2_5_3_lemma
namespace G1_F2423_off2_6_3_lemma
theorem DtrLemma63 (f : ℤ → ℤ) : ∀ a b : ℤ, b ^ 2 = 1 → -2 * a * b + a = 1 → b = 1 ∧ a = -1 := by
  intro a b hb h
  have hp : (b - 1) * (b + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hp with h | h
  · have hb1 : b = 1 := by linarith
    subst b
    constructor <;> nlinarith
  · have hb1 : b = -1 := by linarith
    subst b
    omega
example (f : ℤ → ℤ) : (∀ a b : ℤ, b ^ 2 = 1 → -2 * a * b + a = 1 → b = 1 ∧ a = -1) := @DtrLemma63 f
#print axioms DtrLemma63
end G1_F2423_off2_6_3_lemma
namespace G1_F2423_off4_4_1_lemma
theorem DtrLemma41 (f : ℤ → ℤ) : (∀ x y, f (-f x - f y) = 1 - x - y) → Function.Injective f := by
  intro h a b hab
  have ha := h a 0
  have hb := h b 0
  rw [hab] at ha
  linarith
example (f : ℤ → ℤ) : ((∀ x y, f (-f x - f y) = 1 - x - y) → Function.Injective f) := @DtrLemma41 f
#print axioms DtrLemma41
end G1_F2423_off4_4_1_lemma
namespace G1_F2423_on0_6_2_lemma
theorem DtrLemma62 (f : ℤ → ℤ) : ∀ a b : ℤ, a - 0 = b - 0 → a = b := by
  intro a b h
  simpa using h
example (f : ℤ → ℤ) : (∀ a b : ℤ, a - 0 = b - 0 → a = b) := @DtrLemma62 f
#print axioms DtrLemma62
end G1_F2423_on0_6_2_lemma
namespace G1_F2423_on2_4_3_lemma
theorem DtrLemma43 (f : ℤ → ℤ) : ∀ (f : ℤ → ℤ), (∀ x y, f (-f x - f y) = 1 - x - y) → Function.Injective f := by
  intro f H a b hab
  have h1 := H a 0
  have h2 := H b 0
  rw [hab] at h1
  linarith
example (f : ℤ → ℤ) : (∀ (f : ℤ → ℤ), (∀ x y, f (-f x - f y) = 1 - x - y) → Function.Injective f) := @DtrLemma43 f
#print axioms DtrLemma43
end G1_F2423_on2_4_3_lemma
namespace G1_F2423_on2_5_2_lemma
theorem DtrLemma52 (f : ℤ → ℤ) : ∀ (f : ℤ → ℤ), (∀ x y, f (-f x - f y) = 1 - x - y) → Function.Injective f := by
  intro f h a b hab
  have ha := h a 0
  have hb := h b 0
  rw [hab] at ha
  linarith
example (f : ℤ → ℤ) : (∀ (f : ℤ → ℤ), (∀ x y, f (-f x - f y) = 1 - x - y) → Function.Injective f) := @DtrLemma52 f
#print axioms DtrLemma52
end G1_F2423_on2_5_2_lemma
namespace G1_F2423_on2_5_4_lemma
theorem DtrLemma54 (f : ℤ → ℤ) : ∀ (f : ℤ → ℤ), (∀ x y, f (-f x - f y) = 1 - x - y) → Function.Injective f := by
  intro f h a b hab
  have ha := h a 0
  have hb := h b 0
  rw [hab] at ha
  rw [ha] at hb
  linarith
example (f : ℤ → ℤ) : (∀ (f : ℤ → ℤ), (∀ x y, f (-f x - f y) = 1 - x - y) → Function.Injective f) := @DtrLemma54 f
#print axioms DtrLemma54
end G1_F2423_on2_5_4_lemma
namespace G1_F2423_on2_6_2_lemma
theorem DtrLemma62 (f : ℤ → ℤ) : ∀ (f : ℤ → ℤ), (∀ x y, f (-f x - f y) = 1 - x - y) → Function.Injective f := by
  intro f h a b hab
  have ha := h a 0
  have hb := h b 0
  rw [hab] at ha
  omega
example (f : ℤ → ℤ) : (∀ (f : ℤ → ℤ), (∀ x y, f (-f x - f y) = 1 - x - y) → Function.Injective f) := @DtrLemma62 f
#print axioms DtrLemma62
end G1_F2423_on2_6_2_lemma
namespace G1_F2423_on4_5_4_lemma
theorem DtrLemma54 (f : ℤ → ℤ) : (∀ x y, f (-f x - f y) = 1 - x - y) → Function.Surjective f ∧ Function.Injective f := by
  intro H
  constructor
  · intro z
    use -f (1 - z) - f 0
    have h := H (1 - z) 0
    simpa using h
  · intro a b hab
    have ha := H a 0
    have hb := H b 0
    rw [hab] at ha
    linarith
example (f : ℤ → ℤ) : ((∀ x y, f (-f x - f y) = 1 - x - y) → Function.Surjective f ∧ Function.Injective f) := @DtrLemma54 f
#print axioms DtrLemma54
end G1_F2423_on4_5_4_lemma
namespace G1_F2423_on4_6_2_lemma
theorem DtrLemma54 (f : ℤ → ℤ) : (∀ x y, f (-f x - f y) = 1 - x - y) → Function.Surjective f ∧ Function.Injective f := by
  intro H
  constructor
  · intro z
    use -f (1 - z) - f 0
    have h := H (1 - z) 0
    simpa using h
  · intro a b hab
    have ha := H a 0
    have hb := H b 0
    rw [hab] at ha
    linarith
theorem DtrLemma62 (f : ℤ → ℤ) : (∀ x y, f (-f x - f y) = 1 - x - y) → ∀ x y, f (x + y) = f x + f y - f 0 := by
  intro h
  obtain ⟨_, hi⟩ := (@DtrLemma54 f) h
  intro x y
  have h₁ := h (x + y) 0
  have h₂ := h x y
  have he : -f (x + y) - f 0 = -f x - f y := hi (by linarith)
  linarith
example (f : ℤ → ℤ) : ((∀ x y, f (-f x - f y) = 1 - x - y) → ∀ x y, f (x + y) = f x + f y - f 0) := @DtrLemma62 f
#print axioms DtrLemma62
end G1_F2423_on4_6_2_lemma
namespace G1_F3103_prefix_1_1_lemma
theorem DtrLemma11 (a b c : ℝ) : a ^ 2 + 2 * b ^ 2 - 2 * b * c = 16 ∧ 2 * a * b - c ^ 2 = 16 → a = b ∧ b = c := by
  intro h
  have hs : (a - b) ^ 2 + (b - c) ^ 2 = 0 := by nlinarith [h.1, h.2]
  have h1 : (a - b) ^ 2 = 0 := by nlinarith [sq_nonneg (b - c)]
  have h2 : (b - c) ^ 2 = 0 := by nlinarith [sq_nonneg (a - b)]
  constructor <;> nlinarith
example (a b c : ℝ) : (a ^ 2 + 2 * b ^ 2 - 2 * b * c = 16 ∧ 2 * a * b - c ^ 2 = 16 → a = b ∧ b = c) := @DtrLemma11 a b c
#print axioms DtrLemma11
end G1_F3103_prefix_1_1_lemma
namespace G1_F3103_prefix_1_2_lemma
theorem DtrLemma12 (a b c : ℝ) : a ^ 2 + 2 * b ^ 2 - 2 * b * c = 16 ∧ 2 * a * b - c ^ 2 = 16 → a = b ∧ b = c := by
  rintro ⟨h₁, h₂⟩
  have h : (a - b) ^ 2 + (b - c) ^ 2 = 0 := by nlinarith
  have h₁' : a - b = 0 := by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c)]
  have h₂' : b - c = 0 := by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c)]
  constructor <;> linarith
example (a b c : ℝ) : (a ^ 2 + 2 * b ^ 2 - 2 * b * c = 16 ∧ 2 * a * b - c ^ 2 = 16 → a = b ∧ b = c) := @DtrLemma12 a b c
#print axioms DtrLemma12
end G1_F3103_prefix_1_2_lemma
namespace G1_F3103_prefix_1_3_lemma
theorem DtrLemma13 (a b c : ℝ) : (a^2 + 2 * b^2 - 2 * b * c = 16 ∧ 2 * a * b - c^2 = 16) → a = b ∧ b = c := by
  intro h
  have hs : (a - b) ^ 2 + (b - c) ^ 2 = 0 := by nlinarith [h.1, h.2]
  have h1 : (a - b) ^ 2 = 0 := by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c)]
  have h2 : (b - c) ^ 2 = 0 := by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c)]
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h1), sub_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩
example (a b c : ℝ) : ((a^2 + 2 * b^2 - 2 * b * c = 16 ∧ 2 * a * b - c^2 = 16) → a = b ∧ b = c) := @DtrLemma13 a b c
#print axioms DtrLemma13
end G1_F3103_prefix_1_3_lemma
namespace G1_F3103_prefix_1_4_lemma
theorem DtrLemma14 (a b c : ℝ) : a^2 + 2 * b^2 - 2 * b * c - (2 * a * b - c^2) = (a - b)^2 + (b - c)^2 := by
  ring
example (a b c : ℝ) : (a^2 + 2 * b^2 - 2 * b * c - (2 * a * b - c^2) = (a - b)^2 + (b - c)^2) := @DtrLemma14 a b c
#print axioms DtrLemma14
end G1_F3103_prefix_1_4_lemma
namespace G1_F3103_prefix_2_2_lemma
theorem DtrLemma22 (a b c : ℝ) : a ^ 2 + 2 * b ^ 2 - 2 * b * c = 16 ∧ 2 * a * b - c ^ 2 = 16 → a = b ∧ b = c := by
  rintro ⟨h₁, h₂⟩
  have h : (a - b) ^ 2 + (b - c) ^ 2 = 0 := by nlinarith
  have hab : a - b = 0 := by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c)]
  have hbc : b - c = 0 := by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c)]
  exact ⟨by linarith, by linarith⟩
example (a b c : ℝ) : (a ^ 2 + 2 * b ^ 2 - 2 * b * c = 16 ∧ 2 * a * b - c ^ 2 = 16 → a = b ∧ b = c) := @DtrLemma22 a b c
#print axioms DtrLemma22
end G1_F3103_prefix_2_2_lemma
namespace G1_F3103_prefix_2_3_lemma
theorem DtrLemma23 (a b c : ℝ) : a ^ 2 = 16 → a = 4 ∨ a = -4 := by
  intro h
  have h' : a ^ 2 = (4 : ℝ) ^ 2 := by nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with h | h
  · exact Or.inl h
  · exact Or.inr h
example (a b c : ℝ) : (a ^ 2 = 16 → a = 4 ∨ a = -4) := @DtrLemma23 a b c
#print axioms DtrLemma23
end G1_F3103_prefix_2_3_lemma
namespace G1_F3103_prefix_2_3_full
theorem DtrLemma13 (a b c : ℝ) : (a^2 + 2 * b^2 - 2 * b * c = 16 ∧ 2 * a * b - c^2 = 16) → a = b ∧ b = c := by
  intro h
  have hs : (a - b) ^ 2 + (b - c) ^ 2 = 0 := by nlinarith [h.1, h.2]
  have h1 : (a - b) ^ 2 = 0 := by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c)]
  have h2 : (b - c) ^ 2 = 0 := by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c)]
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h1), sub_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩
theorem DtrGoal (a b c : ℝ) : a^2 + 2 * b^2 - 2 * b * c = 16 ∧ 2 * a * b - c^2 = 16 ↔ (a = 4 ∧ b = 4 ∧ c = 4) ∨ (a = -4 ∧ b = -4 ∧ c = -4) := by
  constructor
  · intro h
    obtain ⟨hab, hbc⟩ := (@DtrLemma13 a b c) h
    have hc : c = a := by linarith
    subst b
    subst c
    have ha : a ^ 2 = 16 := by nlinarith [h.1]
    have hs : a = 4 ∨ a = -4 := by
      have h' : a ^ 2 = (4 : ℝ) ^ 2 := by nlinarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with h | h
      · exact Or.inl h
      · exact Or.inr h
    rcases hs with rfl | rfl
    · left
      norm_num
    · right
      norm_num
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num
example (a b c : ℝ) : (a^2 + 2 * b^2 - 2 * b * c = 16 ∧ 2 * a * b - c^2 = 16 ↔ (a = 4 ∧ b = 4 ∧ c = 4) ∨ (a = -4 ∧ b = -4 ∧ c = -4)) := @DtrGoal a b c
#print axioms DtrGoal
end G1_F3103_prefix_2_3_full
namespace G1_F3103_prefix_2_4_lemma
theorem DtrLemma24 (a b c : ℝ) : (a - b)^2 + (b - c)^2 = a^2 + 2 * b^2 - 2 * b * c - (2 * a * b - c^2) := by
  ring
example (a b c : ℝ) : ((a - b)^2 + (b - c)^2 = a^2 + 2 * b^2 - 2 * b * c - (2 * a * b - c^2)) := @DtrLemma24 a b c
#print axioms DtrLemma24
end G1_F3103_prefix_2_4_lemma
namespace G1_F3103_prefix_3_1_lemma
theorem DtrLemma11 (a b c : ℝ) : a ^ 2 + 2 * b ^ 2 - 2 * b * c = 16 ∧ 2 * a * b - c ^ 2 = 16 → a = b ∧ b = c := by
  intro h
  have hs : (a - b) ^ 2 + (b - c) ^ 2 = 0 := by nlinarith [h.1, h.2]
  have h1 : (a - b) ^ 2 = 0 := by nlinarith [sq_nonneg (b - c)]
  have h2 : (b - c) ^ 2 = 0 := by nlinarith [sq_nonneg (a - b)]
  constructor <;> nlinarith
theorem DtrLemma31 (a b c : ℝ) : a ^ 2 + 2 * b ^ 2 - 2 * b * c = 16 ∧ 2 * a * b - c ^ 2 = 16 → a = b ∧ b = c := by
  exact (@DtrLemma11 a b c)
example (a b c : ℝ) : (a ^ 2 + 2 * b ^ 2 - 2 * b * c = 16 ∧ 2 * a * b - c ^ 2 = 16 → a = b ∧ b = c) := @DtrLemma31 a b c
#print axioms DtrLemma31
end G1_F3103_prefix_3_1_lemma
namespace G1_F3103_prefix_3_3_lemma
theorem DtrLemma33 (a b c : ℝ) : a ^ 2 = 16 → a = 4 ∨ a = -4 := by
  intro h
  have h' : a ^ 2 = (4 : ℝ) ^ 2 := by nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with h | h
  · exact Or.inl h
  · exact Or.inr h
example (a b c : ℝ) : (a ^ 2 = 16 → a = 4 ∨ a = -4) := @DtrLemma33 a b c
#print axioms DtrLemma33
end G1_F3103_prefix_3_3_lemma
namespace G1_F3647_off0_4_2_lemma
theorem DtrLemma42 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * f 0 = f 0 := by
  simpa using h 0 0
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * f 0 = f 0) := @DtrLemma42 f h
#print axioms DtrLemma42
end G1_F3647_off0_4_2_lemma
namespace G1_F3647_off0_4_3_lemma
theorem DtrLemma43 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * (f 0 - 1) = 0 := by
  have h0 := h 0 0
  simp only [zero_add, mul_zero, add_zero] at h0
  nlinarith
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * (f 0 - 1) = 0) := @DtrLemma43 f h
#print axioms DtrLemma43
end G1_F3647_off0_4_3_lemma
namespace G1_F3647_off0_5_2_lemma
theorem DtrLemma52 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * f 0 = f 0 := by
  simpa only [zero_add, mul_zero, add_zero] using h 0 0
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * f 0 = f 0) := @DtrLemma52 f h
#print axioms DtrLemma52
end G1_F3647_off0_5_2_lemma
namespace G1_F3647_off0_5_4_lemma
theorem DtrLemma54 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * f 0 = f 0 := by
  simpa using h 0 0
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * f 0 = f 0) := @DtrLemma54 f h
#print axioms DtrLemma54
end G1_F3647_off0_5_4_lemma
namespace G1_F3647_off0_6_2_lemma
theorem DtrLemma62 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * f 0 = f 0 := by
  simpa using h 0 0
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * f 0 = f 0) := @DtrLemma62 f h
#print axioms DtrLemma62
end G1_F3647_off0_6_2_lemma
namespace G1_F3647_off0_6_3_lemma
theorem DtrLemma63 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * (f 0 - 1) = 0 := by
  have h0 := h 0 0
  simp only [zero_add, mul_zero, add_zero] at h0
  nlinarith
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * (f 0 - 1) = 0) := @DtrLemma63 f h
#print axioms DtrLemma63
end G1_F3647_off0_6_3_lemma
namespace G1_F3647_off0_6_4_lemma
theorem DtrLemma64 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * f 0 = f 0 := by
  simpa using h 0 0
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * f 0 = f 0) := @DtrLemma64 f h
#print axioms DtrLemma64
end G1_F3647_off0_6_4_lemma
namespace G1_F3647_off2_5_1_lemma
theorem DtrLemma51 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * f 0 = f 0 := by
  have h00 := h 0 0
  norm_num at h00
  exact h00
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * f 0 = f 0) := @DtrLemma51 f h
#print axioms DtrLemma51
end G1_F3647_off2_5_1_lemma
namespace G1_F3647_off2_5_2_lemma
theorem DtrLemma52 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 = 1 := by
  have h00 := h 0 0
  simp only [zero_add, mul_zero, add_zero] at h00
  have ha : f 0 * (f 0 - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp ha with ha | ha
  · have hf : ∀ x, f x = 0 := by
      intro x
      have hx := h x 0
      rw [ha] at hx
      simpa using hx.symm
    have h11 := h 1 1
    norm_num at h11
    rw [hf 1, hf 2] at h11
    norm_num at h11
  · exact sub_eq_zero.mp ha
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 = 1) := @DtrLemma52 f h
#print axioms DtrLemma52
end G1_F3647_off2_5_2_lemma
namespace G1_F3647_off2_6_4_lemma
theorem DtrLemma64 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * f 0 = f 0 := by
  simpa using h 0 0
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * f 0 = f 0) := @DtrLemma64 f h
#print axioms DtrLemma64
end G1_F3647_off2_6_4_lemma
namespace G1_F3647_off4_6_2_lemma
theorem DtrLemma62 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 = 0 ∨ f 0 = 1 := by
  have h00 : f 0 * f 0 = f 0 := by simpa using h 0 0
  have hf : f 0 * (f 0 - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hf with hz | hz
  · exact Or.inl hz
  · exact Or.inr (by linarith)
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 = 0 ∨ f 0 = 1) := @DtrLemma62 f h
#print axioms DtrLemma62
end G1_F3647_off4_6_2_lemma
namespace G1_F3647_on0_5_2_lemma
theorem DtrLemma52 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * f 0 = f 0 := by
  simpa only [zero_add, mul_zero, add_zero] using h 0 0
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * f 0 = f 0) := @DtrLemma52 f h
#print axioms DtrLemma52
end G1_F3647_on0_5_2_lemma
namespace G1_F3647_on0_6_4_lemma
theorem DtrLemma64 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * f 0 = f 0 := by
  simpa using h 0 0
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * f 0 = f 0) := @DtrLemma64 f h
#print axioms DtrLemma64
end G1_F3647_on0_6_4_lemma
namespace G1_F3647_on0_6_4_full
theorem DtrGoal (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (∀ t, f t = -t + 1) ∨ (∀ t, f t = t + 1) := by
  have hh : f 0 * f 0 = f 0 := by simpa using h 0 0
  have hz : f 0 ≠ 0 := by
    intro hz
    have h1 : f 1 = 0 := by
      have hh1 := h 0 1
      rw [hz, zero_mul] at hh1
      simpa using hh1.symm
    have hh1 := h 1 1
    rw [h1, zero_mul] at hh1
    norm_num at hh1
    have h2 : f 2 = -1 := by linarith
    have hh2 := h 2 0
    norm_num at hh2
    rw [hz, mul_zero, h2] at hh2
    norm_num at hh2
  have h0 : f 0 = 1 := by
    apply mul_left_cancel₀ hz
    simpa using hh
  have hp : f 1 * f (-1) = 0 := by
    have hh := h 1 (-1)
    norm_num at hh
    rw [h0] at hh
    linarith
  rcases mul_eq_zero.mp hp with hp | hn
  · left
    intro t
    have hh := h 1 (t - 1)
    rw [hp, zero_mul] at hh
    have ht : 1 + (t - 1) = t := by ring
    rw [ht] at hh
    linarith
  · right
    intro t
    have hh := h (-1) (t + 1)
    rw [hn, zero_mul] at hh
    have ht : -1 + (t + 1) = t := by ring
    rw [ht] at hh
    linarith
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : ((∀ t, f t = -t + 1) ∨ (∀ t, f t = t + 1)) := @DtrGoal f h
#print axioms DtrGoal
end G1_F3647_on0_6_4_full
namespace G1_F3647_on2_4_2_lemma
theorem DtrLemma42 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * f 0 = f 0 := by
  have h00 := h 0 0
  simpa using h00
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * f 0 = f 0) := @DtrLemma42 f h
#print axioms DtrLemma42
end G1_F3647_on2_4_2_lemma
namespace G1_F3647_on2_5_1_lemma
theorem DtrLemma51 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * f 0 = f 0 := by
  have h00 := h 0 0
  norm_num at h00
  exact h00
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * f 0 = f 0) := @DtrLemma51 f h
#print axioms DtrLemma51
end G1_F3647_on2_5_1_lemma
namespace G1_F3647_on2_5_2_lemma
theorem DtrLemma52 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * f 0 = f 0 := by
  simpa only [zero_add, mul_zero, add_zero] using h 0 0
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * f 0 = f 0) := @DtrLemma52 f h
#print axioms DtrLemma52
end G1_F3647_on2_5_2_lemma
namespace G1_F3647_on2_6_1_lemma
theorem DtrLemma61 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * (f 0 - 1) = 0 := by
  have h00 := h 0 0
  norm_num at h00
  nlinarith
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * (f 0 - 1) = 0) := @DtrLemma61 f h
#print axioms DtrLemma61
end G1_F3647_on2_6_1_lemma
namespace G1_F3647_on2_6_2_lemma
theorem DtrLemma62 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * f 0 = f 0 := by
  simpa only [zero_add, mul_zero, add_zero] using h 0 0
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * f 0 = f 0) := @DtrLemma62 f h
#print axioms DtrLemma62
end G1_F3647_on2_6_2_lemma
namespace G1_F3647_on4_6_1_lemma
theorem DtrLemma61 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * f 0 = f 0 := by
  simpa using h 0 0
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * f 0 = f 0) := @DtrLemma61 f h
#print axioms DtrLemma61
end G1_F3647_on4_6_1_lemma
namespace G1_F3647_on4_6_2_lemma
theorem DtrLemma62 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * (f 0 - 1) = 0 := by
  have h00 : f 0 * f 0 = f 0 := by simpa using h 0 0
  nlinarith
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * (f 0 - 1) = 0) := @DtrLemma62 f h
#print axioms DtrLemma62
end G1_F3647_on4_6_2_lemma
namespace G1_F3647_on4_6_3_lemma
theorem DtrLemma63 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0) * (f 0 - 1) = 0 := by
  have h00 := h 0 0
  norm_num at h00
  nlinarith
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : ((f 0) * (f 0 - 1) = 0) := @DtrLemma63 f h
#print axioms DtrLemma63
end G1_F3647_on4_6_3_lemma
namespace G1_F3647_placebo_4_2_lemma
theorem DtrLemma42 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * f 0 = f 0 := by
  simpa using h 0 0
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * f 0 = f 0) := @DtrLemma42 f h
#print axioms DtrLemma42
end G1_F3647_placebo_4_2_lemma
namespace G1_F3647_placebo_5_1_lemma
theorem DtrLemma51 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * f 0 = f 0 := by
  have h00 := h 0 0
  norm_num at h00
  simpa using h00
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * f 0 = f 0) := @DtrLemma51 f h
#print axioms DtrLemma51
end G1_F3647_placebo_5_1_lemma
namespace G1_F3647_placebo_5_3_lemma
theorem DtrLemma53 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * (f 0 - 1) = 0 := by
  have h0 := h 0 0
  simp only [zero_add, mul_zero, add_zero] at h0
  nlinarith
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * (f 0 - 1) = 0) := @DtrLemma53 f h
#print axioms DtrLemma53
end G1_F3647_placebo_5_3_lemma
namespace G1_F3647_placebo_5_4_lemma
theorem DtrLemma54 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * f 0 = f 0 := by
  simpa using h 0 0
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * f 0 = f 0) := @DtrLemma54 f h
#print axioms DtrLemma54
end G1_F3647_placebo_5_4_lemma
namespace G1_F3647_placebo_6_1_lemma
theorem DtrLemma61 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * (f 0 - 1) = 0 := by
  have h00 := h 0 0
  norm_num at h00
  nlinarith
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * (f 0 - 1) = 0) := @DtrLemma61 f h
#print axioms DtrLemma61
end G1_F3647_placebo_6_1_lemma
namespace G1_F3647_placebo_6_2_lemma
theorem DtrLemma62 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * (f 0 - 1) = 0 := by
  have h00 := h 0 0
  norm_num at h00
  nlinarith
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * (f 0 - 1) = 0) := @DtrLemma62 f h
#print axioms DtrLemma62
end G1_F3647_placebo_6_2_lemma
namespace G1_F3647_placebo_6_4_lemma
theorem DtrLemma64 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * f 0 = f 0 := by
  simpa using h 0 0
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * f 0 = f 0) := @DtrLemma64 f h
#print axioms DtrLemma64
end G1_F3647_placebo_6_4_lemma
namespace G1_F3647_prefix_2_4_lemma
theorem DtrLemma24 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * f 0 = f 0 := by
  simpa using h 0 0
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * f 0 = f 0) := @DtrLemma24 f h
#print axioms DtrLemma24
end G1_F3647_prefix_2_4_lemma
namespace G1_F3647_prefix_3_3_lemma
theorem DtrLemma33 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * (f 0 - 1) = 0 := by
  have h0 := h 0 0
  simp only [zero_add, mul_zero, add_zero] at h0
  nlinarith
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * (f 0 - 1) = 0) := @DtrLemma33 f h
#print axioms DtrLemma33
end G1_F3647_prefix_3_3_lemma
namespace G1_F3647_prefix_3_4_lemma
theorem DtrLemma34 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * f 0 = f 0 := by
  simpa using h 0 0
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * f 0 = f 0) := @DtrLemma34 f h
#print axioms DtrLemma34
end G1_F3647_prefix_3_4_lemma
namespace G1_F3746_off0_4_1_lemma
theorem DtrLemma41 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma41 x y h₀ h₁
#print axioms DtrLemma41
end G1_F3746_off0_4_1_lemma
namespace G1_F3746_off0_4_2_lemma
theorem DtrLemma32 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
theorem DtrLemma42 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  exact (@DtrLemma32 x y h₀ h₁)
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma42 x y h₀ h₁
#print axioms DtrLemma42
end G1_F3746_off0_4_2_lemma
namespace G1_F3746_off0_5_1_lemma
theorem DtrLemma51 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma51 x y h₀ h₁
#print axioms DtrLemma51
end G1_F3746_off0_5_1_lemma
namespace G1_F3746_off0_5_4_lemma
theorem DtrLemma54 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ x y : ℤ, (x : ZMod 11) = 0 → (y : ZMod 11) = 0 → 11 ∣ x ∧ 11 ∣ y := by
  intro x y hx hy
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x 11).mp hx,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y 11).mp hy⟩
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ x y : ℤ, (x : ZMod 11) = 0 → (y : ZMod 11) = 0 → 11 ∣ x ∧ 11 ∣ y) := @DtrLemma54 x y h₀ h₁
#print axioms DtrLemma54
end G1_F3746_off0_5_4_lemma
namespace G1_F3746_off0_6_1_lemma
theorem DtrLemma61 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma61 x y h₀ h₁
#print axioms DtrLemma61
end G1_F3746_off0_6_1_lemma
namespace G1_F3746_off2_4_1_lemma
theorem DtrLemma41 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma41 x y h₀ h₁
#print axioms DtrLemma41
end G1_F3746_off2_4_1_lemma
namespace G1_F3746_off2_4_4_lemma
theorem DtrLemma44 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma44 x y h₀ h₁
#print axioms DtrLemma44
end G1_F3746_off2_4_4_lemma
namespace G1_F3746_off2_5_1_lemma
theorem DtrLemma51 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma51 x y h₀ h₁
#print axioms DtrLemma51
end G1_F3746_off2_5_1_lemma
namespace G1_F3746_off2_6_4_lemma
theorem DtrLemma64 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma64 x y h₀ h₁
#print axioms DtrLemma64
end G1_F3746_off2_6_4_lemma
namespace G1_F3746_on0_4_1_lemma
theorem DtrLemma41 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma41 x y h₀ h₁
#print axioms DtrLemma41
end G1_F3746_on0_4_1_lemma
namespace G1_F3746_on0_4_4_lemma
theorem DtrLemma44 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma44 x y h₀ h₁
#print axioms DtrLemma44
end G1_F3746_on0_4_4_lemma
namespace G1_F3746_on0_5_1_lemma
theorem DtrLemma51 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma51 x y h₀ h₁
#print axioms DtrLemma51
end G1_F3746_on0_5_1_lemma
namespace G1_F3746_on0_5_4_lemma
theorem DtrLemma54 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma54 x y h₀ h₁
#print axioms DtrLemma54
end G1_F3746_on0_5_4_lemma
namespace G1_F3746_on0_6_1_lemma
theorem DtrLemma61 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma61 x y h₀ h₁
#print axioms DtrLemma61
end G1_F3746_on0_6_1_lemma
namespace G1_F3746_on0_6_4_lemma
theorem DtrLemma64 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma64 x y h₀ h₁
#print axioms DtrLemma64
end G1_F3746_on0_6_4_lemma
namespace G1_F3746_on2_4_1_lemma
theorem DtrLemma41 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma41 x y h₀ h₁
#print axioms DtrLemma41
end G1_F3746_on2_4_1_lemma
namespace G1_F3746_on2_4_4_lemma
theorem DtrLemma44 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma44 x y h₀ h₁
#print axioms DtrLemma44
end G1_F3746_on2_4_4_lemma
namespace G1_F3746_on2_5_1_lemma
theorem DtrLemma51 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma51 x y h₀ h₁
#print axioms DtrLemma51
end G1_F3746_on2_5_1_lemma
namespace G1_F3746_on2_5_2_lemma
theorem DtrLemma52 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : 6 * (5 * x + 6 * y) - 5 * (6 * x + 5 * y) = 11 * y := by
  ring
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (6 * (5 * x + 6 * y) - 5 * (6 * x + 5 * y) = 11 * y) := @DtrLemma52 x y h₀ h₁
#print axioms DtrLemma52
end G1_F3746_on2_5_2_lemma
namespace G1_F3746_on2_6_1_lemma
theorem DtrLemma61 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma61 x y h₀ h₁
#print axioms DtrLemma61
end G1_F3746_on2_6_1_lemma
namespace G1_F3746_on2_6_2_lemma
theorem DtrLemma62 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : 6 * (5 * x + 6 * y) - 5 * (6 * x + 5 * y) = 11 * y := by
  ring
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (6 * (5 * x + 6 * y) - 5 * (6 * x + 5 * y) = 11 * y) := @DtrLemma62 x y h₀ h₁
#print axioms DtrLemma62
end G1_F3746_on2_6_2_lemma
namespace G1_F3746_on2_6_3_lemma
theorem DtrLemma63 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma63 x y h₀ h₁
#print axioms DtrLemma63
end G1_F3746_on2_6_3_lemma
namespace G1_F3746_on2_6_4_lemma
theorem DtrLemma64 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma64 x y h₀ h₁
#print axioms DtrLemma64
end G1_F3746_on2_6_4_lemma
namespace G1_F3746_placebo_4_1_lemma
theorem DtrLemma41 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma41 x y h₀ h₁
#print axioms DtrLemma41
end G1_F3746_placebo_4_1_lemma
namespace G1_F3746_placebo_4_3_lemma
theorem DtrLemma43 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ℤ, (a : ZMod 11) ^ 2 = ((a ^ 2 : ℤ) : ZMod 11) := by
  intro a b
  norm_cast
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ℤ, (a : ZMod 11) ^ 2 = ((a ^ 2 : ℤ) : ZMod 11)) := @DtrLemma43 x y h₀ h₁
#print axioms DtrLemma43
end G1_F3746_placebo_4_3_lemma
namespace G1_F3746_placebo_5_1_lemma
theorem DtrLemma51 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma51 x y h₀ h₁
#print axioms DtrLemma51
end G1_F3746_placebo_5_1_lemma
namespace G1_F3746_placebo_5_2_lemma
theorem DtrLemma52 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  intro a b h
  revert a b
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma52 x y h₀ h₁
#print axioms DtrLemma52
end G1_F3746_placebo_5_2_lemma
namespace G1_F3746_placebo_5_3_lemma
theorem DtrLemma53 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ℤ, (a : ZMod 11) ^ 2 = ((a ^ 2 : ℤ) : ZMod 11) := by
  intro a b
  norm_cast
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ℤ, (a : ZMod 11) ^ 2 = ((a ^ 2 : ℤ) : ZMod 11)) := @DtrLemma53 x y h₀ h₁
#print axioms DtrLemma53
end G1_F3746_placebo_5_3_lemma
namespace G1_F3746_placebo_5_4_lemma
theorem DtrLemma54 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma54 x y h₀ h₁
#print axioms DtrLemma54
end G1_F3746_placebo_5_4_lemma
namespace G1_F3746_placebo_6_1_lemma
theorem DtrLemma61 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma61 x y h₀ h₁
#print axioms DtrLemma61
end G1_F3746_placebo_6_1_lemma
namespace G1_F3746_placebo_6_4_lemma
theorem DtrLemma64 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma64 x y h₀ h₁
#print axioms DtrLemma64
end G1_F3746_placebo_6_4_lemma
namespace G1_F3746_prefix_2_1_lemma
theorem DtrLemma21 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma21 x y h₀ h₁
#print axioms DtrLemma21
end G1_F3746_prefix_2_1_lemma
namespace G1_F3746_prefix_2_4_lemma
theorem DtrLemma24 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma24 x y h₀ h₁
#print axioms DtrLemma24
end G1_F3746_prefix_2_4_lemma
namespace G1_F3746_prefix_3_1_lemma
theorem DtrLemma31 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma31 x y h₀ h₁
#print axioms DtrLemma31
end G1_F3746_prefix_3_1_lemma
namespace G1_F3746_prefix_3_2_lemma
theorem DtrLemma32 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma32 x y h₀ h₁
#print axioms DtrLemma32
end G1_F3746_prefix_3_2_lemma
namespace G1_F3746_prefix_3_3_lemma
theorem DtrLemma21 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
theorem DtrLemma33 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  exact (@DtrLemma21 x y h₀ h₁)
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma33 x y h₀ h₁
#print axioms DtrLemma33
end G1_F3746_prefix_3_3_lemma
namespace G1_F3746_prefix_3_4_lemma
theorem DtrLemma34 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma34 x y h₀ h₁
#print axioms DtrLemma34
end G1_F3746_prefix_3_4_lemma
namespace G1_F4601_prefix_1_1_lemma
theorem DtrLemma11 (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : 4 * (a * c) * (b * d) ≤ 4 * p ^ 2 * q ^ 2 := by
  have hsq := sq_nonneg (a * b - c * d)
  have h0sq : (a * b + c * d) ^ 2 = (2 * p * q) ^ 2 := congrArg (fun x : ℝ => x ^ 2) h₀
  nlinarith [hsq, h0sq]
example (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : (4 * (a * c) * (b * d) ≤ 4 * p ^ 2 * q ^ 2) := @DtrLemma11 a b c d p q h₀ h₁ h₂
#print axioms DtrLemma11
end G1_F4601_prefix_1_1_lemma
namespace G1_F4601_prefix_1_3_lemma
theorem DtrLemma13 (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : (a * c) * (b * d) ≤ p ^ 2 * q ^ 2 := by
  have h3 : (a * b + c * d) ^ 2 = (2 * p * q) ^ 2 := by rw [h₀]
  nlinarith [sq_nonneg (a * b - c * d), h3]
example (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : ((a * c) * (b * d) ≤ p ^ 2 * q ^ 2) := @DtrLemma13 a b c d p q h₀ h₁ h₂
#print axioms DtrLemma13
end G1_F4601_prefix_1_3_lemma
namespace G1_F4601_prefix_1_3_full
theorem DtrGoal (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : b * d ≤ q ^ 2 := by
  have h3 : (a * b + c * d) ^ 2 = (2 * p * q) ^ 2 := by rw [h₀]
  have h4 : (a * c) * (b * d) ≤ p ^ 2 * q ^ 2 := by
    nlinarith [sq_nonneg (a * b - c * d), h3]
  by_cases hbd : 0 ≤ b * d
  · have h5 := mul_le_mul_of_nonneg_left h₁ hbd
    nlinarith [h4, h5, h₂]
  · nlinarith [sq_nonneg q]
example (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : (b * d ≤ q ^ 2) := @DtrGoal a b c d p q h₀ h₁ h₂
#print axioms DtrGoal
end G1_F4601_prefix_1_3_full
namespace G1_F4601_prefix_1_4_lemma
theorem DtrLemma14 (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : a * c * (b * d) ≤ p ^ 2 * q ^ 2 := by
  have heq : (a * b + c * d) ^ 2 = (2 * p * q) ^ 2 := congrArg (fun x : ℝ => x ^ 2) h₀
  have hs := sq_nonneg (a * b - c * d)
  nlinarith [heq, hs]
example (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : (a * c * (b * d) ≤ p ^ 2 * q ^ 2) := @DtrLemma14 a b c d p q h₀ h₁ h₂
#print axioms DtrLemma14
end G1_F4601_prefix_1_4_lemma
namespace G1_F4601_prefix_2_1_lemma
theorem DtrLemma21 (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : 4 * (a * c) * (b * d) ≤ 4 * p ^ 2 * q ^ 2 := by
  have hsq := sq_nonneg (a * b - c * d)
  have h0sq : (a * b + c * d) ^ 2 = (2 * p * q) ^ 2 := congrArg (fun x : ℝ => x ^ 2) h₀
  nlinarith [hsq, h0sq]
example (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : (4 * (a * c) * (b * d) ≤ 4 * p ^ 2 * q ^ 2) := @DtrLemma21 a b c d p q h₀ h₁ h₂
#print axioms DtrLemma21
end G1_F4601_prefix_2_1_lemma
namespace G1_F4601_prefix_2_3_lemma
theorem DtrLemma23 (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : (a * c) * (b * d) ≤ p ^ 2 * q ^ 2 := by
  have h3 : (a * b + c * d) ^ 2 = (2 * p * q) ^ 2 := by rw [h₀]
  nlinarith [sq_nonneg (a * b - c * d), h3]
example (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : ((a * c) * (b * d) ≤ p ^ 2 * q ^ 2) := @DtrLemma23 a b c d p q h₀ h₁ h₂
#print axioms DtrLemma23
end G1_F4601_prefix_2_3_lemma
namespace G1_F4601_prefix_2_3_full
theorem DtrGoal (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : b * d ≤ q ^ 2 := by
  have h3 : (a * b + c * d) ^ 2 = (2 * p * q) ^ 2 := by rw [h₀]
  have h4 : (a * c) * (b * d) ≤ p ^ 2 * q ^ 2 := by
    nlinarith [sq_nonneg (a * b - c * d), h3]
  by_cases hbd : 0 ≤ b * d
  · have h5 := mul_le_mul_of_nonneg_left h₁ hbd
    nlinarith [h4, h5, h₂]
  · nlinarith [sq_nonneg q]
example (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : (b * d ≤ q ^ 2) := @DtrGoal a b c d p q h₀ h₁ h₂
#print axioms DtrGoal
end G1_F4601_prefix_2_3_full
namespace G1_F4601_prefix_2_4_lemma
theorem DtrLemma24 (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : a * c * (b * d) ≤ p ^ 2 * q ^ 2 := by
  have heq : (a * b + c * d) ^ 2 = (2 * p * q) ^ 2 := congrArg (fun x : ℝ => x ^ 2) h₀
  have hs := sq_nonneg (a * b - c * d)
  nlinarith [heq, hs]
example (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : (a * c * (b * d) ≤ p ^ 2 * q ^ 2) := @DtrLemma24 a b c d p q h₀ h₁ h₂
#print axioms DtrLemma24
end G1_F4601_prefix_2_4_lemma
namespace G1_F4601_prefix_3_1_lemma
theorem DtrLemma31 (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : p ^ 2 * (b * d) ≤ p ^ 2 * q ^ 2 → b * d ≤ q ^ 2 := by
  intro h
  exact le_of_mul_le_mul_left h h₂
example (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : (p ^ 2 * (b * d) ≤ p ^ 2 * q ^ 2 → b * d ≤ q ^ 2) := @DtrLemma31 a b c d p q h₀ h₁ h₂
#print axioms DtrLemma31
end G1_F4601_prefix_3_1_lemma
namespace G1_F4601_prefix_3_1_full
theorem DtrGoal (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : b * d ≤ q ^ 2 := by
  have hac : 0 < a * c := lt_of_lt_of_le h₂ h₁
  by_cases hbd : b * d ≤ 0
  · nlinarith [sq_nonneg q]
  · have hbdpos : 0 < b * d := lt_of_not_ge hbd
    have hsq := sq_nonneg (a * b - c * d)
    have h0sq : (a * b + c * d) ^ 2 = (2 * p * q) ^ 2 := congrArg (fun x : ℝ => x ^ 2) h₀
    have hbound : 4 * (a * c) * (b * d) ≤ 4 * p ^ 2 * q ^ 2 := by
      nlinarith [hsq, h0sq]
    have hmul : p ^ 2 * (b * d) ≤ (a * c) * (b * d) :=
      mul_le_mul_of_nonneg_right h₁ (le_of_lt hbdpos)
    have hle : p ^ 2 * (b * d) ≤ p ^ 2 * q ^ 2 := by
      nlinarith [hbound, hmul]
    exact le_of_mul_le_mul_left hle h₂
example (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : (b * d ≤ q ^ 2) := @DtrGoal a b c d p q h₀ h₁ h₂
#print axioms DtrGoal
end G1_F4601_prefix_3_1_full
namespace G1_F4601_prefix_3_3_lemma
theorem DtrLemma33 (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : (a * c) * (b * d) ≤ p ^ 2 * q ^ 2 := by
  have h3 : (a * b + c * d) ^ 2 = (2 * p * q) ^ 2 := by rw [h₀]
  nlinarith [sq_nonneg (a * b - c * d), h3]
example (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : ((a * c) * (b * d) ≤ p ^ 2 * q ^ 2) := @DtrLemma33 a b c d p q h₀ h₁ h₂
#print axioms DtrLemma33
end G1_F4601_prefix_3_3_lemma
namespace G1_F4601_prefix_3_3_full
theorem DtrGoal (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : b * d ≤ q ^ 2 := by
  have h3 : (a * b + c * d) ^ 2 = (2 * p * q) ^ 2 := by rw [h₀]
  have h4 : (a * c) * (b * d) ≤ p ^ 2 * q ^ 2 := by
    nlinarith [sq_nonneg (a * b - c * d), h3]
  by_cases hbd : 0 ≤ b * d
  · have h5 := mul_le_mul_of_nonneg_left h₁ hbd
    nlinarith [h4, h5, h₂]
  · nlinarith [sq_nonneg q]
example (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : (b * d ≤ q ^ 2) := @DtrGoal a b c d p q h₀ h₁ h₂
#print axioms DtrGoal
end G1_F4601_prefix_3_3_full
namespace G1_F4601_prefix_3_4_lemma
theorem DtrLemma34 (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : a * c * (b * d) ≤ p ^ 2 * q ^ 2 := by
  have heq : (a * b + c * d) ^ 2 = (2 * p * q) ^ 2 := congrArg (fun x : ℝ => x ^ 2) h₀
  have hs := sq_nonneg (a * b - c * d)
  nlinarith [heq, hs]
example (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : (a * c * (b * d) ≤ p ^ 2 * q ^ 2) := @DtrLemma34 a b c d p q h₀ h₁ h₂
#print axioms DtrLemma34
end G1_F4601_prefix_3_4_lemma
namespace G1_F4601_prefix_3_4_full
theorem DtrGoal (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : b * d ≤ q ^ 2 := by
  have hbound : a * c * (b * d) ≤ p ^ 2 * q ^ 2 := by
    have heq : (a * b + c * d) ^ 2 = (2 * p * q) ^ 2 := congrArg (fun x : ℝ => x ^ 2) h₀
    have hs := sq_nonneg (a * b - c * d)
    nlinarith [heq, hs]
  by_contra h
  have hbd : q ^ 2 < b * d := lt_of_not_ge h
  have hbdnonneg : 0 ≤ b * d := by nlinarith [sq_nonneg q]
  have hmul : p ^ 2 * q ^ 2 ≤ p ^ 2 * (b * d) :=
    mul_le_mul_of_nonneg_left hbd.le (le_of_lt h₂)
  have hmul' : p ^ 2 * (b * d) ≤ (a * c) * (b * d) :=
    mul_le_mul_of_nonneg_right h₁ hbdnonneg
  nlinarith
example (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : (b * d ≤ q ^ 2) := @DtrGoal a b c d p q h₀ h₁ h₂
#print axioms DtrGoal
end G1_F4601_prefix_3_4_full
namespace G1_M002_prefix_1_1_lemma
theorem DtrLemma11 (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : (x + 1) * (y + 1) = 81 := by
  nlinarith
example (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : ((x + 1) * (y + 1) = 81) := @DtrLemma11 x y h₀ h₁ h₂
#print axioms DtrLemma11
end G1_M002_prefix_1_1_lemma
namespace G1_M002_prefix_1_3_lemma
theorem DtrLemma13 (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : y ≤ 7 := by
  have hx : y + 1 ≤ x := by omega
  nlinarith
example (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : (y ≤ 7) := @DtrLemma13 x y h₀ h₁ h₂
#print axioms DtrLemma13
end G1_M002_prefix_1_3_lemma
namespace G1_M002_prefix_1_4_lemma
theorem DtrLemma14 (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : y ≤ 7 := by
  by_contra hn
  have hy : 8 ≤ y := by omega
  have hx : 9 ≤ x := by omega
  nlinarith [mul_nonneg (show 0 ≤ x - 9 by omega) (show 0 ≤ y - 8 by omega)]
example (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : (y ≤ 7) := @DtrLemma14 x y h₀ h₁ h₂
#print axioms DtrLemma14
end G1_M002_prefix_1_4_lemma
namespace G1_M002_prefix_1_4_full
theorem DtrGoal (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : x = (26) := by
  have hy : y ≤ 7 := by
    by_contra hn
    have hy' : 8 ≤ y := by omega
    have hx : 9 ≤ x := by omega
    nlinarith [mul_nonneg (show 0 ≤ x - 9 by omega) (show 0 ≤ y - 8 by omega)]
  interval_cases y <;> ring_nf at h₂ <;> omega
example (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : (x = (26)) := @DtrGoal x y h₀ h₁ h₂
#print axioms DtrGoal
end G1_M002_prefix_1_4_full
namespace G1_M002_prefix_2_1_lemma
theorem DtrLemma21 (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : (x + 1) * (y + 1) = 81 := by
  nlinarith
example (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : ((x + 1) * (y + 1) = 81) := @DtrLemma21 x y h₀ h₁ h₂
#print axioms DtrLemma21
end G1_M002_prefix_2_1_lemma
namespace G1_M002_prefix_2_3_lemma
theorem DtrLemma23 (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : y ≤ 7 := by
  have hx : y + 1 ≤ x := by omega
  nlinarith
example (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : (y ≤ 7) := @DtrLemma23 x y h₀ h₁ h₂
#print axioms DtrLemma23
end G1_M002_prefix_2_3_lemma
namespace G1_M002_prefix_2_3_full
theorem DtrGoal (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : x = (26) := by
  have hx : y + 1 ≤ x := by omega
  have hy : y ≤ 7 := by nlinarith
  interval_cases y <;> norm_num at h₂ ⊢ <;> omega
example (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : (x = (26)) := @DtrGoal x y h₀ h₁ h₂
#print axioms DtrGoal
end G1_M002_prefix_2_3_full
namespace G1_M002_prefix_2_4_lemma
theorem DtrLemma24 (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : y ≤ 7 := by
  by_contra hn
  have hy' : 8 ≤ y := by omega
  have hx : 9 ≤ x := by omega
  nlinarith [mul_nonneg (show 0 ≤ x - 9 by omega) (show 0 ≤ y - 8 by omega)]
example (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : (y ≤ 7) := @DtrLemma24 x y h₀ h₁ h₂
#print axioms DtrLemma24
end G1_M002_prefix_2_4_lemma
namespace G1_M002_prefix_2_4_full
theorem DtrGoal (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : x = (26) := by
  have hy : y ≤ 7 := by
    by_contra hn
    have hy' : 8 ≤ y := by omega
    have hx : 9 ≤ x := by omega
    nlinarith [mul_nonneg (show 0 ≤ x - 9 by omega) (show 0 ≤ y - 8 by omega)]
  interval_cases y <;> ring_nf at h₂ <;> omega
example (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : (x = (26)) := @DtrGoal x y h₀ h₁ h₂
#print axioms DtrGoal
end G1_M002_prefix_2_4_full
namespace G1_M002_prefix_3_1_lemma
theorem DtrLemma31 (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : (x + 1) * (y + 1) = 81 := by
  nlinarith
example (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : ((x + 1) * (y + 1) = 81) := @DtrLemma31 x y h₀ h₁ h₂
#print axioms DtrLemma31
end G1_M002_prefix_3_1_lemma
namespace G1_M002_prefix_3_2_lemma
theorem DtrLemma32 (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : y ≤ 7 := by
  have hx : y + 1 ≤ x := by omega
  have hm : y * (y + 1) ≤ x * y := by
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hx (le_of_lt h₀)
  nlinarith
example (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : (y ≤ 7) := @DtrLemma32 x y h₀ h₁ h₂
#print axioms DtrLemma32
end G1_M002_prefix_3_2_lemma
namespace G1_M002_prefix_3_3_lemma
theorem DtrLemma33 (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : y ≤ 7 := by
  nlinarith
example (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : (y ≤ 7) := @DtrLemma33 x y h₀ h₁ h₂
#print axioms DtrLemma33
end G1_M002_prefix_3_3_lemma
namespace G1_M002_prefix_3_3_full
theorem DtrGoal (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : x = (26) := by
  have hx : y + 1 ≤ x := by omega
  have hy : y ≤ 7 := by nlinarith
  interval_cases y <;> norm_num at h₂ ⊢ <;> omega
example (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : (x = (26)) := @DtrGoal x y h₀ h₁ h₂
#print axioms DtrGoal
end G1_M002_prefix_3_3_full
namespace G1_M002_prefix_3_4_lemma
theorem DtrLemma34 (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : y ≤ 7 := by
  by_contra hn
  have hy' : 8 ≤ y := by omega
  have hx : 9 ≤ x := by omega
  nlinarith [mul_nonneg (show 0 ≤ x - 9 by omega) (show 0 ≤ y - 8 by omega)]
example (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : (y ≤ 7) := @DtrLemma34 x y h₀ h₁ h₂
#print axioms DtrLemma34
end G1_M002_prefix_3_4_lemma
namespace G1_M002_prefix_3_4_full
theorem DtrGoal (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : x = (26) := by
  have hy : y ≤ 7 := by
    by_contra hn
    have hy' : 8 ≤ y := by omega
    have hx : 9 ≤ x := by omega
    nlinarith [mul_nonneg (show 0 ≤ x - 9 by omega) (show 0 ≤ y - 8 by omega)]
  interval_cases y <;> ring_nf at h₂ <;> omega
example (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : (x = (26)) := @DtrGoal x y h₀ h₁ h₂
#print axioms DtrGoal
end G1_M002_prefix_3_4_full
namespace G1_M007_prefix_1_1_full
theorem DtrGoal (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : k = (19 / 4) := by
  have hs : (Real.sqrt 131) ^ 2 = 131 := Real.sq_sqrt (by norm_num)
  have hx : 4 * x = 13 - Real.sqrt 131 := by linarith
  nlinarith [h₁, hs, hx]
example (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : (k = (19 / 4)) := @DtrGoal k x h₀ h₁
#print axioms DtrGoal
end G1_M007_prefix_1_1_full
namespace G1_M007_prefix_2_1_full
theorem DtrGoal (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : k = (19 / 4) := by
  rw [h₀] at h₁
  have hs : (Real.sqrt 131) ^ 2 = 131 := Real.sq_sqrt (by norm_num)
  nlinarith [h₁, hs]
example (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : (k = (19 / 4)) := @DtrGoal k x h₀ h₁
#print axioms DtrGoal
end G1_M007_prefix_2_1_full
namespace G1_M007_prefix_2_2_full
theorem DtrGoal (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : k = (19 / 4) := by
  have hs : Real.sqrt 131 ^ 2 = 131 := Real.sq_sqrt (by norm_num)
  rw [h₀] at h₁
  nlinarith [hs]
example (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : (k = (19 / 4)) := @DtrGoal k x h₀ h₁
#print axioms DtrGoal
end G1_M007_prefix_2_2_full
namespace G1_M007_prefix_2_3_full
theorem DtrGoal (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : k = (19 / 4) := by
  have hs : (Real.sqrt 131) ^ 2 = 131 := Real.sq_sqrt (by norm_num)
  rw [h₀] at h₁
  nlinarith [hs]
example (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : (k = (19 / 4)) := @DtrGoal k x h₀ h₁
#print axioms DtrGoal
end G1_M007_prefix_2_3_full
namespace G1_M007_prefix_3_2_lemma
theorem DtrLemma32 (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : Real.sqrt 131 ^ 2 = 131 := by
  exact Real.sq_sqrt (by norm_num)
example (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : (Real.sqrt 131 ^ 2 = 131) := @DtrLemma32 k x h₀ h₁
#print axioms DtrLemma32
end G1_M007_prefix_3_2_lemma
namespace G1_M007_prefix_3_2_full
theorem DtrGoal (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : k = (19 / 4) := by
  have hs : Real.sqrt 131 ^ 2 = 131 := Real.sq_sqrt (by norm_num)
  rw [h₀] at h₁
  nlinarith [hs]
example (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : (k = (19 / 4)) := @DtrGoal k x h₀ h₁
#print axioms DtrGoal
end G1_M007_prefix_3_2_full
namespace G1_M007_prefix_3_3_full
theorem DtrGoal (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : k = (19 / 4) := by
  have hs : (Real.sqrt 131) ^ 2 = 131 := Real.sq_sqrt (by norm_num)
  rw [h₀] at h₁
  nlinarith [hs]
example (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : (k = (19 / 4)) := @DtrGoal k x h₀ h₁
#print axioms DtrGoal
end G1_M007_prefix_3_3_full
namespace G1_M007_prefix_3_4_lemma
theorem DtrLemma34 (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : Real.sqrt 131 ^ 2 = 131 := by
  exact Real.sq_sqrt (by norm_num)
example (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : (Real.sqrt 131 ^ 2 = 131) := @DtrLemma34 k x h₀ h₁
#print axioms DtrLemma34
end G1_M007_prefix_3_4_lemma
namespace G1_M037_prefix_1_1_full
theorem DtrGoal (n : ℕ) : ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring
example (n : ℕ) : (∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1)) := @DtrGoal n
#print axioms DtrGoal
end G1_M037_prefix_1_1_full
namespace G1_M037_prefix_1_2_lemma
theorem DtrLemma12 (n : ℕ) : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1) := by
  intro n
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    <;> ring
example (n : ℕ) : (∀ n : ℕ, ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1)) := @DtrLemma12 n
#print axioms DtrLemma12
end G1_M037_prefix_1_2_lemma
namespace G1_M037_prefix_1_3_lemma
theorem DtrLemma13 (n : ℕ) : ∀ k : ℕ, (1 : ℝ) / ((k + 1) * (k + 2)) = 1 / (k + 1) - 1 / (k + 2) := by
  intro k
  push_cast
  field_simp
  <;> ring
example (n : ℕ) : (∀ k : ℕ, (1 : ℝ) / ((k + 1) * (k + 2)) = 1 / (k + 1) - 1 / (k + 2)) := @DtrLemma13 n
#print axioms DtrLemma13
end G1_M037_prefix_1_3_lemma
namespace G1_M037_prefix_1_3_full
theorem DtrGoal (n : ℕ) : ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
        1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
      field_simp
      <;> ring
    rw [h]
    push_cast
    field_simp
    <;> ring
example (n : ℕ) : (∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1)) := @DtrGoal n
#print axioms DtrGoal
end G1_M037_prefix_1_3_full
namespace G1_M037_prefix_1_4_full
theorem DtrGoal (n : ℕ) : ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : (1 : ℝ) / ((n + 1) * (n + 2)) = 1 / (n + 1) - 1 / (n + 2) := by
      field_simp
      ring
    rw [h]
    push_cast
    field_simp
    ring
example (n : ℕ) : (∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1)) := @DtrGoal n
#print axioms DtrGoal
end G1_M037_prefix_1_4_full
namespace G1_M037_prefix_2_1_lemma
theorem DtrLemma21 (n : ℕ) : (1 : ℝ) / ((n + 1) * (n + 2)) + n / (n + 1) = (n + 1) / (n + 2) := by
  have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring
example (n : ℕ) : ((1 : ℝ) / ((n + 1) * (n + 2)) + n / (n + 1) = (n + 1) / (n + 2)) := @DtrLemma21 n
#print axioms DtrLemma21
end G1_M037_prefix_2_1_lemma
namespace G1_M037_prefix_2_1_full
theorem DtrGoal (n : ℕ) : ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
    have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
example (n : ℕ) : (∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1)) := @DtrGoal n
#print axioms DtrGoal
end G1_M037_prefix_2_1_full
namespace G1_M037_prefix_2_2_lemma
theorem DtrLemma22 (n : ℕ) : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1) := by
  intro n
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    <;> ring
example (n : ℕ) : (∀ n : ℕ, ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1)) := @DtrLemma22 n
#print axioms DtrLemma22
end G1_M037_prefix_2_2_lemma
namespace G1_M037_prefix_2_2_full
theorem DtrGoal (n : ℕ) : ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    <;> ring
example (n : ℕ) : (∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1)) := @DtrGoal n
#print axioms DtrGoal
end G1_M037_prefix_2_2_full
namespace G1_M037_prefix_2_3_lemma
theorem DtrLemma23 (n : ℕ) : ∀ k : ℕ, (1 : ℝ) / ((k + 1) * (k + 2)) = 1 / (k + 1) - 1 / (k + 2) := by
  intro k
  push_cast
  field_simp
  <;> ring
example (n : ℕ) : (∀ k : ℕ, (1 : ℝ) / ((k + 1) * (k + 2)) = 1 / (k + 1) - 1 / (k + 2)) := @DtrLemma23 n
#print axioms DtrLemma23
end G1_M037_prefix_2_3_lemma
namespace G1_M037_prefix_2_3_full
theorem DtrGoal (n : ℕ) : ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
        1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
      field_simp
      <;> ring
    rw [h]
    push_cast
    field_simp
    <;> ring
example (n : ℕ) : (∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1)) := @DtrGoal n
#print axioms DtrGoal
end G1_M037_prefix_2_3_full
namespace G1_M037_prefix_2_4_lemma
theorem DtrLemma24 (n : ℕ) : (1 : ℝ) / ((n + 1) * (n + 2)) = 1 / (n + 1) - 1 / (n + 2) := by
  have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring
example (n : ℕ) : ((1 : ℝ) / ((n + 1) * (n + 2)) = 1 / (n + 1) - 1 / (n + 2)) := @DtrLemma24 n
#print axioms DtrLemma24
end G1_M037_prefix_2_4_lemma
namespace G1_M037_prefix_2_4_full
theorem DtrGoal (n : ℕ) : ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : (1 : ℝ) / ((n + 1) * (n + 2)) = 1 / (n + 1) - 1 / (n + 2) := by
      have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
      have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
    rw [h]
    push_cast
    have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
    have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
example (n : ℕ) : (∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1)) := @DtrGoal n
#print axioms DtrGoal
end G1_M037_prefix_2_4_full
namespace G1_M037_prefix_3_1_lemma
theorem DtrLemma31 (n : ℕ) : (1 : ℝ) / ((n + 1) * (n + 2)) + n / (n + 1) = (n + 1) / (n + 2) := by
  have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring
example (n : ℕ) : ((1 : ℝ) / ((n + 1) * (n + 2)) + n / (n + 1) = (n + 1) / (n + 2)) := @DtrLemma31 n
#print axioms DtrLemma31
end G1_M037_prefix_3_1_lemma
namespace G1_M037_prefix_3_1_full
theorem DtrGoal (n : ℕ) : ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
    have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
example (n : ℕ) : (∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1)) := @DtrGoal n
#print axioms DtrGoal
end G1_M037_prefix_3_1_full
namespace G1_M037_prefix_3_2_lemma
theorem DtrLemma32 (n : ℕ) : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1) := by
  intro n
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    <;> ring
example (n : ℕ) : (∀ n : ℕ, ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1)) := @DtrLemma32 n
#print axioms DtrLemma32
end G1_M037_prefix_3_2_lemma
namespace G1_M037_prefix_3_2_full
theorem DtrGoal (n : ℕ) : ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    <;> ring
example (n : ℕ) : (∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1)) := @DtrGoal n
#print axioms DtrGoal
end G1_M037_prefix_3_2_full
namespace G1_M037_prefix_3_3_lemma
theorem DtrLemma33 (n : ℕ) : ∀ k : ℕ, (1 : ℝ) / ((k + 1) * (k + 2)) = 1 / (k + 1) - 1 / (k + 2) := by
  intro k
  push_cast
  field_simp
  <;> ring
example (n : ℕ) : (∀ k : ℕ, (1 : ℝ) / ((k + 1) * (k + 2)) = 1 / (k + 1) - 1 / (k + 2)) := @DtrLemma33 n
#print axioms DtrLemma33
end G1_M037_prefix_3_3_lemma
namespace G1_M037_prefix_3_3_full
theorem DtrGoal (n : ℕ) : ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
        1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
      field_simp
      <;> ring
    rw [h]
    push_cast
    field_simp
    <;> ring
example (n : ℕ) : (∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1)) := @DtrGoal n
#print axioms DtrGoal
end G1_M037_prefix_3_3_full
namespace G1_M037_prefix_3_4_lemma
theorem DtrLemma34 (n : ℕ) : (1 : ℝ) / ((n + 1) * (n + 2)) = 1 / (n + 1) - 1 / (n + 2) := by
  have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring
example (n : ℕ) : ((1 : ℝ) / ((n + 1) * (n + 2)) = 1 / (n + 1) - 1 / (n + 2)) := @DtrLemma34 n
#print axioms DtrLemma34
end G1_M037_prefix_3_4_lemma
namespace G1_M037_prefix_3_4_full
theorem DtrGoal (n : ℕ) : ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : (1 : ℝ) / ((n + 1) * (n + 2)) = 1 / (n + 1) - 1 / (n + 2) := by
      have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
      have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
    rw [h]
    push_cast
    have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
    have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
example (n : ℕ) : (∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1)) := @DtrGoal n
#print axioms DtrGoal
end G1_M037_prefix_3_4_full
namespace G1_M064_prefix_2_2_lemma
theorem DtrLemma22 (rows seats : ℕ) (h₀ : rows * seats = 450) (h₁ : (rows + 5) * (seats - 3) = 450) : (rows - 25) * (rows + 55) = 0 := by
  have hs : 3 ≤ seats := by
    by_contra h
    have hz : seats - 3 = 0 := by omega
    rw [hz, Nat.mul_zero] at h₁
    omega
  rw [Nat.mul_sub_left_distrib] at h₁
  have h2' : (rows + 5) * seats = (rows + 5) * 3 + 450 := by omega
  rw [Nat.add_mul, Nat.add_mul] at h2'
  have hlin : 5 * seats = 3 * rows + 15 := by nlinarith [h₀]
  have hm := congrArg (fun x : ℕ => rows * x) hlin
  have hquad : rows * rows + 5 * rows = 750 := by nlinarith [h₀, hm]
  have hge : 25 ≤ rows := by
    by_contra h
    have hr : rows ≤ 24 := by omega
    have hmul := Nat.mul_le_mul_right rows hr
    nlinarith
  have hx : rows - 25 + 25 = rows := by omega
  have heq : (rows - 25) * (rows - 25) + 55 * (rows - 25) = 0 := by
    nlinarith [hquad, hx]
  nlinarith
example (rows seats : ℕ) (h₀ : rows * seats = 450) (h₁ : (rows + 5) * (seats - 3) = 450) : ((rows - 25) * (rows + 55) = 0) := @DtrLemma22 rows seats h₀ h₁
#print axioms DtrLemma22
end G1_M064_prefix_2_2_lemma
namespace G1_M064_prefix_2_2_full
theorem DtrGoal (rows seats : ℕ) (h₀ : rows * seats = 450) (h₁ : (rows + 5) * (seats - 3) = 450) : rows = (25) := by
  have hs : 3 ≤ seats := by
    by_contra h
    have hz : seats - 3 = 0 := by omega
    rw [hz, Nat.mul_zero] at h₁
    omega
  rw [Nat.mul_sub_left_distrib] at h₁
  have h2' : (rows + 5) * seats = (rows + 5) * 3 + 450 := by omega
  rw [Nat.add_mul, Nat.add_mul] at h2'
  have hlin : 5 * seats = 3 * rows + 15 := by nlinarith [h₀]
  have hm := congrArg (fun x : ℕ => rows * x) hlin
  have hquad : rows * rows + 5 * rows = 750 := by nlinarith [h₀, hm]
  have hge : 25 ≤ rows := by
    by_contra h
    have hr : rows ≤ 24 := by omega
    have hmul := Nat.mul_le_mul_right rows hr
    nlinarith
  have hx : rows - 25 + 25 = rows := by omega
  have heq : (rows - 25) * (rows - 25) + 55 * (rows - 25) = 0 := by
    nlinarith [hquad, hx]
  have hz : rows - 25 = 0 := by omega
  omega
example (rows seats : ℕ) (h₀ : rows * seats = 450) (h₁ : (rows + 5) * (seats - 3) = 450) : (rows = (25)) := @DtrGoal rows seats h₀ h₁
#print axioms DtrGoal
end G1_M064_prefix_2_2_full
namespace G1_M064_prefix_3_2_lemma
theorem DtrLemma32 (rows seats : ℕ) (h₀ : rows * seats = 450) (h₁ : (rows + 5) * (seats - 3) = 450) : (rows - 25) * (rows + 55) = 0 := by
  have hs : 3 ≤ seats := by
    by_contra h
    have hz : seats - 3 = 0 := by omega
    rw [hz, Nat.mul_zero] at h₁
    omega
  rw [Nat.mul_sub_left_distrib] at h₁
  have h2' : (rows + 5) * seats = (rows + 5) * 3 + 450 := by omega
  rw [Nat.add_mul, Nat.add_mul] at h2'
  have hlin : 5 * seats = 3 * rows + 15 := by nlinarith [h₀]
  have hm := congrArg (fun x : ℕ => rows * x) hlin
  have hquad : rows * rows + 5 * rows = 750 := by nlinarith [h₀, hm]
  have hge : 25 ≤ rows := by
    by_contra h
    have hr : rows ≤ 24 := by omega
    have hmul := Nat.mul_le_mul_right rows hr
    nlinarith
  have hx : rows - 25 + 25 = rows := by omega
  have heq : (rows - 25) * (rows - 25) + 55 * (rows - 25) = 0 := by
    nlinarith [hquad, hx]
  nlinarith
example (rows seats : ℕ) (h₀ : rows * seats = 450) (h₁ : (rows + 5) * (seats - 3) = 450) : ((rows - 25) * (rows + 55) = 0) := @DtrLemma32 rows seats h₀ h₁
#print axioms DtrLemma32
end G1_M064_prefix_3_2_lemma
namespace G1_M064_prefix_3_2_full
theorem DtrGoal (rows seats : ℕ) (h₀ : rows * seats = 450) (h₁ : (rows + 5) * (seats - 3) = 450) : rows = (25) := by
  have hs : 3 ≤ seats := by
    by_contra h
    have hz : seats - 3 = 0 := by omega
    rw [hz, Nat.mul_zero] at h₁
    omega
  rw [Nat.mul_sub_left_distrib] at h₁
  have h2' : (rows + 5) * seats = (rows + 5) * 3 + 450 := by omega
  rw [Nat.add_mul, Nat.add_mul] at h2'
  have hlin : 5 * seats = 3 * rows + 15 := by nlinarith [h₀]
  have hm := congrArg (fun x : ℕ => rows * x) hlin
  have hquad : rows * rows + 5 * rows = 750 := by nlinarith [h₀, hm]
  have hge : 25 ≤ rows := by
    by_contra h
    have hr : rows ≤ 24 := by omega
    have hmul := Nat.mul_le_mul_right rows hr
    nlinarith
  have hx : rows - 25 + 25 = rows := by omega
  have heq : (rows - 25) * (rows - 25) + 55 * (rows - 25) = 0 := by
    nlinarith [hquad, hx]
  have hz : rows - 25 = 0 := by omega
  omega
example (rows seats : ℕ) (h₀ : rows * seats = 450) (h₁ : (rows + 5) * (seats - 3) = 450) : (rows = (25)) := @DtrGoal rows seats h₀ h₁
#print axioms DtrGoal
end G1_M064_prefix_3_2_full
namespace G1_M064_prefix_3_3_lemma
theorem DtrLemma33 (rows seats : ℕ) (h₀ : rows * seats = 450) (h₁ : (rows + 5) * (seats - 3) = 450) : 5 * seats = 3 * rows + 15 := by
  have hs : 3 ≤ seats := by
    by_contra h
    have hz : seats - 3 = 0 := by omega
    rw [hz] at h₁
    simp at h₁
  rw [Nat.mul_sub_left_distrib] at h₁
  have ha : (rows + 5) * seats = 450 + (rows + 5) * 3 := by omega
  nlinarith [h₀, ha]
example (rows seats : ℕ) (h₀ : rows * seats = 450) (h₁ : (rows + 5) * (seats - 3) = 450) : (5 * seats = 3 * rows + 15) := @DtrLemma33 rows seats h₀ h₁
#print axioms DtrLemma33
end G1_M064_prefix_3_3_lemma
namespace G1_M064_prefix_3_3_full
theorem DtrGoal (rows seats : ℕ) (h₀ : rows * seats = 450) (h₁ : (rows + 5) * (seats - 3) = 450) : rows = (25) := by
  have hs : 3 ≤ seats := by
    by_contra h
    have hz : seats - 3 = 0 := by omega
    rw [hz] at h₁
    simp at h₁
  rw [Nat.mul_sub_left_distrib] at h₁
  have ha : (rows + 5) * seats = 450 + (rows + 5) * 3 := by omega
  have h₂ : 5 * seats = 3 * rows + 15 := by nlinarith [h₀, ha]
  have h₃ : rows * (5 * seats) = rows * (3 * rows + 15) :=
    congrArg (fun x : ℕ => rows * x) h₂
  have hq : rows * rows + 5 * rows = 750 := by nlinarith [h₀, h₃]
  by_contra h
  have hb : rows ≤ 24 ∨ 26 ≤ rows := by omega
  rcases hb with hb | hb <;> nlinarith
example (rows seats : ℕ) (h₀ : rows * seats = 450) (h₁ : (rows + 5) * (seats - 3) = 450) : (rows = (25)) := @DtrGoal rows seats h₀ h₁
#print axioms DtrGoal
end G1_M064_prefix_3_3_full
namespace G1_M076_prefix_1_2_lemma
theorem DtrLemma12 (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ≤ x) (h₂ : Real.sqrt (x * y) * (x - y) = x + y) : (x * y - 1) * (x + y) ^ 2 = 4 * (x * y) ^ 2 := by
  have hsq : x * y * (x - y) ^ 2 = (x + y) ^ 2 := by
    calc
      x * y * (x - y) ^ 2 = (Real.sqrt (x * y) * (x - y)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt h₀.1) (le_of_lt h₀.2))]
      _ = (x + y) ^ 2 := by rw [h₂]
  nlinarith [hsq]
example (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ≤ x) (h₂ : Real.sqrt (x * y) * (x - y) = x + y) : ((x * y - 1) * (x + y) ^ 2 = 4 * (x * y) ^ 2) := @DtrLemma12 x y h₀ h₁ h₂
#print axioms DtrLemma12
end G1_M076_prefix_1_2_lemma
namespace G1_M076_prefix_2_1_lemma
theorem DtrLemma21 (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ≤ x) (h₂ : Real.sqrt (x * y) * (x - y) = x + y) : (x + y) ^ 2 * (x * y - 1) = 4 * (x * y) ^ 2 := by
  have hs : 0 < x + y := add_pos h₀.1 h₀.2
  have hd : (x - y) ^ 2 = (x + y) ^ 2 - 4 * (x * y) := by ring
  have hsq : (x * y) * (x - y) ^ 2 = (x + y) ^ 2 := by
    calc
      (x * y) * (x - y) ^ 2 = (Real.sqrt (x * y) * (x - y)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt (mul_pos h₀.1 h₀.2))]
      _ = (x + y) ^ 2 := congrArg (fun z : ℝ => z ^ 2) h₂
  have hsq' : (x * y) * ((x + y) ^ 2 - 4 * (x * y)) = (x + y) ^ 2 := by
    calc
      (x * y) * ((x + y) ^ 2 - 4 * (x * y)) = (x * y) * (x - y) ^ 2 := by rw [hd]
      _ = (x + y) ^ 2 := hsq
  nlinarith [hsq']
example (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ≤ x) (h₂ : Real.sqrt (x * y) * (x - y) = x + y) : ((x + y) ^ 2 * (x * y - 1) = 4 * (x * y) ^ 2) := @DtrLemma21 x y h₀ h₁ h₂
#print axioms DtrLemma21
end G1_M076_prefix_2_1_lemma
namespace G1_M076_prefix_2_2_lemma
theorem DtrLemma22 (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ≤ x) (h₂ : Real.sqrt (x * y) * (x - y) = x + y) : 1 < x * y := by
  have hp : 0 < x * y := mul_pos h₀.1 h₀.2
  have hsq : x * y * (x - y) ^ 2 = (x + y) ^ 2 := by
    calc
      x * y * (x - y) ^ 2 = (Real.sqrt (x * y)) ^ 2 * (x - y) ^ 2 := by
        rw [Real.sq_sqrt (le_of_lt hp)]
      _ = (Real.sqrt (x * y) * (x - y)) ^ 2 := by ring
      _ = (x + y) ^ 2 := by rw [h₂]
  have hxy : (x - y) ^ 2 = (x + y) ^ 2 - 4 * (x * y) := by ring
  have hid : (x * y - 1) * (x + y) ^ 2 = 4 * (x * y) ^ 2 := by
    nlinarith [hsq, hxy]
  by_contra hn
  have hle : x * y ≤ 1 := le_of_not_gt hn
  have hnon : (x * y - 1) * (x + y) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sq_nonneg _)
  nlinarith
example (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ≤ x) (h₂ : Real.sqrt (x * y) * (x - y) = x + y) : (1 < x * y) := @DtrLemma22 x y h₀ h₁ h₂
#print axioms DtrLemma22
end G1_M076_prefix_2_2_lemma
namespace G1_M076_prefix_2_2_full
theorem DtrLemma22 (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ≤ x) (h₂ : Real.sqrt (x * y) * (x - y) = x + y) : 1 < x * y := by
  have hp : 0 < x * y := mul_pos h₀.1 h₀.2
  have hsq : x * y * (x - y) ^ 2 = (x + y) ^ 2 := by
    calc
      x * y * (x - y) ^ 2 = (Real.sqrt (x * y)) ^ 2 * (x - y) ^ 2 := by
        rw [Real.sq_sqrt (le_of_lt hp)]
      _ = (Real.sqrt (x * y) * (x - y)) ^ 2 := by ring
      _ = (x + y) ^ 2 := by rw [h₂]
  have hxy : (x - y) ^ 2 = (x + y) ^ 2 - 4 * (x * y) := by ring
  have hid : (x * y - 1) * (x + y) ^ 2 = 4 * (x * y) ^ 2 := by
    nlinarith [hsq, hxy]
  by_contra hn
  have hle : x * y ≤ 1 := le_of_not_gt hn
  have hnon : (x * y - 1) * (x + y) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sq_nonneg _)
  nlinarith
theorem DtrLemma12 (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ≤ x) (h₂ : Real.sqrt (x * y) * (x - y) = x + y) : (x * y - 1) * (x + y) ^ 2 = 4 * (x * y) ^ 2 := by
  have hsq : x * y * (x - y) ^ 2 = (x + y) ^ 2 := by
    calc
      x * y * (x - y) ^ 2 = (Real.sqrt (x * y) * (x - y)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt h₀.1) (le_of_lt h₀.2))]
      _ = (x + y) ^ 2 := by rw [h₂]
  nlinarith [hsq]
theorem DtrGoal (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ≤ x) (h₂ : Real.sqrt (x * y) * (x - y) = x + y) : x + y ≥ 4 := by
  have hp : 1 < x * y := (@DtrLemma22 x y h₀ h₁ h₂)
  have hs : 0 < x + y := add_pos h₀.1 h₀.2
  by_contra hn
  have hs4 : x + y < 4 := lt_of_not_ge hn
  have hs2 : (x + y) ^ 2 < 16 := by nlinarith
  have hm := mul_lt_mul_of_pos_left hs2 (sub_pos.mpr hp)
  nlinarith [(@DtrLemma12 x y h₀ h₁ h₂), sq_nonneg (x * y - 2)]
example (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ≤ x) (h₂ : Real.sqrt (x * y) * (x - y) = x + y) : (x + y ≥ 4) := @DtrGoal x y h₀ h₁ h₂
#print axioms DtrGoal
end G1_M076_prefix_2_2_full
namespace G1_M076_prefix_2_3_lemma
theorem DtrLemma23 (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ≤ x) (h₂ : Real.sqrt (x * y) * (x - y) = x + y) : 1 < Real.sqrt (x * y) := by
  have hp : 0 < x * y := mul_pos h₀.1 h₀.2
  have ha : 0 < Real.sqrt (x * y) := Real.sqrt_pos.2 hp
  have hd : 0 ≤ x - y := sub_nonneg.2 h₁
  have hs : 0 < x + y := add_pos h₀.1 h₀.2
  have hlt : x - y < x + y := by linarith
  by_contra hn
  have hle : Real.sqrt (x * y) ≤ 1 := le_of_not_gt hn
  have hm := mul_le_mul_of_nonneg_right hle hd
  linarith
example (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ≤ x) (h₂ : Real.sqrt (x * y) * (x - y) = x + y) : (1 < Real.sqrt (x * y)) := @DtrLemma23 x y h₀ h₁ h₂
#print axioms DtrLemma23
end G1_M076_prefix_2_3_lemma
namespace G1_M076_prefix_3_1_lemma
theorem DtrLemma31 (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ≤ x) (h₂ : Real.sqrt (x * y) * (x - y) = x + y) : (x + y) ^ 2 * (x * y - 1) = 4 * (x * y) ^ 2 := by
  have hs : 0 < x + y := add_pos h₀.1 h₀.2
  have hd : (x - y) ^ 2 = (x + y) ^ 2 - 4 * (x * y) := by ring
  have hsq : (x * y) * (x - y) ^ 2 = (x + y) ^ 2 := by
    calc
      (x * y) * (x - y) ^ 2 = (Real.sqrt (x * y) * (x - y)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt (mul_pos h₀.1 h₀.2))]
      _ = (x + y) ^ 2 := congrArg (fun z : ℝ => z ^ 2) h₂
  have hsq' : (x * y) * ((x + y) ^ 2 - 4 * (x * y)) = (x + y) ^ 2 := by
    calc
      (x * y) * ((x + y) ^ 2 - 4 * (x * y)) = (x * y) * (x - y) ^ 2 := by rw [hd]
      _ = (x + y) ^ 2 := hsq
  nlinarith [hsq']
example (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ≤ x) (h₂ : Real.sqrt (x * y) * (x - y) = x + y) : ((x + y) ^ 2 * (x * y - 1) = 4 * (x * y) ^ 2) := @DtrLemma31 x y h₀ h₁ h₂
#print axioms DtrLemma31
end G1_M076_prefix_3_1_lemma
namespace G1_M076_prefix_3_1_full
theorem DtrGoal (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ≤ x) (h₂ : Real.sqrt (x * y) * (x - y) = x + y) : x + y ≥ 4 := by
  have hs : 0 < x + y := add_pos h₀.1 h₀.2
  have hd : (x - y) ^ 2 = (x + y) ^ 2 - 4 * (x * y) := by ring
  have hsq : (x * y) * (x - y) ^ 2 = (x + y) ^ 2 := by
    calc
      (x * y) * (x - y) ^ 2 = (Real.sqrt (x * y) * (x - y)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt (mul_pos h₀.1 h₀.2))]
      _ = (x + y) ^ 2 := congrArg (fun z : ℝ => z ^ 2) h₂
  have hsq' : (x * y) * ((x + y) ^ 2 - 4 * (x * y)) = (x + y) ^ 2 := by
    calc
      (x * y) * ((x + y) ^ 2 - 4 * (x * y)) = (x * y) * (x - y) ^ 2 := by rw [hd]
      _ = (x + y) ^ 2 := hsq
  have hkey : (x + y) ^ 2 * (x * y - 1) = 4 * (x * y) ^ 2 := by nlinarith [hsq']
  have hp : 1 < x * y := by
    have hpos := mul_pos h₀.1 h₀.2
    nlinarith [sq_pos_of_pos hpos]
  by_contra h
  have hs4 : (x + y) ^ 2 < 16 := by nlinarith
  have hmul : 4 * (x * y) ^ 2 ≤ 16 * (x * y - 1) := by
    calc
      4 * (x * y) ^ 2 = (x + y) ^ 2 * (x * y - 1) := hkey.symm
      _ ≤ 16 * (x * y - 1) :=
        mul_le_mul_of_nonneg_right (le_of_lt hs4) (by linarith)
  nlinarith [sq_nonneg (x * y - 2)]
example (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ≤ x) (h₂ : Real.sqrt (x * y) * (x - y) = x + y) : (x + y ≥ 4) := @DtrGoal x y h₀ h₁ h₂
#print axioms DtrGoal
end G1_M076_prefix_3_1_full
namespace G1_M076_prefix_3_2_lemma
theorem DtrLemma12 (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ≤ x) (h₂ : Real.sqrt (x * y) * (x - y) = x + y) : (x * y - 1) * (x + y) ^ 2 = 4 * (x * y) ^ 2 := by
  have hsq : x * y * (x - y) ^ 2 = (x + y) ^ 2 := by
    calc
      x * y * (x - y) ^ 2 = (Real.sqrt (x * y) * (x - y)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt h₀.1) (le_of_lt h₀.2))]
      _ = (x + y) ^ 2 := by rw [h₂]
  nlinarith [hsq]
theorem DtrLemma32 (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ≤ x) (h₂ : Real.sqrt (x * y) * (x - y) = x + y) : (x * y - 1) * (x + y) ^ 2 = 4 * (x * y) ^ 2 := by
  exact (@DtrLemma12 x y h₀ h₁ h₂)
example (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ≤ x) (h₂ : Real.sqrt (x * y) * (x - y) = x + y) : ((x * y - 1) * (x + y) ^ 2 = 4 * (x * y) ^ 2) := @DtrLemma32 x y h₀ h₁ h₂
#print axioms DtrLemma32
end G1_M076_prefix_3_2_lemma
namespace G1_M076_prefix_3_2_full
theorem DtrLemma22 (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ≤ x) (h₂ : Real.sqrt (x * y) * (x - y) = x + y) : 1 < x * y := by
  have hp : 0 < x * y := mul_pos h₀.1 h₀.2
  have hsq : x * y * (x - y) ^ 2 = (x + y) ^ 2 := by
    calc
      x * y * (x - y) ^ 2 = (Real.sqrt (x * y)) ^ 2 * (x - y) ^ 2 := by
        rw [Real.sq_sqrt (le_of_lt hp)]
      _ = (Real.sqrt (x * y) * (x - y)) ^ 2 := by ring
      _ = (x + y) ^ 2 := by rw [h₂]
  have hxy : (x - y) ^ 2 = (x + y) ^ 2 - 4 * (x * y) := by ring
  have hid : (x * y - 1) * (x + y) ^ 2 = 4 * (x * y) ^ 2 := by
    nlinarith [hsq, hxy]
  by_contra hn
  have hle : x * y ≤ 1 := le_of_not_gt hn
  have hnon : (x * y - 1) * (x + y) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sq_nonneg _)
  nlinarith
theorem DtrLemma12 (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ≤ x) (h₂ : Real.sqrt (x * y) * (x - y) = x + y) : (x * y - 1) * (x + y) ^ 2 = 4 * (x * y) ^ 2 := by
  have hsq : x * y * (x - y) ^ 2 = (x + y) ^ 2 := by
    calc
      x * y * (x - y) ^ 2 = (Real.sqrt (x * y) * (x - y)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt h₀.1) (le_of_lt h₀.2))]
      _ = (x + y) ^ 2 := by rw [h₂]
  nlinarith [hsq]
theorem DtrGoal (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ≤ x) (h₂ : Real.sqrt (x * y) * (x - y) = x + y) : x + y ≥ 4 := by
  have hp : 1 < x * y := (@DtrLemma22 x y h₀ h₁ h₂)
  have hs : 0 < x + y := add_pos h₀.1 h₀.2
  by_contra hn
  have hs4 : x + y < 4 := lt_of_not_ge hn
  have hs2 : (x + y) ^ 2 < 16 := by nlinarith
  have hm := mul_lt_mul_of_pos_left hs2 (sub_pos.mpr hp)
  nlinarith [(@DtrLemma12 x y h₀ h₁ h₂), sq_nonneg (x * y - 2)]
example (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ≤ x) (h₂ : Real.sqrt (x * y) * (x - y) = x + y) : (x + y ≥ 4) := @DtrGoal x y h₀ h₁ h₂
#print axioms DtrGoal
end G1_M076_prefix_3_2_full
namespace G1_M076_prefix_3_4_lemma
theorem DtrLemma34 (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ≤ x) (h₂ : Real.sqrt (x * y) * (x - y) = x + y) : 1 < (Real.sqrt (x * y)) ^ 2 := by
  let a := Real.sqrt (x * y)
  let d := x - y
  let s := x + y
  have ha : 0 < a := Real.sqrt_pos.mpr (mul_pos h₀.1 h₀.2)
  have ha2 : a ^ 2 = x * y := Real.sq_sqrt (le_of_lt (mul_pos h₀.1 h₀.2))
  have heq : a * d = s := h₂
  have hsid : s ^ 2 = d ^ 2 + 4 * a ^ 2 := by
    dsimp [s, d]
    nlinarith [ha2]
  have hd : d ^ 2 * (a ^ 2 - 1) = 4 * a ^ 2 := by
    rw [← heq] at hsid
    nlinarith [hsid]
  by_contra! h
  have hn : d ^ 2 * (a ^ 2 - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) (by linarith)
  nlinarith [sq_pos_of_pos ha]
example (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ≤ x) (h₂ : Real.sqrt (x * y) * (x - y) = x + y) : (1 < (Real.sqrt (x * y)) ^ 2) := @DtrLemma34 x y h₀ h₁ h₂
#print axioms DtrLemma34
end G1_M076_prefix_3_4_lemma
namespace G1_M216_prefix_1_2_lemma
theorem DtrLemma12 (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : ∀ k : ℕ, 2 ^ (k + 1) ≥ k + 2 := by
  intro k
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [pow_succ]
      omega
example (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : (∀ k : ℕ, 2 ^ (k + 1) ≥ k + 2) := @DtrLemma12 n u h₀ h₁
#print axioms DtrLemma12
end G1_M216_prefix_1_2_lemma
namespace G1_M216_prefix_1_4_lemma
theorem DtrLemma14 (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : ∀ k : ℕ, k + 2 ≤ 2 ^ (k + 1) := by
  intro k
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    nlinarith
example (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : (∀ k : ℕ, k + 2 ≤ 2 ^ (k + 1)) := @DtrLemma14 n u h₀ h₁
#print axioms DtrLemma14
end G1_M216_prefix_1_4_lemma
namespace G1_M216_prefix_1_4_full
theorem DtrLemma14 (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : ∀ k : ℕ, k + 2 ≤ 2 ^ (k + 1) := by
  intro k
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    nlinarith
theorem DtrGoal (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : u n = 2 ^ (n + 1) - (n + 2) := by
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    rw [h₁, ih, pow_succ]
    have h : n + 2 ≤ 2 ^ (n + 1) := (@DtrLemma14 n u h₀ h₁) n
    omega
example (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : (u n = 2 ^ (n + 1) - (n + 2)) := @DtrGoal n u h₀ h₁
#print axioms DtrGoal
end G1_M216_prefix_1_4_full
namespace G1_M216_prefix_2_1_lemma
theorem DtrLemma21 (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : ∀ n, u n + (n + 2) = 2 ^ (n + 1) := by
  intro n
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    rw [h₁]
    have h := congrArg (fun x : ℕ => 2 * x) ih
    simp only [Nat.mul_add] at h
    rw [pow_succ]
    omega
example (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : (∀ n, u n + (n + 2) = 2 ^ (n + 1)) := @DtrLemma21 n u h₀ h₁
#print axioms DtrLemma21
end G1_M216_prefix_2_1_lemma
namespace G1_M216_prefix_2_2_lemma
theorem DtrLemma22 (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : ∀ k : ℕ, 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by
  intro k
  rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
  omega
example (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : (∀ k : ℕ, 2 ^ (k + 2) = 2 * 2 ^ (k + 1)) := @DtrLemma22 n u h₀ h₁
#print axioms DtrLemma22
end G1_M216_prefix_2_2_lemma
namespace G1_M216_prefix_2_3_lemma
theorem DtrLemma23 (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : n + 2 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    omega
example (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : (n + 2 ≤ 2 ^ (n + 1)) := @DtrLemma23 n u h₀ h₁
#print axioms DtrLemma23
end G1_M216_prefix_2_3_lemma
namespace G1_M216_prefix_2_4_lemma
theorem DtrLemma24 (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : ∀ k : ℕ, k + 2 ≤ 2 ^ (k + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega
example (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : (∀ k : ℕ, k + 2 ≤ 2 ^ (k + 1)) := @DtrLemma24 n u h₀ h₁
#print axioms DtrLemma24
end G1_M216_prefix_2_4_lemma
namespace G1_M216_prefix_2_4_full
theorem DtrLemma24 (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : ∀ k : ℕ, k + 2 ≤ 2 ^ (k + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega
theorem DtrGoal (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : u n = 2 ^ (n + 1) - (n + 2) := by
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    rw [h₁, ih, pow_succ]
    have h : n + 2 ≤ 2 ^ (n + 1) := (@DtrLemma24 n u h₀ h₁) n
    omega
example (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : (u n = 2 ^ (n + 1) - (n + 2)) := @DtrGoal n u h₀ h₁
#print axioms DtrGoal
end G1_M216_prefix_2_4_full
namespace G1_M216_prefix_3_1_lemma
theorem DtrLemma21 (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : ∀ n, u n + (n + 2) = 2 ^ (n + 1) := by
  intro n
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    rw [h₁]
    have h := congrArg (fun x : ℕ => 2 * x) ih
    simp only [Nat.mul_add] at h
    rw [pow_succ]
    omega
theorem DtrLemma31 (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : u n + (n + 2) = 2 ^ (n + 1) := by
  exact (@DtrLemma21 n u h₀ h₁) n
example (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : (u n + (n + 2) = 2 ^ (n + 1)) := @DtrLemma31 n u h₀ h₁
#print axioms DtrLemma31
end G1_M216_prefix_3_1_lemma
namespace G1_M216_prefix_3_1_full
theorem DtrLemma21 (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : ∀ n, u n + (n + 2) = 2 ^ (n + 1) := by
  intro n
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    rw [h₁]
    have h := congrArg (fun x : ℕ => 2 * x) ih
    simp only [Nat.mul_add] at h
    rw [pow_succ]
    omega
theorem DtrGoal (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : u n = 2 ^ (n + 1) - (n + 2) := by
  have hn := (@DtrLemma21 n u h₀ h₁) n
  omega
example (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : (u n = 2 ^ (n + 1) - (n + 2)) := @DtrGoal n u h₀ h₁
#print axioms DtrGoal
end G1_M216_prefix_3_1_full
namespace G1_M216_prefix_3_2_lemma
theorem DtrLemma32 (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : ∀ k : ℕ, 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by
  intro k
  rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
  omega
example (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : (∀ k : ℕ, 2 ^ (k + 2) = 2 * 2 ^ (k + 1)) := @DtrLemma32 n u h₀ h₁
#print axioms DtrLemma32
end G1_M216_prefix_3_2_lemma
namespace G1_M216_prefix_3_2_full
theorem DtrLemma12 (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : ∀ k : ℕ, 2 ^ (k + 1) ≥ k + 2 := by
  intro k
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [pow_succ]
      omega
theorem DtrLemma22 (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : ∀ k : ℕ, 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by
  intro k
  rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
  omega
theorem DtrGoal (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : u n = 2 ^ (n + 1) - (n + 2) := by
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
      rw [h₁, ih]
      have h : 2 ^ (n + 1) ≥ n + 2 := (@DtrLemma12 n u h₀ h₁) n
      have hp : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := (@DtrLemma22 n u h₀ h₁) n
      rw [hp]
      omega
example (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : (u n = 2 ^ (n + 1) - (n + 2)) := @DtrGoal n u h₀ h₁
#print axioms DtrGoal
end G1_M216_prefix_3_2_full
namespace G1_M216_prefix_3_4_lemma
theorem DtrLemma34 (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : ∀ k : ℕ, k + 2 ≤ 2 ^ (k + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega
example (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : (∀ k : ℕ, k + 2 ≤ 2 ^ (k + 1)) := @DtrLemma34 n u h₀ h₁
#print axioms DtrLemma34
end G1_M216_prefix_3_4_lemma
namespace G1_M216_prefix_3_4_full
theorem DtrLemma34 (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : ∀ k : ℕ, k + 2 ≤ 2 ^ (k + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega
theorem DtrGoal (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : u n = 2 ^ (n + 1) - (n + 2) := by
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    rw [h₁, ih, pow_succ]
    have h : n + 2 ≤ 2 ^ (n + 1) := (@DtrLemma34 n u h₀ h₁) n
    omega
example (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : (u n = 2 ^ (n + 1) - (n + 2)) := @DtrGoal n u h₀ h₁
#print axioms DtrGoal
end G1_M216_prefix_3_4_full
namespace G1_M228_prefix_1_2_lemma
theorem DtrLemma12 (m n : ℕ) (k : ℝ) (f : ℝ → ℝ) (h₀ : Nat.Prime m) (h₁ : Nat.Prime n) (h₂ : ∀ x, f x = x ^ 2 - 12 * x + k) (h₃ : f m = 0) (h₄ : f n = 0) (h₅ : m ≠ n) : (m : ℝ) + (n : ℝ) = 12 := by
  have h₃' : (m : ℝ) ^ 2 - 12 * (m : ℝ) + k = 0 := by simpa [h₂] using h₃
  have h₄' : (n : ℝ) ^ 2 - 12 * (n : ℝ) + k = 0 := by simpa [h₂] using h₄
  have hmn : (m : ℝ) ≠ (n : ℝ) := by exact_mod_cast h₅
  have hp : ((m : ℝ) - (n : ℝ)) * ((m : ℝ) + (n : ℝ) - 12) = 0 := by
    nlinarith [h₃', h₄']
  rcases mul_eq_zero.mp hp with h | h
  · exact (hmn (sub_eq_zero.mp h)).elim
  · linarith
example (m n : ℕ) (k : ℝ) (f : ℝ → ℝ) (h₀ : Nat.Prime m) (h₁ : Nat.Prime n) (h₂ : ∀ x, f x = x ^ 2 - 12 * x + k) (h₃ : f m = 0) (h₄ : f n = 0) (h₅ : m ≠ n) : ((m : ℝ) + (n : ℝ) = 12) := @DtrLemma12 m n k f h₀ h₁ h₂ h₃ h₄ h₅
#print axioms DtrLemma12
end G1_M228_prefix_1_2_lemma
namespace G1_M228_prefix_1_3_lemma
theorem DtrLemma13 (m n : ℕ) (k : ℝ) (f : ℝ → ℝ) (h₀ : Nat.Prime m) (h₁ : Nat.Prime n) (h₂ : ∀ x, f x = x ^ 2 - 12 * x + k) (h₃ : f m = 0) (h₄ : f n = 0) (h₅ : m ≠ n) : m + n = 12 := by
  have hm : 0 < m := h₀.pos
  have hn : 0 < n := h₁.pos
  rw [h₂] at h₃ h₄
  have hd : (m : ℝ) ^ 2 - (n : ℝ) ^ 2 - 12 * ((m : ℝ) - (n : ℝ)) = 0 := by
    nlinarith
  have hfac : ((m : ℝ) - (n : ℝ)) * ((m : ℝ) + (n : ℝ) - 12) = 0 := by
    nlinarith [hd]
  have hne : (m : ℝ) - (n : ℝ) ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast h₅)
  have hs : (m : ℝ) + (n : ℝ) = 12 := by
    have hz := (mul_eq_zero.mp hfac).resolve_left hne
    linarith
  exact_mod_cast hs
example (m n : ℕ) (k : ℝ) (f : ℝ → ℝ) (h₀ : Nat.Prime m) (h₁ : Nat.Prime n) (h₂ : ∀ x, f x = x ^ 2 - 12 * x + k) (h₃ : f m = 0) (h₄ : f n = 0) (h₅ : m ≠ n) : (m + n = 12) := @DtrLemma13 m n k f h₀ h₁ h₂ h₃ h₄ h₅
#print axioms DtrLemma13
end G1_M228_prefix_1_3_lemma
namespace G1_M228_prefix_1_4_lemma
theorem DtrLemma14 (m n : ℕ) (k : ℝ) (f : ℝ → ℝ) (h₀ : Nat.Prime m) (h₁ : Nat.Prime n) (h₂ : ∀ x, f x = x ^ 2 - 12 * x + k) (h₃ : f m = 0) (h₄ : f n = 0) (h₅ : m ≠ n) : m + n = 12 := by
  have hm : m ^ 2 - 12 * m + k = 0 := by
    rw [h₂ m] at h₃
    exact h₃
  have hn : n ^ 2 - 12 * n + k = 0 := by
    rw [h₂ n] at h₄
    exact h₄
  have hfactor : ((m : ℝ) - n) * ((m : ℝ) + n - 12) = 0 := by
    nlinarith [hm, hn]
  rcases mul_eq_zero.mp hfactor with h | h
  · exfalso
    apply h₅
    exact_mod_cast sub_eq_zero.mp h
  · exact_mod_cast (show (m : ℝ) + n = 12 by linarith)
example (m n : ℕ) (k : ℝ) (f : ℝ → ℝ) (h₀ : Nat.Prime m) (h₁ : Nat.Prime n) (h₂ : ∀ x, f x = x ^ 2 - 12 * x + k) (h₃ : f m = 0) (h₄ : f n = 0) (h₅ : m ≠ n) : (m + n = 12) := @DtrLemma14 m n k f h₀ h₁ h₂ h₃ h₄ h₅
#print axioms DtrLemma14
end G1_M228_prefix_1_4_lemma
namespace G1_M228_prefix_2_1_lemma
theorem DtrLemma21 (m n : ℕ) (k : ℝ) (f : ℝ → ℝ) (h₀ : Nat.Prime m) (h₁ : Nat.Prime n) (h₂ : ∀ x, f x = x ^ 2 - 12 * x + k) (h₃ : f m = 0) (h₄ : f n = 0) (h₅ : m ≠ n) : ((m : ℝ) - (n : ℝ)) * ((m : ℝ) + (n : ℝ) - 12) = 0 := by
  have hm : (m : ℝ) ^ 2 - 12 * (m : ℝ) + k = 0 := by
    have h := h₃
    rw [h₂] at h
    exact h
  have hn : (n : ℝ) ^ 2 - 12 * (n : ℝ) + k = 0 := by
    have h := h₄
    rw [h₂] at h
    exact h
  nlinarith
example (m n : ℕ) (k : ℝ) (f : ℝ → ℝ) (h₀ : Nat.Prime m) (h₁ : Nat.Prime n) (h₂ : ∀ x, f x = x ^ 2 - 12 * x + k) (h₃ : f m = 0) (h₄ : f n = 0) (h₅ : m ≠ n) : (((m : ℝ) - (n : ℝ)) * ((m : ℝ) + (n : ℝ) - 12) = 0) := @DtrLemma21 m n k f h₀ h₁ h₂ h₃ h₄ h₅
#print axioms DtrLemma21
end G1_M228_prefix_2_1_lemma
namespace G1_M228_prefix_2_2_full
theorem DtrGoal (m n : ℕ) (k : ℝ) (f : ℝ → ℝ) (h₀ : Nat.Prime m) (h₁ : Nat.Prime n) (h₂ : ∀ x, f x = x ^ 2 - 12 * x + k) (h₃ : f m = 0) (h₄ : f n = 0) (h₅ : m ≠ n) : k = (35) := by
  have h₃' : (m : ℝ) ^ 2 - 12 * (m : ℝ) + k = 0 := by simpa [h₂] using h₃
  have h₄' : (n : ℝ) ^ 2 - 12 * (n : ℝ) + k = 0 := by simpa [h₂] using h₄
  have hmn : (m : ℝ) ≠ (n : ℝ) := by exact_mod_cast h₅
  have hp : ((m : ℝ) - (n : ℝ)) * ((m : ℝ) + (n : ℝ) - 12) = 0 := by
    nlinarith [h₃', h₄']
  have hs : (m : ℝ) + (n : ℝ) = 12 := by
    rcases mul_eq_zero.mp hp with h | h
    · exact (hmn (sub_eq_zero.mp h)).elim
    · linarith
  have hsNat : m + n = 12 := by exact_mod_cast hs
  have hm : m ≤ 12 := by omega
  have hn : n ≤ 12 := by omega
  interval_cases m <;> interval_cases n <;> norm_num [Nat.Prime] at * <;> linarith
example (m n : ℕ) (k : ℝ) (f : ℝ → ℝ) (h₀ : Nat.Prime m) (h₁ : Nat.Prime n) (h₂ : ∀ x, f x = x ^ 2 - 12 * x + k) (h₃ : f m = 0) (h₄ : f n = 0) (h₅ : m ≠ n) : (k = (35)) := @DtrGoal m n k f h₀ h₁ h₂ h₃ h₄ h₅
#print axioms DtrGoal
end G1_M228_prefix_2_2_full
namespace G1_M228_prefix_2_3_lemma
theorem DtrLemma23 (m n : ℕ) (k : ℝ) (f : ℝ → ℝ) (h₀ : Nat.Prime m) (h₁ : Nat.Prime n) (h₂ : ∀ x, f x = x ^ 2 - 12 * x + k) (h₃ : f m = 0) (h₄ : f n = 0) (h₅ : m ≠ n) : m + n = 12 := by
  have hm : 0 < m := h₀.pos
  have hn : 0 < n := h₁.pos
  rw [h₂] at h₃ h₄
  have hd : (m : ℝ) ^ 2 - (n : ℝ) ^ 2 - 12 * ((m : ℝ) - (n : ℝ)) = 0 := by
    nlinarith
  have hfac : ((m : ℝ) - (n : ℝ)) * ((m : ℝ) + (n : ℝ) - 12) = 0 := by
    nlinarith [hd]
  have hne : (m : ℝ) - (n : ℝ) ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast h₅)
  have hs : (m : ℝ) + (n : ℝ) = 12 := by
    have hz := (mul_eq_zero.mp hfac).resolve_left hne
    linarith
  exact_mod_cast hs
example (m n : ℕ) (k : ℝ) (f : ℝ → ℝ) (h₀ : Nat.Prime m) (h₁ : Nat.Prime n) (h₂ : ∀ x, f x = x ^ 2 - 12 * x + k) (h₃ : f m = 0) (h₄ : f n = 0) (h₅ : m ≠ n) : (m + n = 12) := @DtrLemma23 m n k f h₀ h₁ h₂ h₃ h₄ h₅
#print axioms DtrLemma23
end G1_M228_prefix_2_3_lemma
namespace G1_M228_prefix_3_1_lemma
theorem DtrLemma31 (m n : ℕ) (k : ℝ) (f : ℝ → ℝ) (h₀ : Nat.Prime m) (h₁ : Nat.Prime n) (h₂ : ∀ x, f x = x ^ 2 - 12 * x + k) (h₃ : f m = 0) (h₄ : f n = 0) (h₅ : m ≠ n) : ((m : ℝ) - (n : ℝ)) * ((m : ℝ) + (n : ℝ) - 12) = 0 := by
  have hm : (m : ℝ) ^ 2 - 12 * (m : ℝ) + k = 0 := by
    have h := h₃
    rw [h₂] at h
    exact h
  have hn : (n : ℝ) ^ 2 - 12 * (n : ℝ) + k = 0 := by
    have h := h₄
    rw [h₂] at h
    exact h
  nlinarith
example (m n : ℕ) (k : ℝ) (f : ℝ → ℝ) (h₀ : Nat.Prime m) (h₁ : Nat.Prime n) (h₂ : ∀ x, f x = x ^ 2 - 12 * x + k) (h₃ : f m = 0) (h₄ : f n = 0) (h₅ : m ≠ n) : (((m : ℝ) - (n : ℝ)) * ((m : ℝ) + (n : ℝ) - 12) = 0) := @DtrLemma31 m n k f h₀ h₁ h₂ h₃ h₄ h₅
#print axioms DtrLemma31
end G1_M228_prefix_3_1_lemma
namespace G1_M228_prefix_3_2_lemma
theorem DtrLemma32 (m n : ℕ) (k : ℝ) (f : ℝ → ℝ) (h₀ : Nat.Prime m) (h₁ : Nat.Prime n) (h₂ : ∀ x, f x = x ^ 2 - 12 * x + k) (h₃ : f m = 0) (h₄ : f n = 0) (h₅ : m ≠ n) : (m : ℝ) + (n : ℝ) = 12 := by
  have h₃' : (m : ℝ) ^ 2 - 12 * (m : ℝ) + k = 0 := by simpa [h₂] using h₃
  have h₄' : (n : ℝ) ^ 2 - 12 * (n : ℝ) + k = 0 := by simpa [h₂] using h₄
  have hmn : (m : ℝ) ≠ (n : ℝ) := by exact_mod_cast h₅
  have hp : ((m : ℝ) - (n : ℝ)) * ((m : ℝ) + (n : ℝ) - 12) = 0 := by
    nlinarith [h₃', h₄']
  rcases mul_eq_zero.mp hp with h | h
  · exact (hmn (sub_eq_zero.mp h)).elim
  · linarith
example (m n : ℕ) (k : ℝ) (f : ℝ → ℝ) (h₀ : Nat.Prime m) (h₁ : Nat.Prime n) (h₂ : ∀ x, f x = x ^ 2 - 12 * x + k) (h₃ : f m = 0) (h₄ : f n = 0) (h₅ : m ≠ n) : ((m : ℝ) + (n : ℝ) = 12) := @DtrLemma32 m n k f h₀ h₁ h₂ h₃ h₄ h₅
#print axioms DtrLemma32
end G1_M228_prefix_3_2_lemma
namespace G1_M228_prefix_3_2_full
theorem DtrGoal (m n : ℕ) (k : ℝ) (f : ℝ → ℝ) (h₀ : Nat.Prime m) (h₁ : Nat.Prime n) (h₂ : ∀ x, f x = x ^ 2 - 12 * x + k) (h₃ : f m = 0) (h₄ : f n = 0) (h₅ : m ≠ n) : k = (35) := by
  have h₃' : (m : ℝ) ^ 2 - 12 * (m : ℝ) + k = 0 := by simpa [h₂] using h₃
  have h₄' : (n : ℝ) ^ 2 - 12 * (n : ℝ) + k = 0 := by simpa [h₂] using h₄
  have hmn : (m : ℝ) ≠ (n : ℝ) := by exact_mod_cast h₅
  have hp : ((m : ℝ) - (n : ℝ)) * ((m : ℝ) + (n : ℝ) - 12) = 0 := by
    nlinarith [h₃', h₄']
  have hs : (m : ℝ) + (n : ℝ) = 12 := by
    rcases mul_eq_zero.mp hp with h | h
    · exact (hmn (sub_eq_zero.mp h)).elim
    · linarith
  have hsNat : m + n = 12 := by exact_mod_cast hs
  have hm : m ≤ 12 := by omega
  have hn : n ≤ 12 := by omega
  interval_cases m <;> interval_cases n <;> norm_num [Nat.Prime] at * <;> linarith
example (m n : ℕ) (k : ℝ) (f : ℝ → ℝ) (h₀ : Nat.Prime m) (h₁ : Nat.Prime n) (h₂ : ∀ x, f x = x ^ 2 - 12 * x + k) (h₃ : f m = 0) (h₄ : f n = 0) (h₅ : m ≠ n) : (k = (35)) := @DtrGoal m n k f h₀ h₁ h₂ h₃ h₄ h₅
#print axioms DtrGoal
end G1_M228_prefix_3_2_full
namespace G1_F2423_cap_low_4_2_lemma
theorem DtrLemma42 (f : ℤ → ℤ) : ∀ c : ℤ, c ^ 2 = 1 → c = 1 ∨ c = -1 := by
  intro c h
  have h' : (c - 1) * (c + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp h' with h1 | h1
  · left; linarith
  · right; linarith
example (f : ℤ → ℤ) : (∀ c : ℤ, c ^ 2 = 1 → c = 1 ∨ c = -1) := @DtrLemma42 f
#print axioms DtrLemma42
end G1_F2423_cap_low_4_2_lemma
namespace G1_F2423_cap_low_4_3_lemma
theorem DtrLemma43 (f : ℤ → ℤ) : ∀ (f : ℤ → ℤ), (∀ x y, f (-f x - f y) = 1 - x - y) → Function.Injective f := by
  intro f h x y hxy
  have hx := h x 0
  have hy := h y 0
  rw [hxy] at hx
  linarith
example (f : ℤ → ℤ) : (∀ (f : ℤ → ℤ), (∀ x y, f (-f x - f y) = 1 - x - y) → Function.Injective f) := @DtrLemma43 f
#print axioms DtrLemma43
end G1_F2423_cap_low_4_3_lemma
namespace G1_F3647_cap_low_4_1_lemma
theorem DtrLemma41 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * f 0 = f 0 := by
  simpa using h 0 0
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * f 0 = f 0) := @DtrLemma41 f h
#print axioms DtrLemma41
end G1_F3647_cap_low_4_1_lemma
namespace G1_F3647_cap_low_4_2_lemma
theorem DtrLemma42 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * f 0 = f 0 := by
  simpa only [zero_add, mul_zero, add_zero] using h 0 0
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * f 0 = f 0) := @DtrLemma42 f h
#print axioms DtrLemma42
end G1_F3647_cap_low_4_2_lemma
namespace G1_F3647_cap_low_4_3_lemma
theorem DtrLemma43 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : f 0 * (f 0 - 1) = 0 := by
  have h0 := h 0 0
  simp only [zero_add, mul_zero, add_zero] at h0
  nlinarith
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (f 0 * (f 0 - 1) = 0) := @DtrLemma43 f h
#print axioms DtrLemma43
end G1_F3647_cap_low_4_3_lemma
namespace G1_F3746_cap_low_4_1_lemma
theorem DtrLemma41 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma41 x y h₀ h₁
#print axioms DtrLemma41
end G1_F3746_cap_low_4_1_lemma
namespace G1_F3746_cap_low_4_4_lemma
theorem DtrLemma44 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := @DtrLemma44 x y h₀ h₁
#print axioms DtrLemma44
end G1_F3746_cap_low_4_4_lemma
namespace G1_F3746_cap_medium_4_3_lemma
theorem DtrLemma43 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ m : ℤ, ((m ^ 2 : ℤ) : ZMod 11) = (m : ZMod 11) ^ 2 := by
  intro m
  norm_cast
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (∀ m : ℤ, ((m ^ 2 : ℤ) : ZMod 11) = (m : ZMod 11) ^ 2) := @DtrLemma43 x y h₀ h₁
#print axioms DtrLemma43
end G1_F3746_cap_medium_4_3_lemma
