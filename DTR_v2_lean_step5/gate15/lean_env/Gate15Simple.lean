import Mathlib
set_option autoImplicit false
set_option Elab.async false
open scoped Real Nat Topology Polynomial BigOperators
namespace Gate15Simple
theorem F0137_L13_simp : ∀ a b : ℕ, a + 1 = b → Nat.Coprime a b := by simp
#print axioms F0137_L13_simp
theorem F0137_L13_norm_num : ∀ a b : ℕ, a + 1 = b → Nat.Coprime a b := by norm_num
#print axioms F0137_L13_norm_num
theorem F0137_L32_simp : ∀ a : ℕ, Nat.Coprime a (a + 1) := by simp
#print axioms F0137_L32_simp
theorem F0137_L32_norm_num : ∀ a : ℕ, Nat.Coprime a (a + 1) := by norm_num
#print axioms F0137_L32_norm_num
theorem F2634_L14_norm_num : Nat.Prime (1 ^ 4 + 4 * 1 ^ 4) := by norm_num
#print axioms F2634_L14_norm_num
theorem M017_L32_simp : ∀ n : ℕ, 1 ≤ 1 + n := by simp
#print axioms M017_L32_simp
theorem M017_L32_omega : ∀ n : ℕ, 1 ≤ 1 + n := by omega
#print axioms M017_L32_omega
theorem M017_L32_norm_num : ∀ n : ℕ, 1 ≤ 1 + n := by norm_num
#print axioms M017_L32_norm_num
theorem M017_L33_linarith : (501 : ℝ) + 1 = 502 := by linarith
#print axioms M017_L33_linarith
theorem M017_L33_ring : (501 : ℝ) + 1 = 502 := by ring
#print axioms M017_L33_ring
theorem M017_L33_norm_num : (501 : ℝ) + 1 = 502 := by norm_num
#print axioms M017_L33_norm_num
theorem M017_L33_nlinarith : (501 : ℝ) + 1 = 502 := by nlinarith
#print axioms M017_L33_nlinarith
end Gate15Simple
