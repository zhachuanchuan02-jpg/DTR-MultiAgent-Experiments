import Mathlib
set_option pp.coercions true
#check fun (k : ℤ) (A : ℝ) => A = k + 1 / 2 + Real.sqrt (k ^ 2 + 1 / 4)
#check fun (n : ℕ) (x : Fin n → ℝ) (a : ℝ) => a = ∑ i : Fin n, x i / n
