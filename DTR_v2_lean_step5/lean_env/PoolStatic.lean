import Mathlib
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedVariables false
set_option maxHeartbeats 450000
set_option maxRecDepth 2000
open scoped Real Nat Topology Polynomial BigOperators

def PoolProp_M007 (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : Prop := (k = (19 / 4))
#print axioms PoolProp_M007
example (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : True := by
  fail_if_success
    have dtrCheck : (k = (19 / 4)) := by simp
  fail_if_success
    have dtrCheck : (k = (19 / 4)) := by omega
  fail_if_success
    have dtrCheck : (k = (19 / 4)) := by linarith
  fail_if_success
    have dtrCheck : (k = (19 / 4)) := by ring
  fail_if_success
    have dtrCheck : (k = (19 / 4)) := by norm_num
  fail_if_success
    have dtrCheck : (k = (19 / 4)) := by nlinarith
  fail_if_success
    have dtrCheck : (k = (19 / 4)) := by positivity
  fail_if_success
    have dtrCheck : (k = (19 / 4)) := by rfl
  trivial

def PoolProp_F0186 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : Prop := (a^3 + b^3 = 50)
#print axioms PoolProp_F0186
example (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (ha : a = 1 + x / y) (hb : b = 1 + y / x) (h : a^2 + b^2 = 15) : True := by
  fail_if_success
    have dtrCheck : (a^3 + b^3 = 50) := by simp
  fail_if_success
    have dtrCheck : (a^3 + b^3 = 50) := by omega
  fail_if_success
    have dtrCheck : (a^3 + b^3 = 50) := by linarith
  fail_if_success
    have dtrCheck : (a^3 + b^3 = 50) := by ring
  fail_if_success
    have dtrCheck : (a^3 + b^3 = 50) := by norm_num
  fail_if_success
    have dtrCheck : (a^3 + b^3 = 50) := by nlinarith
  fail_if_success
    have dtrCheck : (a^3 + b^3 = 50) := by positivity
  fail_if_success
    have dtrCheck : (a^3 + b^3 = 50) := by rfl
  trivial

def PoolProp_M064 (rows seats : ℕ) (h₀ : rows * seats = 450) (h₁ : (rows + 5) * (seats - 3) = 450) : Prop := (rows = (25))
#print axioms PoolProp_M064
example (rows seats : ℕ) (h₀ : rows * seats = 450) (h₁ : (rows + 5) * (seats - 3) = 450) : True := by
  fail_if_success
    have dtrCheck : (rows = (25)) := by simp
  fail_if_success
    have dtrCheck : (rows = (25)) := by omega
  fail_if_success
    have dtrCheck : (rows = (25)) := by linarith
  fail_if_success
    have dtrCheck : (rows = (25)) := by ring
  fail_if_success
    have dtrCheck : (rows = (25)) := by norm_num
  fail_if_success
    have dtrCheck : (rows = (25)) := by nlinarith
  fail_if_success
    have dtrCheck : (rows = (25)) := by positivity
  fail_if_success
    have dtrCheck : (rows = (25)) := by rfl
  trivial

def PoolProp_F3647 (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : Prop := ((∀ t, f t = -t + 1) ∨ (∀ t, f t = t + 1))
#print axioms PoolProp_F3647
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : True := by
  fail_if_success
    have dtrCheck : ((∀ t, f t = -t + 1) ∨ (∀ t, f t = t + 1)) := by simp
  fail_if_success
    have dtrCheck : ((∀ t, f t = -t + 1) ∨ (∀ t, f t = t + 1)) := by omega
  fail_if_success
    have dtrCheck : ((∀ t, f t = -t + 1) ∨ (∀ t, f t = t + 1)) := by linarith
  fail_if_success
    have dtrCheck : ((∀ t, f t = -t + 1) ∨ (∀ t, f t = t + 1)) := by ring
  fail_if_success
    have dtrCheck : ((∀ t, f t = -t + 1) ∨ (∀ t, f t = t + 1)) := by norm_num
  fail_if_success
    have dtrCheck : ((∀ t, f t = -t + 1) ∨ (∀ t, f t = t + 1)) := by nlinarith
  fail_if_success
    have dtrCheck : ((∀ t, f t = -t + 1) ∨ (∀ t, f t = t + 1)) := by positivity
  fail_if_success
    have dtrCheck : ((∀ t, f t = -t + 1) ∨ (∀ t, f t = t + 1)) := by rfl
  trivial

def PoolProp_M037 (n : ℕ) : Prop := (∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1))
#print axioms PoolProp_M037
example (n : ℕ) : True := by
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1)) := by simp
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1)) := by omega
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1)) := by linarith
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1)) := by ring
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1)) := by norm_num
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1)) := by nlinarith
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1)) := by positivity
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1) * (k + 2)) = n / (n + 1)) := by rfl
  trivial

def PoolProp_F1746 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : Prop := (9 ≤ 1 / a + 2 / b)
#print axioms PoolProp_F1746
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a + 2 * b = 1) : True := by
  fail_if_success
    have dtrCheck : (9 ≤ 1 / a + 2 / b) := by simp
  fail_if_success
    have dtrCheck : (9 ≤ 1 / a + 2 / b) := by omega
  fail_if_success
    have dtrCheck : (9 ≤ 1 / a + 2 / b) := by linarith
  fail_if_success
    have dtrCheck : (9 ≤ 1 / a + 2 / b) := by ring
  fail_if_success
    have dtrCheck : (9 ≤ 1 / a + 2 / b) := by norm_num
  fail_if_success
    have dtrCheck : (9 ≤ 1 / a + 2 / b) := by nlinarith
  fail_if_success
    have dtrCheck : (9 ≤ 1 / a + 2 / b) := by positivity
  fail_if_success
    have dtrCheck : (9 ≤ 1 / a + 2 / b) := by rfl
  trivial

def PoolProp_M076 (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ≤ x) (h₂ : Real.sqrt (x * y) * (x - y) = x + y) : Prop := (x + y ≥ 4)
#print axioms PoolProp_M076
example (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ≤ x) (h₂ : Real.sqrt (x * y) * (x - y) = x + y) : True := by
  fail_if_success
    have dtrCheck : (x + y ≥ 4) := by simp
  fail_if_success
    have dtrCheck : (x + y ≥ 4) := by omega
  fail_if_success
    have dtrCheck : (x + y ≥ 4) := by linarith
  fail_if_success
    have dtrCheck : (x + y ≥ 4) := by ring
  fail_if_success
    have dtrCheck : (x + y ≥ 4) := by norm_num
  fail_if_success
    have dtrCheck : (x + y ≥ 4) := by nlinarith
  fail_if_success
    have dtrCheck : (x + y ≥ 4) := by positivity
  fail_if_success
    have dtrCheck : (x + y ≥ 4) := by rfl
  trivial

def PoolProp_F3103 (a b c : ℝ) : Prop := (a^2 + 2 * b^2 - 2 * b * c = 16 ∧ 2 * a * b - c^2 = 16 ↔ (a = 4 ∧ b = 4 ∧ c = 4) ∨ (a = -4 ∧ b = -4 ∧ c = -4))
#print axioms PoolProp_F3103
example (a b c : ℝ) : True := by
  fail_if_success
    have dtrCheck : (a^2 + 2 * b^2 - 2 * b * c = 16 ∧ 2 * a * b - c^2 = 16 ↔ (a = 4 ∧ b = 4 ∧ c = 4) ∨ (a = -4 ∧ b = -4 ∧ c = -4)) := by simp
  fail_if_success
    have dtrCheck : (a^2 + 2 * b^2 - 2 * b * c = 16 ∧ 2 * a * b - c^2 = 16 ↔ (a = 4 ∧ b = 4 ∧ c = 4) ∨ (a = -4 ∧ b = -4 ∧ c = -4)) := by omega
  fail_if_success
    have dtrCheck : (a^2 + 2 * b^2 - 2 * b * c = 16 ∧ 2 * a * b - c^2 = 16 ↔ (a = 4 ∧ b = 4 ∧ c = 4) ∨ (a = -4 ∧ b = -4 ∧ c = -4)) := by linarith
  fail_if_success
    have dtrCheck : (a^2 + 2 * b^2 - 2 * b * c = 16 ∧ 2 * a * b - c^2 = 16 ↔ (a = 4 ∧ b = 4 ∧ c = 4) ∨ (a = -4 ∧ b = -4 ∧ c = -4)) := by ring
  fail_if_success
    have dtrCheck : (a^2 + 2 * b^2 - 2 * b * c = 16 ∧ 2 * a * b - c^2 = 16 ↔ (a = 4 ∧ b = 4 ∧ c = 4) ∨ (a = -4 ∧ b = -4 ∧ c = -4)) := by norm_num
  fail_if_success
    have dtrCheck : (a^2 + 2 * b^2 - 2 * b * c = 16 ∧ 2 * a * b - c^2 = 16 ↔ (a = 4 ∧ b = 4 ∧ c = 4) ∨ (a = -4 ∧ b = -4 ∧ c = -4)) := by nlinarith
  fail_if_success
    have dtrCheck : (a^2 + 2 * b^2 - 2 * b * c = 16 ∧ 2 * a * b - c^2 = 16 ↔ (a = 4 ∧ b = 4 ∧ c = 4) ∨ (a = -4 ∧ b = -4 ∧ c = -4)) := by positivity
  fail_if_success
    have dtrCheck : (a^2 + 2 * b^2 - 2 * b * c = 16 ∧ 2 * a * b - c^2 = 16 ↔ (a = 4 ∧ b = 4 ∧ c = 4) ∨ (a = -4 ∧ b = -4 ∧ c = -4)) := by rfl
  trivial

def PoolProp_M216 (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : Prop := (u n = 2 ^ (n + 1) - (n + 2))
#print axioms PoolProp_M216
example (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0) (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : True := by
  fail_if_success
    have dtrCheck : (u n = 2 ^ (n + 1) - (n + 2)) := by simp
  fail_if_success
    have dtrCheck : (u n = 2 ^ (n + 1) - (n + 2)) := by omega
  fail_if_success
    have dtrCheck : (u n = 2 ^ (n + 1) - (n + 2)) := by linarith
  fail_if_success
    have dtrCheck : (u n = 2 ^ (n + 1) - (n + 2)) := by ring
  fail_if_success
    have dtrCheck : (u n = 2 ^ (n + 1) - (n + 2)) := by norm_num
  fail_if_success
    have dtrCheck : (u n = 2 ^ (n + 1) - (n + 2)) := by nlinarith
  fail_if_success
    have dtrCheck : (u n = 2 ^ (n + 1) - (n + 2)) := by positivity
  fail_if_success
    have dtrCheck : (u n = 2 ^ (n + 1) - (n + 2)) := by rfl
  trivial

def PoolProp_F3746 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : Prop := (11 ∣ x ∧ 11 ∣ y)
#print axioms PoolProp_F3746
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : True := by
  fail_if_success
    have dtrCheck : (11 ∣ x ∧ 11 ∣ y) := by simp
  fail_if_success
    have dtrCheck : (11 ∣ x ∧ 11 ∣ y) := by omega
  fail_if_success
    have dtrCheck : (11 ∣ x ∧ 11 ∣ y) := by linarith
  fail_if_success
    have dtrCheck : (11 ∣ x ∧ 11 ∣ y) := by ring
  fail_if_success
    have dtrCheck : (11 ∣ x ∧ 11 ∣ y) := by norm_num
  fail_if_success
    have dtrCheck : (11 ∣ x ∧ 11 ∣ y) := by nlinarith
  fail_if_success
    have dtrCheck : (11 ∣ x ∧ 11 ∣ y) := by positivity
  fail_if_success
    have dtrCheck : (11 ∣ x ∧ 11 ∣ y) := by rfl
  trivial

def PoolProp_M002 (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : Prop := (x = (26))
#print axioms PoolProp_M002
example (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : True := by
  fail_if_success
    have dtrCheck : (x = (26)) := by simp
  fail_if_success
    have dtrCheck : (x = (26)) := by omega
  fail_if_success
    have dtrCheck : (x = (26)) := by linarith
  fail_if_success
    have dtrCheck : (x = (26)) := by ring
  fail_if_success
    have dtrCheck : (x = (26)) := by norm_num
  fail_if_success
    have dtrCheck : (x = (26)) := by nlinarith
  fail_if_success
    have dtrCheck : (x = (26)) := by positivity
  fail_if_success
    have dtrCheck : (x = (26)) := by rfl
  trivial

def PoolProp_F4601 (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : Prop := (b * d ≤ q ^ 2)
#print axioms PoolProp_F4601
example (a b c d p q : ℝ) (h₀ : a * b + c * d = 2 * p * q) (h₁ : a * c ≥ p ^ 2) (h₂ : p ^ 2 > 0) : True := by
  fail_if_success
    have dtrCheck : (b * d ≤ q ^ 2) := by simp
  fail_if_success
    have dtrCheck : (b * d ≤ q ^ 2) := by omega
  fail_if_success
    have dtrCheck : (b * d ≤ q ^ 2) := by linarith
  fail_if_success
    have dtrCheck : (b * d ≤ q ^ 2) := by ring
  fail_if_success
    have dtrCheck : (b * d ≤ q ^ 2) := by norm_num
  fail_if_success
    have dtrCheck : (b * d ≤ q ^ 2) := by nlinarith
  fail_if_success
    have dtrCheck : (b * d ≤ q ^ 2) := by positivity
  fail_if_success
    have dtrCheck : (b * d ≤ q ^ 2) := by rfl
  trivial

def PoolProp_M228 (m n : ℕ) (k : ℝ) (f : ℝ → ℝ) (h₀ : Nat.Prime m) (h₁ : Nat.Prime n) (h₂ : ∀ x, f x = x ^ 2 - 12 * x + k) (h₃ : f m = 0) (h₄ : f n = 0) (h₅ : m ≠ n) : Prop := (k = (35))
#print axioms PoolProp_M228
example (m n : ℕ) (k : ℝ) (f : ℝ → ℝ) (h₀ : Nat.Prime m) (h₁ : Nat.Prime n) (h₂ : ∀ x, f x = x ^ 2 - 12 * x + k) (h₃ : f m = 0) (h₄ : f n = 0) (h₅ : m ≠ n) : True := by
  fail_if_success
    have dtrCheck : (k = (35)) := by simp
  fail_if_success
    have dtrCheck : (k = (35)) := by omega
  fail_if_success
    have dtrCheck : (k = (35)) := by linarith
  fail_if_success
    have dtrCheck : (k = (35)) := by ring
  fail_if_success
    have dtrCheck : (k = (35)) := by norm_num
  fail_if_success
    have dtrCheck : (k = (35)) := by nlinarith
  fail_if_success
    have dtrCheck : (k = (35)) := by positivity
  fail_if_success
    have dtrCheck : (k = (35)) := by rfl
  trivial

def PoolProp_F2423 (f : ℤ → ℤ) : Prop := ((∀ x y, f (-f x - f y) = 1 - x - y) ↔ ∀ x, f x = x - 1)
#print axioms PoolProp_F2423
example (f : ℤ → ℤ) : True := by
  fail_if_success
    have dtrCheck : ((∀ x y, f (-f x - f y) = 1 - x - y) ↔ ∀ x, f x = x - 1) := by simp
  fail_if_success
    have dtrCheck : ((∀ x y, f (-f x - f y) = 1 - x - y) ↔ ∀ x, f x = x - 1) := by omega
  fail_if_success
    have dtrCheck : ((∀ x y, f (-f x - f y) = 1 - x - y) ↔ ∀ x, f x = x - 1) := by linarith
  fail_if_success
    have dtrCheck : ((∀ x y, f (-f x - f y) = 1 - x - y) ↔ ∀ x, f x = x - 1) := by ring
  fail_if_success
    have dtrCheck : ((∀ x y, f (-f x - f y) = 1 - x - y) ↔ ∀ x, f x = x - 1) := by norm_num
  fail_if_success
    have dtrCheck : ((∀ x y, f (-f x - f y) = 1 - x - y) ↔ ∀ x, f x = x - 1) := by nlinarith
  fail_if_success
    have dtrCheck : ((∀ x y, f (-f x - f y) = 1 - x - y) ↔ ∀ x, f x = x - 1) := by positivity
  fail_if_success
    have dtrCheck : ((∀ x y, f (-f x - f y) = 1 - x - y) ↔ ∀ x, f x = x - 1) := by rfl
  trivial

def PoolProp_F4577 (a b c : ℝ) : Prop := (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c))
#print axioms PoolProp_F4577
example (a b c : ℝ) : True := by
  fail_if_success
    have dtrCheck : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := by simp
  fail_if_success
    have dtrCheck : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := by omega
  fail_if_success
    have dtrCheck : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := by linarith
  fail_if_success
    have dtrCheck : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := by ring
  fail_if_success
    have dtrCheck : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := by norm_num
  fail_if_success
    have dtrCheck : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := by nlinarith
  fail_if_success
    have dtrCheck : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := by positivity
  fail_if_success
    have dtrCheck : (abs (a + b + c) / (1 + abs (a + b + c)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) + abs c / (1 + abs c)) := by rfl
  trivial

def PoolProp_M151 (n k : ℕ) (h₀ : 0 < n ∧ 0 < k) (h₁ : k ≤ n) : Prop := (Nat.choose n k = Nat.choose (n - 1) k + Nat.choose (n - 1) (k - 1))
#print axioms PoolProp_M151
example (n k : ℕ) (h₀ : 0 < n ∧ 0 < k) (h₁ : k ≤ n) : True := by
  fail_if_success
    have dtrCheck : (Nat.choose n k = Nat.choose (n - 1) k + Nat.choose (n - 1) (k - 1)) := by simp
  fail_if_success
    have dtrCheck : (Nat.choose n k = Nat.choose (n - 1) k + Nat.choose (n - 1) (k - 1)) := by omega
  fail_if_success
    have dtrCheck : (Nat.choose n k = Nat.choose (n - 1) k + Nat.choose (n - 1) (k - 1)) := by linarith
  fail_if_success
    have dtrCheck : (Nat.choose n k = Nat.choose (n - 1) k + Nat.choose (n - 1) (k - 1)) := by ring
  fail_if_success
    have dtrCheck : (Nat.choose n k = Nat.choose (n - 1) k + Nat.choose (n - 1) (k - 1)) := by norm_num
  fail_if_success
    have dtrCheck : (Nat.choose n k = Nat.choose (n - 1) k + Nat.choose (n - 1) (k - 1)) := by nlinarith
  fail_if_success
    have dtrCheck : (Nat.choose n k = Nat.choose (n - 1) k + Nat.choose (n - 1) (k - 1)) := by positivity
  fail_if_success
    have dtrCheck : (Nat.choose n k = Nat.choose (n - 1) k + Nat.choose (n - 1) (k - 1)) := by rfl
  trivial

def PoolProp_M020 (n : ℕ) : Prop := (¬7 ∣ 2 ^ n + 1)
#print axioms PoolProp_M020
example (n : ℕ) : True := by
  fail_if_success
    have dtrCheck : (¬7 ∣ 2 ^ n + 1) := by simp
  fail_if_success
    have dtrCheck : (¬7 ∣ 2 ^ n + 1) := by omega
  fail_if_success
    have dtrCheck : (¬7 ∣ 2 ^ n + 1) := by linarith
  fail_if_success
    have dtrCheck : (¬7 ∣ 2 ^ n + 1) := by ring
  fail_if_success
    have dtrCheck : (¬7 ∣ 2 ^ n + 1) := by norm_num
  fail_if_success
    have dtrCheck : (¬7 ∣ 2 ^ n + 1) := by nlinarith
  fail_if_success
    have dtrCheck : (¬7 ∣ 2 ^ n + 1) := by positivity
  fail_if_success
    have dtrCheck : (¬7 ∣ 2 ^ n + 1) := by rfl
  trivial

def PoolProp_M079 (a b : ℝ) (h₀ : a ≠ 0 ∧ b ≠ 0) (h₁ : ∀ x, x ^ 2 + a * x + b = (x - a) * (x - b)) : Prop := ((a, b) = ((1, -2)))
#print axioms PoolProp_M079
example (a b : ℝ) (h₀ : a ≠ 0 ∧ b ≠ 0) (h₁ : ∀ x, x ^ 2 + a * x + b = (x - a) * (x - b)) : True := by
  fail_if_success
    have dtrCheck : ((a, b) = ((1, -2))) := by simp
  fail_if_success
    have dtrCheck : ((a, b) = ((1, -2))) := by omega
  fail_if_success
    have dtrCheck : ((a, b) = ((1, -2))) := by linarith
  fail_if_success
    have dtrCheck : ((a, b) = ((1, -2))) := by ring
  fail_if_success
    have dtrCheck : ((a, b) = ((1, -2))) := by norm_num
  fail_if_success
    have dtrCheck : ((a, b) = ((1, -2))) := by nlinarith
  fail_if_success
    have dtrCheck : ((a, b) = ((1, -2))) := by positivity
  fail_if_success
    have dtrCheck : ((a, b) = ((1, -2))) := by rfl
  trivial

def PoolProp_F2722 {a b c : ℤ} (h₀ : a + b = c) (h₁ : a^2 + b^3 = c^2) : Prop := ((a, b, c) = (a, 0, a) ∨ (a, b, c) = ((b^2 - b)/2, b, (b^2 + b)/2))
#print axioms PoolProp_F2722
example {a b c : ℤ} (h₀ : a + b = c) (h₁ : a^2 + b^3 = c^2) : True := by
  fail_if_success
    have dtrCheck : ((a, b, c) = (a, 0, a) ∨ (a, b, c) = ((b^2 - b)/2, b, (b^2 + b)/2)) := by simp
  fail_if_success
    have dtrCheck : ((a, b, c) = (a, 0, a) ∨ (a, b, c) = ((b^2 - b)/2, b, (b^2 + b)/2)) := by omega
  fail_if_success
    have dtrCheck : ((a, b, c) = (a, 0, a) ∨ (a, b, c) = ((b^2 - b)/2, b, (b^2 + b)/2)) := by linarith
  fail_if_success
    have dtrCheck : ((a, b, c) = (a, 0, a) ∨ (a, b, c) = ((b^2 - b)/2, b, (b^2 + b)/2)) := by ring
  fail_if_success
    have dtrCheck : ((a, b, c) = (a, 0, a) ∨ (a, b, c) = ((b^2 - b)/2, b, (b^2 + b)/2)) := by norm_num
  fail_if_success
    have dtrCheck : ((a, b, c) = (a, 0, a) ∨ (a, b, c) = ((b^2 - b)/2, b, (b^2 + b)/2)) := by nlinarith
  fail_if_success
    have dtrCheck : ((a, b, c) = (a, 0, a) ∨ (a, b, c) = ((b^2 - b)/2, b, (b^2 + b)/2)) := by positivity
  fail_if_success
    have dtrCheck : ((a, b, c) = (a, 0, a) ∨ (a, b, c) = ((b^2 - b)/2, b, (b^2 + b)/2)) := by rfl
  trivial

def PoolProp_M179 (x : ℝ) (h₀ : (10 : ℝ) ^ x * 100 ^ (2 * x) = 1000 ^ 5) : Prop := (x = (3))
#print axioms PoolProp_M179
example (x : ℝ) (h₀ : (10 : ℝ) ^ x * 100 ^ (2 * x) = 1000 ^ 5) : True := by
  fail_if_success
    have dtrCheck : (x = (3)) := by simp
  fail_if_success
    have dtrCheck : (x = (3)) := by omega
  fail_if_success
    have dtrCheck : (x = (3)) := by linarith
  fail_if_success
    have dtrCheck : (x = (3)) := by ring
  fail_if_success
    have dtrCheck : (x = (3)) := by norm_num
  fail_if_success
    have dtrCheck : (x = (3)) := by nlinarith
  fail_if_success
    have dtrCheck : (x = (3)) := by positivity
  fail_if_success
    have dtrCheck : (x = (3)) := by rfl
  trivial

def PoolProp_M047 (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : Prop := (∑ i ∈ Finset.range n, a i ≥ n)
#print axioms PoolProp_M047
example (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : True := by
  fail_if_success
    have dtrCheck : (∑ i ∈ Finset.range n, a i ≥ n) := by simp
  fail_if_success
    have dtrCheck : (∑ i ∈ Finset.range n, a i ≥ n) := by omega
  fail_if_success
    have dtrCheck : (∑ i ∈ Finset.range n, a i ≥ n) := by linarith
  fail_if_success
    have dtrCheck : (∑ i ∈ Finset.range n, a i ≥ n) := by ring
  fail_if_success
    have dtrCheck : (∑ i ∈ Finset.range n, a i ≥ n) := by norm_num
  fail_if_success
    have dtrCheck : (∑ i ∈ Finset.range n, a i ≥ n) := by nlinarith
  fail_if_success
    have dtrCheck : (∑ i ∈ Finset.range n, a i ≥ n) := by positivity
  fail_if_success
    have dtrCheck : (∑ i ∈ Finset.range n, a i ≥ n) := by rfl
  trivial

def PoolProp_F5176 (x : ℕ) (hx : ∃ y z : ℕ, y > 0 ∧ z > 0 ∧ y < z ∧ x + 100 = y^2 ∧ x + 168 = z^2) : Prop := (x = 156)
#print axioms PoolProp_F5176
example (x : ℕ) (hx : ∃ y z : ℕ, y > 0 ∧ z > 0 ∧ y < z ∧ x + 100 = y^2 ∧ x + 168 = z^2) : True := by
  fail_if_success
    have dtrCheck : (x = 156) := by simp
  fail_if_success
    have dtrCheck : (x = 156) := by omega
  fail_if_success
    have dtrCheck : (x = 156) := by linarith
  fail_if_success
    have dtrCheck : (x = 156) := by ring
  fail_if_success
    have dtrCheck : (x = 156) := by norm_num
  fail_if_success
    have dtrCheck : (x = 156) := by nlinarith
  fail_if_success
    have dtrCheck : (x = 156) := by positivity
  fail_if_success
    have dtrCheck : (x = 156) := by rfl
  trivial

def PoolProp_M235 (f : ℝ → ℝ → ℝ) (h₀ : ∀ x, ∀ y ≠ 0, f x y = x - y * Int.floor (x / y)) : Prop := (f (3 / 8) (-(2 / 5)) = (-(1 / 40)))
#print axioms PoolProp_M235
example (f : ℝ → ℝ → ℝ) (h₀ : ∀ x, ∀ y ≠ 0, f x y = x - y * Int.floor (x / y)) : True := by
  fail_if_success
    have dtrCheck : (f (3 / 8) (-(2 / 5)) = (-(1 / 40))) := by simp
  fail_if_success
    have dtrCheck : (f (3 / 8) (-(2 / 5)) = (-(1 / 40))) := by omega
  fail_if_success
    have dtrCheck : (f (3 / 8) (-(2 / 5)) = (-(1 / 40))) := by linarith
  fail_if_success
    have dtrCheck : (f (3 / 8) (-(2 / 5)) = (-(1 / 40))) := by ring
  fail_if_success
    have dtrCheck : (f (3 / 8) (-(2 / 5)) = (-(1 / 40))) := by norm_num
  fail_if_success
    have dtrCheck : (f (3 / 8) (-(2 / 5)) = (-(1 / 40))) := by nlinarith
  fail_if_success
    have dtrCheck : (f (3 / 8) (-(2 / 5)) = (-(1 / 40))) := by positivity
  fail_if_success
    have dtrCheck : (f (3 / 8) (-(2 / 5)) = (-(1 / 40))) := by rfl
  trivial

def PoolProp_M146 (s : ℕ → ℝ) (h₀ : ∀ n, s (n + 2) = s (n + 1) + s n) (h₁ : s 9 = 110) (h₂ : s 7 = 42) : Prop := (s 4 = (10))
#print axioms PoolProp_M146
example (s : ℕ → ℝ) (h₀ : ∀ n, s (n + 2) = s (n + 1) + s n) (h₁ : s 9 = 110) (h₂ : s 7 = 42) : True := by
  fail_if_success
    have dtrCheck : (s 4 = (10)) := by simp
  fail_if_success
    have dtrCheck : (s 4 = (10)) := by omega
  fail_if_success
    have dtrCheck : (s 4 = (10)) := by linarith
  fail_if_success
    have dtrCheck : (s 4 = (10)) := by ring
  fail_if_success
    have dtrCheck : (s 4 = (10)) := by norm_num
  fail_if_success
    have dtrCheck : (s 4 = (10)) := by nlinarith
  fail_if_success
    have dtrCheck : (s 4 = (10)) := by positivity
  fail_if_success
    have dtrCheck : (s 4 = (10)) := by rfl
  trivial

def PoolProp_M053 (x y : ℝ) (h₀ : x + y = 13) (h₁ : x * y = 24) : Prop := (Real.sqrt (x ^ 2 + y ^ 2) = (11))
#print axioms PoolProp_M053
example (x y : ℝ) (h₀ : x + y = 13) (h₁ : x * y = 24) : True := by
  fail_if_success
    have dtrCheck : (Real.sqrt (x ^ 2 + y ^ 2) = (11)) := by simp
  fail_if_success
    have dtrCheck : (Real.sqrt (x ^ 2 + y ^ 2) = (11)) := by omega
  fail_if_success
    have dtrCheck : (Real.sqrt (x ^ 2 + y ^ 2) = (11)) := by linarith
  fail_if_success
    have dtrCheck : (Real.sqrt (x ^ 2 + y ^ 2) = (11)) := by ring
  fail_if_success
    have dtrCheck : (Real.sqrt (x ^ 2 + y ^ 2) = (11)) := by norm_num
  fail_if_success
    have dtrCheck : (Real.sqrt (x ^ 2 + y ^ 2) = (11)) := by nlinarith
  fail_if_success
    have dtrCheck : (Real.sqrt (x ^ 2 + y ^ 2) = (11)) := by positivity
  fail_if_success
    have dtrCheck : (Real.sqrt (x ^ 2 + y ^ 2) = (11)) := by rfl
  trivial

def PoolProp_M003 (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ^ 3 = 1) (h₂ : 6 * x ^ 2 = 2 * (6 * y ^ 2)) : Prop := (x ^ 3 = (2 * Real.sqrt 2))
#print axioms PoolProp_M003
example (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : y ^ 3 = 1) (h₂ : 6 * x ^ 2 = 2 * (6 * y ^ 2)) : True := by
  fail_if_success
    have dtrCheck : (x ^ 3 = (2 * Real.sqrt 2)) := by simp
  fail_if_success
    have dtrCheck : (x ^ 3 = (2 * Real.sqrt 2)) := by omega
  fail_if_success
    have dtrCheck : (x ^ 3 = (2 * Real.sqrt 2)) := by linarith
  fail_if_success
    have dtrCheck : (x ^ 3 = (2 * Real.sqrt 2)) := by ring
  fail_if_success
    have dtrCheck : (x ^ 3 = (2 * Real.sqrt 2)) := by norm_num
  fail_if_success
    have dtrCheck : (x ^ 3 = (2 * Real.sqrt 2)) := by nlinarith
  fail_if_success
    have dtrCheck : (x ^ 3 = (2 * Real.sqrt 2)) := by positivity
  fail_if_success
    have dtrCheck : (x ^ 3 = (2 * Real.sqrt 2)) := by rfl
  trivial

def PoolProp_F1741 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : Prop := ((a + 1 / b) * (b + 1 / c) * (c + 1 / a) ≥ 8)
#print axioms PoolProp_F1741
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : True := by
  fail_if_success
    have dtrCheck : ((a + 1 / b) * (b + 1 / c) * (c + 1 / a) ≥ 8) := by simp
  fail_if_success
    have dtrCheck : ((a + 1 / b) * (b + 1 / c) * (c + 1 / a) ≥ 8) := by omega
  fail_if_success
    have dtrCheck : ((a + 1 / b) * (b + 1 / c) * (c + 1 / a) ≥ 8) := by linarith
  fail_if_success
    have dtrCheck : ((a + 1 / b) * (b + 1 / c) * (c + 1 / a) ≥ 8) := by ring
  fail_if_success
    have dtrCheck : ((a + 1 / b) * (b + 1 / c) * (c + 1 / a) ≥ 8) := by norm_num
  fail_if_success
    have dtrCheck : ((a + 1 / b) * (b + 1 / c) * (c + 1 / a) ≥ 8) := by nlinarith
  fail_if_success
    have dtrCheck : ((a + 1 / b) * (b + 1 / c) * (c + 1 / a) ≥ 8) := by positivity
  fail_if_success
    have dtrCheck : ((a + 1 / b) * (b + 1 / c) * (c + 1 / a) ≥ 8) := by rfl
  trivial

def PoolProp_M101 (x y : ℕ) (h₀ : 0 < x ∧ 0 < y) (h₁ : x * y + (x + y) = 71) (h₂ : x ^ 2 * y + x * y ^ 2 = 880) : Prop := (x ^ 2 + y ^ 2 = (146))
#print axioms PoolProp_M101
example (x y : ℕ) (h₀ : 0 < x ∧ 0 < y) (h₁ : x * y + (x + y) = 71) (h₂ : x ^ 2 * y + x * y ^ 2 = 880) : True := by
  fail_if_success
    have dtrCheck : (x ^ 2 + y ^ 2 = (146)) := by simp
  fail_if_success
    have dtrCheck : (x ^ 2 + y ^ 2 = (146)) := by omega
  fail_if_success
    have dtrCheck : (x ^ 2 + y ^ 2 = (146)) := by linarith
  fail_if_success
    have dtrCheck : (x ^ 2 + y ^ 2 = (146)) := by ring
  fail_if_success
    have dtrCheck : (x ^ 2 + y ^ 2 = (146)) := by norm_num
  fail_if_success
    have dtrCheck : (x ^ 2 + y ^ 2 = (146)) := by nlinarith
  fail_if_success
    have dtrCheck : (x ^ 2 + y ^ 2 = (146)) := by positivity
  fail_if_success
    have dtrCheck : (x ^ 2 + y ^ 2 = (146)) := by rfl
  trivial

def PoolProp_F2309 (a b c d : ℝ) (h₀ : abs (a - b) + abs (c - d) = 99) (h₁ : abs (a - c) + abs (b - d) = 1) : Prop := (abs (a - d) + abs (b - c) = 99)
#print axioms PoolProp_F2309
example (a b c d : ℝ) (h₀ : abs (a - b) + abs (c - d) = 99) (h₁ : abs (a - c) + abs (b - d) = 1) : True := by
  fail_if_success
    have dtrCheck : (abs (a - d) + abs (b - c) = 99) := by simp
  fail_if_success
    have dtrCheck : (abs (a - d) + abs (b - c) = 99) := by omega
  fail_if_success
    have dtrCheck : (abs (a - d) + abs (b - c) = 99) := by linarith
  fail_if_success
    have dtrCheck : (abs (a - d) + abs (b - c) = 99) := by ring
  fail_if_success
    have dtrCheck : (abs (a - d) + abs (b - c) = 99) := by norm_num
  fail_if_success
    have dtrCheck : (abs (a - d) + abs (b - c) = 99) := by nlinarith
  fail_if_success
    have dtrCheck : (abs (a - d) + abs (b - c) = 99) := by positivity
  fail_if_success
    have dtrCheck : (abs (a - d) + abs (b - c) = 99) := by rfl
  trivial

def PoolProp_F0130 (p : ℕ) (hp : Nat.Prime p) : Prop := (∀ N, ∃ n, n ≥ N ∧ p ∣ (2 ^ n - n))
#print axioms PoolProp_F0130
example (p : ℕ) (hp : Nat.Prime p) : True := by
  fail_if_success
    have dtrCheck : (∀ N, ∃ n, n ≥ N ∧ p ∣ (2 ^ n - n)) := by simp
  fail_if_success
    have dtrCheck : (∀ N, ∃ n, n ≥ N ∧ p ∣ (2 ^ n - n)) := by omega
  fail_if_success
    have dtrCheck : (∀ N, ∃ n, n ≥ N ∧ p ∣ (2 ^ n - n)) := by linarith
  fail_if_success
    have dtrCheck : (∀ N, ∃ n, n ≥ N ∧ p ∣ (2 ^ n - n)) := by ring
  fail_if_success
    have dtrCheck : (∀ N, ∃ n, n ≥ N ∧ p ∣ (2 ^ n - n)) := by norm_num
  fail_if_success
    have dtrCheck : (∀ N, ∃ n, n ≥ N ∧ p ∣ (2 ^ n - n)) := by nlinarith
  fail_if_success
    have dtrCheck : (∀ N, ∃ n, n ≥ N ∧ p ∣ (2 ^ n - n)) := by positivity
  fail_if_success
    have dtrCheck : (∀ N, ∃ n, n ≥ N ∧ p ∣ (2 ^ n - n)) := by rfl
  trivial

def PoolProp_F0056 (n : ℕ) (hn : n > 0) (h : ∃ k, k^2 = 2 * n + 1) : Prop := (∃ m, m^2 + (m + 1)^2 = n + 1)
#print axioms PoolProp_F0056
example (n : ℕ) (hn : n > 0) (h : ∃ k, k^2 = 2 * n + 1) : True := by
  fail_if_success
    have dtrCheck : (∃ m, m^2 + (m + 1)^2 = n + 1) := by simp
  fail_if_success
    have dtrCheck : (∃ m, m^2 + (m + 1)^2 = n + 1) := by omega
  fail_if_success
    have dtrCheck : (∃ m, m^2 + (m + 1)^2 = n + 1) := by linarith
  fail_if_success
    have dtrCheck : (∃ m, m^2 + (m + 1)^2 = n + 1) := by ring
  fail_if_success
    have dtrCheck : (∃ m, m^2 + (m + 1)^2 = n + 1) := by norm_num
  fail_if_success
    have dtrCheck : (∃ m, m^2 + (m + 1)^2 = n + 1) := by nlinarith
  fail_if_success
    have dtrCheck : (∃ m, m^2 + (m + 1)^2 = n + 1) := by positivity
  fail_if_success
    have dtrCheck : (∃ m, m^2 + (m + 1)^2 = n + 1) := by rfl
  trivial

def PoolProp_F2727 (x : ℝ) : Prop := (abs (x^2 + 4 * x + 9 + 2 * x - 3) = abs (x^2 + 4 * x + 9) + abs (2 * x - 3) ↔ 3 / 2 ≤ x)
#print axioms PoolProp_F2727
example (x : ℝ) : True := by
  fail_if_success
    have dtrCheck : (abs (x^2 + 4 * x + 9 + 2 * x - 3) = abs (x^2 + 4 * x + 9) + abs (2 * x - 3) ↔ 3 / 2 ≤ x) := by simp
  fail_if_success
    have dtrCheck : (abs (x^2 + 4 * x + 9 + 2 * x - 3) = abs (x^2 + 4 * x + 9) + abs (2 * x - 3) ↔ 3 / 2 ≤ x) := by omega
  fail_if_success
    have dtrCheck : (abs (x^2 + 4 * x + 9 + 2 * x - 3) = abs (x^2 + 4 * x + 9) + abs (2 * x - 3) ↔ 3 / 2 ≤ x) := by linarith
  fail_if_success
    have dtrCheck : (abs (x^2 + 4 * x + 9 + 2 * x - 3) = abs (x^2 + 4 * x + 9) + abs (2 * x - 3) ↔ 3 / 2 ≤ x) := by ring
  fail_if_success
    have dtrCheck : (abs (x^2 + 4 * x + 9 + 2 * x - 3) = abs (x^2 + 4 * x + 9) + abs (2 * x - 3) ↔ 3 / 2 ≤ x) := by norm_num
  fail_if_success
    have dtrCheck : (abs (x^2 + 4 * x + 9 + 2 * x - 3) = abs (x^2 + 4 * x + 9) + abs (2 * x - 3) ↔ 3 / 2 ≤ x) := by nlinarith
  fail_if_success
    have dtrCheck : (abs (x^2 + 4 * x + 9 + 2 * x - 3) = abs (x^2 + 4 * x + 9) + abs (2 * x - 3) ↔ 3 / 2 ≤ x) := by positivity
  fail_if_success
    have dtrCheck : (abs (x^2 + 4 * x + 9 + 2 * x - 3) = abs (x^2 + 4 * x + 9) + abs (2 * x - 3) ↔ 3 / 2 ≤ x) := by rfl
  trivial

def PoolProp_F0140 {m n : ℕ} (hmpos : 0 < m) (hnpos : 0 < n) (hrel : Nat.Coprime m n) : Prop := (m ! * n ! ∣ (m + n - 1) !)
#print axioms PoolProp_F0140
example {m n : ℕ} (hmpos : 0 < m) (hnpos : 0 < n) (hrel : Nat.Coprime m n) : True := by
  fail_if_success
    have dtrCheck : (m ! * n ! ∣ (m + n - 1) !) := by simp
  fail_if_success
    have dtrCheck : (m ! * n ! ∣ (m + n - 1) !) := by omega
  fail_if_success
    have dtrCheck : (m ! * n ! ∣ (m + n - 1) !) := by linarith
  fail_if_success
    have dtrCheck : (m ! * n ! ∣ (m + n - 1) !) := by ring
  fail_if_success
    have dtrCheck : (m ! * n ! ∣ (m + n - 1) !) := by norm_num
  fail_if_success
    have dtrCheck : (m ! * n ! ∣ (m + n - 1) !) := by nlinarith
  fail_if_success
    have dtrCheck : (m ! * n ! ∣ (m + n - 1) !) := by positivity
  fail_if_success
    have dtrCheck : (m ! * n ! ∣ (m + n - 1) !) := by rfl
  trivial

def PoolProp_M199 (x y : ℝ) (n : ℤ) (h₀ : x ^ 3 = -45) (h₁ : y ^ 3 = -101) (h₂ : ↑n < x) (h₃ : y < n) : Prop := (n = (-4))
#print axioms PoolProp_M199
example (x y : ℝ) (n : ℤ) (h₀ : x ^ 3 = -45) (h₁ : y ^ 3 = -101) (h₂ : ↑n < x) (h₃ : y < n) : True := by
  fail_if_success
    have dtrCheck : (n = (-4)) := by simp
  fail_if_success
    have dtrCheck : (n = (-4)) := by omega
  fail_if_success
    have dtrCheck : (n = (-4)) := by linarith
  fail_if_success
    have dtrCheck : (n = (-4)) := by ring
  fail_if_success
    have dtrCheck : (n = (-4)) := by norm_num
  fail_if_success
    have dtrCheck : (n = (-4)) := by nlinarith
  fail_if_success
    have dtrCheck : (n = (-4)) := by positivity
  fail_if_success
    have dtrCheck : (n = (-4)) := by rfl
  trivial

def PoolProp_M012 (a b : ℝ) (h₀ : ∀ x, x - 3 ≠ 0 ∧ x - 5 ≠ 0 → 4 * x / (x ^ 2 - 8 * x + 15) = a / (x - 3) + b / (x - 5)) : Prop := ((a, b) = ((-6, 10)))
#print axioms PoolProp_M012
example (a b : ℝ) (h₀ : ∀ x, x - 3 ≠ 0 ∧ x - 5 ≠ 0 → 4 * x / (x ^ 2 - 8 * x + 15) = a / (x - 3) + b / (x - 5)) : True := by
  fail_if_success
    have dtrCheck : ((a, b) = ((-6, 10))) := by simp
  fail_if_success
    have dtrCheck : ((a, b) = ((-6, 10))) := by omega
  fail_if_success
    have dtrCheck : ((a, b) = ((-6, 10))) := by linarith
  fail_if_success
    have dtrCheck : ((a, b) = ((-6, 10))) := by ring
  fail_if_success
    have dtrCheck : ((a, b) = ((-6, 10))) := by norm_num
  fail_if_success
    have dtrCheck : ((a, b) = ((-6, 10))) := by nlinarith
  fail_if_success
    have dtrCheck : ((a, b) = ((-6, 10))) := by positivity
  fail_if_success
    have dtrCheck : ((a, b) = ((-6, 10))) := by rfl
  trivial

def PoolProp_M118 (b : ℝ) (h₀ : (4 : ℝ) ^ b + 2 ^ 3 = 12) : Prop := (b = (1))
#print axioms PoolProp_M118
example (b : ℝ) (h₀ : (4 : ℝ) ^ b + 2 ^ 3 = 12) : True := by
  fail_if_success
    have dtrCheck : (b = (1)) := by simp
  fail_if_success
    have dtrCheck : (b = (1)) := by omega
  fail_if_success
    have dtrCheck : (b = (1)) := by linarith
  fail_if_success
    have dtrCheck : (b = (1)) := by ring
  fail_if_success
    have dtrCheck : (b = (1)) := by norm_num
  fail_if_success
    have dtrCheck : (b = (1)) := by nlinarith
  fail_if_success
    have dtrCheck : (b = (1)) := by positivity
  fail_if_success
    have dtrCheck : (b = (1)) := by rfl
  trivial

def PoolProp_M171 (a b : ℝ) (h₀ : a ≠ b) (h₁ : a ≠ 2 * b) (h₂ : (4 * a + 3 * b) / (a - 2 * b) = 5) : Prop := ((a + 11 * b) / (a - b) = (2))
#print axioms PoolProp_M171
example (a b : ℝ) (h₀ : a ≠ b) (h₁ : a ≠ 2 * b) (h₂ : (4 * a + 3 * b) / (a - 2 * b) = 5) : True := by
  fail_if_success
    have dtrCheck : ((a + 11 * b) / (a - b) = (2)) := by simp
  fail_if_success
    have dtrCheck : ((a + 11 * b) / (a - b) = (2)) := by omega
  fail_if_success
    have dtrCheck : ((a + 11 * b) / (a - b) = (2)) := by linarith
  fail_if_success
    have dtrCheck : ((a + 11 * b) / (a - b) = (2)) := by ring
  fail_if_success
    have dtrCheck : ((a + 11 * b) / (a - b) = (2)) := by norm_num
  fail_if_success
    have dtrCheck : ((a + 11 * b) / (a - b) = (2)) := by nlinarith
  fail_if_success
    have dtrCheck : ((a + 11 * b) / (a - b) = (2)) := by positivity
  fail_if_success
    have dtrCheck : ((a + 11 * b) / (a - b) = (2)) := by rfl
  trivial

def PoolProp_M039 (x : ℝ) (σ : Equiv ℝ ℝ) (h₀ : ∀ x, σ.1 x = 5 * x - 12) (h₁ : σ.1 (x + 1) = σ.2 x) : Prop := (x = (47 / 24))
#print axioms PoolProp_M039
example (x : ℝ) (σ : Equiv ℝ ℝ) (h₀ : ∀ x, σ.1 x = 5 * x - 12) (h₁ : σ.1 (x + 1) = σ.2 x) : True := by
  fail_if_success
    have dtrCheck : (x = (47 / 24)) := by simp
  fail_if_success
    have dtrCheck : (x = (47 / 24)) := by omega
  fail_if_success
    have dtrCheck : (x = (47 / 24)) := by linarith
  fail_if_success
    have dtrCheck : (x = (47 / 24)) := by ring
  fail_if_success
    have dtrCheck : (x = (47 / 24)) := by norm_num
  fail_if_success
    have dtrCheck : (x = (47 / 24)) := by nlinarith
  fail_if_success
    have dtrCheck : (x = (47 / 24)) := by positivity
  fail_if_success
    have dtrCheck : (x = (47 / 24)) := by rfl
  trivial

def PoolProp_F1478 (v1 v2 v3 t : ℝ) (h : v1 > 0) (h1 : v2 > 0) (h2 : v3 > 0) (h3 : v2 = 2 * v3) (h4 : v3 = 5 * v1) (ht : t = 4 + 1 / 4) (h5 : 30 / v2 + 8 / v3 + 0.5 / v1 = t) : Prop := (30 / v2 * 60 = 150)
#print axioms PoolProp_F1478
example (v1 v2 v3 t : ℝ) (h : v1 > 0) (h1 : v2 > 0) (h2 : v3 > 0) (h3 : v2 = 2 * v3) (h4 : v3 = 5 * v1) (ht : t = 4 + 1 / 4) (h5 : 30 / v2 + 8 / v3 + 0.5 / v1 = t) : True := by
  fail_if_success
    have dtrCheck : (30 / v2 * 60 = 150) := by simp
  fail_if_success
    have dtrCheck : (30 / v2 * 60 = 150) := by omega
  fail_if_success
    have dtrCheck : (30 / v2 * 60 = 150) := by linarith
  fail_if_success
    have dtrCheck : (30 / v2 * 60 = 150) := by ring
  fail_if_success
    have dtrCheck : (30 / v2 * 60 = 150) := by norm_num
  fail_if_success
    have dtrCheck : (30 / v2 * 60 = 150) := by nlinarith
  fail_if_success
    have dtrCheck : (30 / v2 * 60 = 150) := by positivity
  fail_if_success
    have dtrCheck : (30 / v2 * 60 = 150) := by rfl
  trivial

def PoolProp_F5340 (f : ℝ → ℝ) : Prop := ((∀ x y, (x - y) * f (x + y) - (x + y) * f (x - y) = 4 * x * y * (x ^ 2 - y ^ 2)) ↔ ∃ c, ∀ x, f x = x ^ 3 + c * x)
#print axioms PoolProp_F5340
example (f : ℝ → ℝ) : True := by
  fail_if_success
    have dtrCheck : ((∀ x y, (x - y) * f (x + y) - (x + y) * f (x - y) = 4 * x * y * (x ^ 2 - y ^ 2)) ↔ ∃ c, ∀ x, f x = x ^ 3 + c * x) := by simp
  fail_if_success
    have dtrCheck : ((∀ x y, (x - y) * f (x + y) - (x + y) * f (x - y) = 4 * x * y * (x ^ 2 - y ^ 2)) ↔ ∃ c, ∀ x, f x = x ^ 3 + c * x) := by omega
  fail_if_success
    have dtrCheck : ((∀ x y, (x - y) * f (x + y) - (x + y) * f (x - y) = 4 * x * y * (x ^ 2 - y ^ 2)) ↔ ∃ c, ∀ x, f x = x ^ 3 + c * x) := by linarith
  fail_if_success
    have dtrCheck : ((∀ x y, (x - y) * f (x + y) - (x + y) * f (x - y) = 4 * x * y * (x ^ 2 - y ^ 2)) ↔ ∃ c, ∀ x, f x = x ^ 3 + c * x) := by ring
  fail_if_success
    have dtrCheck : ((∀ x y, (x - y) * f (x + y) - (x + y) * f (x - y) = 4 * x * y * (x ^ 2 - y ^ 2)) ↔ ∃ c, ∀ x, f x = x ^ 3 + c * x) := by norm_num
  fail_if_success
    have dtrCheck : ((∀ x y, (x - y) * f (x + y) - (x + y) * f (x - y) = 4 * x * y * (x ^ 2 - y ^ 2)) ↔ ∃ c, ∀ x, f x = x ^ 3 + c * x) := by nlinarith
  fail_if_success
    have dtrCheck : ((∀ x y, (x - y) * f (x + y) - (x + y) * f (x - y) = 4 * x * y * (x ^ 2 - y ^ 2)) ↔ ∃ c, ∀ x, f x = x ^ 3 + c * x) := by positivity
  fail_if_success
    have dtrCheck : ((∀ x y, (x - y) * f (x + y) - (x + y) * f (x - y) = 4 * x * y * (x ^ 2 - y ^ 2)) ↔ ∃ c, ∀ x, f x = x ^ 3 + c * x) := by rfl
  trivial

def PoolProp_M212 (n : ℕ) (h₀ : 4 ≤ n) : Prop := (n ^ 2 ≤ n !)
#print axioms PoolProp_M212
example (n : ℕ) (h₀ : 4 ≤ n) : True := by
  fail_if_success
    have dtrCheck : (n ^ 2 ≤ n !) := by simp
  fail_if_success
    have dtrCheck : (n ^ 2 ≤ n !) := by omega
  fail_if_success
    have dtrCheck : (n ^ 2 ≤ n !) := by linarith
  fail_if_success
    have dtrCheck : (n ^ 2 ≤ n !) := by ring
  fail_if_success
    have dtrCheck : (n ^ 2 ≤ n !) := by norm_num
  fail_if_success
    have dtrCheck : (n ^ 2 ≤ n !) := by nlinarith
  fail_if_success
    have dtrCheck : (n ^ 2 ≤ n !) := by positivity
  fail_if_success
    have dtrCheck : (n ^ 2 ≤ n !) := by rfl
  trivial

def PoolProp_F5012 (x y : ℝ) (h₀ : x^2 * y = 3) (h₁ : x + x * y = 4) : Prop := ((x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1 / 3))
#print axioms PoolProp_F5012
example (x y : ℝ) (h₀ : x^2 * y = 3) (h₁ : x + x * y = 4) : True := by
  fail_if_success
    have dtrCheck : ((x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1 / 3)) := by simp
  fail_if_success
    have dtrCheck : ((x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1 / 3)) := by omega
  fail_if_success
    have dtrCheck : ((x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1 / 3)) := by linarith
  fail_if_success
    have dtrCheck : ((x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1 / 3)) := by ring
  fail_if_success
    have dtrCheck : ((x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1 / 3)) := by norm_num
  fail_if_success
    have dtrCheck : ((x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1 / 3)) := by nlinarith
  fail_if_success
    have dtrCheck : ((x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1 / 3)) := by positivity
  fail_if_success
    have dtrCheck : ((x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1 / 3)) := by rfl
  trivial

def PoolProp_F1037 (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : n ≤ x) : Prop := (x + (n / x : ℝ) ≥ n + 1 ∧ (x + (n / x : ℝ) = n + 1 ↔ x = n))
#print axioms PoolProp_F1037
example (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : n ≤ x) : True := by
  fail_if_success
    have dtrCheck : (x + (n / x : ℝ) ≥ n + 1 ∧ (x + (n / x : ℝ) = n + 1 ↔ x = n)) := by simp
  fail_if_success
    have dtrCheck : (x + (n / x : ℝ) ≥ n + 1 ∧ (x + (n / x : ℝ) = n + 1 ↔ x = n)) := by omega
  fail_if_success
    have dtrCheck : (x + (n / x : ℝ) ≥ n + 1 ∧ (x + (n / x : ℝ) = n + 1 ↔ x = n)) := by linarith
  fail_if_success
    have dtrCheck : (x + (n / x : ℝ) ≥ n + 1 ∧ (x + (n / x : ℝ) = n + 1 ↔ x = n)) := by ring
  fail_if_success
    have dtrCheck : (x + (n / x : ℝ) ≥ n + 1 ∧ (x + (n / x : ℝ) = n + 1 ↔ x = n)) := by norm_num
  fail_if_success
    have dtrCheck : (x + (n / x : ℝ) ≥ n + 1 ∧ (x + (n / x : ℝ) = n + 1 ↔ x = n)) := by nlinarith
  fail_if_success
    have dtrCheck : (x + (n / x : ℝ) ≥ n + 1 ∧ (x + (n / x : ℝ) = n + 1 ↔ x = n)) := by positivity
  fail_if_success
    have dtrCheck : (x + (n / x : ℝ) ≥ n + 1 ∧ (x + (n / x : ℝ) = n + 1 ↔ x = n)) := by rfl
  trivial

def PoolProp_M123 (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : Prop := (1 / (a - 1) + 1 / (b - 1) = (-1))
#print axioms PoolProp_M123
example (a b : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = 2 * x ^ 2 - 7 * x + 2) (h₁ : f a = 0) (h₂ : f b = 0) (h₃ : a ≠ b) : True := by
  fail_if_success
    have dtrCheck : (1 / (a - 1) + 1 / (b - 1) = (-1)) := by simp
  fail_if_success
    have dtrCheck : (1 / (a - 1) + 1 / (b - 1) = (-1)) := by omega
  fail_if_success
    have dtrCheck : (1 / (a - 1) + 1 / (b - 1) = (-1)) := by linarith
  fail_if_success
    have dtrCheck : (1 / (a - 1) + 1 / (b - 1) = (-1)) := by ring
  fail_if_success
    have dtrCheck : (1 / (a - 1) + 1 / (b - 1) = (-1)) := by norm_num
  fail_if_success
    have dtrCheck : (1 / (a - 1) + 1 / (b - 1) = (-1)) := by nlinarith
  fail_if_success
    have dtrCheck : (1 / (a - 1) + 1 / (b - 1) = (-1)) := by positivity
  fail_if_success
    have dtrCheck : (1 / (a - 1) + 1 / (b - 1) = (-1)) := by rfl
  trivial

def PoolProp_M209 (n : ℤ) (p : ℕ) (h₀ : Nat.Prime p) : Prop := (↑p ∣ n ↔ n ^ 2 % p = 0)
#print axioms PoolProp_M209
example (n : ℤ) (p : ℕ) (h₀ : Nat.Prime p) : True := by
  fail_if_success
    have dtrCheck : (↑p ∣ n ↔ n ^ 2 % p = 0) := by simp
  fail_if_success
    have dtrCheck : (↑p ∣ n ↔ n ^ 2 % p = 0) := by omega
  fail_if_success
    have dtrCheck : (↑p ∣ n ↔ n ^ 2 % p = 0) := by linarith
  fail_if_success
    have dtrCheck : (↑p ∣ n ↔ n ^ 2 % p = 0) := by ring
  fail_if_success
    have dtrCheck : (↑p ∣ n ↔ n ^ 2 % p = 0) := by norm_num
  fail_if_success
    have dtrCheck : (↑p ∣ n ↔ n ^ 2 % p = 0) := by nlinarith
  fail_if_success
    have dtrCheck : (↑p ∣ n ↔ n ^ 2 % p = 0) := by positivity
  fail_if_success
    have dtrCheck : (↑p ∣ n ↔ n ^ 2 % p = 0) := by rfl
  trivial

def PoolProp_F4499 (a b c : ℝ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : a * b + b * c + c * a = 3) : Prop := (a + b + c ≥ a * b * c + 2)
#print axioms PoolProp_F4499
example (a b c : ℝ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : a * b + b * c + c * a = 3) : True := by
  fail_if_success
    have dtrCheck : (a + b + c ≥ a * b * c + 2) := by simp
  fail_if_success
    have dtrCheck : (a + b + c ≥ a * b * c + 2) := by omega
  fail_if_success
    have dtrCheck : (a + b + c ≥ a * b * c + 2) := by linarith
  fail_if_success
    have dtrCheck : (a + b + c ≥ a * b * c + 2) := by ring
  fail_if_success
    have dtrCheck : (a + b + c ≥ a * b * c + 2) := by norm_num
  fail_if_success
    have dtrCheck : (a + b + c ≥ a * b * c + 2) := by nlinarith
  fail_if_success
    have dtrCheck : (a + b + c ≥ a * b * c + 2) := by positivity
  fail_if_success
    have dtrCheck : (a + b + c ≥ a * b * c + 2) := by rfl
  trivial

def PoolProp_F2676 (x : ℝ) (hx : x ≠ -4 ∧ x ≠ -1 / 2) : Prop := ((x - 4) / (x + 4) - (2 * x + 6) / (2 * x + 1) = (-21 * x - 28) / (2 * x ^ 2 + 9 * x + 4))
#print axioms PoolProp_F2676
example (x : ℝ) (hx : x ≠ -4 ∧ x ≠ -1 / 2) : True := by
  fail_if_success
    have dtrCheck : ((x - 4) / (x + 4) - (2 * x + 6) / (2 * x + 1) = (-21 * x - 28) / (2 * x ^ 2 + 9 * x + 4)) := by simp
  fail_if_success
    have dtrCheck : ((x - 4) / (x + 4) - (2 * x + 6) / (2 * x + 1) = (-21 * x - 28) / (2 * x ^ 2 + 9 * x + 4)) := by omega
  fail_if_success
    have dtrCheck : ((x - 4) / (x + 4) - (2 * x + 6) / (2 * x + 1) = (-21 * x - 28) / (2 * x ^ 2 + 9 * x + 4)) := by linarith
  fail_if_success
    have dtrCheck : ((x - 4) / (x + 4) - (2 * x + 6) / (2 * x + 1) = (-21 * x - 28) / (2 * x ^ 2 + 9 * x + 4)) := by ring
  fail_if_success
    have dtrCheck : ((x - 4) / (x + 4) - (2 * x + 6) / (2 * x + 1) = (-21 * x - 28) / (2 * x ^ 2 + 9 * x + 4)) := by norm_num
  fail_if_success
    have dtrCheck : ((x - 4) / (x + 4) - (2 * x + 6) / (2 * x + 1) = (-21 * x - 28) / (2 * x ^ 2 + 9 * x + 4)) := by nlinarith
  fail_if_success
    have dtrCheck : ((x - 4) / (x + 4) - (2 * x + 6) / (2 * x + 1) = (-21 * x - 28) / (2 * x ^ 2 + 9 * x + 4)) := by positivity
  fail_if_success
    have dtrCheck : ((x - 4) / (x + 4) - (2 * x + 6) / (2 * x + 1) = (-21 * x - 28) / (2 * x ^ 2 + 9 * x + 4)) := by rfl
  trivial

def PoolProp_F0014 (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : Prop := ((x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) * (z^2 - 2 * z + 2) ≤ (x * y * z)^2 - 2 * x * y * z + 2)
#print axioms PoolProp_F0014
example (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : True := by
  fail_if_success
    have dtrCheck : ((x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) * (z^2 - 2 * z + 2) ≤ (x * y * z)^2 - 2 * x * y * z + 2) := by simp
  fail_if_success
    have dtrCheck : ((x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) * (z^2 - 2 * z + 2) ≤ (x * y * z)^2 - 2 * x * y * z + 2) := by omega
  fail_if_success
    have dtrCheck : ((x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) * (z^2 - 2 * z + 2) ≤ (x * y * z)^2 - 2 * x * y * z + 2) := by linarith
  fail_if_success
    have dtrCheck : ((x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) * (z^2 - 2 * z + 2) ≤ (x * y * z)^2 - 2 * x * y * z + 2) := by ring
  fail_if_success
    have dtrCheck : ((x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) * (z^2 - 2 * z + 2) ≤ (x * y * z)^2 - 2 * x * y * z + 2) := by norm_num
  fail_if_success
    have dtrCheck : ((x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) * (z^2 - 2 * z + 2) ≤ (x * y * z)^2 - 2 * x * y * z + 2) := by nlinarith
  fail_if_success
    have dtrCheck : ((x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) * (z^2 - 2 * z + 2) ≤ (x * y * z)^2 - 2 * x * y * z + 2) := by positivity
  fail_if_success
    have dtrCheck : ((x^2 - 2 * x + 2) * (y^2 - 2 * y + 2) * (z^2 - 2 * z + 2) ≤ (x * y * z)^2 - 2 * x * y * z + 2) := by rfl
  trivial

def PoolProp_F2404 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : Prop := (a / (b * c) + b / (a * c) + c / (a * b) ≥ 2 / a + 2 / b - 2 / c)
#print axioms PoolProp_F2404
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : True := by
  fail_if_success
    have dtrCheck : (a / (b * c) + b / (a * c) + c / (a * b) ≥ 2 / a + 2 / b - 2 / c) := by simp
  fail_if_success
    have dtrCheck : (a / (b * c) + b / (a * c) + c / (a * b) ≥ 2 / a + 2 / b - 2 / c) := by omega
  fail_if_success
    have dtrCheck : (a / (b * c) + b / (a * c) + c / (a * b) ≥ 2 / a + 2 / b - 2 / c) := by linarith
  fail_if_success
    have dtrCheck : (a / (b * c) + b / (a * c) + c / (a * b) ≥ 2 / a + 2 / b - 2 / c) := by ring
  fail_if_success
    have dtrCheck : (a / (b * c) + b / (a * c) + c / (a * b) ≥ 2 / a + 2 / b - 2 / c) := by norm_num
  fail_if_success
    have dtrCheck : (a / (b * c) + b / (a * c) + c / (a * b) ≥ 2 / a + 2 / b - 2 / c) := by nlinarith
  fail_if_success
    have dtrCheck : (a / (b * c) + b / (a * c) + c / (a * b) ≥ 2 / a + 2 / b - 2 / c) := by positivity
  fail_if_success
    have dtrCheck : (a / (b * c) + b / (a * c) + c / (a * b) ≥ 2 / a + 2 / b - 2 / c) := by rfl
  trivial

def PoolProp_F4323 (x y : ℝ) (hxpos : 0 < x) (hypos : 0 < y) (hsum : x + y = 2) : Prop := (x^3 * y^3 * (x^3 + y^3) ≤ 2)
#print axioms PoolProp_F4323
example (x y : ℝ) (hxpos : 0 < x) (hypos : 0 < y) (hsum : x + y = 2) : True := by
  fail_if_success
    have dtrCheck : (x^3 * y^3 * (x^3 + y^3) ≤ 2) := by simp
  fail_if_success
    have dtrCheck : (x^3 * y^3 * (x^3 + y^3) ≤ 2) := by omega
  fail_if_success
    have dtrCheck : (x^3 * y^3 * (x^3 + y^3) ≤ 2) := by linarith
  fail_if_success
    have dtrCheck : (x^3 * y^3 * (x^3 + y^3) ≤ 2) := by ring
  fail_if_success
    have dtrCheck : (x^3 * y^3 * (x^3 + y^3) ≤ 2) := by norm_num
  fail_if_success
    have dtrCheck : (x^3 * y^3 * (x^3 + y^3) ≤ 2) := by nlinarith
  fail_if_success
    have dtrCheck : (x^3 * y^3 * (x^3 + y^3) ≤ 2) := by positivity
  fail_if_success
    have dtrCheck : (x^3 * y^3 * (x^3 + y^3) ≤ 2) := by rfl
  trivial

def PoolProp_M085 (f : ℕ → ℝ) (h₀ : f 1 = 2) (h₁ : ∀ n, 1 < n ∧ Even n → f n = f (n - 1 : ℕ) + 1) (h₂ : ∀ n, 1 < n ∧ Odd n → f n = f (n - 2 : ℕ) + 2) : Prop := (f 2017 = (2018))
#print axioms PoolProp_M085
example (f : ℕ → ℝ) (h₀ : f 1 = 2) (h₁ : ∀ n, 1 < n ∧ Even n → f n = f (n - 1 : ℕ) + 1) (h₂ : ∀ n, 1 < n ∧ Odd n → f n = f (n - 2 : ℕ) + 2) : True := by
  fail_if_success
    have dtrCheck : (f 2017 = (2018)) := by simp
  fail_if_success
    have dtrCheck : (f 2017 = (2018)) := by omega
  fail_if_success
    have dtrCheck : (f 2017 = (2018)) := by linarith
  fail_if_success
    have dtrCheck : (f 2017 = (2018)) := by ring
  fail_if_success
    have dtrCheck : (f 2017 = (2018)) := by norm_num
  fail_if_success
    have dtrCheck : (f 2017 = (2018)) := by nlinarith
  fail_if_success
    have dtrCheck : (f 2017 = (2018)) := by positivity
  fail_if_success
    have dtrCheck : (f 2017 = (2018)) := by rfl
  trivial

def PoolProp_M028 (a : ℤ) : Prop := (a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1)
#print axioms PoolProp_M028
example (a : ℤ) : True := by
  fail_if_success
    have dtrCheck : (a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1) := by simp
  fail_if_success
    have dtrCheck : (a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1) := by omega
  fail_if_success
    have dtrCheck : (a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1) := by linarith
  fail_if_success
    have dtrCheck : (a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1) := by ring
  fail_if_success
    have dtrCheck : (a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1) := by norm_num
  fail_if_success
    have dtrCheck : (a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1) := by nlinarith
  fail_if_success
    have dtrCheck : (a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1) := by positivity
  fail_if_success
    have dtrCheck : (a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1) := by rfl
  trivial

def PoolProp_M204 (n : ℕ) (h₀ : (↑n - 1) * ↑n * (↑n + 1) = (720 : ℤ)) : Prop := (n + 1 = (10))
#print axioms PoolProp_M204
example (n : ℕ) (h₀ : (↑n - 1) * ↑n * (↑n + 1) = (720 : ℤ)) : True := by
  fail_if_success
    have dtrCheck : (n + 1 = (10)) := by simp
  fail_if_success
    have dtrCheck : (n + 1 = (10)) := by omega
  fail_if_success
    have dtrCheck : (n + 1 = (10)) := by linarith
  fail_if_success
    have dtrCheck : (n + 1 = (10)) := by ring
  fail_if_success
    have dtrCheck : (n + 1 = (10)) := by norm_num
  fail_if_success
    have dtrCheck : (n + 1 = (10)) := by nlinarith
  fail_if_success
    have dtrCheck : (n + 1 = (10)) := by positivity
  fail_if_success
    have dtrCheck : (n + 1 = (10)) := by rfl
  trivial

def PoolProp_F4638 {p q : ℕ} (hp : Odd p) (hq : Odd q) (h : p = q + 2) (h1 : Nat.Prime p) (h2 : Nat.Prime q) : Prop := (∃ a b c, a * b * c = p + q ∧ a > 1 ∧ b > 1 ∧ c > 1)
#print axioms PoolProp_F4638
example {p q : ℕ} (hp : Odd p) (hq : Odd q) (h : p = q + 2) (h1 : Nat.Prime p) (h2 : Nat.Prime q) : True := by
  fail_if_success
    have dtrCheck : (∃ a b c, a * b * c = p + q ∧ a > 1 ∧ b > 1 ∧ c > 1) := by simp
  fail_if_success
    have dtrCheck : (∃ a b c, a * b * c = p + q ∧ a > 1 ∧ b > 1 ∧ c > 1) := by omega
  fail_if_success
    have dtrCheck : (∃ a b c, a * b * c = p + q ∧ a > 1 ∧ b > 1 ∧ c > 1) := by linarith
  fail_if_success
    have dtrCheck : (∃ a b c, a * b * c = p + q ∧ a > 1 ∧ b > 1 ∧ c > 1) := by ring
  fail_if_success
    have dtrCheck : (∃ a b c, a * b * c = p + q ∧ a > 1 ∧ b > 1 ∧ c > 1) := by norm_num
  fail_if_success
    have dtrCheck : (∃ a b c, a * b * c = p + q ∧ a > 1 ∧ b > 1 ∧ c > 1) := by nlinarith
  fail_if_success
    have dtrCheck : (∃ a b c, a * b * c = p + q ∧ a > 1 ∧ b > 1 ∧ c > 1) := by positivity
  fail_if_success
    have dtrCheck : (∃ a b c, a * b * c = p + q ∧ a > 1 ∧ b > 1 ∧ c > 1) := by rfl
  trivial

def PoolProp_F1714 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h₁ : ⌊x⌋ * x = 36) (h₂ : ⌊y⌋ * y = 71) : Prop := (x + y = 119 / 8)
#print axioms PoolProp_F1714
example {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h₁ : ⌊x⌋ * x = 36) (h₂ : ⌊y⌋ * y = 71) : True := by
  fail_if_success
    have dtrCheck : (x + y = 119 / 8) := by simp
  fail_if_success
    have dtrCheck : (x + y = 119 / 8) := by omega
  fail_if_success
    have dtrCheck : (x + y = 119 / 8) := by linarith
  fail_if_success
    have dtrCheck : (x + y = 119 / 8) := by ring
  fail_if_success
    have dtrCheck : (x + y = 119 / 8) := by norm_num
  fail_if_success
    have dtrCheck : (x + y = 119 / 8) := by nlinarith
  fail_if_success
    have dtrCheck : (x + y = 119 / 8) := by positivity
  fail_if_success
    have dtrCheck : (x + y = 119 / 8) := by rfl
  trivial

def PoolProp_F0661 (x : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) : Prop := (x 0 * x 1 * x 2 ≥ (x 1 + x 2 - x 0) * (x 0 + x 2 - x 1) * (x 0 + x 1 - x 2))
#print axioms PoolProp_F0661
example (x : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) : True := by
  fail_if_success
    have dtrCheck : (x 0 * x 1 * x 2 ≥ (x 1 + x 2 - x 0) * (x 0 + x 2 - x 1) * (x 0 + x 1 - x 2)) := by simp
  fail_if_success
    have dtrCheck : (x 0 * x 1 * x 2 ≥ (x 1 + x 2 - x 0) * (x 0 + x 2 - x 1) * (x 0 + x 1 - x 2)) := by omega
  fail_if_success
    have dtrCheck : (x 0 * x 1 * x 2 ≥ (x 1 + x 2 - x 0) * (x 0 + x 2 - x 1) * (x 0 + x 1 - x 2)) := by linarith
  fail_if_success
    have dtrCheck : (x 0 * x 1 * x 2 ≥ (x 1 + x 2 - x 0) * (x 0 + x 2 - x 1) * (x 0 + x 1 - x 2)) := by ring
  fail_if_success
    have dtrCheck : (x 0 * x 1 * x 2 ≥ (x 1 + x 2 - x 0) * (x 0 + x 2 - x 1) * (x 0 + x 1 - x 2)) := by norm_num
  fail_if_success
    have dtrCheck : (x 0 * x 1 * x 2 ≥ (x 1 + x 2 - x 0) * (x 0 + x 2 - x 1) * (x 0 + x 1 - x 2)) := by nlinarith
  fail_if_success
    have dtrCheck : (x 0 * x 1 * x 2 ≥ (x 1 + x 2 - x 0) * (x 0 + x 2 - x 1) * (x 0 + x 1 - x 2)) := by positivity
  fail_if_success
    have dtrCheck : (x 0 * x 1 * x 2 ≥ (x 1 + x 2 - x 0) * (x 0 + x 2 - x 1) * (x 0 + x 1 - x 2)) := by rfl
  trivial

def PoolProp_F0372 (x : ℝ) (hx : 1 ≤ x) : Prop := (√(2 * x - 1) - √(x - 1) - 5 = 0 ↔ x = 145)
#print axioms PoolProp_F0372
example (x : ℝ) (hx : 1 ≤ x) : True := by
  fail_if_success
    have dtrCheck : (√(2 * x - 1) - √(x - 1) - 5 = 0 ↔ x = 145) := by simp
  fail_if_success
    have dtrCheck : (√(2 * x - 1) - √(x - 1) - 5 = 0 ↔ x = 145) := by omega
  fail_if_success
    have dtrCheck : (√(2 * x - 1) - √(x - 1) - 5 = 0 ↔ x = 145) := by linarith
  fail_if_success
    have dtrCheck : (√(2 * x - 1) - √(x - 1) - 5 = 0 ↔ x = 145) := by ring
  fail_if_success
    have dtrCheck : (√(2 * x - 1) - √(x - 1) - 5 = 0 ↔ x = 145) := by norm_num
  fail_if_success
    have dtrCheck : (√(2 * x - 1) - √(x - 1) - 5 = 0 ↔ x = 145) := by nlinarith
  fail_if_success
    have dtrCheck : (√(2 * x - 1) - √(x - 1) - 5 = 0 ↔ x = 145) := by positivity
  fail_if_success
    have dtrCheck : (√(2 * x - 1) - √(x - 1) - 5 = 0 ↔ x = 145) := by rfl
  trivial

def PoolProp_M183 (p q : ℝ) (a : ℕ → ℝ) (h₀ : ∀ n, a (n + 2) - a (n + 1) = a (n + 1) - a n) (h₁ : a 1 = p) (h₂ : a 2 = 9) (h₃ : a 3 = 3 * p - q) (h₄ : a 4 = 3 * p + q) : Prop := (a 2010 = (8041))
#print axioms PoolProp_M183
example (p q : ℝ) (a : ℕ → ℝ) (h₀ : ∀ n, a (n + 2) - a (n + 1) = a (n + 1) - a n) (h₁ : a 1 = p) (h₂ : a 2 = 9) (h₃ : a 3 = 3 * p - q) (h₄ : a 4 = 3 * p + q) : True := by
  fail_if_success
    have dtrCheck : (a 2010 = (8041)) := by simp
  fail_if_success
    have dtrCheck : (a 2010 = (8041)) := by omega
  fail_if_success
    have dtrCheck : (a 2010 = (8041)) := by linarith
  fail_if_success
    have dtrCheck : (a 2010 = (8041)) := by ring
  fail_if_success
    have dtrCheck : (a 2010 = (8041)) := by norm_num
  fail_if_success
    have dtrCheck : (a 2010 = (8041)) := by nlinarith
  fail_if_success
    have dtrCheck : (a 2010 = (8041)) := by positivity
  fail_if_success
    have dtrCheck : (a 2010 = (8041)) := by rfl
  trivial

def PoolProp_F3786 (a b : ℝ) (h : a * b ≥ a^3 + b^3) : Prop := (a + b ≤ 1)
#print axioms PoolProp_F3786
example (a b : ℝ) (h : a * b ≥ a^3 + b^3) : True := by
  fail_if_success
    have dtrCheck : (a + b ≤ 1) := by simp
  fail_if_success
    have dtrCheck : (a + b ≤ 1) := by omega
  fail_if_success
    have dtrCheck : (a + b ≤ 1) := by linarith
  fail_if_success
    have dtrCheck : (a + b ≤ 1) := by ring
  fail_if_success
    have dtrCheck : (a + b ≤ 1) := by norm_num
  fail_if_success
    have dtrCheck : (a + b ≤ 1) := by nlinarith
  fail_if_success
    have dtrCheck : (a + b ≤ 1) := by positivity
  fail_if_success
    have dtrCheck : (a + b ≤ 1) := by rfl
  trivial

def PoolProp_F5359 (f : ℝ → ℝ) (h : ∀ x, f (2 * x - 1) = x ^ 2) : Prop := (Set.range (fun x => f (f x)) = {y | 1 / 4 ≤ y})
#print axioms PoolProp_F5359
example (f : ℝ → ℝ) (h : ∀ x, f (2 * x - 1) = x ^ 2) : True := by
  fail_if_success
    have dtrCheck : (Set.range (fun x => f (f x)) = {y | 1 / 4 ≤ y}) := by simp
  fail_if_success
    have dtrCheck : (Set.range (fun x => f (f x)) = {y | 1 / 4 ≤ y}) := by omega
  fail_if_success
    have dtrCheck : (Set.range (fun x => f (f x)) = {y | 1 / 4 ≤ y}) := by linarith
  fail_if_success
    have dtrCheck : (Set.range (fun x => f (f x)) = {y | 1 / 4 ≤ y}) := by ring
  fail_if_success
    have dtrCheck : (Set.range (fun x => f (f x)) = {y | 1 / 4 ≤ y}) := by norm_num
  fail_if_success
    have dtrCheck : (Set.range (fun x => f (f x)) = {y | 1 / 4 ≤ y}) := by nlinarith
  fail_if_success
    have dtrCheck : (Set.range (fun x => f (f x)) = {y | 1 / 4 ≤ y}) := by positivity
  fail_if_success
    have dtrCheck : (Set.range (fun x => f (f x)) = {y | 1 / 4 ≤ y}) := by rfl
  trivial

def PoolProp_M192 (a b c d : ℝ) (h₀ : b = a ^ 2 + 4 * a + 6) (h₁ : b = 1 / 2 * a ^ 2 + a + 6) (h₂ : d = c ^ 2 + 4 * c + 6) (h₃ : d = 1 / 2 * c ^ 2 + c + 6) (h₄ : (a, b) ≠ (c, d)) (h₅ : a ≤ c) : Prop := (c - a = (6))
#print axioms PoolProp_M192
example (a b c d : ℝ) (h₀ : b = a ^ 2 + 4 * a + 6) (h₁ : b = 1 / 2 * a ^ 2 + a + 6) (h₂ : d = c ^ 2 + 4 * c + 6) (h₃ : d = 1 / 2 * c ^ 2 + c + 6) (h₄ : (a, b) ≠ (c, d)) (h₅ : a ≤ c) : True := by
  fail_if_success
    have dtrCheck : (c - a = (6)) := by simp
  fail_if_success
    have dtrCheck : (c - a = (6)) := by omega
  fail_if_success
    have dtrCheck : (c - a = (6)) := by linarith
  fail_if_success
    have dtrCheck : (c - a = (6)) := by ring
  fail_if_success
    have dtrCheck : (c - a = (6)) := by norm_num
  fail_if_success
    have dtrCheck : (c - a = (6)) := by nlinarith
  fail_if_success
    have dtrCheck : (c - a = (6)) := by positivity
  fail_if_success
    have dtrCheck : (c - a = (6)) := by rfl
  trivial

def PoolProp_F0694 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : Prop := (a^(2*a) * b^(2*b) * c^(2*c) ≥ a^(b + c) * b^(c + a) * c^(a + b))
#print axioms PoolProp_F0694
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : True := by
  fail_if_success
    have dtrCheck : (a^(2*a) * b^(2*b) * c^(2*c) ≥ a^(b + c) * b^(c + a) * c^(a + b)) := by simp
  fail_if_success
    have dtrCheck : (a^(2*a) * b^(2*b) * c^(2*c) ≥ a^(b + c) * b^(c + a) * c^(a + b)) := by omega
  fail_if_success
    have dtrCheck : (a^(2*a) * b^(2*b) * c^(2*c) ≥ a^(b + c) * b^(c + a) * c^(a + b)) := by linarith
  fail_if_success
    have dtrCheck : (a^(2*a) * b^(2*b) * c^(2*c) ≥ a^(b + c) * b^(c + a) * c^(a + b)) := by ring
  fail_if_success
    have dtrCheck : (a^(2*a) * b^(2*b) * c^(2*c) ≥ a^(b + c) * b^(c + a) * c^(a + b)) := by norm_num
  fail_if_success
    have dtrCheck : (a^(2*a) * b^(2*b) * c^(2*c) ≥ a^(b + c) * b^(c + a) * c^(a + b)) := by nlinarith
  fail_if_success
    have dtrCheck : (a^(2*a) * b^(2*b) * c^(2*c) ≥ a^(b + c) * b^(c + a) * c^(a + b)) := by positivity
  fail_if_success
    have dtrCheck : (a^(2*a) * b^(2*b) * c^(2*c) ≥ a^(b + c) * b^(c + a) * c^(a + b)) := by rfl
  trivial

def PoolProp_M035 (S : Finset ℕ) (h₀ : ∀ n : ℕ, n ∈ S ↔ Real.sqrt n < 7 / 2 ∧ 2 < Real.sqrt n) : Prop := (S.card = (8))
#print axioms PoolProp_M035
example (S : Finset ℕ) (h₀ : ∀ n : ℕ, n ∈ S ↔ Real.sqrt n < 7 / 2 ∧ 2 < Real.sqrt n) : True := by
  fail_if_success
    have dtrCheck : (S.card = (8)) := by simp
  fail_if_success
    have dtrCheck : (S.card = (8)) := by omega
  fail_if_success
    have dtrCheck : (S.card = (8)) := by linarith
  fail_if_success
    have dtrCheck : (S.card = (8)) := by ring
  fail_if_success
    have dtrCheck : (S.card = (8)) := by norm_num
  fail_if_success
    have dtrCheck : (S.card = (8)) := by nlinarith
  fail_if_success
    have dtrCheck : (S.card = (8)) := by positivity
  fail_if_success
    have dtrCheck : (S.card = (8)) := by rfl
  trivial

def PoolProp_M116 (x y : ℝ) (h₀ : x ≠ 0) (h₁ : y ≠ 0) (h₂ : x ≠ y) (h₃ : x + 2 / x = y + 2 / y) : Prop := (x * y = (2))
#print axioms PoolProp_M116
example (x y : ℝ) (h₀ : x ≠ 0) (h₁ : y ≠ 0) (h₂ : x ≠ y) (h₃ : x + 2 / x = y + 2 / y) : True := by
  fail_if_success
    have dtrCheck : (x * y = (2)) := by simp
  fail_if_success
    have dtrCheck : (x * y = (2)) := by omega
  fail_if_success
    have dtrCheck : (x * y = (2)) := by linarith
  fail_if_success
    have dtrCheck : (x * y = (2)) := by ring
  fail_if_success
    have dtrCheck : (x * y = (2)) := by norm_num
  fail_if_success
    have dtrCheck : (x * y = (2)) := by nlinarith
  fail_if_success
    have dtrCheck : (x * y = (2)) := by positivity
  fail_if_success
    have dtrCheck : (x * y = (2)) := by rfl
  trivial

def PoolProp_F0710 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : Prop := (9 / (a + b + c) ≤ 2 * (1 / (a + b) + 1 / (b + c) + 1 / (c + a)))
#print axioms PoolProp_F0710
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : True := by
  fail_if_success
    have dtrCheck : (9 / (a + b + c) ≤ 2 * (1 / (a + b) + 1 / (b + c) + 1 / (c + a))) := by simp
  fail_if_success
    have dtrCheck : (9 / (a + b + c) ≤ 2 * (1 / (a + b) + 1 / (b + c) + 1 / (c + a))) := by omega
  fail_if_success
    have dtrCheck : (9 / (a + b + c) ≤ 2 * (1 / (a + b) + 1 / (b + c) + 1 / (c + a))) := by linarith
  fail_if_success
    have dtrCheck : (9 / (a + b + c) ≤ 2 * (1 / (a + b) + 1 / (b + c) + 1 / (c + a))) := by ring
  fail_if_success
    have dtrCheck : (9 / (a + b + c) ≤ 2 * (1 / (a + b) + 1 / (b + c) + 1 / (c + a))) := by norm_num
  fail_if_success
    have dtrCheck : (9 / (a + b + c) ≤ 2 * (1 / (a + b) + 1 / (b + c) + 1 / (c + a))) := by nlinarith
  fail_if_success
    have dtrCheck : (9 / (a + b + c) ≤ 2 * (1 / (a + b) + 1 / (b + c) + 1 / (c + a))) := by positivity
  fail_if_success
    have dtrCheck : (9 / (a + b + c) ≤ 2 * (1 / (a + b) + 1 / (b + c) + 1 / (c + a))) := by rfl
  trivial

def PoolProp_F1528 (d b j s : ℤ) (h₀ : d > 0) (h₁ : b > 0) (h₂ : j > 0) (h₃ : s > 0) (h₄ : 2*b+3*j+4*s=74) (h₅ : 2*j+3*s+4*b=91) : Prop := (b^2+j^2+s^2=314)
#print axioms PoolProp_F1528
example (d b j s : ℤ) (h₀ : d > 0) (h₁ : b > 0) (h₂ : j > 0) (h₃ : s > 0) (h₄ : 2*b+3*j+4*s=74) (h₅ : 2*j+3*s+4*b=91) : True := by
  fail_if_success
    have dtrCheck : (b^2+j^2+s^2=314) := by simp
  fail_if_success
    have dtrCheck : (b^2+j^2+s^2=314) := by omega
  fail_if_success
    have dtrCheck : (b^2+j^2+s^2=314) := by linarith
  fail_if_success
    have dtrCheck : (b^2+j^2+s^2=314) := by ring
  fail_if_success
    have dtrCheck : (b^2+j^2+s^2=314) := by norm_num
  fail_if_success
    have dtrCheck : (b^2+j^2+s^2=314) := by nlinarith
  fail_if_success
    have dtrCheck : (b^2+j^2+s^2=314) := by positivity
  fail_if_success
    have dtrCheck : (b^2+j^2+s^2=314) := by rfl
  trivial

def PoolProp_M173 (a : ℕ → ℝ) (h₀ : a 0 = 1) (h₁ : ∀ n, a (n + 1) = ∏ k ∈ Finset.range (n + 1), a k + 4) : Prop := (∀ n ≥ 1, a n - Real.sqrt (a (n + 1)) = 2)
#print axioms PoolProp_M173
example (a : ℕ → ℝ) (h₀ : a 0 = 1) (h₁ : ∀ n, a (n + 1) = ∏ k ∈ Finset.range (n + 1), a k + 4) : True := by
  fail_if_success
    have dtrCheck : (∀ n ≥ 1, a n - Real.sqrt (a (n + 1)) = 2) := by simp
  fail_if_success
    have dtrCheck : (∀ n ≥ 1, a n - Real.sqrt (a (n + 1)) = 2) := by omega
  fail_if_success
    have dtrCheck : (∀ n ≥ 1, a n - Real.sqrt (a (n + 1)) = 2) := by linarith
  fail_if_success
    have dtrCheck : (∀ n ≥ 1, a n - Real.sqrt (a (n + 1)) = 2) := by ring
  fail_if_success
    have dtrCheck : (∀ n ≥ 1, a n - Real.sqrt (a (n + 1)) = 2) := by norm_num
  fail_if_success
    have dtrCheck : (∀ n ≥ 1, a n - Real.sqrt (a (n + 1)) = 2) := by nlinarith
  fail_if_success
    have dtrCheck : (∀ n ≥ 1, a n - Real.sqrt (a (n + 1)) = 2) := by positivity
  fail_if_success
    have dtrCheck : (∀ n ≥ 1, a n - Real.sqrt (a (n + 1)) = 2) := by rfl
  trivial

def PoolProp_M090 (n : ℕ) (h₀ : 0 < n) : Prop := (∑ k ∈ Finset.Icc 1 n, k * Nat.choose n k = (n * 2 ^ (n - 1)))
#print axioms PoolProp_M090
example (n : ℕ) (h₀ : 0 < n) : True := by
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.Icc 1 n, k * Nat.choose n k = (n * 2 ^ (n - 1))) := by simp
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.Icc 1 n, k * Nat.choose n k = (n * 2 ^ (n - 1))) := by omega
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.Icc 1 n, k * Nat.choose n k = (n * 2 ^ (n - 1))) := by linarith
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.Icc 1 n, k * Nat.choose n k = (n * 2 ^ (n - 1))) := by ring
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.Icc 1 n, k * Nat.choose n k = (n * 2 ^ (n - 1))) := by norm_num
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.Icc 1 n, k * Nat.choose n k = (n * 2 ^ (n - 1))) := by nlinarith
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.Icc 1 n, k * Nat.choose n k = (n * 2 ^ (n - 1))) := by positivity
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.Icc 1 n, k * Nat.choose n k = (n * 2 ^ (n - 1))) := by rfl
  trivial

def PoolProp_F2453 (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : Prop := (∀ x, f x = -x)
#print axioms PoolProp_F2453
example (f : ℝ → ℝ) (h : ∀ x y, (y + 1) * f x + f (x * f y + f (x + y)) = y) : True := by
  fail_if_success
    have dtrCheck : (∀ x, f x = -x) := by simp
  fail_if_success
    have dtrCheck : (∀ x, f x = -x) := by omega
  fail_if_success
    have dtrCheck : (∀ x, f x = -x) := by linarith
  fail_if_success
    have dtrCheck : (∀ x, f x = -x) := by ring
  fail_if_success
    have dtrCheck : (∀ x, f x = -x) := by norm_num
  fail_if_success
    have dtrCheck : (∀ x, f x = -x) := by nlinarith
  fail_if_success
    have dtrCheck : (∀ x, f x = -x) := by positivity
  fail_if_success
    have dtrCheck : (∀ x, f x = -x) := by rfl
  trivial

def PoolProp_M092 (x y : ℕ) (h₀ : 2 ^ x * 3 ^ y = 1296) : Prop := (x + y = (8))
#print axioms PoolProp_M092
example (x y : ℕ) (h₀ : 2 ^ x * 3 ^ y = 1296) : True := by
  fail_if_success
    have dtrCheck : (x + y = (8)) := by simp
  fail_if_success
    have dtrCheck : (x + y = (8)) := by omega
  fail_if_success
    have dtrCheck : (x + y = (8)) := by linarith
  fail_if_success
    have dtrCheck : (x + y = (8)) := by ring
  fail_if_success
    have dtrCheck : (x + y = (8)) := by norm_num
  fail_if_success
    have dtrCheck : (x + y = (8)) := by nlinarith
  fail_if_success
    have dtrCheck : (x + y = (8)) := by positivity
  fail_if_success
    have dtrCheck : (x + y = (8)) := by rfl
  trivial

def PoolProp_F4472 (x y : ℝ) : Prop := ((x + y) / (x ^ 2 - x * y + y ^ 2) ≤ 2 * √2 / √(x ^ 2 + y ^ 2))
#print axioms PoolProp_F4472
example (x y : ℝ) : True := by
  fail_if_success
    have dtrCheck : ((x + y) / (x ^ 2 - x * y + y ^ 2) ≤ 2 * √2 / √(x ^ 2 + y ^ 2)) := by simp
  fail_if_success
    have dtrCheck : ((x + y) / (x ^ 2 - x * y + y ^ 2) ≤ 2 * √2 / √(x ^ 2 + y ^ 2)) := by omega
  fail_if_success
    have dtrCheck : ((x + y) / (x ^ 2 - x * y + y ^ 2) ≤ 2 * √2 / √(x ^ 2 + y ^ 2)) := by linarith
  fail_if_success
    have dtrCheck : ((x + y) / (x ^ 2 - x * y + y ^ 2) ≤ 2 * √2 / √(x ^ 2 + y ^ 2)) := by ring
  fail_if_success
    have dtrCheck : ((x + y) / (x ^ 2 - x * y + y ^ 2) ≤ 2 * √2 / √(x ^ 2 + y ^ 2)) := by norm_num
  fail_if_success
    have dtrCheck : ((x + y) / (x ^ 2 - x * y + y ^ 2) ≤ 2 * √2 / √(x ^ 2 + y ^ 2)) := by nlinarith
  fail_if_success
    have dtrCheck : ((x + y) / (x ^ 2 - x * y + y ^ 2) ≤ 2 * √2 / √(x ^ 2 + y ^ 2)) := by positivity
  fail_if_success
    have dtrCheck : ((x + y) / (x ^ 2 - x * y + y ^ 2) ≤ 2 * √2 / √(x ^ 2 + y ^ 2)) := by rfl
  trivial

def PoolProp_F2006 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1) : Prop := (x * y + y * z + z * x - 2 * x * y * z ≤ 7 / 27)
#print axioms PoolProp_F2006
example (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1) : True := by
  fail_if_success
    have dtrCheck : (x * y + y * z + z * x - 2 * x * y * z ≤ 7 / 27) := by simp
  fail_if_success
    have dtrCheck : (x * y + y * z + z * x - 2 * x * y * z ≤ 7 / 27) := by omega
  fail_if_success
    have dtrCheck : (x * y + y * z + z * x - 2 * x * y * z ≤ 7 / 27) := by linarith
  fail_if_success
    have dtrCheck : (x * y + y * z + z * x - 2 * x * y * z ≤ 7 / 27) := by ring
  fail_if_success
    have dtrCheck : (x * y + y * z + z * x - 2 * x * y * z ≤ 7 / 27) := by norm_num
  fail_if_success
    have dtrCheck : (x * y + y * z + z * x - 2 * x * y * z ≤ 7 / 27) := by nlinarith
  fail_if_success
    have dtrCheck : (x * y + y * z + z * x - 2 * x * y * z ≤ 7 / 27) := by positivity
  fail_if_success
    have dtrCheck : (x * y + y * z + z * x - 2 * x * y * z ≤ 7 / 27) := by rfl
  trivial

def PoolProp_F1376 (t : ℝ) (ht : 1 / 2 ≤ t) (n : ℕ) (hn : 0 < n) : Prop := (t^(2 * n) ≥ (t - 1)^(2 * n) + (2 * t - 1)^n)
#print axioms PoolProp_F1376
example (t : ℝ) (ht : 1 / 2 ≤ t) (n : ℕ) (hn : 0 < n) : True := by
  fail_if_success
    have dtrCheck : (t^(2 * n) ≥ (t - 1)^(2 * n) + (2 * t - 1)^n) := by simp
  fail_if_success
    have dtrCheck : (t^(2 * n) ≥ (t - 1)^(2 * n) + (2 * t - 1)^n) := by omega
  fail_if_success
    have dtrCheck : (t^(2 * n) ≥ (t - 1)^(2 * n) + (2 * t - 1)^n) := by linarith
  fail_if_success
    have dtrCheck : (t^(2 * n) ≥ (t - 1)^(2 * n) + (2 * t - 1)^n) := by ring
  fail_if_success
    have dtrCheck : (t^(2 * n) ≥ (t - 1)^(2 * n) + (2 * t - 1)^n) := by norm_num
  fail_if_success
    have dtrCheck : (t^(2 * n) ≥ (t - 1)^(2 * n) + (2 * t - 1)^n) := by nlinarith
  fail_if_success
    have dtrCheck : (t^(2 * n) ≥ (t - 1)^(2 * n) + (2 * t - 1)^n) := by positivity
  fail_if_success
    have dtrCheck : (t^(2 * n) ≥ (t - 1)^(2 * n) + (2 * t - 1)^n) := by rfl
  trivial

def PoolProp_M189 (n : ℕ) (h₀ : 0 < n) : Prop := (9 ∣ 10 ^ n - 1)
#print axioms PoolProp_M189
example (n : ℕ) (h₀ : 0 < n) : True := by
  fail_if_success
    have dtrCheck : (9 ∣ 10 ^ n - 1) := by simp
  fail_if_success
    have dtrCheck : (9 ∣ 10 ^ n - 1) := by omega
  fail_if_success
    have dtrCheck : (9 ∣ 10 ^ n - 1) := by linarith
  fail_if_success
    have dtrCheck : (9 ∣ 10 ^ n - 1) := by ring
  fail_if_success
    have dtrCheck : (9 ∣ 10 ^ n - 1) := by norm_num
  fail_if_success
    have dtrCheck : (9 ∣ 10 ^ n - 1) := by nlinarith
  fail_if_success
    have dtrCheck : (9 ∣ 10 ^ n - 1) := by positivity
  fail_if_success
    have dtrCheck : (9 ∣ 10 ^ n - 1) := by rfl
  trivial

def PoolProp_F3822 (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : Prop := (a^2 + b^2 + c^2 = 6 / 5)
#print axioms PoolProp_F3822
example (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 0) (h2 : a^3 + b^3 + c^3 = a^5 + b^5 + c^5) : True := by
  fail_if_success
    have dtrCheck : (a^2 + b^2 + c^2 = 6 / 5) := by simp
  fail_if_success
    have dtrCheck : (a^2 + b^2 + c^2 = 6 / 5) := by omega
  fail_if_success
    have dtrCheck : (a^2 + b^2 + c^2 = 6 / 5) := by linarith
  fail_if_success
    have dtrCheck : (a^2 + b^2 + c^2 = 6 / 5) := by ring
  fail_if_success
    have dtrCheck : (a^2 + b^2 + c^2 = 6 / 5) := by norm_num
  fail_if_success
    have dtrCheck : (a^2 + b^2 + c^2 = 6 / 5) := by nlinarith
  fail_if_success
    have dtrCheck : (a^2 + b^2 + c^2 = 6 / 5) := by positivity
  fail_if_success
    have dtrCheck : (a^2 + b^2 + c^2 = 6 / 5) := by rfl
  trivial

def PoolProp_M006 (m x : ℤ) (h₀ : 10 ≤ m) (h₁ : m ≤ 99) (h₂ : 6 * x % m = 1) (h₃ : (x - 6 ^ 2) % m = 0) : Prop := (m = (43))
#print axioms PoolProp_M006
example (m x : ℤ) (h₀ : 10 ≤ m) (h₁ : m ≤ 99) (h₂ : 6 * x % m = 1) (h₃ : (x - 6 ^ 2) % m = 0) : True := by
  fail_if_success
    have dtrCheck : (m = (43)) := by simp
  fail_if_success
    have dtrCheck : (m = (43)) := by omega
  fail_if_success
    have dtrCheck : (m = (43)) := by linarith
  fail_if_success
    have dtrCheck : (m = (43)) := by ring
  fail_if_success
    have dtrCheck : (m = (43)) := by norm_num
  fail_if_success
    have dtrCheck : (m = (43)) := by nlinarith
  fail_if_success
    have dtrCheck : (m = (43)) := by positivity
  fail_if_success
    have dtrCheck : (m = (43)) := by rfl
  trivial

def PoolProp_F2574 (f : ℤ → ℤ) : Prop := ((∀ a b c, a + b + c = 0 → f a + f b + f c = a ^ 2 + b ^ 2 + c ^ 2) ↔ ∃ c, ∀ x, f x = x ^ 2 + c * x)
#print axioms PoolProp_F2574
example (f : ℤ → ℤ) : True := by
  fail_if_success
    have dtrCheck : ((∀ a b c, a + b + c = 0 → f a + f b + f c = a ^ 2 + b ^ 2 + c ^ 2) ↔ ∃ c, ∀ x, f x = x ^ 2 + c * x) := by simp
  fail_if_success
    have dtrCheck : ((∀ a b c, a + b + c = 0 → f a + f b + f c = a ^ 2 + b ^ 2 + c ^ 2) ↔ ∃ c, ∀ x, f x = x ^ 2 + c * x) := by omega
  fail_if_success
    have dtrCheck : ((∀ a b c, a + b + c = 0 → f a + f b + f c = a ^ 2 + b ^ 2 + c ^ 2) ↔ ∃ c, ∀ x, f x = x ^ 2 + c * x) := by linarith
  fail_if_success
    have dtrCheck : ((∀ a b c, a + b + c = 0 → f a + f b + f c = a ^ 2 + b ^ 2 + c ^ 2) ↔ ∃ c, ∀ x, f x = x ^ 2 + c * x) := by ring
  fail_if_success
    have dtrCheck : ((∀ a b c, a + b + c = 0 → f a + f b + f c = a ^ 2 + b ^ 2 + c ^ 2) ↔ ∃ c, ∀ x, f x = x ^ 2 + c * x) := by norm_num
  fail_if_success
    have dtrCheck : ((∀ a b c, a + b + c = 0 → f a + f b + f c = a ^ 2 + b ^ 2 + c ^ 2) ↔ ∃ c, ∀ x, f x = x ^ 2 + c * x) := by nlinarith
  fail_if_success
    have dtrCheck : ((∀ a b c, a + b + c = 0 → f a + f b + f c = a ^ 2 + b ^ 2 + c ^ 2) ↔ ∃ c, ∀ x, f x = x ^ 2 + c * x) := by positivity
  fail_if_success
    have dtrCheck : ((∀ a b c, a + b + c = 0 → f a + f b + f c = a ^ 2 + b ^ 2 + c ^ 2) ↔ ∃ c, ∀ x, f x = x ^ 2 + c * x) := by rfl
  trivial

def PoolProp_M233 (x y : ℕ) (h₀ : x % 19 = 4) (h₁ : y % 19 = 7) : Prop := ((x + 1) ^ 2 * (y + 5) ^ 3 % 19 = (13))
#print axioms PoolProp_M233
example (x y : ℕ) (h₀ : x % 19 = 4) (h₁ : y % 19 = 7) : True := by
  fail_if_success
    have dtrCheck : ((x + 1) ^ 2 * (y + 5) ^ 3 % 19 = (13)) := by simp
  fail_if_success
    have dtrCheck : ((x + 1) ^ 2 * (y + 5) ^ 3 % 19 = (13)) := by omega
  fail_if_success
    have dtrCheck : ((x + 1) ^ 2 * (y + 5) ^ 3 % 19 = (13)) := by linarith
  fail_if_success
    have dtrCheck : ((x + 1) ^ 2 * (y + 5) ^ 3 % 19 = (13)) := by ring
  fail_if_success
    have dtrCheck : ((x + 1) ^ 2 * (y + 5) ^ 3 % 19 = (13)) := by norm_num
  fail_if_success
    have dtrCheck : ((x + 1) ^ 2 * (y + 5) ^ 3 % 19 = (13)) := by nlinarith
  fail_if_success
    have dtrCheck : ((x + 1) ^ 2 * (y + 5) ^ 3 % 19 = (13)) := by positivity
  fail_if_success
    have dtrCheck : ((x + 1) ^ 2 * (y + 5) ^ 3 % 19 = (13)) := by rfl
  trivial

def PoolProp_F4607 (a b c : ℝ) (ha : a + b + c > 0) (hb : a * b + b * c + c * a > 0) (hc : a * b * c > 0) : Prop := (a > 0 ∧ b > 0 ∧ c > 0)
#print axioms PoolProp_F4607
example (a b c : ℝ) (ha : a + b + c > 0) (hb : a * b + b * c + c * a > 0) (hc : a * b * c > 0) : True := by
  fail_if_success
    have dtrCheck : (a > 0 ∧ b > 0 ∧ c > 0) := by simp
  fail_if_success
    have dtrCheck : (a > 0 ∧ b > 0 ∧ c > 0) := by omega
  fail_if_success
    have dtrCheck : (a > 0 ∧ b > 0 ∧ c > 0) := by linarith
  fail_if_success
    have dtrCheck : (a > 0 ∧ b > 0 ∧ c > 0) := by ring
  fail_if_success
    have dtrCheck : (a > 0 ∧ b > 0 ∧ c > 0) := by norm_num
  fail_if_success
    have dtrCheck : (a > 0 ∧ b > 0 ∧ c > 0) := by nlinarith
  fail_if_success
    have dtrCheck : (a > 0 ∧ b > 0 ∧ c > 0) := by positivity
  fail_if_success
    have dtrCheck : (a > 0 ∧ b > 0 ∧ c > 0) := by rfl
  trivial

def PoolProp_F0156 {m n : ℕ} (hn : 0 ≤ n) (hm : n < m) : Prop := ((2^(2^n) + 1) ∣ (2^(2^m) - 1))
#print axioms PoolProp_F0156
example {m n : ℕ} (hn : 0 ≤ n) (hm : n < m) : True := by
  fail_if_success
    have dtrCheck : ((2^(2^n) + 1) ∣ (2^(2^m) - 1)) := by simp
  fail_if_success
    have dtrCheck : ((2^(2^n) + 1) ∣ (2^(2^m) - 1)) := by omega
  fail_if_success
    have dtrCheck : ((2^(2^n) + 1) ∣ (2^(2^m) - 1)) := by linarith
  fail_if_success
    have dtrCheck : ((2^(2^n) + 1) ∣ (2^(2^m) - 1)) := by ring
  fail_if_success
    have dtrCheck : ((2^(2^n) + 1) ∣ (2^(2^m) - 1)) := by norm_num
  fail_if_success
    have dtrCheck : ((2^(2^n) + 1) ∣ (2^(2^m) - 1)) := by nlinarith
  fail_if_success
    have dtrCheck : ((2^(2^n) + 1) ∣ (2^(2^m) - 1)) := by positivity
  fail_if_success
    have dtrCheck : ((2^(2^n) + 1) ∣ (2^(2^m) - 1)) := by rfl
  trivial

def PoolProp_M132 (a b : ℝ) (h₀ : a ≠ 0 ∧ b ≠ 0) (h₁ : a * b = a - b) : Prop := (a / b + b / a - a * b = (2))
#print axioms PoolProp_M132
example (a b : ℝ) (h₀ : a ≠ 0 ∧ b ≠ 0) (h₁ : a * b = a - b) : True := by
  fail_if_success
    have dtrCheck : (a / b + b / a - a * b = (2)) := by simp
  fail_if_success
    have dtrCheck : (a / b + b / a - a * b = (2)) := by omega
  fail_if_success
    have dtrCheck : (a / b + b / a - a * b = (2)) := by linarith
  fail_if_success
    have dtrCheck : (a / b + b / a - a * b = (2)) := by ring
  fail_if_success
    have dtrCheck : (a / b + b / a - a * b = (2)) := by norm_num
  fail_if_success
    have dtrCheck : (a / b + b / a - a * b = (2)) := by nlinarith
  fail_if_success
    have dtrCheck : (a / b + b / a - a * b = (2)) := by positivity
  fail_if_success
    have dtrCheck : (a / b + b / a - a * b = (2)) := by rfl
  trivial

def PoolProp_M005 (a b : ℝ) (h₀ : 0 < a ∧ 0 < b) (h₁ : Real.logb 8 a + Real.logb 4 (b ^ 2) = 5) (h₂ : Real.logb 8 b + Real.logb 4 (a ^ 2) = 7) : Prop := (a * b = (512))
#print axioms PoolProp_M005
example (a b : ℝ) (h₀ : 0 < a ∧ 0 < b) (h₁ : Real.logb 8 a + Real.logb 4 (b ^ 2) = 5) (h₂ : Real.logb 8 b + Real.logb 4 (a ^ 2) = 7) : True := by
  fail_if_success
    have dtrCheck : (a * b = (512)) := by simp
  fail_if_success
    have dtrCheck : (a * b = (512)) := by omega
  fail_if_success
    have dtrCheck : (a * b = (512)) := by linarith
  fail_if_success
    have dtrCheck : (a * b = (512)) := by ring
  fail_if_success
    have dtrCheck : (a * b = (512)) := by norm_num
  fail_if_success
    have dtrCheck : (a * b = (512)) := by nlinarith
  fail_if_success
    have dtrCheck : (a * b = (512)) := by positivity
  fail_if_success
    have dtrCheck : (a * b = (512)) := by rfl
  trivial

def PoolProp_F1169 (a b n : ℕ) (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (h : a ! + b ! = 2 ^ n) : Prop := ((a, b, n) = (1, 1, 1) ∨ (a, b, n) = (2, 2, 2) ∨ (a, b, n) = (2, 3, 3) ∨ (a, b, n) = (3, 2, 3))
#print axioms PoolProp_F1169
example (a b n : ℕ) (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (h : a ! + b ! = 2 ^ n) : True := by
  fail_if_success
    have dtrCheck : ((a, b, n) = (1, 1, 1) ∨ (a, b, n) = (2, 2, 2) ∨ (a, b, n) = (2, 3, 3) ∨ (a, b, n) = (3, 2, 3)) := by simp
  fail_if_success
    have dtrCheck : ((a, b, n) = (1, 1, 1) ∨ (a, b, n) = (2, 2, 2) ∨ (a, b, n) = (2, 3, 3) ∨ (a, b, n) = (3, 2, 3)) := by omega
  fail_if_success
    have dtrCheck : ((a, b, n) = (1, 1, 1) ∨ (a, b, n) = (2, 2, 2) ∨ (a, b, n) = (2, 3, 3) ∨ (a, b, n) = (3, 2, 3)) := by linarith
  fail_if_success
    have dtrCheck : ((a, b, n) = (1, 1, 1) ∨ (a, b, n) = (2, 2, 2) ∨ (a, b, n) = (2, 3, 3) ∨ (a, b, n) = (3, 2, 3)) := by ring
  fail_if_success
    have dtrCheck : ((a, b, n) = (1, 1, 1) ∨ (a, b, n) = (2, 2, 2) ∨ (a, b, n) = (2, 3, 3) ∨ (a, b, n) = (3, 2, 3)) := by norm_num
  fail_if_success
    have dtrCheck : ((a, b, n) = (1, 1, 1) ∨ (a, b, n) = (2, 2, 2) ∨ (a, b, n) = (2, 3, 3) ∨ (a, b, n) = (3, 2, 3)) := by nlinarith
  fail_if_success
    have dtrCheck : ((a, b, n) = (1, 1, 1) ∨ (a, b, n) = (2, 2, 2) ∨ (a, b, n) = (2, 3, 3) ∨ (a, b, n) = (3, 2, 3)) := by positivity
  fail_if_success
    have dtrCheck : ((a, b, n) = (1, 1, 1) ∨ (a, b, n) = (2, 2, 2) ∨ (a, b, n) = (2, 3, 3) ∨ (a, b, n) = (3, 2, 3)) := by rfl
  trivial

def PoolProp_M060 (a b : ℝ) (h₀ : 0 < a ∧ 0 < b) : Prop := ((a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4))
#print axioms PoolProp_M060
example (a b : ℝ) (h₀ : 0 < a ∧ 0 < b) : True := by
  fail_if_success
    have dtrCheck : ((a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4)) := by simp
  fail_if_success
    have dtrCheck : ((a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4)) := by omega
  fail_if_success
    have dtrCheck : ((a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4)) := by linarith
  fail_if_success
    have dtrCheck : ((a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4)) := by ring
  fail_if_success
    have dtrCheck : ((a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4)) := by norm_num
  fail_if_success
    have dtrCheck : ((a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4)) := by nlinarith
  fail_if_success
    have dtrCheck : ((a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4)) := by positivity
  fail_if_success
    have dtrCheck : ((a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4)) := by rfl
  trivial

def PoolProp_F4652 (a b p q : ℝ) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) : Prop := ((a ^ (p + q) + b ^ (p + q)) / 2 ≥ ((a ^ p + b ^ p) / 2) * ((a ^ q + b ^ q) / 2))
#print axioms PoolProp_F4652
example (a b p q : ℝ) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) : True := by
  fail_if_success
    have dtrCheck : ((a ^ (p + q) + b ^ (p + q)) / 2 ≥ ((a ^ p + b ^ p) / 2) * ((a ^ q + b ^ q) / 2)) := by simp
  fail_if_success
    have dtrCheck : ((a ^ (p + q) + b ^ (p + q)) / 2 ≥ ((a ^ p + b ^ p) / 2) * ((a ^ q + b ^ q) / 2)) := by omega
  fail_if_success
    have dtrCheck : ((a ^ (p + q) + b ^ (p + q)) / 2 ≥ ((a ^ p + b ^ p) / 2) * ((a ^ q + b ^ q) / 2)) := by linarith
  fail_if_success
    have dtrCheck : ((a ^ (p + q) + b ^ (p + q)) / 2 ≥ ((a ^ p + b ^ p) / 2) * ((a ^ q + b ^ q) / 2)) := by ring
  fail_if_success
    have dtrCheck : ((a ^ (p + q) + b ^ (p + q)) / 2 ≥ ((a ^ p + b ^ p) / 2) * ((a ^ q + b ^ q) / 2)) := by norm_num
  fail_if_success
    have dtrCheck : ((a ^ (p + q) + b ^ (p + q)) / 2 ≥ ((a ^ p + b ^ p) / 2) * ((a ^ q + b ^ q) / 2)) := by nlinarith
  fail_if_success
    have dtrCheck : ((a ^ (p + q) + b ^ (p + q)) / 2 ≥ ((a ^ p + b ^ p) / 2) * ((a ^ q + b ^ q) / 2)) := by positivity
  fail_if_success
    have dtrCheck : ((a ^ (p + q) + b ^ (p + q)) / 2 ≥ ((a ^ p + b ^ p) / 2) * ((a ^ q + b ^ q) / 2)) := by rfl
  trivial

def PoolProp_F0738 (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : Prop := ((x.1 * y.1 + x.2 * y.2 - 1) ^ 2 ≥ (x.1 ^ 2 + x.2 ^ 2 - 1) * (y.1 ^ 2 + y.2 ^ 2 - 1))
#print axioms PoolProp_F0738
example (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : True := by
  fail_if_success
    have dtrCheck : ((x.1 * y.1 + x.2 * y.2 - 1) ^ 2 ≥ (x.1 ^ 2 + x.2 ^ 2 - 1) * (y.1 ^ 2 + y.2 ^ 2 - 1)) := by simp
  fail_if_success
    have dtrCheck : ((x.1 * y.1 + x.2 * y.2 - 1) ^ 2 ≥ (x.1 ^ 2 + x.2 ^ 2 - 1) * (y.1 ^ 2 + y.2 ^ 2 - 1)) := by omega
  fail_if_success
    have dtrCheck : ((x.1 * y.1 + x.2 * y.2 - 1) ^ 2 ≥ (x.1 ^ 2 + x.2 ^ 2 - 1) * (y.1 ^ 2 + y.2 ^ 2 - 1)) := by linarith
  fail_if_success
    have dtrCheck : ((x.1 * y.1 + x.2 * y.2 - 1) ^ 2 ≥ (x.1 ^ 2 + x.2 ^ 2 - 1) * (y.1 ^ 2 + y.2 ^ 2 - 1)) := by ring
  fail_if_success
    have dtrCheck : ((x.1 * y.1 + x.2 * y.2 - 1) ^ 2 ≥ (x.1 ^ 2 + x.2 ^ 2 - 1) * (y.1 ^ 2 + y.2 ^ 2 - 1)) := by norm_num
  fail_if_success
    have dtrCheck : ((x.1 * y.1 + x.2 * y.2 - 1) ^ 2 ≥ (x.1 ^ 2 + x.2 ^ 2 - 1) * (y.1 ^ 2 + y.2 ^ 2 - 1)) := by nlinarith
  fail_if_success
    have dtrCheck : ((x.1 * y.1 + x.2 * y.2 - 1) ^ 2 ≥ (x.1 ^ 2 + x.2 ^ 2 - 1) * (y.1 ^ 2 + y.2 ^ 2 - 1)) := by positivity
  fail_if_success
    have dtrCheck : ((x.1 * y.1 + x.2 * y.2 - 1) ^ 2 ≥ (x.1 ^ 2 + x.2 ^ 2 - 1) * (y.1 ^ 2 + y.2 ^ 2 - 1)) := by rfl
  trivial

def PoolProp_M043 (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : Prop := (x + y + z + 6 ∣ x ^ 3 + y ^ 3 + z ^ 3)
#print axioms PoolProp_M043
example (x y z : ℤ) (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) : True := by
  fail_if_success
    have dtrCheck : (x + y + z + 6 ∣ x ^ 3 + y ^ 3 + z ^ 3) := by simp
  fail_if_success
    have dtrCheck : (x + y + z + 6 ∣ x ^ 3 + y ^ 3 + z ^ 3) := by omega
  fail_if_success
    have dtrCheck : (x + y + z + 6 ∣ x ^ 3 + y ^ 3 + z ^ 3) := by linarith
  fail_if_success
    have dtrCheck : (x + y + z + 6 ∣ x ^ 3 + y ^ 3 + z ^ 3) := by ring
  fail_if_success
    have dtrCheck : (x + y + z + 6 ∣ x ^ 3 + y ^ 3 + z ^ 3) := by norm_num
  fail_if_success
    have dtrCheck : (x + y + z + 6 ∣ x ^ 3 + y ^ 3 + z ^ 3) := by nlinarith
  fail_if_success
    have dtrCheck : (x + y + z + 6 ∣ x ^ 3 + y ^ 3 + z ^ 3) := by positivity
  fail_if_success
    have dtrCheck : (x + y + z + 6 ∣ x ^ 3 + y ^ 3 + z ^ 3) := by rfl
  trivial

def PoolProp_M240 (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) : Prop := (a ^ 2 / b ^ 2 + b ^ 2 / c ^ 2 + c ^ 2 / a ^ 2 ≥ b / a + c / b + a / c)
#print axioms PoolProp_M240
example (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) : True := by
  fail_if_success
    have dtrCheck : (a ^ 2 / b ^ 2 + b ^ 2 / c ^ 2 + c ^ 2 / a ^ 2 ≥ b / a + c / b + a / c) := by simp
  fail_if_success
    have dtrCheck : (a ^ 2 / b ^ 2 + b ^ 2 / c ^ 2 + c ^ 2 / a ^ 2 ≥ b / a + c / b + a / c) := by omega
  fail_if_success
    have dtrCheck : (a ^ 2 / b ^ 2 + b ^ 2 / c ^ 2 + c ^ 2 / a ^ 2 ≥ b / a + c / b + a / c) := by linarith
  fail_if_success
    have dtrCheck : (a ^ 2 / b ^ 2 + b ^ 2 / c ^ 2 + c ^ 2 / a ^ 2 ≥ b / a + c / b + a / c) := by ring
  fail_if_success
    have dtrCheck : (a ^ 2 / b ^ 2 + b ^ 2 / c ^ 2 + c ^ 2 / a ^ 2 ≥ b / a + c / b + a / c) := by norm_num
  fail_if_success
    have dtrCheck : (a ^ 2 / b ^ 2 + b ^ 2 / c ^ 2 + c ^ 2 / a ^ 2 ≥ b / a + c / b + a / c) := by nlinarith
  fail_if_success
    have dtrCheck : (a ^ 2 / b ^ 2 + b ^ 2 / c ^ 2 + c ^ 2 / a ^ 2 ≥ b / a + c / b + a / c) := by positivity
  fail_if_success
    have dtrCheck : (a ^ 2 / b ^ 2 + b ^ 2 / c ^ 2 + c ^ 2 / a ^ 2 ≥ b / a + c / b + a / c) := by rfl
  trivial

def PoolProp_M160 (σ : Equiv ℝ ℝ) (h₀ : σ.2 (-15) = 0) (h₁ : σ.2 0 = 3) (h₂ : σ.2 3 = 9) (h₃ : σ.2 9 = 20) : Prop := (σ.1 (σ.1 9) = (0))
#print axioms PoolProp_M160
example (σ : Equiv ℝ ℝ) (h₀ : σ.2 (-15) = 0) (h₁ : σ.2 0 = 3) (h₂ : σ.2 3 = 9) (h₃ : σ.2 9 = 20) : True := by
  fail_if_success
    have dtrCheck : (σ.1 (σ.1 9) = (0)) := by simp
  fail_if_success
    have dtrCheck : (σ.1 (σ.1 9) = (0)) := by omega
  fail_if_success
    have dtrCheck : (σ.1 (σ.1 9) = (0)) := by linarith
  fail_if_success
    have dtrCheck : (σ.1 (σ.1 9) = (0)) := by ring
  fail_if_success
    have dtrCheck : (σ.1 (σ.1 9) = (0)) := by norm_num
  fail_if_success
    have dtrCheck : (σ.1 (σ.1 9) = (0)) := by nlinarith
  fail_if_success
    have dtrCheck : (σ.1 (σ.1 9) = (0)) := by positivity
  fail_if_success
    have dtrCheck : (σ.1 (σ.1 9) = (0)) := by rfl
  trivial

def PoolProp_M023 (f : ℕ → ℕ) : Prop := (∃ n, f (f n) ≠ n + 1987)
#print axioms PoolProp_M023
example (f : ℕ → ℕ) : True := by
  fail_if_success
    have dtrCheck : (∃ n, f (f n) ≠ n + 1987) := by simp
  fail_if_success
    have dtrCheck : (∃ n, f (f n) ≠ n + 1987) := by omega
  fail_if_success
    have dtrCheck : (∃ n, f (f n) ≠ n + 1987) := by linarith
  fail_if_success
    have dtrCheck : (∃ n, f (f n) ≠ n + 1987) := by ring
  fail_if_success
    have dtrCheck : (∃ n, f (f n) ≠ n + 1987) := by norm_num
  fail_if_success
    have dtrCheck : (∃ n, f (f n) ≠ n + 1987) := by nlinarith
  fail_if_success
    have dtrCheck : (∃ n, f (f n) ≠ n + 1987) := by positivity
  fail_if_success
    have dtrCheck : (∃ n, f (f n) ≠ n + 1987) := by rfl
  trivial

def PoolProp_M013 (n : ℕ) : Prop := (↑(∑ k ∈ Finset.range n, (2 * k + 3)) = ↑(n + 1) ^ 2 - (1 : ℤ))
#print axioms PoolProp_M013
example (n : ℕ) : True := by
  fail_if_success
    have dtrCheck : (↑(∑ k ∈ Finset.range n, (2 * k + 3)) = ↑(n + 1) ^ 2 - (1 : ℤ)) := by simp
  fail_if_success
    have dtrCheck : (↑(∑ k ∈ Finset.range n, (2 * k + 3)) = ↑(n + 1) ^ 2 - (1 : ℤ)) := by omega
  fail_if_success
    have dtrCheck : (↑(∑ k ∈ Finset.range n, (2 * k + 3)) = ↑(n + 1) ^ 2 - (1 : ℤ)) := by linarith
  fail_if_success
    have dtrCheck : (↑(∑ k ∈ Finset.range n, (2 * k + 3)) = ↑(n + 1) ^ 2 - (1 : ℤ)) := by ring
  fail_if_success
    have dtrCheck : (↑(∑ k ∈ Finset.range n, (2 * k + 3)) = ↑(n + 1) ^ 2 - (1 : ℤ)) := by norm_num
  fail_if_success
    have dtrCheck : (↑(∑ k ∈ Finset.range n, (2 * k + 3)) = ↑(n + 1) ^ 2 - (1 : ℤ)) := by nlinarith
  fail_if_success
    have dtrCheck : (↑(∑ k ∈ Finset.range n, (2 * k + 3)) = ↑(n + 1) ^ 2 - (1 : ℤ)) := by positivity
  fail_if_success
    have dtrCheck : (↑(∑ k ∈ Finset.range n, (2 * k + 3)) = ↑(n + 1) ^ 2 - (1 : ℤ)) := by rfl
  trivial

def PoolProp_F1970 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h : x^2 + y^2 + z^2 = 1) : Prop := (x^2 * y * z + y^2 * x * z + z^2 * x * y ≤ 1 / 3)
#print axioms PoolProp_F1970
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h : x^2 + y^2 + z^2 = 1) : True := by
  fail_if_success
    have dtrCheck : (x^2 * y * z + y^2 * x * z + z^2 * x * y ≤ 1 / 3) := by simp
  fail_if_success
    have dtrCheck : (x^2 * y * z + y^2 * x * z + z^2 * x * y ≤ 1 / 3) := by omega
  fail_if_success
    have dtrCheck : (x^2 * y * z + y^2 * x * z + z^2 * x * y ≤ 1 / 3) := by linarith
  fail_if_success
    have dtrCheck : (x^2 * y * z + y^2 * x * z + z^2 * x * y ≤ 1 / 3) := by ring
  fail_if_success
    have dtrCheck : (x^2 * y * z + y^2 * x * z + z^2 * x * y ≤ 1 / 3) := by norm_num
  fail_if_success
    have dtrCheck : (x^2 * y * z + y^2 * x * z + z^2 * x * y ≤ 1 / 3) := by nlinarith
  fail_if_success
    have dtrCheck : (x^2 * y * z + y^2 * x * z + z^2 * x * y ≤ 1 / 3) := by positivity
  fail_if_success
    have dtrCheck : (x^2 * y * z + y^2 * x * z + z^2 * x * y ≤ 1 / 3) := by rfl
  trivial

def PoolProp_M054 (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) (h₁ : ∀ x, 24 * x ^ 2 - 19 * x - 35 = (a * x - 5) * (2 * (b * x) + c)) : Prop := (a * b - 3 * c = (-9))
#print axioms PoolProp_M054
example (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) (h₁ : ∀ x, 24 * x ^ 2 - 19 * x - 35 = (a * x - 5) * (2 * (b * x) + c)) : True := by
  fail_if_success
    have dtrCheck : (a * b - 3 * c = (-9)) := by simp
  fail_if_success
    have dtrCheck : (a * b - 3 * c = (-9)) := by omega
  fail_if_success
    have dtrCheck : (a * b - 3 * c = (-9)) := by linarith
  fail_if_success
    have dtrCheck : (a * b - 3 * c = (-9)) := by ring
  fail_if_success
    have dtrCheck : (a * b - 3 * c = (-9)) := by norm_num
  fail_if_success
    have dtrCheck : (a * b - 3 * c = (-9)) := by nlinarith
  fail_if_success
    have dtrCheck : (a * b - 3 * c = (-9)) := by positivity
  fail_if_success
    have dtrCheck : (a * b - 3 * c = (-9)) := by rfl
  trivial

def PoolProp_M093 (S : Finset ℕ) (h₀ : ∀ n : ℕ, n ∈ S ↔ 2 ≤ n ∧ 171 ≡ 80 [MOD n] ∧ 468 ≡ 13 [MOD n]) : Prop := (∑ k ∈ S, k = (111))
#print axioms PoolProp_M093
example (S : Finset ℕ) (h₀ : ∀ n : ℕ, n ∈ S ↔ 2 ≤ n ∧ 171 ≡ 80 [MOD n] ∧ 468 ≡ 13 [MOD n]) : True := by
  fail_if_success
    have dtrCheck : (∑ k ∈ S, k = (111)) := by simp
  fail_if_success
    have dtrCheck : (∑ k ∈ S, k = (111)) := by omega
  fail_if_success
    have dtrCheck : (∑ k ∈ S, k = (111)) := by linarith
  fail_if_success
    have dtrCheck : (∑ k ∈ S, k = (111)) := by ring
  fail_if_success
    have dtrCheck : (∑ k ∈ S, k = (111)) := by norm_num
  fail_if_success
    have dtrCheck : (∑ k ∈ S, k = (111)) := by nlinarith
  fail_if_success
    have dtrCheck : (∑ k ∈ S, k = (111)) := by positivity
  fail_if_success
    have dtrCheck : (∑ k ∈ S, k = (111)) := by rfl
  trivial

def PoolProp_M111 (s : Finset ℤ) (f : ℤ → ℤ) (h₀ : ∀ x, f x = abs (x + 4)) (h₁ : ∀ x, x ∈ s ↔ f x < 9) : Prop := (s.card = (17))
#print axioms PoolProp_M111
example (s : Finset ℤ) (f : ℤ → ℤ) (h₀ : ∀ x, f x = abs (x + 4)) (h₁ : ∀ x, x ∈ s ↔ f x < 9) : True := by
  fail_if_success
    have dtrCheck : (s.card = (17)) := by simp
  fail_if_success
    have dtrCheck : (s.card = (17)) := by omega
  fail_if_success
    have dtrCheck : (s.card = (17)) := by linarith
  fail_if_success
    have dtrCheck : (s.card = (17)) := by ring
  fail_if_success
    have dtrCheck : (s.card = (17)) := by norm_num
  fail_if_success
    have dtrCheck : (s.card = (17)) := by nlinarith
  fail_if_success
    have dtrCheck : (s.card = (17)) := by positivity
  fail_if_success
    have dtrCheck : (s.card = (17)) := by rfl
  trivial

def PoolProp_F1428 (N : ℕ) (h : N ≠ 0) (p : ℝ) (hp : p = 0.58) : Prop := ((4 / 10 * (16 / (16 + N)) + 6 / 10 * (N / (16 + N))) = p ↔ N = 144)
#print axioms PoolProp_F1428
example (N : ℕ) (h : N ≠ 0) (p : ℝ) (hp : p = 0.58) : True := by
  fail_if_success
    have dtrCheck : ((4 / 10 * (16 / (16 + N)) + 6 / 10 * (N / (16 + N))) = p ↔ N = 144) := by simp
  fail_if_success
    have dtrCheck : ((4 / 10 * (16 / (16 + N)) + 6 / 10 * (N / (16 + N))) = p ↔ N = 144) := by omega
  fail_if_success
    have dtrCheck : ((4 / 10 * (16 / (16 + N)) + 6 / 10 * (N / (16 + N))) = p ↔ N = 144) := by linarith
  fail_if_success
    have dtrCheck : ((4 / 10 * (16 / (16 + N)) + 6 / 10 * (N / (16 + N))) = p ↔ N = 144) := by ring
  fail_if_success
    have dtrCheck : ((4 / 10 * (16 / (16 + N)) + 6 / 10 * (N / (16 + N))) = p ↔ N = 144) := by norm_num
  fail_if_success
    have dtrCheck : ((4 / 10 * (16 / (16 + N)) + 6 / 10 * (N / (16 + N))) = p ↔ N = 144) := by nlinarith
  fail_if_success
    have dtrCheck : ((4 / 10 * (16 / (16 + N)) + 6 / 10 * (N / (16 + N))) = p ↔ N = 144) := by positivity
  fail_if_success
    have dtrCheck : ((4 / 10 * (16 / (16 + N)) + 6 / 10 * (N / (16 + N))) = p ↔ N = 144) := by rfl
  trivial

def PoolProp_M036 (n : ℕ) : Prop := (3 ∣ n ^ 3 + 2 * n)
#print axioms PoolProp_M036
example (n : ℕ) : True := by
  fail_if_success
    have dtrCheck : (3 ∣ n ^ 3 + 2 * n) := by simp
  fail_if_success
    have dtrCheck : (3 ∣ n ^ 3 + 2 * n) := by omega
  fail_if_success
    have dtrCheck : (3 ∣ n ^ 3 + 2 * n) := by linarith
  fail_if_success
    have dtrCheck : (3 ∣ n ^ 3 + 2 * n) := by ring
  fail_if_success
    have dtrCheck : (3 ∣ n ^ 3 + 2 * n) := by norm_num
  fail_if_success
    have dtrCheck : (3 ∣ n ^ 3 + 2 * n) := by nlinarith
  fail_if_success
    have dtrCheck : (3 ∣ n ^ 3 + 2 * n) := by positivity
  fail_if_success
    have dtrCheck : (3 ∣ n ^ 3 + 2 * n) := by rfl
  trivial

def PoolProp_F1314 (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : Prop := (∃ x, x ≤ -1 ∧ (x = a ∨ x = b ∨ x = c ∨ x = d))
#print axioms PoolProp_F1314
example (a b c d : ℝ) (h₀ : a + b + c + d = -2) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 0) : True := by
  fail_if_success
    have dtrCheck : (∃ x, x ≤ -1 ∧ (x = a ∨ x = b ∨ x = c ∨ x = d)) := by simp
  fail_if_success
    have dtrCheck : (∃ x, x ≤ -1 ∧ (x = a ∨ x = b ∨ x = c ∨ x = d)) := by omega
  fail_if_success
    have dtrCheck : (∃ x, x ≤ -1 ∧ (x = a ∨ x = b ∨ x = c ∨ x = d)) := by linarith
  fail_if_success
    have dtrCheck : (∃ x, x ≤ -1 ∧ (x = a ∨ x = b ∨ x = c ∨ x = d)) := by ring
  fail_if_success
    have dtrCheck : (∃ x, x ≤ -1 ∧ (x = a ∨ x = b ∨ x = c ∨ x = d)) := by norm_num
  fail_if_success
    have dtrCheck : (∃ x, x ≤ -1 ∧ (x = a ∨ x = b ∨ x = c ∨ x = d)) := by nlinarith
  fail_if_success
    have dtrCheck : (∃ x, x ≤ -1 ∧ (x = a ∨ x = b ∨ x = c ∨ x = d)) := by positivity
  fail_if_success
    have dtrCheck : (∃ x, x ≤ -1 ∧ (x = a ∨ x = b ∨ x = c ∨ x = d)) := by rfl
  trivial

def PoolProp_M059 (x : ℝ) (h₀ : x ≠ 0) : Prop := ((4 / x)⁻¹ * (3 * x ^ 3 / x) ^ 2 * (1 / (2 * x))⁻¹ ^ 3 = (18 * x ^ 8))
#print axioms PoolProp_M059
example (x : ℝ) (h₀ : x ≠ 0) : True := by
  fail_if_success
    have dtrCheck : ((4 / x)⁻¹ * (3 * x ^ 3 / x) ^ 2 * (1 / (2 * x))⁻¹ ^ 3 = (18 * x ^ 8)) := by simp
  fail_if_success
    have dtrCheck : ((4 / x)⁻¹ * (3 * x ^ 3 / x) ^ 2 * (1 / (2 * x))⁻¹ ^ 3 = (18 * x ^ 8)) := by omega
  fail_if_success
    have dtrCheck : ((4 / x)⁻¹ * (3 * x ^ 3 / x) ^ 2 * (1 / (2 * x))⁻¹ ^ 3 = (18 * x ^ 8)) := by linarith
  fail_if_success
    have dtrCheck : ((4 / x)⁻¹ * (3 * x ^ 3 / x) ^ 2 * (1 / (2 * x))⁻¹ ^ 3 = (18 * x ^ 8)) := by ring
  fail_if_success
    have dtrCheck : ((4 / x)⁻¹ * (3 * x ^ 3 / x) ^ 2 * (1 / (2 * x))⁻¹ ^ 3 = (18 * x ^ 8)) := by norm_num
  fail_if_success
    have dtrCheck : ((4 / x)⁻¹ * (3 * x ^ 3 / x) ^ 2 * (1 / (2 * x))⁻¹ ^ 3 = (18 * x ^ 8)) := by nlinarith
  fail_if_success
    have dtrCheck : ((4 / x)⁻¹ * (3 * x ^ 3 / x) ^ 2 * (1 / (2 * x))⁻¹ ^ 3 = (18 * x ^ 8)) := by positivity
  fail_if_success
    have dtrCheck : ((4 / x)⁻¹ * (3 * x ^ 3 / x) ^ 2 * (1 / (2 * x))⁻¹ ^ 3 = (18 * x ^ 8)) := by rfl
  trivial

def PoolProp_M136 (f : ℝ → ℝ) (h₀ : ∀ x < -5, f x = x ^ 2 + 5) (h₁ : ∀ x ≥ -5, f x = 3 * x - 8) (h₂ : Fintype (f ⁻¹' {10})) : Prop := (∑ k ∈ (f ⁻¹' {10}).toFinset, k = (6))
#print axioms PoolProp_M136
example (f : ℝ → ℝ) (h₀ : ∀ x < -5, f x = x ^ 2 + 5) (h₁ : ∀ x ≥ -5, f x = 3 * x - 8) (h₂ : Fintype (f ⁻¹' {10})) : True := by
  fail_if_success
    have dtrCheck : (∑ k ∈ (f ⁻¹' {10}).toFinset, k = (6)) := by simp
  fail_if_success
    have dtrCheck : (∑ k ∈ (f ⁻¹' {10}).toFinset, k = (6)) := by omega
  fail_if_success
    have dtrCheck : (∑ k ∈ (f ⁻¹' {10}).toFinset, k = (6)) := by linarith
  fail_if_success
    have dtrCheck : (∑ k ∈ (f ⁻¹' {10}).toFinset, k = (6)) := by ring
  fail_if_success
    have dtrCheck : (∑ k ∈ (f ⁻¹' {10}).toFinset, k = (6)) := by norm_num
  fail_if_success
    have dtrCheck : (∑ k ∈ (f ⁻¹' {10}).toFinset, k = (6)) := by nlinarith
  fail_if_success
    have dtrCheck : (∑ k ∈ (f ⁻¹' {10}).toFinset, k = (6)) := by positivity
  fail_if_success
    have dtrCheck : (∑ k ∈ (f ⁻¹' {10}).toFinset, k = (6)) := by rfl
  trivial

