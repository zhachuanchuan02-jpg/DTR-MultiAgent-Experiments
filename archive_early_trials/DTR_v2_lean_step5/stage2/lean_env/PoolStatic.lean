import Mathlib
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedVariables false
set_option maxHeartbeats 450000
set_option maxRecDepth 2000
open scoped Real Nat Topology Polynomial BigOperators

def PoolProp_F1731 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c ≤ 1) : Prop := (1 / a + 1 / b + 1 / c ≥ 1 + 6 / (a + b + c))
#print axioms PoolProp_F1731
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c ≤ 1) : True := by
  fail_if_success
    have dtrCheck : (1 / a + 1 / b + 1 / c ≥ 1 + 6 / (a + b + c)) := by simp
  fail_if_success
    have dtrCheck : (1 / a + 1 / b + 1 / c ≥ 1 + 6 / (a + b + c)) := by omega
  fail_if_success
    have dtrCheck : (1 / a + 1 / b + 1 / c ≥ 1 + 6 / (a + b + c)) := by linarith
  fail_if_success
    have dtrCheck : (1 / a + 1 / b + 1 / c ≥ 1 + 6 / (a + b + c)) := by ring
  fail_if_success
    have dtrCheck : (1 / a + 1 / b + 1 / c ≥ 1 + 6 / (a + b + c)) := by norm_num
  fail_if_success
    have dtrCheck : (1 / a + 1 / b + 1 / c ≥ 1 + 6 / (a + b + c)) := by nlinarith
  fail_if_success
    have dtrCheck : (1 / a + 1 / b + 1 / c ≥ 1 + 6 / (a + b + c)) := by positivity
  fail_if_success
    have dtrCheck : (1 / a + 1 / b + 1 / c ≥ 1 + 6 / (a + b + c)) := by rfl
  trivial

def PoolProp_F0996 (a b c : ℝ) : Prop := (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2)
#print axioms PoolProp_F0996
example (a b c : ℝ) : True := by
  fail_if_success
    have dtrCheck : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := by simp
  fail_if_success
    have dtrCheck : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := by omega
  fail_if_success
    have dtrCheck : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := by linarith
  fail_if_success
    have dtrCheck : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := by ring
  fail_if_success
    have dtrCheck : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := by norm_num
  fail_if_success
    have dtrCheck : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := by nlinarith
  fail_if_success
    have dtrCheck : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := by positivity
  fail_if_success
    have dtrCheck : (a * b + b * c + c * a + max (max (|a - b|) (|b - c|)) (|c - a|) ≤ 1 + (1 / 3) * (a + b + c) ^ 2) := by rfl
  trivial

def PoolProp_F0686 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : Prop := ((a + b) * (b + c) * (c + a) ≥ 4 * (a + b + c - 1))
#print axioms PoolProp_F0686
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : True := by
  fail_if_success
    have dtrCheck : ((a + b) * (b + c) * (c + a) ≥ 4 * (a + b + c - 1)) := by simp
  fail_if_success
    have dtrCheck : ((a + b) * (b + c) * (c + a) ≥ 4 * (a + b + c - 1)) := by omega
  fail_if_success
    have dtrCheck : ((a + b) * (b + c) * (c + a) ≥ 4 * (a + b + c - 1)) := by linarith
  fail_if_success
    have dtrCheck : ((a + b) * (b + c) * (c + a) ≥ 4 * (a + b + c - 1)) := by ring
  fail_if_success
    have dtrCheck : ((a + b) * (b + c) * (c + a) ≥ 4 * (a + b + c - 1)) := by norm_num
  fail_if_success
    have dtrCheck : ((a + b) * (b + c) * (c + a) ≥ 4 * (a + b + c - 1)) := by nlinarith
  fail_if_success
    have dtrCheck : ((a + b) * (b + c) * (c + a) ≥ 4 * (a + b + c - 1)) := by positivity
  fail_if_success
    have dtrCheck : ((a + b) * (b + c) * (c + a) ≥ 4 * (a + b + c - 1)) := by rfl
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

def PoolProp_F0667 (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : Prop := (19 ≤ x^2 + y^2 + 12 * x + 6 * y ∧ x^2 + y^2 + 12 * x + 6 * y ≤ 99)
#print axioms PoolProp_F0667
example (x y : ℝ) (h : x^2 + y^2 - 4 * x - 6 * y + 9 = 0) : True := by
  fail_if_success
    have dtrCheck : (19 ≤ x^2 + y^2 + 12 * x + 6 * y ∧ x^2 + y^2 + 12 * x + 6 * y ≤ 99) := by simp
  fail_if_success
    have dtrCheck : (19 ≤ x^2 + y^2 + 12 * x + 6 * y ∧ x^2 + y^2 + 12 * x + 6 * y ≤ 99) := by omega
  fail_if_success
    have dtrCheck : (19 ≤ x^2 + y^2 + 12 * x + 6 * y ∧ x^2 + y^2 + 12 * x + 6 * y ≤ 99) := by linarith
  fail_if_success
    have dtrCheck : (19 ≤ x^2 + y^2 + 12 * x + 6 * y ∧ x^2 + y^2 + 12 * x + 6 * y ≤ 99) := by ring
  fail_if_success
    have dtrCheck : (19 ≤ x^2 + y^2 + 12 * x + 6 * y ∧ x^2 + y^2 + 12 * x + 6 * y ≤ 99) := by norm_num
  fail_if_success
    have dtrCheck : (19 ≤ x^2 + y^2 + 12 * x + 6 * y ∧ x^2 + y^2 + 12 * x + 6 * y ≤ 99) := by nlinarith
  fail_if_success
    have dtrCheck : (19 ≤ x^2 + y^2 + 12 * x + 6 * y ∧ x^2 + y^2 + 12 * x + 6 * y ≤ 99) := by positivity
  fail_if_success
    have dtrCheck : (19 ≤ x^2 + y^2 + 12 * x + 6 * y ∧ x^2 + y^2 + 12 * x + 6 * y ≤ 99) := by rfl
  trivial

def PoolProp_F2339 (x y z : ℝ) : Prop := ((x^2 - y^2) / (2 * x^2 + 1) + (y^2 - z^2) / (2 * y^2 + 1) + (z^2 - x^2) / (2 * z^2 + 1) ≤ 0)
#print axioms PoolProp_F2339
example (x y z : ℝ) : True := by
  fail_if_success
    have dtrCheck : ((x^2 - y^2) / (2 * x^2 + 1) + (y^2 - z^2) / (2 * y^2 + 1) + (z^2 - x^2) / (2 * z^2 + 1) ≤ 0) := by simp
  fail_if_success
    have dtrCheck : ((x^2 - y^2) / (2 * x^2 + 1) + (y^2 - z^2) / (2 * y^2 + 1) + (z^2 - x^2) / (2 * z^2 + 1) ≤ 0) := by omega
  fail_if_success
    have dtrCheck : ((x^2 - y^2) / (2 * x^2 + 1) + (y^2 - z^2) / (2 * y^2 + 1) + (z^2 - x^2) / (2 * z^2 + 1) ≤ 0) := by linarith
  fail_if_success
    have dtrCheck : ((x^2 - y^2) / (2 * x^2 + 1) + (y^2 - z^2) / (2 * y^2 + 1) + (z^2 - x^2) / (2 * z^2 + 1) ≤ 0) := by ring
  fail_if_success
    have dtrCheck : ((x^2 - y^2) / (2 * x^2 + 1) + (y^2 - z^2) / (2 * y^2 + 1) + (z^2 - x^2) / (2 * z^2 + 1) ≤ 0) := by norm_num
  fail_if_success
    have dtrCheck : ((x^2 - y^2) / (2 * x^2 + 1) + (y^2 - z^2) / (2 * y^2 + 1) + (z^2 - x^2) / (2 * z^2 + 1) ≤ 0) := by nlinarith
  fail_if_success
    have dtrCheck : ((x^2 - y^2) / (2 * x^2 + 1) + (y^2 - z^2) / (2 * y^2 + 1) + (z^2 - x^2) / (2 * z^2 + 1) ≤ 0) := by positivity
  fail_if_success
    have dtrCheck : ((x^2 - y^2) / (2 * x^2 + 1) + (y^2 - z^2) / (2 * y^2 + 1) + (z^2 - x^2) / (2 * z^2 + 1) ≤ 0) := by rfl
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

def PoolProp_F1934 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = 1) : Prop := (36 ≤ 1 / a + 4 / b + 9 / c)
#print axioms PoolProp_F1934
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = 1) : True := by
  fail_if_success
    have dtrCheck : (36 ≤ 1 / a + 4 / b + 9 / c) := by simp
  fail_if_success
    have dtrCheck : (36 ≤ 1 / a + 4 / b + 9 / c) := by omega
  fail_if_success
    have dtrCheck : (36 ≤ 1 / a + 4 / b + 9 / c) := by linarith
  fail_if_success
    have dtrCheck : (36 ≤ 1 / a + 4 / b + 9 / c) := by ring
  fail_if_success
    have dtrCheck : (36 ≤ 1 / a + 4 / b + 9 / c) := by norm_num
  fail_if_success
    have dtrCheck : (36 ≤ 1 / a + 4 / b + 9 / c) := by nlinarith
  fail_if_success
    have dtrCheck : (36 ≤ 1 / a + 4 / b + 9 / c) := by positivity
  fail_if_success
    have dtrCheck : (36 ≤ 1 / a + 4 / b + 9 / c) := by rfl
  trivial

def PoolProp_M120  : Prop := (IsLeast {(a^2 + b^2) | (a : ℝ) (b : ℝ) (h : ∃ x, x^4 + a * x^3 + b * x^2 + a * x + 1 = 0)} (4 / 5))
#print axioms PoolProp_M120
example  : True := by
  fail_if_success
    have dtrCheck : (IsLeast {(a^2 + b^2) | (a : ℝ) (b : ℝ) (h : ∃ x, x^4 + a * x^3 + b * x^2 + a * x + 1 = 0)} (4 / 5)) := by simp
  fail_if_success
    have dtrCheck : (IsLeast {(a^2 + b^2) | (a : ℝ) (b : ℝ) (h : ∃ x, x^4 + a * x^3 + b * x^2 + a * x + 1 = 0)} (4 / 5)) := by omega
  fail_if_success
    have dtrCheck : (IsLeast {(a^2 + b^2) | (a : ℝ) (b : ℝ) (h : ∃ x, x^4 + a * x^3 + b * x^2 + a * x + 1 = 0)} (4 / 5)) := by linarith
  fail_if_success
    have dtrCheck : (IsLeast {(a^2 + b^2) | (a : ℝ) (b : ℝ) (h : ∃ x, x^4 + a * x^3 + b * x^2 + a * x + 1 = 0)} (4 / 5)) := by ring
  fail_if_success
    have dtrCheck : (IsLeast {(a^2 + b^2) | (a : ℝ) (b : ℝ) (h : ∃ x, x^4 + a * x^3 + b * x^2 + a * x + 1 = 0)} (4 / 5)) := by norm_num
  fail_if_success
    have dtrCheck : (IsLeast {(a^2 + b^2) | (a : ℝ) (b : ℝ) (h : ∃ x, x^4 + a * x^3 + b * x^2 + a * x + 1 = 0)} (4 / 5)) := by nlinarith
  fail_if_success
    have dtrCheck : (IsLeast {(a^2 + b^2) | (a : ℝ) (b : ℝ) (h : ∃ x, x^4 + a * x^3 + b * x^2 + a * x + 1 = 0)} (4 / 5)) := by positivity
  fail_if_success
    have dtrCheck : (IsLeast {(a^2 + b^2) | (a : ℝ) (b : ℝ) (h : ∃ x, x^4 + a * x^3 + b * x^2 + a * x + 1 = 0)} (4 / 5)) := by rfl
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

def PoolProp_M061  : Prop := (IsGreatest {c : ℝ | ∃ x : ℝ, 2 * x ^ 2 + 5 * x + c = 0} (25 / 8))
#print axioms PoolProp_M061
example  : True := by
  fail_if_success
    have dtrCheck : (IsGreatest {c : ℝ | ∃ x : ℝ, 2 * x ^ 2 + 5 * x + c = 0} (25 / 8)) := by simp
  fail_if_success
    have dtrCheck : (IsGreatest {c : ℝ | ∃ x : ℝ, 2 * x ^ 2 + 5 * x + c = 0} (25 / 8)) := by omega
  fail_if_success
    have dtrCheck : (IsGreatest {c : ℝ | ∃ x : ℝ, 2 * x ^ 2 + 5 * x + c = 0} (25 / 8)) := by linarith
  fail_if_success
    have dtrCheck : (IsGreatest {c : ℝ | ∃ x : ℝ, 2 * x ^ 2 + 5 * x + c = 0} (25 / 8)) := by ring
  fail_if_success
    have dtrCheck : (IsGreatest {c : ℝ | ∃ x : ℝ, 2 * x ^ 2 + 5 * x + c = 0} (25 / 8)) := by norm_num
  fail_if_success
    have dtrCheck : (IsGreatest {c : ℝ | ∃ x : ℝ, 2 * x ^ 2 + 5 * x + c = 0} (25 / 8)) := by nlinarith
  fail_if_success
    have dtrCheck : (IsGreatest {c : ℝ | ∃ x : ℝ, 2 * x ^ 2 + 5 * x + c = 0} (25 / 8)) := by positivity
  fail_if_success
    have dtrCheck : (IsGreatest {c : ℝ | ∃ x : ℝ, 2 * x ^ 2 + 5 * x + c = 0} (25 / 8)) := by rfl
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

def PoolProp_F2060 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : (1 + a) * (1 + b) * (1 + c) = 8) : Prop := (a * b * c ≤ 1)
#print axioms PoolProp_F2060
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : (1 + a) * (1 + b) * (1 + c) = 8) : True := by
  fail_if_success
    have dtrCheck : (a * b * c ≤ 1) := by simp
  fail_if_success
    have dtrCheck : (a * b * c ≤ 1) := by omega
  fail_if_success
    have dtrCheck : (a * b * c ≤ 1) := by linarith
  fail_if_success
    have dtrCheck : (a * b * c ≤ 1) := by ring
  fail_if_success
    have dtrCheck : (a * b * c ≤ 1) := by norm_num
  fail_if_success
    have dtrCheck : (a * b * c ≤ 1) := by nlinarith
  fail_if_success
    have dtrCheck : (a * b * c ≤ 1) := by positivity
  fail_if_success
    have dtrCheck : (a * b * c ≤ 1) := by rfl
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

def PoolProp_M073  : Prop := (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1))
#print axioms PoolProp_M073
example  : True := by
  fail_if_success
    have dtrCheck : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := by simp
  fail_if_success
    have dtrCheck : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := by omega
  fail_if_success
    have dtrCheck : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := by linarith
  fail_if_success
    have dtrCheck : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := by ring
  fail_if_success
    have dtrCheck : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := by norm_num
  fail_if_success
    have dtrCheck : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := by nlinarith
  fail_if_success
    have dtrCheck : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := by positivity
  fail_if_success
    have dtrCheck : (IsLeast {v : ℝ | ∃ x y : ℝ, (x * y - 1) ^ 2 + (x + y) ^ 2 = v} (1)) := by rfl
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

def PoolProp_M041 (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : Prop := (x = (p + q - r))
#print axioms PoolProp_M041
example (p q r x : ℂ) (h₀ : (x - p) * (x - q) = (r - p) * (r - q)) (h₁ : x ≠ r) : True := by
  fail_if_success
    have dtrCheck : (x = (p + q - r)) := by simp
  fail_if_success
    have dtrCheck : (x = (p + q - r)) := by omega
  fail_if_success
    have dtrCheck : (x = (p + q - r)) := by linarith
  fail_if_success
    have dtrCheck : (x = (p + q - r)) := by ring
  fail_if_success
    have dtrCheck : (x = (p + q - r)) := by norm_num
  fail_if_success
    have dtrCheck : (x = (p + q - r)) := by nlinarith
  fail_if_success
    have dtrCheck : (x = (p + q - r)) := by positivity
  fail_if_success
    have dtrCheck : (x = (p + q - r)) := by rfl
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

def PoolProp_F0960 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : Prop := (x^3 / (y^2 + z^2) + y^3 / (z^2 + x^2) + z^3 / (x^2 + y^2) ≥ (x + y + z) / 2)
#print axioms PoolProp_F0960
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : True := by
  fail_if_success
    have dtrCheck : (x^3 / (y^2 + z^2) + y^3 / (z^2 + x^2) + z^3 / (x^2 + y^2) ≥ (x + y + z) / 2) := by simp
  fail_if_success
    have dtrCheck : (x^3 / (y^2 + z^2) + y^3 / (z^2 + x^2) + z^3 / (x^2 + y^2) ≥ (x + y + z) / 2) := by omega
  fail_if_success
    have dtrCheck : (x^3 / (y^2 + z^2) + y^3 / (z^2 + x^2) + z^3 / (x^2 + y^2) ≥ (x + y + z) / 2) := by linarith
  fail_if_success
    have dtrCheck : (x^3 / (y^2 + z^2) + y^3 / (z^2 + x^2) + z^3 / (x^2 + y^2) ≥ (x + y + z) / 2) := by ring
  fail_if_success
    have dtrCheck : (x^3 / (y^2 + z^2) + y^3 / (z^2 + x^2) + z^3 / (x^2 + y^2) ≥ (x + y + z) / 2) := by norm_num
  fail_if_success
    have dtrCheck : (x^3 / (y^2 + z^2) + y^3 / (z^2 + x^2) + z^3 / (x^2 + y^2) ≥ (x + y + z) / 2) := by nlinarith
  fail_if_success
    have dtrCheck : (x^3 / (y^2 + z^2) + y^3 / (z^2 + x^2) + z^3 / (x^2 + y^2) ≥ (x + y + z) / 2) := by positivity
  fail_if_success
    have dtrCheck : (x^3 / (y^2 + z^2) + y^3 / (z^2 + x^2) + z^3 / (x^2 + y^2) ≥ (x + y + z) / 2) := by rfl
  trivial

def PoolProp_F0688 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : Prop := (a + b + c - 3 * (a * b * c) ^ ((1 : ℝ) / 3) ≥ a + b - 2 * Real.sqrt (a * b))
#print axioms PoolProp_F0688
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : True := by
  fail_if_success
    have dtrCheck : (a + b + c - 3 * (a * b * c) ^ ((1 : ℝ) / 3) ≥ a + b - 2 * Real.sqrt (a * b)) := by simp
  fail_if_success
    have dtrCheck : (a + b + c - 3 * (a * b * c) ^ ((1 : ℝ) / 3) ≥ a + b - 2 * Real.sqrt (a * b)) := by omega
  fail_if_success
    have dtrCheck : (a + b + c - 3 * (a * b * c) ^ ((1 : ℝ) / 3) ≥ a + b - 2 * Real.sqrt (a * b)) := by linarith
  fail_if_success
    have dtrCheck : (a + b + c - 3 * (a * b * c) ^ ((1 : ℝ) / 3) ≥ a + b - 2 * Real.sqrt (a * b)) := by ring
  fail_if_success
    have dtrCheck : (a + b + c - 3 * (a * b * c) ^ ((1 : ℝ) / 3) ≥ a + b - 2 * Real.sqrt (a * b)) := by norm_num
  fail_if_success
    have dtrCheck : (a + b + c - 3 * (a * b * c) ^ ((1 : ℝ) / 3) ≥ a + b - 2 * Real.sqrt (a * b)) := by nlinarith
  fail_if_success
    have dtrCheck : (a + b + c - 3 * (a * b * c) ^ ((1 : ℝ) / 3) ≥ a + b - 2 * Real.sqrt (a * b)) := by positivity
  fail_if_success
    have dtrCheck : (a + b + c - 3 * (a * b * c) ^ ((1 : ℝ) / 3) ≥ a + b - 2 * Real.sqrt (a * b)) := by rfl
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

def PoolProp_F2351 (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : Prop := ((a - b) * (b - c) * (a - c) ≤ 2)
#print axioms PoolProp_F2351
example (a b c : ℝ) (h₀ : 0 ≤ a ∧ a ≤ 2) (h₁ : 0 ≤ b ∧ b ≤ 2) (h₂ : 0 ≤ c ∧ c ≤ 2) : True := by
  fail_if_success
    have dtrCheck : ((a - b) * (b - c) * (a - c) ≤ 2) := by simp
  fail_if_success
    have dtrCheck : ((a - b) * (b - c) * (a - c) ≤ 2) := by omega
  fail_if_success
    have dtrCheck : ((a - b) * (b - c) * (a - c) ≤ 2) := by linarith
  fail_if_success
    have dtrCheck : ((a - b) * (b - c) * (a - c) ≤ 2) := by ring
  fail_if_success
    have dtrCheck : ((a - b) * (b - c) * (a - c) ≤ 2) := by norm_num
  fail_if_success
    have dtrCheck : ((a - b) * (b - c) * (a - c) ≤ 2) := by nlinarith
  fail_if_success
    have dtrCheck : ((a - b) * (b - c) * (a - c) ≤ 2) := by positivity
  fail_if_success
    have dtrCheck : ((a - b) * (b - c) * (a - c) ≤ 2) := by rfl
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

def PoolProp_M021 (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : Prop := (S.card = (11))
#print axioms PoolProp_M021
example (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : True := by
  fail_if_success
    have dtrCheck : (S.card = (11)) := by simp
  fail_if_success
    have dtrCheck : (S.card = (11)) := by omega
  fail_if_success
    have dtrCheck : (S.card = (11)) := by linarith
  fail_if_success
    have dtrCheck : (S.card = (11)) := by ring
  fail_if_success
    have dtrCheck : (S.card = (11)) := by norm_num
  fail_if_success
    have dtrCheck : (S.card = (11)) := by nlinarith
  fail_if_success
    have dtrCheck : (S.card = (11)) := by positivity
  fail_if_success
    have dtrCheck : (S.card = (11)) := by rfl
  trivial

def PoolProp_F2742 {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : Prop := (S.card ≤ 2)
#print axioms PoolProp_F2742
example {S : Finset ℕ} (hS : ∀ m ∈ S, ∀ n ∈ S, ∃ k, m + n = 2 ^ k) : True := by
  fail_if_success
    have dtrCheck : (S.card ≤ 2) := by simp
  fail_if_success
    have dtrCheck : (S.card ≤ 2) := by omega
  fail_if_success
    have dtrCheck : (S.card ≤ 2) := by linarith
  fail_if_success
    have dtrCheck : (S.card ≤ 2) := by ring
  fail_if_success
    have dtrCheck : (S.card ≤ 2) := by norm_num
  fail_if_success
    have dtrCheck : (S.card ≤ 2) := by nlinarith
  fail_if_success
    have dtrCheck : (S.card ≤ 2) := by positivity
  fail_if_success
    have dtrCheck : (S.card ≤ 2) := by rfl
  trivial

def PoolProp_F3576 (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : Prop := (a 2004 = -2 ^ 1002)
#print axioms PoolProp_F3576
example (a : ℕ → ℝ) (h₁ : a 1 = 1) (h₂ : a 2 = 0) (h₃ : ∀ n ≥ 1, a (n + 1) = a n + a (n + 2) / 2) : True := by
  fail_if_success
    have dtrCheck : (a 2004 = -2 ^ 1002) := by simp
  fail_if_success
    have dtrCheck : (a 2004 = -2 ^ 1002) := by omega
  fail_if_success
    have dtrCheck : (a 2004 = -2 ^ 1002) := by linarith
  fail_if_success
    have dtrCheck : (a 2004 = -2 ^ 1002) := by ring
  fail_if_success
    have dtrCheck : (a 2004 = -2 ^ 1002) := by norm_num
  fail_if_success
    have dtrCheck : (a 2004 = -2 ^ 1002) := by nlinarith
  fail_if_success
    have dtrCheck : (a 2004 = -2 ^ 1002) := by positivity
  fail_if_success
    have dtrCheck : (a 2004 = -2 ^ 1002) := by rfl
  trivial

def PoolProp_F1517 (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : Prop := (n = 13)
#print axioms PoolProp_F1517
example (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : True := by
  fail_if_success
    have dtrCheck : (n = 13) := by simp
  fail_if_success
    have dtrCheck : (n = 13) := by omega
  fail_if_success
    have dtrCheck : (n = 13) := by linarith
  fail_if_success
    have dtrCheck : (n = 13) := by ring
  fail_if_success
    have dtrCheck : (n = 13) := by norm_num
  fail_if_success
    have dtrCheck : (n = 13) := by nlinarith
  fail_if_success
    have dtrCheck : (n = 13) := by positivity
  fail_if_success
    have dtrCheck : (n = 13) := by rfl
  trivial

def PoolProp_M188  : Prop := (IsLeast {n : ℕ | ∃ a : Fin n → ℝ, (∀ n, abs (a n) < 1) ∧ ∑ k, abs (a k) = 19 + abs (∑ k, a k)} (20))
#print axioms PoolProp_M188
example  : True := by
  fail_if_success
    have dtrCheck : (IsLeast {n : ℕ | ∃ a : Fin n → ℝ, (∀ n, abs (a n) < 1) ∧ ∑ k, abs (a k) = 19 + abs (∑ k, a k)} (20)) := by simp
  fail_if_success
    have dtrCheck : (IsLeast {n : ℕ | ∃ a : Fin n → ℝ, (∀ n, abs (a n) < 1) ∧ ∑ k, abs (a k) = 19 + abs (∑ k, a k)} (20)) := by omega
  fail_if_success
    have dtrCheck : (IsLeast {n : ℕ | ∃ a : Fin n → ℝ, (∀ n, abs (a n) < 1) ∧ ∑ k, abs (a k) = 19 + abs (∑ k, a k)} (20)) := by linarith
  fail_if_success
    have dtrCheck : (IsLeast {n : ℕ | ∃ a : Fin n → ℝ, (∀ n, abs (a n) < 1) ∧ ∑ k, abs (a k) = 19 + abs (∑ k, a k)} (20)) := by ring
  fail_if_success
    have dtrCheck : (IsLeast {n : ℕ | ∃ a : Fin n → ℝ, (∀ n, abs (a n) < 1) ∧ ∑ k, abs (a k) = 19 + abs (∑ k, a k)} (20)) := by norm_num
  fail_if_success
    have dtrCheck : (IsLeast {n : ℕ | ∃ a : Fin n → ℝ, (∀ n, abs (a n) < 1) ∧ ∑ k, abs (a k) = 19 + abs (∑ k, a k)} (20)) := by nlinarith
  fail_if_success
    have dtrCheck : (IsLeast {n : ℕ | ∃ a : Fin n → ℝ, (∀ n, abs (a n) < 1) ∧ ∑ k, abs (a k) = 19 + abs (∑ k, a k)} (20)) := by positivity
  fail_if_success
    have dtrCheck : (IsLeast {n : ℕ | ∃ a : Fin n → ℝ, (∀ n, abs (a n) < 1) ∧ ∑ k, abs (a k) = 19 + abs (∑ k, a k)} (20)) := by rfl
  trivial

def PoolProp_F4585 (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : Prop := (∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1)
#print axioms PoolProp_F4585
example (a : ℕ → ℤ) (ha1 : a 1 = 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 + a n + 1) : True := by
  fail_if_success
    have dtrCheck : (∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1) := by simp
  fail_if_success
    have dtrCheck : (∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1) := by omega
  fail_if_success
    have dtrCheck : (∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1) := by linarith
  fail_if_success
    have dtrCheck : (∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1) := by ring
  fail_if_success
    have dtrCheck : (∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1) := by norm_num
  fail_if_success
    have dtrCheck : (∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1) := by nlinarith
  fail_if_success
    have dtrCheck : (∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1) := by positivity
  fail_if_success
    have dtrCheck : (∀ n ≥ 1, a n ^ 2 + 1 ∣ a (n + 1) ^ 2 + 1) := by rfl
  trivial

def PoolProp_F0917 (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : Prop := (a ^ n / ∑ i ∈ Finset.range (2 * n + 1), a ^ i < 1 / (2 * n))
#print axioms PoolProp_F0917
example (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : True := by
  fail_if_success
    have dtrCheck : (a ^ n / ∑ i ∈ Finset.range (2 * n + 1), a ^ i < 1 / (2 * n)) := by simp
  fail_if_success
    have dtrCheck : (a ^ n / ∑ i ∈ Finset.range (2 * n + 1), a ^ i < 1 / (2 * n)) := by omega
  fail_if_success
    have dtrCheck : (a ^ n / ∑ i ∈ Finset.range (2 * n + 1), a ^ i < 1 / (2 * n)) := by linarith
  fail_if_success
    have dtrCheck : (a ^ n / ∑ i ∈ Finset.range (2 * n + 1), a ^ i < 1 / (2 * n)) := by ring
  fail_if_success
    have dtrCheck : (a ^ n / ∑ i ∈ Finset.range (2 * n + 1), a ^ i < 1 / (2 * n)) := by norm_num
  fail_if_success
    have dtrCheck : (a ^ n / ∑ i ∈ Finset.range (2 * n + 1), a ^ i < 1 / (2 * n)) := by nlinarith
  fail_if_success
    have dtrCheck : (a ^ n / ∑ i ∈ Finset.range (2 * n + 1), a ^ i < 1 / (2 * n)) := by positivity
  fail_if_success
    have dtrCheck : (a ^ n / ∑ i ∈ Finset.range (2 * n + 1), a ^ i < 1 / (2 * n)) := by rfl
  trivial

def PoolProp_F0129 (n : ℕ) (hn : 0 < n) : Prop := (∃ k, ∀ i ∈ Finset.range n, ∃ m, 1 < m ∧ m^2 ∣ (k + i))
#print axioms PoolProp_F0129
example (n : ℕ) (hn : 0 < n) : True := by
  fail_if_success
    have dtrCheck : (∃ k, ∀ i ∈ Finset.range n, ∃ m, 1 < m ∧ m^2 ∣ (k + i)) := by simp
  fail_if_success
    have dtrCheck : (∃ k, ∀ i ∈ Finset.range n, ∃ m, 1 < m ∧ m^2 ∣ (k + i)) := by omega
  fail_if_success
    have dtrCheck : (∃ k, ∀ i ∈ Finset.range n, ∃ m, 1 < m ∧ m^2 ∣ (k + i)) := by linarith
  fail_if_success
    have dtrCheck : (∃ k, ∀ i ∈ Finset.range n, ∃ m, 1 < m ∧ m^2 ∣ (k + i)) := by ring
  fail_if_success
    have dtrCheck : (∃ k, ∀ i ∈ Finset.range n, ∃ m, 1 < m ∧ m^2 ∣ (k + i)) := by norm_num
  fail_if_success
    have dtrCheck : (∃ k, ∀ i ∈ Finset.range n, ∃ m, 1 < m ∧ m^2 ∣ (k + i)) := by nlinarith
  fail_if_success
    have dtrCheck : (∃ k, ∀ i ∈ Finset.range n, ∃ m, 1 < m ∧ m^2 ∣ (k + i)) := by positivity
  fail_if_success
    have dtrCheck : (∃ k, ∀ i ∈ Finset.range n, ∃ m, 1 < m ∧ m^2 ∣ (k + i)) := by rfl
  trivial

def PoolProp_F1097 (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : Prop := (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ IsSquare (m * n))
#print axioms PoolProp_F1097
example (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : True := by
  fail_if_success
    have dtrCheck : (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ IsSquare (m * n)) := by simp
  fail_if_success
    have dtrCheck : (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ IsSquare (m * n)) := by omega
  fail_if_success
    have dtrCheck : (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ IsSquare (m * n)) := by linarith
  fail_if_success
    have dtrCheck : (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ IsSquare (m * n)) := by ring
  fail_if_success
    have dtrCheck : (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ IsSquare (m * n)) := by norm_num
  fail_if_success
    have dtrCheck : (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ IsSquare (m * n)) := by nlinarith
  fail_if_success
    have dtrCheck : (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ IsSquare (m * n)) := by positivity
  fail_if_success
    have dtrCheck : (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ IsSquare (m * n)) := by rfl
  trivial

def PoolProp_F0032 (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : Prop := (∀ n, 0 < n → x n > 1)
#print axioms PoolProp_F0032
example (a : ℝ) (ha : 0 < a ∧ a < 1) (x : ℕ → ℝ) (hx0 : x 0 = 1) (hxn : ∀ n, x (n + 1) = 1 / x n + a) : True := by
  fail_if_success
    have dtrCheck : (∀ n, 0 < n → x n > 1) := by simp
  fail_if_success
    have dtrCheck : (∀ n, 0 < n → x n > 1) := by omega
  fail_if_success
    have dtrCheck : (∀ n, 0 < n → x n > 1) := by linarith
  fail_if_success
    have dtrCheck : (∀ n, 0 < n → x n > 1) := by ring
  fail_if_success
    have dtrCheck : (∀ n, 0 < n → x n > 1) := by norm_num
  fail_if_success
    have dtrCheck : (∀ n, 0 < n → x n > 1) := by nlinarith
  fail_if_success
    have dtrCheck : (∀ n, 0 < n → x n > 1) := by positivity
  fail_if_success
    have dtrCheck : (∀ n, 0 < n → x n > 1) := by rfl
  trivial

def PoolProp_F0149 (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : Prop := (∃ B ⊆ A, B.card > n / 3 ∧ ∀ x ∈ B, ∀ y ∈ B, x + y ∉ B)
#print axioms PoolProp_F0149
example (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : True := by
  fail_if_success
    have dtrCheck : (∃ B ⊆ A, B.card > n / 3 ∧ ∀ x ∈ B, ∀ y ∈ B, x + y ∉ B) := by simp
  fail_if_success
    have dtrCheck : (∃ B ⊆ A, B.card > n / 3 ∧ ∀ x ∈ B, ∀ y ∈ B, x + y ∉ B) := by omega
  fail_if_success
    have dtrCheck : (∃ B ⊆ A, B.card > n / 3 ∧ ∀ x ∈ B, ∀ y ∈ B, x + y ∉ B) := by linarith
  fail_if_success
    have dtrCheck : (∃ B ⊆ A, B.card > n / 3 ∧ ∀ x ∈ B, ∀ y ∈ B, x + y ∉ B) := by ring
  fail_if_success
    have dtrCheck : (∃ B ⊆ A, B.card > n / 3 ∧ ∀ x ∈ B, ∀ y ∈ B, x + y ∉ B) := by norm_num
  fail_if_success
    have dtrCheck : (∃ B ⊆ A, B.card > n / 3 ∧ ∀ x ∈ B, ∀ y ∈ B, x + y ∉ B) := by nlinarith
  fail_if_success
    have dtrCheck : (∃ B ⊆ A, B.card > n / 3 ∧ ∀ x ∈ B, ∀ y ∈ B, x + y ∉ B) := by positivity
  fail_if_success
    have dtrCheck : (∃ B ⊆ A, B.card > n / 3 ∧ ∀ x ∈ B, ∀ y ∈ B, x + y ∉ B) := by rfl
  trivial

def PoolProp_F4841 (S : Finset ℕ) (hS : ∀ n, n ∈ S ↔ n ∣ (n ^ 2 + n + 2)) : Prop := (∑ᶠ n ∈ S, n = 3)
#print axioms PoolProp_F4841
example (S : Finset ℕ) (hS : ∀ n, n ∈ S ↔ n ∣ (n ^ 2 + n + 2)) : True := by
  fail_if_success
    have dtrCheck : (∑ᶠ n ∈ S, n = 3) := by simp
  fail_if_success
    have dtrCheck : (∑ᶠ n ∈ S, n = 3) := by omega
  fail_if_success
    have dtrCheck : (∑ᶠ n ∈ S, n = 3) := by linarith
  fail_if_success
    have dtrCheck : (∑ᶠ n ∈ S, n = 3) := by ring
  fail_if_success
    have dtrCheck : (∑ᶠ n ∈ S, n = 3) := by norm_num
  fail_if_success
    have dtrCheck : (∑ᶠ n ∈ S, n = 3) := by nlinarith
  fail_if_success
    have dtrCheck : (∑ᶠ n ∈ S, n = 3) := by positivity
  fail_if_success
    have dtrCheck : (∑ᶠ n ∈ S, n = 3) := by rfl
  trivial

def PoolProp_M011 (a : ℕ → ℚ) (h₀ : a 1 = 1) (h₁ : a 2 = 3 / 7) (h₂ : ∀ n ≥ 3, a n = a (n - 2 : ℕ) * a (n - 1 : ℕ) / (2 * a (n - 2 : ℕ) - a (n - 1 : ℕ))) : Prop := (↑(a 2019).den + (a 2019).num = (8078))
#print axioms PoolProp_M011
example (a : ℕ → ℚ) (h₀ : a 1 = 1) (h₁ : a 2 = 3 / 7) (h₂ : ∀ n ≥ 3, a n = a (n - 2 : ℕ) * a (n - 1 : ℕ) / (2 * a (n - 2 : ℕ) - a (n - 1 : ℕ))) : True := by
  fail_if_success
    have dtrCheck : (↑(a 2019).den + (a 2019).num = (8078)) := by simp
  fail_if_success
    have dtrCheck : (↑(a 2019).den + (a 2019).num = (8078)) := by omega
  fail_if_success
    have dtrCheck : (↑(a 2019).den + (a 2019).num = (8078)) := by linarith
  fail_if_success
    have dtrCheck : (↑(a 2019).den + (a 2019).num = (8078)) := by ring
  fail_if_success
    have dtrCheck : (↑(a 2019).den + (a 2019).num = (8078)) := by norm_num
  fail_if_success
    have dtrCheck : (↑(a 2019).den + (a 2019).num = (8078)) := by nlinarith
  fail_if_success
    have dtrCheck : (↑(a 2019).den + (a 2019).num = (8078)) := by positivity
  fail_if_success
    have dtrCheck : (↑(a 2019).den + (a 2019).num = (8078)) := by rfl
  trivial

def PoolProp_F5203 (n k : ℕ) (h₀ : 0 < n) (h₁ : 0 < k) : Prop := ({x | x ∈ Finset.Icc 1 n ∧ k ∣ x}.ncard = ⌊(n / k : ℝ)⌋)
#print axioms PoolProp_F5203
example (n k : ℕ) (h₀ : 0 < n) (h₁ : 0 < k) : True := by
  fail_if_success
    have dtrCheck : ({x | x ∈ Finset.Icc 1 n ∧ k ∣ x}.ncard = ⌊(n / k : ℝ)⌋) := by simp
  fail_if_success
    have dtrCheck : ({x | x ∈ Finset.Icc 1 n ∧ k ∣ x}.ncard = ⌊(n / k : ℝ)⌋) := by omega
  fail_if_success
    have dtrCheck : ({x | x ∈ Finset.Icc 1 n ∧ k ∣ x}.ncard = ⌊(n / k : ℝ)⌋) := by linarith
  fail_if_success
    have dtrCheck : ({x | x ∈ Finset.Icc 1 n ∧ k ∣ x}.ncard = ⌊(n / k : ℝ)⌋) := by ring
  fail_if_success
    have dtrCheck : ({x | x ∈ Finset.Icc 1 n ∧ k ∣ x}.ncard = ⌊(n / k : ℝ)⌋) := by norm_num
  fail_if_success
    have dtrCheck : ({x | x ∈ Finset.Icc 1 n ∧ k ∣ x}.ncard = ⌊(n / k : ℝ)⌋) := by nlinarith
  fail_if_success
    have dtrCheck : ({x | x ∈ Finset.Icc 1 n ∧ k ∣ x}.ncard = ⌊(n / k : ℝ)⌋) := by positivity
  fail_if_success
    have dtrCheck : ({x | x ∈ Finset.Icc 1 n ∧ k ∣ x}.ncard = ⌊(n / k : ℝ)⌋) := by rfl
  trivial

def PoolProp_F1387 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : Prop := (∑ k ∈ Finset.range q, ⌊(k * p / q : ℝ)⌋ = ((p - 1) * (q - 1)) / 2)
#print axioms PoolProp_F1387
example (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : True := by
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.range q, ⌊(k * p / q : ℝ)⌋ = ((p - 1) * (q - 1)) / 2) := by simp
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.range q, ⌊(k * p / q : ℝ)⌋ = ((p - 1) * (q - 1)) / 2) := by omega
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.range q, ⌊(k * p / q : ℝ)⌋ = ((p - 1) * (q - 1)) / 2) := by linarith
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.range q, ⌊(k * p / q : ℝ)⌋ = ((p - 1) * (q - 1)) / 2) := by ring
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.range q, ⌊(k * p / q : ℝ)⌋ = ((p - 1) * (q - 1)) / 2) := by norm_num
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.range q, ⌊(k * p / q : ℝ)⌋ = ((p - 1) * (q - 1)) / 2) := by nlinarith
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.range q, ⌊(k * p / q : ℝ)⌋ = ((p - 1) * (q - 1)) / 2) := by positivity
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.range q, ⌊(k * p / q : ℝ)⌋ = ((p - 1) * (q - 1)) / 2) := by rfl
  trivial

def PoolProp_F2307 (a : ℕ → ℝ) (h₀ : a 0 = 2) (h₁ : ∀ n, a (n + 1) = a n / (1 + a n)) : Prop := (a 2012 = 2 / 4025)
#print axioms PoolProp_F2307
example (a : ℕ → ℝ) (h₀ : a 0 = 2) (h₁ : ∀ n, a (n + 1) = a n / (1 + a n)) : True := by
  fail_if_success
    have dtrCheck : (a 2012 = 2 / 4025) := by simp
  fail_if_success
    have dtrCheck : (a 2012 = 2 / 4025) := by omega
  fail_if_success
    have dtrCheck : (a 2012 = 2 / 4025) := by linarith
  fail_if_success
    have dtrCheck : (a 2012 = 2 / 4025) := by ring
  fail_if_success
    have dtrCheck : (a 2012 = 2 / 4025) := by norm_num
  fail_if_success
    have dtrCheck : (a 2012 = 2 / 4025) := by nlinarith
  fail_if_success
    have dtrCheck : (a 2012 = 2 / 4025) := by positivity
  fail_if_success
    have dtrCheck : (a 2012 = 2 / 4025) := by rfl
  trivial

def PoolProp_F1084 (P : Finset (ℝ × ℝ)) (hP : P.card = 4) (hP1 : ∀ p ∈ P, p.1^2 + p.2^2 = 36) (hP2 : ∀ p ∈ P, p.2 = p.1^2 - 7) : Prop := (∑ p ∈ P, p.1^2 = 26)
#print axioms PoolProp_F1084
example (P : Finset (ℝ × ℝ)) (hP : P.card = 4) (hP1 : ∀ p ∈ P, p.1^2 + p.2^2 = 36) (hP2 : ∀ p ∈ P, p.2 = p.1^2 - 7) : True := by
  fail_if_success
    have dtrCheck : (∑ p ∈ P, p.1^2 = 26) := by simp
  fail_if_success
    have dtrCheck : (∑ p ∈ P, p.1^2 = 26) := by omega
  fail_if_success
    have dtrCheck : (∑ p ∈ P, p.1^2 = 26) := by linarith
  fail_if_success
    have dtrCheck : (∑ p ∈ P, p.1^2 = 26) := by ring
  fail_if_success
    have dtrCheck : (∑ p ∈ P, p.1^2 = 26) := by norm_num
  fail_if_success
    have dtrCheck : (∑ p ∈ P, p.1^2 = 26) := by nlinarith
  fail_if_success
    have dtrCheck : (∑ p ∈ P, p.1^2 = 26) := by positivity
  fail_if_success
    have dtrCheck : (∑ p ∈ P, p.1^2 = 26) := by rfl
  trivial

def PoolProp_F0007 (n : ℕ) (hn : 2 < n) : Prop := (n ∣ ∑ i ∈ Finset.Icc 1 n, if Nat.Coprime i n then i^3 else 0)
#print axioms PoolProp_F0007
example (n : ℕ) (hn : 2 < n) : True := by
  fail_if_success
    have dtrCheck : (n ∣ ∑ i ∈ Finset.Icc 1 n, if Nat.Coprime i n then i^3 else 0) := by simp
  fail_if_success
    have dtrCheck : (n ∣ ∑ i ∈ Finset.Icc 1 n, if Nat.Coprime i n then i^3 else 0) := by omega
  fail_if_success
    have dtrCheck : (n ∣ ∑ i ∈ Finset.Icc 1 n, if Nat.Coprime i n then i^3 else 0) := by linarith
  fail_if_success
    have dtrCheck : (n ∣ ∑ i ∈ Finset.Icc 1 n, if Nat.Coprime i n then i^3 else 0) := by ring
  fail_if_success
    have dtrCheck : (n ∣ ∑ i ∈ Finset.Icc 1 n, if Nat.Coprime i n then i^3 else 0) := by norm_num
  fail_if_success
    have dtrCheck : (n ∣ ∑ i ∈ Finset.Icc 1 n, if Nat.Coprime i n then i^3 else 0) := by nlinarith
  fail_if_success
    have dtrCheck : (n ∣ ∑ i ∈ Finset.Icc 1 n, if Nat.Coprime i n then i^3 else 0) := by positivity
  fail_if_success
    have dtrCheck : (n ∣ ∑ i ∈ Finset.Icc 1 n, if Nat.Coprime i n then i^3 else 0) := by rfl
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

def PoolProp_F3325 (n : ℕ) (hn : 3 ≤ n) : Prop := (∃ m, ∃ s : Finset ℕ, s.card = n ∧ m^3 = ∑ i ∈ s, i^3)
#print axioms PoolProp_F3325
example (n : ℕ) (hn : 3 ≤ n) : True := by
  fail_if_success
    have dtrCheck : (∃ m, ∃ s : Finset ℕ, s.card = n ∧ m^3 = ∑ i ∈ s, i^3) := by simp
  fail_if_success
    have dtrCheck : (∃ m, ∃ s : Finset ℕ, s.card = n ∧ m^3 = ∑ i ∈ s, i^3) := by omega
  fail_if_success
    have dtrCheck : (∃ m, ∃ s : Finset ℕ, s.card = n ∧ m^3 = ∑ i ∈ s, i^3) := by linarith
  fail_if_success
    have dtrCheck : (∃ m, ∃ s : Finset ℕ, s.card = n ∧ m^3 = ∑ i ∈ s, i^3) := by ring
  fail_if_success
    have dtrCheck : (∃ m, ∃ s : Finset ℕ, s.card = n ∧ m^3 = ∑ i ∈ s, i^3) := by norm_num
  fail_if_success
    have dtrCheck : (∃ m, ∃ s : Finset ℕ, s.card = n ∧ m^3 = ∑ i ∈ s, i^3) := by nlinarith
  fail_if_success
    have dtrCheck : (∃ m, ∃ s : Finset ℕ, s.card = n ∧ m^3 = ∑ i ∈ s, i^3) := by positivity
  fail_if_success
    have dtrCheck : (∃ m, ∃ s : Finset ℕ, s.card = n ∧ m^3 = ∑ i ∈ s, i^3) := by rfl
  trivial

def PoolProp_F0108 (n : ℕ) (hn : n > 0) : Prop := (∃ a b, a > 0 ∧ b > 0 ∧ a - b = n ∧ (Nat.primeFactors a).card = (Nat.primeFactors b).card)
#print axioms PoolProp_F0108
example (n : ℕ) (hn : n > 0) : True := by
  fail_if_success
    have dtrCheck : (∃ a b, a > 0 ∧ b > 0 ∧ a - b = n ∧ (Nat.primeFactors a).card = (Nat.primeFactors b).card) := by simp
  fail_if_success
    have dtrCheck : (∃ a b, a > 0 ∧ b > 0 ∧ a - b = n ∧ (Nat.primeFactors a).card = (Nat.primeFactors b).card) := by omega
  fail_if_success
    have dtrCheck : (∃ a b, a > 0 ∧ b > 0 ∧ a - b = n ∧ (Nat.primeFactors a).card = (Nat.primeFactors b).card) := by linarith
  fail_if_success
    have dtrCheck : (∃ a b, a > 0 ∧ b > 0 ∧ a - b = n ∧ (Nat.primeFactors a).card = (Nat.primeFactors b).card) := by ring
  fail_if_success
    have dtrCheck : (∃ a b, a > 0 ∧ b > 0 ∧ a - b = n ∧ (Nat.primeFactors a).card = (Nat.primeFactors b).card) := by norm_num
  fail_if_success
    have dtrCheck : (∃ a b, a > 0 ∧ b > 0 ∧ a - b = n ∧ (Nat.primeFactors a).card = (Nat.primeFactors b).card) := by nlinarith
  fail_if_success
    have dtrCheck : (∃ a b, a > 0 ∧ b > 0 ∧ a - b = n ∧ (Nat.primeFactors a).card = (Nat.primeFactors b).card) := by positivity
  fail_if_success
    have dtrCheck : (∃ a b, a > 0 ∧ b > 0 ∧ a - b = n ∧ (Nat.primeFactors a).card = (Nat.primeFactors b).card) := by rfl
  trivial

def PoolProp_F3874 (n : ℕ) : Prop := (∑ i ∈ Finset.Icc 1 (n - 1), i * (i + 1) = (n - 1) * n * (n + 1) / 3)
#print axioms PoolProp_F3874
example (n : ℕ) : True := by
  fail_if_success
    have dtrCheck : (∑ i ∈ Finset.Icc 1 (n - 1), i * (i + 1) = (n - 1) * n * (n + 1) / 3) := by simp
  fail_if_success
    have dtrCheck : (∑ i ∈ Finset.Icc 1 (n - 1), i * (i + 1) = (n - 1) * n * (n + 1) / 3) := by omega
  fail_if_success
    have dtrCheck : (∑ i ∈ Finset.Icc 1 (n - 1), i * (i + 1) = (n - 1) * n * (n + 1) / 3) := by linarith
  fail_if_success
    have dtrCheck : (∑ i ∈ Finset.Icc 1 (n - 1), i * (i + 1) = (n - 1) * n * (n + 1) / 3) := by ring
  fail_if_success
    have dtrCheck : (∑ i ∈ Finset.Icc 1 (n - 1), i * (i + 1) = (n - 1) * n * (n + 1) / 3) := by norm_num
  fail_if_success
    have dtrCheck : (∑ i ∈ Finset.Icc 1 (n - 1), i * (i + 1) = (n - 1) * n * (n + 1) / 3) := by nlinarith
  fail_if_success
    have dtrCheck : (∑ i ∈ Finset.Icc 1 (n - 1), i * (i + 1) = (n - 1) * n * (n + 1) / 3) := by positivity
  fail_if_success
    have dtrCheck : (∑ i ∈ Finset.Icc 1 (n - 1), i * (i + 1) = (n - 1) * n * (n + 1) / 3) := by rfl
  trivial

def PoolProp_M084 (n : ℕ) (a : ℕ → ℕ) (h₀ : Function.Injective a) (h₁ : a 0 = 0) (h₂ : 0 < n) : Prop := (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k ≤ ∑ k ∈ Finset.Icc 1 n, (a k / k ^ 2 : ℝ))
#print axioms PoolProp_M084
example (n : ℕ) (a : ℕ → ℕ) (h₀ : Function.Injective a) (h₁ : a 0 = 0) (h₂ : 0 < n) : True := by
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k ≤ ∑ k ∈ Finset.Icc 1 n, (a k / k ^ 2 : ℝ)) := by simp
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k ≤ ∑ k ∈ Finset.Icc 1 n, (a k / k ^ 2 : ℝ)) := by omega
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k ≤ ∑ k ∈ Finset.Icc 1 n, (a k / k ^ 2 : ℝ)) := by linarith
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k ≤ ∑ k ∈ Finset.Icc 1 n, (a k / k ^ 2 : ℝ)) := by ring
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k ≤ ∑ k ∈ Finset.Icc 1 n, (a k / k ^ 2 : ℝ)) := by norm_num
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k ≤ ∑ k ∈ Finset.Icc 1 n, (a k / k ^ 2 : ℝ)) := by nlinarith
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k ≤ ∑ k ∈ Finset.Icc 1 n, (a k / k ^ 2 : ℝ)) := by positivity
  fail_if_success
    have dtrCheck : (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k ≤ ∑ k ∈ Finset.Icc 1 n, (a k / k ^ 2 : ℝ)) := by rfl
  trivial

def PoolProp_M115 (n : ℕ) (h₀ : 0 < n) (h₁ : Finset.card (Nat.divisors (2 * n)) = 28) (h₂ : Finset.card (Nat.divisors (3 * n)) = 30) : Prop := (Finset.card (Nat.divisors (6 * n)) = (35))
#print axioms PoolProp_M115
example (n : ℕ) (h₀ : 0 < n) (h₁ : Finset.card (Nat.divisors (2 * n)) = 28) (h₂ : Finset.card (Nat.divisors (3 * n)) = 30) : True := by
  fail_if_success
    have dtrCheck : (Finset.card (Nat.divisors (6 * n)) = (35)) := by simp
  fail_if_success
    have dtrCheck : (Finset.card (Nat.divisors (6 * n)) = (35)) := by omega
  fail_if_success
    have dtrCheck : (Finset.card (Nat.divisors (6 * n)) = (35)) := by linarith
  fail_if_success
    have dtrCheck : (Finset.card (Nat.divisors (6 * n)) = (35)) := by ring
  fail_if_success
    have dtrCheck : (Finset.card (Nat.divisors (6 * n)) = (35)) := by norm_num
  fail_if_success
    have dtrCheck : (Finset.card (Nat.divisors (6 * n)) = (35)) := by nlinarith
  fail_if_success
    have dtrCheck : (Finset.card (Nat.divisors (6 * n)) = (35)) := by positivity
  fail_if_success
    have dtrCheck : (Finset.card (Nat.divisors (6 * n)) = (35)) := by rfl
  trivial

def PoolProp_F5223 (n : ℕ) (hn : n ≥ 6) : Prop := (Nat.choose n 6 * Nat.choose 6 2 * Nat.choose 4 2 * Nat.choose 2 2 / 6 = Nat.factorial n / (48 * Nat.factorial (n - 6)))
#print axioms PoolProp_F5223
example (n : ℕ) (hn : n ≥ 6) : True := by
  fail_if_success
    have dtrCheck : (Nat.choose n 6 * Nat.choose 6 2 * Nat.choose 4 2 * Nat.choose 2 2 / 6 = Nat.factorial n / (48 * Nat.factorial (n - 6))) := by simp
  fail_if_success
    have dtrCheck : (Nat.choose n 6 * Nat.choose 6 2 * Nat.choose 4 2 * Nat.choose 2 2 / 6 = Nat.factorial n / (48 * Nat.factorial (n - 6))) := by omega
  fail_if_success
    have dtrCheck : (Nat.choose n 6 * Nat.choose 6 2 * Nat.choose 4 2 * Nat.choose 2 2 / 6 = Nat.factorial n / (48 * Nat.factorial (n - 6))) := by linarith
  fail_if_success
    have dtrCheck : (Nat.choose n 6 * Nat.choose 6 2 * Nat.choose 4 2 * Nat.choose 2 2 / 6 = Nat.factorial n / (48 * Nat.factorial (n - 6))) := by ring
  fail_if_success
    have dtrCheck : (Nat.choose n 6 * Nat.choose 6 2 * Nat.choose 4 2 * Nat.choose 2 2 / 6 = Nat.factorial n / (48 * Nat.factorial (n - 6))) := by norm_num
  fail_if_success
    have dtrCheck : (Nat.choose n 6 * Nat.choose 6 2 * Nat.choose 4 2 * Nat.choose 2 2 / 6 = Nat.factorial n / (48 * Nat.factorial (n - 6))) := by nlinarith
  fail_if_success
    have dtrCheck : (Nat.choose n 6 * Nat.choose 6 2 * Nat.choose 4 2 * Nat.choose 2 2 / 6 = Nat.factorial n / (48 * Nat.factorial (n - 6))) := by positivity
  fail_if_success
    have dtrCheck : (Nat.choose n 6 * Nat.choose 6 2 * Nat.choose 4 2 * Nat.choose 2 2 / 6 = Nat.factorial n / (48 * Nat.factorial (n - 6))) := by rfl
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

def PoolProp_F0025 (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : Prop := (∃ i j, i < j ∧ a j - a i < ((1 + a i) * (1 + a j)) / 2010)
#print axioms PoolProp_F0025
example (a : Fin 2011 → ℝ) (ha : StrictMono a) (ha' : ∀ i, 0 < a i) : True := by
  fail_if_success
    have dtrCheck : (∃ i j, i < j ∧ a j - a i < ((1 + a i) * (1 + a j)) / 2010) := by simp
  fail_if_success
    have dtrCheck : (∃ i j, i < j ∧ a j - a i < ((1 + a i) * (1 + a j)) / 2010) := by omega
  fail_if_success
    have dtrCheck : (∃ i j, i < j ∧ a j - a i < ((1 + a i) * (1 + a j)) / 2010) := by linarith
  fail_if_success
    have dtrCheck : (∃ i j, i < j ∧ a j - a i < ((1 + a i) * (1 + a j)) / 2010) := by ring
  fail_if_success
    have dtrCheck : (∃ i j, i < j ∧ a j - a i < ((1 + a i) * (1 + a j)) / 2010) := by norm_num
  fail_if_success
    have dtrCheck : (∃ i j, i < j ∧ a j - a i < ((1 + a i) * (1 + a j)) / 2010) := by nlinarith
  fail_if_success
    have dtrCheck : (∃ i j, i < j ∧ a j - a i < ((1 + a i) * (1 + a j)) / 2010) := by positivity
  fail_if_success
    have dtrCheck : (∃ i j, i < j ∧ a j - a i < ((1 + a i) * (1 + a j)) / 2010) := by rfl
  trivial

def PoolProp_F0890 (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : Prop := ((∃! x, f x = x + c) ↔ c = 18)
#print axioms PoolProp_F0890
example (f : ℝ → ℝ) (hf : f = fun x => abs (x - 20) + abs (x + 18)) (c : ℝ) : True := by
  fail_if_success
    have dtrCheck : ((∃! x, f x = x + c) ↔ c = 18) := by simp
  fail_if_success
    have dtrCheck : ((∃! x, f x = x + c) ↔ c = 18) := by omega
  fail_if_success
    have dtrCheck : ((∃! x, f x = x + c) ↔ c = 18) := by linarith
  fail_if_success
    have dtrCheck : ((∃! x, f x = x + c) ↔ c = 18) := by ring
  fail_if_success
    have dtrCheck : ((∃! x, f x = x + c) ↔ c = 18) := by norm_num
  fail_if_success
    have dtrCheck : ((∃! x, f x = x + c) ↔ c = 18) := by nlinarith
  fail_if_success
    have dtrCheck : ((∃! x, f x = x + c) ↔ c = 18) := by positivity
  fail_if_success
    have dtrCheck : ((∃! x, f x = x + c) ↔ c = 18) := by rfl
  trivial

def PoolProp_M044 (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : Prop := (S = ({x : ℝ | ∃ m : ℤ, x = π / 2 + m * π ∨ x = π / 4 + m * π / 2 ∨ x = π / 6 + m * π ∨ x = 5 * π / 6 + m * π}))
#print axioms PoolProp_M044
example (S : Set ℝ) (h₀ : S = {x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1}) : True := by
  fail_if_success
    have dtrCheck : (S = ({x : ℝ | ∃ m : ℤ, x = π / 2 + m * π ∨ x = π / 4 + m * π / 2 ∨ x = π / 6 + m * π ∨ x = 5 * π / 6 + m * π})) := by simp
  fail_if_success
    have dtrCheck : (S = ({x : ℝ | ∃ m : ℤ, x = π / 2 + m * π ∨ x = π / 4 + m * π / 2 ∨ x = π / 6 + m * π ∨ x = 5 * π / 6 + m * π})) := by omega
  fail_if_success
    have dtrCheck : (S = ({x : ℝ | ∃ m : ℤ, x = π / 2 + m * π ∨ x = π / 4 + m * π / 2 ∨ x = π / 6 + m * π ∨ x = 5 * π / 6 + m * π})) := by linarith
  fail_if_success
    have dtrCheck : (S = ({x : ℝ | ∃ m : ℤ, x = π / 2 + m * π ∨ x = π / 4 + m * π / 2 ∨ x = π / 6 + m * π ∨ x = 5 * π / 6 + m * π})) := by ring
  fail_if_success
    have dtrCheck : (S = ({x : ℝ | ∃ m : ℤ, x = π / 2 + m * π ∨ x = π / 4 + m * π / 2 ∨ x = π / 6 + m * π ∨ x = 5 * π / 6 + m * π})) := by norm_num
  fail_if_success
    have dtrCheck : (S = ({x : ℝ | ∃ m : ℤ, x = π / 2 + m * π ∨ x = π / 4 + m * π / 2 ∨ x = π / 6 + m * π ∨ x = 5 * π / 6 + m * π})) := by nlinarith
  fail_if_success
    have dtrCheck : (S = ({x : ℝ | ∃ m : ℤ, x = π / 2 + m * π ∨ x = π / 4 + m * π / 2 ∨ x = π / 6 + m * π ∨ x = 5 * π / 6 + m * π})) := by positivity
  fail_if_success
    have dtrCheck : (S = ({x : ℝ | ∃ m : ℤ, x = π / 2 + m * π ∨ x = π / 4 + m * π / 2 ∨ x = π / 6 + m * π ∨ x = 5 * π / 6 + m * π})) := by rfl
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

def PoolProp_M202 (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : Prop := (∑ i ∈ Finset.Icc 1 n, 1 / Real.sin (2 ^ i * x) = 1 / Real.tan x - 1 / Real.tan (2 ^ n * x))
#print axioms PoolProp_M202
example (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t) (h₁ : 0 < n) : True := by
  fail_if_success
    have dtrCheck : (∑ i ∈ Finset.Icc 1 n, 1 / Real.sin (2 ^ i * x) = 1 / Real.tan x - 1 / Real.tan (2 ^ n * x)) := by simp
  fail_if_success
    have dtrCheck : (∑ i ∈ Finset.Icc 1 n, 1 / Real.sin (2 ^ i * x) = 1 / Real.tan x - 1 / Real.tan (2 ^ n * x)) := by omega
  fail_if_success
    have dtrCheck : (∑ i ∈ Finset.Icc 1 n, 1 / Real.sin (2 ^ i * x) = 1 / Real.tan x - 1 / Real.tan (2 ^ n * x)) := by linarith
  fail_if_success
    have dtrCheck : (∑ i ∈ Finset.Icc 1 n, 1 / Real.sin (2 ^ i * x) = 1 / Real.tan x - 1 / Real.tan (2 ^ n * x)) := by ring
  fail_if_success
    have dtrCheck : (∑ i ∈ Finset.Icc 1 n, 1 / Real.sin (2 ^ i * x) = 1 / Real.tan x - 1 / Real.tan (2 ^ n * x)) := by norm_num
  fail_if_success
    have dtrCheck : (∑ i ∈ Finset.Icc 1 n, 1 / Real.sin (2 ^ i * x) = 1 / Real.tan x - 1 / Real.tan (2 ^ n * x)) := by nlinarith
  fail_if_success
    have dtrCheck : (∑ i ∈ Finset.Icc 1 n, 1 / Real.sin (2 ^ i * x) = 1 / Real.tan x - 1 / Real.tan (2 ^ n * x)) := by positivity
  fail_if_success
    have dtrCheck : (∑ i ∈ Finset.Icc 1 n, 1 / Real.sin (2 ^ i * x) = 1 / Real.tan x - 1 / Real.tan (2 ^ n * x)) := by rfl
  trivial

def PoolProp_F1335 {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : Prop := (Real.tan (x + y) = 20)
#print axioms PoolProp_F1335
example {x y : ℝ} (h₀ : Real.tan x + Real.tan y = 4) (h₁ : 1 / Real.tan x + 1 / Real.tan y = 5) : True := by
  fail_if_success
    have dtrCheck : (Real.tan (x + y) = 20) := by simp
  fail_if_success
    have dtrCheck : (Real.tan (x + y) = 20) := by omega
  fail_if_success
    have dtrCheck : (Real.tan (x + y) = 20) := by linarith
  fail_if_success
    have dtrCheck : (Real.tan (x + y) = 20) := by ring
  fail_if_success
    have dtrCheck : (Real.tan (x + y) = 20) := by norm_num
  fail_if_success
    have dtrCheck : (Real.tan (x + y) = 20) := by nlinarith
  fail_if_success
    have dtrCheck : (Real.tan (x + y) = 20) := by positivity
  fail_if_success
    have dtrCheck : (Real.tan (x + y) = 20) := by rfl
  trivial

def PoolProp_M196 (x : NNReal) (u : ℕ → NNReal) (h₀ : ∀ n, u (n + 1) = NNReal.sqrt (x + u n)) (h₁ : Filter.Tendsto u Filter.atTop (𝓝 9)) : Prop := (9 = NNReal.sqrt (x + 9))
#print axioms PoolProp_M196
example (x : NNReal) (u : ℕ → NNReal) (h₀ : ∀ n, u (n + 1) = NNReal.sqrt (x + u n)) (h₁ : Filter.Tendsto u Filter.atTop (𝓝 9)) : True := by
  fail_if_success
    have dtrCheck : (9 = NNReal.sqrt (x + 9)) := by simp
  fail_if_success
    have dtrCheck : (9 = NNReal.sqrt (x + 9)) := by omega
  fail_if_success
    have dtrCheck : (9 = NNReal.sqrt (x + 9)) := by linarith
  fail_if_success
    have dtrCheck : (9 = NNReal.sqrt (x + 9)) := by ring
  fail_if_success
    have dtrCheck : (9 = NNReal.sqrt (x + 9)) := by norm_num
  fail_if_success
    have dtrCheck : (9 = NNReal.sqrt (x + 9)) := by nlinarith
  fail_if_success
    have dtrCheck : (9 = NNReal.sqrt (x + 9)) := by positivity
  fail_if_success
    have dtrCheck : (9 = NNReal.sqrt (x + 9)) := by rfl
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

def PoolProp_M124 (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : Real.log (x * y ^ 3) = 1) (h₂ : Real.log (x ^ 2 * y) = 1) : Prop := (Real.log (x * y) = (3 / 5))
#print axioms PoolProp_M124
example (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : Real.log (x * y ^ 3) = 1) (h₂ : Real.log (x ^ 2 * y) = 1) : True := by
  fail_if_success
    have dtrCheck : (Real.log (x * y) = (3 / 5)) := by simp
  fail_if_success
    have dtrCheck : (Real.log (x * y) = (3 / 5)) := by omega
  fail_if_success
    have dtrCheck : (Real.log (x * y) = (3 / 5)) := by linarith
  fail_if_success
    have dtrCheck : (Real.log (x * y) = (3 / 5)) := by ring
  fail_if_success
    have dtrCheck : (Real.log (x * y) = (3 / 5)) := by norm_num
  fail_if_success
    have dtrCheck : (Real.log (x * y) = (3 / 5)) := by nlinarith
  fail_if_success
    have dtrCheck : (Real.log (x * y) = (3 / 5)) := by positivity
  fail_if_success
    have dtrCheck : (Real.log (x * y) = (3 / 5)) := by rfl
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

def PoolProp_F0426 {f : ℝ → ℝ} (hf : ∃ a b, ∀ x, f x = a * b ^ x) (hf1 : f 1 = 10) (hf2 : f 2 = 20) (hf3 : f 3 = 40) (hf4 : f 4 = 80) : Prop := (∀ x, f x = 5 * 2 ^ x)
#print axioms PoolProp_F0426
example {f : ℝ → ℝ} (hf : ∃ a b, ∀ x, f x = a * b ^ x) (hf1 : f 1 = 10) (hf2 : f 2 = 20) (hf3 : f 3 = 40) (hf4 : f 4 = 80) : True := by
  fail_if_success
    have dtrCheck : (∀ x, f x = 5 * 2 ^ x) := by simp
  fail_if_success
    have dtrCheck : (∀ x, f x = 5 * 2 ^ x) := by omega
  fail_if_success
    have dtrCheck : (∀ x, f x = 5 * 2 ^ x) := by linarith
  fail_if_success
    have dtrCheck : (∀ x, f x = 5 * 2 ^ x) := by ring
  fail_if_success
    have dtrCheck : (∀ x, f x = 5 * 2 ^ x) := by norm_num
  fail_if_success
    have dtrCheck : (∀ x, f x = 5 * 2 ^ x) := by nlinarith
  fail_if_success
    have dtrCheck : (∀ x, f x = 5 * 2 ^ x) := by positivity
  fail_if_success
    have dtrCheck : (∀ x, f x = 5 * 2 ^ x) := by rfl
  trivial

def PoolProp_M167 (x : ℝ) (h₀ : 1 < x) (h₁ : Real.logb 2 (Real.logb 8 x) = Real.logb 8 (Real.logb 2 x)) : Prop := (Real.logb 2 x ^ 2 = (27))
#print axioms PoolProp_M167
example (x : ℝ) (h₀ : 1 < x) (h₁ : Real.logb 2 (Real.logb 8 x) = Real.logb 8 (Real.logb 2 x)) : True := by
  fail_if_success
    have dtrCheck : (Real.logb 2 x ^ 2 = (27)) := by simp
  fail_if_success
    have dtrCheck : (Real.logb 2 x ^ 2 = (27)) := by omega
  fail_if_success
    have dtrCheck : (Real.logb 2 x ^ 2 = (27)) := by linarith
  fail_if_success
    have dtrCheck : (Real.logb 2 x ^ 2 = (27)) := by ring
  fail_if_success
    have dtrCheck : (Real.logb 2 x ^ 2 = (27)) := by norm_num
  fail_if_success
    have dtrCheck : (Real.logb 2 x ^ 2 = (27)) := by nlinarith
  fail_if_success
    have dtrCheck : (Real.logb 2 x ^ 2 = (27)) := by positivity
  fail_if_success
    have dtrCheck : (Real.logb 2 x ^ 2 = (27)) := by rfl
  trivial

def PoolProp_F2070 (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Prop := (Real.cos (1 + Real.sin x ^ 2 + Real.cos x ^ 4) = -3 * Real.sqrt 3 / 14)
#print axioms PoolProp_F2070
example (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : True := by
  fail_if_success
    have dtrCheck : (Real.cos (1 + Real.sin x ^ 2 + Real.cos x ^ 4) = -3 * Real.sqrt 3 / 14) := by simp
  fail_if_success
    have dtrCheck : (Real.cos (1 + Real.sin x ^ 2 + Real.cos x ^ 4) = -3 * Real.sqrt 3 / 14) := by omega
  fail_if_success
    have dtrCheck : (Real.cos (1 + Real.sin x ^ 2 + Real.cos x ^ 4) = -3 * Real.sqrt 3 / 14) := by linarith
  fail_if_success
    have dtrCheck : (Real.cos (1 + Real.sin x ^ 2 + Real.cos x ^ 4) = -3 * Real.sqrt 3 / 14) := by ring
  fail_if_success
    have dtrCheck : (Real.cos (1 + Real.sin x ^ 2 + Real.cos x ^ 4) = -3 * Real.sqrt 3 / 14) := by norm_num
  fail_if_success
    have dtrCheck : (Real.cos (1 + Real.sin x ^ 2 + Real.cos x ^ 4) = -3 * Real.sqrt 3 / 14) := by nlinarith
  fail_if_success
    have dtrCheck : (Real.cos (1 + Real.sin x ^ 2 + Real.cos x ^ 4) = -3 * Real.sqrt 3 / 14) := by positivity
  fail_if_success
    have dtrCheck : (Real.cos (1 + Real.sin x ^ 2 + Real.cos x ^ 4) = -3 * Real.sqrt 3 / 14) := by rfl
  trivial

def PoolProp_F1750 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : Prop := (a^(Real.logb 2 a) * 2^(b^2) = 128)
#print axioms PoolProp_F1750
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : a * 2^b = 8) (h2 : a^b = 2) : True := by
  fail_if_success
    have dtrCheck : (a^(Real.logb 2 a) * 2^(b^2) = 128) := by simp
  fail_if_success
    have dtrCheck : (a^(Real.logb 2 a) * 2^(b^2) = 128) := by omega
  fail_if_success
    have dtrCheck : (a^(Real.logb 2 a) * 2^(b^2) = 128) := by linarith
  fail_if_success
    have dtrCheck : (a^(Real.logb 2 a) * 2^(b^2) = 128) := by ring
  fail_if_success
    have dtrCheck : (a^(Real.logb 2 a) * 2^(b^2) = 128) := by norm_num
  fail_if_success
    have dtrCheck : (a^(Real.logb 2 a) * 2^(b^2) = 128) := by nlinarith
  fail_if_success
    have dtrCheck : (a^(Real.logb 2 a) * 2^(b^2) = 128) := by positivity
  fail_if_success
    have dtrCheck : (a^(Real.logb 2 a) * 2^(b^2) = 128) := by rfl
  trivial

def PoolProp_F0378 (f : ℝ → ℝ) (hf : f = fun x => 1 / x) (b : ℝ) (h : (f b - f 2) / (b - 2) = -1 / 10) : Prop := (b = 5)
#print axioms PoolProp_F0378
example (f : ℝ → ℝ) (hf : f = fun x => 1 / x) (b : ℝ) (h : (f b - f 2) / (b - 2) = -1 / 10) : True := by
  fail_if_success
    have dtrCheck : (b = 5) := by simp
  fail_if_success
    have dtrCheck : (b = 5) := by omega
  fail_if_success
    have dtrCheck : (b = 5) := by linarith
  fail_if_success
    have dtrCheck : (b = 5) := by ring
  fail_if_success
    have dtrCheck : (b = 5) := by norm_num
  fail_if_success
    have dtrCheck : (b = 5) := by nlinarith
  fail_if_success
    have dtrCheck : (b = 5) := by positivity
  fail_if_success
    have dtrCheck : (b = 5) := by rfl
  trivial

def PoolProp_M139 (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : Prop := (IsLeast {(9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) | (x : ℝ) (hx : 0 < x ∧ x < Real.pi) } (12))
#print axioms PoolProp_M139
example (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : True := by
  fail_if_success
    have dtrCheck : (IsLeast {(9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) | (x : ℝ) (hx : 0 < x ∧ x < Real.pi) } (12)) := by simp
  fail_if_success
    have dtrCheck : (IsLeast {(9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) | (x : ℝ) (hx : 0 < x ∧ x < Real.pi) } (12)) := by omega
  fail_if_success
    have dtrCheck : (IsLeast {(9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) | (x : ℝ) (hx : 0 < x ∧ x < Real.pi) } (12)) := by linarith
  fail_if_success
    have dtrCheck : (IsLeast {(9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) | (x : ℝ) (hx : 0 < x ∧ x < Real.pi) } (12)) := by ring
  fail_if_success
    have dtrCheck : (IsLeast {(9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) | (x : ℝ) (hx : 0 < x ∧ x < Real.pi) } (12)) := by norm_num
  fail_if_success
    have dtrCheck : (IsLeast {(9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) | (x : ℝ) (hx : 0 < x ∧ x < Real.pi) } (12)) := by nlinarith
  fail_if_success
    have dtrCheck : (IsLeast {(9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) | (x : ℝ) (hx : 0 < x ∧ x < Real.pi) } (12)) := by positivity
  fail_if_success
    have dtrCheck : (IsLeast {(9 * (x ^ 2 * Real.sin x ^ 2) + 4) / (x * Real.sin x) | (x : ℝ) (hx : 0 < x ∧ x < Real.pi) } (12)) := by rfl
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

def PoolProp_F0298 {b c : ℝ} (P : ℝ → ℝ) (hP : P = fun x => x^2 + b * x + c) (hP1 : P (P 1) = 0) (hP2 : P (P 2) = 0) (hP3 : P 1 ≠ P 2) : Prop := (P 0 = -3 / 2)
#print axioms PoolProp_F0298
example {b c : ℝ} (P : ℝ → ℝ) (hP : P = fun x => x^2 + b * x + c) (hP1 : P (P 1) = 0) (hP2 : P (P 2) = 0) (hP3 : P 1 ≠ P 2) : True := by
  fail_if_success
    have dtrCheck : (P 0 = -3 / 2) := by simp
  fail_if_success
    have dtrCheck : (P 0 = -3 / 2) := by omega
  fail_if_success
    have dtrCheck : (P 0 = -3 / 2) := by linarith
  fail_if_success
    have dtrCheck : (P 0 = -3 / 2) := by ring
  fail_if_success
    have dtrCheck : (P 0 = -3 / 2) := by norm_num
  fail_if_success
    have dtrCheck : (P 0 = -3 / 2) := by nlinarith
  fail_if_success
    have dtrCheck : (P 0 = -3 / 2) := by positivity
  fail_if_success
    have dtrCheck : (P 0 = -3 / 2) := by rfl
  trivial

def PoolProp_F0337 (f : ℝ → ℝ) (hf' : ContDiff ℝ 2 f) (hff : ∀ x, f (7 * x + 1) = 49 * f x) : Prop := (∃ k, ∀ x, f x = k * (x + 1 / 6) ^ 2)
#print axioms PoolProp_F0337
example (f : ℝ → ℝ) (hf' : ContDiff ℝ 2 f) (hff : ∀ x, f (7 * x + 1) = 49 * f x) : True := by
  fail_if_success
    have dtrCheck : (∃ k, ∀ x, f x = k * (x + 1 / 6) ^ 2) := by simp
  fail_if_success
    have dtrCheck : (∃ k, ∀ x, f x = k * (x + 1 / 6) ^ 2) := by omega
  fail_if_success
    have dtrCheck : (∃ k, ∀ x, f x = k * (x + 1 / 6) ^ 2) := by linarith
  fail_if_success
    have dtrCheck : (∃ k, ∀ x, f x = k * (x + 1 / 6) ^ 2) := by ring
  fail_if_success
    have dtrCheck : (∃ k, ∀ x, f x = k * (x + 1 / 6) ^ 2) := by norm_num
  fail_if_success
    have dtrCheck : (∃ k, ∀ x, f x = k * (x + 1 / 6) ^ 2) := by nlinarith
  fail_if_success
    have dtrCheck : (∃ k, ∀ x, f x = k * (x + 1 / 6) ^ 2) := by positivity
  fail_if_success
    have dtrCheck : (∃ k, ∀ x, f x = k * (x + 1 / 6) ^ 2) := by rfl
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

def PoolProp_F4961 (x y : ℝ) (hy : 0 ≤ y ∧ y ≤ Real.pi / 2) (h₁ : x + Real.sin y = 2008) (h₂ : x + 2008 * Real.cos y = 2007) : Prop := (x + y = 2007 + Real.pi / 2)
#print axioms PoolProp_F4961
example (x y : ℝ) (hy : 0 ≤ y ∧ y ≤ Real.pi / 2) (h₁ : x + Real.sin y = 2008) (h₂ : x + 2008 * Real.cos y = 2007) : True := by
  fail_if_success
    have dtrCheck : (x + y = 2007 + Real.pi / 2) := by simp
  fail_if_success
    have dtrCheck : (x + y = 2007 + Real.pi / 2) := by omega
  fail_if_success
    have dtrCheck : (x + y = 2007 + Real.pi / 2) := by linarith
  fail_if_success
    have dtrCheck : (x + y = 2007 + Real.pi / 2) := by ring
  fail_if_success
    have dtrCheck : (x + y = 2007 + Real.pi / 2) := by norm_num
  fail_if_success
    have dtrCheck : (x + y = 2007 + Real.pi / 2) := by nlinarith
  fail_if_success
    have dtrCheck : (x + y = 2007 + Real.pi / 2) := by positivity
  fail_if_success
    have dtrCheck : (x + y = 2007 + Real.pi / 2) := by rfl
  trivial

def PoolProp_F1067 (f : ℝ → ℝ) : Prop := ((∀ x y, f (f x) + f (f y) = 2 * y + f (x - y)) ↔ ∀ x, f x = x)
#print axioms PoolProp_F1067
example (f : ℝ → ℝ) : True := by
  fail_if_success
    have dtrCheck : ((∀ x y, f (f x) + f (f y) = 2 * y + f (x - y)) ↔ ∀ x, f x = x) := by simp
  fail_if_success
    have dtrCheck : ((∀ x y, f (f x) + f (f y) = 2 * y + f (x - y)) ↔ ∀ x, f x = x) := by omega
  fail_if_success
    have dtrCheck : ((∀ x y, f (f x) + f (f y) = 2 * y + f (x - y)) ↔ ∀ x, f x = x) := by linarith
  fail_if_success
    have dtrCheck : ((∀ x y, f (f x) + f (f y) = 2 * y + f (x - y)) ↔ ∀ x, f x = x) := by ring
  fail_if_success
    have dtrCheck : ((∀ x y, f (f x) + f (f y) = 2 * y + f (x - y)) ↔ ∀ x, f x = x) := by norm_num
  fail_if_success
    have dtrCheck : ((∀ x y, f (f x) + f (f y) = 2 * y + f (x - y)) ↔ ∀ x, f x = x) := by nlinarith
  fail_if_success
    have dtrCheck : ((∀ x y, f (f x) + f (f y) = 2 * y + f (x - y)) ↔ ∀ x, f x = x) := by positivity
  fail_if_success
    have dtrCheck : ((∀ x y, f (f x) + f (f y) = 2 * y + f (x - y)) ↔ ∀ x, f x = x) := by rfl
  trivial

def PoolProp_F0500 (f : ℝ → ℝ) (hf : f = fun x => 2 * x ^ 4 - 13 * x ^ 3 + 24 * x ^ 2 - 13 * x + 2) : Prop := (f (2 + Real.sqrt 3) = 0 ∧ f (2 - Real.sqrt 3) = 0 ∧ f 2 = 0 ∧ f (1 / 2) = 0)
#print axioms PoolProp_F0500
example (f : ℝ → ℝ) (hf : f = fun x => 2 * x ^ 4 - 13 * x ^ 3 + 24 * x ^ 2 - 13 * x + 2) : True := by
  fail_if_success
    have dtrCheck : (f (2 + Real.sqrt 3) = 0 ∧ f (2 - Real.sqrt 3) = 0 ∧ f 2 = 0 ∧ f (1 / 2) = 0) := by simp
  fail_if_success
    have dtrCheck : (f (2 + Real.sqrt 3) = 0 ∧ f (2 - Real.sqrt 3) = 0 ∧ f 2 = 0 ∧ f (1 / 2) = 0) := by omega
  fail_if_success
    have dtrCheck : (f (2 + Real.sqrt 3) = 0 ∧ f (2 - Real.sqrt 3) = 0 ∧ f 2 = 0 ∧ f (1 / 2) = 0) := by linarith
  fail_if_success
    have dtrCheck : (f (2 + Real.sqrt 3) = 0 ∧ f (2 - Real.sqrt 3) = 0 ∧ f 2 = 0 ∧ f (1 / 2) = 0) := by ring
  fail_if_success
    have dtrCheck : (f (2 + Real.sqrt 3) = 0 ∧ f (2 - Real.sqrt 3) = 0 ∧ f 2 = 0 ∧ f (1 / 2) = 0) := by norm_num
  fail_if_success
    have dtrCheck : (f (2 + Real.sqrt 3) = 0 ∧ f (2 - Real.sqrt 3) = 0 ∧ f 2 = 0 ∧ f (1 / 2) = 0) := by nlinarith
  fail_if_success
    have dtrCheck : (f (2 + Real.sqrt 3) = 0 ∧ f (2 - Real.sqrt 3) = 0 ∧ f 2 = 0 ∧ f (1 / 2) = 0) := by positivity
  fail_if_success
    have dtrCheck : (f (2 + Real.sqrt 3) = 0 ∧ f (2 - Real.sqrt 3) = 0 ∧ f 2 = 0 ∧ f (1 / 2) = 0) := by rfl
  trivial

def PoolProp_F0461 (f g : ℝ → ℝ) (hfg : ∀ x y, f (x * g (y + 1)) + y = x * f y + f (x + g y)) (hf0 : f 0 + g 0 = 0) : Prop := (∀ x, f x = x ∧ g x = x)
#print axioms PoolProp_F0461
example (f g : ℝ → ℝ) (hfg : ∀ x y, f (x * g (y + 1)) + y = x * f y + f (x + g y)) (hf0 : f 0 + g 0 = 0) : True := by
  fail_if_success
    have dtrCheck : (∀ x, f x = x ∧ g x = x) := by simp
  fail_if_success
    have dtrCheck : (∀ x, f x = x ∧ g x = x) := by omega
  fail_if_success
    have dtrCheck : (∀ x, f x = x ∧ g x = x) := by linarith
  fail_if_success
    have dtrCheck : (∀ x, f x = x ∧ g x = x) := by ring
  fail_if_success
    have dtrCheck : (∀ x, f x = x ∧ g x = x) := by norm_num
  fail_if_success
    have dtrCheck : (∀ x, f x = x ∧ g x = x) := by nlinarith
  fail_if_success
    have dtrCheck : (∀ x, f x = x ∧ g x = x) := by positivity
  fail_if_success
    have dtrCheck : (∀ x, f x = x ∧ g x = x) := by rfl
  trivial

def PoolProp_F0466 {f : ℝ → ℝ} {T a b : ℝ} (hf : Function.Periodic f T) (ha : 0 < a) : Prop := (Function.Periodic (fun x => f (a * x + b)) (T / a))
#print axioms PoolProp_F0466
example {f : ℝ → ℝ} {T a b : ℝ} (hf : Function.Periodic f T) (ha : 0 < a) : True := by
  fail_if_success
    have dtrCheck : (Function.Periodic (fun x => f (a * x + b)) (T / a)) := by simp
  fail_if_success
    have dtrCheck : (Function.Periodic (fun x => f (a * x + b)) (T / a)) := by omega
  fail_if_success
    have dtrCheck : (Function.Periodic (fun x => f (a * x + b)) (T / a)) := by linarith
  fail_if_success
    have dtrCheck : (Function.Periodic (fun x => f (a * x + b)) (T / a)) := by ring
  fail_if_success
    have dtrCheck : (Function.Periodic (fun x => f (a * x + b)) (T / a)) := by norm_num
  fail_if_success
    have dtrCheck : (Function.Periodic (fun x => f (a * x + b)) (T / a)) := by nlinarith
  fail_if_success
    have dtrCheck : (Function.Periodic (fun x => f (a * x + b)) (T / a)) := by positivity
  fail_if_success
    have dtrCheck : (Function.Periodic (fun x => f (a * x + b)) (T / a)) := by rfl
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

def PoolProp_F0506 (f : ℝ → ℝ) : Prop := ((∀ x y, 0 < x → 0 < y → f (x * f (x + y)) = y * f x + 1) ↔ ∀ x, 0 < x → f x = 1 / x)
#print axioms PoolProp_F0506
example (f : ℝ → ℝ) : True := by
  fail_if_success
    have dtrCheck : ((∀ x y, 0 < x → 0 < y → f (x * f (x + y)) = y * f x + 1) ↔ ∀ x, 0 < x → f x = 1 / x) := by simp
  fail_if_success
    have dtrCheck : ((∀ x y, 0 < x → 0 < y → f (x * f (x + y)) = y * f x + 1) ↔ ∀ x, 0 < x → f x = 1 / x) := by omega
  fail_if_success
    have dtrCheck : ((∀ x y, 0 < x → 0 < y → f (x * f (x + y)) = y * f x + 1) ↔ ∀ x, 0 < x → f x = 1 / x) := by linarith
  fail_if_success
    have dtrCheck : ((∀ x y, 0 < x → 0 < y → f (x * f (x + y)) = y * f x + 1) ↔ ∀ x, 0 < x → f x = 1 / x) := by ring
  fail_if_success
    have dtrCheck : ((∀ x y, 0 < x → 0 < y → f (x * f (x + y)) = y * f x + 1) ↔ ∀ x, 0 < x → f x = 1 / x) := by norm_num
  fail_if_success
    have dtrCheck : ((∀ x y, 0 < x → 0 < y → f (x * f (x + y)) = y * f x + 1) ↔ ∀ x, 0 < x → f x = 1 / x) := by nlinarith
  fail_if_success
    have dtrCheck : ((∀ x y, 0 < x → 0 < y → f (x * f (x + y)) = y * f x + 1) ↔ ∀ x, 0 < x → f x = 1 / x) := by positivity
  fail_if_success
    have dtrCheck : ((∀ x y, 0 < x → 0 < y → f (x * f (x + y)) = y * f x + 1) ↔ ∀ x, 0 < x → f x = 1 / x) := by rfl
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

def PoolProp_F5020 (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : Prop := (Nat.totient n ≤ n / 2)
#print axioms PoolProp_F5020
example (n : ℕ) (h₀ : Even n) (h₁ : 0 < n) : True := by
  fail_if_success
    have dtrCheck : (Nat.totient n ≤ n / 2) := by simp
  fail_if_success
    have dtrCheck : (Nat.totient n ≤ n / 2) := by omega
  fail_if_success
    have dtrCheck : (Nat.totient n ≤ n / 2) := by linarith
  fail_if_success
    have dtrCheck : (Nat.totient n ≤ n / 2) := by ring
  fail_if_success
    have dtrCheck : (Nat.totient n ≤ n / 2) := by norm_num
  fail_if_success
    have dtrCheck : (Nat.totient n ≤ n / 2) := by nlinarith
  fail_if_success
    have dtrCheck : (Nat.totient n ≤ n / 2) := by positivity
  fail_if_success
    have dtrCheck : (Nat.totient n ≤ n / 2) := by rfl
  trivial

def PoolProp_F4755 (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : Prop := ((4 * n + 1) ∣ (n ^ (2 * n) - 1))
#print axioms PoolProp_F4755
example (n : ℕ) (h : 3 ≤ n) (h1 : Nat.Prime (4 * n + 1)) : True := by
  fail_if_success
    have dtrCheck : ((4 * n + 1) ∣ (n ^ (2 * n) - 1)) := by simp
  fail_if_success
    have dtrCheck : ((4 * n + 1) ∣ (n ^ (2 * n) - 1)) := by omega
  fail_if_success
    have dtrCheck : ((4 * n + 1) ∣ (n ^ (2 * n) - 1)) := by linarith
  fail_if_success
    have dtrCheck : ((4 * n + 1) ∣ (n ^ (2 * n) - 1)) := by ring
  fail_if_success
    have dtrCheck : ((4 * n + 1) ∣ (n ^ (2 * n) - 1)) := by norm_num
  fail_if_success
    have dtrCheck : ((4 * n + 1) ∣ (n ^ (2 * n) - 1)) := by nlinarith
  fail_if_success
    have dtrCheck : ((4 * n + 1) ∣ (n ^ (2 * n) - 1)) := by positivity
  fail_if_success
    have dtrCheck : ((4 * n + 1) ∣ (n ^ (2 * n) - 1)) := by rfl
  trivial

def PoolProp_F5129 (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : Prop := (¬ Nat.Prime (5 * n + 3))
#print axioms PoolProp_F5129
example (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : True := by
  fail_if_success
    have dtrCheck : (¬ Nat.Prime (5 * n + 3)) := by simp
  fail_if_success
    have dtrCheck : (¬ Nat.Prime (5 * n + 3)) := by omega
  fail_if_success
    have dtrCheck : (¬ Nat.Prime (5 * n + 3)) := by linarith
  fail_if_success
    have dtrCheck : (¬ Nat.Prime (5 * n + 3)) := by ring
  fail_if_success
    have dtrCheck : (¬ Nat.Prime (5 * n + 3)) := by norm_num
  fail_if_success
    have dtrCheck : (¬ Nat.Prime (5 * n + 3)) := by nlinarith
  fail_if_success
    have dtrCheck : (¬ Nat.Prime (5 * n + 3)) := by positivity
  fail_if_success
    have dtrCheck : (¬ Nat.Prime (5 * n + 3)) := by rfl
  trivial

def PoolProp_F0118 {a b c d : ℤ} (h : a * d - b * c > 1) : Prop := (¬(a * d - b * c ∣ a ∧ a * d - b * c ∣ b ∧ a * d - b * c ∣ c ∧ a * d - b * c ∣ d))
#print axioms PoolProp_F0118
example {a b c d : ℤ} (h : a * d - b * c > 1) : True := by
  fail_if_success
    have dtrCheck : (¬(a * d - b * c ∣ a ∧ a * d - b * c ∣ b ∧ a * d - b * c ∣ c ∧ a * d - b * c ∣ d)) := by simp
  fail_if_success
    have dtrCheck : (¬(a * d - b * c ∣ a ∧ a * d - b * c ∣ b ∧ a * d - b * c ∣ c ∧ a * d - b * c ∣ d)) := by omega
  fail_if_success
    have dtrCheck : (¬(a * d - b * c ∣ a ∧ a * d - b * c ∣ b ∧ a * d - b * c ∣ c ∧ a * d - b * c ∣ d)) := by linarith
  fail_if_success
    have dtrCheck : (¬(a * d - b * c ∣ a ∧ a * d - b * c ∣ b ∧ a * d - b * c ∣ c ∧ a * d - b * c ∣ d)) := by ring
  fail_if_success
    have dtrCheck : (¬(a * d - b * c ∣ a ∧ a * d - b * c ∣ b ∧ a * d - b * c ∣ c ∧ a * d - b * c ∣ d)) := by norm_num
  fail_if_success
    have dtrCheck : (¬(a * d - b * c ∣ a ∧ a * d - b * c ∣ b ∧ a * d - b * c ∣ c ∧ a * d - b * c ∣ d)) := by nlinarith
  fail_if_success
    have dtrCheck : (¬(a * d - b * c ∣ a ∧ a * d - b * c ∣ b ∧ a * d - b * c ∣ c ∧ a * d - b * c ∣ d)) := by positivity
  fail_if_success
    have dtrCheck : (¬(a * d - b * c ∣ a ∧ a * d - b * c ∣ b ∧ a * d - b * c ∣ c ∧ a * d - b * c ∣ d)) := by rfl
  trivial

def PoolProp_F0153 (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : Prop := (¬(2 ^ m - 1 ∣ 2 ^ n + 1))
#print axioms PoolProp_F0153
example (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmgt2 : m > 2) : True := by
  fail_if_success
    have dtrCheck : (¬(2 ^ m - 1 ∣ 2 ^ n + 1)) := by simp
  fail_if_success
    have dtrCheck : (¬(2 ^ m - 1 ∣ 2 ^ n + 1)) := by omega
  fail_if_success
    have dtrCheck : (¬(2 ^ m - 1 ∣ 2 ^ n + 1)) := by linarith
  fail_if_success
    have dtrCheck : (¬(2 ^ m - 1 ∣ 2 ^ n + 1)) := by ring
  fail_if_success
    have dtrCheck : (¬(2 ^ m - 1 ∣ 2 ^ n + 1)) := by norm_num
  fail_if_success
    have dtrCheck : (¬(2 ^ m - 1 ∣ 2 ^ n + 1)) := by nlinarith
  fail_if_success
    have dtrCheck : (¬(2 ^ m - 1 ∣ 2 ^ n + 1)) := by positivity
  fail_if_success
    have dtrCheck : (¬(2 ^ m - 1 ∣ 2 ^ n + 1)) := by rfl
  trivial

def PoolProp_F3643 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : Prop := (IsSquare (4 * p - 3))
#print axioms PoolProp_F3643
example (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : Nat.Prime p) (hnp : n ∣ p - 1) (hpn : p ∣ n ^ 3 - 1) : True := by
  fail_if_success
    have dtrCheck : (IsSquare (4 * p - 3)) := by simp
  fail_if_success
    have dtrCheck : (IsSquare (4 * p - 3)) := by omega
  fail_if_success
    have dtrCheck : (IsSquare (4 * p - 3)) := by linarith
  fail_if_success
    have dtrCheck : (IsSquare (4 * p - 3)) := by ring
  fail_if_success
    have dtrCheck : (IsSquare (4 * p - 3)) := by norm_num
  fail_if_success
    have dtrCheck : (IsSquare (4 * p - 3)) := by nlinarith
  fail_if_success
    have dtrCheck : (IsSquare (4 * p - 3)) := by positivity
  fail_if_success
    have dtrCheck : (IsSquare (4 * p - 3)) := by rfl
  trivial

def PoolProp_F2473 (m n : ℤ) (hmnpos : m > 0 ∧ n > 0) (hdiv : 5 * m + n ∣ 5 * n + m) : Prop := (m ∣ n)
#print axioms PoolProp_F2473
example (m n : ℤ) (hmnpos : m > 0 ∧ n > 0) (hdiv : 5 * m + n ∣ 5 * n + m) : True := by
  fail_if_success
    have dtrCheck : (m ∣ n) := by simp
  fail_if_success
    have dtrCheck : (m ∣ n) := by omega
  fail_if_success
    have dtrCheck : (m ∣ n) := by linarith
  fail_if_success
    have dtrCheck : (m ∣ n) := by ring
  fail_if_success
    have dtrCheck : (m ∣ n) := by norm_num
  fail_if_success
    have dtrCheck : (m ∣ n) := by nlinarith
  fail_if_success
    have dtrCheck : (m ∣ n) := by positivity
  fail_if_success
    have dtrCheck : (m ∣ n) := by rfl
  trivial

def PoolProp_F0141 (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : Prop := (¬ Nat.Prime (a + b + c + d))
#print axioms PoolProp_F0141
example (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : True := by
  fail_if_success
    have dtrCheck : (¬ Nat.Prime (a + b + c + d)) := by simp
  fail_if_success
    have dtrCheck : (¬ Nat.Prime (a + b + c + d)) := by omega
  fail_if_success
    have dtrCheck : (¬ Nat.Prime (a + b + c + d)) := by linarith
  fail_if_success
    have dtrCheck : (¬ Nat.Prime (a + b + c + d)) := by ring
  fail_if_success
    have dtrCheck : (¬ Nat.Prime (a + b + c + d)) := by norm_num
  fail_if_success
    have dtrCheck : (¬ Nat.Prime (a + b + c + d)) := by nlinarith
  fail_if_success
    have dtrCheck : (¬ Nat.Prime (a + b + c + d)) := by positivity
  fail_if_success
    have dtrCheck : (¬ Nat.Prime (a + b + c + d)) := by rfl
  trivial

def PoolProp_F4581 (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : Prop := (a ≤ k)
#print axioms PoolProp_F4581
example (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : True := by
  fail_if_success
    have dtrCheck : (a ≤ k) := by simp
  fail_if_success
    have dtrCheck : (a ≤ k) := by omega
  fail_if_success
    have dtrCheck : (a ≤ k) := by linarith
  fail_if_success
    have dtrCheck : (a ≤ k) := by ring
  fail_if_success
    have dtrCheck : (a ≤ k) := by norm_num
  fail_if_success
    have dtrCheck : (a ≤ k) := by nlinarith
  fail_if_success
    have dtrCheck : (a ≤ k) := by positivity
  fail_if_success
    have dtrCheck : (a ≤ k) := by rfl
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

def PoolProp_M178  : Prop := (IsLeast {a : ℕ | 0 < a ∧ a ≡ 2 [MOD 3] ∧ a ≡ 4 [MOD 5] ∧ a ≡ 6 [MOD 7] ∧ a ≡ 8 [MOD 9]} (314))
#print axioms PoolProp_M178
example  : True := by
  fail_if_success
    have dtrCheck : (IsLeast {a : ℕ | 0 < a ∧ a ≡ 2 [MOD 3] ∧ a ≡ 4 [MOD 5] ∧ a ≡ 6 [MOD 7] ∧ a ≡ 8 [MOD 9]} (314)) := by simp
  fail_if_success
    have dtrCheck : (IsLeast {a : ℕ | 0 < a ∧ a ≡ 2 [MOD 3] ∧ a ≡ 4 [MOD 5] ∧ a ≡ 6 [MOD 7] ∧ a ≡ 8 [MOD 9]} (314)) := by omega
  fail_if_success
    have dtrCheck : (IsLeast {a : ℕ | 0 < a ∧ a ≡ 2 [MOD 3] ∧ a ≡ 4 [MOD 5] ∧ a ≡ 6 [MOD 7] ∧ a ≡ 8 [MOD 9]} (314)) := by linarith
  fail_if_success
    have dtrCheck : (IsLeast {a : ℕ | 0 < a ∧ a ≡ 2 [MOD 3] ∧ a ≡ 4 [MOD 5] ∧ a ≡ 6 [MOD 7] ∧ a ≡ 8 [MOD 9]} (314)) := by ring
  fail_if_success
    have dtrCheck : (IsLeast {a : ℕ | 0 < a ∧ a ≡ 2 [MOD 3] ∧ a ≡ 4 [MOD 5] ∧ a ≡ 6 [MOD 7] ∧ a ≡ 8 [MOD 9]} (314)) := by norm_num
  fail_if_success
    have dtrCheck : (IsLeast {a : ℕ | 0 < a ∧ a ≡ 2 [MOD 3] ∧ a ≡ 4 [MOD 5] ∧ a ≡ 6 [MOD 7] ∧ a ≡ 8 [MOD 9]} (314)) := by nlinarith
  fail_if_success
    have dtrCheck : (IsLeast {a : ℕ | 0 < a ∧ a ≡ 2 [MOD 3] ∧ a ≡ 4 [MOD 5] ∧ a ≡ 6 [MOD 7] ∧ a ≡ 8 [MOD 9]} (314)) := by positivity
  fail_if_success
    have dtrCheck : (IsLeast {a : ℕ | 0 < a ∧ a ≡ 2 [MOD 3] ∧ a ≡ 4 [MOD 5] ∧ a ≡ 6 [MOD 7] ∧ a ≡ 8 [MOD 9]} (314)) := by rfl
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

def PoolProp_F0143 {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : Prop := (m = n)
#print axioms PoolProp_F0143
example {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : True := by
  fail_if_success
    have dtrCheck : (m = n) := by simp
  fail_if_success
    have dtrCheck : (m = n) := by omega
  fail_if_success
    have dtrCheck : (m = n) := by linarith
  fail_if_success
    have dtrCheck : (m = n) := by ring
  fail_if_success
    have dtrCheck : (m = n) := by norm_num
  fail_if_success
    have dtrCheck : (m = n) := by nlinarith
  fail_if_success
    have dtrCheck : (m = n) := by positivity
  fail_if_success
    have dtrCheck : (m = n) := by rfl
  trivial

def PoolProp_M190  : Prop := (IsLeast {a | ∃ x, 0 < x ∧ Nat.gcd a 40 = x + 3 ∧ Nat.lcm a 40 = x * (x + 3)} (8))
#print axioms PoolProp_M190
example  : True := by
  fail_if_success
    have dtrCheck : (IsLeast {a | ∃ x, 0 < x ∧ Nat.gcd a 40 = x + 3 ∧ Nat.lcm a 40 = x * (x + 3)} (8)) := by simp
  fail_if_success
    have dtrCheck : (IsLeast {a | ∃ x, 0 < x ∧ Nat.gcd a 40 = x + 3 ∧ Nat.lcm a 40 = x * (x + 3)} (8)) := by omega
  fail_if_success
    have dtrCheck : (IsLeast {a | ∃ x, 0 < x ∧ Nat.gcd a 40 = x + 3 ∧ Nat.lcm a 40 = x * (x + 3)} (8)) := by linarith
  fail_if_success
    have dtrCheck : (IsLeast {a | ∃ x, 0 < x ∧ Nat.gcd a 40 = x + 3 ∧ Nat.lcm a 40 = x * (x + 3)} (8)) := by ring
  fail_if_success
    have dtrCheck : (IsLeast {a | ∃ x, 0 < x ∧ Nat.gcd a 40 = x + 3 ∧ Nat.lcm a 40 = x * (x + 3)} (8)) := by norm_num
  fail_if_success
    have dtrCheck : (IsLeast {a | ∃ x, 0 < x ∧ Nat.gcd a 40 = x + 3 ∧ Nat.lcm a 40 = x * (x + 3)} (8)) := by nlinarith
  fail_if_success
    have dtrCheck : (IsLeast {a | ∃ x, 0 < x ∧ Nat.gcd a 40 = x + 3 ∧ Nat.lcm a 40 = x * (x + 3)} (8)) := by positivity
  fail_if_success
    have dtrCheck : (IsLeast {a | ∃ x, 0 < x ∧ Nat.gcd a 40 = x + 3 ∧ Nat.lcm a 40 = x * (x + 3)} (8)) := by rfl
  trivial

def PoolProp_F1175 (n p : ℕ) (hn : n > 0) (hp : Nat.Prime p) (hnp : ∃ k, n + p = n ^ k) : Prop := ((n, p) = (2, 2))
#print axioms PoolProp_F1175
example (n p : ℕ) (hn : n > 0) (hp : Nat.Prime p) (hnp : ∃ k, n + p = n ^ k) : True := by
  fail_if_success
    have dtrCheck : ((n, p) = (2, 2)) := by simp
  fail_if_success
    have dtrCheck : ((n, p) = (2, 2)) := by omega
  fail_if_success
    have dtrCheck : ((n, p) = (2, 2)) := by linarith
  fail_if_success
    have dtrCheck : ((n, p) = (2, 2)) := by ring
  fail_if_success
    have dtrCheck : ((n, p) = (2, 2)) := by norm_num
  fail_if_success
    have dtrCheck : ((n, p) = (2, 2)) := by nlinarith
  fail_if_success
    have dtrCheck : ((n, p) = (2, 2)) := by positivity
  fail_if_success
    have dtrCheck : ((n, p) = (2, 2)) := by rfl
  trivial

def PoolProp_F2136 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h1 : ∃ m, m^2 = p + q) (h2 : ∃ n, n^2 = p + 7 * q) : Prop := (p = 2)
#print axioms PoolProp_F2136
example (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h1 : ∃ m, m^2 = p + q) (h2 : ∃ n, n^2 = p + 7 * q) : True := by
  fail_if_success
    have dtrCheck : (p = 2) := by simp
  fail_if_success
    have dtrCheck : (p = 2) := by omega
  fail_if_success
    have dtrCheck : (p = 2) := by linarith
  fail_if_success
    have dtrCheck : (p = 2) := by ring
  fail_if_success
    have dtrCheck : (p = 2) := by norm_num
  fail_if_success
    have dtrCheck : (p = 2) := by nlinarith
  fail_if_success
    have dtrCheck : (p = 2) := by positivity
  fail_if_success
    have dtrCheck : (p = 2) := by rfl
  trivial

def PoolProp_F0146 (n : ℕ) (hn : n > 0) : Prop := (Nat.gcd (Nat.factorial n + 1) (Nat.factorial (n + 1) + 1) = 1)
#print axioms PoolProp_F0146
example (n : ℕ) (hn : n > 0) : True := by
  fail_if_success
    have dtrCheck : (Nat.gcd (Nat.factorial n + 1) (Nat.factorial (n + 1) + 1) = 1) := by simp
  fail_if_success
    have dtrCheck : (Nat.gcd (Nat.factorial n + 1) (Nat.factorial (n + 1) + 1) = 1) := by omega
  fail_if_success
    have dtrCheck : (Nat.gcd (Nat.factorial n + 1) (Nat.factorial (n + 1) + 1) = 1) := by linarith
  fail_if_success
    have dtrCheck : (Nat.gcd (Nat.factorial n + 1) (Nat.factorial (n + 1) + 1) = 1) := by ring
  fail_if_success
    have dtrCheck : (Nat.gcd (Nat.factorial n + 1) (Nat.factorial (n + 1) + 1) = 1) := by norm_num
  fail_if_success
    have dtrCheck : (Nat.gcd (Nat.factorial n + 1) (Nat.factorial (n + 1) + 1) = 1) := by nlinarith
  fail_if_success
    have dtrCheck : (Nat.gcd (Nat.factorial n + 1) (Nat.factorial (n + 1) + 1) = 1) := by positivity
  fail_if_success
    have dtrCheck : (Nat.gcd (Nat.factorial n + 1) (Nat.factorial (n + 1) + 1) = 1) := by rfl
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

def PoolProp_F0843 (p q r : ℕ) (hpqr : p.Prime ∧ q.Prime ∧ r.Prime) (h : 2 * p + 3 * q = 6 * r) : Prop := (p + q + r = 7)
#print axioms PoolProp_F0843
example (p q r : ℕ) (hpqr : p.Prime ∧ q.Prime ∧ r.Prime) (h : 2 * p + 3 * q = 6 * r) : True := by
  fail_if_success
    have dtrCheck : (p + q + r = 7) := by simp
  fail_if_success
    have dtrCheck : (p + q + r = 7) := by omega
  fail_if_success
    have dtrCheck : (p + q + r = 7) := by linarith
  fail_if_success
    have dtrCheck : (p + q + r = 7) := by ring
  fail_if_success
    have dtrCheck : (p + q + r = 7) := by norm_num
  fail_if_success
    have dtrCheck : (p + q + r = 7) := by nlinarith
  fail_if_success
    have dtrCheck : (p + q + r = 7) := by positivity
  fail_if_success
    have dtrCheck : (p + q + r = 7) := by rfl
  trivial

def PoolProp_M168  : Prop := (IsLeast {t : ℕ | ∃ (n k : ℕ), 0 < n ∧ 0 < k ∧ (n / k : ℚ) ∈ Set.Ioo 5 6 ∧ t = Nat.lcm n k / Nat.gcd n k} (22))
#print axioms PoolProp_M168
example  : True := by
  fail_if_success
    have dtrCheck : (IsLeast {t : ℕ | ∃ (n k : ℕ), 0 < n ∧ 0 < k ∧ (n / k : ℚ) ∈ Set.Ioo 5 6 ∧ t = Nat.lcm n k / Nat.gcd n k} (22)) := by simp
  fail_if_success
    have dtrCheck : (IsLeast {t : ℕ | ∃ (n k : ℕ), 0 < n ∧ 0 < k ∧ (n / k : ℚ) ∈ Set.Ioo 5 6 ∧ t = Nat.lcm n k / Nat.gcd n k} (22)) := by omega
  fail_if_success
    have dtrCheck : (IsLeast {t : ℕ | ∃ (n k : ℕ), 0 < n ∧ 0 < k ∧ (n / k : ℚ) ∈ Set.Ioo 5 6 ∧ t = Nat.lcm n k / Nat.gcd n k} (22)) := by linarith
  fail_if_success
    have dtrCheck : (IsLeast {t : ℕ | ∃ (n k : ℕ), 0 < n ∧ 0 < k ∧ (n / k : ℚ) ∈ Set.Ioo 5 6 ∧ t = Nat.lcm n k / Nat.gcd n k} (22)) := by ring
  fail_if_success
    have dtrCheck : (IsLeast {t : ℕ | ∃ (n k : ℕ), 0 < n ∧ 0 < k ∧ (n / k : ℚ) ∈ Set.Ioo 5 6 ∧ t = Nat.lcm n k / Nat.gcd n k} (22)) := by norm_num
  fail_if_success
    have dtrCheck : (IsLeast {t : ℕ | ∃ (n k : ℕ), 0 < n ∧ 0 < k ∧ (n / k : ℚ) ∈ Set.Ioo 5 6 ∧ t = Nat.lcm n k / Nat.gcd n k} (22)) := by nlinarith
  fail_if_success
    have dtrCheck : (IsLeast {t : ℕ | ∃ (n k : ℕ), 0 < n ∧ 0 < k ∧ (n / k : ℚ) ∈ Set.Ioo 5 6 ∧ t = Nat.lcm n k / Nat.gcd n k} (22)) := by positivity
  fail_if_success
    have dtrCheck : (IsLeast {t : ℕ | ∃ (n k : ℕ), 0 < n ∧ 0 < k ∧ (n / k : ℚ) ∈ Set.Ioo 5 6 ∧ t = Nat.lcm n k / Nat.gcd n k} (22)) := by rfl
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

def PoolProp_F4684 (m n : ℕ) : Prop := (m ! * n ! * (m + n)! ∣ (2 * m)! * (2 * n)!)
#print axioms PoolProp_F4684
example (m n : ℕ) : True := by
  fail_if_success
    have dtrCheck : (m ! * n ! * (m + n)! ∣ (2 * m)! * (2 * n)!) := by simp
  fail_if_success
    have dtrCheck : (m ! * n ! * (m + n)! ∣ (2 * m)! * (2 * n)!) := by omega
  fail_if_success
    have dtrCheck : (m ! * n ! * (m + n)! ∣ (2 * m)! * (2 * n)!) := by linarith
  fail_if_success
    have dtrCheck : (m ! * n ! * (m + n)! ∣ (2 * m)! * (2 * n)!) := by ring
  fail_if_success
    have dtrCheck : (m ! * n ! * (m + n)! ∣ (2 * m)! * (2 * n)!) := by norm_num
  fail_if_success
    have dtrCheck : (m ! * n ! * (m + n)! ∣ (2 * m)! * (2 * n)!) := by nlinarith
  fail_if_success
    have dtrCheck : (m ! * n ! * (m + n)! ∣ (2 * m)! * (2 * n)!) := by positivity
  fail_if_success
    have dtrCheck : (m ! * n ! * (m + n)! ∣ (2 * m)! * (2 * n)!) := by rfl
  trivial

def PoolProp_F2419 (n : ℤ) (hn : n > 0) : Prop := (∃ a b : ℤ, a > 0 ∧ b > 0 ∧ n ∣ 4 * a^2 + 9 * b^2 - 1)
#print axioms PoolProp_F2419
example (n : ℤ) (hn : n > 0) : True := by
  fail_if_success
    have dtrCheck : (∃ a b : ℤ, a > 0 ∧ b > 0 ∧ n ∣ 4 * a^2 + 9 * b^2 - 1) := by simp
  fail_if_success
    have dtrCheck : (∃ a b : ℤ, a > 0 ∧ b > 0 ∧ n ∣ 4 * a^2 + 9 * b^2 - 1) := by omega
  fail_if_success
    have dtrCheck : (∃ a b : ℤ, a > 0 ∧ b > 0 ∧ n ∣ 4 * a^2 + 9 * b^2 - 1) := by linarith
  fail_if_success
    have dtrCheck : (∃ a b : ℤ, a > 0 ∧ b > 0 ∧ n ∣ 4 * a^2 + 9 * b^2 - 1) := by ring
  fail_if_success
    have dtrCheck : (∃ a b : ℤ, a > 0 ∧ b > 0 ∧ n ∣ 4 * a^2 + 9 * b^2 - 1) := by norm_num
  fail_if_success
    have dtrCheck : (∃ a b : ℤ, a > 0 ∧ b > 0 ∧ n ∣ 4 * a^2 + 9 * b^2 - 1) := by nlinarith
  fail_if_success
    have dtrCheck : (∃ a b : ℤ, a > 0 ∧ b > 0 ∧ n ∣ 4 * a^2 + 9 * b^2 - 1) := by positivity
  fail_if_success
    have dtrCheck : (∃ a b : ℤ, a > 0 ∧ b > 0 ∧ n ∣ 4 * a^2 + 9 * b^2 - 1) := by rfl
  trivial

def PoolProp_M008 (u v : ℕ) (S : Set ℕ) (h₀ : ∀ n : ℕ, n ∈ S ↔ 0 < n ∧ 14 * n % 100 = 46) (h₁ : IsLeast S u) (h₂ : IsLeast (S \ {u}) v) : Prop := ((u + v : ℚ) / 2 = (64))
#print axioms PoolProp_M008
example (u v : ℕ) (S : Set ℕ) (h₀ : ∀ n : ℕ, n ∈ S ↔ 0 < n ∧ 14 * n % 100 = 46) (h₁ : IsLeast S u) (h₂ : IsLeast (S \ {u}) v) : True := by
  fail_if_success
    have dtrCheck : ((u + v : ℚ) / 2 = (64)) := by simp
  fail_if_success
    have dtrCheck : ((u + v : ℚ) / 2 = (64)) := by omega
  fail_if_success
    have dtrCheck : ((u + v : ℚ) / 2 = (64)) := by linarith
  fail_if_success
    have dtrCheck : ((u + v : ℚ) / 2 = (64)) := by ring
  fail_if_success
    have dtrCheck : ((u + v : ℚ) / 2 = (64)) := by norm_num
  fail_if_success
    have dtrCheck : ((u + v : ℚ) / 2 = (64)) := by nlinarith
  fail_if_success
    have dtrCheck : ((u + v : ℚ) / 2 = (64)) := by positivity
  fail_if_success
    have dtrCheck : ((u + v : ℚ) / 2 = (64)) := by rfl
  trivial

