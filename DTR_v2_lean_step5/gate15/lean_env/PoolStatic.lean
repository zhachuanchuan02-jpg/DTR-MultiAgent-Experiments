import Mathlib
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedVariables false
set_option maxHeartbeats 450000
set_option maxRecDepth 2000
open scoped Real Nat Topology Polynomial BigOperators

def PoolProp_F0013 (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (a : ℝ) (h : a = ∑ i : Fin n, x i / n) : Prop := (∑ k : Fin n, (x k - a) ^ 2 ≤ ((1 : ℝ)/2) * (∑ k : Fin n, |x k - a|) ^ 2)
#print axioms PoolProp_F0013
example (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (a : ℝ) (h : a = ∑ i : Fin n, x i / n) : True := by
  fail_if_success
    have dtrCheck : (∑ k : Fin n, (x k - a) ^ 2 ≤ ((1 : ℝ)/2) * (∑ k : Fin n, |x k - a|) ^ 2) := by simp
  fail_if_success
    have dtrCheck : (∑ k : Fin n, (x k - a) ^ 2 ≤ ((1 : ℝ)/2) * (∑ k : Fin n, |x k - a|) ^ 2) := by omega
  fail_if_success
    have dtrCheck : (∑ k : Fin n, (x k - a) ^ 2 ≤ ((1 : ℝ)/2) * (∑ k : Fin n, |x k - a|) ^ 2) := by linarith
  fail_if_success
    have dtrCheck : (∑ k : Fin n, (x k - a) ^ 2 ≤ ((1 : ℝ)/2) * (∑ k : Fin n, |x k - a|) ^ 2) := by ring
  fail_if_success
    have dtrCheck : (∑ k : Fin n, (x k - a) ^ 2 ≤ ((1 : ℝ)/2) * (∑ k : Fin n, |x k - a|) ^ 2) := by norm_num
  fail_if_success
    have dtrCheck : (∑ k : Fin n, (x k - a) ^ 2 ≤ ((1 : ℝ)/2) * (∑ k : Fin n, |x k - a|) ^ 2) := by nlinarith
  fail_if_success
    have dtrCheck : (∑ k : Fin n, (x k - a) ^ 2 ≤ ((1 : ℝ)/2) * (∑ k : Fin n, |x k - a|) ^ 2) := by positivity
  fail_if_success
    have dtrCheck : (∑ k : Fin n, (x k - a) ^ 2 ≤ ((1 : ℝ)/2) * (∑ k : Fin n, |x k - a|) ^ 2) := by rfl
  trivial

def PoolProp_M159  : Prop := (IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13))
#print axioms PoolProp_M159
example  : True := by
  fail_if_success
    have dtrCheck : (IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13)) := by simp
  fail_if_success
    have dtrCheck : (IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13)) := by omega
  fail_if_success
    have dtrCheck : (IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13)) := by linarith
  fail_if_success
    have dtrCheck : (IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13)) := by ring
  fail_if_success
    have dtrCheck : (IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13)) := by norm_num
  fail_if_success
    have dtrCheck : (IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13)) := by nlinarith
  fail_if_success
    have dtrCheck : (IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13)) := by positivity
  fail_if_success
    have dtrCheck : (IsGreatest {Nat.gcd (n + 7) (2 * n + 1) | (n : ℕ) (hn : 0 < n)} (13)) := by rfl
  trivial

def PoolProp_F0137 (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : Prop := (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ Nat.Coprime m n)
#print axioms PoolProp_F0137
example (s : Finset ℕ) (h₀ : s ⊆ Finset.Icc 1 100) (h₁ : s.card = 51) : True := by
  fail_if_success
    have dtrCheck : (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ Nat.Coprime m n) := by simp
  fail_if_success
    have dtrCheck : (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ Nat.Coprime m n) := by omega
  fail_if_success
    have dtrCheck : (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ Nat.Coprime m n) := by linarith
  fail_if_success
    have dtrCheck : (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ Nat.Coprime m n) := by ring
  fail_if_success
    have dtrCheck : (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ Nat.Coprime m n) := by norm_num
  fail_if_success
    have dtrCheck : (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ Nat.Coprime m n) := by nlinarith
  fail_if_success
    have dtrCheck : (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ Nat.Coprime m n) := by positivity
  fail_if_success
    have dtrCheck : (∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ Nat.Coprime m n) := by rfl
  trivial

def PoolProp_M224  : Prop := (IsGreatest {y : ℝ | ∃ a b : ℝ, 1 < b ∧ b ≤ a ∧ y = Real.logb a (a / b) + Real.logb b (b / a)} (0))
#print axioms PoolProp_M224
example  : True := by
  fail_if_success
    have dtrCheck : (IsGreatest {y : ℝ | ∃ a b : ℝ, 1 < b ∧ b ≤ a ∧ y = Real.logb a (a / b) + Real.logb b (b / a)} (0)) := by simp
  fail_if_success
    have dtrCheck : (IsGreatest {y : ℝ | ∃ a b : ℝ, 1 < b ∧ b ≤ a ∧ y = Real.logb a (a / b) + Real.logb b (b / a)} (0)) := by omega
  fail_if_success
    have dtrCheck : (IsGreatest {y : ℝ | ∃ a b : ℝ, 1 < b ∧ b ≤ a ∧ y = Real.logb a (a / b) + Real.logb b (b / a)} (0)) := by linarith
  fail_if_success
    have dtrCheck : (IsGreatest {y : ℝ | ∃ a b : ℝ, 1 < b ∧ b ≤ a ∧ y = Real.logb a (a / b) + Real.logb b (b / a)} (0)) := by ring
  fail_if_success
    have dtrCheck : (IsGreatest {y : ℝ | ∃ a b : ℝ, 1 < b ∧ b ≤ a ∧ y = Real.logb a (a / b) + Real.logb b (b / a)} (0)) := by norm_num
  fail_if_success
    have dtrCheck : (IsGreatest {y : ℝ | ∃ a b : ℝ, 1 < b ∧ b ≤ a ∧ y = Real.logb a (a / b) + Real.logb b (b / a)} (0)) := by nlinarith
  fail_if_success
    have dtrCheck : (IsGreatest {y : ℝ | ∃ a b : ℝ, 1 < b ∧ b ≤ a ∧ y = Real.logb a (a / b) + Real.logb b (b / a)} (0)) := by positivity
  fail_if_success
    have dtrCheck : (IsGreatest {y : ℝ | ∃ a b : ℝ, 1 < b ∧ b ≤ a ∧ y = Real.logb a (a / b) + Real.logb b (b / a)} (0)) := by rfl
  trivial

def PoolProp_F2634 (a b : ℕ) (h : 0 < a ∧ 0 < b) : Prop := (Nat.Prime (a ^ 4 + 4 * b ^ 4) ↔ (a = 1 ∧ b = 1))
#print axioms PoolProp_F2634
example (a b : ℕ) (h : 0 < a ∧ 0 < b) : True := by
  fail_if_success
    have dtrCheck : (Nat.Prime (a ^ 4 + 4 * b ^ 4) ↔ (a = 1 ∧ b = 1)) := by simp
  fail_if_success
    have dtrCheck : (Nat.Prime (a ^ 4 + 4 * b ^ 4) ↔ (a = 1 ∧ b = 1)) := by omega
  fail_if_success
    have dtrCheck : (Nat.Prime (a ^ 4 + 4 * b ^ 4) ↔ (a = 1 ∧ b = 1)) := by linarith
  fail_if_success
    have dtrCheck : (Nat.Prime (a ^ 4 + 4 * b ^ 4) ↔ (a = 1 ∧ b = 1)) := by ring
  fail_if_success
    have dtrCheck : (Nat.Prime (a ^ 4 + 4 * b ^ 4) ↔ (a = 1 ∧ b = 1)) := by norm_num
  fail_if_success
    have dtrCheck : (Nat.Prime (a ^ 4 + 4 * b ^ 4) ↔ (a = 1 ∧ b = 1)) := by nlinarith
  fail_if_success
    have dtrCheck : (Nat.Prime (a ^ 4 + 4 * b ^ 4) ↔ (a = 1 ∧ b = 1)) := by positivity
  fail_if_success
    have dtrCheck : (Nat.Prime (a ^ 4 + 4 * b ^ 4) ↔ (a = 1 ∧ b = 1)) := by rfl
  trivial

def PoolProp_M017  : Prop := (∏ k ∈ Finset.Icc (1 : ℕ) 501, ((4 : ℝ) * k + 4) / (4 * k) = (502))
#print axioms PoolProp_M017
example  : True := by
  fail_if_success
    have dtrCheck : (∏ k ∈ Finset.Icc (1 : ℕ) 501, ((4 : ℝ) * k + 4) / (4 * k) = (502)) := by simp
  fail_if_success
    have dtrCheck : (∏ k ∈ Finset.Icc (1 : ℕ) 501, ((4 : ℝ) * k + 4) / (4 * k) = (502)) := by omega
  fail_if_success
    have dtrCheck : (∏ k ∈ Finset.Icc (1 : ℕ) 501, ((4 : ℝ) * k + 4) / (4 * k) = (502)) := by linarith
  fail_if_success
    have dtrCheck : (∏ k ∈ Finset.Icc (1 : ℕ) 501, ((4 : ℝ) * k + 4) / (4 * k) = (502)) := by ring
  fail_if_success
    have dtrCheck : (∏ k ∈ Finset.Icc (1 : ℕ) 501, ((4 : ℝ) * k + 4) / (4 * k) = (502)) := by norm_num
  fail_if_success
    have dtrCheck : (∏ k ∈ Finset.Icc (1 : ℕ) 501, ((4 : ℝ) * k + 4) / (4 * k) = (502)) := by nlinarith
  fail_if_success
    have dtrCheck : (∏ k ∈ Finset.Icc (1 : ℕ) 501, ((4 : ℝ) * k + 4) / (4 * k) = (502)) := by positivity
  fail_if_success
    have dtrCheck : (∏ k ∈ Finset.Icc (1 : ℕ) 501, ((4 : ℝ) * k + 4) / (4 * k) = (502)) := by rfl
  trivial

def PoolProp_F2864 (a b : ℤ) (f : ℝ → ℝ) (hf : ∀ x, f x = x ^ 2 + a * x + b) (h : ∀ x : ℤ, f x > 0) : Prop := (∀ x : ℝ, f x ≥ 0)
#print axioms PoolProp_F2864
example (a b : ℤ) (f : ℝ → ℝ) (hf : ∀ x, f x = x ^ 2 + a * x + b) (h : ∀ x : ℤ, f x > 0) : True := by
  fail_if_success
    have dtrCheck : (∀ x : ℝ, f x ≥ 0) := by simp
  fail_if_success
    have dtrCheck : (∀ x : ℝ, f x ≥ 0) := by omega
  fail_if_success
    have dtrCheck : (∀ x : ℝ, f x ≥ 0) := by linarith
  fail_if_success
    have dtrCheck : (∀ x : ℝ, f x ≥ 0) := by ring
  fail_if_success
    have dtrCheck : (∀ x : ℝ, f x ≥ 0) := by norm_num
  fail_if_success
    have dtrCheck : (∀ x : ℝ, f x ≥ 0) := by nlinarith
  fail_if_success
    have dtrCheck : (∀ x : ℝ, f x ≥ 0) := by positivity
  fail_if_success
    have dtrCheck : (∀ x : ℝ, f x ≥ 0) := by rfl
  trivial

def PoolProp_M095  : Prop := (IsGreatest { x^2 - 6 * x + y^2 | (x : ℝ) (y : ℝ) (h₀ : abs (x + y) + abs (x - y) = 2)} (8))
#print axioms PoolProp_M095
example  : True := by
  fail_if_success
    have dtrCheck : (IsGreatest { x^2 - 6 * x + y^2 | (x : ℝ) (y : ℝ) (h₀ : abs (x + y) + abs (x - y) = 2)} (8)) := by simp
  fail_if_success
    have dtrCheck : (IsGreatest { x^2 - 6 * x + y^2 | (x : ℝ) (y : ℝ) (h₀ : abs (x + y) + abs (x - y) = 2)} (8)) := by omega
  fail_if_success
    have dtrCheck : (IsGreatest { x^2 - 6 * x + y^2 | (x : ℝ) (y : ℝ) (h₀ : abs (x + y) + abs (x - y) = 2)} (8)) := by linarith
  fail_if_success
    have dtrCheck : (IsGreatest { x^2 - 6 * x + y^2 | (x : ℝ) (y : ℝ) (h₀ : abs (x + y) + abs (x - y) = 2)} (8)) := by ring
  fail_if_success
    have dtrCheck : (IsGreatest { x^2 - 6 * x + y^2 | (x : ℝ) (y : ℝ) (h₀ : abs (x + y) + abs (x - y) = 2)} (8)) := by norm_num
  fail_if_success
    have dtrCheck : (IsGreatest { x^2 - 6 * x + y^2 | (x : ℝ) (y : ℝ) (h₀ : abs (x + y) + abs (x - y) = 2)} (8)) := by nlinarith
  fail_if_success
    have dtrCheck : (IsGreatest { x^2 - 6 * x + y^2 | (x : ℝ) (y : ℝ) (h₀ : abs (x + y) + abs (x - y) = 2)} (8)) := by positivity
  fail_if_success
    have dtrCheck : (IsGreatest { x^2 - 6 * x + y^2 | (x : ℝ) (y : ℝ) (h₀ : abs (x + y) + abs (x - y) = 2)} (8)) := by rfl
  trivial

