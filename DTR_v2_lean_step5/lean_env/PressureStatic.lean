import Mathlib
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedVariables false
set_option maxHeartbeats 450000
set_option maxRecDepth 2000
open scoped Real Nat Topology Polynomial BigOperators

def PoolProp_F3244 {f : ℝ → ℝ} (hf : ∀ x y, |f x - f y| ≤ |x - y|) (hk : ∃ k > 0, f^[k] 0 = 0) : Prop := (f 0 = 0 ∨ f (f 0) = 0)
#print axioms PoolProp_F3244
example {f : ℝ → ℝ} (hf : ∀ x y, |f x - f y| ≤ |x - y|) (hk : ∃ k > 0, f^[k] 0 = 0) : True := by
  fail_if_success
    have dtrCheck : (f 0 = 0 ∨ f (f 0) = 0) := by simp
  fail_if_success
    have dtrCheck : (f 0 = 0 ∨ f (f 0) = 0) := by omega
  fail_if_success
    have dtrCheck : (f 0 = 0 ∨ f (f 0) = 0) := by linarith
  fail_if_success
    have dtrCheck : (f 0 = 0 ∨ f (f 0) = 0) := by ring
  fail_if_success
    have dtrCheck : (f 0 = 0 ∨ f (f 0) = 0) := by norm_num
  fail_if_success
    have dtrCheck : (f 0 = 0 ∨ f (f 0) = 0) := by nlinarith
  fail_if_success
    have dtrCheck : (f 0 = 0 ∨ f (f 0) = 0) := by positivity
  fail_if_success
    have dtrCheck : (f 0 = 0 ∨ f (f 0) = 0) := by rfl
  trivial

def PoolProp_F0666 (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (h : a^2 / (1 + a^2) + b^2 / (1 + b^2) + c^2 / (1 + c^2) + d^2 / (1 + d^2) = 1) : Prop := (a * b * c * d ≤ 1 / 9)
#print axioms PoolProp_F0666
example (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (h : a^2 / (1 + a^2) + b^2 / (1 + b^2) + c^2 / (1 + c^2) + d^2 / (1 + d^2) = 1) : True := by
  fail_if_success
    have dtrCheck : (a * b * c * d ≤ 1 / 9) := by simp
  fail_if_success
    have dtrCheck : (a * b * c * d ≤ 1 / 9) := by omega
  fail_if_success
    have dtrCheck : (a * b * c * d ≤ 1 / 9) := by linarith
  fail_if_success
    have dtrCheck : (a * b * c * d ≤ 1 / 9) := by ring
  fail_if_success
    have dtrCheck : (a * b * c * d ≤ 1 / 9) := by norm_num
  fail_if_success
    have dtrCheck : (a * b * c * d ≤ 1 / 9) := by nlinarith
  fail_if_success
    have dtrCheck : (a * b * c * d ≤ 1 / 9) := by positivity
  fail_if_success
    have dtrCheck : (a * b * c * d ≤ 1 / 9) := by rfl
  trivial

