import Mathlib
set_option autoImplicit false
set_option Elab.async false
namespace PilotOverlap
-- Only calibration diagnostics. Original problem hypotheses are deliberately unavailable.
theorem F3746_L31_L21  : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) ↔ (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := Iff.rfl
#print axioms F3746_L31_L21
theorem F3746_L32_L21  : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) ↔ (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := Iff.rfl
#print axioms F3746_L32_L21
theorem F3746_L33_L21  : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) ↔ (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := Iff.rfl
#print axioms F3746_L33_L21
theorem F3746_L34_L21  : (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) ↔ (∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) := Iff.rfl
#print axioms F3746_L34_L21
theorem F3647_L33_L24 (f : ℝ → ℝ) : (f 0 * (f 0 - 1) = 0) ↔ (f 0 * f 0 = f 0) := by
  constructor <;> intro u <;> linarith
#print axioms F3647_L33_L24
theorem F3647_L34_L24 (f : ℝ → ℝ) : (f 0 * f 0 = f 0) ↔ (f 0 * f 0 = f 0) := Iff.rfl
#print axioms F3647_L34_L24
end PilotOverlap
