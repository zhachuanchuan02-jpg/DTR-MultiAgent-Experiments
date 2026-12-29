import Mathlib
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
open scoped Real Nat Topology Polynomial BigOperators
namespace CalibrationTipOnly

-- Mathematical checks of public statements. Never appended to a solver request.
theorem counterexample :
    ∃ f : ℝ → ℝ, (∀ x y, f x * f y = f (x + y) + x * y) ∧
          f 0 = 1 ∧ ¬ (∀ x : ℝ, f x * (f 1 - 1) = x) := by
  refine ⟨fun t => t + 1, ?_, ?_, ?_⟩
  · intro x y
    ring
  · norm_num
  · intro eqn
    have hx := eqn 0
    norm_num at hx

theorem productAtUnit (f : ℝ → ℝ)
    (h : ∀ x y, f x * f y = f (x + y) + x * y) (hz : f 0 = 1) :
    f 1 * f (-1) = 0 := by
  rw [h, add_neg_cancel, hz]
  ring

#print axioms counterexample
#print axioms productAtUnit
end CalibrationTipOnly
