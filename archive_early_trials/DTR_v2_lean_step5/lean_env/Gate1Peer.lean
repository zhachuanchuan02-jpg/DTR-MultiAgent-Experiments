import Mathlib
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 2000
set_option linter.unusedVariables false
set_option pp.proofs true
set_option pp.fullNames true
open scoped Real Nat Topology Polynomial BigOperators
namespace Edge0
theorem DtrLemma21 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide
theorem DtrLemma33 (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  exact (@DtrLemma21 x y h₀ h₁)
#print DtrLemma33
#print axioms DtrLemma33
end Edge0
namespace Edge1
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
#print DtrLemma62
#print axioms DtrLemma62
end Edge1
