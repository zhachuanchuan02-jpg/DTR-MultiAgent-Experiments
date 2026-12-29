import Mathlib
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 2000
open scoped Real Nat Topology Polynomial BigOperators
-- External sanity witnesses. Excluded from all solver metrics.
namespace WitnessF3647
theorem DtrGoal (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : (∀ t, f t = -t + 1) ∨ (∀ t, f t = t + 1) := by
  have affine (x : ℝ) : f x = (f 1 - 1) * x + 1 := by
    have u := h (x+1) 1
    rw [add_assoc] at u
    linear_combination f 1 * h x 1 - f x * h 1 1 + u - h x (1+1)
  have z : f 1 * (f 1 - 2) = 0 := by
    linear_combination h 1 1 + affine (1+1)
  rcases mul_eq_zero.mp z with hz | hz
  · left
    intro t
    rw [affine t, hz]
    ring
  · right
    intro t
    rw [affine t, sub_eq_zero.mp hz]
    ring
example (f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y) : ((∀ t, f t = -t + 1) ∨ (∀ t, f t = t + 1)) := @DtrGoal f h
#print axioms DtrGoal
end WitnessF3647
namespace WitnessF3746
theorem DtrGoal (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : 11 ∣ x ∧ 11 ∣ y := by
  obtain ⟨m, hm⟩ := h₀
  obtain ⟨n, hn⟩ := h₁
  have div : (11 : ℤ) ∣ m^2 + n^2 := ⟨x + y, by linarith⟩
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd (m^2 + n^2) 11).mpr div
  push_cast at zero
  have finite_check : ∀ a b : ZMod 11, a^2 + b^2 = 0 → a = 0 ∧ b = 0 := by decide
  obtain ⟨hm0, hn0⟩ := finite_check _ _ zero
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m 11).mp hm0
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n 11).mp hn0
  norm_num at hs ht
  rw [hs] at hm
  rw [ht] at hn
  constructor
  · refine ⟨6 * t^2 - 5 * s^2, ?_⟩
    linarith
  · refine ⟨6 * s^2 - 5 * t^2, ?_⟩
    linarith
example (x y : ℤ) (h₀ : ∃ m, m^2 = 5 * x + 6 * y) (h₁ : ∃ n, n^2 = 6 * x + 5 * y) : (11 ∣ x ∧ 11 ∣ y) := @DtrGoal x y h₀ h₁
#print axioms DtrGoal
end WitnessF3746
namespace WitnessF2423
theorem DtrGoal (f : ℤ → ℤ) : (∀ x y, f (-f x - f y) = 1 - x - y) ↔ ∀ x, f x = x - 1 := by
  constructor
  · intro rel
    have inj : Function.Injective f := by
      intro x y he
      have u := rel x 0
      rw [he, rel y 0] at u
      omega
    let a := f 1 - f 0
    have step (x : ℤ) : f (x + 1) = f x + a := by
      have e : -f x - f 1 = -f (x + 1) - f 0 := by
        apply inj
        rw [rel, rel]
        omega
      dsimp [a]
      omega
    have affine (x : ℤ) : f x = a * x + f 0 := by
      induction x using Int.induction_on with
      | zero => ring
      | succ n ih => rw [step, ih]; ring
      | pred n ih =>
        have e := step (-(n : ℤ) - 1)
        rw [sub_add_cancel, ih] at e
        linear_combination -e
    have t0 := rel 0 0
    have t1 := rel 1 0
    rw [affine (-f 0 - f 0)] at t0
    rw [affine (-f 1 - f 0), affine 1] at t1
    have z : (a - 1) * (a + 1) = 0 := by linear_combination t0 - t1
    rcases mul_eq_zero.mp z with hz | hz
    · have ha : a = 1 := by omega
      rw [ha] at t0
      intro x
      rw [affine x, ha]
      omega
    · have ha : a = -1 := by omega
      rw [ha] at t0
      omega
  · intro h x y
    rw [h, h, h]
    ring
example (f : ℤ → ℤ) : ((∀ x y, f (-f x - f y) = 1 - x - y) ↔ ∀ x, f x = x - 1) := @DtrGoal f
#print axioms DtrGoal
end WitnessF2423
