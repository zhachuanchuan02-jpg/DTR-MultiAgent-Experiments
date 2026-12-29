import Mathlib
set_option autoImplicit false
set_option Elab.async false
open scoped Real Nat Topology Polynomial BigOperators

section

theorem Port_F0019 : (∀ {a b : ℤ} (_ : 0 < a) (h₀ : 0 < b) (h₁ : (11111 + a) * (11111 - b) = 123456789), (4 ∣ a - b)) ↔ (∀ {a b : ℤ} (anonHyp1 : 0 < a) (h₀ : 0 < b) (h₁ : (11111 + a) * (11111 - b) = 123456789), (4 ∣ a - b)) := Iff.rfl
#print axioms Port_F0019
end

section

theorem Port_F1336 : (∀ (m n k : ℤ) (_ : 0 < m) (h₀ : 0 < n) (h₁ : 0 < k) (h₂ : m^2 + n = k^2 + k), (m ≤ n)) ↔ (∀ (m n k : ℤ) (anonHyp1 : 0 < m) (h₀ : 0 < n) (h₁ : 0 < k) (h₂ : m^2 + n = k^2 + k), (m ≤ n)) := Iff.rfl
#print axioms Port_F1336
end

section

theorem Port_M040 : (∀ (a b : ℕ) (h₀ : Nat.Prime a) (h₁ : Nat.Prime b) (h₂ : Nat.Prime (a + b)) (h₃ : Nat.Prime (a - b : ℕ)), (letI P : ℕ → Prop := (Nat.Prime); P (a + b + ((a - b : ℕ) + (a + b))))) ↔ (∀ (a b : ℕ) (h₀ : Nat.Prime a) (h₁ : Nat.Prime b) (h₂ : Nat.Prime (a + b)) (h₃ : Nat.Prime (a - b : ℕ)), (Nat.Prime (a + b + ((a - b : ℕ) + (a + b))))) := Iff.rfl
#print axioms Port_M040
end

section

theorem Port_M099 : (∀ (a r : ℝ) (u : ℕ → ℝ) (h₀ : ∀ k, u k = a * r ^ k) (h₁ : u 1 = 2) (h₂ : u 3 = 6), (let a := (2 / Real.sqrt 3); u 0 = a ∨ u 0 = -a)) ↔ (∀ (a r : ℝ) (u : ℕ → ℝ) (h₀ : ∀ k, u k = a * r ^ k) (h₁ : u 1 = 2) (h₂ : u 3 = 6), (u 0 = (2 / Real.sqrt 3) ∨ u 0 = -(2 / Real.sqrt 3))) := Iff.rfl
#print axioms Port_M099
end
