import Mathlib
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 2000
set_option linter.unusedVariables false
open scoped Real Nat Topology Polynomial BigOperators

section
open Lean Elab Command
/- Restore the initial environment after each declaration. Matchers generated
   from tuple patterns may refer to the containing theorem by its name.
   Keep the same stable name for the tested theorem, with no cross-item imports. -/
elab "#dtr_static " n:ident " in " c:command : command => do
  let saved ← getEnv
  try
    elabCommand c
    let env ← getEnv
    let some (.thmInfo target) := env.find? `DtrGoal | throwError "missing theorem"
    let .forallE _ t rhs _ := target.type | throwError "missing domain"
    unless rhs == t do throwError "domain/codomain mismatch"
    for e in [target.type, target.value, t] do
      if e.hasMVar || e.hasLooseBVars || e.hasFVar || e.hasSorry then
        throwError "not a clean closed target"
    let ax ← liftCoreM (collectAxioms `DtrGoal)
    unless ax.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms {ax}"
    logInfo m!"DTR_STATIC {n.getId} {hash t} {ax}"
  finally
    setEnv saved
end

section

#dtr_static DtrB_F0012 in theorem DtrGoal : ((Set.Infinite {(m, n) : ℕ × ℕ | m > 0 ∧ n > 0 ∧ m^2 + 25 * n^2 = 10 * m * n + 7 * (m + n)})) → ((Set.Infinite {(m, n) : ℕ × ℕ | m > 0 ∧ n > 0 ∧ m^2 + 25 * n^2 = 10 * m * n + 7 * (m + n)})) := id
end

section

#dtr_static DtrB_F0019 in theorem DtrGoal : (∀ {a b : ℤ} (anonHyp1 : 0 < a) (h₀ : 0 < b) (h₁ : (11111 + a) * (11111 - b) = 123456789), (4 ∣ a - b)) → (∀ {a b : ℤ} (anonHyp1 : 0 < a) (h₀ : 0 < b) (h₁ : (11111 + a) * (11111 - b) = 123456789), (4 ∣ a - b)) := id
end

section

#dtr_static DtrB_F0021 in theorem DtrGoal : ((¬∃ (x y z : ℤ), x > 0 ∧ y > 0 ∧ z > 0 ∧ x^3 + 2 * y^3 = 4 * z^3)) → ((¬∃ (x y z : ℤ), x > 0 ∧ y > 0 ∧ z > 0 ∧ x^3 + 2 * y^3 = 4 * z^3)) := id
end

section

#dtr_static DtrB_F0033 in theorem DtrGoal : (∀ {x : ℕ → ℝ} (h : ∀ n, ∑ i ∈ Finset.range (n + 1), x i ^ 3 = (∑ i ∈ Finset.range (n + 1), x i) ^ 2), (∀ n, ∃ m, ∑ i ∈ Finset.range (n + 1), x i = m * (m + 1) / 2)) → (∀ {x : ℕ → ℝ} (h : ∀ n, ∑ i ∈ Finset.range (n + 1), x i ^ 3 = (∑ i ∈ Finset.range (n + 1), x i) ^ 2), (∀ n, ∃ m, ∑ i ∈ Finset.range (n + 1), x i = m * (m + 1) / 2)) := id
end

section

#dtr_static DtrB_F0043 in theorem DtrGoal : (∀ (a b c : ℝ) (ha : |a| < 1) (hb : |b| < 1) (hc : |c| < 1), (a * b + b * c + c * a + 1 > 0)) → (∀ (a b c : ℝ) (ha : |a| < 1) (hb : |b| < 1) (hc : |c| < 1), (a * b + b * c + c * a + 1 > 0)) := id
end

section

#dtr_static DtrB_F0055 in theorem DtrGoal : (∀ (n : ℤ) (hn : n > 0) (h : ∃ m, m^2 = 3 * n + 1), (∃ a b c, a^2 + b^2 + c^2 = n + 1)) → (∀ (n : ℤ) (hn : n > 0) (h : ∃ m, m^2 = 3 * n + 1), (∃ a b c, a^2 + b^2 + c^2 = n + 1)) := id
end

section
open Finset
#dtr_static DtrB_F0070 in theorem DtrGoal : (∀ {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)), (G.edgeSet.ncard ≤ n * (n - 1) / 2)) → (∀ {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)), (G.edgeSet.ncard ≤ n * (n - 1) / 2)) := id
end

section

#dtr_static DtrB_F0099 in theorem DtrGoal : (∀ (f : Fin 100 → ℝ) (h : ∀ i j, f i = f j → i = j), (∃ i, f i + f ((i + 3) % 100) > f ((i + 1) % 100) + f ((i + 2) % 100))) → (∀ (f : Fin 100 → ℝ) (h : ∀ i j, f i = f j → i = j), (∃ i, f i + f ((i + 3) % 100) > f ((i + 1) % 100) + f ((i + 2) % 100))) := id
end

section

#dtr_static DtrB_F0100 in theorem DtrGoal : ((¬ ∃ x y : ℤ, x^3 + y^4 = 7)) → ((¬ ∃ x y : ℤ, x^3 + y^4 = 7)) := id
end

section

#dtr_static DtrB_F0109 in theorem DtrGoal : (∀ (n : ℕ) (h₀ : n > 0), (¬ ∃ m, m^2 = n * (n + 1) * (n + 2) * (n + 3))) → (∀ (n : ℕ) (h₀ : n > 0), (¬ ∃ m, m^2 = n * (n + 1) * (n + 2) * (n + 3))) := id
end

section

#dtr_static DtrB_F0115 in theorem DtrGoal : (∀ {n : ℤ}, (Int.gcd (12 * n + 5) (9 * n + 4) = 1)) → (∀ {n : ℤ}, (Int.gcd (12 * n + 5) (9 * n + 4) = 1)) := id
end

section
open Real
open scoped BigOperators
#dtr_static DtrB_F0123 in theorem DtrGoal : (∀ (n : ℤ) (h : n ≡ 4 [ZMOD 9]), (¬∃ x y z : ℤ, x^3 + y^3 + z^3 = n)) → (∀ (n : ℤ) (h : n ≡ 4 [ZMOD 9]), (¬∃ x y z : ℤ, x^3 + y^3 + z^3 = n)) := id
end

section
open BigOperators Real Nat Topology Rat
#dtr_static DtrB_F0133 in theorem DtrGoal : (∀ (n : ℕ) (hn : 1 < n), (¬ ∃ m, m^2 = ∑ i ∈ Finset.range n, 10^i)) → (∀ (n : ℕ) (hn : 1 < n), (¬ ∃ m, m^2 = ∑ i ∈ Finset.range n, 10^i)) := id
end

section
open Finset
#dtr_static DtrB_F0177 in theorem DtrGoal : (∀ {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : ∑ i ∈ range a, ∑ j ∈ range b, (i * b + j + 1) - ∑ i ∈ range a, ∑ j ∈ range b, (i + 1) * (j + 1) = 1200), (a + b = 21)) → (∀ {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : ∑ i ∈ range a, ∑ j ∈ range b, (i * b + j + 1) - ∑ i ∈ range a, ∑ j ∈ range b, (i + 1) * (j + 1) = 1200), (a + b = 21)) := id
end

section

#dtr_static DtrB_F0187 in theorem DtrGoal : (∀ {x : ℂ}, (x^4 + 2 * x^3 + 2 * x^2 + 2 * x + 1 = 0 ↔ x = -1 ∨ x = Complex.I ∨ x = -Complex.I)) → (∀ {x : ℂ}, (x^4 + 2 * x^3 + 2 * x^2 + 2 * x + 1 = 0 ↔ x = -1 ∨ x = Complex.I ∨ x = -Complex.I)) := id
end

section

#dtr_static DtrB_F0191 in theorem DtrGoal : (∀ (x y z : ℝ), (x * y + z = 40 ∧ x * z + y = 51 ∧ x + y + z = 19 ↔ (x = 12 ∧ y = 3 ∧ z = 4) ∨ (x = 6 ∧ y = 5.4 ∧ z = 7.6))) → (∀ (x y z : ℝ), (x * y + z = 40 ∧ x * z + y = 51 ∧ x + y + z = 19 ↔ (x = 12 ∧ y = 3 ∧ z = 4) ∨ (x = 6 ∧ y = 5.4 ∧ z = 7.6))) := id
end

section

#dtr_static DtrB_F0200 in theorem DtrGoal : (∀ (a g : ℕ → ℝ) (ha : ∃ d, ∀ n, a n = a 1 + d * (n - 1)) (hg : ∃ r, ∀ n, g n = g 1 * r ^ (n - 1)) (h : a 1 + g 1 = 0) (h' : a 2 + g 2 = 0) (h'' : a 3 + g 3 = 1) (h''' : a 4 + g 4 = 0), (a 10 + g 10 = -54)) → (∀ (a g : ℕ → ℝ) (ha : ∃ d, ∀ n, a n = a 1 + d * (n - 1)) (hg : ∃ r, ∀ n, g n = g 1 * r ^ (n - 1)) (h : a 1 + g 1 = 0) (h' : a 2 + g 2 = 0) (h'' : a 3 + g 3 = 1) (h''' : a 4 + g 4 = 0), (a 10 + g 10 = -54)) := id
end

section
open Real Set
open scoped BigOperators
#dtr_static DtrB_F0216 in theorem DtrGoal : ((IsGreatest {y | ∃ x > 0, y = sin (arctan (x/9) - arctan (x/16))} (7/25))) → ((IsGreatest {y | ∃ x > 0, y = sin (arctan (x/9) - arctan (x/16))} (7/25))) := id
end

section
open Real Int Nat Set
open scoped BigOperators
#dtr_static DtrB_F0217 in theorem DtrGoal : (∀ (a : ℕ → ℤ) (h₀ : a 1 = 1) (h₁ : ∀ n > 1, a n = ⌊(n ^ 3 : ℝ) / a (n - 1)⌋), (a 999 = 999)) → (∀ (a : ℕ → ℤ) (h₀ : a 1 = 1) (h₁ : ∀ n > 1, a n = ⌊(n ^ 3 : ℝ) / a (n - 1)⌋), (a 999 = 999)) := id
end

section

#dtr_static DtrB_F0221 in theorem DtrGoal : (∀ {x y : ℝ} (h₀ : x - y = 4) (h₁ : x^3 - y^3 = 28), (x * y = -3)) → (∀ {x y : ℝ} (h₀ : x - y = 4) (h₁ : x^3 - y^3 = 28), (x * y = -3)) := id
end

section

#dtr_static DtrB_F0224 in theorem DtrGoal : (∀ {f : ℝ → ℝ} (h : ∀ x y, f x * f y = f (x - y)), (f 2017 = 0 ∨ f 2017 = 1)) → (∀ {f : ℝ → ℝ} (h : ∀ x y, f x * f y = f (x - y)), (f 2017 = 0 ∨ f 2017 = 1)) := id
end

section

#dtr_static DtrB_F0232 in theorem DtrGoal : (∀ (a b c : ℤ) (h₀ : a + b * c = 2017) (h₁ : b + c * a = 8), (c = -6 ∨ c = 0 ∨ c = 2 ∨ c = 8)) → (∀ (a b c : ℤ) (h₀ : a + b * c = 2017) (h₁ : b + c * a = 8), (c = -6 ∨ c = 0 ∨ c = 2 ∨ c = 8)) := id
end

section

#dtr_static DtrB_F0239 in theorem DtrGoal : (∀ {a b c d k : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hroots : (a * k^3 + b * k^2 + c * k + d = 0 ∧ b * k^3 + c * k^2 + d * k + a = 0)), (k = 1 ∨ k = -1 ∨ k = Complex.I ∨ k = -Complex.I)) → (∀ {a b c d k : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hroots : (a * k^3 + b * k^2 + c * k + d = 0 ∧ b * k^3 + c * k^2 + d * k + a = 0)), (k = 1 ∨ k = -1 ∨ k = Complex.I ∨ k = -Complex.I)) := id
end

section

#dtr_static DtrB_F0267 in theorem DtrGoal : (∀ (a d : ℝ) (ha : a ≠ 0) (h : a^2 - 6 * a * d + 8 * d^2 = 0), (d / a = 1 / 2 ∨ d / a = 1 / 4)) → (∀ (a d : ℝ) (ha : a ≠ 0) (h : a^2 - 6 * a * d + 8 * d^2 = 0), (d / a = 1 / 2 ∨ d / a = 1 / 4)) := id
end

section
open Real Set
open scoped BigOperators
#dtr_static DtrB_F0275 in theorem DtrGoal : (∀ {x : ℝ} (hx : x > 0) (h : cos (arctan x) = x), (x^2 = (-1 + sqrt 5) / 2)) → (∀ {x : ℝ} (hx : x > 0) (h : cos (arctan x) = x), (x^2 = (-1 + sqrt 5) / 2)) := id
end

section

#dtr_static DtrB_F0280 in theorem DtrGoal : (∀ (a : ℕ → ℝ) (ha : ∀ k ∈ Finset.Icc 1 100, 0 < a k) (h : ∀ k ∈ Finset.Icc 2 100, a k = (k * a (k - 1)) / (a (k - 1) - (k - 1))) (h' : a 20 = a 23), (a 100 = 215)) → (∀ (a : ℕ → ℝ) (ha : ∀ k ∈ Finset.Icc 1 100, 0 < a k) (h : ∀ k ∈ Finset.Icc 2 100, a k = (k * a (k - 1)) / (a (k - 1) - (k - 1))) (h' : a 20 = a 23), (a 100 = 215)) := id
end

section

#dtr_static DtrB_F0294 in theorem DtrGoal : (∀ (a b x y : ℝ) (h₁ : a * x + b * y = 3) (h₂ : a * x^2 + b * y^2 = 7) (h₃ : a * x^3 + b * y^3 = 16) (h₄ : a * x^4 + b * y^4 = 42), (a * x^5 + b * y^5 = 20)) → (∀ (a b x y : ℝ) (h₁ : a * x + b * y = 3) (h₂ : a * x^2 + b * y^2 = 7) (h₃ : a * x^3 + b * y^3 = 16) (h₄ : a * x^4 + b * y^4 = 42), (a * x^5 + b * y^5 = 20)) := id
end

section

#dtr_static DtrB_F0306 in theorem DtrGoal : (∀ {f : ℝ → ℝ} (h : ∀ x y, f x + f (2 * x + y) + 5 * x * y = f (3 * x - y) + 2 * x ^ 2 + 1), (f 10 = -49)) → (∀ {f : ℝ → ℝ} (h : ∀ x y, f x + f (2 * x + y) + 5 * x * y = f (3 * x - y) + 2 * x ^ 2 + 1), (f 10 = -49)) := id
end

section

#dtr_static DtrB_F0314 in theorem DtrGoal : (∀ (y : ℝ → ℝ) (hy : ∃ y0 k, ∀ t, y t = y0 * Real.exp (k * t)) (h4 : y 4 = 100) (h8 : y 8 = 10), (y 12 = 1)) → (∀ (y : ℝ → ℝ) (hy : ∃ y0 k, ∀ t, y t = y0 * Real.exp (k * t)) (h4 : y 4 = 100) (h8 : y 8 = 10), (y 12 = 1)) := id
end

section
open Real
#dtr_static DtrB_F0354 in theorem DtrGoal : ((Real.cos (Real.pi / 12) = (Real.sqrt 2 + Real.sqrt 6) / 4)) → ((Real.cos (Real.pi / 12) = (Real.sqrt 2 + Real.sqrt 6) / 4)) := id
end

section
open Real
#dtr_static DtrB_F0359 in theorem DtrGoal : (∀ (x : ℕ → ℝ) (hx1 : x 1 = 97) (hxn : ∀ n > 1, x n = n / x (n - 1)), (∏ i ∈ Finset.Icc 1 8, x i = 384)) → (∀ (x : ℕ → ℝ) (hx1 : x 1 = 97) (hxn : ∀ n > 1, x n = n / x (n - 1)), (∏ i ∈ Finset.Icc 1 8, x i = 384)) := id
end

section
open Complex Filter Function Metric Finset
open scoped BigOperators Topology
#dtr_static DtrB_F0368 in theorem DtrGoal : (∀ {z : ℂ} (hz : z ^ 2 - (2 * .I + 1) * z - (3 - .I) = 0), (z = 2 + .I ∨ z = -1 + .I)) → (∀ {z : ℂ} (hz : z ^ 2 - (2 * .I + 1) * z - (3 - .I) = 0), (z = 2 + .I ∨ z = -1 + .I)) := id
end

section
open Real
#dtr_static DtrB_F0375 in theorem DtrGoal : (∀ (f : ℝ → ℝ) (h₀ : ∀ x, f x = √((x + 3)^2) + √((x - 2)^2) + √((2 * x - 8)^2) - 9), (∀ x, f x = 0 ↔ x ∈ Set.Icc 2 4)) → (∀ (f : ℝ → ℝ) (h₀ : ∀ x, f x = √((x + 3)^2) + √((x - 2)^2) + √((2 * x - 8)^2) - 9), (∀ x, f x = 0 ↔ x ∈ Set.Icc 2 4)) := id
end

section

#dtr_static DtrB_F0398 in theorem DtrGoal : ((¬∃ (x : Fin 6 → ℤ), (∀ i, Odd (x i)) ∧ (∑ i, x i ^ 2) = 1986)) → ((¬∃ (x : Fin 6 → ℤ), (∀ i, Odd (x i)) ∧ (∑ i, x i ^ 2) = 1986)) := id
end

section

#dtr_static DtrB_F0402 in theorem DtrGoal : (∀ (x : ℝ), ((4 : ℝ)^(x + 1) - 32 = 0 ↔ x = 3 / 2)) → (∀ (x : ℝ), ((4 : ℝ)^(x + 1) - 32 = 0 ↔ x = 3 / 2)) := id
end

section
open Real Set
open scoped BigOperators
#dtr_static DtrB_F0404 in theorem DtrGoal : (({x : ℝ | -5 * x ^ 2 + 10 * x + 15 ≤ 0} = {x | x ≤ -1 ∨ x ≥ 3})) → (({x : ℝ | -5 * x ^ 2 + 10 * x + 15 ≤ 0} = {x | x ≤ -1 ∨ x ≥ 3})) := id
end

section

#dtr_static DtrB_F0423 in theorem DtrGoal : (∀ (a b c : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : c = (a + b * Complex.I)^3 - 107 * Complex.I), (c = 198)) → (∀ (a b c : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : c = (a + b * Complex.I)^3 - 107 * Complex.I), (c = 198)) := id
end

section

#dtr_static DtrB_F0424 in theorem DtrGoal : (∀ {a : ℕ → ℤ} (ha1 : a 1 = 1) (ha2 : a 2 = 3) (han : ∀ n ≥ 2, a (n + 1) = 3 * a n - 2 * n - 1), (a 1 = 1 ∧ a 2 = 3 ∧ a 3 = 4 ∧ a 4 = 5 ∧ a 5 = 6 ∧ a 6 = 7 ∧ ∀ n ≥ 2, a n = n + 1)) → (∀ {a : ℕ → ℤ} (ha1 : a 1 = 1) (ha2 : a 2 = 3) (han : ∀ n ≥ 2, a (n + 1) = 3 * a n - 2 * n - 1), (a 1 = 1 ∧ a 2 = 3 ∧ a 3 = 4 ∧ a 4 = 5 ∧ a 5 = 6 ∧ a 6 = 7 ∧ ∀ n ≥ 2, a n = n + 1)) := id
end

section
open Real Set
open scoped Real
#dtr_static DtrB_F0431 in theorem DtrGoal : (∀ (x : ℝ), (x ∈ Icc (-2 * π) (2 * π) ∧ 1 / cos x ^ 2 - 2 / cos x + 1 = 0 ↔ x = -2 * π ∨ x = 2 * π ∨ x = 0)) → (∀ (x : ℝ), (x ∈ Icc (-2 * π) (2 * π) ∧ 1 / cos x ^ 2 - 2 / cos x + 1 = 0 ↔ x = -2 * π ∨ x = 2 * π ∨ x = 0)) := id
end

section

#dtr_static DtrB_F0452 in theorem DtrGoal : (∀ (x : ℝ), (Real.sqrt (3 * x ^ 2 + 5 * x + 8) - Real.sqrt (3 * x ^ 2 + 5 * x + 1) = 1 ↔ x = -8 / 3 ∨ x = 1)) → (∀ (x : ℝ), (Real.sqrt (3 * x ^ 2 + 5 * x + 8) - Real.sqrt (3 * x ^ 2 + 5 * x + 1) = 1 ↔ x = -8 / 3 ∨ x = 1)) := id
end

section

#dtr_static DtrB_F0455 in theorem DtrGoal : (∀ (a b c d : ℤ) (apos : 0 < a) (bpos : 0 < b) (cpos : 0 < c) (dpos : 0 < d) (h1 : a ^ 5 = b ^ 4) (h2 : c ^ 3 = d ^ 2) (h3 : c - a = 19), (d - b = 757)) → (∀ (a b c d : ℤ) (apos : 0 < a) (bpos : 0 < b) (cpos : 0 < c) (dpos : 0 < d) (h1 : a ^ 5 = b ^ 4) (h2 : c ^ 3 = d ^ 2) (h3 : c - a = 19), (d - b = 757)) := id
end

section

#dtr_static DtrB_F0457 in theorem DtrGoal : (∀ (x y z : ℝ) (h₀ : x + y + z = 3) (h₁ : x^3 + y^3 + z^3 = 15) (h₂ : x^4 + y^4 + z^4 = 35) (h₃ : x^2 + y^2 + z^2 < 10), (x^5 + y^5 + z^5 = 83)) → (∀ (x y z : ℝ) (h₀ : x + y + z = 3) (h₁ : x^3 + y^3 + z^3 = 15) (h₂ : x^4 + y^4 + z^4 = 35) (h₃ : x^2 + y^2 + z^2 < 10), (x^5 + y^5 + z^5 = 83)) := id
end

section
open Real Set
#dtr_static DtrB_F0467 in theorem DtrGoal : ((¬∃ s : Finset ℝ, ∑ x ∈ s, x = 2 ∧ ∑ x ∈ s, x^2 = 3 ∧ ∑ x ∈ s, x^3 = 4 ∧ ∑ x ∈ s, x^4 = 5 ∧ ∑ x ∈ s, x^5 = 6 ∧ ∑ x ∈ s, x^6 = 7 ∧ ∑ x ∈ s, x^7 = 8 ∧ ∑ x ∈ s, x^8 = 9 ∧ ∑ x ∈ s, x^9 = 10)) → ((¬∃ s : Finset ℝ, ∑ x ∈ s, x = 2 ∧ ∑ x ∈ s, x^2 = 3 ∧ ∑ x ∈ s, x^3 = 4 ∧ ∑ x ∈ s, x^4 = 5 ∧ ∑ x ∈ s, x^5 = 6 ∧ ∑ x ∈ s, x^6 = 7 ∧ ∑ x ∈ s, x^7 = 8 ∧ ∑ x ∈ s, x^8 = 9 ∧ ∑ x ∈ s, x^9 = 10)) := id
end

section

#dtr_static DtrB_F0486 in theorem DtrGoal : ((IsLeast {n | 0 < n ∧ ∃ k : ℤ, n = ∑ i ∈ Finset.range 9, (k + i) ∧ ∃ m : ℤ, n = ∑ i ∈ Finset.range 10, (m + i) ∧ ∃ p : ℤ, n = ∑ i ∈ Finset.range 11, (p + i)} 495)) → ((IsLeast {n | 0 < n ∧ ∃ k : ℤ, n = ∑ i ∈ Finset.range 9, (k + i) ∧ ∃ m : ℤ, n = ∑ i ∈ Finset.range 10, (m + i) ∧ ∃ p : ℤ, n = ∑ i ∈ Finset.range 11, (p + i)} 495)) := id
end

section

#dtr_static DtrB_F0493 in theorem DtrGoal : (∀ (x : Fin 100 → ℝ) (h : ∑ i, (x i + 1)^2 = ∑ i, x i^2), (∑ i, (x i + 2)^2 - ∑ i, (x i + 1)^2 = 200)) → (∀ (x : Fin 100 → ℝ) (h : ∑ i, (x i + 1)^2 = ∑ i, x i^2), (∑ i, (x i + 2)^2 - ∑ i, (x i + 1)^2 = 200)) := id
end

section

#dtr_static DtrB_F0512 in theorem DtrGoal : (∀ (x : ℝ), (abs (x ^ 2 - 4) + abs x + 2 * x - 2 = 0 ↔ x = -3 ∨ x = -1)) → (∀ (x : ℝ), (abs (x ^ 2 - 4) + abs x + 2 * x - 2 = 0 ↔ x = -3 ∨ x = -1)) := id
end

section
open Real Set
open scoped BigOperators
#dtr_static DtrB_F0516 in theorem DtrGoal : (∀ (x : ℝ), (0 < abs ((5 * x - 6) / 7) ∧ abs ((5 * x - 6) / 7) < 3 ↔ (x ∈ Ioo (-3) (6/5) ∪ Ioo (6/5) (27/5)))) → (∀ (x : ℝ), (0 < abs ((5 * x - 6) / 7) ∧ abs ((5 * x - 6) / 7) < 3 ↔ (x ∈ Ioo (-3) (6/5) ∪ Ioo (6/5) (27/5)))) := id
end

section
open Real Filter Function
open scoped Topology
#dtr_static DtrB_F0553 in theorem DtrGoal : ((Tendsto (λ x => (log (1 + x + x ^ 2) + log (1 - x + x ^ 2)) / x ^ 2) (𝓝[≠] 0) (𝓝 1))) → ((Tendsto (λ x => (log (1 + x + x ^ 2) + log (1 - x + x ^ 2)) / x ^ 2) (𝓝[≠] 0) (𝓝 1))) := id
end

section

#dtr_static DtrB_F0562 in theorem DtrGoal : (∀ {a b c : ℝ} (h₀ : a^2 + b = c^2) (h₁ : b^2 + c = a^2) (h₂ : c^2 + a = b^2), (a * b * c = 0)) → (∀ {a b c : ℝ} (h₀ : a^2 + b = c^2) (h₁ : b^2 + c = a^2) (h₂ : c^2 + a = b^2), (a * b * c = 0)) := id
end

section
open Real
#dtr_static DtrB_F0563 in theorem DtrGoal : (∀ (θ : ℝ) (hθ : θ ∈ Set.Ico 0 Real.pi), (2 * (cos θ) ^ 2 - cos θ = 1 ↔ θ = 0 ∨ θ = 2 * Real.pi / 3)) → (∀ (θ : ℝ) (hθ : θ ∈ Set.Ico 0 Real.pi), (2 * (cos θ) ^ 2 - cos θ = 1 ↔ θ = 0 ∨ θ = 2 * Real.pi / 3)) := id
end

section
open Complex Filter Function Metric Finset
open scoped BigOperators Topology
#dtr_static DtrB_F0586 in theorem DtrGoal : (((3 - I) ^ 2 / (3 + I) ^ 2 = 7 / 25 - 24 / 25 * I)) → (((3 - I) ^ 2 / (3 + I) ^ 2 = 7 / 25 - 24 / 25 * I)) := id
end

section
open Real
#dtr_static DtrB_F0598 in theorem DtrGoal : (∀ {f : ℝ → ℝ} (hf : f = λ x => 20 * x - 2 * x ^ 2) (a : ℝ) (ha : a = 3), ((f (a + 0.1) - f a) / 0.1 = 7.8 ∧ (f (a + 0.01) - f a) / 0.01 = 7.98 ∧ (f (a + 0.001) - f a) / 0.001 = 7.998 ∧ deriv f 3 = 8)) → (∀ {f : ℝ → ℝ} (hf : f = λ x => 20 * x - 2 * x ^ 2) (a : ℝ) (ha : a = 3), ((f (a + 0.1) - f a) / 0.1 = 7.8 ∧ (f (a + 0.01) - f a) / 0.01 = 7.98 ∧ (f (a + 0.001) - f a) / 0.001 = 7.998 ∧ deriv f 3 = 8)) := id
end

section
open Real Set
#dtr_static DtrB_F0612 in theorem DtrGoal : (∀ (x : ℝ), (8 * (x - 9) * (x + 5) * (x - 3) > 0 ↔ x ∈ Ioo (-5) 3 ∪ Ioi 9)) → (∀ (x : ℝ), (8 * (x - 9) * (x + 5) * (x - 3) > 0 ↔ x ∈ Ioo (-5) 3 ∪ Ioi 9)) := id
end

section
open Real Set
open scoped BigOperators
#dtr_static DtrB_F0614 in theorem DtrGoal : (∀ (f : ℝ → ℝ) (hf : f = λ x => x / (1 + x ^ 2)), (range f = {y | -1 / 2 ≤ y ∧ y ≤ 1 / 2})) → (∀ (f : ℝ → ℝ) (hf : f = λ x => x / (1 + x ^ 2)), (range f = {y | -1 / 2 ≤ y ∧ y ≤ 1 / 2})) := id
end

section

#dtr_static DtrB_F0615 in theorem DtrGoal : (∀ {a : ℕ → ℝ} (h : ∀ m n, m ≥ n → a (m + n) + a (m - n) - m + n - 1 = (a (2 * m) + a (2 * n)) / 2) (ha : a 1 = 3), (a 2004 = 4018021)) → (∀ {a : ℕ → ℝ} (h : ∀ m n, m ≥ n → a (m + n) + a (m - n) - m + n - 1 = (a (2 * m) + a (2 * n)) / 2) (ha : a 1 = 3), (a 2004 = 4018021)) := id
end

section

#dtr_static DtrB_F0643 in theorem DtrGoal : (∀ {x y z : ℝ} (h₀ : x^3 = 3 * x - 12 * y + 50) (h₁ : y^3 = 12 * y + 3 * z - 2) (h₂ : z^3 = 27 * z + 27 * x), ((x, y, z) = (2, 4, 6))) → (∀ {x y z : ℝ} (h₀ : x^3 = 3 * x - 12 * y + 50) (h₁ : y^3 = 12 * y + 3 * z - 2) (h₂ : z^3 = 27 * z + 27 * x), ((x, y, z) = (2, 4, 6))) := id
end

section

#dtr_static DtrB_F0689 in theorem DtrGoal : (∀ (x y : ℝ) (hy : 0 ≤ y) (h : y * (y + 1) ≤ (x + 1) ^ 2), (y * (y - 1) ≤ x ^ 2)) → (∀ (x y : ℝ) (hy : 0 ≤ y) (h : y * (y + 1) ≤ (x + 1) ^ 2), (y * (y - 1) ≤ x ^ 2)) := id
end

section
open Finset Real
#dtr_static DtrB_F0691 in theorem DtrGoal : (∀ {n : ℕ} (hn : 0 < n) (a : ℕ → ℝ) (ha : ∀ i ∈ Icc 1 n, 1 ≤ a i), (∏ i ∈ Icc 1 n, (1 + a i) ≥ (2 ^ n / (n + 1)) * (1 + ∑ i ∈ Icc 1 n, a i))) → (∀ {n : ℕ} (hn : 0 < n) (a : ℕ → ℝ) (ha : ∀ i ∈ Icc 1 n, 1 ≤ a i), (∏ i ∈ Icc 1 n, (1 + a i) ≥ (2 ^ n / (n + 1)) * (1 + ∑ i ∈ Icc 1 n, a i))) := id
end

section

#dtr_static DtrB_F0695 in theorem DtrGoal : (∀ {x y z : ℝ} (h : x * y + y * z + z * x = -1), (x ^ 2 + 5 * y ^ 2 + 8 * z ^ 2 ≥ 4)) → (∀ {x y z : ℝ} (h : x * y + y * z + z * x = -1), (x ^ 2 + 5 * y ^ 2 + 8 * z ^ 2 ≥ 4)) := id
end

section

#dtr_static DtrB_F0712 in theorem DtrGoal : (∀ (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1), (1 ≤ 1 / (1 + 2 * a) + 1 / (1 + 2 * b) + 1 / (1 + 2 * c))) → (∀ (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1), (1 ≤ 1 / (1 + 2 * a) + 1 / (1 + 2 * b) + 1 / (1 + 2 * c))) := id
end

section

#dtr_static DtrB_F0714 in theorem DtrGoal : (∀ (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = 3), (a ^ 4 / (b ^ 2 + c) + b ^ 4 / (c ^ 2 + a) + c ^ 4 / (a ^ 2 + b) ≥ 3 / 2)) → (∀ (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = 3), (a ^ 4 / (b ^ 2 + c) + b ^ 4 / (c ^ 2 + a) + c ^ 4 / (a ^ 2 + b) ≥ 3 / 2)) := id
end

section

#dtr_static DtrB_F0718 in theorem DtrGoal : (∀ (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = 1), (1 / (1 - a) + 1 / (1 - b) + 1 / (1 - c) ≥ 2 / (1 + a) + 2 / (1 + b) + 2 / (1 + c))) → (∀ (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = 1), (1 / (1 - a) + 1 / (1 - b) + 1 / (1 - c) ≥ 2 / (1 + a) + 2 / (1 + b) + 2 / (1 + c))) := id
end

section

#dtr_static DtrB_F0736 in theorem DtrGoal : (∀ (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = 1), ((1 + a) * (1 + b) * (1 + c) ≥ 8 * (1 - a) * (1 - b) * (1 - c))) → (∀ (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = 1), ((1 + a) * (1 + b) * (1 + c) ≥ 8 * (1 - a) * (1 - b) * (1 - c))) := id
end

section
open Real
#dtr_static DtrB_F0743 in theorem DtrGoal : (∀ {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hxp : ∏ i, x i = 1), (∑ i, (1 / (x i * (1 + x i))) ≥ n / 2)) → (∀ {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hxp : ∏ i, x i = 1), (∑ i, (1 / (x i * (1 + x i))) ≥ n / 2)) := id
end

section

#dtr_static DtrB_F0785 in theorem DtrGoal : (∀ (r s t : ℝ) (P : ℝ → ℝ) (hP : P = fun x => x^3 + x^2 - r^2 * x - 2020) (hroots : {r, s, t} = P⁻¹' {0}), (P 1 = -4038)) → (∀ (r s t : ℝ) (P : ℝ → ℝ) (hP : P = fun x => x^3 + x^2 - r^2 * x - 2020) (hroots : {r, s, t} = P⁻¹' {0}), (P 1 = -4038)) := id
end

section

#dtr_static DtrB_F0794 in theorem DtrGoal : (∀ {n : ℕ} (hn : n > 0), (IsLeast {n | ∃ p q : ℕ, p * 6 + q * 10 = n ∧ p * 7 + q * 12 > 0 ∧ ∃ r s : ℕ, r * 6 + s * 10 = n + 2 ∧ r * 7 + s * 12 < p * 7 + q * 12} 100)) → (∀ {n : ℕ} (hn : n > 0), (IsLeast {n | ∃ p q : ℕ, p * 6 + q * 10 = n ∧ p * 7 + q * 12 > 0 ∧ ∃ r s : ℕ, r * 6 + s * 10 = n + 2 ∧ r * 7 + s * 12 < p * 7 + q * 12} 100)) := id
end

section

#dtr_static DtrB_F0839 in theorem DtrGoal : (∀ {a r v d h m i t : ℝ} (h₀ : h * a * r * v * a * r * d = 100) (h₁ : h * m * m * t = 100) (h₂ : m * i * t = 100), ((r * a * d) * (t * r * i * v * i * a) = 10000)) → (∀ {a r v d h m i t : ℝ} (h₀ : h * a * r * v * a * r * d = 100) (h₁ : h * m * m * t = 100) (h₂ : m * i * t = 100), ((r * a * d) * (t * r * i * v * i * a) = 10000)) := id
end

section

#dtr_static DtrB_F0846 in theorem DtrGoal : (∀ (f : ℝ → ℝ) (h₀ : Continuous f) (h₁ : ∀ x y, f (x + y) = f x * f y) (h₂ : f 2 = 5), (f 5 = 25 * Real.sqrt 5)) → (∀ (f : ℝ → ℝ) (h₀ : Continuous f) (h₁ : ∀ x y, f (x + y) = f x * f y) (h₂ : f 2 = 5), (f 5 = 25 * Real.sqrt 5)) := id
end

section
open scoped BigOperators
#dtr_static DtrB_F0852 in theorem DtrGoal : (∀ {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hfn : Differentiable ℝ (deriv f)) (hfn' : ∀ x, iteratedDeriv 2 f x = 0) (h0 : f 0 = 19) (h1 : f 1 = 99), (f = λ x => 80 * x + 19)) → (∀ {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hfn : Differentiable ℝ (deriv f)) (hfn' : ∀ x, iteratedDeriv 2 f x = 0) (h0 : f 0 = 19) (h1 : f 1 = 99), (f = λ x => 80 * x + 19)) := id
end

section

#dtr_static DtrB_F0863 in theorem DtrGoal : (∀ (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (h1 : ∑ i ∈ Finset.range m, (i + 1) * n = 120) (h2 : ∑ i ∈ Finset.range (m ^ 3), (i + 1) * n ^ 3 = 4032000), (∑ i ∈ Finset.range (m ^ 2), (i + 1) * n ^ 2 = 20800)) → (∀ (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (h1 : ∑ i ∈ Finset.range m, (i + 1) * n = 120) (h2 : ∑ i ∈ Finset.range (m ^ 3), (i + 1) * n ^ 3 = 4032000), (∑ i ∈ Finset.range (m ^ 2), (i + 1) * n ^ 2 = 20800)) := id
end

section

#dtr_static DtrB_F0906 in theorem DtrGoal : (∀ (A B C D : ℝ) (h₀ : A < B) (h₁ : B < C) (h₂ : C < D) (h₃ : dist A B / dist B C = dist D A / dist C D) (h₄ : dist A C = 3) (h₅ : dist B D = 4), (dist A D = 6)) → (∀ (A B C D : ℝ) (h₀ : A < B) (h₁ : B < C) (h₂ : C < D) (h₃ : dist A B / dist B C = dist D A / dist C D) (h₄ : dist A C = 3) (h₅ : dist B D = 4), (dist A D = 6)) := id
end

section
open Nat
#dtr_static DtrB_F0910 in theorem DtrGoal : (∀ {a : ℕ → ℕ} (ha1 : a 1 = 1) (han : ∀ n > 1, a n = (a (n - 1)) ! + 1), (IsLeast {n | 1 ≤ n ∧ a n > 10 ^ 10} 6)) → (∀ {a : ℕ → ℕ} (ha1 : a 1 = 1) (han : ∀ n > 1, a n = (a (n - 1)) ! + 1), (IsLeast {n | 1 ≤ n ∧ a n > 10 ^ 10} 6)) := id
end

section

#dtr_static DtrB_F0919 in theorem DtrGoal : (∀ (f : ℕ → ℕ) (hfpos : ∀ n, 0 < n → 0 < f n) (hf : ∀ m n, m ^ 2 + f n ∣ m * f m + n), (∀ n, 0 < n → f n = n)) → (∀ (f : ℕ → ℕ) (hfpos : ∀ n, 0 < n → 0 < f n) (hf : ∀ m n, m ^ 2 + f n ∣ m * f m + n), (∀ n, 0 < n → f n = n)) := id
end

section

#dtr_static DtrB_F0942 in theorem DtrGoal : (∀ (N : ℕ) (a : ℕ → ℝ) (h₀ : a 0 = 0) (h₁ : a N = 0) (h₂ : ∀ i ∈ Finset.Icc 1 (N - 1), a (i + 1) - 2 * a i + a (i - 1) = a i ^ 2), (∀ i ∈ Finset.Icc 1 (N - 1), a i ≤ 0)) → (∀ (N : ℕ) (a : ℕ → ℝ) (h₀ : a 0 = 0) (h₁ : a N = 0) (h₂ : ∀ i ∈ Finset.Icc 1 (N - 1), a (i + 1) - 2 * a i + a (i - 1) = a i ^ 2), (∀ i ∈ Finset.Icc 1 (N - 1), a i ≤ 0)) := id
end

section

#dtr_static DtrB_F0953 in theorem DtrGoal : (∀ (a b c : ℕ) (h₀ : 1 ≤ a) (h₁ : 1 ≤ b) (h₂ : 1 ≤ c) (h₃ : a^b ∣ b^c) (h₄ : a^c ∣ c^b), (a^2 ∣ b * c)) → (∀ (a b c : ℕ) (h₀ : 1 ≤ a) (h₁ : 1 ≤ b) (h₂ : 1 ≤ c) (h₃ : a^b ∣ b^c) (h₄ : a^c ∣ c^b), (a^2 ∣ b * c)) := id
end

section
open Nat Int Set
open scoped BigOperators
#dtr_static DtrB_F0968 in theorem DtrGoal : (∀ (x y : ℤ), (x^3 + y^3 = (x + y)^2 ↔ (x = 2 ∧ y = 2) ∨ (x = 1 ∧ y = 2) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 1) ∨ (x = 0 ∧ y = 1) ∨ (x = x ∧ y = -x))) → (∀ (x y : ℤ), (x^3 + y^3 = (x + y)^2 ↔ (x = 2 ∧ y = 2) ∨ (x = 1 ∧ y = 2) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 1) ∨ (x = 0 ∧ y = 1) ∨ (x = x ∧ y = -x))) := id
end

section

#dtr_static DtrB_F0971 in theorem DtrGoal : (∀ (n : ℕ) (hn : 1 ≤ n), ({d : ℕ | d ≥ 1 ∧ d ∣ 3 * n ^ 2 ∧ ∃ k : ℕ, k ^ 2 = n ^ 2 + d} = {3 * n ^ 2})) → (∀ (n : ℕ) (hn : 1 ≤ n), ({d : ℕ | d ≥ 1 ∧ d ∣ 3 * n ^ 2 ∧ ∃ k : ℕ, k ^ 2 = n ^ 2 + d} = {3 * n ^ 2})) := id
end

section

#dtr_static DtrB_F1001 in theorem DtrGoal : (∀ (a b c x y z : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < x ∧ 0 < y ∧ 0 < z) (h₁ : a + b + c = x + y + z) (h₂ : a * b * c = x * y * z) (h₃ : a ≤ x) (h₄ : x < y) (h₅ : y < z) (h₆ : z ≤ c) (h₇ : a < b) (h₈ : b < c), (a = x ∧ b = y ∧ c = z)) → (∀ (a b c x y z : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < x ∧ 0 < y ∧ 0 < z) (h₁ : a + b + c = x + y + z) (h₂ : a * b * c = x * y * z) (h₃ : a ≤ x) (h₄ : x < y) (h₅ : y < z) (h₆ : z ≤ c) (h₇ : a < b) (h₈ : b < c), (a = x ∧ b = y ∧ c = z)) := id
end

section

#dtr_static DtrB_F1013 in theorem DtrGoal : (∀ {u : ℕ → ℝ} (hu : Function.Periodic u 2022) (hu' : Function.Periodic u 5), (∃ c, ∀ n, u n = c)) → (∀ {u : ℕ → ℝ} (hu : Function.Periodic u 2022) (hu' : Function.Periodic u 5), (∃ c, ∀ n, u n = c)) := id
end

section

#dtr_static DtrB_F1045 in theorem DtrGoal : ((Set.ncard {a : ℤ | 0 < a ∧ ∃ x : ℤ, x^2 - a * x + a = 0} = 1)) → ((Set.ncard {a : ℤ | 0 < a ∧ ∃ x : ℤ, x^2 - a * x + a = 0} = 1)) := id
end

section

#dtr_static DtrB_F1049 in theorem DtrGoal : (∀ (x y : ℝ) (h : x * (x - 2 * y) + y * (2 * y - 4) + 4 = 0), (x = 2 ∧ y = 2)) → (∀ (x y : ℝ) (h : x * (x - 2 * y) + y * (2 * y - 4) + 4 = 0), (x = 2 ∧ y = 2)) := id
end

section

#dtr_static DtrB_F1120 in theorem DtrGoal : ((Set.ncard {A : Finset ℕ | A ⊆ Finset.Icc 1 10 ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x + y ≠ 11} = 243)) → ((Set.ncard {A : Finset ℕ | A ⊆ Finset.Icc 1 10 ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x + y ≠ 11} = 243)) := id
end

section
open Polynomial
#dtr_static DtrB_F1122 in theorem DtrGoal : (∀ {P : ℝ[X]}, (∃ m > 0, ∃ Q : Fin m → ℝ[X], P = ∑ i : Fin m, (Q i) ^ 3)) → (∀ {P : ℝ[X]}, (∃ m > 0, ∃ Q : Fin m → ℝ[X], P = ∑ i : Fin m, (Q i) ^ 3)) := id
end

section

#dtr_static DtrB_F1128 in theorem DtrGoal : (∀ (a : Fin 59 → ℝ) (h₁ : ∀ i, a i ∈ Set.Icc (-2) 17) (h₂ : ∑ i, a i = 0), (∑ i, (a i)^2 ≤ 2006)) → (∀ (a : Fin 59 → ℝ) (h₁ : ∀ i, a i ∈ Set.Icc (-2) 17) (h₂ : ∑ i, a i = 0), (∑ i, (a i)^2 ≤ 2006)) := id
end

section

#dtr_static DtrB_F1148 in theorem DtrGoal : (∀ (x : ℝ) (hx : 0 < x) (h : x^5 - x^3 + x ≥ 3), (5 ≤ x^6)) → (∀ (x : ℝ) (hx : 0 < x) (h : x^5 - x^3 + x ≥ 3), (5 ≤ x^6)) := id
end

section
open Real
#dtr_static DtrB_F1165 in theorem DtrGoal : ((Real.cos (π / 7) - Real.cos (2 * π / 7) + Real.cos (3 * π / 7) = 1 / 2)) → ((Real.cos (π / 7) - Real.cos (2 * π / 7) + Real.cos (3 * π / 7) = 1 / 2)) := id
end

section
open Nat
#dtr_static DtrB_F1174 in theorem DtrGoal : (∀ (n : ℕ) (hn : n > 0) (h : ∃ k, n^3 + 2 * n^2 + 9 * n + 8 = k^3), (n = 7)) → (∀ (n : ℕ) (hn : n > 0) (h : ∃ k, n^3 + 2 * n^2 + 9 * n + 8 = k^3), (n = 7)) := id
end

section
open Real
#dtr_static DtrB_F1204 in theorem DtrGoal : ((logb 2008 2009 > logb 2009 2010)) → ((logb 2008 2009 > logb 2009 2010)) := id
end

section
open Finset
#dtr_static DtrB_F1253 in theorem DtrGoal : ((IsLeast {n | ∃ f : ℕ → Fin n, ∀ a ∈ Icc 1 2023, ∀ b ∈ Icc 1 2023, a ≠ b → a ∣ b → f a ≠ f b} 11)) → ((IsLeast {n | ∃ f : ℕ → Fin n, ∀ a ∈ Icc 1 2023, ∀ b ∈ Icc 1 2023, a ≠ b → a ∣ b → f a ≠ f b} 11)) := id
end

section
open Set Function
#dtr_static DtrB_F1264 in theorem DtrGoal : (({f : Fin 5 → Fin 5 | ∀ x, f (f x) = f x}.ncard = 196)) → (({f : Fin 5 → Fin 5 | ∀ x, f (f x) = f x}.ncard = 196)) := id
end

section
open Real
open scoped BigOperators
#dtr_static DtrB_F1301 in theorem DtrGoal : (∀ (n : ℕ) (hn : 3 ≤ n), (∃ (x y : ℤ), 7 * x^2 + y^2 = 2^n)) → (∀ (n : ℕ) (hn : 3 ≤ n), (∃ (x y : ℤ), 7 * x^2 + y^2 = 2^n)) := id
end

section
open Real
#dtr_static DtrB_F1302 in theorem DtrGoal : (∀ (n : ℕ) (x : Fin n → ℝ) (h₀ : ∑ i : Fin n, x i = 1) (h₁ : ∀ i : Fin n, 0 ≤ x i), (∑ i : Fin n, x i * (1 - x i) ^ 2 ≤ (1 - 1 / (n : ℝ)) ^ 2)) → (∀ (n : ℕ) (x : Fin n → ℝ) (h₀ : ∑ i : Fin n, x i = 1) (h₁ : ∀ i : Fin n, 0 ≤ x i), (∑ i : Fin n, x i * (1 - x i) ^ 2 ≤ (1 - 1 / (n : ℝ)) ^ 2)) := id
end

section

#dtr_static DtrB_F1336 in theorem DtrGoal : (∀ (m n k : ℤ) (anonHyp1 : 0 < m) (h₀ : 0 < n) (h₁ : 0 < k) (h₂ : m^2 + n = k^2 + k), (m ≤ n)) → (∀ (m n k : ℤ) (anonHyp1 : 0 < m) (h₀ : 0 < n) (h₁ : 0 < k) (h₂ : m^2 + n = k^2 + k), (m ≤ n)) := id
end

section

#dtr_static DtrB_F1339 in theorem DtrGoal : (∀ (a b : ℤ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : a^2 - b^4 = 2009), (a + b = 47)) → (∀ (a b : ℤ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : a^2 - b^4 = 2009), (a + b = 47)) := id
end

section
open Topology Filter Real Complex TopologicalSpace Finset
open scoped BigOperators
#dtr_static DtrB_F1356 in theorem DtrGoal : ((Tendsto (λ x => x^2 / (1 - Real.cos x)) (𝓝[≠] 0) (𝓝 2))) → ((Tendsto (λ x => x^2 / (1 - Real.cos x)) (𝓝[≠] 0) (𝓝 2))) := id
end

section

#dtr_static DtrB_F1362 in theorem DtrGoal : (({(p, q, r) : ℕ × ℕ × ℕ | p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q^2 = r^4} = {(7, 3, 2)})) → (({(p, q, r) : ℕ × ℕ × ℕ | p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q^2 = r^4} = {(7, 3, 2)})) := id
end

section

#dtr_static DtrB_F1374 in theorem DtrGoal : (∀ (a b : ℤ) (h₀ : ¬ 3 ∣ a) (h₁ : ¬ 3 ∣ b), (3 ∣ a^4 - b^2)) → (∀ (a b : ℤ) (h₀ : ¬ 3 ∣ a) (h₁ : ¬ 3 ∣ b), (3 ∣ a^4 - b^2)) := id
end

section
open Real
#dtr_static DtrB_F1375 in theorem DtrGoal : (∀ (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d), (a/(b + 2*c + 3*d) + b/(c + 2*d + 3*a) + c/(d + 2*a + 3*b) + d/(a + 2*b + 3*c) ≥ 2/3)) → (∀ (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d), (a/(b + 2*c + 3*d) + b/(c + 2*d + 3*a) + c/(d + 2*a + 3*b) + d/(a + 2*b + 3*c) ≥ 2/3)) := id
end

section

#dtr_static DtrB_F1395 in theorem DtrGoal : (∀ (f : ℤ → ℤ) (h : ∀ a b, f (2 * a) + 2 * f b = f (f (a + b))), ((∀ n, f n = 0) ∨ (∃ k, ∀ n, f n = 2 * n + k))) → (∀ (f : ℤ → ℤ) (h : ∀ a b, f (2 * a) + 2 * f b = f (f (a + b))), ((∀ n, f n = 0) ∨ (∃ k, ∀ n, f n = 2 * n + k))) := id
end

section

#dtr_static DtrB_F1400 in theorem DtrGoal : (∀ (n : ℕ) (a : Fin n → ℝ) (h₀ : ∀ i, 0 < a i) (h₁ : ∑ i, (a i)^3 = 3) (h₂ : ∑ i, (a i)^5 = 5), (∑ i, a i > 3 / 2)) → (∀ (n : ℕ) (a : Fin n → ℝ) (h₀ : ∀ i, 0 < a i) (h₁ : ∑ i, (a i)^3 = 3) (h₂ : ∑ i, (a i)^5 = 5), (∑ i, a i > 3 / 2)) := id
end

section
open Real Set
open scoped Real
#dtr_static DtrB_F1431 in theorem DtrGoal : (∀ {x : ℝ} (hx : x ∈ Icc 0 (π/2)) (h : logb (24 * sin x) (24 * cos x) = 3/2), (24 / tan x ^ 2 = 192)) → (∀ {x : ℝ} (hx : x ∈ Icc 0 (π/2)) (h : logb (24 * sin x) (24 * cos x) = 3/2), (24 / tan x ^ 2 = 192)) := id
end

section

#dtr_static DtrB_F1448 in theorem DtrGoal : (∀ (a : ℕ → ℕ) (ha0 : a 10 = 10) (han : ∀ n, 10 < n → a n = 100 * a (n - 1) + n), (IsLeast {n | 10 < n ∧ 99 ∣ a n} 45)) → (∀ (a : ℕ → ℕ) (ha0 : a 10 = 10) (han : ∀ n, 10 < n → a n = 100 * a (n - 1) + n), (IsLeast {n | 10 < n ∧ 99 ∣ a n} 45)) := id
end

section

#dtr_static DtrB_F1480 in theorem DtrGoal : (∀ (m n r s : ℕ) (hmn : m > 0 ∧ n > 0) (hr : r > 0) (hs : s > 0) (hne : r ≠ s) (h1 : 702 % m = r) (h2 : 787 % m = r) (h3 : 855 % m = r) (h4 : 412 % n = s) (h5 : 722 % n = s) (h6 : 815 % n = s), (m + n + r + s = 62)) → (∀ (m n r s : ℕ) (hmn : m > 0 ∧ n > 0) (hr : r > 0) (hs : s > 0) (hne : r ≠ s) (h1 : 702 % m = r) (h2 : 787 % m = r) (h3 : 855 % m = r) (h4 : 412 % n = s) (h5 : 722 % n = s) (h6 : 815 % n = s), (m + n + r + s = 62)) := id
end

section

#dtr_static DtrB_F1483 in theorem DtrGoal : (∀ (z : ℂ) (hz : z.im = 164) (n : ℕ) (hn : 0 < n) (h : z / (z + n) = 4 * .I), (n = 697)) → (∀ (z : ℂ) (hz : z.im = 164) (n : ℕ) (hn : 0 < n) (h : z / (z + n) = 4 * .I), (n = 697)) := id
end

section
open scoped BigOperators
#dtr_static DtrB_F1505 in theorem DtrGoal : (∀ (m : ℕ) (a : ℕ → ℝ) (hm : 0 < m) (ha01m : a 0 = 37 ∧ a 1 = 72 ∧ a m = 0) (hak : ∀ k ∈ Finset.Icc 1 m, a (k + 1) = a (k - 1) - 3 / a k), (m = 889)) → (∀ (m : ℕ) (a : ℕ → ℝ) (hm : 0 < m) (ha01m : a 0 = 37 ∧ a 1 = 72 ∧ a m = 0) (hak : ∀ k ∈ Finset.Icc 1 m, a (k + 1) = a (k - 1) - 3 / a k), (m = 889)) := id
end

section

#dtr_static DtrB_F1525 in theorem DtrGoal : ((IsGreatest {n | ∃ k, n = k^2 + 5 ∧ ∃ m, n = (m+7)*m} 294)) → ((IsGreatest {n | ∃ k, n = k^2 + 5 ∧ ∃ m, n = (m+7)*m} 294)) := id
end

section

#dtr_static DtrB_F1579 in theorem DtrGoal : ((Set.ncard {n : ℕ | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p^2 * q^2 ∧ n < 1000} = 7)) → ((Set.ncard {n : ℕ | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p^2 * q^2 ∧ n < 1000} = 7)) := id
end

section

#dtr_static DtrB_F1601 in theorem DtrGoal : ((Set.ncard {p : (ℕ × ℕ) | p.1 ∈ Finset.Icc 1 100 ∧ p.2 ∈ Finset.Icc 101 205 ∧ 10 ∣ 3^p.1 + 7^p.2} = 2625)) → ((Set.ncard {p : (ℕ × ℕ) | p.1 ∈ Finset.Icc 1 100 ∧ p.2 ∈ Finset.Icc 101 205 ∧ 10 ∣ 3^p.1 + 7^p.2} = 2625)) := id
end

section

#dtr_static DtrB_F1609 in theorem DtrGoal : (∀ {f : ℕ → ℕ} (h2 : f 2 = 5) (h3 : f 3 = 7) (hmul : ∀ m n, 0 < m → 0 < n → f m + f n = f (m * n)), (f 12 = 17)) → (∀ {f : ℕ → ℕ} (h2 : f 2 = 5) (h3 : f 3 = 7) (hmul : ∀ m n, 0 < m → 0 < n → f m + f n = f (m * n)), (f 12 = 17)) := id
end

section

#dtr_static DtrB_F1612 in theorem DtrGoal : (∀ (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (h : 1 / (x + y) = 1 / x - 1 / y), ((x / y + y / x) ^ 2 = 5)) → (∀ (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (h : 1 / (x + y) = 1 / x - 1 / y), ((x / y + y / x) ^ 2 = 5)) := id
end

section
open Real
#dtr_static DtrB_F1613 in theorem DtrGoal : (({x : ℤ | sqrt 15 < x ∧ x < sqrt 50}.encard = 4)) → (({x : ℤ | sqrt 15 < x ∧ x < sqrt 50}.encard = 4)) := id
end

section
open Real
#dtr_static DtrB_F1617 in theorem DtrGoal : ((2 * sqrt (1.5 + sqrt 2) - (1.5 + sqrt 2) = 1 / 2)) → ((2 * sqrt (1.5 + sqrt 2) - (1.5 + sqrt 2) = 1 / 2)) := id
end

section
open Real Set
open scoped Real
#dtr_static DtrB_F1649 in theorem DtrGoal : (∀ (θ : ℝ) (hθ : θ ∈ Icc 0 (π / 2)) (h : cos (π / 3) = cos (π / 4) * cos θ), (θ = π / 4)) → (∀ (θ : ℝ) (hθ : θ ∈ Icc 0 (π / 2)) (h : cos (π / 3) = cos (π / 4) * cos θ), (θ = π / 4)) := id
end

section

#dtr_static DtrB_F1655 in theorem DtrGoal : (({a : ℕ | 1 ≤ a ∧ a ≤ 10 ∧ 5 ∣ (a ^ 2014 + a ^ 2015)}.encard = 4)) → (({a : ℕ | 1 ≤ a ∧ a ≤ 10 ∧ 5 ∣ (a ^ 2014 + a ^ 2015)}.encard = 4)) := id
end

section

#dtr_static DtrB_F1663 in theorem DtrGoal : (∀ {a b c : ℤ} (habc : a ≠ b ∧ a ≠ c ∧ b ≠ c) (h1 : a * b * c = 17955) (h2 : 2 * b = a + c) (h3 : (3 * b + c) ^ 2 = (3 * a + b) * (3 * c + a)), (a + b + c = -63)) → (∀ {a b c : ℤ} (habc : a ≠ b ∧ a ≠ c ∧ b ≠ c) (h1 : a * b * c = 17955) (h2 : 2 * b = a + c) (h3 : (3 * b + c) ^ 2 = (3 * a + b) * (3 * c + a)), (a + b + c = -63)) := id
end

section

#dtr_static DtrB_F1664 in theorem DtrGoal : ((Set.ncard {x : ℕ | x ∣ 128 ∧ ∃ n, x = n^2 ∧ n > 1} = 3)) → ((Set.ncard {x : ℕ | x ∣ 128 ∧ ∃ n, x = n^2 ∧ n > 1} = 3)) := id
end

section
open Nat BigOperators
#dtr_static DtrB_F1671 in theorem DtrGoal : ((∃! N : ℕ, Odd N ∧ 400 < N ∧ N < 600 ∧ 5 ∣ N ∧ 11 ∣ N ∧ (Nat.digits 10 N).sum = 18)) → ((∃! N : ℕ, Odd N ∧ 400 < N ∧ N < 600 ∧ 5 ∣ N ∧ 11 ∣ N ∧ (Nat.digits 10 N).sum = 18)) := id
end

section

#dtr_static DtrB_F1675 in theorem DtrGoal : (∀ {x y : ℝ} (h1 : (x - y) / (x + y) = 9) (h2 : x * y / (x + y) = -60), ((x + y) + (x - y) + x * y = -150)) → (∀ {x y : ℝ} (h1 : (x - y) / (x + y) = 9) (h2 : x * y / (x + y) = -60), ((x + y) + (x - y) + x * y = -150)) := id
end

section

#dtr_static DtrB_F1705 in theorem DtrGoal : (∀ {x y z w : ℝ} (hw : w ≠ 0) (h1 : (x + 6 * y - 3 * z) / (-3 * x + 4 * w) = 2 / 3) (h2 : (-2 * y + z) / (x - w) = 2 / 3), (x / w = 2 / 3)) → (∀ {x y z w : ℝ} (hw : w ≠ 0) (h1 : (x + 6 * y - 3 * z) / (-3 * x + 4 * w) = 2 / 3) (h2 : (-2 * y + z) / (x - w) = 2 / 3), (x / w = 2 / 3)) := id
end

section
open scoped BigOperators
#dtr_static DtrB_F1786 in theorem DtrGoal : (∀ {n : ℕ} (hn : 0 < n) (a b x : Fin n → ℝ) (h₀ : ¬ ∃ c, ∀ i, a i = c * b i) (h₁ : ∑ i, a i * x i = 0) (h₂ : ∑ i, b i * x i = 1), (∑ i, (x i)^2 ≥ (∑ i, (a i)^2) / ((∑ i, (a i)^2) * (∑ i, (b i)^2) - (∑ i, a i * b i)^2))) → (∀ {n : ℕ} (hn : 0 < n) (a b x : Fin n → ℝ) (h₀ : ¬ ∃ c, ∀ i, a i = c * b i) (h₁ : ∑ i, a i * x i = 0) (h₂ : ∑ i, b i * x i = 1), (∑ i, (x i)^2 ≥ (∑ i, (a i)^2) / ((∑ i, (a i)^2) * (∑ i, (b i)^2) - (∑ i, a i * b i)^2))) := id
end

section
open Real
#dtr_static DtrB_F1841 in theorem DtrGoal : (∀ {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (h : ∑ i, a i = ∑ i, b i), (∑ i, (a i)^2 / (a i + b i) ≥ (∑ i, a i) / 2)) → (∀ {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (h : ∑ i, a i = ∑ i, b i), (∑ i, (a i)^2 / (a i + b i) ≥ (∑ i, a i) / 2)) := id
end

section
open Real
#dtr_static DtrB_F1846 in theorem DtrGoal : (∀ {n : ℕ} (hn : n ≥ 2) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hsum : ∑ i, a i = 1), (∑ i, a i / (2 - a i) ≥ n / (2 * n - 1))) → (∀ {n : ℕ} (hn : n ≥ 2) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hsum : ∑ i, a i = 1), (∑ i, a i / (2 - a i) ≥ n / (2 * n - 1))) := id
end

section
open Finset Real Nat
#dtr_static DtrB_F1864 in theorem DtrGoal : ((Set.ncard {f : (Fin 3 → Bool) → Bool | ∀ a b : Fin 3 → Bool, (∀ i : Fin 3, a i ≥ b i) → f a ≥ f b} = 20)) → ((Set.ncard {f : (Fin 3 → Bool) → Bool | ∀ a b : Fin 3 → Bool, (∀ i : Fin 3, a i ≥ b i) → f a ≥ f b} = 20)) := id
end

section

#dtr_static DtrB_F1870 in theorem DtrGoal : (∀ (A B C : ℕ) (h₀ : 0 < A) (h₁ : A ≤ 9) (h₂ : B ≤ 9) (h₃ : C ≤ 9) (h₄ : (A * 100 + B * 10 + C) = B ^ C - A), (A * 100 + B * 10 + C = 127)) → (∀ (A B C : ℕ) (h₀ : 0 < A) (h₁ : A ≤ 9) (h₂ : B ≤ 9) (h₃ : C ≤ 9) (h₄ : (A * 100 + B * 10 + C) = B ^ C - A), (A * 100 + B * 10 + C = 127)) := id
end

section
open Nat BigOperators
#dtr_static DtrB_F1896 in theorem DtrGoal : ((IsLeast {n : ℕ | ∃ a b c : ℕ, a > 0 ∧ b > 0 ∧ c > 0 ∧ n = a + b + c ∧ (a ^ b) % 10 = 4 ∧ (b ^ c) % 10 = 2 ∧ (c ^ a) % 10 = 9} 17)) → ((IsLeast {n : ℕ | ∃ a b c : ℕ, a > 0 ∧ b > 0 ∧ c > 0 ∧ n = a + b + c ∧ (a ^ b) % 10 = 4 ∧ (b ^ c) % 10 = 2 ∧ (c ^ a) % 10 = 9} 17)) := id
end

section
open Real
open scoped BigOperators
#dtr_static DtrB_F1927 in theorem DtrGoal : (∀ (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b > c) (h' : a + c > b) (h'' : b + c > a), (a / (b + c) + b / (c + a) + c / (a + b) < 2)) → (∀ (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b > c) (h' : a + c > b) (h'' : b + c > a), (a / (b + c) + b / (c + a) + c / (a + b) < 2)) := id
end

section

#dtr_static DtrB_F1937 in theorem DtrGoal : (∀ (x y z : ℤ), (¬(x^6 + x^3 + x^3 * y + y = 147^157 ∧ x^3 + x^3 * y + y^2 + y + z^9 = 157^147))) → (∀ (x y z : ℤ), (¬(x^6 + x^3 + x^3 * y + y = 147^157 ∧ x^3 + x^3 * y + y^2 + y + z^9 = 157^147))) := id
end

section
open Real
open scoped BigOperators
#dtr_static DtrB_F1942 in theorem DtrGoal : ((∀ a b : ℤ, a^3 + 5 * b^3 ≠ 2016)) → ((∀ a b : ℤ, a^3 + 5 * b^3 ≠ 2016)) := id
end

section
open Real Set
open scoped BigOperators
#dtr_static DtrB_F1952 in theorem DtrGoal : (∀ (x : Fin 10 → ℝ) (hx : ∀ i, x i ∈ Icc 0 (π/2)) (h : ∑ i, sin (x i)^2 = 1), (3 * ∑ i, sin (x i) ≤ ∑ i, cos (x i))) → (∀ (x : Fin 10 → ℝ) (hx : ∀ i, x i ∈ Icc 0 (π/2)) (h : ∑ i, sin (x i)^2 = 1), (3 * ∑ i, sin (x i) ≤ ∑ i, cos (x i))) := id
end

section

#dtr_static DtrB_F1974 in theorem DtrGoal : ((IsLeast {n | ∃(a b c : ℕ), a > 0 ∧ b > 0 ∧ c > 0 ∧ Nat.lcm a b % 10 = 4 ∧ Nat.lcm b c % 10 = 6 ∧ Nat.lcm c a % 10 = 7 ∧ n = a + b + c} 28)) → ((IsLeast {n | ∃(a b c : ℕ), a > 0 ∧ b > 0 ∧ c > 0 ∧ Nat.lcm a b % 10 = 4 ∧ Nat.lcm b c % 10 = 6 ∧ Nat.lcm c a % 10 = 7 ∧ n = a + b + c} 28)) := id
end

section

#dtr_static DtrB_F1982 in theorem DtrGoal : (∀ (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a^2 + b^2 + c^2 = 3), (1 ≤ 1 / (1 + 2 * a * b) + 1 / (1 + 2 * b * c) + 1 / (1 + 2 * c * a))) → (∀ (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a^2 + b^2 + c^2 = 3), (1 ≤ 1 / (1 + 2 * a * b) + 1 / (1 + 2 * b * c) + 1 / (1 + 2 * c * a))) := id
end

section
open Real Set
open scoped Real
#dtr_static DtrB_F1987 in theorem DtrGoal : (∀ (x : ℝ) (hx : abs x ≤ 1), (sin (4 * arcsin x) = 4 * x * sqrt (1 - x^2) * (1 - 2 * x^2))) → (∀ (x : ℝ) (hx : abs x ≤ 1), (sin (4 * arcsin x) = 4 * x * sqrt (1 - x^2) * (1 - 2 * x^2))) := id
end

section
open Finset
#dtr_static DtrB_F1992 in theorem DtrGoal : ((∑ i ∈ Icc (1 : ℕ) 4, ∑ t ∈ Icc (1 : ℕ) 4, ∑ e ∈ Icc (1 : ℕ) 4, ⌊(i * t * e / 5 : ℝ)⌋ = 168)) → ((∑ i ∈ Icc (1 : ℕ) 4, ∑ t ∈ Icc (1 : ℕ) 4, ∑ e ∈ Icc (1 : ℕ) 4, ⌊(i * t * e / 5 : ℝ)⌋ = 168)) := id
end

section

#dtr_static DtrB_F2062 in theorem DtrGoal : (({n : ℕ | n ∈ Finset.Icc 1 15 ∧ Nat.Prime (n ^ n + 1)} = {1, 2, 4})) → (({n : ℕ | n ∈ Finset.Icc 1 15 ∧ Nat.Prime (n ^ n + 1)} = {1, 2, 4})) := id
end

section

#dtr_static DtrB_F2066 in theorem DtrGoal : (∀ (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c), (a * b * c ≥ (a + b - c) * (b + c - a) * (c + a - b))) → (∀ (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c), (a * b * c ≥ (a + b - c) * (b + c - a) * (c + a - b))) := id
end

section
open Real
#dtr_static DtrB_F2081 in theorem DtrGoal : (∀ (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z), ((x - y) / (x * y + 2 * y + 1) + (y - z) / (y * z + 2 * z + 1) + (z - x) / (z * x + 2 * x + 1) ≥ 0)) → (∀ (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z), ((x - y) / (x * y + 2 * y + 1) + (y - z) / (y * z + 2 * z + 1) + (z - x) / (z * x + 2 * x + 1) ≥ 0)) := id
end

section

#dtr_static DtrB_F2094 in theorem DtrGoal : ((IsGreatest {n | ∀ m ≥ 5, n ∣ m^5 - 5 * m^3 + 4 * m} 120)) → ((IsGreatest {n | ∀ m ≥ 5, n ∣ m^5 - 5 * m^3 + 4 * m} 120)) := id
end

section

#dtr_static DtrB_F2102 in theorem DtrGoal : (∀ (a b : ℝ) (ha : 0 < b) (hb : b < a), (10 ≤ Real.sqrt 2 * a^3 + 3 / (a * b - b^2))) → (∀ (a b : ℝ) (ha : 0 < b) (hb : b < a), (10 ≤ Real.sqrt 2 * a^3 + 3 / (a * b - b^2))) := id
end

section

#dtr_static DtrB_F2105 in theorem DtrGoal : (∀ (n : ℕ) (a : ℕ → ℝ) (h : 2 ≤ n) (ha : ∀ i ∈ Finset.range n, 0 < a i) (ha' : ∀ k ∈ Finset.Icc 1 (n - 1), (a (k - 1) + a k) * (a k + a (k + 1)) = a (k - 1) - a (k + 1)), (a n < 1 / (n - 1))) → (∀ (n : ℕ) (a : ℕ → ℝ) (h : 2 ≤ n) (ha : ∀ i ∈ Finset.range n, 0 < a i) (ha' : ∀ k ∈ Finset.Icc 1 (n - 1), (a (k - 1) + a k) * (a k + a (k + 1)) = a (k - 1) - a (k + 1)), (a n < 1 / (n - 1))) := id
end

section

#dtr_static DtrB_F2106 in theorem DtrGoal : (∀ (a x : ℝ) (ha : a ≠ 0) (h : ∃ n, 20 + n = x ∧ 50 + n = a * x ∧ 100 + n = a ^ 2 * x), (a = 5 / 3)) → (∀ (a x : ℝ) (ha : a ≠ 0) (h : ∃ n, 20 + n = x ∧ 50 + n = a * x ∧ 100 + n = a ^ 2 * x), (a = 5 / 3)) := id
end

section
open Real
open scoped BigOperators
#dtr_static DtrB_F2108 in theorem DtrGoal : (∀ {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (h : ∏ i, a i = 1), (∏ i, (2 + a i) ≥ 3 ^ n)) → (∀ {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (h : ∏ i, a i = 1), (∏ i, (2 + a i) ≥ 3 ^ n)) := id
end

section
open Real Set
open scoped BigOperators
#dtr_static DtrB_F2138 in theorem DtrGoal : (∀ (a b : ℝ) (h : 2*a^2 + 6*b^2 = 3), (∀ x ∈ Icc (-1) 1, |a*x + b| ≤ sqrt 2)) → (∀ (a b : ℝ) (h : 2*a^2 + 6*b^2 = 3), (∀ x ∈ Icc (-1) 1, |a*x + b| ≤ sqrt 2)) := id
end

section
open Topology Filter Real Complex TopologicalSpace Finset
open scoped BigOperators
#dtr_static DtrB_F2160 in theorem DtrGoal : (∀ (x : ℝ), (Tendsto (λ h => (x^2 - (x + h)^2)/h) (𝓝[≠] 0) (𝓝 (-2 * x)))) → (∀ (x : ℝ), (Tendsto (λ h => (x^2 - (x + h)^2)/h) (𝓝[≠] 0) (𝓝 (-2 * x)))) := id
end

section
open Real Set
open scoped BigOperators
#dtr_static DtrB_F2166 in theorem DtrGoal : ((IsLeast {d | ∃ x : ℝ, d = abs (2 + sin x - cos x)} (2 - sqrt 2))) → ((IsLeast {d | ∃ x : ℝ, d = abs (2 + sin x - cos x)} (2 - sqrt 2))) := id
end

section
open Real
#dtr_static DtrB_F2172 in theorem DtrGoal : (∀ (a : ℝ) (h₀ : 0 < a) (h₁ : ∫ x in (0)..a, x^2 + 1 = a * (a^2 + 1) / 2), (a = sqrt 3)) → (∀ (a : ℝ) (h₀ : 0 < a) (h₁ : ∫ x in (0)..a, x^2 + 1 = a * (a^2 + 1) / 2), (a = sqrt 3)) := id
end

section
open Real
#dtr_static DtrB_F2178 in theorem DtrGoal : (∀ (f : ℝ → ℝ) (h₀ : Continuous f) (h₁ : ∀ x, f (2 * x) = 3 * f x) (h₂ : ∫ x in (0)..1, f x = 1), (∫ x in (1)..2, f x = 5)) → (∀ (f : ℝ → ℝ) (h₀ : Continuous f) (h₁ : ∀ x, f (2 * x) = 3 * f x) (h₂ : ∫ x in (0)..1, f x = 1), (∫ x in (1)..2, f x = 5)) := id
end

section
open Finset
#dtr_static DtrB_F2190 in theorem DtrGoal : (({n : ℕ | n ∈ Icc 1000 9999 ∧ (Nat.digits 10 n).toFinset.card < 4}.ncard = 4464)) → (({n : ℕ | n ∈ Icc 1000 9999 ∧ (Nat.digits 10 n).toFinset.card < 4}.ncard = 4464)) := id
end

section
open Real
open scoped BigOperators
#dtr_static DtrB_F2206 in theorem DtrGoal : (∀ {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (h : Nat.choose 4 2 * p^2 * (1 - p)^2 = Nat.choose 4 3 * p^3 * (1 - p)), (p = 3 / 5)) → (∀ {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (h : Nat.choose 4 2 * p^2 * (1 - p)^2 = Nat.choose 4 3 * p^3 * (1 - p)), (p = 3 / 5)) := id
end

section

#dtr_static DtrB_F2207 in theorem DtrGoal : ((IsGreatest {s : ℤ | ∃ r b y : ℤ, s = r + 2 * r * b + 3 * b * y ∧ r + b + y = 15 ∧ r ≥ 0 ∧ b ≥ 0 ∧ y ≥ 0} 168)) → ((IsGreatest {s : ℤ | ∃ r b y : ℤ, s = r + 2 * r * b + 3 * b * y ∧ r + b + y = 15 ∧ r ≥ 0 ∧ b ≥ 0 ∧ y ≥ 0} 168)) := id
end

section

#dtr_static DtrB_F2221 in theorem DtrGoal : (∀ {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 26) (h2 : 1 / a + 1 / b + 1 / c = 28), (a / b + b / c + c / a + a / c + c / b + b / a = 725)) → (∀ {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : a + b + c = 26) (h2 : 1 / a + 1 / b + 1 / c = 28), (a / b + b / c + c / a + a / c + c / b + b / a = 725)) := id
end

section
open Finset
#dtr_static DtrB_F2231 in theorem DtrGoal : (({n : ℕ | n ≤ 420 ∧ (n % 5) ≠ (n % 6) ∧ (n % 6) ≠ (n % 7) ∧ (n % 7) ≠ (n % 5)}.ncard = 250)) → (({n : ℕ | n ≤ 420 ∧ (n % 5) ≠ (n % 6) ∧ (n % 6) ≠ (n % 7) ∧ (n % 7) ≠ (n % 5)}.ncard = 250)) := id
end

section

#dtr_static DtrB_F2254 in theorem DtrGoal : (∀ (k : ℝ), ((∃! r : ℝ, r^4 + k * r^3 + r^2 + 4 * k * r + 16 = 0) ↔ k = 9 / 4 ∨ k = -9 / 4)) → (∀ (k : ℝ), ((∃! r : ℝ, r^4 + k * r^3 + r^2 + 4 * k * r + 16 = 0) ↔ k = 9 / 4 ∨ k = -9 / 4)) := id
end

section

#dtr_static DtrB_F2255 in theorem DtrGoal : (({(a, b, c, d) : ℕ × ℕ × ℕ × ℕ | a > 0 ∧ b > 0 ∧ c > 0 ∧ d > 0 ∧ a ∣ 30 ∧ b ∣ 30 ∧ c ∣ 30 ∧ d ∣ 30 ∧ a * b * c * d > 900}.ncard = 1940)) → (({(a, b, c, d) : ℕ × ℕ × ℕ × ℕ | a > 0 ∧ b > 0 ∧ c > 0 ∧ d > 0 ∧ a ∣ 30 ∧ b ∣ 30 ∧ c ∣ 30 ∧ d ∣ 30 ∧ a * b * c * d > 900}.ncard = 1940)) := id
end

section
open Finset
#dtr_static DtrB_F2286 in theorem DtrGoal : (({(a, b, c) : ℕ × ℕ × ℕ | a > 0 ∧ b > 0 ∧ c > 0 ∧ a < 10 ∧ b < 10 ∧ c < 10 ∧ 20 ∣ a * b * c}.ncard = 102)) → (({(a, b, c) : ℕ × ℕ × ℕ | a > 0 ∧ b > 0 ∧ c > 0 ∧ a < 10 ∧ b < 10 ∧ c < 10 ∧ 20 ∣ a * b * c}.ncard = 102)) := id
end

section

#dtr_static DtrB_F2287 in theorem DtrGoal : ((Set.ncard {p : (ℕ × ℕ) | p.1 ∈ Finset.Icc 1 60 ∧ p.2 ∈ Finset.Icc 1 60 ∧ p.1 ≤ p.2 ∧ p.2 % p.1 = 0 ∧ (p.2 + 1) % (p.1 + 1) = 0} = 106)) → ((Set.ncard {p : (ℕ × ℕ) | p.1 ∈ Finset.Icc 1 60 ∧ p.2 ∈ Finset.Icc 1 60 ∧ p.1 ≤ p.2 ∧ p.2 % p.1 = 0 ∧ (p.2 + 1) % (p.1 + 1) = 0} = 106)) := id
end

section

#dtr_static DtrB_F2303 in theorem DtrGoal : (∀ {e f : ℝ} (h₀ : e / f = 3 / 4) (h₁ : Real.sqrt (e ^ 2 + f ^ 2) = 15), (e * f = 108)) → (∀ {e f : ℝ} (h₀ : e / f = 3 / 4) (h₁ : Real.sqrt (e ^ 2 + f ^ 2) = 15), (e * f = 108)) := id
end

section
open Finset
#dtr_static DtrB_F2315 in theorem DtrGoal : (∀ {s : ℕ → ℝ} (h₀ : s 0 = 1) (h₁ : s 1 = 1) (h₂ : ∀ n > 0, s (2 * n) = s n) (h₃ : ∀ n > 0, s (4 * n + 1) = s (2 * n + 1)) (h₄ : ∀ n > 0, s (4 * n - 1) = s (2 * n - 1) + (s (2 * n - 1))^2 / s (n - 1)), (s 1000 = 720)) → (∀ {s : ℕ → ℝ} (h₀ : s 0 = 1) (h₁ : s 1 = 1) (h₂ : ∀ n > 0, s (2 * n) = s n) (h₃ : ∀ n > 0, s (4 * n + 1) = s (2 * n + 1)) (h₄ : ∀ n > 0, s (4 * n - 1) = s (2 * n - 1) + (s (2 * n - 1))^2 / s (n - 1)), (s 1000 = 720)) := id
end

section
open Real
#dtr_static DtrB_F2341 in theorem DtrGoal : ((¬∃ (x y z : ℝ), 0 < x ∧ 0 < y ∧ 0 < z ∧ (2 * x^2 + y * z) * (2 * y^2 + x * z) * (2 * z^2 + x * y) = 26 * x^2 * y^2 * z^2)) → ((¬∃ (x y z : ℝ), 0 < x ∧ 0 < y ∧ 0 < z ∧ (2 * x^2 + y * z) * (2 * y^2 + x * z) * (2 * z^2 + x * y) = 26 * x^2 * y^2 * z^2)) := id
end

section

#dtr_static DtrB_F2343 in theorem DtrGoal : (∀ {a b : ℝ} (h : 2 * a + a ^ 2 = 2 * b + b ^ 2) (ha : ∃ n : ℤ, a = n), (∃ m : ℤ, b = m)) → (∀ {a b : ℝ} (h : 2 * a + a ^ 2 = 2 * b + b ^ 2) (ha : ∃ n : ℤ, a = n), (∃ m : ℤ, b = m)) := id
end

section
open Finset Real
#dtr_static DtrB_F2374 in theorem DtrGoal : (∀ {n : ℕ} (hn : 2 ≤ n) (x : ℕ → ℝ) (hx : ∀ i ∈ Icc 1 n, 0 ≤ x i ∧ x i ≤ 1), (∃ i ∈ Icc 1 (n - 1), x i * (1 - x (i + 1)) ≥ 1 / 4 * x 1 * (1 - x n))) → (∀ {n : ℕ} (hn : 2 ≤ n) (x : ℕ → ℝ) (hx : ∀ i ∈ Icc 1 n, 0 ≤ x i ∧ x i ≤ 1), (∃ i ∈ Icc 1 (n - 1), x i * (1 - x (i + 1)) ≥ 1 / 4 * x 1 * (1 - x n))) := id
end

section

#dtr_static DtrB_F2457 in theorem DtrGoal : (({z : ℝ | ∃ x y, z = 1/x + 1/y ∧ x^3 + y^3 + 3 * x^2 * y^2 = x^3 * y^3 ∧ x ≠ 0 ∧ y ≠ 0} = {-2, 1})) → (({z : ℝ | ∃ x y, z = 1/x + 1/y ∧ x^3 + y^3 + 3 * x^2 * y^2 = x^3 * y^3 ∧ x ≠ 0 ∧ y ≠ 0} = {-2, 1})) := id
end

section

#dtr_static DtrB_F2489 in theorem DtrGoal : (∀ (a : ℕ → ℤ) (h : ∀ p k, Nat.Prime p → 0 < k → a (p * k + 1) = p * a k - 3 * a p + 13), (a 2013 = 2016)) → (∀ (a : ℕ → ℤ) (h : ∀ p k, Nat.Prime p → 0 < k → a (p * k + 1) = p * a k - 3 * a p + 13), (a 2013 = 2016)) := id
end

section
open Nat BigOperators
#dtr_static DtrB_F2503 in theorem DtrGoal : (∀ (x y : ℤ) (hx : x > 0) (hy : y > 0) (h : x^3 + y^3 = 4 * (x^2 * y + x * y^2 - 5)), ((x, y) = (1, 3) ∨ (x, y) = (3, 1))) → (∀ (x y : ℤ) (hx : x > 0) (hy : y > 0) (h : x^3 + y^3 = 4 * (x^2 * y + x * y^2 - 5)), ((x, y) = (1, 3) ∨ (x, y) = (3, 1))) := id
end

section

#dtr_static DtrB_F2523 in theorem DtrGoal : (({x : ℝ | (x + 2) ^ 4 + (x + 5) ^ 4 = 17} = {-4, -3})) → (({x : ℝ | (x + 2) ^ 4 + (x + 5) ^ 4 = 17} = {-4, -3})) := id
end

section

#dtr_static DtrB_F2567 in theorem DtrGoal : (∀ (x y : ℝ), (x ^ 4 + y ^ 4 + 2 * x ^ 2 * y ^ 2 - 9 * x ^ 2 - 10 * y ^ 2 - 4 * x + 29 = 0 ↔ (x = 2 ∧ y = -1) ∨ (x = 2 ∧ y = 1))) → (∀ (x y : ℝ), (x ^ 4 + y ^ 4 + 2 * x ^ 2 * y ^ 2 - 9 * x ^ 2 - 10 * y ^ 2 - 4 * x + 29 = 0 ↔ (x = 2 ∧ y = -1) ∨ (x = 2 ∧ y = 1))) := id
end

section

#dtr_static DtrB_F2572 in theorem DtrGoal : (∀ (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (h : x ^ 3 + y ^ 3 = x ^ 2 + 42 * x * y + y ^ 2), ((x = 7 ∧ y = 1) ∨ (x = 1 ∧ y = 7) ∨ (x = 22 ∧ y = 22))) → (∀ (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (h : x ^ 3 + y ^ 3 = x ^ 2 + 42 * x * y + y ^ 2), ((x = 7 ∧ y = 1) ∨ (x = 1 ∧ y = 7) ∨ (x = 22 ∧ y = 22))) := id
end

section

#dtr_static DtrB_F2577 in theorem DtrGoal : (∀ (f : ℤ → ℤ), ((∀ x y z, x + y + z = 0 → f x + f y + f z = x * y * z) ↔ ∃ t, ∀ x, f x = (x ^ 3 - x) / 3 + t * x)) → (∀ (f : ℤ → ℤ), ((∀ x y z, x + y + z = 0 → f x + f y + f z = x * y * z) ↔ ∃ t, ∀ x, f x = (x ^ 3 - x) / 3 + t * x)) := id
end

section

#dtr_static DtrB_F2589 in theorem DtrGoal : (∀ (f : ℝ → ℝ) (hf : ∀ x y : ℝ, (f x + y) * (f y + x) = f (x ^ 2) + f (y ^ 2) + 2 * f (x * y)), (∀ x : ℝ, f x = x)) → (∀ (f : ℝ → ℝ) (hf : ∀ x y : ℝ, (f x + y) * (f y + x) = f (x ^ 2) + f (y ^ 2) + 2 * f (x * y)), (∀ x : ℝ, f x = x)) := id
end

section
open Real Set
open scoped BigOperators
#dtr_static DtrB_F2592 in theorem DtrGoal : (∀ (x : ℝ), (x^2 - 4 * x - 6 = sqrt (2 * x^2 - 8 * x + 12) ↔ x = -2 ∨ x = 6)) → (∀ (x : ℝ), (x^2 - 4 * x - 6 = sqrt (2 * x^2 - 8 * x + 12) ↔ x = -2 ∨ x = 6)) := id
end

section
open Real
#dtr_static DtrB_F2594 in theorem DtrGoal : ((tan (arcsin (3 / 5) + arccos (5 / 13)) = -63 / 16)) → ((tan (arcsin (3 / 5) + arccos (5 / 13)) = -63 / 16)) := id
end

section
open Real Set
#dtr_static DtrB_F2601 in theorem DtrGoal : (∀ (x : ℝ), (abs (abs (x + 3) + abs (x - 2)) ≤ 9 ↔ x ∈ Icc (-5) 4)) → (∀ (x : ℝ), (abs (abs (x + 3) + abs (x - 2)) ≤ 9 ↔ x ∈ Icc (-5) 4)) := id
end

section

#dtr_static DtrB_F2610 in theorem DtrGoal : (∀ (f : ℕ+ → ℕ+ ) (hf : ∀ m n : ℕ+, Nat.gcd (f m) n + Nat.lcm m (f n) = Nat.gcd m (f n) + Nat.lcm (f m) n), (∀ n : ℕ+, f n = n)) → (∀ (f : ℕ+ → ℕ+ ) (hf : ∀ m n : ℕ+, Nat.gcd (f m) n + Nat.lcm m (f n) = Nat.gcd m (f n) + Nat.lcm (f m) n), (∀ n : ℕ+, f n = n)) := id
end

section
open Real Set
open scoped Real
#dtr_static DtrB_F2611 in theorem DtrGoal : (∀ (a : ℝ), ((sin (2 * a))^3 * cos (6 * a) + (cos (2 * a))^3 * sin (6 * a) = 3 / 4 * sin (8 * a))) → (∀ (a : ℝ), ((sin (2 * a))^3 * cos (6 * a) + (cos (2 * a))^3 * sin (6 * a) = 3 / 4 * sin (8 * a))) := id
end

section
open Real Set
open scoped Real
#dtr_static DtrB_F2620 in theorem DtrGoal : (∀ {x y : ℝ} (h₁ : x + y = 2 * π / 3) (h₂ : sin x / sin y = 2), (∃ k : ℤ, x = π / 2 + π * k ∧ y = π / 6 - π * k)) → (∀ {x y : ℝ} (h₁ : x + y = 2 * π / 3) (h₂ : sin x / sin y = 2), (∃ k : ℤ, x = π / 2 + π * k ∧ y = π / 6 - π * k)) := id
end

section

#dtr_static DtrB_F2631 in theorem DtrGoal : (∀ (r h : ℝ) (hr : r > 0) (hh : h > 0) (hvol : π * r ^ 2 * h = 98 * π / 9) (hrh : r = h + 1 / 3), (r = 7 / 3 ∧ h = 2)) → (∀ (r h : ℝ) (hr : r > 0) (hh : h > 0) (hvol : π * r ^ 2 * h = 98 * π / 9) (hrh : r = h + 1 / 3), (r = 7 / 3 ∧ h = 2)) := id
end

section
open Real Set
#dtr_static DtrB_F2655 in theorem DtrGoal : (∀ (x : ℝ), (2 ≤ abs (x + 5) ∧ abs (x + 5) ≤ 4 ↔ x ∈ Icc (-9) (-7) ∪ Icc (-3) (-1))) → (∀ (x : ℝ), (2 ≤ abs (x + 5) ∧ abs (x + 5) ≤ 4 ↔ x ∈ Icc (-9) (-7) ∪ Icc (-3) (-1))) := id
end

section
open Topology Filter Real Complex TopologicalSpace Finset
open scoped BigOperators
#dtr_static DtrB_F2672 in theorem DtrGoal : ((¬∃ f : ℝ → ℝ, (∀ y : ℝ, ∃ x : ℝ, f x = y) ∧ (∀ x : ℝ, f (f x) = (x - 1)*f x + 2))) → ((¬∃ f : ℝ → ℝ, (∀ y : ℝ, ∃ x : ℝ, f x = y) ∧ (∀ x : ℝ, f (f x) = (x - 1)*f x + 2))) := id
end

section

#dtr_static DtrB_F2681 in theorem DtrGoal : (∀ (t : ℝ), ((3 : ℝ)^(t^2) = 1 / 3^t * 27^(-(1 + t)) ↔ t = -3 ∨ t = -1)) → (∀ (t : ℝ), ((3 : ℝ)^(t^2) = 1 / 3^t * 27^(-(1 + t)) ↔ t = -3 ∨ t = -1)) := id
end

section
open Real Set
open scoped BigOperators
#dtr_static DtrB_F2683 in theorem DtrGoal : (∀ (f : ℝ → ℝ) (hf : f = λ x => π/2 - abs (arctan (x^2 - 1))), (IsLocalMax f (-1) ∧ IsLocalMax f 1 ∧ IsLocalMin f 0)) → (∀ (f : ℝ → ℝ) (hf : f = λ x => π/2 - abs (arctan (x^2 - 1))), (IsLocalMax f (-1) ∧ IsLocalMax f 1 ∧ IsLocalMin f 0)) := id
end

section
open Real
#dtr_static DtrB_F2684 in theorem DtrGoal : (∀ {x : ℝ} (hx : x ≠ -2), (1 / (x * (x + 2)) - 1 / (x + 1)^2 = 1 / 12 ↔ x = -3 ∨ x = 1)) → (∀ {x : ℝ} (hx : x ≠ -2), (1 / (x * (x + 2)) - 1 / (x + 1)^2 = 1 / 12 ↔ x = -3 ∨ x = 1)) := id
end

section
open Nat
#dtr_static DtrB_F2738 in theorem DtrGoal : (∀ (k : ℕ) (hk : 0 < k), ({(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 3 * k + 1 ∧ a * b + b * c + c * a = 3 * k ^ 2 + 2 * k} = {(k + 1, k, k), (k, k, k + 1), (k, k + 1, k)})) → (∀ (k : ℕ) (hk : 0 < k), ({(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 3 * k + 1 ∧ a * b + b * c + c * a = 3 * k ^ 2 + 2 * k} = {(k + 1, k, k), (k, k, k + 1), (k, k + 1, k)})) := id
end

section

#dtr_static DtrB_F2741 in theorem DtrGoal : (∀ (x : ℕ → ℝ) (hx0 : x 0 = 23900) (hxp : ∀ n, x (n + 1) = x n * 1.09), (round (x 8) = 47622)) → (∀ (x : ℕ → ℝ) (hx0 : x 0 = 23900) (hxp : ∀ n, x (n + 1) = x n * 1.09), (round (x 8) = 47622)) := id
end

section
open Real
#dtr_static DtrB_F2743 in theorem DtrGoal : (((sin (π / 8))^4 + (sin (3 * π / 8))^4 + (sin (5 * π / 8))^4 + (sin (7 * π / 8))^4 = 3 / 2)) → (((sin (π / 8))^4 + (sin (3 * π / 8))^4 + (sin (5 * π / 8))^4 + (sin (7 * π / 8))^4 = 3 / 2)) := id
end

section

#dtr_static DtrB_F2766 in theorem DtrGoal : (∀ (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h1 : x ^ 2 = 2 * (y + z)) (h2 : x ^ 6 = y ^ 6 + z ^ 6 + 31 * (y ^ 2 + z ^ 2)), ((x, y, z) = (2, 1, 1))) → (∀ (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h1 : x ^ 2 = 2 * (y + z)) (h2 : x ^ 6 = y ^ 6 + z ^ 6 + 31 * (y ^ 2 + z ^ 2)), ((x, y, z) = (2, 1, 1))) := id
end

section
open Real Set
#dtr_static DtrB_F2795 in theorem DtrGoal : ((IsLeast {y : ℝ | ∃ x, y = ((cos x)^2 - 4 * cos x + 5) / (3 - 2 * cos x)} ((1 + sqrt 5) / 2))) → ((IsLeast {y : ℝ | ∃ x, y = ((cos x)^2 - 4 * cos x + 5) / (3 - 2 * cos x)} ((1 + sqrt 5) / 2))) := id
end

section
open Real Set
open scoped Real
#dtr_static DtrB_F2825 in theorem DtrGoal : (((1 / 3 : ℝ) < sin (20 * π / 180) ∧ sin (20 * π / 180) < (7 / 20 : ℝ))) → (((1 / 3 : ℝ) < sin (20 * π / 180) ∧ sin (20 * π / 180) < (7 / 20 : ℝ))) := id
end

section
open Real Set
open scoped Real
#dtr_static DtrB_F2835 in theorem DtrGoal : (∀ (α β : ℝ) (h₀ : α ∈ Ioo 0 (π/2)) (h₁ : β ∈ Ioo 0 (π/2)) (h₂ : α < β), (cot β / cot α < cos β / cos α ∧ cos β / cos α < β / α)) → (∀ (α β : ℝ) (h₀ : α ∈ Ioo 0 (π/2)) (h₁ : β ∈ Ioo 0 (π/2)) (h₂ : α < β), (cot β / cot α < cos β / cos α ∧ cos β / cos α < β / α)) := id
end

section
open Real Set
open scoped Real
#dtr_static DtrB_F2848 in theorem DtrGoal : (∀ (α β : ℝ) (h₀ : α ∈ Ioo 0 (π / 2)) (h₁ : β ∈ Ioo 0 (π / 2)) (h₂ : sin α ^ 2 + sin β ^ 2 = sin (α + β)), (α + β = π / 2)) → (∀ (α β : ℝ) (h₀ : α ∈ Ioo 0 (π / 2)) (h₁ : β ∈ Ioo 0 (π / 2)) (h₂ : sin α ^ 2 + sin β ^ 2 = sin (α + β)), (α + β = π / 2)) := id
end

section

#dtr_static DtrB_F2859 in theorem DtrGoal : (∀ {a b c : ℝ} (h₀ : a + b + c = 1) (h₁ : a^2 + b^2 + c^2 = 1) (h₂ : a > b ∧ b > c), (-1 / 3 < c ∧ c < 0)) → (∀ {a b c : ℝ} (h₀ : a + b + c = 1) (h₁ : a^2 + b^2 + c^2 = 1) (h₂ : a > b ∧ b > c), (-1 / 3 < c ∧ c < 0)) := id
end

section
open Real
open scoped BigOperators
#dtr_static DtrB_F2860 in theorem DtrGoal : (∀ (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b > c) (h' : b + c > a) (h'' : c + a > b) (h''' : a + b + c = 2), (a^2 + b^2 + c^2 + 2*a*b*c < 2)) → (∀ (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b > c) (h' : b + c > a) (h'' : c + a > b) (h''' : a + b + c = 2), (a^2 + b^2 + c^2 + 2*a*b*c < 2)) := id
end

section

#dtr_static DtrB_F2863 in theorem DtrGoal : (∀ (x y z : ℝ) (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1), (x * (1 - y) + y * (1 - z) + z * (1 - x) < 1)) → (∀ (x y z : ℝ) (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1), (x * (1 - y) + y * (1 - z) + z * (1 - x) < 1)) := id
end

section

#dtr_static DtrB_F2875 in theorem DtrGoal : (∀ (a : ℝ) (ha : a > 1) (x₁ x₂ : ℝ) (h₁ : (a * x₁ + 1) ^ 2 = a ^ 2 * (1 - x₁ ^ 2)) (h₂ : (a * x₂ + 1) ^ 2 = a ^ 2 * (1 - x₂ ^ 2)) (hx₁ : x₁ > 0) (hx₂ : x₂ < 0), (x₁ < 1 ∧ x₂ > -1)) → (∀ (a : ℝ) (ha : a > 1) (x₁ x₂ : ℝ) (h₁ : (a * x₁ + 1) ^ 2 = a ^ 2 * (1 - x₁ ^ 2)) (h₂ : (a * x₂ + 1) ^ 2 = a ^ 2 * (1 - x₂ ^ 2)) (hx₁ : x₁ > 0) (hx₂ : x₂ < 0), (x₁ < 1 ∧ x₂ > -1)) := id
end

section
open Finset
#dtr_static DtrB_F2904 in theorem DtrGoal : (∀ {a b : ℕ → ℕ} (ha1 : a 1 = 3) (han : ∀ n ≥ 1, a (n + 1) = 3 ^ a n) (hb1 : b 1 = 8) (hbn : ∀ n ≥ 1, b (n + 1) = 8 ^ b n), (∀ n > 0, a (n + 1) > b n)) → (∀ {a b : ℕ → ℕ} (ha1 : a 1 = 3) (han : ∀ n ≥ 1, a (n + 1) = 3 ^ a n) (hb1 : b 1 = 8) (hbn : ∀ n ≥ 1, b (n + 1) = 8 ^ b n), (∀ n > 0, a (n + 1) > b n)) := id
end

section

#dtr_static DtrB_F2933 in theorem DtrGoal : (({n | n ≤ 2012 ∧ 7 ∣ (3^(n + 1) - 1)/2}.encard = 335)) → (({n | n ≤ 2012 ∧ 7 ∣ (3^(n + 1) - 1)/2}.encard = 335)) := id
end

section

#dtr_static DtrB_F2939 in theorem DtrGoal : (∀ (x y z : ℝ) (h₀ : x * y = 6) (h₁ : x - z = 2) (h₂ : x + y + z = 9), (x / y - z / x - z ^ 2 / (x * y) = 2)) → (∀ (x y z : ℝ) (h₀ : x * y = 6) (h₁ : x - z = 2) (h₂ : x + y + z = 9), (x / y - z / x - z ^ 2 / (x * y) = 2)) := id
end

section
open scoped BigOperators
#dtr_static DtrB_F2943 in theorem DtrGoal : (∀ (b g : ℕ → ℕ) (hb0 : b 0 = 1) (hg0 : g 0 = 1) (hbn : ∀ n ≥ 1, b n = b (n - 1) + 2 * g (n - 1)) (hgn : ∀ n ≥ 1, g n = g (n - 1) + g (n - 1)), ((b 7 + g 7 = 383))) → (∀ (b g : ℕ → ℕ) (hb0 : b 0 = 1) (hg0 : g 0 = 1) (hbn : ∀ n ≥ 1, b n = b (n - 1) + 2 * g (n - 1)) (hgn : ∀ n ≥ 1, g n = g (n - 1) + g (n - 1)), ((b 7 + g 7 = 383))) := id
end

section
open Real
#dtr_static DtrB_F2955 in theorem DtrGoal : ((∀ x : ℝ, (2 : ℝ) ^ (x * (1 - x)) ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) ∧ ∃ x₀ : ℝ, (2 : ℝ) ^ (x₀ * (1 - x₀)) = (2 : ℝ) ^ ((1 : ℝ) / 4))) → ((∀ x : ℝ, (2 : ℝ) ^ (x * (1 - x)) ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) ∧ ∃ x₀ : ℝ, (2 : ℝ) ^ (x₀ * (1 - x₀)) = (2 : ℝ) ^ ((1 : ℝ) / 4))) := id
end

section
open Real
#dtr_static DtrB_F2960 in theorem DtrGoal : (∀ (x : ℕ → ℝ) (hx : ∀ i ∈ Finset.range 102, x i = i / 101), (∑ i ∈ Finset.range 102, x i ^ 3 / (1 - 3 * x i + 3 * x i ^ 2) = 51)) → (∀ (x : ℕ → ℝ) (hx : ∀ i ∈ Finset.range 102, x i = i / 101), (∑ i ∈ Finset.range 102, x i ^ 3 / (1 - 3 * x i + 3 * x i ^ 2) = 51)) := id
end

section
open Finset Real
#dtr_static DtrB_F2964 in theorem DtrGoal : (∀ (a : ℕ → ℝ) (h : ∀ i j, a (i + j) ≤ a i + a j) (n : ℕ) (hn : 0 < n), (∑ i ∈ Icc 1 n, (a i)/i ≥ a n)) → (∀ (a : ℕ → ℝ) (h : ∀ i j, a (i + j) ≤ a i + a j) (n : ℕ) (hn : 0 < n), (∑ i ∈ Icc 1 n, (a i)/i ≥ a n)) := id
end

section

#dtr_static DtrB_F2967 in theorem DtrGoal : ((IsGreatest {n | 0 < n ∧ n^200 < 3^500} 15)) → ((IsGreatest {n | 0 < n ∧ n^200 < 3^500} 15)) := id
end

section

#dtr_static DtrB_F2976 in theorem DtrGoal : ((IsGreatest {n | 0 < n ∧ (2^n : ℤ) ∣ 7^2048 - 1} 14)) → ((IsGreatest {n | 0 < n ∧ (2^n : ℤ) ∣ 7^2048 - 1} 14)) := id
end

section

#dtr_static DtrB_F2983 in theorem DtrGoal : (({(x, y, z) : ℤ × ℤ × ℤ | x > 0 ∧ y > 0 ∧ z > 0 ∧ x^2 + y - z = 100 ∧ x + y^2 - z = 124} = {(12, 13, 57)})) → (({(x, y, z) : ℤ × ℤ × ℤ | x > 0 ∧ y > 0 ∧ z > 0 ∧ x^2 + y - z = 100 ∧ x + y^2 - z = 124} = {(12, 13, 57)})) := id
end

section

#dtr_static DtrB_F2985 in theorem DtrGoal : ((∃! A : ℕ, ∃! B : ℕ, A ≤ 9 ∧ B ≤ 9 ∧ (1001 * A + 110 * B) ^ 2 = 57108249 ∧ 10 * A + B = 75)) → ((∃! A : ℕ, ∃! B : ℕ, A ≤ 9 ∧ B ≤ 9 ∧ (1001 * A + 110 * B) ^ 2 = 57108249 ∧ 10 * A + B = 75)) := id
end

section

#dtr_static DtrB_F2995 in theorem DtrGoal : ((Set.ncard {n : ℕ | n ∈ Finset.Icc 1000 9999 ∧ 11 ∣ n ∧ (Nat.digits 10 n).sum ≡ 0 [MOD 11]} = 72)) → ((Set.ncard {n : ℕ | n ∈ Finset.Icc 1000 9999 ∧ 11 ∣ n ∧ (Nat.digits 10 n).sum ≡ 0 [MOD 11]} = 72)) := id
end

section

#dtr_static DtrB_F3017 in theorem DtrGoal : ((IsLeast {x : ℕ | ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ (a / 77 : ℚ) + (b / 91 : ℚ) + (c / 143 : ℚ) = 1 ∧ x = a + b + c} 79)) → ((IsLeast {x : ℕ | ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ (a / 77 : ℚ) + (b / 91 : ℚ) + (c / 143 : ℚ) = 1 ∧ x = a + b + c} 79)) := id
end

section
open BigOperators Real Nat Topology Rat
#dtr_static DtrB_F3019 in theorem DtrGoal : (({n : ℕ | 1 ≤ n ∧ n < 100 ∧ Nat.gcd n 200 = 1}.encard = 40)) → (({n : ℕ | 1 ≤ n ∧ n < 100 ∧ Nat.gcd n 200 = 1}.encard = 40)) := id
end

section

#dtr_static DtrB_F3023 in theorem DtrGoal : ((Set.ncard {p : (ℕ × ℕ) | p.1 ^ 2 % 57 < p.2 ^ 2 % 57 ∧ 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 57} = 738)) → ((Set.ncard {p : (ℕ × ℕ) | p.1 ^ 2 % 57 < p.2 ^ 2 % 57 ∧ 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 57} = 738)) := id
end

section

#dtr_static DtrB_F3032 in theorem DtrGoal : ((IsLeast {n | 0 < n ∧ ∃ k, n = 2 * k^2 ∧ ∃ m, n = 3 * m^3} 648)) → ((IsLeast {n | 0 < n ∧ ∃ k, n = 2 * k^2 ∧ ∃ m, n = 3 * m^3} 648)) := id
end

section
open Real Set
open scoped BigOperators
#dtr_static DtrB_F3043 in theorem DtrGoal : (∀ (f : ℝ → ℝ) (hf : f = λ x => x^2 + 6 * x + 7), (IsLeast {y | ∃ x, y = f (f (f (f x)))} 23)) → (∀ (f : ℝ → ℝ) (hf : f = λ x => x^2 + 6 * x + 7), (IsLeast {y | ∃ x, y = f (f (f (f x)))} 23)) := id
end

section

#dtr_static DtrB_F3058 in theorem DtrGoal : ((IsGreatest {n : ℤ | ∃ x y z : ℤ, n > 0 ∧ x > 0 ∧ y > 0 ∧ z > 0 ∧ n^2 = x^2 + y^2 + z^2 + 2 * x * y + 2 * y * z + 2 * z * x + 3 * x + 3 * y + 3 * z - 6} 8)) → ((IsGreatest {n : ℤ | ∃ x y z : ℤ, n > 0 ∧ x > 0 ∧ y > 0 ∧ z > 0 ∧ n^2 = x^2 + y^2 + z^2 + 2 * x * y + 2 * y * z + 2 * z * x + 3 * x + 3 * y + 3 * z - 6} 8)) := id
end

section

#dtr_static DtrB_F3081 in theorem DtrGoal : (({(d1, d2, d3) : ℕ × ℕ × ℕ | d1 ∣ 360 ∧ d2 ∣ 360 ∧ d3 ∣ 360 ∧ d1 * d2 * d3 ∣ 360}.ncard = 800)) → (({(d1, d2, d3) : ℕ × ℕ × ℕ | d1 ∣ 360 ∧ d2 ∣ 360 ∧ d3 ∣ 360 ∧ d1 * d2 * d3 ∣ 360}.ncard = 800)) := id
end

section
open Finset Real
#dtr_static DtrB_F3085 in theorem DtrGoal : (∀ {x : ℕ → ℝ} (hx012 : x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1) (hxn : ∀ k > 2, x k = (x (k - 1) + x (k - 2) + 1) / x (k - 3)), (x 2013 = 9)) → (∀ {x : ℕ → ℝ} (hx012 : x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1) (hxn : ∀ k > 2, x k = (x (k - 1) + x (k - 2) + 1) / x (k - 3)), (x 2013 = 9)) := id
end

section

#dtr_static DtrB_F3090 in theorem DtrGoal : (∀ (s : ℝ) (hs : s > 0), (6 * s^2 = s^3 + 5 * s ↔ s = 1 ∨ s = 5)) → (∀ (s : ℝ) (hs : s > 0), (6 * s^2 = s^3 + 5 * s ↔ s = 1 ∨ s = 5)) := id
end

section

#dtr_static DtrB_F3113 in theorem DtrGoal : ((Set.ncard {s : Finset ℕ | s ⊆ Finset.Icc 1 19 ∧ s.card = 3 ∧ 4 ∣ ∑ x ∈ s, x} = 244)) → ((Set.ncard {s : Finset ℕ | s ⊆ Finset.Icc 1 19 ∧ s.card = 3 ∧ 4 ∣ ∑ x ∈ s, x} = 244)) := id
end

section
open Finset
#dtr_static DtrB_F3133 in theorem DtrGoal : ((Set.ncard {S : Finset ℕ | S ⊆ Icc 1 10 ∧ ∀ i ∈ Icc 1 9, (i ∈ S) ∨ ((i + 1) ∈ S)} = 144)) → ((Set.ncard {S : Finset ℕ | S ⊆ Icc 1 10 ∧ ∀ i ∈ Icc 1 9, (i ∈ S) ∨ ((i + 1) ∈ S)} = 144)) := id
end

section

#dtr_static DtrB_F3139 in theorem DtrGoal : (∀ (a b c n : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h1 : (a + b) / a = 3) (h2 : (b + c) / b = 4) (h3 : (c + a) / c = n), (n = 7 / 6)) → (∀ (a b c n : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h1 : (a + b) / a = 3) (h2 : (b + c) / b = 4) (h3 : (c + a) / c = n), (n = 7 / 6)) := id
end

section
open Real
#dtr_static DtrB_F3163 in theorem DtrGoal : ((min (min (54 * sqrt 3) 144) (108 * sqrt 6 - 108 * sqrt 2) = 54 * sqrt 3)) → ((min (min (54 * sqrt 3) 144) (108 * sqrt 6 - 108 * sqrt 2) = 54 * sqrt 3)) := id
end

section
open Finset Real
#dtr_static DtrB_F3239 in theorem DtrGoal : (∀ (a : ℕ → ℝ) (ha : ∀ k, a k = 1 / ((k : ℝ) ^ 2 + k)) (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmn : m < n) (hsum : ∑ i ∈ Icc m (n - 1), a i = 1 / 29), (m + n = 840)) → (∀ (a : ℕ → ℝ) (ha : ∀ k, a k = 1 / ((k : ℝ) ^ 2 + k)) (m n : ℕ) (hmpos : 0 < m) (hnpos : 0 < n) (hmn : m < n) (hsum : ∑ i ∈ Icc m (n - 1), a i = 1 / 29), (m + n = 840)) := id
end

section
open Nat
#dtr_static DtrB_F3241 in theorem DtrGoal : ((IsLeast {p | p.Prime ∧ ∃ a d : ℕ, a > 0 ∧ d > 0 ∧ a + 4 * d = p ∧ ∀ i ∈ Finset.range 5, (a + i * d).Prime} 29)) → ((IsLeast {p | p.Prime ∧ ∃ a d : ℕ, a > 0 ∧ d > 0 ∧ a + 4 * d = p ∧ ∀ i ∈ Finset.range 5, (a + i * d).Prime} 29)) := id
end

section

#dtr_static DtrB_F3282 in theorem DtrGoal : (∀ (k : ℕ) (hk : k > 0) (a : ℕ → ℤ) (ha1 : a 1 = k + 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 - k * a n + k), (∀ m n : ℕ, m > 0 → n > 0 → m ≠ n → IsCoprime (a m) (a n))) → (∀ (k : ℕ) (hk : k > 0) (a : ℕ → ℤ) (ha1 : a 1 = k + 1) (han : ∀ n ≥ 1, a (n + 1) = a n ^ 2 - k * a n + k), (∀ m n : ℕ, m > 0 → n > 0 → m ≠ n → IsCoprime (a m) (a n))) := id
end

section

#dtr_static DtrB_F3294 in theorem DtrGoal : (∀ {a : ℕ → ℤ} (ha0 : a 0 = 0) (han : ∀ n ≥ 2, a n + a (n - 2) ≥ 2 * a (n - 1)), (∀ n > 0, ∀ k ∈ Finset.Icc 0 n, n * a k ≤ k * a n)) → (∀ {a : ℕ → ℤ} (ha0 : a 0 = 0) (han : ∀ n ≥ 2, a n + a (n - 2) ≥ 2 * a (n - 1)), (∀ n > 0, ∀ k ∈ Finset.Icc 0 n, n * a k ≤ k * a n)) := id
end

section

#dtr_static DtrB_F3297 in theorem DtrGoal : (∀ (n : ℤ) (hn : 133^5 + 110^5 + 84^5 + 27^5 = n^5), (n = 144)) → (∀ (n : ℤ) (hn : 133^5 + 110^5 + 84^5 + 27^5 = n^5), (n = 144)) := id
end

section
open scoped Nat
#dtr_static DtrB_F3303 in theorem DtrGoal : (∀ {k : ℤ} (hk : ∃ a d, 36 + k = a^2 ∧ 300 + k = (a + d)^2 ∧ 596 + k = (a + 2 * d)^2), (k = 925)) → (∀ {k : ℤ} (hk : ∃ a d, 36 + k = a^2 ∧ 300 + k = (a + d)^2 ∧ 596 + k = (a + 2 * d)^2), (k = 925)) := id
end

section

#dtr_static DtrB_F3314 in theorem DtrGoal : (({n : ℤ | n ∈ Set.Icc 1 1000 ∧ ∃ a b, a^2 - b^2 = n}.ncard = 750)) → (({n : ℤ | n ∈ Set.Icc 1 1000 ∧ ∃ a b, a^2 - b^2 = n}.ncard = 750)) := id
end

section

#dtr_static DtrB_F3316 in theorem DtrGoal : (∀ {f : ℕ → ℕ → ℕ} (hf1 : ∀ x, f x x = x) (hf2 : ∀ x y, f x y = f y x) (hf3 : ∀ x y, (x + y) * f x y = y * f x (x + y)), (f 14 52 = 364)) → (∀ {f : ℕ → ℕ → ℕ} (hf1 : ∀ x, f x x = x) (hf2 : ∀ x y, f x y = f y x) (hf3 : ∀ x y, (x + y) * f x y = y * f x (x + y)), (f 14 52 = 364)) := id
end

section
open Real
open scoped BigOperators
#dtr_static DtrB_F3323 in theorem DtrGoal : ((∀ n : ℕ, n > 0 → Set.Infinite {(x, y, z) : ℕ × ℕ × ℕ | x > 0 ∧ y > 0 ∧ z > 0 ∧ x^2 + y^2 = z^n})) → ((∀ n : ℕ, n > 0 → Set.Infinite {(x, y, z) : ℕ × ℕ × ℕ | x > 0 ∧ y > 0 ∧ z > 0 ∧ x^2 + y^2 = z^n})) := id
end

section

#dtr_static DtrB_F3354 in theorem DtrGoal : ((IsGreatest {n : ℤ | 0 < n ∧ (n + 10) ∣ (n ^ 3 + 100)} 890)) → ((IsGreatest {n : ℤ | 0 < n ∧ (n + 10) ∣ (n ^ 3 + 100)} 890)) := id
end

section

#dtr_static DtrB_F3369 in theorem DtrGoal : ((Set.ncard {p : ℤ × ℤ | p.1 > 0 ∧ p.2 > 0 ∧ p.1 ≤ 2 * p.2 ∧ 2 * p.2 ≤ 60 ∧ p.2 ≤ 2 * p.1 ∧ 2 * p.1 ≤ 60} = 480)) → ((Set.ncard {p : ℤ × ℤ | p.1 > 0 ∧ p.2 > 0 ∧ p.1 ≤ 2 * p.2 ∧ 2 * p.2 ≤ 60 ∧ p.2 ≤ 2 * p.1 ∧ 2 * p.1 ≤ 60} = 480)) := id
end

section

#dtr_static DtrB_F3375 in theorem DtrGoal : (∀ (b : ℝ) (hb : 0 < b) (z : ℂ) (hz : z = 9 + b * .I) (h : (z ^ 2).im = (z ^ 3).im), (b = 15)) → (∀ (b : ℝ) (hb : 0 < b) (z : ℂ) (hz : z = 9 + b * .I) (h : (z ^ 2).im = (z ^ 3).im), (b = 15)) := id
end

section
open Complex Filter Function Metric Finset
open scoped BigOperators Topology
#dtr_static DtrB_F3387 in theorem DtrGoal : (∀ (F : ℂ → ℂ) (hF : ∀ z, z ≠ I → F z = (z + I) / (z - I)) (z : ℕ → ℂ) (hz0 : z 0 = 1 / 137 + I) (hz : ∀ n > 0, z n = F (z (n - 1))), ((z 2002).re + (z 2002).im = 275)) → (∀ (F : ℂ → ℂ) (hF : ∀ z, z ≠ I → F z = (z + I) / (z - I)) (z : ℕ → ℂ) (hz0 : z 0 = 1 / 137 + I) (hz : ∀ n > 0, z n = F (z (n - 1))), ((z 2002).re + (z 2002).im = 275)) := id
end

section

#dtr_static DtrB_F3390 in theorem DtrGoal : (∀ (x y : ℤ) (h : y^2 + 3 * x^2 * y^2 = 30 * x^2 + 517), (3 * x^2 * y^2 = 588)) → (∀ (x y : ℤ) (h : y^2 + 3 * x^2 * y^2 = 30 * x^2 + 517), (3 * x^2 * y^2 = 588)) := id
end

section
open scoped BigOperators
#dtr_static DtrB_F3392 in theorem DtrGoal : ((¬∃ m n : ℤ, (5 * m ^ 2 - 6 * m * n + 7 * n ^ 2) = 1985)) → ((¬∃ m n : ℤ, (5 * m ^ 2 - 6 * m * n + 7 * n ^ 2) = 1985)) := id
end

section

#dtr_static DtrB_F3404 in theorem DtrGoal : (∀ (x y : ℤ), (x ^ 3 - y ^ 3 = 2 * x * y + 8 ↔ (x = 2 ∧ y = 0) ∨ (x = 0 ∧ y = -2))) → (∀ (x y : ℤ), (x ^ 3 - y ^ 3 = 2 * x * y + 8 ↔ (x = 2 ∧ y = 0) ∨ (x = 0 ∧ y = -2))) := id
end

section
open Real
open scoped BigOperators
#dtr_static DtrB_F3406 in theorem DtrGoal : (∀ {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (h : ∏ i, a i = 1), (∑ i, a i ≥ n)) → (∀ {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (h : ∏ i, a i = 1), (∑ i, a i ≥ n)) := id
end

section

#dtr_static DtrB_F3418 in theorem DtrGoal : (∀ (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (h : ∀ n, a (n + 1) ≤ a n - (a n)^2), (∀ n ≥ 2, a n ≤ 1 / (n + 2))) → (∀ (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (h : ∀ n, a (n + 1) ≤ a n - (a n)^2), (∀ n ≥ 2, a n ≤ 1 / (n + 2))) := id
end

section

#dtr_static DtrB_F3435 in theorem DtrGoal : ((¬∃ n : ℕ, ∃ m : ℕ, n > 0 ∧ m > 0 ∧ (n * (n + 1)) = (m * (m + 2)))) → ((¬∃ n : ℕ, ∃ m : ℕ, n > 0 ∧ m > 0 ∧ (n * (n + 1)) = (m * (m + 2)))) := id
end

section

#dtr_static DtrB_F3444 in theorem DtrGoal : (∀ (a : ℝ) (ha : 0 < a) (h1 : Int.fract (a⁻¹) = Int.fract (a^2)) (h2 : 2 < a^2 ∧ a^2 < 3), (a^12 - 144 * a⁻¹ = 233)) → (∀ (a : ℝ) (ha : 0 < a) (h1 : Int.fract (a⁻¹) = Int.fract (a^2)) (h2 : 2 < a^2 ∧ a^2 < 3), (a^12 - 144 * a⁻¹ = 233)) := id
end

section

#dtr_static DtrB_F3472 in theorem DtrGoal : ((IsGreatest {x | ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = Nat.gcd a b + Nat.gcd b c + Nat.gcd c a + 120 ∧ x = a} 240)) → ((IsGreatest {x | ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = Nat.gcd a b + Nat.gcd b c + Nat.gcd c a + 120 ∧ x = a} 240)) := id
end

section
open Real Set
#dtr_static DtrB_F3475 in theorem DtrGoal : ((sin (arcsin 0.4 + arcsin 0.5) * sin (arcsin 0.5 - arcsin 0.4) = 0.09)) → ((sin (arcsin 0.4 + arcsin 0.5) * sin (arcsin 0.5 - arcsin 0.4) = 0.09)) := id
end

section
open Finset
#dtr_static DtrB_F3484 in theorem DtrGoal : (∀ {a : ℕ → ℕ} (ha1 : a 1 = 1) (han : ∀ n > 1, a n = Nat.gcd (a (n - 1)) n + 1), (a 2002 = 3)) → (∀ {a : ℕ → ℕ} (ha1 : a 1 = 1) (han : ∀ n > 1, a n = Nat.gcd (a (n - 1)) n + 1), (a 2002 = 3)) := id
end

section
open Real Set
open scoped Real
#dtr_static DtrB_F3498 in theorem DtrGoal : (((tan (π / 9)^2 - sin (π / 9)^2) / (tan (π / 9)^2 * sin (π / 9)^2) = 1)) → (((tan (π / 9)^2 - sin (π / 9)^2) / (tan (π / 9)^2 * sin (π / 9)^2) = 1)) := id
end

section

#dtr_static DtrB_F3510 in theorem DtrGoal : ((Set.ncard {n : ℕ | n ∈ Finset.Icc 10 99 ∧ Even (Nat.divisors n).card} = 84)) → ((Set.ncard {n : ℕ | n ∈ Finset.Icc 10 99 ∧ Even (Nat.divisors n).card} = 84)) := id
end

section

#dtr_static DtrB_F3512 in theorem DtrGoal : (∀ (n : ℕ) (hn : n > 0) (a : Fin n → ℝ) (hsum : ∑ i : Fin n, a i = 40) (hsum' : ∑ i : Fin n, (1 - a i) = 20), (∑ i : Fin n, (1 + a i) = 100)) → (∀ (n : ℕ) (hn : n > 0) (a : Fin n → ℝ) (hsum : ∑ i : Fin n, a i = 40) (hsum' : ∑ i : Fin n, (1 - a i) = 20), (∑ i : Fin n, (1 + a i) = 100)) := id
end

section

#dtr_static DtrB_F3551 in theorem DtrGoal : (∀ {a b c : ℂ} (h₀ : a^2 + a * b + b^2 = 1 + .I) (h₁ : b^2 + b * c + c^2 = -2) (h₂ : c^2 + c * a + a^2 = 1), ((a * b + b * c + c * a)^2 = (-11 - 4 * .I) / 3)) → (∀ {a b c : ℂ} (h₀ : a^2 + a * b + b^2 = 1 + .I) (h₁ : b^2 + b * c + c^2 = -2) (h₂ : c^2 + c * a + a^2 = 1), ((a * b + b * c + c * a)^2 = (-11 - 4 * .I) / 3)) := id
end

section

#dtr_static DtrB_F3566 in theorem DtrGoal : ((Set.encard {p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 < 16 ∧ p.1 ^ 2 + p.2 ^ 2 < 8 * p.1 ∧ p.1 ^ 2 + p.2 ^ 2 < 8 * p.2} = 6)) → ((Set.encard {p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 < 16 ∧ p.1 ^ 2 + p.2 ^ 2 < 8 * p.1 ∧ p.1 ^ 2 + p.2 ^ 2 < 8 * p.2} = 6)) := id
end

section
open Finset
#dtr_static DtrB_F3569 in theorem DtrGoal : (({S : Finset ℕ | S ⊆ {1, 2, 3, 4, 5, 6} ∧ S ≠ ∅ ∧ ∀ T ⊆ S, T.sum id ≠ 10}.ncard = 34)) → (({S : Finset ℕ | S ⊆ {1, 2, 3, 4, 5, 6} ∧ S ≠ ∅ ∧ ∀ T ⊆ S, T.sum id ≠ 10}.ncard = 34)) := id
end

section

#dtr_static DtrB_F3585 in theorem DtrGoal : (({(n,m) : ℕ × ℕ | n > 0 ∧ m > 0 ∧ n^2 + m^2 = 9364} = {(30, 92), (92, 30)})) → (({(n,m) : ℕ × ℕ | n > 0 ∧ m > 0 ∧ n^2 + m^2 = 9364} = {(30, 92), (92, 30)})) := id
end

section

#dtr_static DtrB_F3587 in theorem DtrGoal : (({(x, y) : ℝ × ℝ | y^4 - y^2 = 0 ∧ x * y^3 - x * y = 0 ∧ x^3 * y - x * y = 0 ∧ x^4 - x^2 = 0}.ncard = 9)) → (({(x, y) : ℝ × ℝ | y^4 - y^2 = 0 ∧ x * y^3 - x * y = 0 ∧ x^3 * y - x * y = 0 ∧ x^4 - x^2 = 0}.ncard = 9)) := id
end

section
open Real
#dtr_static DtrB_F3594 in theorem DtrGoal : ((∑ᶠ x ∈ {x : ℝ | ∃ y, x^2 = x + y + 4 ∧ y^2 = y - 15 * x + 36}, x = 0)) → ((∑ᶠ x ∈ {x : ℝ | ∃ y, x^2 = x + y + 4 ∧ y^2 = y - 15 * x + 36}, x = 0)) := id
end

section

#dtr_static DtrB_F3601 in theorem DtrGoal : ((Set.ncard {t : (Fin 3 → ℕ) | t 0 ≤ 23 ∧ t 1 ≤ 59 ∧ t 2 ≤ 59 ∧ t 0 + t 1 = t 2} = 1164)) → ((Set.ncard {t : (Fin 3 → ℕ) | t 0 ≤ 23 ∧ t 1 ≤ 59 ∧ t 2 ≤ 59 ∧ t 0 + t 1 = t 2} = 1164)) := id
end

section

#dtr_static DtrB_F3605 in theorem DtrGoal : (∀ (a b : ℝ) (h : a * b / (a ^ 2 + b ^ 2) = 1 / 4), ((|a ^ 2 - b ^ 2| / (a ^ 2 + b ^ 2)) = Real.sqrt 3 / 2)) → (∀ (a b : ℝ) (h : a * b / (a ^ 2 + b ^ 2) = 1 / 4), ((|a ^ 2 - b ^ 2| / (a ^ 2 + b ^ 2)) = Real.sqrt 3 / 2)) := id
end

section
open Nat
#dtr_static DtrB_F3611 in theorem DtrGoal : (({k : ℕ | 1 ≤ k ∧ k ≤ 2013 ∧ (k ^ k) % 10 = 1}.encard = 202)) → (({k : ℕ | 1 ≤ k ∧ k ≤ 2013 ∧ (k ^ k) % 10 = 1}.encard = 202)) := id
end

section

#dtr_static DtrB_F3648 in theorem DtrGoal : (∀ {a b c d : ℕ} (ha : Odd a) (hb : Odd b) (hc : Odd c) (hd : Odd d) (hord : a < b ∧ b < c ∧ c < d) (hmul : a * d = b * c) (hk : ∃ k, a + d = 2 ^ k) (hm : ∃ m, b + c = 2 ^ m), (a = 1)) → (∀ {a b c d : ℕ} (ha : Odd a) (hb : Odd b) (hc : Odd c) (hd : Odd d) (hord : a < b ∧ b < c ∧ c < d) (hmul : a * d = b * c) (hk : ∃ k, a + d = 2 ^ k) (hm : ∃ m, b + c = 2 ^ m), (a = 1)) := id
end

section

#dtr_static DtrB_F3675 in theorem DtrGoal : (∀ (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z), (x^2 + x * y^2 + x * y * z^2 ≥ 4 * x * y * z - 4)) → (∀ (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z), (x^2 + x * y^2 + x * y * z^2 ≥ 4 * x * y * z - 4)) := id
end

section

#dtr_static DtrB_F3692 in theorem DtrGoal : (∀ (f : ℕ → ℕ) (hfadd : ∀ m n, f (m + n) = f m + f n ∨ f (m + n) = f m + f n + 1) (hf2 : f 2 = 0) (hf3 : 0 < f 3) (hf9999 : f 9999 = 3333), (f 1982 = 660)) → (∀ (f : ℕ → ℕ) (hfadd : ∀ m n, f (m + n) = f m + f n ∨ f (m + n) = f m + f n + 1) (hf2 : f 2 = 0) (hf3 : 0 < f 3) (hf9999 : f 9999 = 3333), (f 1982 = 660)) := id
end

section

#dtr_static DtrB_F3697 in theorem DtrGoal : (∀ (x y z : ℝ), (x * y = z - x - y ∧ x * z = y - x - z ∧ y * z = x - y - z ↔ (x = -2 ∧ y = 0 ∧ z = -2) ∨ (x = -2 ∧ y = -2 ∧ z = 0) ∨ (x = 0 ∧ y = 0 ∧ z = 0) ∨ (x = 0 ∧ y = -2 ∧ z = -2) ∨ (x = -1 ∧ y = -1 ∧ z = -1))) → (∀ (x y z : ℝ), (x * y = z - x - y ∧ x * z = y - x - z ∧ y * z = x - y - z ↔ (x = -2 ∧ y = 0 ∧ z = -2) ∨ (x = -2 ∧ y = -2 ∧ z = 0) ∨ (x = 0 ∧ y = 0 ∧ z = 0) ∨ (x = 0 ∧ y = -2 ∧ z = -2) ∨ (x = -1 ∧ y = -1 ∧ z = -1))) := id
end

section
open Finset Real
#dtr_static DtrB_F3749 in theorem DtrGoal : (∀ (n : ℕ), ((3 ≤ n ∧ ∀ a : ℕ → ℝ, (∑ i ∈ range n, a i = 0) → ∑ i ∈ range n, a i * a ((i + 1) % n) ≤ 0) ↔ n = 3 ∨ n = 4)) → (∀ (n : ℕ), ((3 ≤ n ∧ ∀ a : ℕ → ℝ, (∑ i ∈ range n, a i = 0) → ∑ i ∈ range n, a i * a ((i + 1) % n) ≤ 0) ↔ n = 3 ∨ n = 4)) := id
end

section

#dtr_static DtrB_F3750 in theorem DtrGoal : (∀ (f : ℕ → ℕ), ((∀ x y, x * f y + y * f x = (x + y) * f (x ^ 2 + y ^ 2)) ↔ ∀ x, f x = f 0)) → (∀ (f : ℕ → ℕ), ((∀ x y, x * f y + y * f x = (x + y) * f (x ^ 2 + y ^ 2)) ↔ ∀ x, f x = f 0)) := id
end

section

#dtr_static DtrB_F3756 in theorem DtrGoal : (∀ (a b : ℤ), (7*a+14*b=5*a^2+5*a*b+5*b^2 ↔ (a=-1 ∧ b=3) ∨ (a=0 ∧ b=0) ∨ (a=1 ∧ b=2))) → (∀ (a b : ℤ), (7*a+14*b=5*a^2+5*a*b+5*b^2 ↔ (a=-1 ∧ b=3) ∨ (a=0 ∧ b=0) ∨ (a=1 ∧ b=2))) := id
end

section
open Nat BigOperators
#dtr_static DtrB_F3762 in theorem DtrGoal : (∀ (m n : ℕ), (n ! ≠ m^2 + 2019)) → (∀ (m n : ℕ), (n ! ≠ m^2 + 2019)) := id
end

section
open Finset Real Nat
#dtr_static DtrB_F3772 in theorem DtrGoal : (∀ {n p : ℕ} (hn : 0 < n) (hp : 0 < p), (∑ k ∈ Icc 1 n, ∏ i ∈ range (p + 1), (k + i) = (∏ i ∈ range (p + 2), (n + i)) / (p + 2))) → (∀ {n p : ℕ} (hn : 0 < n) (hp : 0 < p), (∑ k ∈ Icc 1 n, ∏ i ∈ range (p + 1), (k + i) = (∏ i ∈ range (p + 2), (n + i)) / (p + 2))) := id
end

section

#dtr_static DtrB_F3773 in theorem DtrGoal : (({(a, b, c) : ℕ × ℕ × ℕ | a ≥ b ∧ b ≥ c ∧ 1 * a^3 + 9 * b^2 + 9 * c + 7 = 1997} = {(10, 10, 10)})) → (({(a, b, c) : ℕ × ℕ × ℕ | a ≥ b ∧ b ≥ c ∧ 1 * a^3 + 9 * b^2 + 9 * c + 7 = 1997} = {(10, 10, 10)})) := id
end

section
open Real Set
open scoped Real
#dtr_static DtrB_F3797 in theorem DtrGoal : ((sin (π/10)^3 + sin (π/10)^2 = 1/8)) → ((sin (π/10)^3 + sin (π/10)^2 = 1/8)) := id
end

section

#dtr_static DtrB_F3806 in theorem DtrGoal : (∀ {a b c : ℝ} (h₀ : a + b + c = 100) (h₁ : a * b + b * c + c * a = 20) (h₂ : (a + b) * (a + c) = 24), (b * c = 224 ∨ b * c = -176)) → (∀ {a b c : ℝ} (h₀ : a + b + c = 100) (h₁ : a * b + b * c + c * a = 20) (h₂ : (a + b) * (a + c) = 24), (b * c = 224 ∨ b * c = -176)) := id
end

section

#dtr_static DtrB_F3811 in theorem DtrGoal : (∀ (m : ℤ), (IsSquare (m^2 + 6 * m + 28) ↔ m = 6 ∨ m = -12)) → (∀ (m : ℤ), (IsSquare (m^2 + 6 * m + 28) ↔ m = 6 ∨ m = -12)) := id
end

section

#dtr_static DtrB_F3815 in theorem DtrGoal : (∀ (x y : ℝ), ((x + y) ^ 2 = (x + 1) * (y - 1) ↔ (x, y) = (-1, 1))) → (∀ (x y : ℝ), ((x + y) ^ 2 = (x + 1) * (y - 1) ↔ (x, y) = (-1, 1))) := id
end

section

#dtr_static DtrB_F3843 in theorem DtrGoal : ((IsLeast {k | ∃ x y : ℤ, x ≥ 1 ∧ y ≥ 1 ∧ x ^ 2 - 29 * y ^ 2 = 1 ∧ x + y = k} 11621)) → ((IsLeast {k | ∃ x y : ℤ, x ≥ 1 ∧ y ≥ 1 ∧ x ^ 2 - 29 * y ^ 2 = 1 ∧ x + y = k} 11621)) := id
end

section
open Set Int Nat
#dtr_static DtrB_F3844 in theorem DtrGoal : (({(x, y) : ℤ × ℤ | x ^ 2 + 2 * y ^ 2 < 25}.ncard = 55)) → (({(x, y) : ℤ × ℤ | x ^ 2 + 2 * y ^ 2 < 25}.ncard = 55)) := id
end

section
open Real
open scoped BigOperators
#dtr_static DtrB_F3850 in theorem DtrGoal : (({(x,y):ℤ × ℤ | 231* x^2 = 130 * y^2} = {(0,0)})) → (({(x,y):ℤ × ℤ | 231* x^2 = 130 * y^2} = {(0,0)})) := id
end

section
open Real Set
open scoped BigOperators
#dtr_static DtrB_F3859 in theorem DtrGoal : (∀ {f : ℝ → ℝ} (hf : f = λ x => if x < 1 then 0 else 2 * x - 2), ({x | f (f (f (f x))) = x}.ncard = 2)) → (∀ {f : ℝ → ℝ} (hf : f = λ x => if x < 1 then 0 else 2 * x - 2), ({x | f (f (f (f x))) = x}.ncard = 2)) := id
end

section
open Real Set
open scoped BigOperators
#dtr_static DtrB_F3860 in theorem DtrGoal : (({x : ℝ | x^3 - x^2 - x + 2 = 0}.encard = 1)) → (({x : ℝ | x^3 - x^2 - x + 2 = 0}.encard = 1)) := id
end

section
open Finset
#dtr_static DtrB_F3862 in theorem DtrGoal : (∀ (L : ℕ) (hL : L > 0), (IsSquare (∑ n ∈ Icc 1 L, ⌊(n / 2 : ℝ)⌋) ↔ L = 1 ∨ Even L)) → (∀ (L : ℕ) (hL : L > 0), (IsSquare (∑ n ∈ Icc 1 L, ⌊(n / 2 : ℝ)⌋) ↔ L = 1 ∨ Even L)) := id
end

section
open Real Set
open scoped BigOperators
#dtr_static DtrB_F3865 in theorem DtrGoal : (∀ {f : ℕ → ℝ → ℝ} (hf1 : ∀ x, f 1 x = sqrt (x ^ 2 + 48)) (hfn : ∀ n ≥ 1, ∀ x, f (n + 1) x = sqrt (x ^ 2 + 6 * f n x)), (∀ n > 0, {x | f n x = 2 * x} = {4})) → (∀ {f : ℕ → ℝ → ℝ} (hf1 : ∀ x, f 1 x = sqrt (x ^ 2 + 48)) (hfn : ∀ n ≥ 1, ∀ x, f (n + 1) x = sqrt (x ^ 2 + 6 * f n x)), (∀ n > 0, {x | f n x = 2 * x} = {4})) := id
end

section

#dtr_static DtrB_F3883 in theorem DtrGoal : (∀ (a : ℕ → ℤ) (ha : ∀ i ∈ Finset.Icc 1 2017, 0 < a i) (h : ∀ m ∈ Finset.Icc 1 2017, 3 * (∑ i ∈ Finset.Icc 1 m, a i)^2 = ∑ i ∈ Finset.Icc 1 m, (a i)^3), (a 1337 = 4011)) → (∀ (a : ℕ → ℤ) (ha : ∀ i ∈ Finset.Icc 1 2017, 0 < a i) (h : ∀ m ∈ Finset.Icc 1 2017, 3 * (∑ i ∈ Finset.Icc 1 m, a i)^2 = ∑ i ∈ Finset.Icc 1 m, (a i)^3), (a 1337 = 4011)) := id
end

section

#dtr_static DtrB_F3904 in theorem DtrGoal : (∀ {x y : ℤ} (hx : x > 0) (hy : y > 0) (h : 9 * (x ^ 2 + y ^ 2 + 1) + 2 * (3 * x * y + 2) = 2005), ((x = 7 ∧ y = 11) ∨ (x = 11 ∧ y = 7))) → (∀ {x y : ℤ} (hx : x > 0) (hy : y > 0) (h : 9 * (x ^ 2 + y ^ 2 + 1) + 2 * (3 * x * y + 2) = 2005), ((x = 7 ∧ y = 11) ∨ (x = 11 ∧ y = 7))) := id
end

section

#dtr_static DtrB_F3923 in theorem DtrGoal : (∀ (x y z : ℝ) (h1 : y / 2 = x - z - 5) (h2 : 4 * x ^ 2 + 9 * y ^ 2 - 72 * z = 0), (x = 9 ∧ y = -2 ∧ z = 5)) → (∀ (x y z : ℝ) (h1 : y / 2 = x - z - 5) (h2 : 4 * x ^ 2 + 9 * y ^ 2 - 72 * z = 0), (x = 9 ∧ y = -2 ∧ z = 5)) := id
end

section

#dtr_static DtrB_F3927 in theorem DtrGoal : (∀ (x : ℝ), ((x / (2 * x + 6) - 2 / (5 * x + 5)) * (10 * x ^ 2 + 40 * x + 30) = 5 * x ^ 2 - 3 * x - 7 ↔ x = 5 / 4)) → (∀ (x : ℝ), ((x / (2 * x + 6) - 2 / (5 * x + 5)) * (10 * x ^ 2 + 40 * x + 30) = 5 * x ^ 2 - 3 * x - 7 ↔ x = 5 / 4)) := id
end

section

#dtr_static DtrB_F3944 in theorem DtrGoal : (∀ (x y : ℝ), (x * (x - 2) + y * (y + 4) + 5 = 0 ↔ (x = 1 ∧ y = -2))) → (∀ (x y : ℝ), (x * (x - 2) + y * (y + 4) + 5 = 0 ↔ (x = 1 ∧ y = -2))) := id
end

section

#dtr_static DtrB_F3964 in theorem DtrGoal : (∀ (x y : ℝ) (hx : x < y) (hy : y < 0), (Real.sqrt ((x - y)^2) + Real.sqrt ((x + y)^2) = -2 * x)) → (∀ (x y : ℝ) (hx : x < y) (hy : y < 0), (Real.sqrt ((x - y)^2) + Real.sqrt ((x + y)^2) = -2 * x)) := id
end

section

#dtr_static DtrB_F3968 in theorem DtrGoal : (∀ (x y : ℝ) (t : ℝ) (h : t ≠ 0) (hx : x = 3 * t + 3 / (4 * t)) (hy : y = 5 * t - 5 / (4 * t)), (x ^ 2 / 9 - y ^ 2 / 25 = 1)) → (∀ (x y : ℝ) (t : ℝ) (h : t ≠ 0) (hx : x = 3 * t + 3 / (4 * t)) (hy : y = 5 * t - 5 / (4 * t)), (x ^ 2 / 9 - y ^ 2 / 25 = 1)) := id
end

section
open Finset
#dtr_static DtrB_F3975 in theorem DtrGoal : (({s : Finset ℕ | s ⊆ Icc 1 10 ∧ ∃! x, x ∈ s ∧ x + 1 ∈ s}.ncard = 235)) → (({s : Finset ℕ | s ⊆ Icc 1 10 ∧ ∃! x, x ∈ s ∧ x + 1 ∈ s}.ncard = 235)) := id
end

section

#dtr_static DtrB_F3993 in theorem DtrGoal : ((Set.ncard {⟨A, B⟩ : Finset ℕ × Finset ℕ | A ⊆ Finset.Icc 1 5 ∧ B ⊆ Finset.Icc 1 5 ∧ A.card * B.card = (A ∩ B).card * (A ∪ B).card} = 454)) → ((Set.ncard {⟨A, B⟩ : Finset ℕ × Finset ℕ | A ⊆ Finset.Icc 1 5 ∧ B ⊆ Finset.Icc 1 5 ∧ A.card * B.card = (A ∩ B).card * (A ∪ B).card} = 454)) := id
end

section

#dtr_static DtrB_F4001 in theorem DtrGoal : ((Set.ncard {p : (ℕ × ℕ) | p.1 > 0 ∧ p.2 > 0 ∧ p.1 ≤ 30 ∧ p.2 ≤ 30 ∧ ¬Nat.gcd (2 ^ p.1 + 1) (2 ^ p.2 - 1) = 1} = 295)) → ((Set.ncard {p : (ℕ × ℕ) | p.1 > 0 ∧ p.2 > 0 ∧ p.1 ≤ 30 ∧ p.2 ≤ 30 ∧ ¬Nat.gcd (2 ^ p.1 + 1) (2 ^ p.2 - 1) = 1} = 295)) := id
end

section
open Complex Filter Function Metric Finset
open scoped BigOperators Topology
#dtr_static DtrB_F4030 in theorem DtrGoal : (∀ (x y z : ℂ) (h₀ : x * y = -80 - 320 * .I) (h₁ : y * z = 60) (h₂ : z * x = -96 + 24 * .I) (a b : ℝ) (ha : x + y + z = a + b * .I), (a ^ 2 + b ^ 2 = 74)) → (∀ (x y z : ℂ) (h₀ : x * y = -80 - 320 * .I) (h₁ : y * z = 60) (h₂ : z * x = -96 + 24 * .I) (a b : ℝ) (ha : x + y + z = a + b * .I), (a ^ 2 + b ^ 2 = 74)) := id
end

section

#dtr_static DtrB_F4037 in theorem DtrGoal : ((Set.ncard {s : Finset ℕ | s ⊆ {1, 2, 3, 4, 5, 6, 7, 8} ∧ ¬(s ⊆ {1, 2, 3, 4, 5}) ∧ ¬(s ⊆ {4, 5, 6, 7, 8})} = 196)) → ((Set.ncard {s : Finset ℕ | s ⊆ {1, 2, 3, 4, 5, 6, 7, 8} ∧ ¬(s ⊆ {1, 2, 3, 4, 5}) ∧ ¬(s ⊆ {4, 5, 6, 7, 8})} = 196)) := id
end

section

#dtr_static DtrB_F4081 in theorem DtrGoal : (∀ (f : ℤ → ℕ+) (h₀ : ∀ m n, m ≤ n → f m ≤ f n) (h₁ : ∀ m n, IsCoprime m n → f (m * n) = f m * f n), (f 8 * f 13 ≥ (f 10)^2)) → (∀ (f : ℤ → ℕ+) (h₀ : ∀ m n, m ≤ n → f m ≤ f n) (h₁ : ∀ m n, IsCoprime m n → f (m * n) = f m * f n), (f 8 * f 13 ≥ (f 10)^2)) := id
end

section

#dtr_static DtrB_F4084 in theorem DtrGoal : (∀ {n : ℕ} (hn : ∃ k, n^2 = (k+1)^3 - k^3), (∃ t, n = t^2 + (t+1)^2)) → (∀ {n : ℕ} (hn : ∃ k, n^2 = (k+1)^3 - k^3), (∃ t, n = t^2 + (t+1)^2)) := id
end

section

#dtr_static DtrB_F4093 in theorem DtrGoal : (∀ (a b c : ℝ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c), (2 * a^2 / (b + c) + 2 * b^2 / (c + a) + 2 * c^2 / (a + b) ≥ a + b + c)) → (∀ (a b c : ℝ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c), (2 * a^2 / (b + c) + 2 * b^2 / (c + a) + 2 * c^2 / (a + b) ≥ a + b + c)) := id
end

section

#dtr_static DtrB_F4097 in theorem DtrGoal : (∀ (a b : ℕ → ℕ) (h₀ : a 0 = 1) (h₁ : b 0 = 4) (h₂ : ∀ n, a (n + 1) = (a n)^2001 + b n) (h₃ : ∀ n, b (n + 1) = (b n)^2001 + a n), (¬∃ n, 2003 ∣ a n ∨ 2003 ∣ b n)) → (∀ (a b : ℕ → ℕ) (h₀ : a 0 = 1) (h₁ : b 0 = 4) (h₂ : ∀ n, a (n + 1) = (a n)^2001 + b n) (h₃ : ∀ n, b (n + 1) = (b n)^2001 + a n), (¬∃ n, 2003 ∣ a n ∨ 2003 ∣ b n)) := id
end

section

#dtr_static DtrB_F4133 in theorem DtrGoal : (∀ {f : ℕ+ → ℕ+} (hf1 : ∀ x y, x < y → f x < f y) (hf2 : ∀ x y, f (y * f x) = x ^ 2 * f (x * y)), (∀ x, f x = x ^ 2)) → (∀ {f : ℕ+ → ℕ+} (hf1 : ∀ x y, x < y → f x < f y) (hf2 : ∀ x y, f (y * f x) = x ^ 2 * f (x * y)), (∀ x, f x = x ^ 2)) := id
end

section

#dtr_static DtrB_F4155 in theorem DtrGoal : (∀ {a : ℝ} (ha : ∃ n : ℕ, n > 1 ∧ a = 1 / n), (a^2 < a ∧ a < 1 / a)) → (∀ {a : ℝ} (ha : ∃ n : ℕ, n > 1 ∧ a = 1 / n), (a^2 < a ∧ a < 1 / a)) := id
end

section
open Real Complex Polynomial
#dtr_static DtrB_F4179 in theorem DtrGoal : (((exp (I * 2 * π / 3))^6 + (exp (I * 4 * π / 3))^6 = 2)) → (((exp (I * 2 * π / 3))^6 + (exp (I * 4 * π / 3))^6 = 2)) := id
end

section

#dtr_static DtrB_F4221 in theorem DtrGoal : ((¬∃ a b : ℤ, ∃ x y : ℤ, (a ^ 5 * b + 3 = x ^ 3) ∧ (a * b ^ 5 + 3 = y ^ 3))) → ((¬∃ a b : ℤ, ∃ x y : ℤ, (a ^ 5 * b + 3 = x ^ 3) ∧ (a * b ^ 5 + 3 = y ^ 3))) := id
end

section
open Finset
#dtr_static DtrB_F4241 in theorem DtrGoal : (∀ (r : ℕ) (hr : 2 ≤ r) (m n : Fin r → ℤ) (h : ∀ i j, i < j → |m i * n j - m j * n i| = 1), (r ≤ 3)) → (∀ (r : ℕ) (hr : 2 ≤ r) (m n : Fin r → ℤ) (h : ∀ i j, i < j → |m i * n j - m j * n i| = 1), (r ≤ 3)) := id
end

section

#dtr_static DtrB_F4249 in theorem DtrGoal : (∀ (a b c p : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : Nat.Prime p), (73 * p^2 + 6 = 9 * a^2 + 17 * b^2 + 17 * c^2 ↔ (a = 1 ∧ b = 1 ∧ c = 4 ∧ p = 2) ∨ (a = 1 ∧ b = 4 ∧ c = 1 ∧ p = 2))) → (∀ (a b c p : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : Nat.Prime p), (73 * p^2 + 6 = 9 * a^2 + 17 * b^2 + 17 * c^2 ↔ (a = 1 ∧ b = 1 ∧ c = 4 ∧ p = 2) ∨ (a = 1 ∧ b = 4 ∧ c = 1 ∧ p = 2))) := id
end

section

#dtr_static DtrB_F4251 in theorem DtrGoal : (∀ (p t s : ℝ) (h₀ : p + t + s = 1) (h₁ : p = 25 / 100) (h₂ : t / s = 2 / 3), (p / s = 5 / 9)) → (∀ (p t s : ℝ) (h₀ : p + t + s = 1) (h₁ : p = 25 / 100) (h₂ : t / s = 2 / 3), (p / s = 5 / 9)) := id
end

section
open Real
#dtr_static DtrB_F4285 in theorem DtrGoal : (∀ (a b : ℝ) (h₀ : a^3 + b^3 - 6 * a * b = -11), (-7 / 3 < a + b ∧ a + b < -2)) → (∀ (a b : ℝ) (h₀ : a^3 + b^3 - 6 * a * b = -11), (-7 / 3 < a + b ∧ a + b < -2)) := id
end

section
open Real
#dtr_static DtrB_F4332 in theorem DtrGoal : (∀ (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) (h₁ : a * b * c = 1), (a^(b + c) * b^(c + a) * c^(a + b) ≤ 1)) → (∀ (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) (h₁ : a * b * c = 1), (a^(b + c) * b^(c + a) * c^(a + b) ≤ 1)) := id
end

section

#dtr_static DtrB_F4335 in theorem DtrGoal : ((Set.Infinite {(x, y, z) : ℤ × ℤ × ℤ | x ^ 2 + y ^ 2 + z ^ 2 = (x - y) * (y - z) * (z - x)})) → ((Set.Infinite {(x, y, z) : ℤ × ℤ × ℤ | x ^ 2 + y ^ 2 + z ^ 2 = (x - y) * (y - z) * (z - x)})) := id
end

section
open Complex Polynomial
#dtr_static DtrB_F4338 in theorem DtrGoal : (∀ {a b c : ℝ} (ha : 0 ≤ c) (hc : c ≤ b) (hb : b ≤ a) (h : 1 ≥ a) (l : ℂ) (hl : l^3 + a * l^2 + b * l + c = 0), (‖l‖ ≤ 1)) → (∀ {a b c : ℝ} (ha : 0 ≤ c) (hc : c ≤ b) (hb : b ≤ a) (h : 1 ≥ a) (l : ℂ) (hl : l^3 + a * l^2 + b * l + c = 0), (‖l‖ ≤ 1)) := id
end

section
open Real
#dtr_static DtrB_F4354 in theorem DtrGoal : ((Set.ncard {p : ℕ | 0 < p ∧ -1 < sqrt p - sqrt 100 ∧ sqrt p - sqrt 100 < 1} = 39)) → ((Set.ncard {p : ℕ | 0 < p ∧ -1 < sqrt p - sqrt 100 ∧ sqrt p - sqrt 100 < 1} = 39)) := id
end

section

#dtr_static DtrB_F4406 in theorem DtrGoal : (∀ (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (h1 : a < 1) (h2 : b < 1) (h3 : c < 1) (h4 : d < 1), (1 + a * b + b * c + c * d + d * a + a * c + b * d > a + b + c + d)) → (∀ (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (h1 : a < 1) (h2 : b < 1) (h3 : c < 1) (h4 : d < 1), (1 + a * b + b * c + c * d + d * a + a * c + b * d > a + b + c + d)) := id
end

section

#dtr_static DtrB_F4415 in theorem DtrGoal : (∀ (a b c d : ℝ) (h₀ : a + b + c + d = 20) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 150), (a = 5 ∧ b = 5 ∧ c = 5 ∧ d = 5)) → (∀ (a b c d : ℝ) (h₀ : a + b + c + d = 20) (h₁ : a * b + a * c + a * d + b * c + b * d + c * d = 150), (a = 5 ∧ b = 5 ∧ c = 5 ∧ d = 5)) := id
end

section
open Real
#dtr_static DtrB_F4442 in theorem DtrGoal : (∀ (a : ℝ) (ha : a > 0) (h : a^3 = 6 * (a + 1)), (¬ ∃ x : ℝ, x^2 + a * x + a^2 - 6 = 0)) → (∀ (a : ℝ) (ha : a > 0) (h : a^3 = 6 * (a + 1)), (¬ ∃ x : ℝ, x^2 + a * x + a^2 - 6 = 0)) := id
end

section

#dtr_static DtrB_F4457 in theorem DtrGoal : (∀ (x y : ℤ), (8*x^3+8*x^2*y+8*x*y^2+8*y^3=15*(x^2+y^2+x*y+1) ↔ (x=1 ∧ y=2) ∨ (x=2 ∧ y=1))) → (∀ (x y : ℤ), (8*x^3+8*x^2*y+8*x*y^2+8*y^3=15*(x^2+y^2+x*y+1) ↔ (x=1 ∧ y=2) ∨ (x=2 ∧ y=1))) := id
end

section
open scoped BigOperators
#dtr_static DtrB_F4458 in theorem DtrGoal : ((∃ (a b : ℕ → ℕ), StrictMono a ∧ StrictMono b ∧ ∀ n, a n * (a n + 1) ∣ b n ^ 2 + 1)) → ((∃ (a b : ℕ → ℕ), StrictMono a ∧ StrictMono b ∧ ∀ n, a n * (a n + 1) ∣ b n ^ 2 + 1)) := id
end

section

#dtr_static DtrB_F4462 in theorem DtrGoal : (∀ (x y : ℤ) (h : ∃ c, ∀ i ∈ Finset.Icc 1 3, (i = 1 → (2 + x = c)) ∧ (i = 2 → (x + y = c)) ∧ (i = 3 → (y + 5 = c))), (x - y = 3)) → (∀ (x y : ℤ) (h : ∃ c, ∀ i ∈ Finset.Icc 1 3, (i = 1 → (2 + x = c)) ∧ (i = 2 → (x + y = c)) ∧ (i = 3 → (y + 5 = c))), (x - y = 3)) := id
end

section

#dtr_static DtrB_F4466 in theorem DtrGoal : (∀ (a b c d e : ℝ) (h₀ : a + b + c + d + e = 0) (A B : ℝ) (h₁ : A = a * b + b * c + c * d + d * e + e * a) (h₂ : B = a * c + c * e + e * b + b * d + d * a), (2005 * A + B ≤ 0 ∨ A + 2005 * B ≤ 0)) → (∀ (a b c d e : ℝ) (h₀ : a + b + c + d + e = 0) (A B : ℝ) (h₁ : A = a * b + b * c + c * d + d * e + e * a) (h₂ : B = a * c + c * e + e * b + b * d + d * a), (2005 * A + B ≤ 0 ∨ A + 2005 * B ≤ 0)) := id
end

section

#dtr_static DtrB_F4468 in theorem DtrGoal : ((Set.ncard {n : ℕ | 0 < n ∧ 7 ∣ n ∧ 17 < Real.sqrt n ∧ Real.sqrt n < 18} = 5)) → ((Set.ncard {n : ℕ | 0 < n ∧ 7 ∣ n ∧ 17 < Real.sqrt n ∧ Real.sqrt n < 18} = 5)) := id
end

section

#dtr_static DtrB_F4471 in theorem DtrGoal : ((IsLeast {n | 0 < n ∧ ∃ k, n = k^2 ∧ 2023 ∣ n} (7 * 2023))) → ((IsLeast {n | 0 < n ∧ ∃ k, n = k^2 ∧ 2023 ∣ n} (7 * 2023))) := id
end

section

#dtr_static DtrB_F4475 in theorem DtrGoal : (∀ (a b c : ℝ) (h₀ : 1 ≤ a) (h₁ : 1 ≤ b) (h₂ : 1 ≤ c), ((1 + a * b * c) * (1 / a + 1 / b + 1 / c) ≥ 3 + a + b + c)) → (∀ (a b c : ℝ) (h₀ : 1 ≤ a) (h₁ : 1 ≤ b) (h₂ : 1 ≤ c), ((1 + a * b * c) * (1 / a + 1 / b + 1 / c) ≥ 3 + a + b + c)) := id
end

section

#dtr_static DtrB_F4520 in theorem DtrGoal : (∀ (n : ℕ) (f : ℕ → ℝ) (h₀ : 0 < n) (h₁ : ∑ k ∈ Finset.Icc 1 (n - 1), min (f k) (f (k + 1)) = min (f 1) (f n)), (∑ k ∈ Finset.Icc 2 (n - 1), f k ≥ 0)) → (∀ (n : ℕ) (f : ℕ → ℝ) (h₀ : 0 < n) (h₁ : ∑ k ∈ Finset.Icc 1 (n - 1), min (f k) (f (k + 1)) = min (f 1) (f n)), (∑ k ∈ Finset.Icc 2 (n - 1), f k ≥ 0)) := id
end

section

#dtr_static DtrB_F4528 in theorem DtrGoal : (∀ (a b : ℤ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 2 * a + 1 ∣ 3 * b - 1) (h₃ : 2 * b + 1 ∣ 3 * a - 1), ((a = 2 ∧ b = 2) ∨ (a = 12 ∧ b = 17) ∨ (a = 17 ∧ b = 12))) → (∀ (a b : ℤ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 2 * a + 1 ∣ 3 * b - 1) (h₃ : 2 * b + 1 ∣ 3 * a - 1), ((a = 2 ∧ b = 2) ∨ (a = 12 ∧ b = 17) ∨ (a = 17 ∧ b = 12))) := id
end

section
open Real
#dtr_static DtrB_F4532 in theorem DtrGoal : (∀ (a b : ℝ) (h₀ : 0 < a) (h₁ : 0 < b), (sqrt ((a^2 + a * b + b^2) / 3) + sqrt (a * b) ≤ a + b)) → (∀ (a b : ℝ) (h₀ : 0 < a) (h₁ : 0 < b), (sqrt ((a^2 + a * b + b^2) / 3) + sqrt (a * b) ≤ a + b)) := id
end

section
open Real
#dtr_static DtrB_F4544 in theorem DtrGoal : (∀ (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) (h₁ : a + b + c = 3), (3 ≤ (2 - a^3)/a + (2 - b^3)/b + (2 - c^3)/c)) → (∀ (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) (h₁ : a + b + c = 3), (3 ≤ (2 - a^3)/a + (2 - b^3)/b + (2 - c^3)/c)) := id
end

section

#dtr_static DtrB_F4569 in theorem DtrGoal : (∀ (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d), (4 ≤ (a + c) / (a + b) + (b + d) / (b + c) + (c + a) / (c + d) + (d + b) / (d + a))) → (∀ (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d), (4 ≤ (a + c) / (a + b) + (b + d) / (b + c) + (c + a) / (c + d) + (d + b) / (d + a))) := id
end

section

#dtr_static DtrB_F4571 in theorem DtrGoal : (∀ (x y z : ℝ), (Real.sqrt (x^2 + x * y + y^2) + Real.sqrt (x^2 + x * z + z^2) ≥ Real.sqrt (y^2 + y * z + z^2))) → (∀ (x y z : ℝ), (Real.sqrt (x^2 + x * y + y^2) + Real.sqrt (x^2 + x * z + z^2) ≥ Real.sqrt (y^2 + y * z + z^2))) := id
end

section

#dtr_static DtrB_F4576 in theorem DtrGoal : (∀ (n : ℕ) (a : ℕ → ℝ) (h₀ : a 0 = 0) (h₁ : a (n + 1) = 0) (h₂ : ∀ k ∈ Finset.Icc 1 n, |a (k - 1) - 2 * a k + a (k + 1)| ≤ 1), (∀ k ∈ Finset.Icc 0 (n + 1), |a k| ≤ (k * (n + 1 - k)) / 2)) → (∀ (n : ℕ) (a : ℕ → ℝ) (h₀ : a 0 = 0) (h₁ : a (n + 1) = 0) (h₂ : ∀ k ∈ Finset.Icc 1 n, |a (k - 1) - 2 * a k + a (k + 1)| ≤ 1), (∀ k ∈ Finset.Icc 0 (n + 1), |a k| ≤ (k * (n + 1 - k)) / 2)) := id
end

section

#dtr_static DtrB_F4578 in theorem DtrGoal : (∀ (a b c : ℕ) (hrel : Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime a c) (hodd : Odd a ∧ Odd c) (hsquare : a^2 + b^2 = c^2), (IsSquare (b + c))) → (∀ (a b c : ℕ) (hrel : Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime a c) (hodd : Odd a ∧ Odd c) (hsquare : a^2 + b^2 = c^2), (IsSquare (b + c))) := id
end

section

#dtr_static DtrB_F4580 in theorem DtrGoal : (∀ (k a b c : ℝ) (h₀ : 0 < c) (h₁ : c < b) (h₂ : b < a) (h₃ : a < k), (k^2 - (a + b + c)*k + (a*b + b*c + c*a) > 0)) → (∀ (k a b c : ℝ) (h₀ : 0 < c) (h₁ : c < b) (h₂ : b < a) (h₃ : a < k), (k^2 - (a + b + c)*k + (a*b + b*c + c*a) > 0)) := id
end

section

#dtr_static DtrB_F4598 in theorem DtrGoal : (∀ (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c ≥ a * b * c), (a ^ 2 + b ^ 2 + c ^ 2 ≥ a * b * c)) → (∀ (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c ≥ a * b * c), (a ^ 2 + b ^ 2 + c ^ 2 ≥ a * b * c)) := id
end

section
open Real
#dtr_static DtrB_F4620 in theorem DtrGoal : (∀ (n : ℕ) (hn : 0 < n) (x y : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i), (∑ i, 1/(x i * y i) ≥ 4 * n^2 / ∑ i, (x i + y i)^2)) → (∀ (n : ℕ) (hn : 0 < n) (x y : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i), (∑ i, 1/(x i * y i) ≥ 4 * n^2 / ∑ i, (x i + y i)^2)) := id
end

section
open Nat
#dtr_static DtrB_F4668 in theorem DtrGoal : ((Set.Infinite {(x, y) : ℕ × ℕ | x^2 - 7 * y^2 = 1})) → ((Set.Infinite {(x, y) : ℕ × ℕ | x^2 - 7 * y^2 = 1})) := id
end

section

#dtr_static DtrB_F4679 in theorem DtrGoal : (∀ (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 2) (h : ∑ i, (x i)^3 = 0), (∑ i, x i ≤ (2 / 3) * n)) → (∀ (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 2) (h : ∑ i, (x i)^3 = 0), (∑ i, x i ≤ (2 / 3) * n)) := id
end

section

#dtr_static DtrB_F4691 in theorem DtrGoal : (∀ (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c), (1 / a + 1 / b + 1 / c ≤ (a ^ 8 + b ^ 8 + c ^ 8) / (a ^ 3 * b ^ 3 * c ^ 3))) → (∀ (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c), (1 / a + 1 / b + 1 / c ≤ (a ^ 8 + b ^ 8 + c ^ 8) / (a ^ 3 * b ^ 3 * c ^ 3))) := id
end

section
open Real
#dtr_static DtrB_F4737 in theorem DtrGoal : (∀ {x y z : ℝ} (h1 : x^2 * y + y^2 * z + z^2 = 0) (h2 : z^3 + z^2 * y + z * y^3 + x^2 * y = (1 / 4) * (x^4 + y^4)), (x = 0 ∧ y = 0 ∧ z = 0)) → (∀ {x y z : ℝ} (h1 : x^2 * y + y^2 * z + z^2 = 0) (h2 : z^3 + z^2 * y + z * y^3 + x^2 * y = (1 / 4) * (x^4 + y^4)), (x = 0 ∧ y = 0 ∧ z = 0)) := id
end

section

#dtr_static DtrB_F4753 in theorem DtrGoal : (∀ (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c), (4 * (a^3 + b^3 + c^3 + 3) ≥ 3 * (a + 1) * (b + 1) * (c + 1))) → (∀ (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c), (4 * (a^3 + b^3 + c^3 + 3) ≥ 3 * (a + 1) * (b + 1) * (c + 1))) := id
end

section

#dtr_static DtrB_F4754 in theorem DtrGoal : (∀ (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x^2 + y^2 + z^2 = 1), (1 ≤ x / (1 + y * z) + y / (1 + z * x) + z / (1 + x * y))) → (∀ (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x^2 + y^2 + z^2 = 1), (1 ≤ x / (1 + y * z) + y / (1 + z * x) + z / (1 + x * y))) := id
end

section

#dtr_static DtrB_F4770 in theorem DtrGoal : (∀ (f : ℝ → ℝ) (h : ∀ x y, f (x ^ 2 * y) = f (x * y) + y * f (f x + y)), (∀ y, f y = 0)) → (∀ (f : ℝ → ℝ) (h : ∀ x y, f (x ^ 2 * y) = f (x * y) + y * f (f x + y)), (∀ y, f y = 0)) := id
end

section

#dtr_static DtrB_F4787 in theorem DtrGoal : (∀ (a b c : ℝ) (ha : a ∈ Set.Ioo (-2) 1) (hb : b ∈ Set.Ioo (-2) 1) (hc : c ∈ Set.Ioo (-2) 1), (a * b * c > a + b + c - 2)) → (∀ (a b c : ℝ) (ha : a ∈ Set.Ioo (-2) 1) (hb : b ∈ Set.Ioo (-2) 1) (hc : c ∈ Set.Ioo (-2) 1), (a * b * c > a + b + c - 2)) := id
end

section

#dtr_static DtrB_F4788 in theorem DtrGoal : (({(a, b, c, d) : ℝ × ℝ × ℝ × ℝ | a^3 + c^3 = 2 ∧ a^2 * b + c^2 * d = 0 ∧ b^3 + d^3 = 1 ∧ a * b^2 + c * d^2 = -6} = ∅)) → (({(a, b, c, d) : ℝ × ℝ × ℝ × ℝ | a^3 + c^3 = 2 ∧ a^2 * b + c^2 * d = 0 ∧ b^3 + d^3 = 1 ∧ a * b^2 + c * d^2 = -6} = ∅)) := id
end

section

#dtr_static DtrB_F4797 in theorem DtrGoal : (∀ (n : ℤ) (hn : n > 0) (a b c d : ℤ) (h1 : n ∣ a + b + c + d) (h2 : n ∣ a^2 + b^2 + c^2 + d^2), (n ∣ a^4 + b^4 + c^4 + d^4 + 4 * a * b * c * d)) → (∀ (n : ℤ) (hn : n > 0) (a b c d : ℤ) (h1 : n ∣ a + b + c + d) (h2 : n ∣ a^2 + b^2 + c^2 + d^2), (n ∣ a^4 + b^4 + c^4 + d^4 + 4 * a * b * c * d)) := id
end

section
open Finset
#dtr_static DtrB_F4807 in theorem DtrGoal : (∀ (f : ℕ → ℕ → ℝ) (h₀ : ∀ p q, f p q = if p * q = 0 then 0 else 1 + (1 / 2) * f (p + 1) (q - 1) + (1 / 2) * f (p - 1) (q + 1)), (∀ p q, f p q = p * q)) → (∀ (f : ℕ → ℕ → ℝ) (h₀ : ∀ p q, f p q = if p * q = 0 then 0 else 1 + (1 / 2) * f (p + 1) (q - 1) + (1 / 2) * f (p - 1) (q + 1)), (∀ p q, f p q = p * q)) := id
end

section

#dtr_static DtrB_F4811 in theorem DtrGoal : (∀ (a b c d : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (h : (a + b) ^ 2 + 3 * a + 2 * b = (c + d) ^ 2 + 3 * c + 2 * d), (a = c ∧ b = d)) → (∀ (a b c d : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (h : (a + b) ^ 2 + 3 * a + 2 * b = (c + d) ^ 2 + 3 * c + 2 * d), (a = c ∧ b = d)) := id
end

section
open Nat
#dtr_static DtrB_F4865 in theorem DtrGoal : ((IsGreatest {x | x^2 ∣ 24 * 35 * 46 * 57} 12)) → ((IsGreatest {x | x^2 ∣ 24 * 35 * 46 * 57} 12)) := id
end

section
open Finset
#dtr_static DtrB_F4884 in theorem DtrGoal : (((Nat.card {r : Fin 4 → Fin 6 | ∃ i, {j | r j = i}.ncard ≥ 3}) / (6^4 : ℚ) = 7 / 72)) → (((Nat.card {r : Fin 4 → Fin 6 | ∃ i, {j | r j = i}.ncard ≥ 3}) / (6^4 : ℚ) = 7 / 72)) := id
end

section

#dtr_static DtrB_F4887 in theorem DtrGoal : (({(x, y, z) : ℝ × ℝ × ℝ | 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 27 ∧ x^2 + y^2 + z^2 - x * y - y * z - z * x = 0} = {(9, 9, 9)})) → (({(x, y, z) : ℝ × ℝ × ℝ | 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 27 ∧ x^2 + y^2 + z^2 - x * y - y * z - z * x = 0} = {(9, 9, 9)})) := id
end

section

#dtr_static DtrB_F4906 in theorem DtrGoal : (∀ {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hle : a ≥ b ∧ b ≥ c) (h : a^3 + b^3 + c^3 = (a * b * c)^2), ((a, b, c) = (3, 2, 1))) → (∀ {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hle : a ≥ b ∧ b ≥ c) (h : a^3 + b^3 + c^3 = (a * b * c)^2), ((a, b, c) = (3, 2, 1))) := id
end

section

#dtr_static DtrB_F4969 in theorem DtrGoal : (({(a, b) : ℝ × ℝ | ∃ d, [10, a, b, a * b] = [10, 10 + d, 10 + 2 * d, 10 + 3 * d]} = {(4, -2), (5 / 2, -5)})) → (({(a, b) : ℝ × ℝ | ∃ d, [10, a, b, a * b] = [10, 10 + d, 10 + 2 * d, 10 + 3 * d]} = {(4, -2), (5 / 2, -5)})) := id
end

section
open Topology Filter Real Complex TopologicalSpace Finset
open scoped BigOperators
#dtr_static DtrB_F4983 in theorem DtrGoal : (∀ (f : ℝ → ℝ), (∃ x y, f (x - f y) > y * f x + x)) → (∀ (f : ℝ → ℝ), (∃ x y, f (x - f y) > y * f x + x)) := id
end

section

#dtr_static DtrB_F4988 in theorem DtrGoal : (∀ (x : ℝ) (hx : (2 : ℝ)^x = 3), ((4 : ℝ)^(3 * x + 2) = 11664)) → (∀ (x : ℝ) (hx : (2 : ℝ)^x = 3), ((4 : ℝ)^(3 * x + 2) = 11664)) := id
end

section
open Real
#dtr_static DtrB_F5001 in theorem DtrGoal : (∀ (y : ℝ) (hy : 1 < y), (∫ x in (1)..y, x * log x = (1 : ℝ) / 4 ↔ y = sqrt (exp 1))) → (∀ (y : ℝ) (hy : 1 < y), (∫ x in (1)..y, x * log x = (1 : ℝ) / 4 ↔ y = sqrt (exp 1))) := id
end

section

#dtr_static DtrB_F5073 in theorem DtrGoal : (∀ (x y z : ℝ) (hxpos : 0 < x) (hypos : 0 < y) (hzpos : 0 < z) (hxyz : x * y * z = 8), ((x - 2) / (x + 1) + (y - 2) / (y + 1) + (z - 2) / (z + 1) ≤ 0)) → (∀ (x y z : ℝ) (hxpos : 0 < x) (hypos : 0 < y) (hzpos : 0 < z) (hxyz : x * y * z = 8), ((x - 2) / (x + 1) + (y - 2) / (y + 1) + (z - 2) / (z + 1) ≤ 0)) := id
end

section
open Finset Real
#dtr_static DtrB_F5107 in theorem DtrGoal : (∀ (n : ℕ) (a : ℕ → ℝ) (u v : ℕ → ℝ) (h₀ : n > 0) (h₁ : u 0 = 1 ∧ u 1 = 1) (h₂ : ∀ k ∈ Icc 1 (n - 1), u (k + 1) = u k + a k * u (k - 1)) (h₃ : v 0 = 1 ∧ v 1 = 1) (h₄ : ∀ k ∈ Icc 1 (n - 1), v (k + 1) = v k + a (n - k) * v (k - 1)), (u n = v n)) → (∀ (n : ℕ) (a : ℕ → ℝ) (u v : ℕ → ℝ) (h₀ : n > 0) (h₁ : u 0 = 1 ∧ u 1 = 1) (h₂ : ∀ k ∈ Icc 1 (n - 1), u (k + 1) = u k + a k * u (k - 1)) (h₃ : v 0 = 1 ∧ v 1 = 1) (h₄ : ∀ k ∈ Icc 1 (n - 1), v (k + 1) = v k + a (n - k) * v (k - 1)), (u n = v n)) := id
end

section
open Nat
#dtr_static DtrB_F5121 in theorem DtrGoal : ((Set.Infinite {(m, n) : ℕ × ℕ | m ≠ n ∧ ∃ k, k^2 = m ! * n !})) → ((Set.Infinite {(m, n) : ℕ × ℕ | m ≠ n ∧ ∃ k, k^2 = m ! * n !})) := id
end

section

#dtr_static DtrB_F5141 in theorem DtrGoal : (∀ (a b : ℤ), (2 ∣ a * b * (a - b))) → (∀ (a b : ℤ), (2 ∣ a * b * (a - b))) := id
end

section
open Finset
#dtr_static DtrB_F5145 in theorem DtrGoal : (∀ (x : ℕ) (hx : x > 0) (m n : ℕ) (hm : m > 0) (hn : n > 0), (∑ i ∈ Icc 1 n, min (Nat.floor (x / i)) m = ∑ i ∈ Icc 1 m, min (Nat.floor (x / i)) n)) → (∀ (x : ℕ) (hx : x > 0) (m n : ℕ) (hm : m > 0) (hn : n > 0), (∑ i ∈ Icc 1 n, min (Nat.floor (x / i)) m = ∑ i ∈ Icc 1 m, min (Nat.floor (x / i)) n)) := id
end

section

#dtr_static DtrB_F5159 in theorem DtrGoal : (∀ (x y : ℝ) (hx : x > 0) (hy : y > 0) (h1 : x^2 + y^2 = 1) (h2 : x^4 + y^4 = 17 / 18), (x * y = 1 / 6)) → (∀ (x y : ℝ) (hx : x > 0) (hy : y > 0) (h1 : x^2 + y^2 = 1) (h2 : x^4 + y^4 = 17 / 18), (x * y = 1 / 6)) := id
end

section
open Real Set
open scoped BigOperators
#dtr_static DtrB_F5185 in theorem DtrGoal : (∀ (p : ℝ), ({x | x^2 + (p + 2)*x + 1 = 0} ∩ {x | x > 0} = ∅ ↔ p > -4)) → (∀ (p : ℝ), ({x | x^2 + (p + 2)*x + 1 = 0} ∩ {x | x > 0} = ∅ ↔ p > -4)) := id
end

section

#dtr_static DtrB_F5194 in theorem DtrGoal : (∀ (x y z : ℤ), (x + y + z = 3 ∧ x^3 + y^3 + z^3 = 3 ↔ (x = 1 ∧ y = 1 ∧ z = 1) ∨ (x = -5 ∧ y = 4 ∧ z = 4) ∨ (x = 4 ∧ y = -5 ∧ z = 4) ∨ (x = 4 ∧ y = 4 ∧ z = -5))) → (∀ (x y z : ℤ), (x + y + z = 3 ∧ x^3 + y^3 + z^3 = 3 ↔ (x = 1 ∧ y = 1 ∧ z = 1) ∨ (x = -5 ∧ y = 4 ∧ z = 4) ∨ (x = 4 ∧ y = -5 ∧ z = 4) ∨ (x = 4 ∧ y = 4 ∧ z = -5))) := id
end

section

#dtr_static DtrB_F5214 in theorem DtrGoal : (∀ (x : ℝ) (y : ℝ) (h₀ : y = x ^ 2 / 10 - x / 10 + 9 / 5) (h₁ : y ≤ abs x), (x ∈ Set.Icc (-6) (-3) ∪ Set.Icc 2 9)) → (∀ (x : ℝ) (y : ℝ) (h₀ : y = x ^ 2 / 10 - x / 10 + 9 / 5) (h₁ : y ≤ abs x), (x ∈ Set.Icc (-6) (-3) ∪ Set.Icc 2 9)) := id
end

section
open Real
open scoped BigOperators
#dtr_static DtrB_F5222 in theorem DtrGoal : ((Set.ncard {s : ℕ × ℕ × ℕ × ℕ | ∃ a q : ℕ, a > 0 ∧ q > 0 ∧ q ≥ 2 ∧ a * q ^ 3 ≤ 500 ∧ s = (a, a*q, a*q^2, a*q^3)} = 94)) → ((Set.ncard {s : ℕ × ℕ × ℕ × ℕ | ∃ a q : ℕ, a > 0 ∧ q > 0 ∧ q ≥ 2 ∧ a * q ^ 3 ≤ 500 ∧ s = (a, a*q, a*q^2, a*q^3)} = 94)) := id
end

section
open Real Set
open scoped BigOperators
#dtr_static DtrB_F5226 in theorem DtrGoal : (∀ (k : ℝ), ({x : ℝ | k * x ^ 2 - 2 * abs (x - 1) + 6 * k < 0} = ∅ ↔ k ≥ (1 + sqrt 7) / 6)) → (∀ (k : ℝ), ({x : ℝ | k * x ^ 2 - 2 * abs (x - 1) + 6 * k < 0} = ∅ ↔ k ≥ (1 + sqrt 7) / 6)) := id
end

section

#dtr_static DtrB_F5230 in theorem DtrGoal : ((¬∃ x y z : ℤ, x ^ 4 + y ^ 4 + z ^ 4 = 2 * x ^ 2 * y ^ 2 + 2 * y ^ 2 * z ^ 2 + 2 * z ^ 2 * x ^ 2 + 24)) → ((¬∃ x y z : ℤ, x ^ 4 + y ^ 4 + z ^ 4 = 2 * x ^ 2 * y ^ 2 + 2 * y ^ 2 * z ^ 2 + 2 * z ^ 2 * x ^ 2 + 24)) := id
end

section
open Real
#dtr_static DtrB_F5233 in theorem DtrGoal : (∀ {a : ℕ → ℝ} (ha0 : a 0 = 1) (ha1 : a 1 = 3) (han : ∀ n, a (n + 2) = 2 * a (n + 1) + 2 * a n), (∀ n, a n = (1 / (4 * sqrt 3)) * ((1 + sqrt 3) ^ (n + 2) - (1 - sqrt 3) ^ (n + 2)))) → (∀ {a : ℕ → ℝ} (ha0 : a 0 = 1) (ha1 : a 1 = 3) (han : ∀ n, a (n + 2) = 2 * a (n + 1) + 2 * a n), (∀ n, a n = (1 / (4 * sqrt 3)) * ((1 + sqrt 3) ^ (n + 2) - (1 - sqrt 3) ^ (n + 2)))) := id
end

section

#dtr_static DtrB_F5242 in theorem DtrGoal : (∀ (a : ℕ → ℝ) (h₀ : a 1 = 1) (h₁ : ∀ n, a (n + 1) * a n = 4 * (a (n + 1) - 1)), (∀ n, ∏ i ∈ Finset.Icc 1 n, a i = 2 ^ n / (n + 1))) → (∀ (a : ℕ → ℝ) (h₀ : a 1 = 1) (h₁ : ∀ n, a (n + 1) * a n = 4 * (a (n + 1) - 1)), (∀ n, ∏ i ∈ Finset.Icc 1 n, a i = 2 ^ n / (n + 1))) := id
end

section
open Finset Real
#dtr_static DtrB_F5248 in theorem DtrGoal : (∀ {a : ℕ → ℝ} (ha1 : a 1 = 1 / 2) (han : ∀ n ≥ 1, ∑ i ∈ Icc 1 n, a i = n ^ 2 * a n), (∀ n ≥ 1, a n = 1 / (n * (n + 1)))) → (∀ {a : ℕ → ℝ} (ha1 : a 1 = 1 / 2) (han : ∀ n ≥ 1, ∑ i ∈ Icc 1 n, a i = n ^ 2 * a n), (∀ n ≥ 1, a n = 1 / (n * (n + 1)))) := id
end

section

#dtr_static DtrB_F5262 in theorem DtrGoal : ((IsLeast {n | ∃ a b c : ℕ, n = a + b + c ∧ a + b ≥ 14 ∧ b + c ≥ 14 ∧ c + a ≥ 14} 21)) → ((IsLeast {n | ∃ a b c : ℕ, n = a + b + c ∧ a + b ≥ 14 ∧ b + c ≥ 14 ∧ c + a ≥ 14} 21)) := id
end

section
open Real
open scoped BigOperators
#dtr_static DtrB_F5282 in theorem DtrGoal : (∀ {t : ℝ} (ht : t^2 - 3 * t + 1 = 0), ((∀ a : ℚ, ∃ b c : ℚ, (t + a) * (b * t + c) = 1) ∧ (1 / (t^2 + 2)) = (-3 / 19) * t + (10 / 19))) → (∀ {t : ℝ} (ht : t^2 - 3 * t + 1 = 0), ((∀ a : ℚ, ∃ b c : ℚ, (t + a) * (b * t + c) = 1) ∧ (1 / (t^2 + 2)) = (-3 / 19) * t + (10 / 19))) := id
end

section

#dtr_static DtrB_F5285 in theorem DtrGoal : ((IsLeast {z : ℤ | ∃ x y : ℕ, z = 7 * x + 5 * y ∧ 5 ∣ x + 2 * y ∧ 3 ∣ x + y ∧ 99 ≤ 2 * x + y} 366)) → ((IsLeast {z : ℤ | ∃ x y : ℕ, z = 7 * x + 5 * y ∧ 5 ∣ x + 2 * y ∧ 3 ∣ x + y ∧ 99 ≤ 2 * x + y} 366)) := id
end

section
open Real Set
open scoped BigOperators
#dtr_static DtrB_F5298 in theorem DtrGoal : (∀ (a b : ℝ) (f : ℝ → ℝ) (hf : f = λ x => x^2 + a * x + 2 * b - 2) (hroots : ∃ x y, x ≠ y ∧ f x = 0 ∧ f y = 0 ∧ x ∈ Ioo 0 1 ∧ y ∈ Ioo 1 2), (1 / 2 < (b - 4) / (a - 1) ∧ (b - 4) / (a - 1) < 3 / 2)) → (∀ (a b : ℝ) (f : ℝ → ℝ) (hf : f = λ x => x^2 + a * x + 2 * b - 2) (hroots : ∃ x y, x ≠ y ∧ f x = 0 ∧ f y = 0 ∧ x ∈ Ioo 0 1 ∧ y ∈ Ioo 1 2), (1 / 2 < (b - 4) / (a - 1) ∧ (b - 4) / (a - 1) < 3 / 2)) := id
end

section
open Real Set
open scoped BigOperators
#dtr_static DtrB_F5332 in theorem DtrGoal : (∀ (a : ℝ), ((∃ x1 x2 : ℝ, x1 ≠ x2 ∧ 3*x1^2-5*x1+a=0 ∧ 3*x2^2-5*x2+a=0 ∧ -2 < x1 ∧ x1 < 0 ∧ 1 < x2 ∧ x2 < 3) ↔ -12 < a ∧ a < 0)) → (∀ (a : ℝ), ((∃ x1 x2 : ℝ, x1 ≠ x2 ∧ 3*x1^2-5*x1+a=0 ∧ 3*x2^2-5*x2+a=0 ∧ -2 < x1 ∧ x1 < 0 ∧ 1 < x2 ∧ x2 < 3) ↔ -12 < a ∧ a < 0)) := id
end

section

#dtr_static DtrB_F5334 in theorem DtrGoal : (∀ (u v x y : ℕ) (h₁ : 1 ≤ u ∧ u ≤ 9) (h₂ : 1 ≤ v ∧ v ≤ 9) (h₃ : 1 ≤ x ∧ x ≤ 9) (h₄ : 1 ≤ y ∧ y ≤ 9) (h₅ : u * v - x * y = 39) (h₆ : u * y - x * v = 66), (u = 8 ∧ v = 6 ∧ x = 1 ∧ y = 9)) → (∀ (u v x y : ℕ) (h₁ : 1 ≤ u ∧ u ≤ 9) (h₂ : 1 ≤ v ∧ v ≤ 9) (h₃ : 1 ≤ x ∧ x ≤ 9) (h₄ : 1 ≤ y ∧ y ≤ 9) (h₅ : u * v - x * y = 39) (h₆ : u * y - x * v = 66), (u = 8 ∧ v = 6 ∧ x = 1 ∧ y = 9)) := id
end

section
open Real Set
open scoped Real
#dtr_static DtrB_F5337 in theorem DtrGoal : (∀ {x y : ℝ} (hx : x ∈ Icc (-π/4) (π/4)) (hy : y ∈ Icc (-π/4) (π/4)) (a : ℝ) (h1 : x^3 + sin x - 2*a = 0) (h2 : 4*y^3 + (1/2)*sin (2*y) + a = 0), (cos (x + 2*y) = 1)) → (∀ {x y : ℝ} (hx : x ∈ Icc (-π/4) (π/4)) (hy : y ∈ Icc (-π/4) (π/4)) (a : ℝ) (h1 : x^3 + sin x - 2*a = 0) (h2 : 4*y^3 + (1/2)*sin (2*y) + a = 0), (cos (x + 2*y) = 1)) := id
end

section

#dtr_static DtrB_F5339 in theorem DtrGoal : ((∀ f : ℚ → ℚ, f 1 = 2 ∧ (∀ x y, f (x * y) = f x * f y - f (x + y) + 1) ↔ ∀ x, f x = x + 1)) → ((∀ f : ℚ → ℚ, f 1 = 2 ∧ (∀ x y, f (x * y) = f x * f y - f (x + y) + 1) ↔ ∀ x, f x = x + 1)) := id
end

section
open Real Set
open scoped BigOperators
#dtr_static DtrB_F5343 in theorem DtrGoal : (∀ (a : ℝ) (f : ℝ → ℝ) (hf : ∀ x, f x = x ^ 2 + a * x + 3 - a) (h : ∀ x ∈ Icc (-2) 2, f x ≥ 0), (a ∈ Icc (-7) 2)) → (∀ (a : ℝ) (f : ℝ → ℝ) (hf : ∀ x, f x = x ^ 2 + a * x + 3 - a) (h : ∀ x ∈ Icc (-2) 2, f x ≥ 0), (a ∈ Icc (-7) 2)) := id
end

section

#dtr_static DtrB_F5350 in theorem DtrGoal : (∀ (f g : ℝ → ℝ) (hf : ∃ x, f x ≠ 0) (hg : ∃ x, g x ≠ 0) (hfg : ∀ x y, f (x + y) = f x * g y + g x * f y ∧ g (x + y) = g x * g y - f x * f y), (f 0 = 0 ∧ g 0 = 1)) → (∀ (f g : ℝ → ℝ) (hf : ∃ x, f x ≠ 0) (hg : ∃ x, g x ≠ 0) (hfg : ∀ x y, f (x + y) = f x * g y + g x * f y ∧ g (x + y) = g x * g y - f x * f y), (f 0 = 0 ∧ g 0 = 1)) := id
end

section

#dtr_static DtrB_F5356 in theorem DtrGoal : (∀ {x : Fin 5 → ℝ} (hx : x 4 = 1) (hxi : ∀ i < 4, x (i + 1) = (x i - 1) / 2 - 1), (x 0 = 61)) → (∀ {x : Fin 5 → ℝ} (hx : x 4 = 1) (hxi : ∀ i < 4, x (i + 1) = (x i - 1) / 2 - 1), (x 0 = 61)) := id
end

section
open Real Set
open scoped BigOperators
#dtr_static DtrB_F5357 in theorem DtrGoal : ((IsLeast {t : ℝ | ∃ x ∈ Ioo 0 (π/2), ∃ y > 0, t = (sqrt 2 * cos x - y)^2 + (sqrt 2 * sin x - 9/y)^2} 8)) → ((IsLeast {t : ℝ | ∃ x ∈ Ioo 0 (π/2), ∃ y > 0, t = (sqrt 2 * cos x - y)^2 + (sqrt 2 * sin x - 9/y)^2} 8)) := id
end

section
open Real
#dtr_static DtrB_F5367 in theorem DtrGoal : (∀ (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (f : ℕ → ℕ → ℝ) (hf : ∀ x y : ℕ, 0 < x → 0 < y → f x y = x ^ 4 / y ^ 4 + y ^ 4 / x ^ 4 - x ^ 2 / y ^ 2 - y ^ 2 / x ^ 2 + x / y + y / x), (f x y ≥ 2 ∧ (f x y = 2 ↔ x = y))) → (∀ (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (f : ℕ → ℕ → ℝ) (hf : ∀ x y : ℕ, 0 < x → 0 < y → f x y = x ^ 4 / y ^ 4 + y ^ 4 / x ^ 4 - x ^ 2 / y ^ 2 - y ^ 2 / x ^ 2 + x / y + y / x), (f x y ≥ 2 ∧ (f x y = 2 ↔ x = y))) := id
end

section
open Real
#dtr_static DtrB_F5379 in theorem DtrGoal : (∀ (f : ℝ → ℝ) (hf : Continuous f) (hfg : ∀ x y, f (x + y) = f x * f y), ((∃ c > 0, ∀ x, f x = c ^ x) ∨ (∀ x, f x = 0))) → (∀ (f : ℝ → ℝ) (hf : Continuous f) (hfg : ∀ x y, f (x + y) = f x * f y), ((∃ c > 0, ∀ x, f x = c ^ x) ∨ (∀ x, f x = 0))) := id
end

section

#dtr_static DtrB_F5381 in theorem DtrGoal : (∀ (x y : ℝ) (h : (3 * x + y) ^ 5 + x ^ 5 + 4 * x + y = 0), (4 * x + y = 0)) → (∀ (x y : ℝ) (h : (3 * x + y) ^ 5 + x ^ 5 + 4 * x + y = 0), (4 * x + y = 0)) := id
end

section

#dtr_static DtrB_F5384 in theorem DtrGoal : (∀ {f : ℝ → ℝ} (h : ∀ x y, f (x + y) = f x + f y) (hf : Continuous f), (∃ a, ∀ x, f x = a * x)) → (∀ {f : ℝ → ℝ} (h : ∀ x y, f (x + y) = f x + f y) (hf : Continuous f), (∃ a, ∀ x, f x = a * x)) := id
end

section
open Real Set
open scoped BigOperators
#dtr_static DtrB_F5386 in theorem DtrGoal : (∀ (a : ℝ), ((∃ x₁ x₂ : ℝ, x₁ ≠ x₂ ∧ x₁ ∈ Icc 0 2 ∧ x₂ ∈ Icc 0 2 ∧ x₁^2 + a * x₁ + 2 = x₁ + 1 ∧ x₂^2 + a * x₂ + 2 = x₂ + 1) ↔ -3 / 2 ≤ a ∧ a < -1)) → (∀ (a : ℝ), ((∃ x₁ x₂ : ℝ, x₁ ≠ x₂ ∧ x₁ ∈ Icc 0 2 ∧ x₂ ∈ Icc 0 2 ∧ x₁^2 + a * x₁ + 2 = x₁ + 1 ∧ x₂^2 + a * x₂ + 2 = x₂ + 1) ↔ -3 / 2 ≤ a ∧ a < -1)) := id
end

section

#dtr_static DtrB_F5393 in theorem DtrGoal : (∀ (f : ℕ+ → ℤ) (h₀ : f 1 = 1) (h₁ : ∀ m n, f m + f n = f (m + n) - m * n), (∀ m, f m = m * (m + 1) / 2)) → (∀ (f : ℕ+ → ℤ) (h₀ : f 1 = 1) (h₁ : ∀ m n, f m + f n = f (m + n) - m * n), (∀ m, f m = m * (m + 1) / 2)) := id
end

section

#dtr_static DtrB_F5404 in theorem DtrGoal : (∀ (a b c : ℤ) (ha : 0 < a) (h1 : a - b + c = 4) (h2 : 4 * a + 2 * b + c = 1) (h3 : b ^ 2 - 4 * a * c > 0), (2 ≤ a ∧ b + c ≤ -4)) → (∀ (a b c : ℤ) (ha : 0 < a) (h1 : a - b + c = 4) (h2 : 4 * a + 2 * b + c = 1) (h3 : b ^ 2 - 4 * a * c > 0), (2 ≤ a ∧ b + c ≤ -4)) := id
end

section
open Real Set
#dtr_static DtrB_F5412 in theorem DtrGoal : (∀ (a : ℝ), ((∃ x : ℝ, sin x ^ 2 + cos x + a = 0) ↔ a ∈ Icc (-5 / 4) 1)) → (∀ (a : ℝ), ((∃ x : ℝ, sin x ^ 2 + cos x + a = 0) ↔ a ∈ Icc (-5 / 4) 1)) := id
end

section
open Real
#dtr_static DtrB_F5419 in theorem DtrGoal : ((tan (π / 18) * tan (2 * π / 18) + tan (2 * π / 18) * tan (π / 3) + tan (π / 3) * tan (π / 18) = 1)) → ((tan (π / 18) * tan (2 * π / 18) + tan (2 * π / 18) * tan (π / 3) + tan (π / 3) * tan (π / 18) = 1)) := id
end

section
open Real Set
#dtr_static DtrB_F5423 in theorem DtrGoal : (∀ {f : ℝ → ℝ} (hf : f = λ x => 2 ^ (-cos x)), (∀ k : ℤ, MonotoneOn f (Icc (2 * k * π) (2 * k * π + π)))) → (∀ {f : ℝ → ℝ} (hf : f = λ x => 2 ^ (-cos x)), (∀ k : ℤ, MonotoneOn f (Icc (2 * k * π) (2 * k * π + π)))) := id
end

section
open Real Set
open scoped BigOperators
#dtr_static DtrB_F5424 in theorem DtrGoal : (∀ {f g : ℝ → ℝ} (hf : f = λ x => sin (-x)) (hg : g = λ x => cos (-2 * x)), (∀ x, f (x - π / 3) = sin (π / 3 - x) ∧ g (x + π / 6) = cos (2 * x + π / 3))) → (∀ {f g : ℝ → ℝ} (hf : f = λ x => sin (-x)) (hg : g = λ x => cos (-2 * x)), (∀ x, f (x - π / 3) = sin (π / 3 - x) ∧ g (x + π / 6) = cos (2 * x + π / 3))) := id
end

section
open Real Set
#dtr_static DtrB_F5426 in theorem DtrGoal : ((sin (π / 18) * sin (π / 6) * sin (5 * π / 18) * sin (7 * π / 18) = 1 / 16)) → ((sin (π / 18) * sin (π / 6) * sin (5 * π / 18) * sin (7 * π / 18) = 1 / 16)) := id
end

section
open Real Set
open scoped Real
#dtr_static DtrB_F5427 in theorem DtrGoal : (∀ {A B C : Real} (hA : A ∈ Ioo 0 π) (hB : B ∈ Ioo 0 π) (hC : C ∈ Ioo 0 π) (hABC : A + B + C = π), (cos (A + B) + cos C = 0 ∧ tan ((A + B) / 2) * tan (C / 2) = 1)) → (∀ {A B C : Real} (hA : A ∈ Ioo 0 π) (hB : B ∈ Ioo 0 π) (hC : C ∈ Ioo 0 π) (hABC : A + B + C = π), (cos (A + B) + cos C = 0 ∧ tan ((A + B) / 2) * tan (C / 2) = 1)) := id
end

section
open Real Set
#dtr_static DtrB_F5432 in theorem DtrGoal : (∀ {f : ℝ → ℝ} (hf : f = λ x => (x - x^3)/(1 + 2*x^2 + x^4)), (IsGreatest (range f) (1/4) ∧ IsLeast (range f) (-1/4))) → (∀ {f : ℝ → ℝ} (hf : f = λ x => (x - x^3)/(1 + 2*x^2 + x^4)), (IsGreatest (range f) (1/4) ∧ IsLeast (range f) (-1/4))) := id
end

section
open Real Set
open scoped Real
#dtr_static DtrB_F5434 in theorem DtrGoal : (∀ (α β : ℝ) (h : sin α * cos β = 1 / 2), (-1 / 2 ≤ cos α * sin β ∧ cos α * sin β ≤ 1 / 2)) → (∀ (α β : ℝ) (h : sin α * cos β = 1 / 2), (-1 / 2 ≤ cos α * sin β ∧ cos α * sin β ≤ 1 / 2)) := id
end

section
open Real Set
#dtr_static DtrB_F5442 in theorem DtrGoal : (∀ (x : ℝ) (m : ℝ) (h : cos (π / 4 + x) = m), (sin (2 * x) = 1 - 2 * m ^ 2)) → (∀ (x : ℝ) (m : ℝ) (h : cos (π / 4 + x) = m), (sin (2 * x) = 1 - 2 * m ^ 2)) := id
end

section
open Real Set
open scoped BigOperators
#dtr_static DtrB_F5444 in theorem DtrGoal : (∀ {A : Real} (hA : A = π / 3) (a b : ℝ) (ha : a = sqrt 6) (hb : b = 4), (¬ ∃ B, sin B = b * sin A / a)) → (∀ {A : Real} (hA : A = π / 3) (a b : ℝ) (ha : a = sqrt 6) (hb : b = 4), (¬ ∃ B, sin B = b * sin A / a)) := id
end

section

#dtr_static DtrB_F5445 in theorem DtrGoal : (∀ {f : ℝ → ℝ} (h : ∀ x, f (Real.tan x) = Real.sin (2 * x)), (f (-1) = -1)) → (∀ {f : ℝ → ℝ} (h : ∀ x, f (Real.tan x) = Real.sin (2 * x)), (f (-1) = -1)) := id
end

section
open Real Set
open scoped Real
#dtr_static DtrB_F5450 in theorem DtrGoal : (∀ {θ : ℝ} (hθ : θ ∈ Ioc 0 (π / 3)) (a : ℝ) (ha : a * cos (θ / 2) ^ 2 + sin (θ / 2) ^ 2 - cos (θ / 2) ^ 2 - a * sin (θ / 2) ^ 2 = a + 1), (a ≤ -3)) → (∀ {θ : ℝ} (hθ : θ ∈ Ioc 0 (π / 3)) (a : ℝ) (ha : a * cos (θ / 2) ^ 2 + sin (θ / 2) ^ 2 - cos (θ / 2) ^ 2 - a * sin (θ / 2) ^ 2 = a + 1), (a ≤ -3)) := id
end

section
open Real Set
open scoped BigOperators
#dtr_static DtrB_F5453 in theorem DtrGoal : (∀ (A B C : Real) (hA : A ∈ Ioo 0 π) (hB : B ∈ Ioo 0 π) (hC : C ∈ Ioo 0 π) (hABC : A + B + C = π) (a b : ℝ) (ha : a = 4) (hb : b = 6) (hS : (1/2) * a * b * sin C = 6 * sqrt 2), (C = π / 4 ∨ C = 3 * π / 4)) → (∀ (A B C : Real) (hA : A ∈ Ioo 0 π) (hB : B ∈ Ioo 0 π) (hC : C ∈ Ioo 0 π) (hABC : A + B + C = π) (a b : ℝ) (ha : a = 4) (hb : b = 6) (hS : (1/2) * a * b * sin C = 6 * sqrt 2), (C = π / 4 ∨ C = 3 * π / 4)) := id
end

section
open Real Set
open scoped Real
#dtr_static DtrB_F5459 in theorem DtrGoal : ((¬ ∃ x : ℝ, arccos (4 / 5) - arccos (-4 / 5) = arcsin x)) → ((¬ ∃ x : ℝ, arccos (4 / 5) - arccos (-4 / 5) = arcsin x)) := id
end

section
open Real Set
open scoped BigOperators
#dtr_static DtrB_F5461 in theorem DtrGoal : (∀ {x : ℝ} (hx : 2 < x ∧ x < 8), (cos (π * x) = 1 ↔ x = 4 ∨ x = 6)) → (∀ {x : ℝ} (hx : 2 < x ∧ x < 8), (cos (π * x) = 1 ↔ x = 4 ∨ x = 6)) := id
end

section
open Real Set
#dtr_static DtrB_F5462 in theorem DtrGoal : ((2 * sqrt (1 + sin 8) + sqrt (2 + 2 * cos 8) = - 2 * sin 4 - 4 * cos 4)) → ((2 * sqrt (1 + sin 8) + sqrt (2 + 2 * cos 8) = - 2 * sin 4 - 4 * cos 4)) := id
end

section
open Real Set
#dtr_static DtrB_F5466 in theorem DtrGoal : (∀ {x : ℝ} (hx : x ∈ Ioo (π / 4) (5 * π / 4)), (arcsin ((sin x + cos x) / sqrt 2) = 3 * π / 4 - x)) → (∀ {x : ℝ} (hx : x ∈ Ioo (π / 4) (5 * π / 4)), (arcsin ((sin x + cos x) / sqrt 2) = 3 * π / 4 - x)) := id
end

section
open Real Set
#dtr_static DtrB_F5468 in theorem DtrGoal : (∀ (a b c : ℝ) (ha : a = arccos (-1 / 3)) (hb : b = arccos (1 / 4)) (hc : c = arctan 1), (c < b ∧ b < a)) → (∀ (a b c : ℝ) (ha : a = arccos (-1 / 3)) (hb : b = arccos (1 / 4)) (hc : c = arctan 1), (c < b ∧ b < a)) := id
end

section
open Real Set
open scoped Real
#dtr_static DtrB_F5470 in theorem DtrGoal : (∀ (x : ℝ) (hx : arcsin x + arctan (1 / 7) = π / 4), (x = 3 / 5)) → (∀ (x : ℝ) (hx : arcsin x + arctan (1 / 7) = π / 4), (x = 3 / 5)) := id
end

section
open Real Set
#dtr_static DtrB_F5474 in theorem DtrGoal : ((range (fun x => arccos (-2 * x ^ 2 + x)) = {y | π ≥ y ∧ y ≥ arccos (1 / 8)})) → ((range (fun x => arccos (-2 * x ^ 2 + x)) = {y | π ≥ y ∧ y ≥ arccos (1 / 8)})) := id
end

section
open Real Set
open scoped BigOperators
#dtr_static DtrB_F5480 in theorem DtrGoal : (∀ {f : ℝ → ℝ} (h : ∀ x, f (1 + cos x) = (cos x) ^ 2), (∀ x, f (1 + cos x) = f (1 - cos x))) → (∀ {f : ℝ → ℝ} (h : ∀ x, f (1 + cos x) = (cos x) ^ 2), (∀ x, f (1 + cos x) = f (1 - cos x))) := id
end

section
open Real Set
open scoped Real
#dtr_static DtrB_F5485 in theorem DtrGoal : (∀ (x : Real) (hx : x ∈ Ioo 0 (π/2)), (sin (cos x) < cos (sin x))) → (∀ (x : Real) (hx : x ∈ Ioo 0 (π/2)), (sin (cos x) < cos (sin x))) := id
end

section
open Real Set
open scoped BigOperators
#dtr_static DtrB_F5492 in theorem DtrGoal : (∀ {x : ℝ} (hx : x > 0) (h : abs x > 1) (h1 : x + x / sqrt (x ^ 2 - 1) = 35 / 12), (x = 5 / 3 ∨ x = 5 / 4)) → (∀ {x : ℝ} (hx : x > 0) (h : abs x > 1) (h1 : x + x / sqrt (x ^ 2 - 1) = 35 / 12), (x = 5 / 3 ∨ x = 5 / 4)) := id
end

section
open Real Set
open scoped Real
#dtr_static DtrB_F5495 in theorem DtrGoal : (∀ {θ : ℝ} (hθ : θ ∈ Ioo 0 (π/2)), (cot (θ/2) - (1 + cot θ) > 0)) → (∀ {θ : ℝ} (hθ : θ ∈ Ioo 0 (π/2)), (cot (θ/2) - (1 + cot θ) > 0)) := id
end

section
open Real Set
open scoped BigOperators
#dtr_static DtrB_F5499 in theorem DtrGoal : (∀ (x : ℝ), (x / sqrt (1 + x ^ 2) + (1 - x ^ 2) / (1 + x ^ 2) > 0 ↔ x > -sqrt 3 / 3)) → (∀ (x : ℝ), (x / sqrt (1 + x ^ 2) + (1 - x ^ 2) / (1 + x ^ 2) > 0 ↔ x > -sqrt 3 / 3)) := id
end

section

#dtr_static DtrB_F5503 in theorem DtrGoal : (∀ {x y z : ℝ} (h : (1 + x^2) * (1 + y^2) * (1 + z^2) = 4 * x * y * (1 - z^2)), ((x = 1 ∧ y = 1 ∧ z = 0) ∨ (x = -1 ∧ y = -1 ∧ z = 0))) → (∀ {x y z : ℝ} (h : (1 + x^2) * (1 + y^2) * (1 + z^2) = 4 * x * y * (1 - z^2)), ((x = 1 ∧ y = 1 ∧ z = 0) ∨ (x = -1 ∧ y = -1 ∧ z = 0))) := id
end

section

#dtr_static DtrB_F5537 in theorem DtrGoal : (∀ (z1 z2 : ℂ) (hz1 : ‖z1‖ = 2) (hz2 : ‖z2‖ = 3) (h : 3 * z1 - 2 * z2 = 6 / 5 * (3 + Complex.I)), (z1 * z2 = -24 / 5 - 18 / 5 * Complex.I)) → (∀ (z1 z2 : ℂ) (hz1 : ‖z1‖ = 2) (hz2 : ‖z2‖ = 3) (h : 3 * z1 - 2 * z2 = 6 / 5 * (3 + Complex.I)), (z1 * z2 = -24 / 5 - 18 / 5 * Complex.I)) := id
end

section

#dtr_static DtrB_F5543 in theorem DtrGoal : (∀ {a : ℕ → ℝ} (ha : ∀ m n, m ≥ n → a (m + n) + a (m - n) = (1 / 2) * (a (2 * m) + a (2 * n))) (ha1 : a 1 = 1), (∀ n, a n = n ^ 2)) → (∀ {a : ℕ → ℝ} (ha : ∀ m n, m ≥ n → a (m + n) + a (m - n) = (1 / 2) * (a (2 * m) + a (2 * n))) (ha1 : a 1 = 1), (∀ n, a n = n ^ 2)) := id
end

section
open Real
#dtr_static DtrB_F5544 in theorem DtrGoal : (({(x, y, z) : ℝ × ℝ × ℝ | x > 3 ∧ y > 3 ∧ z > 3 ∧ ((x + 2)^2 / (y + z - 2) + (y + 4)^2 / (x + z - 4) + (z + 6)^2 / (x + y - 6)) = 36} = {(10, 8, 6)})) → (({(x, y, z) : ℝ × ℝ × ℝ | x > 3 ∧ y > 3 ∧ z > 3 ∧ ((x + 2)^2 / (y + z - 2) + (y + 4)^2 / (x + z - 4) + (z + 6)^2 / (x + y - 6)) = 36} = {(10, 8, 6)})) := id
end

section
open Real Set
open scoped BigOperators
#dtr_static DtrB_F5554 in theorem DtrGoal : (∀ (z1 z2 : ℂ) (h₁ : ‖z1‖ = 2) (h₂ : ‖z2‖ = 9) (h₃ : ‖5 * z1 - z2‖ = 9), (‖5 * z1 + z2‖ = sqrt 281)) → (∀ (z1 z2 : ℂ) (h₁ : ‖z1‖ = 2) (h₂ : ‖z2‖ = 9) (h₃ : ‖5 * z1 - z2‖ = 9), (‖5 * z1 + z2‖ = sqrt 281)) := id
end

section
open Real Set
open scoped Real
#dtr_static DtrB_F5559 in theorem DtrGoal : (∀ (x : ℝ) (hx : 0 < x ∧ x < π/4), (sin (sin x) < sin x ∧ sin x < sin (tan x))) → (∀ (x : ℝ) (hx : 0 < x ∧ x < π/4), (sin (sin x) < sin x ∧ sin x < sin (tan x))) := id
end

section

#dtr_static DtrB_M040 in theorem DtrGoal : (∀ (a b : ℕ) (h₀ : Nat.Prime a) (h₁ : Nat.Prime b) (h₂ : Nat.Prime (a + b)) (h₃ : Nat.Prime (a - b : ℕ)), (Nat.Prime (a + b + ((a - b : ℕ) + (a + b))))) → (∀ (a b : ℕ) (h₀ : Nat.Prime a) (h₁ : Nat.Prime b) (h₂ : Nat.Prime (a + b)) (h₃ : Nat.Prime (a - b : ℕ)), (Nat.Prime (a + b + ((a - b : ℕ) + (a + b))))) := id
end

section

#dtr_static DtrB_M048 in theorem DtrGoal : (({x : ℝ | x ^ 2 - 5 * x - 4 ≤ 10} = (Set.Icc (-2) 7))) → (({x : ℝ | x ^ 2 - 5 * x - 4 ≤ 10} = (Set.Icc (-2) 7))) := id
end

section

#dtr_static DtrB_M070 in theorem DtrGoal : ((∀ x > 0, 2 - Real.sqrt 2 ≥ 2 - x - 1 / (2 * x))) → ((∀ x > 0, 2 - Real.sqrt 2 ≥ 2 - x - 1 / (2 * x))) := id
end

section

#dtr_static DtrB_M081 in theorem DtrGoal : ((IsLeast { ∑ k ∈ Finset.Icc 1 119, abs ((k : ℕ) * x - 1) | (x : ℝ)} (49))) → ((IsLeast { ∑ k ∈ Finset.Icc 1 119, abs ((k : ℕ) * x - 1) | (x : ℝ)} (49))) := id
end

section

#dtr_static DtrB_M094 in theorem DtrGoal : ((Int.ceil (Real.sqrt 27) - Int.floor (Real.sqrt 26) = (1))) → ((Int.ceil (Real.sqrt 27) - Int.floor (Real.sqrt 26) = (1))) := id
end

section

#dtr_static DtrB_M099 in theorem DtrGoal : (∀ (a r : ℝ) (u : ℕ → ℝ) (h₀ : ∀ k, u k = a * r ^ k) (h₁ : u 1 = 2) (h₂ : u 3 = 6), (u 0 = (2 / Real.sqrt 3) ∨ u 0 = -(2 / Real.sqrt 3))) → (∀ (a r : ℝ) (u : ℕ → ℝ) (h₀ : ∀ k, u k = a * r ^ k) (h₁ : u 1 = 2) (h₂ : u 3 = 6), (u 0 = (2 / Real.sqrt 3) ∨ u 0 = -(2 / Real.sqrt 3))) := id
end

section

#dtr_static DtrB_M126 in theorem DtrGoal : ((Real.logb (5 ^ 2) (5 ^ 4) = (2))) → ((Real.logb (5 ^ 2) (5 ^ 4) = (2))) := id
end

section

#dtr_static DtrB_M200 in theorem DtrGoal : (∀ (x a : ℕ → ℝ) (h₀ : a 1 ≠ a 2) (h₁ : a 1 ≠ a 3) (h₂ : a 1 ≠ a 4) (h₃ : a 2 ≠ a 3) (h₄ : a 2 ≠ a 4) (h₅ : a 3 ≠ a 4) (h₆ : abs (a 1 - a 2) * x 2 + abs (a 1 - a 3) * x 3 + abs (a 1 - a 4) * x 4 = 1) (h₇ : abs (a 2 - a 1) * x 1 + abs (a 2 - a 3) * x 3 + abs (a 2 - a 4) * x 4 = 1) (h₈ : abs (a 3 - a 1) * x 1 + abs (a 3 - a 2) * x 2 + abs (a 3 - a 4) * x 4 = 1) (h₉ : abs (a 4 - a 1) * x 1 + abs (a 4 - a 2) * x 2 + abs (a 4 - a 3) * x 3 = 1), (((a 1 > a 2 ∧ a 2 > a 3 ∧ a 3 > a 4) → (x 2 = 0 ∧ x 3 = 0 ∧ x 1 = 1 / abs (a 1 - a 4) ∧ x 4 = 1 / abs (a 1 - a 4))))) → (∀ (x a : ℕ → ℝ) (h₀ : a 1 ≠ a 2) (h₁ : a 1 ≠ a 3) (h₂ : a 1 ≠ a 4) (h₃ : a 2 ≠ a 3) (h₄ : a 2 ≠ a 4) (h₅ : a 3 ≠ a 4) (h₆ : abs (a 1 - a 2) * x 2 + abs (a 1 - a 3) * x 3 + abs (a 1 - a 4) * x 4 = 1) (h₇ : abs (a 2 - a 1) * x 1 + abs (a 2 - a 3) * x 3 + abs (a 2 - a 4) * x 4 = 1) (h₈ : abs (a 3 - a 1) * x 1 + abs (a 3 - a 2) * x 2 + abs (a 3 - a 4) * x 4 = 1) (h₉ : abs (a 4 - a 1) * x 1 + abs (a 4 - a 2) * x 2 + abs (a 4 - a 3) * x 3 = 1), (((a 1 > a 2 ∧ a 2 > a 3 ∧ a 3 > a 4) → (x 2 = 0 ∧ x 3 = 0 ∧ x 1 = 1 / abs (a 1 - a 4) ∧ x 4 = 1 / abs (a 1 - a 4))))) := id
end

section

#dtr_static DtrB_M207 in theorem DtrGoal : (∀ (x e : ℂ) (h₀ : x + e = 7) (h₁ : 2 * x + e = 3), (e = 11 ∧ x = -4)) → (∀ (x e : ℂ) (h₀ : x + e = 7) (h₁ : 2 * x + e = 3), (e = 11 ∧ x = -4)) := id
end
