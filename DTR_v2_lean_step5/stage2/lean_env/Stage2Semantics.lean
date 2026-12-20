import Mathlib
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 2000
open scoped Real Nat Topology Polynomial BigOperators
namespace CompareF0025
theorem transform (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    y / (1+y) - x / (1+x) = 1 / (1+x) - 1 / (1+y) := by
  field_simp
  <;> ring

#print axioms transform
end CompareF0025
namespace CompareF0130
theorem witness : Nat.Prime 3 ∧ 3 ≠ 2 ∧
    ¬ (3:ℕ) ∣ (2 ^ (1 + 1 * 3 * (3-1)) - (1 + 1 * 3 * (3-1))) := by decide
theorem difference (a b : ℕ) (h : a ∣ b) : a-b = a ∨ a-b = 0 := by
  by_cases e : b = 0
  · exact Or.inl (by simp [e])
  · exact Or.inr (Nat.sub_eq_zero_of_le (Nat.le_of_dvd (by omega) h))

#print axioms witness
#print axioms difference
end CompareF0130
namespace CompareF0143
theorem unit (n : ℕ) : n ∣ 1 ↔ n = 1 := by simp

#print axioms unit
end CompareF0143
namespace CompareF0149
theorem pairStep (x y : ℕ) (h : x < y) (z : ℕ) (hz : y < z) :
    z ∉ ({x, y} : Finset ℕ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega
theorem diag : ¬ (∀ a ∈ ({1,2} : Finset ℕ), ∀ b ∈ ({1,2} : Finset ℕ), a+b ∉ ({1,2} : Finset ℕ)) := by
  intro h
  exact h 1 (by simp) 1 (by simp) (by decide)

#print axioms pairStep
#print axioms diag
end CompareF0149
namespace CompareF0153
theorem badDivisor : ¬((2:ℕ)^4 - 1 ∣ 2^2 + 1) := by decide

#print axioms badDivisor
end CompareF0153
namespace CompareF0686
theorem polynomial (a b c : ℝ) :
   (a+b+c)*(a*b+b*c+c*a)-a*b*c =
   a*a*b + a*b*b + b*b*c + b*c*c + c*c*a + c*a*a + 2*a*b*c := by ring
theorem tip22 :
   ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x*y*z = 1 ∧ 1 ≤ x ∧ x*y+y*z+z*x < x+y+z := by
  refine ⟨4,1/2,1/2,?_⟩
  norm_num

#print axioms polynomial
#print axioms tip22
end CompareF0686
namespace CompareF0738
theorem rearrange (x y t : ℝ) : t - (x-1)*(y-1) = (1-x)*(y-1) + t := by ring
theorem falseTip : ∃ u v s t : ℝ, u^2 + v^2 ≤ 1 ∧
   (u*s+v*t-1)^2-(u^2+v^2-1)*(s^2+t^2-1) ≠ (u*t-v*s)^2 := by
  refine ⟨0,0,1,0,?_⟩
  norm_num

#print axioms rearrange
#print axioms falseTip
end CompareF0738
namespace CompareF0890
theorem wrong18 (f : ℝ → ℝ) (hf : ∀ x, f x = abs (x-20) + abs (x+18)) :
    f (-16) ≠ -16 + 18 ∧ f 20 = 20 + 18 := by
  rw [hf, hf]
  norm_num
theorem wrong60 (f : ℝ → ℝ) (hf : ∀ x, f x = abs (x-20) + abs (x+18)) :
    f 62 = 62 + 60 ∧ f (-58/3) = (-58/3) + 60 ∧ (62 : ℝ) ≠ -58/3 := by
  rw [hf, hf]
  norm_num
theorem wrong19 (f : ℝ → ℝ) (hf : ∀ x, f x = abs (x-20) + abs (x+18)) :
    f 21 = 21 + 19 ∧ f 19 = 19 + 19 ∧ (21 : ℝ) ≠ 19 := by
  rw [hf, hf]
  norm_num
theorem wrongNeg18 (f : ℝ → ℝ) (hf : ∀ x, f x = abs (x-20) + abs (x+18)) :
    f 20 ≠ 20 + -18 := by
  rw [hf]
  norm_num

#print axioms wrong18
#print axioms wrong60
#print axioms wrong19
#print axioms wrongNeg18
end CompareF0890
namespace CompareF0917
theorem previousStep (u : ℕ → ℝ) :
    (∀ m n : ℕ, m ≤ n → u n ≤ u m) ↔ (∀ s i : ℕ, i < s → u (s-1) ≤ u i) := by
  constructor
  · intro h s i hi
    apply h
    omega
  · intro h m n hm
    exact h (n+1) m (by omega)

#print axioms previousStep
end CompareF0917
namespace CompareF0960
theorem factor (a b : ℝ) :
    a^4 + 3*b^4 - 4*a*b^3 = (a-b)^2 * ((a+b)^2 + 2*b^2) := by ring

#print axioms factor
end CompareF0960
namespace CompareF0996
theorem reindex (x y z : ℝ) :
   ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 6 =
   ((x - z) ^ 2 + (y - z) ^ 2 + (x - y) ^ 2) / 6 := by ring
theorem shift (s q d : ℝ) :
    (1 + (1/3)*s^2 - q = 1 + d/6) ↔ s^2 - 3*q = (1/2)*d := by
  constructor <;> intro h <;> linarith
theorem weak (s q d : ℝ) (h : s^2 - 3*q = (1/2)*d) :
    q+1+(1/6)*d ≤ 1+(1/3)*s^2 := by linarith

#print axioms reindex
#print axioms shift
#print axioms weak
end CompareF0996
namespace CompareF1097
theorem parity (a b : ℕ) : a % 2 = b % 2 ↔ Even (a + b) := by
  rw [Nat.even_iff]
  omega
theorem primeSupport (S : ℕ → Prop) :
    (∀ p : ℕ, p.Prime → p ∣ 10 → S p) ↔
    (∀ n : ℕ, n ∣ 10 ^ 2020 → ∀ p : ℕ, p.Prime → p ∣ n → S p) := by
  constructor
  · intro h n hn p hp hd
    exact h p hp (hp.dvd_of_dvd_pow (dvd_trans hd hn))
  · intro h p hp hd
    exact h 10 (dvd_pow_self 10 (by decide : 2020 ≠ 0)) p hp hd

#print axioms parity
#print axioms primeSupport
end CompareF1097
namespace CompareF1335
theorem nonreverse : ∃ x y : ℝ, Real.cos x ≠ 0 ∧ Real.cos y ≠ 0 ∧
    Real.tan x * Real.tan y ≠ 4/5 := by
  refine ⟨0,0,?_⟩
  norm_num

#print axioms nonreverse
end CompareF1335
namespace CompareF2070
theorem normalize (s c : ℝ) (h : s^2 + c^2 = 1) :
  1+c^2+s^4 = 1+s^2+c^4 := by
  linear_combination (s^2-c^2)*h

#print axioms normalize
end CompareF2070
namespace CompareF2339
theorem missingTerm (a b c : ℝ) :
    (a-b)*(2*b+1)*(2*c+1)+(b-c)*(2*c+1)*(2*a+1)+(c-a)*(2*a+1)*(2*b+1) =
    (2*(a*b+a*c+b*c)-4*(a^2*b+b^2*c+c^2*a)-2*(a^2+b^2+c^2)) + 12*a*b*c := by ring
theorem strictResidual : ∃ x y : ℝ, x ≤ 0 ∧ y > 0 ∧ ¬(x + y ≤ 0) := by
  exact ⟨0, 1, le_rfl, by norm_num, by norm_num⟩
theorem mismatch : ((0:ℝ)^2+1)/(2*0^2+1) ≠ (2*0^2+1)/(2*(2*0^2+1)) := by norm_num
theorem quotient (x y : ℝ) : (x^2-y^2)/(2*x^2+1) = 1/2 - (2*y^2+1)/(2*(2*x^2+1)) := by
  have h : (2:ℝ)*x^2+1 ≠ 0 := by positivity
  field_simp
  <;> ring

#print axioms missingTerm
#print axioms strictResidual
#print axioms mismatch
#print axioms quotient
end CompareF2339
namespace CompareF2351
theorem unusedOffset (P : ℝ → ℝ → Prop) :
    (∀ x y z : ℝ, 0 ≤ z → x + y + z ≤ 2 → 0 ≤ x → 0 ≤ y → P x y) ↔
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 → P x y) := by
  constructor
  · intro h x y hx hy hu
    exact h x y 0 le_rfl (by simpa using hu) hx hy
  · intro h x y z hz hu hx hy
    exact h x y hx hy (by linarith)
theorem ordered (P : ℝ → Prop) :
    (∀ x y z : ℝ, (0 ≤ x ∧ x ≤ 2) → (0 ≤ y ∧ y ≤ 2) → (0 ≤ z ∧ z ≤ 2) → y ≤ x → z ≤ y → P ((x-y)*(y-z)*(x-z))) ↔
    (∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u+v ≤ 2 → P (u*v*(u+v))) := by
  constructor
  · intro h u v hu hv hsum
    simpa using h (u+v) v 0 ⟨by linarith,hsum⟩ ⟨hv,by linarith⟩ ⟨le_rfl,by norm_num⟩ (by linarith) hv
  · intro h x y z hx hy hz hyx hzy
    have hp := h (x-y) (y-z) (by linarith) (by linarith) (by linarith [hx.2,hz.1])
    rwa [show x-y+(y-z) = x-z by ring] at hp

#print axioms unusedOffset
#print axioms ordered
end CompareF2351
namespace CompareF2742
theorem powerOrder (i j : ℕ) :
    (2 ^ i < 2 ^ j → 2 ^ i * 2 ≤ 2 ^ j) ↔ (i < j → (2 : ℕ)^i * 2 ≤ 2 ^ j) := by
  simp only [Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))]

#print axioms powerOrder
end CompareF2742
namespace CompareF3576
theorem twice (a : ℕ → ℝ) (h : ∀ n ≥ 1, a (n+4) = -4*a n) :
    ∀ n ≥ 1, a (n+8) = 16*a n := by
  intro n hn
  have h' := h (n+4) (by omega)
  linarith [h n hn]
theorem nonmultiple :
    ∃ a : ℕ → ℝ, (∀ k : ℕ, a (4*k+4) = (-4 : ℝ)^(k+1)) ∧ ¬(∀ n ≥ 1, a (n+4) = -4*a n) := by
  refine ⟨fun i => if i % 4 = 0 then (-4 : ℝ) ^ (i / 4) else 1, ?_, ?_⟩
  · intro k
    simp [show (4*k+4) % 4 = 0 by omega, show (4*k+4) / 4 = k + 1 by omega]
  · intro h
    have v := h 1 (by decide)
    norm_num at v
theorem specialize500 (a : ℕ → ℝ) (h : ∀ k : ℕ, a (4*k+4) = (-4 : ℝ)^(k+1)) :
    a 2004 = (-4 : ℝ)^501 := h 500

#print axioms twice
#print axioms nonmultiple
#print axioms specialize500
end CompareF3576
namespace CompareF4755
theorem modulus (m x : ℕ) :
    ((x : ZMod m) = -1) ↔ (((x + 1 : ℕ) : ZMod m) = 0) := by
  rw [Nat.cast_add, Nat.cast_one, eq_neg_iff_add_eq_zero]

#print axioms modulus
end CompareF4755
namespace CompareF5020
theorem parityAlias (n : ℕ) : n = 2 * (n / 2) ↔ n % 2 = 0 := by omega
theorem oddSubcaseIsWeaker :
    ∃ f : ℕ → ℕ, (∀ m : ℕ, Odd m → f (2 * m) ≤ m) ∧ ¬(∀ m : ℕ, f m ≤ m) := by
  refine ⟨fun m => if m = 1 then 2 else 0, ?_, ?_⟩
  · intro n _
    simp [show 2 * n ≠ 1 by omega]
  · intro h
    have := h 1
    norm_num at this

#print axioms parityAlias
#print axioms oddSubcaseIsWeaker
end CompareF5020
namespace CompareF5129
theorem wrongWitness : (107:ℕ)^2 ≠ 2*5720+1 ∧ (131:ℕ)^2 = 3*5720+1 := by norm_num
theorem missingSquare : ¬∃ k : ℕ, k^2 = 2*5720+1 := by
  rintro ⟨k, hk⟩
  rcases le_or_gt k 106 with h|h
  · nlinarith
  · have : 107 ≤ k := by omega
    nlinarith

#print axioms wrongWitness
#print axioms missingSquare
end CompareF5129
namespace CompareM021
theorem filter_ext (S : Finset ℕ) :
    (∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) ↔
    S = (Finset.range 1000).filter (fun x : ℕ => 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) := by
  simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_range]
  constructor <;> intro h x <;> specialize h x <;> tauto
theorem primeSquares :
    ((Finset.range 32).filter Nat.Prime).image (fun p => p^2) =
     ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ) := by decide
theorem eleven :
    ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11 := by decide

#print axioms filter_ext
#print axioms primeSquares
#print axioms eleven
end CompareM021
namespace CompareM044
theorem bridge (x : ℝ) : Real.cos x ^ 2 = 1 / 2 ↔ Real.cos (2 * x) = 0 := by
  rw [Real.cos_two_mul]
  constructor <;> intro h <;> linarith
theorem notImplied : ∃ u v w : ℝ,
    (u + v^2 + w^2 - 1 = 2*u*(4*u-3)*(2*u-1)) ∧
    (u + v^2 + w^2 = 1 ↔ 2*u*(4*u-3)*(2*u-1) = 0) ∧
    ¬(v = 0 → u = 1/2) := by
  refine ⟨0,0,1,?_⟩
  norm_num
theorem notReverse : ∃ u v w : ℝ,
    (u = 1/2 ↔ v = 0) ∧ ¬(u + v^2 + w^2 = 1 ↔ 2*u*(4*u-3)*(2*u-1) = 0) := by
  refine ⟨0,2,0,?_⟩
  norm_num

#print axioms bridge
#print axioms notImplied
#print axioms notReverse
end CompareM044
namespace CompareM047
theorem positive (a : ℕ → NNReal) (n : ℕ) :
    (∀ i ∈ Finset.range n, 0 < a i) ↔ (∀ i ∈ Finset.range n, a i ≠ 0) := by
  simp only [pos_iff_ne_zero]

#print axioms positive
end CompareM047
namespace CompareM073
theorem wrongWitness :
    ((1:ℝ)*0-1)^2 + (1+0)^2 = 2 ∧ ((1:ℝ)*1-1)^2 + (1+1)^2 = 4 ∧
    ((0:ℝ)*0-1)^2 + (0+0)^2 = 1 := by norm_num

#print axioms wrongWitness
end CompareM073
namespace CompareM139
theorem endpoint : Real.pi / 2 * Real.sin (Real.pi / 2) ≠ 1 := by
  rw [Real.sin_pi_div_two, mul_one]
  linarith [Real.pi_gt_three]

#print axioms endpoint
end CompareM139
namespace CompareM202
theorem reciprocal (x : ℝ) : Real.cot x = 1 / Real.tan x := by
  rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, one_div, inv_div]
theorem localGap : ∃ s t c d : ℝ,
    s ≠ 0 ∧ t ≠ 0 ∧ 1/t = c/s - d/t ∧ c = 0 := by
  refine ⟨1,1,0,-1,?_⟩
  norm_num
theorem endpointIndex (n : ℕ) (hn : 0 < n) (x : ℝ) :
    2 * (2 ^ (n-1) * x) = 2^n * x := by
  rw [← mul_assoc, ← pow_succ', show n - 1 + 1 = n by omega]

#print axioms reciprocal
#print axioms localGap
#print axioms endpointIndex
end CompareM202
namespace SimpleM021L32
theorem simp (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11 := by simp
theorem norm_num (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11 := by norm_num
theorem rfl (S : Finset ℕ) (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : ({4, 9, 25, 49, 121, 169, 289, 361, 529, 841, 961} : Finset ℕ).card = 11 := by rfl
#print axioms simp
#print axioms norm_num
#print axioms rfl
end SimpleM021L32
namespace SimpleF0996L31
theorem linarith (a b c : ℝ) : a * b + b * c + c * a + 1 + (1 / 6) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by linarith
theorem nlinarith (a b c : ℝ) : a * b + b * c + c * a + 1 + (1 / 6) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) ≤ 1 + (1 / 3) * (a + b + c) ^ 2 := by nlinarith
#print axioms linarith
#print axioms nlinarith
end SimpleF0996L31
namespace SimpleF0996L33
theorem linarith (a b c : ℝ) : 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by linarith
theorem ring (a b c : ℝ) : 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by ring
theorem nlinarith (a b c : ℝ) : 1 + (1 / 3) * (a + b + c) ^ 2 - (a * b + b * c + c * a) = 1 + ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by nlinarith
#print axioms linarith
#print axioms ring
#print axioms nlinarith
end SimpleF0996L33
namespace SimpleF0686L14
theorem linarith (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a + b) * (b + c) * (c + a) = a * a * b + a * b * b + b * b * c + b * c * c + c * c * a + c * a * a + 2 * a * b * c := by linarith
theorem ring (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a + b) * (b + c) * (c + a) = a * a * b + a * b * b + b * b * c + b * c * c + c * c * a + c * a * a + 2 * a * b * c := by ring
theorem nlinarith (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) : (a + b) * (b + c) * (c + a) = a * a * b + a * b * b + b * b * c + b * c * c + c * c * a + c * a * a + 2 * a * b * c := by nlinarith
#print axioms linarith
#print axioms ring
#print axioms nlinarith
end SimpleF0686L14
namespace SimpleF2339L33
theorem positivity (x y z : ℝ) : 0 ≤ (2 * y ^ 2 + 1) / (2 * (2 * x ^ 2 + 1)) := by positivity
#print axioms positivity
end SimpleF2339L33
namespace SimpleF5129L11
theorem norm_num (n : ℕ) (hn : n ≠ 0) (h1 : ∃ k, k^2 = 2 * n + 1) (h2 : ∃ m, m^2 = 3 * n + 1) : Nat.Prime 28603 := by norm_num
#print axioms norm_num
end SimpleF5129L11
namespace SimpleF1517L11
theorem omega (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : n ≥ 6 := by omega
theorem linarith (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : n ≥ 6 := by linarith
theorem nlinarith (n : ℕ) (hn : n ≥ 6) (h : {s : Finset (Fin n) | s.card = 6}.ncard = 6 * {s : Finset (Fin n) | s.card = 3}.ncard) : n ≥ 6 := by nlinarith
#print axioms omega
#print axioms linarith
#print axioms nlinarith
end SimpleF1517L11
namespace SimpleF0738L11
theorem linarith (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : (x.1 * y.1 + x.2 * y.2 - 1) ^ 2 - (x.1 ^ 2 + x.2 ^ 2 - 1) * (y.1 ^ 2 + y.2 ^ 2 - 1) = (1 - (x.1 ^ 2 + x.2 ^ 2)) * (y.1 ^ 2 + y.2 ^ 2 - 1) + (x.1 * y.1 + x.2 * y.2 - 1) ^ 2 := by linarith
theorem ring (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : (x.1 * y.1 + x.2 * y.2 - 1) ^ 2 - (x.1 ^ 2 + x.2 ^ 2 - 1) * (y.1 ^ 2 + y.2 ^ 2 - 1) = (1 - (x.1 ^ 2 + x.2 ^ 2)) * (y.1 ^ 2 + y.2 ^ 2 - 1) + (x.1 * y.1 + x.2 * y.2 - 1) ^ 2 := by ring
theorem nlinarith (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : (x.1 * y.1 + x.2 * y.2 - 1) ^ 2 - (x.1 ^ 2 + x.2 ^ 2 - 1) * (y.1 ^ 2 + y.2 ^ 2 - 1) = (1 - (x.1 ^ 2 + x.2 ^ 2)) * (y.1 ^ 2 + y.2 ^ 2 - 1) + (x.1 * y.1 + x.2 * y.2 - 1) ^ 2 := by nlinarith
#print axioms linarith
#print axioms ring
#print axioms nlinarith
end SimpleF0738L11
namespace SimpleF0738L14
theorem nlinarith (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : (x.1 * y.2 - x.2 * y.1) ^ 2 ≥ 0 := by nlinarith
theorem positivity (x y : ℝ × ℝ) (h₀ : x.1 ^ 2 + x.2 ^ 2 ≤ 1) : (x.1 * y.2 - x.2 * y.1) ^ 2 ≥ 0 := by positivity
#print axioms nlinarith
#print axioms positivity
end SimpleF0738L14
namespace SimpleF0141L12
theorem omega (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : 4 ≤ a + b + c + d := by omega
theorem linarith (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : 4 ≤ a + b + c + d := by linarith
theorem nlinarith (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : 4 ≤ a + b + c + d := by nlinarith
#print axioms omega
#print axioms linarith
#print axioms nlinarith
end SimpleF0141L12
namespace SimpleF0141L31
theorem omega (a b c d : ℕ) (h₀ : 0 < a) (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : 0 < d) (h₄ : a * b = c * d) : ∀ x y z g : ℕ, 0 < x → 0 < y → 0 < z → 0 < g → 1 < g + z ∧ 1 < x + y := by omega
#print axioms omega
end SimpleF0141L31
namespace SimpleF1097L11
theorem omega (s : Finset ℕ) (h₀ : s ⊆ (10 ^ 2020).divisors) (h₁ : s.card = 5) : ∀ n ∈ (10 ^ 2020).divisors, (Nat.factorization n 2) % 2 < 2 ∧ (Nat.factorization n 5) % 2 < 2 := by omega
#print axioms omega
end SimpleF1097L11
namespace SimpleF2070L13
theorem simp (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by simp
theorem norm_num (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by norm_num
#print axioms simp
#print axioms norm_num
end SimpleF2070L13
namespace SimpleF2070L14
theorem simp (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by simp
theorem norm_num (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by norm_num
#print axioms simp
#print axioms norm_num
end SimpleF2070L14
namespace SimpleF2070L33
theorem simp (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by simp
theorem norm_num (x : ℝ) (h : Real.sin (1 + Real.cos x ^ 2 + Real.sin x ^ 4) = 13 / 14) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by norm_num
#print axioms simp
#print axioms norm_num
end SimpleF2070L33
namespace SimpleF4581L13
theorem omega (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : a ^ 2 + k > 0 := by omega
theorem nlinarith (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : a ^ 2 + k > 0 := by nlinarith
theorem positivity (a k : ℕ) (h₀ : 0 < a) (h₁ : 0 < k) (h₂ : (a ^ 2 + k) ∣ (a - 1) * a * (a + 1)) : a ^ 2 + k > 0 := by positivity
#print axioms omega
#print axioms nlinarith
#print axioms positivity
end SimpleF4581L13
namespace SimpleF0149L14
theorem omega (n : ℕ) (hn : n ≥ 2) (A : Finset ℕ) (hA : A.card = n) (hA1 : ∀ x ∈ A, x > 0) : ∀ x y : ℕ, x % 2 = 1 → y % 2 = 1 → (x + y) % 2 = 0 := by omega
#print axioms omega
end SimpleF0149L14
namespace SimpleF0143L14
theorem simp {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by simp
theorem omega {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by omega
theorem linarith {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by linarith
theorem norm_num {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by norm_num
theorem nlinarith {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by nlinarith
theorem positivity {m n : ℤ} (hmpos : 0 < m) (hnpos : 0 < n) (hdiv : m * n ∣ m^2 + n^2) : 0 ≤ 1 := by positivity
#print axioms simp
#print axioms omega
#print axioms linarith
#print axioms norm_num
#print axioms nlinarith
#print axioms positivity
end SimpleF0143L14
namespace SimpleM139L12
theorem nlinarith (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (3 * (x * Real.sin x) - 2) ^ 2 ≥ 0 := by nlinarith
theorem positivity (x : ℝ) (h₀ : 0 < x ∧ x < Real.pi) : (3 * (x * Real.sin x) - 2) ^ 2 ≥ 0 := by positivity
#print axioms nlinarith
#print axioms positivity
end SimpleM139L12
namespace SimpleM047L14
theorem linarith (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by linarith
theorem nlinarith (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by nlinarith
#print axioms linarith
#print axioms nlinarith
end SimpleM047L14
namespace SimpleM047L34
theorem linarith (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by linarith
theorem nlinarith (a : ℕ → NNReal) (n : ℕ) (h₀ : ∏ i ∈ Finset.range n, a i = 1) : ∏ i ∈ Finset.range n, (a i : ℝ) = 1 := by nlinarith
#print axioms linarith
#print axioms nlinarith
end SimpleM047L34
