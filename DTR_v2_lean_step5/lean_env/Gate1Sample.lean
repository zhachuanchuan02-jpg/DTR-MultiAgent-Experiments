import Mathlib
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedVariables false
set_option maxHeartbeats 450000
set_option maxRecDepth 2000
open scoped Real Nat Topology Polynomial BigOperators
namespace G1_M007_prefix_1_1_full
theorem DtrGoal (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : k = (19 / 4) := by
  have hs : (Real.sqrt 131) ^ 2 = 131 := Real.sq_sqrt (by norm_num)
  have hx : 4 * x = 13 - Real.sqrt 131 := by linarith
  nlinarith [h₁, hs, hx]
example (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : (k = (19 / 4)) := @DtrGoal k x h₀ h₁
#print axioms DtrGoal
end G1_M007_prefix_1_1_full
namespace G1_M007_prefix_2_1_full
theorem DtrGoal (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : k = (19 / 4) := by
  rw [h₀] at h₁
  have hs : (Real.sqrt 131) ^ 2 = 131 := Real.sq_sqrt (by norm_num)
  nlinarith [h₁, hs]
example (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : (k = (19 / 4)) := @DtrGoal k x h₀ h₁
#print axioms DtrGoal
end G1_M007_prefix_2_1_full
namespace G1_M007_prefix_2_2_full
theorem DtrGoal (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : k = (19 / 4) := by
  have hs : Real.sqrt 131 ^ 2 = 131 := Real.sq_sqrt (by norm_num)
  rw [h₀] at h₁
  nlinarith [hs]
example (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : (k = (19 / 4)) := @DtrGoal k x h₀ h₁
#print axioms DtrGoal
end G1_M007_prefix_2_2_full
namespace G1_M007_prefix_2_3_full
theorem DtrGoal (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : k = (19 / 4) := by
  have hs : (Real.sqrt 131) ^ 2 = 131 := Real.sq_sqrt (by norm_num)
  rw [h₀] at h₁
  nlinarith [hs]
example (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : (k = (19 / 4)) := @DtrGoal k x h₀ h₁
#print axioms DtrGoal
end G1_M007_prefix_2_3_full
namespace G1_M007_prefix_3_2_lemma
theorem DtrLemma32 (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : Real.sqrt 131 ^ 2 = 131 := by
  exact Real.sq_sqrt (by norm_num)
example (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : (Real.sqrt 131 ^ 2 = 131) := @DtrLemma32 k x h₀ h₁
#print axioms DtrLemma32
end G1_M007_prefix_3_2_lemma
namespace G1_M007_prefix_3_2_full
theorem DtrGoal (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : k = (19 / 4) := by
  have hs : Real.sqrt 131 ^ 2 = 131 := Real.sq_sqrt (by norm_num)
  rw [h₀] at h₁
  nlinarith [hs]
example (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : (k = (19 / 4)) := @DtrGoal k x h₀ h₁
#print axioms DtrGoal
end G1_M007_prefix_3_2_full
namespace G1_M007_prefix_3_3_full
theorem DtrGoal (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : k = (19 / 4) := by
  have hs : (Real.sqrt 131) ^ 2 = 131 := Real.sq_sqrt (by norm_num)
  rw [h₀] at h₁
  nlinarith [hs]
example (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : (k = (19 / 4)) := @DtrGoal k x h₀ h₁
#print axioms DtrGoal
end G1_M007_prefix_3_3_full
namespace G1_M007_prefix_3_4_lemma
theorem DtrLemma34 (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : Real.sqrt 131 ^ 2 = 131 := by
  exact Real.sq_sqrt (by norm_num)
example (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4) (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : (Real.sqrt 131 ^ 2 = 131) := @DtrLemma34 k x h₀ h₁
#print axioms DtrLemma34
end G1_M007_prefix_3_4_lemma
