import Mathlib
set_option autoImplicit false
theorem DtrSmoke (a b : ℝ) : (a+b)^2 = a^2+2*a*b+b^2 := by ring
#print axioms DtrSmoke
