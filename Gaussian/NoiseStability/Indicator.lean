import Gaussian.NoiseStability.BorellDefs
import ForMathlib.Analysis.SpecialFunctions.SqrtBounds

/-!
# Gaussian indicator functions

Elementary facts about `gaussianIndicator A`: it is `{0, 1}`-valued, differences with
`[0, 1]`-valued functions are bounded by `1`, and differences of two indicators are indicators of
the symmetric difference.
-/

namespace Gaussian
open ForMathlib

open Real

variable {n : ℕ}

/-- Gaussian indicators only take the values `0` and `1`. -/
lemma gaussianIndicator_eq_zero_or_one
    (A : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    gaussianIndicator (n := n) A x = 0 ∨ gaussianIndicator (n := n) A x = 1 := by
  by_cases hx : x ∈ A <;> simp [gaussianIndicator, setIndicator', hx]

/-- Gaussian indicators are `[0,1]`-valued. -/
lemma gaussianIndicator_mem_Icc
    (A : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    gaussianIndicator (n := n) A x ∈ Set.Icc (0 : ℝ) 1 := by
  rcases gaussianIndicator_eq_zero_or_one (n := n) A x with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Gaussian indicators satisfy `0 ≤ 1_A(x) ≤ 1`. -/
lemma gaussianIndicator_range01
    (A : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    0 ≤ gaussianIndicator (n := n) A x ∧ gaussianIndicator (n := n) A x ≤ 1 := by
  simpa [Set.mem_Icc] using gaussianIndicator_mem_Icc (n := n) A x

/-- If `u ∈ [0,1]`, then `|u - 1_A(x)| ≤ 1`. -/
lemma abs_sub_gaussianIndicator_le_one_of_mem_Icc
    (A : Set (Fin n → ℝ)) (x : Fin n → ℝ) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |u - gaussianIndicator (n := n) A x| ≤ 1 := by
  exact abs_sub_le_one_of_zero_le_le_one hu.1 hu.2
    (gaussianIndicator_mem_Icc (n := n) A x).1
    (gaussianIndicator_mem_Icc (n := n) A x).2

/-- If `u ∈ [0,1]`, then `(u - 1_A(x))^2 ≤ 1`. -/
lemma sq_sub_gaussianIndicator_le_one_of_mem_Icc
    (A : Set (Fin n → ℝ)) (x : Fin n → ℝ) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (u - gaussianIndicator (n := n) A x) ^ 2 ≤ 1 := by
  exact sq_le_one_of_abs_le_one_real
    (abs_sub_gaussianIndicator_le_one_of_mem_Icc (n := n) A x hu)

/-- If `u ∈ [0,1]`, then `|u * 1_A(x)| ≤ 1`. -/
lemma abs_mul_gaussianIndicator_le_one_of_mem_Icc
    (A : Set (Fin n → ℝ)) (x : Fin n → ℝ) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |u * gaussianIndicator (n := n) A x| ≤ 1 := by
  rcases gaussianIndicator_eq_zero_or_one (n := n) A x with h0 | h1
  · simp [h0]
  · have hu_abs : |u| ≤ 1 := by
      simpa [abs_of_nonneg hu.1] using hu.2
    simpa [h1] using hu_abs

/-- The absolute difference of Gaussian indicators is the indicator of the symmetric difference. -/
lemma abs_sub_gaussianIndicator_eq_gaussianIndicator_symmDiff
    (A B : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    |gaussianIndicator (n := n) A x - gaussianIndicator (n := n) B x| =
      gaussianIndicator (n := n) (symmDiff A B) x := by
  classical
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;>
    simp [gaussianIndicator, setIndicator', symmDiff, hA, hB, Set.mem_sdiff]

/-- The squared difference of Gaussian indicators is the indicator of the symmetric difference. -/
lemma gaussianIndicator_sub_sq_eq_symmDiff
    (A B : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    (gaussianIndicator (n := n) A x - gaussianIndicator (n := n) B x) ^ 2 =
      gaussianIndicator (n := n) (symmDiff A B) x := by
  classical
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;>
    simp [gaussianIndicator, setIndicator', symmDiff, hA, hB, Set.mem_sdiff]

end Gaussian
