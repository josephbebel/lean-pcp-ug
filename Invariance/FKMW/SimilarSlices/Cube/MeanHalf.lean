import Invariance.FKMW.SimilarSlices.Cube.Measure
import Boolean.Hypercontractivity.SharpTwoToFour
open Finset

/-!
# `cubeMeanP` at `p = 1/2`

At `p = 1/2` the biased cube average `cubeMeanP` equals the uniform cube average
`Boolean.Cube.avg` (`cubeMeanP_half_eq_Cube_avg`), so the hypercontractive inequalities proved
for `Boolean.Cube.avg` apply. The invariance theorem itself needs general `p`; this
specialization serves the `p = 1/2` results.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

namespace SimilarSlices
open Boolean

variable {n : ℕ}

noncomputable section

open CubeMeasure

/-- At `p = 1/2`, `cubeMeanP n (1/2) g` is the uniform average `Boolean.Cube.avg g`. -/
lemma cubeMeanP_half_eq_Cube_avg (g : (Fin n → Bool) → ℝ) :
    cubeMeanP n (1/2 : ℝ) g = Cube.avg (ι := Fin n) g := by
  classical
  -- Both sides are finite sums with constant weights `2^{-n}`.
  unfold cubeMeanP Cube.avg
  have hweight : ∀ x : Fin n → Bool,
      (∏ i : Fin n, if x i then (1 / 2 : ℝ) else (1 - (1 / 2 : ℝ))) = (2 ^ n : ℝ)⁻¹ := by
    intro x
    have : ∀ i : Fin n, (if x i then (1 / 2 : ℝ) else (1 - (1 / 2 : ℝ))) = (1 / 2 : ℝ) := by
      intro i
      by_cases hx : x i
      · simp [hx]
      · have hhalf' : (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
        -- `simp` rewrites `(1/2 : ℝ)` as `2⁻¹`, so we state the half-identity in that form.
        simp [hx, hhalf']
    have hprod :
        (∏ i : Fin n, if x i then (1 / 2 : ℝ) else (1 - (1 / 2 : ℝ))) =
          ∏ _i : Fin n, (1 / 2 : ℝ) := by
      refine Finset.prod_congr rfl ?_
      intro i hi
      simpa using this i
    -- `∏ _i, (1/2) = (2^n)⁻¹`.
    calc
      (∏ i : Fin n, if x i then (1 / 2 : ℝ) else (1 - (1 / 2 : ℝ)))
          = ∏ _i : Fin n, (1 / 2 : ℝ) := hprod
      _ = (1 / 2 : ℝ) ^ n := by simp
      _ = (2 ^ n : ℝ)⁻¹ := by
            -- `(1/2)^n = (2⁻¹)^n = (2^n)⁻¹`.
            simp [one_div]
  -- Rewrite `cubeMeanP` as a constant times the plain sum.
  have hL :
      (∑ x : Fin n → Bool, g x * ∏ i : Fin n, if x i then (1 / 2 : ℝ) else (1 - (1 / 2 : ℝ)))
        = (2 ^ n : ℝ)⁻¹ * ∑ x : Fin n → Bool, g x := by
    classical
    calc
      (∑ x : Fin n → Bool, g x * ∏ i : Fin n, if x i then (1 / 2 : ℝ) else (1 - (1 / 2 : ℝ)))
          = ∑ x : Fin n → Bool, g x * ((2 ^ n : ℝ)⁻¹) := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              rw [hweight x]
      _ = ((2 ^ n : ℝ)⁻¹) * ∑ x : Fin n → Bool, g x := by
              simp [Finset.mul_sum, mul_comm]
      _ = (2 ^ n : ℝ)⁻¹ * ∑ x : Fin n → Bool, g x := by rfl
  rw [hL]
  -- `Boolean.Cube.avg` uses the uniform weight `1 / card`, and `card (Fin n → Bool) = 2^n`.
  simp

end

end SimilarSlices

end Invariance.FKMW
