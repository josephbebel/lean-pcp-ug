import Gaussian.RobustBorell.Epigraph.ToCDF

/-!
# Complementing an affine-CDF function

This file proves `1 - Φ(⟨a,x⟩ - b) = Φ(⟨-a,x⟩ - (-b))`, i.e.
`cdfAffine (-a) (-b) = 1 - cdfAffine a b` (`cdfAffine_neg`), and the resulting invariance of the
Gaussian `L¹` distance, `‖(1-f) - cdfAffine (-a) (-b)‖₁ = ‖f - cdfAffine a b‖₁`. The epigraph
argument uses these when it passes to complements.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

lemma cdfAffine_neg (a : Fin n → ℝ) (b : ℝ) :
    cdfAffine (n := n) (-a) (-b) = fun x => 1 - cdfAffine (n := n) a b x := by
  classical
  funext x
  set S : ℝ := ∑ i : Fin n, a i * x i with hS
  have hSneg : (∑ i : Fin n, (-a i) * x i) = -S := by
    simp [hS, Finset.sum_neg_distrib]
  have harg : (∑ i : Fin n, (-a i) * x i - (-b)) = -(S - b) := by
    simp [sub_eq_add_neg]
    ring
  -- `Φ(-t) = 1 - Φ(t)` with `-S + b = -(S - b)`
  simp only [cdfAffine, hSneg, Pi.neg_apply, sub_neg_eq_add]
  have heq : -S + b = -(S - b) := by ring
  rw [heq, stdNormalCDF_neg]

lemma gaussianL1Distance'_one_sub_cdfAffine_neg
    (f : (Fin n → ℝ) → ℝ) (a : Fin n → ℝ) (b : ℝ) :
    gaussianL1Distance' n (fun x => 1 - f x) (cdfAffine (n := n) (-a) (-b)) =
      gaussianL1Distance' n f (cdfAffine (n := n) a b) := by
  classical
  -- Pointwise: `|(1-f) - (1-g)| = |f-g|`.
  simp [gaussianL1Distance']
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards with x
  have h1 :
      (1 - f x) - cdfAffine (n := n) (-a) (-b) x =
        cdfAffine (n := n) a b x - f x := by
    -- Expand `cdfAffine (-a) (-b) = 1 - cdfAffine a b`.
    simp [cdfAffine_neg (n := n) a b]
  simp [h1, abs_sub_comm]

end

end Gaussian.RobustBorell
