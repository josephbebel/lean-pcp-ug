import Gaussian.Isoperimetry.Euclidean.Space
import Gaussian.Isoperimetry.Euclidean.OUMean
import Gaussian.NoiseStability.One
open Finset

/-!
# Euclidean Ornstein–Uhlenbeck semigroup

The Ornstein–Uhlenbeck semigroup `ornsteinUhlenbeckEuc` on `GaussianSpaceEuc n`, transported from
the coordinate semigroup `ornsteinUhlenbeck'` on `Fin n → ℝ`, with `P_0 = id` and invariance of
the Gaussian integral.
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

open Classical

/-! #### Ornstein–Uhlenbeck smoothing on `GaussianSpaceEuc` -/

/-- The Ornstein–Uhlenbeck semigroup `P_t` on `GaussianSpaceEuc n`.

It is `ornsteinUhlenbeck'` on the coordinate model `Fin n → ℝ`, transported through the `WithLp`
identification, so that facts about `ornsteinUhlenbeck'` apply after unfolding. -/
noncomputable def ornsteinUhlenbeckEuc (n : ℕ) (t : ℝ) (f : GaussianSpaceEuc n → ℝ) :
    GaussianSpaceEuc n → ℝ :=
  fun x => ornsteinUhlenbeck' n t (fun y : Fin n → ℝ => f (WithLp.toLp 2 y)) x.ofLp

/-- At `t = 0`, the Ornstein–Uhlenbeck semigroup is the identity. -/
lemma ornsteinUhlenbeckEuc_zero {n : ℕ} (f : GaussianSpaceEuc n → ℝ) :
    ornsteinUhlenbeckEuc n 0 f = f := by
  ext x
  simp only [ornsteinUhlenbeckEuc, ornsteinUhlenbeck', neg_zero, Real.exp_zero]
  rw [gaussianNoiseOp_one]

/-- For `t ≥ 0` and `f` integrable for the Gaussian measure, `∫ P_t f dγ = ∫ f dγ`. -/
lemma ornsteinUhlenbeckEuc_preserves_integral {n : ℕ} (f : GaussianSpaceEuc n → ℝ) (t : ℝ)
    (ht : 0 ≤ t)
    (hf_int : MeasureTheory.Integrable f (gaussianMeasureEuc n)) :
    (∫ x, ornsteinUhlenbeckEuc n t f x ∂gaussianMeasureEuc n) =
      ∫ x, f x ∂gaussianMeasureEuc n := by
  let g : (Fin n → ℝ) → ℝ := fun y => f (euclideanToCoord n y)
  have hg_int : MeasureTheory.Integrable g (coordinateGaussian n) := by
    rw [gaussianMeasureEuc_eq_map] at hf_int
    exact hf_int.comp_measurable (euclideanToCoord n).measurable
  have h_rhs : ∫ x, f x ∂gaussianMeasureEuc n = ∫ y, g y ∂coordinateGaussian n := by
    rw [gaussianMeasureEuc_eq_map]
    exact MeasureTheory.integral_map_equiv (euclideanToCoord n) f
  have h_lhs : ∫ x, ornsteinUhlenbeckEuc n t f x ∂gaussianMeasureEuc n =
      ∫ y, ornsteinUhlenbeck' n t g y ∂coordinateGaussian n := by
    rw [gaussianMeasureEuc_eq_map]
    simp only [MeasureTheory.integral_map_equiv (euclideanToCoord n), ornsteinUhlenbeckEuc, g]
    rfl
  rw [h_lhs, h_rhs]
  exact ornsteinUhlenbeck'_preserves_mean g hg_int t ht

end Gaussian
