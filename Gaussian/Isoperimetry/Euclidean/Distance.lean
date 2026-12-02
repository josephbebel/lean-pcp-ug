import Mathlib.Probability.Distributions.Gaussian.Real
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n : ℕ}

/-!
# Euclidean distance and the Gaussian measure on `EuclideanSpace`

Formulas for the Euclidean distance on `EuclideanSpace ℝ (Fin n)` (`dist x y = √(∑ᵢ (xᵢ - yᵢ)²)`,
and `dist x (x - d • v) = |d|` for a unit vector `v`), the standard Gaussian measure
`gaussianPiEuclidean n` on this space, and the linear functional `x ↦ ∑ᵢ vᵢ xᵢ`.
-/

/-- For EuclideanSpace, `dist x y = √(∑ᵢ (xᵢ - yᵢ)²)`. -/
lemma euclideanSpace_dist_eq_sqrt_sum_sq {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    dist x y = Real.sqrt (∑ i, (x i - y i)^2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  -- dist (x i) (y i) = |x i - y i| for reals, and |·|² = (·)²
  rw [Real.dist_eq, sq_abs]

/-- For EuclideanSpace, if `y = x - d • v` with `∑ vᵢ² = 1`, then `dist x y = |d|`. -/
lemma euclideanSpace_dist_smul_unit {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (v : Fin n → ℝ) (hv : ∑ i, (v i)^2 = 1) (d : ℝ) :
    dist x (x - d • (WithLp.toLp 2 v)) = |d| := by
  rw [euclideanSpace_dist_eq_sqrt_sum_sq]
  -- x i - (x - d • v) i = x i - x i + d * v i = d * v i
  have h_diff : ∀ i, x i - (x - d • (WithLp.toLp 2 v)) i = d * v i := fun i => by
    have h1 : (x - d • (WithLp.toLp 2 v)) i = x i - d * v i := by
      simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [h1]; ring
  simp_rw [h_diff]
  have h_sum : ∑ i, (d * v i)^2 = d^2 * ∑ i, (v i)^2 := by
    rw [Finset.mul_sum]
    congr 1; ext i; ring
  rw [h_sum, hv, mul_one, Real.sqrt_sq_eq_abs]

/-- The standard n-dimensional Gaussian on EuclideanSpace, obtained by pushing forward
the product Gaussian via the canonical equivalence. -/
noncomputable def gaussianPiEuclidean (n : ℕ) : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)) :=
  (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)).map
    (MeasurableEquiv.toLp 2 (Fin n → ℝ))

/-- The linear functional on EuclideanSpace: `⟨v, x⟩ = ∑ᵢ vᵢ xᵢ`. -/
noncomputable def linearFunctionalEuc {n : ℕ} (v : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, v i * (WithLp.ofLp x i)
  map_add' x y := by
    simp only [WithLp.ofLp_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    congr 1; ext i; ring

/-- The linear functional on EuclideanSpace is measurable. -/
lemma linearFunctionalEuc_measurable {n : ℕ} (v : Fin n → ℝ) :
    Measurable (linearFunctionalEuc v) := by
  simp only [linearFunctionalEuc, LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.mul ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin n → ℝ)))

end Gaussian
