import Gaussian.Perimeter.Basic
import Gaussian.Perimeter.GaussGreenFromCoord

/-!
# Gaussian Gauss–Green formula for sets of finite perimeter

For a measurable set `A ⊆ ℝⁿ` of finite Gaussian perimeter, this file represents the boundary
functional `∫ 1_A · div_γ F dγ` (`gaussianBoundaryFunctional`) as a boundary integral
`∫ ⟨ν, F⟩ dμ_A` against a perimeter measure `μ_A` with total mass at most the Gaussian perimeter
of `A` and a normal field `ν` of Euclidean norm at most one `μ_A`-a.e. (`gaussian_gauss_green`).
Mossel–Neeman, *Robust optimality of Gaussian noise stability*, use this representation of
boundary terms in their proof of the robust Borell inequality.

The measure and normal are obtained from the existence theorem
`exists_gaussianPerimeterMeasure_and_normal`, which combines the coordinate representation
`exists_coord_signedMeasure_of_finitePerimeter_totalVariation` with the polar decomposition
`exists_gaussianPerimeterMeasure_and_normal_of_coord_signedMeasures`.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-!
## Perimeter measure and normal

`gaussianPerimeterMeasure` and `gaussianOutwardNormal` are chosen with `Classical.choose` from
`exists_gaussianPerimeterMeasure_and_normal`; the lemmas below record the properties that theorem
guarantees.
-/

local notation3 "γn" =>
  (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))

/-- Existence of a perimeter measure and normal for a measurable set `A` of finite Gaussian
perimeter: there are a measure `μ` and an a.e.-strongly measurable field `ν` with
`∫ 1_A · div_γ F dγ = ∫ ⟨ν, F⟩ dμ` for every test field `F`, `‖ν‖₂ ≤ 1` `μ`-a.e., and
`μ s ≤ Per_γ(A)` for every measurable `s`. -/
theorem exists_gaussianPerimeterMeasure_and_normal (A : Set (Fin n → ℝ))
    (hA_meas : MeasurableSet A)
    (hA : HasFiniteGaussianPerimeter (n := n) A) :
    ∃ (μ : MeasureTheory.Measure (Fin n → ℝ)) (ν : (Fin n → ℝ) → (Fin n → ℝ)),
      (∀ F : GaussianTestField n,
          gaussianBoundaryFunctional (n := n) (A := A)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) =
            ∫ x, (∑ i : Fin n, (ν x) i * (F x) i) ∂μ) ∧
        MeasureTheory.AEStronglyMeasurable ν μ ∧
        (∀ᵐ x ∂μ, l2Norm (n := n) (ν x) ≤ 1) ∧
        (∀ s : Set (Fin n → ℝ), MeasurableSet s → μ s ≤ gaussianPerimeter (n := n) A) := by
  classical
  -- Coordinatewise representation by signed measures, then polar decomposition
  -- (`exists_gaussianPerimeterMeasure_and_normal_of_coord_signedMeasures`).
  have hcoord :
      ∀ i : Fin n,
        ∃ (μ : MeasureTheory.Measure (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ),
          (∀ φ : C1cScalar n,
              coordDistDeriv (n := n) (A := A) i φ =
                ∫ x : Fin n → ℝ, (φ x) * (g x) ∂μ) ∧
            (∀ᵐ x ∂μ, |g x| ≤ 1) ∧
            MeasureTheory.AEStronglyMeasurable g μ ∧
            MeasureTheory.Measure.Regular μ ∧
            (∀ s : Set (Fin n → ℝ), MeasurableSet s → μ s ≤ gaussianPerimeter (n := n) A) := by
    intro i
    simpa using
      (exists_coord_signedMeasure_of_finitePerimeter_totalVariation
        (n := n) (A := A) hA_meas (i := i) (hfin := hA))
  exact
    exists_gaussianPerimeterMeasure_and_normal_of_coord_signedMeasures
      (n := n) (A := A) hA_meas hA hcoord

/-- The perimeter measure of `A`, chosen from `exists_gaussianPerimeterMeasure_and_normal`. -/
def gaussianPerimeterMeasure (A : Set (Fin n → ℝ))
    (hA_meas : MeasurableSet A) (hA : HasFiniteGaussianPerimeter (n := n) A) :
    MeasureTheory.Measure (Fin n → ℝ) :=
  Classical.choose (exists_gaussianPerimeterMeasure_and_normal (n := n) A hA_meas hA)

/-- The measure-theoretic normal of `A`, chosen from
`exists_gaussianPerimeterMeasure_and_normal`; its Euclidean norm is at most one a.e. for
`gaussianPerimeterMeasure A`. -/
def gaussianOutwardNormal (A : Set (Fin n → ℝ))
    (hA_meas : MeasurableSet A) (hA : HasFiniteGaussianPerimeter (n := n) A) :
    (Fin n → ℝ) → (Fin n → ℝ) :=
  Classical.choose (Classical.choose_spec (exists_gaussianPerimeterMeasure_and_normal (n := n) A hA_meas hA))

lemma gaussianOutwardNormal_aestronglyMeasurable (A : Set (Fin n → ℝ))
    (hA_meas : MeasurableSet A) (hA : HasFiniteGaussianPerimeter (n := n) A) :
    MeasureTheory.AEStronglyMeasurable (gaussianOutwardNormal (n := n) A hA_meas hA)
      (gaussianPerimeterMeasure (n := n) A hA_meas hA) := by
  classical
  simpa [gaussianPerimeterMeasure, gaussianOutwardNormal] using
    (Classical.choose_spec (Classical.choose_spec
      (exists_gaussianPerimeterMeasure_and_normal (n := n) A hA_meas hA))).2.1

lemma gaussianOutwardNormal_l2Norm_le_one_ae (A : Set (Fin n → ℝ))
    (hA_meas : MeasurableSet A) (hA : HasFiniteGaussianPerimeter (n := n) A) :
    (∀ᵐ x ∂gaussianPerimeterMeasure (n := n) A hA_meas hA,
      l2Norm (n := n) (gaussianOutwardNormal (n := n) A hA_meas hA x) ≤ 1) := by
  classical
  simpa [gaussianPerimeterMeasure, gaussianOutwardNormal] using
    (Classical.choose_spec (Classical.choose_spec
      (exists_gaussianPerimeterMeasure_and_normal (n := n) A hA_meas hA))).2.2.1

lemma gaussianOutwardNormal_norm_le_one_ae (A : Set (Fin n → ℝ))
    (hA_meas : MeasurableSet A) (hA : HasFiniteGaussianPerimeter (n := n) A) :
    (∀ᵐ x ∂gaussianPerimeterMeasure (n := n) A hA_meas hA,
      ‖gaussianOutwardNormal (n := n) A hA_meas hA x‖ ≤ 1) := by
  classical
  -- From `‖ν‖₂ ≤ 1` a.e. and `‖v‖∞ ≤ ‖v‖₂`.
  filter_upwards [gaussianOutwardNormal_l2Norm_le_one_ae (n := n) (A := A) hA_meas hA] with x hx
  have hsupi : ‖gaussianOutwardNormal (n := n) A hA_meas hA x‖ ≤
      l2Norm (n := n) (gaussianOutwardNormal (n := n) A hA_meas hA x) := by
    classical
    have h0 :
        0 ≤ l2Norm (n := n) (gaussianOutwardNormal (n := n) A hA_meas hA x) := by
      simp [l2Norm]
    refine (pi_norm_le_iff_of_nonneg (r := l2Norm (n := n) (gaussianOutwardNormal (n := n) A hA_meas hA x)) h0).2 ?_
    intro i
    simpa [Real.norm_eq_abs] using
      (abs_coord_le_l2Norm (n := n) (v := gaussianOutwardNormal (n := n) A hA_meas hA x) i)
  exact hsupi.trans hx

lemma gaussianBoundaryFunctional_eq_integral_normal (A : Set (Fin n → ℝ))
    (hA_meas : MeasurableSet A) (hA : HasFiniteGaussianPerimeter (n := n) A) (F : GaussianTestField n) :
    gaussianBoundaryFunctional (n := n) (A := A)
        (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) =
      ∫ x, (∑ i : Fin n, (gaussianOutwardNormal (n := n) A hA_meas hA x) i * (F x) i) ∂
        gaussianPerimeterMeasure (n := n) A hA_meas hA := by
  classical
  simpa [gaussianPerimeterMeasure, gaussianOutwardNormal] using
    (Classical.choose_spec (Classical.choose_spec
      (exists_gaussianPerimeterMeasure_and_normal (n := n) A hA_meas hA))).1 F

lemma gaussianPerimeterMeasure_le_gaussianPerimeter (A : Set (Fin n → ℝ))
    (hA_meas : MeasurableSet A) (hA : HasFiniteGaussianPerimeter (n := n) A) (s : Set (Fin n → ℝ))
    (hs : MeasurableSet s) :
    gaussianPerimeterMeasure (n := n) A hA_meas hA s ≤ gaussianPerimeter (n := n) A := by
  classical
  simpa [gaussianPerimeterMeasure] using
    (Classical.choose_spec (Classical.choose_spec
      (exists_gaussianPerimeterMeasure_and_normal (n := n) A hA_meas hA))).2.2.2 s hs

lemma gaussianPerimeterMeasure_univ_le_gaussianPerimeter (A : Set (Fin n → ℝ))
    (hA_meas : MeasurableSet A) (hA : HasFiniteGaussianPerimeter (n := n) A) :
    gaussianPerimeterMeasure (n := n) A hA_meas hA Set.univ ≤ gaussianPerimeter (n := n) A :=
  gaussianPerimeterMeasure_le_gaussianPerimeter (n := n) (A := A) hA_meas hA Set.univ MeasurableSet.univ

/-- Gaussian Gauss–Green formula: for a measurable set `A` of finite Gaussian perimeter and every
test field `F`, `∫ 1_A · div_γ F dγ = ∫ ⟨ν_A, F⟩ dμ_A`, where `μ_A = gaussianPerimeterMeasure A`
and `ν_A = gaussianOutwardNormal A`. -/
theorem gaussian_gauss_green
    (A : Set (Fin n → ℝ))
    (hA_meas : MeasurableSet A) (hA : HasFiniteGaussianPerimeter (n := n) A)
    (F : GaussianTestField n) :
    gaussianBoundaryFunctional (n := n) (A := A) (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) =
      ∫ x, (∑ i : Fin n, (gaussianOutwardNormal (n := n) A hA_meas hA x) i * (F x) i) ∂
        gaussianPerimeterMeasure (n := n) A hA_meas hA := by
  simpa [gaussianPerimeterMeasure, gaussianOutwardNormal] using
    gaussianBoundaryFunctional_eq_integral_normal (n := n) (A := A) hA_meas hA F

namespace BV

local notation3 "Rn(" n ")" => (Fin n → ℝ)

/-- The boundary integral `∫ ⟨ν_A, F⟩ dμ_A` of a test field `F` against the chosen perimeter
measure and normal of a finite-perimeter set `A`. By `gaussian_gauss_green` it equals
`gaussianBoundaryFunctional A F`. -/
def boundaryNormalIntegral
    (A : Set (Rn(n))) (hA_meas : MeasurableSet A) (hA : HasFiniteGaussianPerimeter (n := n) A)
    (F : GaussianTestField n) : ℝ :=
  ∫ x, (∑ i : Fin n, (gaussianOutwardNormal (n := n) A hA_meas hA x) i * (F x) i) ∂
    gaussianPerimeterMeasure (n := n) A hA_meas hA

lemma boundaryNormalIntegral_eq_gaussianBoundaryFunctional
    (A : Set (Rn(n))) (hA_meas : MeasurableSet A) (hA : HasFiniteGaussianPerimeter (n := n) A)
    (F : GaussianTestField n) :
    boundaryNormalIntegral (n := n) A hA_meas hA F =
      gaussianBoundaryFunctional (n := n) (A := A) (F := (F : (Rn(n)) → (Rn(n)))) := by
  simp [Gaussian.BV.boundaryNormalIntegral, gaussian_gauss_green (n := n) (A := A) hA_meas hA F]

lemma abs_boundaryNormalIntegral_eq_abs_gaussianBoundaryFunctional
    (A : Set (Rn(n))) (hA_meas : MeasurableSet A) (hA : HasFiniteGaussianPerimeter (n := n) A)
    (F : GaussianTestField n) :
    |boundaryNormalIntegral (n := n) A hA_meas hA F| =
      |gaussianBoundaryFunctional (n := n) (A := A) (F := (F : (Rn(n)) → (Rn(n))))| := by
  simp [boundaryNormalIntegral_eq_gaussianBoundaryFunctional (n := n) (A := A) hA_meas hA F]

end BV

end

end Gaussian
