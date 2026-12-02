import Gaussian.Perimeter.Boundary.NormalMean

/-!
# Gaussian boundary normal energy (finite perimeter sets)

This file defines the normal variance energy used in the per-level boundary estimates.

For a finite-perimeter set `A`, we have a canonical Gaussian perimeter measure `μ_A` and outward
normal `ν_A` (from `GaussGreen.lean`). The paper’s per-level arguments control quantities of the
form

`∫ ‖ν_A(x) - a‖² dμ_A(x)`

where `a` is typically the (normalized) mean normal.

We keep everything in the explicit `l2Norm` API to avoid `EuclideanSpace` instance issues.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

namespace BV

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

/-- The (unnormalized) mean normal vector `∫ ν_A dμ_A`, as a vector in `ℝⁿ`. -/
def gaussianNormalMeanVec
    (A : Set (Rn(n))) (hA_meas : MeasurableSet A) (hA : HasFiniteGaussianPerimeter (n := n) A) :
    Rn(n) :=
  integralVec (n := n)
    (gaussianPerimeterMeasure (n := n) A hA_meas hA)
    (gaussianOutwardNormal (n := n) A hA_meas hA)

lemma gaussianNormalMeanVec_apply
    (A : Set (Rn(n))) (hA_meas : MeasurableSet A) (hA : HasFiniteGaussianPerimeter (n := n) A)
    (i : Fin n) :
    gaussianNormalMeanVec (n := n) A hA_meas hA i =
      ∫ x, (gaussianOutwardNormal (n := n) A hA_meas hA x) i ∂
        gaussianPerimeterMeasure (n := n) A hA_meas hA :=
  rfl

/-- The total mass `μ_A(univ)` of the Gaussian perimeter measure. -/
def gaussianPerimeterMass
    (A : Set (Rn(n))) (hA_meas : MeasurableSet A) (hA : HasFiniteGaussianPerimeter (n := n) A) :
    ENNReal :=
  (gaussianPerimeterMeasure (n := n) A hA_meas hA) Set.univ

lemma gaussianPerimeterMass_ne_top
    (A : Set (Rn(n))) (hA_meas : MeasurableSet A) (hA : HasFiniteGaussianPerimeter (n := n) A) :
    gaussianPerimeterMass (n := n) A hA_meas hA ≠ ⊤ := by
  have hle := gaussianPerimeterMeasure_univ_le_gaussianPerimeter (n := n) (A := A) hA_meas hA
  exact ne_top_of_le_ne_top hA hle

lemma gaussianPerimeterMass_toReal_nonneg
    (A : Set (Rn(n))) (hA_meas : MeasurableSet A) (hA : HasFiniteGaussianPerimeter (n := n) A) :
    0 ≤ (gaussianPerimeterMass (n := n) A hA_meas hA).toReal := by
  exact ENNReal.toReal_nonneg

/-- The normalized mean normal vector `(1/μ_A(univ)) ∫ ν_A dμ_A`. -/
def gaussianNormalMean
    (A : Set (Rn(n))) (hA_meas : MeasurableSet A) (hA : HasFiniteGaussianPerimeter (n := n) A) :
    Rn(n) :=
  ((1 / (gaussianPerimeterMass (n := n) A hA_meas hA).toReal) : ℝ) •
    gaussianNormalMeanVec (n := n) A hA_meas hA

lemma l2Norm_gaussianNormalMean_le_one
    (A : Set (Rn(n))) (hA_meas : MeasurableSet A) (hA : HasFiniteGaussianPerimeter (n := n) A)
    (hpos : 0 < gaussianPerimeterMass (n := n) A hA_meas hA) :
    l2Norm (n := n) (gaussianNormalMean (n := n) A hA_meas hA) ≤ 1 := by
  -- This is exactly `l2Norm_gaussianOutwardNormalMean_le_one` from `NormalMean.lean`.
  simpa [gaussianPerimeterMass, gaussianNormalMean, gaussianNormalMeanVec] using
    (l2Norm_gaussianOutwardNormalMean_le_one (n := n) (A := A) hA_meas hA hpos)

/-!
## Normal variance energy

Define `E(A) = ∫ ‖ν_A(x) - a‖₂² dμ_A(x)` for the canonical choice `a := gaussianNormalMean`.
-/

/-- Pointwise normal deviation vector `ν_A(x) - a`. -/
def gaussianNormalDeviation
    (A : Set (Rn(n))) (hA_meas : MeasurableSet A) (hA : HasFiniteGaussianPerimeter (n := n) A) :
    Rn(n) → Rn(n) :=
  fun x => fun i => (gaussianOutwardNormal (n := n) A hA_meas hA x) i -
    (gaussianNormalMean (n := n) A hA_meas hA) i

lemma l2Norm_gaussianNormalDeviation_le_two_ae
    (A : Set (Rn(n))) (hA_meas : MeasurableSet A) (hA : HasFiniteGaussianPerimeter (n := n) A)
    (hpos : 0 < gaussianPerimeterMass (n := n) A hA_meas hA) :
    (∀ᵐ x ∂gaussianPerimeterMeasure (n := n) A hA_meas hA,
      l2Norm (n := n) (gaussianNormalDeviation (n := n) A hA_meas hA x) ≤ 2) := by
  have hmean : l2Norm (n := n) (gaussianNormalMean (n := n) A hA_meas hA) ≤ 1 :=
    l2Norm_gaussianNormalMean_le_one (n := n) (A := A) hA_meas hA hpos
  filter_upwards [gaussianOutwardNormal_l2Norm_le_one_ae (n := n) (A := A) hA_meas hA] with x hx
  -- `‖ν - a‖₂ ≤ ‖ν‖₂ + ‖a‖₂ ≤ 1 + 1`.
  have hdev :
      gaussianNormalDeviation (n := n) A hA_meas hA x =
        (gaussianOutwardNormal (n := n) A hA_meas hA x) + (-gaussianNormalMean (n := n) A hA_meas hA) := by
    funext i
    simp [gaussianNormalDeviation, sub_eq_add_neg]
  have htri :
      l2Norm (n := n) (gaussianNormalDeviation (n := n) A hA_meas hA x) ≤
        l2Norm (n := n) (gaussianOutwardNormal (n := n) A hA_meas hA x) +
          l2Norm (n := n) (-gaussianNormalMean (n := n) A hA_meas hA) := by
    simpa [hdev] using
      (l2Norm_add_le (n := n)
        (v := gaussianOutwardNormal (n := n) A hA_meas hA x)
        (w := -gaussianNormalMean (n := n) A hA_meas hA))
  have hmean' : l2Norm (n := n) (-gaussianNormalMean (n := n) A hA_meas hA) ≤ 1 := by
    simpa [l2Norm_neg] using hmean
  have : l2Norm (n := n) (gaussianNormalDeviation (n := n) A hA_meas hA x) ≤ 2 := by
    have hsum :
        l2Norm (n := n) (gaussianOutwardNormal (n := n) A hA_meas hA x) +
            l2Norm (n := n) (-gaussianNormalMean (n := n) A hA_meas hA) ≤ 2 := by
      linarith [hx, hmean']
    exact le_trans htri hsum
  exact this

/-- Normal variance energy `∫ ‖ν_A(x) - a‖₂² dμ_A(x)` for the canonical mean `a`. -/
def gaussianNormalVarEnergy
    (A : Set (Rn(n))) (hA_meas : MeasurableSet A) (hA : HasFiniteGaussianPerimeter (n := n) A) :
    ℝ :=
  ∫ x, (l2Norm (n := n) (gaussianNormalDeviation (n := n) A hA_meas hA x)) ^ 2 ∂
    gaussianPerimeterMeasure (n := n) A hA_meas hA

lemma gaussianNormalVarEnergy_nonneg
    (A : Set (Rn(n))) (hA_meas : MeasurableSet A) (hA : HasFiniteGaussianPerimeter (n := n) A) :
    0 ≤ gaussianNormalVarEnergy (n := n) A hA_meas hA := by
  unfold gaussianNormalVarEnergy
  refine MeasureTheory.integral_nonneg ?_
  intro x
  exact sq_nonneg _

lemma gaussianNormalVarEnergy_le_four_mul_gaussianPerimeterMass_toReal
    (A : Set (Rn(n))) (hA_meas : MeasurableSet A) (hA : HasFiniteGaussianPerimeter (n := n) A)
    (hpos : 0 < gaussianPerimeterMass (n := n) A hA_meas hA) :
    gaussianNormalVarEnergy (n := n) A hA_meas hA ≤
      4 * (gaussianPerimeterMass (n := n) A hA_meas hA).toReal := by
  -- `‖ν-a‖₂ ≤ 2` μ-a.e., so square ≤ 4 and integrate.
  have hbound :
      (fun x : Rn(n) =>
          (l2Norm (n := n) (gaussianNormalDeviation (n := n) A hA_meas hA x)) ^ 2) ≤ᵐ[
          gaussianPerimeterMeasure (n := n) A hA_meas hA]
        fun _x : Rn(n) => (4 : ℝ) := by
    filter_upwards [l2Norm_gaussianNormalDeviation_le_two_ae (n := n) (A := A) hA_meas hA hpos] with x hx
    have hx0 : 0 ≤ l2Norm (n := n) (gaussianNormalDeviation (n := n) A hA_meas hA x) :=
      l2Norm_nonneg (n := n) _
    have : (l2Norm (n := n) (gaussianNormalDeviation (n := n) A hA_meas hA x)) ^ 2 ≤ 4 := by
      -- `0 ≤ z ≤ 2` implies `z^2 ≤ 4`.
      nlinarith [hx, hx0]
    simpa using this
  have hμ_fin : gaussianPerimeterMass (n := n) A hA_meas hA < ⊤ :=
    lt_top_iff_ne_top.2 (gaussianPerimeterMass_ne_top (n := n) (A := A) hA_meas hA)
  haveI : MeasureTheory.IsFiniteMeasure (gaussianPerimeterMeasure (n := n) A hA_meas hA) :=
    ⟨by simpa [gaussianPerimeterMass] using hμ_fin⟩
  have hInt :
      MeasureTheory.Integrable (fun _x : Rn(n) => (4 : ℝ))
        (gaussianPerimeterMeasure (n := n) A hA_meas hA) :=
    MeasureTheory.integrable_const 4
  have hmono :=
    MeasureTheory.integral_mono_of_nonneg (μ := gaussianPerimeterMeasure (n := n) A hA_meas hA)
      (Filter.Eventually.of_forall (fun x => sq_nonneg _)) hInt hbound
  -- simplify `∫ 4 dμ`.
  simpa [gaussianNormalVarEnergy, gaussianPerimeterMass, MeasureTheory.integral_const,
    MeasureTheory.Measure.real, mul_comm, mul_left_comm, mul_assoc] using hmono

end BV

end

end Gaussian
