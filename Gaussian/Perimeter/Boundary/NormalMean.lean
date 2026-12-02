import Gaussian.Perimeter.GaussGreen
import Gaussian.Perimeter.L2
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Gaussian perimeter normal: mean vector and basic bounds

This file provides the core “mean normal” quantities used in the borell.tex Section 6 GMT layer.

The key lemma is a Jensen/triangle-type inequality for the explicit Euclidean norm `l2Norm`:

`‖∫ ν‖₂ ≤ ∫ ‖ν‖₂`,

proved using the dual characterization `‖v‖₂ = sSup {⟪v,w⟫ : ‖w‖₂ ≤ 1}` from `BV/L2.lean`.

We work with the explicit `l2Norm` from `BV/FinitePerimeter.lean`, not with `EuclideanSpace`,
to avoid instance clashes in the BV layer.
-/

namespace Gaussian

open scoped BigOperators
open Filter Real

noncomputable section

namespace BV

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

/-- Coordinatewise integral of an `Rn(n)`-valued map. -/
def integralVec (μ : MeasureTheory.Measure (Rn(n))) (ν : Rn(n) → Rn(n)) : Rn(n) :=
  fun i : Fin n => ∫ x, (ν x) i ∂μ

lemma integralVec_apply (μ : MeasureTheory.Measure (Rn(n))) (ν : Rn(n) → Rn(n)) (i : Fin n) :
    integralVec (n := n) μ ν i = ∫ x, (ν x) i ∂μ :=
  rfl

lemma integrable_coord_mul_of_aestronglyMeasurable_of_integrable_l2Norm
    {μ : MeasureTheory.Measure (Rn(n))} {ν : Rn(n) → Rn(n)} {w : Rn(n)}
    (hν_meas : MeasureTheory.AEStronglyMeasurable ν μ)
    (hν : MeasureTheory.Integrable (fun x => l2Norm (n := n) (ν x)) μ) (i : Fin n) :
    MeasureTheory.Integrable (fun x => (ν x) i * w i) μ := by
  have hcoord_meas : MeasureTheory.AEStronglyMeasurable (fun x => (ν x) i) μ := by
    exact (continuous_apply i).comp_aestronglyMeasurable hν_meas
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun x => (ν x) i * w i) μ :=
    hcoord_meas.mul_const (w i)
  have hbound_int : MeasureTheory.Integrable (fun x => |w i| * l2Norm (n := n) (ν x)) μ := by
    simpa [mul_assoc] using (hν.const_mul |w i|)
  refine MeasureTheory.Integrable.mono (hg := hbound_int) (hf := hmeas) ?_
  refine Filter.Eventually.of_forall ?_
  intro x
  have hx : |(ν x) i| ≤ l2Norm (n := n) (ν x) := abs_coord_le_l2Norm (n := n) (v := ν x) i
  have h0 : 0 ≤ |w i| * l2Norm (n := n) (ν x) :=
    mul_nonneg (abs_nonneg _) (l2Norm_nonneg (n := n) _)
  calc
    ‖(ν x) i * w i‖ = |(ν x) i * w i| := by simp [Real.norm_eq_abs]
    _ = |w i| * |(ν x) i| := by simp [abs_mul, mul_comm, mul_left_comm, mul_assoc]
    _ ≤ |w i| * l2Norm (n := n) (ν x) := by
          exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    _ = ‖|w i| * l2Norm (n := n) (ν x)‖ := by
          rw [Real.norm_eq_abs, abs_of_nonneg h0]

lemma integrable_sum_mul_of_aestronglyMeasurable_of_integrable_l2Norm
    {μ : MeasureTheory.Measure (Rn(n))} {ν : Rn(n) → Rn(n)} {w : Rn(n)}
    (hν_meas : MeasureTheory.AEStronglyMeasurable ν μ)
    (hν : MeasureTheory.Integrable (fun x => l2Norm (n := n) (ν x)) μ) :
    MeasureTheory.Integrable (fun x => ∑ i : Fin n, (ν x) i * w i) μ := by
  classical
  have hterm : ∀ i : Fin n, MeasureTheory.Integrable (fun x => (ν x) i * w i) μ := by
    intro i
    exact integrable_coord_mul_of_aestronglyMeasurable_of_integrable_l2Norm (n := n)
      (μ := μ) (ν := ν) (w := w) hν_meas hν i
  -- Sum over `i`.
  simpa using
    (MeasureTheory.integrable_finsetSum (s := (Finset.univ : Finset (Fin n)))
      (fun i _ => hterm i))

/--
Jensen/triangle inequality for the explicit Euclidean norm `l2Norm`:

`‖∫ ν‖₂ ≤ ∫ ‖ν‖₂`.

The integral on the left is the *coordinatewise* integral `integralVec`.
-/
theorem l2Norm_integralVec_le_integral_l2Norm
    {μ : MeasureTheory.Measure (Rn(n))} {ν : Rn(n) → Rn(n)}
    (hν_meas : MeasureTheory.AEStronglyMeasurable ν μ)
    (hν : MeasureTheory.Integrable (fun x => l2Norm (n := n) (ν x)) μ) :
    l2Norm (n := n) (integralVec (n := n) μ ν) ≤ ∫ x, l2Norm (n := n) (ν x) ∂μ := by
  classical
  -- Use the dual characterization of `l2Norm`.
  have hdual :
      sSup (l2DualSet (n := n) (integralVec (n := n) μ ν)) ≤ ∫ x, l2Norm (n := n) (ν x) ∂μ := by
    refine csSup_le ?_ ?_
    · -- nonempty dual set (contains 0)
      refine ⟨0, ?_⟩
      refine ⟨0, ?_, by simp⟩
      simp [l2Norm]
    · intro t ht
      rcases ht with ⟨w, hw, rfl⟩
      have hint :
          MeasureTheory.Integrable (fun x => ∑ i : Fin n, (ν x) i * w i) μ :=
        integrable_sum_mul_of_aestronglyMeasurable_of_integrable_l2Norm (n := n)
          (μ := μ) (ν := ν) (w := w) hν_meas hν
      have hrew :
          (∑ i : Fin n, (integralVec (n := n) μ ν) i * w i) =
            ∫ x, (∑ i : Fin n, (ν x) i * w i) ∂μ := by
        -- Push the finset sum through the integral, and move constants inside.
        have hterm' : ∀ i : Fin n, MeasureTheory.Integrable (fun x => (ν x) i * w i) μ := by
          intro i
          exact integrable_coord_mul_of_aestronglyMeasurable_of_integrable_l2Norm (n := n)
            (μ := μ) (ν := ν) (w := w) hν_meas hν i
        calc
          (∑ i : Fin n, (integralVec (n := n) μ ν) i * w i)
              = ∑ i : Fin n, (∫ x, (ν x) i ∂μ) * w i := by
                    simp [integralVec]
          _ = ∑ i : Fin n, ∫ x, (ν x) i * w i ∂μ := by
                refine Finset.sum_congr rfl ?_
                intro i _
                -- `∫ (ν_i) * w_i = (∫ ν_i) * w_i`
                simpa [mul_comm, mul_left_comm, mul_assoc] using
                  (MeasureTheory.integral_mul_const (r := w i) (f := fun x => (ν x) i)).symm
          _ = ∫ x, (∑ i : Fin n, (ν x) i * w i) ∂μ := by
                simpa using (MeasureTheory.integral_finsetSum (s := (Finset.univ : Finset (Fin n)))
                  (f := fun i x => (ν x) i * w i) (fun i _ => hterm' i)).symm
      have hpoint :
          (fun x => |∑ i : Fin n, (ν x) i * w i|) ≤ᵐ[μ] fun x => l2Norm (n := n) (ν x) := by
        refine Filter.Eventually.of_forall ?_
        intro x
        exact abs_sum_mul_le_l2Norm (n := n) (v := ν x) (w := w) hw
      have habs :
          |∫ x, (∑ i : Fin n, (ν x) i * w i) ∂μ| ≤ ∫ x, l2Norm (n := n) (ν x) ∂μ := by
        have habs0 :
            |∫ x, (∑ i : Fin n, (ν x) i * w i) ∂μ| ≤
              ∫ x, |∑ i : Fin n, (ν x) i * w i| ∂μ :=
          MeasureTheory.abs_integral_le_integral_abs (f := fun x => ∑ i : Fin n, (ν x) i * w i)
        have habs1 :
            (∫ x, |∑ i : Fin n, (ν x) i * w i| ∂μ) ≤ ∫ x, l2Norm (n := n) (ν x) ∂μ :=
          MeasureTheory.integral_mono_of_nonneg (μ := μ)
            (Filter.Eventually.of_forall (fun x => abs_nonneg _)) hν hpoint
        exact le_trans habs0 habs1
      have hle :
          (∑ i : Fin n, (integralVec (n := n) μ ν) i * w i) ≤ ∫ x, l2Norm (n := n) (ν x) ∂μ := by
        calc
          (∑ i : Fin n, (integralVec (n := n) μ ν) i * w i)
              = ∫ x, (∑ i : Fin n, (ν x) i * w i) ∂μ := by simpa [hrew]
          _ ≤ |∫ x, (∑ i : Fin n, (ν x) i * w i) ∂μ| := le_abs_self _
          _ ≤ ∫ x, l2Norm (n := n) (ν x) ∂μ := habs
      exact hle
  simpa [l2Norm_eq_sSup_l2DualSet (n := n) (integralVec (n := n) μ ν)] using hdual

/--
`l2Norm` bound on the (normalized) mean outward normal for a finite-perimeter set.
-/
theorem l2Norm_gaussianOutwardNormalMean_le_one
    (A : Set (Rn(n))) (hA_meas : MeasurableSet A)
    (hA : HasFiniteGaussianPerimeter (n := n) A)
    (hpos : 0 < (gaussianPerimeterMeasure (n := n) A hA_meas hA) Set.univ) :
    l2Norm (n := n)
        ((1 / ((gaussianPerimeterMeasure (n := n) A hA_meas hA) Set.univ).toReal) •
          (integralVec (n := n)
            (gaussianPerimeterMeasure (n := n) A hA_meas hA)
            (gaussianOutwardNormal (n := n) A hA_meas hA))) ≤ 1 := by
  have hμ_fin : (gaussianPerimeterMeasure (n := n) A hA_meas hA) Set.univ ≠ ⊤ := by
    have hle := gaussianPerimeterMeasure_univ_le_gaussianPerimeter (n := n) (A := A) hA_meas hA
    exact ne_top_of_le_ne_top hA hle
  have hμ_lt_top : (gaussianPerimeterMeasure (n := n) A hA_meas hA) Set.univ < ⊤ :=
    lt_top_iff_ne_top.2 hμ_fin
  -- Register finiteness of the perimeter measure for `integrable_const` lemmas.
  haveI : MeasureTheory.IsFiniteMeasure (gaussianPerimeterMeasure (n := n) A hA_meas hA) :=
    ⟨by simpa using hμ_lt_top⟩
  have hν_meas :
      MeasureTheory.AEStronglyMeasurable
        (gaussianOutwardNormal (n := n) A hA_meas hA)
        (gaussianPerimeterMeasure (n := n) A hA_meas hA) :=
    gaussianOutwardNormal_aestronglyMeasurable (n := n) (A := A) hA_meas hA
  have hν_int :
      MeasureTheory.Integrable
        (fun x : Rn(n) => l2Norm (n := n) (gaussianOutwardNormal (n := n) A hA_meas hA x))
        (gaussianPerimeterMeasure (n := n) A hA_meas hA) := by
    -- `‖ν‖₂ ≤ 1` a.e., so integrate against the constant `1`.
    have hν_meas' :
        MeasureTheory.AEStronglyMeasurable
          (fun x : Rn(n) => l2Norm (n := n) (gaussianOutwardNormal (n := n) A hA_meas hA x))
          (gaussianPerimeterMeasure (n := n) A hA_meas hA) := by
      exact (continuous_l2Norm (n := n)).comp_aestronglyMeasurable hν_meas
    have h1 : MeasureTheory.Integrable (fun _x : Rn(n) => (1 : ℝ))
        (gaussianPerimeterMeasure (n := n) A hA_meas hA) :=
      MeasureTheory.integrable_const (1 : ℝ)
    refine MeasureTheory.Integrable.mono (hg := h1) (hf := hν_meas') ?_
    have hpoint :
        (fun x : Rn(n) =>
            ‖l2Norm (n := n) (gaussianOutwardNormal (n := n) A hA_meas hA x)‖) ≤ᵐ[gaussianPerimeterMeasure (n := n) A hA_meas hA]
          (fun _x => ‖(1 : ℝ)‖) := by
      -- `‖l2Norm ν‖ = l2Norm ν` since it's nonnegative.
      filter_upwards [gaussianOutwardNormal_l2Norm_le_one_ae (n := n) (A := A) hA_meas hA] with x hx
      have hx0 : 0 ≤ l2Norm (n := n) (gaussianOutwardNormal (n := n) A hA_meas hA x) :=
        l2Norm_nonneg (n := n) _
      simpa [Real.norm_eq_abs, abs_of_nonneg hx0] using hx
    exact hpoint
  have hJ :
      l2Norm (n := n)
          (integralVec (n := n)
            (gaussianPerimeterMeasure (n := n) A hA_meas hA)
            (gaussianOutwardNormal (n := n) A hA_meas hA)) ≤
        ∫ x : Rn(n), l2Norm (n := n) (gaussianOutwardNormal (n := n) A hA_meas hA x) ∂
          (gaussianPerimeterMeasure (n := n) A hA_meas hA) :=
    l2Norm_integralVec_le_integral_l2Norm (n := n)
      (μ := gaussianPerimeterMeasure (n := n) A hA_meas hA)
      (ν := gaussianOutwardNormal (n := n) A hA_meas hA) hν_meas hν_int
  have hbound :
      (∫ x : Rn(n), l2Norm (n := n) (gaussianOutwardNormal (n := n) A hA_meas hA x) ∂
          (gaussianPerimeterMeasure (n := n) A hA_meas hA)) ≤
        ((gaussianPerimeterMeasure (n := n) A hA_meas hA) Set.univ).toReal := by
    have hpoint :
        (fun x : Rn(n) => l2Norm (n := n) (gaussianOutwardNormal (n := n) A hA_meas hA x)) ≤ᵐ[gaussianPerimeterMeasure (n := n) A hA_meas hA]
          (fun _x => (1 : ℝ)) := by
      filter_upwards [gaussianOutwardNormal_l2Norm_le_one_ae (n := n) (A := A) hA_meas hA] with x hx
      simpa using hx
    have hInt1 :
        MeasureTheory.Integrable (fun _x : Rn(n) => (1 : ℝ))
          (gaussianPerimeterMeasure (n := n) A hA_meas hA) :=
      MeasureTheory.integrable_const (1 : ℝ)
    have hmono :=
      MeasureTheory.integral_mono_of_nonneg (μ := gaussianPerimeterMeasure (n := n) A hA_meas hA)
        (Filter.Eventually.of_forall (fun x => l2Norm_nonneg (n := n) _)) hInt1 hpoint
    simpa [MeasureTheory.integral_const, MeasureTheory.Measure.real] using hmono
  have hμpos : 0 < ((gaussianPerimeterMeasure (n := n) A hA_meas hA) Set.univ).toReal :=
    ENNReal.toReal_pos hpos.ne' hμ_fin
  have hscale : 0 ≤ (1 / ((gaussianPerimeterMeasure (n := n) A hA_meas hA) Set.univ).toReal) :=
    one_div_nonneg.2 (le_of_lt hμpos)
  calc
    l2Norm (n := n)
        ((1 / ((gaussianPerimeterMeasure (n := n) A hA_meas hA) Set.univ).toReal) •
          (integralVec (n := n)
            (gaussianPerimeterMeasure (n := n) A hA_meas hA)
            (gaussianOutwardNormal (n := n) A hA_meas hA)))
        = (1 / ((gaussianPerimeterMeasure (n := n) A hA_meas hA) Set.univ).toReal) *
            l2Norm (n := n)
              (integralVec (n := n)
                (gaussianPerimeterMeasure (n := n) A hA_meas hA)
                (gaussianOutwardNormal (n := n) A hA_meas hA)) := by
          simpa [smul_eq_mul] using
            (l2Norm_smul (n := n)
              (c := 1 / ((gaussianPerimeterMeasure (n := n) A hA_meas hA) Set.univ).toReal)
              (v := integralVec (n := n)
                (gaussianPerimeterMeasure (n := n) A hA_meas hA)
                (gaussianOutwardNormal (n := n) A hA_meas hA)))
    _ ≤ (1 / ((gaussianPerimeterMeasure (n := n) A hA_meas hA) Set.univ).toReal) *
          ((gaussianPerimeterMeasure (n := n) A hA_meas hA) Set.univ).toReal := by
        refine mul_le_mul_of_nonneg_left ?_ hscale
        exact le_trans hJ hbound
    _ = 1 := by
        field_simp [hμpos.ne']

end BV

end

end Gaussian
