import Gaussian.Perimeter.L2
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integral form of the triangle inequality for the Euclidean norm

This file proves `‖∫_s f dμ‖₂ ≤ ∫_s ‖f‖₂ dμ` for `f : α → Fin n → ℝ`
(`BV.sqrt_sum_sq_setIntegral_le_setIntegral_l2Norm`), where the Euclidean norm is the explicit
`l2Norm` (`Real.sqrt (∑ i, (v i)^2)`) rather than mathlib's sup norm on `Fin n → ℝ`. It is used to
bound the total variation of a vector measure given by a density
(`variationPre_withDensityᵥ_le_ofReal_integral_l2Norm`).

The proof writes the Euclidean norm as the supremum of `⟨v, w⟩` over `‖w‖₂ ≤ 1` (the duality set
`l2DualSet` of `Gaussian.Perimeter.L2`) and bounds each such pairing by Cauchy–Schwarz under the
integral.
-/

namespace Gaussian

open scoped BigOperators
open _root_.MeasureTheory

noncomputable section

namespace BV

variable {α : Type*} [MeasurableSpace α]
variable {n : ℕ}
/-- Integral triangle inequality for the Euclidean norm: if the coordinates of `f` are
a.e.-strongly measurable and `‖f‖₂` is integrable on `s`, then
`√(∑ᵢ (∫_s fᵢ dμ)²) ≤ ∫_s ‖f‖₂ dμ`. -/

theorem sqrt_sum_sq_setIntegral_le_setIntegral_l2Norm
    (μ : Measure α) (f : α → (Fin n → ℝ)) {s : Set α}
    (hf_meas : ∀ i : Fin n, AEStronglyMeasurable (fun x => (f x) i) (μ.restrict s))
    (hf : Integrable (fun x => l2Norm (n := n) (f x)) (μ.restrict s)) :
    Real.sqrt (∑ i : Fin n, ((∫ x in s, (f x) i ∂μ) : ℝ) ^ 2) ≤
      ∫ x in s, l2Norm (n := n) (f x) ∂μ := by
  classical
  -- Rewrite the left-hand side via ℓ2-duality.
  have hsup :
      sSup (l2DualSet (n := n) (fun i => (∫ x in s, (f x) i ∂μ))) ≤
        ∫ x in s, l2Norm (n := n) (f x) ∂μ := by
    -- The dual set is nonempty (contains `0`).
    have hne :
        (l2DualSet (n := n) (fun i => (∫ x in s, (f x) i ∂μ))).Nonempty := by
      refine ⟨0, ?_⟩
      refine ⟨0, ?_, by simp⟩
      simp [l2Norm]

    -- Upper bound each element of the dual set by the integral of `‖f‖₂`.
    refine csSup_le hne ?_
    intro t ht
    rcases ht with ⟨w, hw, rfl⟩

    -- Reduce to a pointwise Cauchy–Schwarz bound inside the integral.
    have hpoint :
        (fun x => |∑ i : Fin n, (f x) i * w i|) ≤ᵐ[μ.restrict s]
          fun x => l2Norm (n := n) (f x) := by
      filter_upwards [] with x
      have hcs :
          |∑ i : Fin n, (f x) i * w i| ≤
            l2Norm (n := n) (f x) * l2Norm (n := n) w :=
        abs_sum_mul_le_l2Norm_mul_l2Norm (n := n) (v := f x) (w := w)
      have hnonneg : 0 ≤ l2Norm (n := n) (f x) := by simp [l2Norm]
      have hw' : l2Norm (n := n) w ≤ 1 := hw
      have : l2Norm (n := n) (f x) * l2Norm (n := n) w ≤ l2Norm (n := n) (f x) := by
        nlinarith
      exact hcs.trans this

    have hdot_meas :
        AEStronglyMeasurable (fun x => ∑ i : Fin n, (f x) i * w i) (μ.restrict s) := by
      have hsum :
          AEStronglyMeasurable (∑ i : Fin n, fun x => (f x) i * w i) (μ.restrict s) := by
        exact
          Finset.aestronglyMeasurable_sum (s := (Finset.univ : Finset (Fin n)))
            (f := fun i x => (f x) i * w i) (fun i _hi => by
              have hfi : AEStronglyMeasurable (fun x => (f x) i) (μ.restrict s) := hf_meas i
              simpa [mul_assoc, mul_left_comm, mul_comm] using hfi.mul_const (w i))
      have hEq : (∑ i : Fin n, fun x => (f x) i * w i) = fun x => ∑ i : Fin n, (f x) i * w i := by
        funext x
        simp
      simpa [hEq] using hsum

    have hdot_int_abs :
        Integrable (fun x => |∑ i : Fin n, (f x) i * w i|) (μ.restrict s) := by
      have hmeasAbs : AEStronglyMeasurable (fun x => |∑ i : Fin n, (f x) i * w i|) (μ.restrict s) := by
        simpa using (MeasureTheory.AEStronglyMeasurable.norm hdot_meas)
      refine hf.mono' hmeasAbs ?_
      filter_upwards [hpoint] with x hx
      simpa using hx

    have habs :
        |∑ i : Fin n, ((∫ x in s, (f x) i ∂μ) : ℝ) * w i| ≤
          ∫ x in s, l2Norm (n := n) (f x) ∂μ := by
      -- Bring `w` inside the integral and apply the pointwise bound.
      have hlin :
          (∫ x in s, (∑ i : Fin n, (f x) i * w i) ∂μ) =
            (∑ i : Fin n, ((∫ x in s, (f x) i ∂μ) : ℝ) * w i) := by
        -- Swap sum and integral, then pull out the constants `w i`.
        have hfiInt : ∀ i : Fin n, Integrable (fun x => (f x) i) (μ.restrict s) := by
          intro i
          refine hf.mono' (hf_meas i) ?_
          filter_upwards [] with x
          -- `‖f_i‖ ≤ ‖f‖₂`.
          simpa using (Gaussian.abs_coord_le_l2Norm (n := n) (v := f x) i)
        have hfiMulInt :
            ∀ i : Fin n, Integrable (fun x => (f x) i * w i) (μ.restrict s) := by
          intro i
          exact (hfiInt i).mul_const (w i)

        have hsum :
            (∫ x in s, (∑ i : Fin n, (f x) i * w i) ∂μ) =
              ∑ i : Fin n, ∫ x in s, (f x) i * w i ∂μ := by
          simpa [Measure.restrict_restrict] using
            (MeasureTheory.integral_finsetSum (μ := μ.restrict s) (s := (Finset.univ : Finset (Fin n)))
              (f := fun i x => (f x) i * w i) (hf := fun i hi => hfiMulInt i))
        -- Pull out the constants `w i`.
        refine hsum.trans ?_
        refine Finset.sum_congr rfl ?_
        intro i hi
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          (MeasureTheory.integral_mul_const (μ := μ.restrict s) (w i) (fun x => (f x) i))
      -- `abs_integral_le_integral_abs` and the pointwise bound `hpoint`.
      have habs_int :
          |∫ x in s, (∑ i : Fin n, (f x) i * w i) ∂μ| ≤
            ∫ x in s, |∑ i : Fin n, (f x) i * w i| ∂μ := by
        simpa [Measure.restrict_restrict] using
          (MeasureTheory.abs_integral_le_integral_abs (μ := μ.restrict s)
            (f := fun x => ∑ i : Fin n, (f x) i * w i))
      have habs_le :
          (∫ x in s, |∑ i : Fin n, (f x) i * w i| ∂μ) ≤
            ∫ x in s, l2Norm (n := n) (f x) ∂μ := by
        refine MeasureTheory.integral_mono_ae hdot_int_abs hf ?_
        exact hpoint
      have :
          |∫ x in s, (∑ i : Fin n, (f x) i * w i) ∂μ| ≤
            ∫ x in s, l2Norm (n := n) (f x) ∂μ := by
        exact habs_int.trans habs_le
      simpa [hlin] using this

    -- Remove the absolute value and use monotonicity.
    exact (le_abs_self _).trans habs

  -- Translate the `sSup` bound to the explicit sqrt-of-sum-of-squares formula.
  have hrew :
      Real.sqrt (∑ i : Fin n, ((∫ x in s, (f x) i ∂μ) : ℝ) ^ 2) =
        sSup (l2DualSet (n := n) (fun i => (∫ x in s, (f x) i ∂μ))) := by
    simpa using (sqrt_sum_sq_eq_sSup_l2DualSet (n := n) (v := fun i => (∫ x in s, (f x) i ∂μ)))
  simpa [hrew] using hsup

end BV

end

end Gaussian
