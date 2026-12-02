import Probability.Average.Basic
import Probability.Average.IndicatorHolder
import Grassmann.BilinearForms.Fiber.Strip.CenteredStripRankOneMoment
import Grassmann.BilinearForms.Fiber.Strip.CenteredStripAnchor
import Grassmann.BilinearForms.Fiber.Strip.CenteredStripColumnWeighted
import Grassmann.BilinearForms.Fiber.Strip.CenteredStripAggregate
import Grassmann.BilinearForms.Fiber.Filter.TensorFilterKernel

/-! The complete centered-strip square function, with actual proper-cut densities. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Anchors Classical
open scoped BigOperators

/-- CSF: the entire centered-strip square function has a dimension-independent
bound in terms of the original indicator's proper-cut anchor densities. -/
theorem tensorCenteredSquareFunction_indicator_second_moment_le {n : ℕ}
    (S : TensorSpace n n n → Bool) (Delta : ℝ) (hDelta : Delta ≤ 1)
    (hAnchor : ∀ D : ProperCutAnchor n, D.complexity ≤ 2 → ∀ x,
      tensorFiberDensity D.frequencySpace (Probability.boolIndicator S) x ≤ Delta) :
    Probability.avg (fun x => tensorCenteredSquareFunction (Probability.boolIndicator S) x ^ 2) ≤
      11307 * Delta * Probability.avg (Probability.boolIndicator S) := by
  let f := Probability.boolIndicator S
  let mu := Probability.avg f
  let M := Probability.avg (tensorCenteredSquareFunction f)
  have hf (x) : 0 ≤ f x ∧ f x ≤ 1 := by
    by_cases hx : S x <;> simp [f, Probability.boolIndicator, hx]
  have hmu : 0 ≤ mu := Probability.avg_nonneg (fun x => (hf x).1)
  have hmean : mu ≤ Delta := by
    have h := hAnchor (mixedStripAnchor 0 0) (mixedStripAnchor_complexity_le_two 0 0) 0
    rw [mixedStripAnchor_zero_fiberDensity] at h
    exact h
  have hD : 0 ≤ Delta := hmu.trans hmean
  have hstrip (a b : Fin n → F2) (x) : tensorFiberDensity (tensorStrip a b) f x ≤ Delta := by
    have h := hAnchor (mixedStripAnchor a b) (mixedStripAnchor_complexity_le_two a b) x
    rw [mixedStripAnchor_frequencySpace] at h
    exact h
  have hM0 : 0 ≤ M := Probability.avg_nonneg (fun x =>
    Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => sq_nonneg _)))
  have hM : M ≤ 3 * mu := tensorCenteredSquareFunction_mean_le S
  have hcell := tensorCenteredStrip_sum_fourth_le S Delta (fun a b x => hstrip a.val b.val x)
  have hrow := tensorCenteredRowEnergy_weighted_le f hf Delta (fun a x => hstrip a.val 0 x)
  have hcol := tensorCenteredColumnEnergy_weighted_le f hf Delta (fun b x => hstrip 0 b.val x)
  have hQ := tensorColumnRankOneProjection_indicator_fourth_moment_le S Delta hAnchor
  have hP := tensorRowRankOneProjection_indicator_fourth_moment_le S Delta hAnchor
  have hout := tensorCenteredSquareFunction_second_moment_le f
  have hMsq : M^2 ≤ 9 * mu^2 := by
    have h := pow_le_pow_left₀ hM0 hM 2
    nlinarith only [h]
  have hmusq : mu^2 ≤ Delta * mu := by
    have h := mul_le_mul_of_nonneg_right hmean hmu
    nlinarith only [h]
  have hDM : Delta * M ≤ 3 * (Delta * mu) := by
    have h := mul_le_mul_of_nonneg_left hM hD
    nlinarith only [h]
  have hDsq : Delta^2 * mu ≤ Delta * mu := by
    have h := mul_le_mul_of_nonneg_left hDelta hD
    have h' := mul_le_mul_of_nonneg_right h hmu
    nlinarith only [h']
  change _ ≤ 12 * Delta ^ 2 * mu at hcell
  change _ ≤ 4 * Delta * M + M^2 + _ at hrow hcol
  change _ ≤ 464 * Delta ^ 2 * mu at hQ hP
  change _ ≤ M^2 + _ + _ + _ at hout
  change _ ≤ 11307 * Delta * mu
  nlinarith only [hout, hcell, hrow, hcol, hQ, hP, hMsq, hmusq, hDM, hDsq]

/-- The actual polynomial-filtered centered strips inherit the proved CSF bound. -/
theorem tensorSoftCenteredSquareFunction_indicator_second_moment_le {n : ℕ}
    (S : TensorSpace n n n → Bool) (Delta : ℝ) (hDelta : Delta ≤ 1)
    (hAnchor : ∀ D : ProperCutAnchor n, D.complexity ≤ 2 → ∀ x,
      tensorFiberDensity D.frequencySpace (Probability.boolIndicator S) x ≤ Delta) :
    Probability.avg (fun x => (∑ a : NonzeroVector n, ∑ b : NonzeroVector n,
      softTensorProjection Finset.univ
        (tensorCenteredStripProjection a b (Probability.boolIndicator S)) x ^ 2)^2) ≤
      11307 * (4590 : ℝ)^12 * Delta * Probability.avg (Probability.boolIndicator S) := by
  have hfilter := softTensorProjection_squareFunction_le
    (fun ab : NonzeroVector n × NonzeroVector n =>
      tensorCenteredStripProjection ab.1 ab.2 (Probability.boolIndicator S))
  simp only [Fintype.sum_prod_type] at hfilter
  have hcsf := tensorCenteredSquareFunction_indicator_second_moment_le S Delta hDelta hAnchor
  have hscaled := mul_le_mul_of_nonneg_left hcsf (by positivity : 0 ≤ (4590 : ℝ)^12)
  change _ ≤ (4590 : ℝ)^12 * Probability.avg
    (fun x => tensorCenteredSquareFunction (Probability.boolIndicator S) x ^ 2) at hfilter
  calc
    _ ≤ _ := hfilter
    _ ≤ (4590 : ℝ)^12 * (11307 * Delta * Probability.avg (Probability.boolIndicator S)) := hscaled
    _ = _ := by ring

end Grassmann.BilinearForms
