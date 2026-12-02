import Probability.Average.Basic
import Probability.Average.IndicatorHolder
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Fiber.Cofactor.CofactorPacketMean

/-! HR3.22b: the actual per-cofactor square-function moment bound. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Anchors Classical
open scoped BigOperators

/-- The separately squared rank-five cofactor packet square functions obey
a dimension-independent density bound. The coherent signed sum over B is
not the expression bounded here. -/
theorem tensorCofactorPacketSquareFunction_second_moment_le {n : ℕ}
    (S : TensorSpace n n n → Bool) (Delta : ℝ)
    (hAnchor : ∀ D : ProperCutAnchor n, D.complexity ≤ 2 → ∀ x,
      tensorFiberDensity D.frequencySpace (Probability.boolIndicator S) x ≤ Delta) :
    (∑ B : MatrixSpace n n, if B.rank = 5 then
      Probability.avg (fun x => tensorCofactorPacketSquareFunction B (Probability.boolIndicator S) x ^ 2)
      else 0) ≤ 2976 * (4590 : ℝ)^6 * Delta * Probability.avg (Probability.boolIndicator S) := by
  have hmean := hAnchor (mixedStripAnchor 0 0) (mixedStripAnchor_complexity_le_two 0 0) 0
  rw [mixedStripAnchor_zero_fiberDensity] at hmean
  have hD : 0 ≤ Delta := (Probability.avg_nonneg (fun x => by
    cases h : S x <;> simp [Probability.boolIndicator, h])).trans hmean
  have hcol (b : NonzeroVector n) (x : TensorSpace n n n) :
      tensorSubmoduleProjection (tensorStrip (0 : Fin n → F2) b.val)
        (Probability.boolIndicator S) x ≤ Delta := by
    have hh := hAnchor (mixedStripAnchor 0 b.val) (mixedStripAnchor_complexity_le_two 0 b.val) x
    rw [mixedStripAnchor_frequencySpace, ← tensorSubmoduleProjection_eq_fiberDensity] at hh
    exact hh
  have hper (B : MatrixSpace n n) :
      (if B.rank = 5 then
        Probability.avg (fun x => tensorCofactorPacketSquareFunction B (Probability.boolIndicator S) x ^ 2)
        else 0) ≤ (31 * (4590 : ℝ)^6 * Delta) *
          (if B.rank = 5 then Probability.avg (tensorCofactorPacketSquareFunction B (Probability.boolIndicator S))
            else 0) := by
    by_cases hB : B.rank = 5
    · simp only [hB, ite_true]
      calc
        _ ≤ Probability.avg (fun x => (31 * (4590 : ℝ)^6 * Delta) *
            tensorCofactorPacketSquareFunction B (Probability.boolIndicator S) x) := by
          apply Probability.avg_le_avg
          intro x
          have hp := tensorCofactorPacketSquareFunction_pointwise_le B hB S Delta hcol x
          have hn : 0 ≤ tensorCofactorPacketSquareFunction B (Probability.boolIndicator S) x := by
            unfold tensorCofactorPacketSquareFunction
            positivity
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right hp hn
        _ = _ := by rw [Probability.avg_mul_left]
    · simp [hB]
  have hsum := Finset.sum_le_sum (fun B (_ : B ∈ Finset.univ) => hper B)
  rw [← Finset.mul_sum] at hsum
  calc
    _ ≤ _ := hsum
    _ ≤ (31 * (4590 : ℝ)^6 * Delta) * (96 * Probability.avg (Probability.boolIndicator S)) :=
      mul_le_mul_of_nonneg_left (tensorCofactorPacketSquareFunction_mean_sum_le S)
        (by positivity)
    _ = _ := by ring

end Grassmann.BilinearForms
