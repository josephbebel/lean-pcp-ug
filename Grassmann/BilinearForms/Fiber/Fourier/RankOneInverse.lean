import Probability.Average.Basic
import Probability.Average.IndicatorHolder
import Grassmann.BilinearForms.Fiber.Fourier.RankOneMoment

/-!
# A dimension-independent rank-one density inverse

Substantial rank-one Fourier energy in an indicator forces a dense whole space
or a dense row or column fibre. The conclusion
uses actual conditional densities, including the transposed column readout.
-/

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms Boolean
open scoped BigOperators

/-- Substantial rank-one energy of an indicator forces a dense readout fiber,
with constants independent of both matrix dimensions and the set density. -/
theorem rankOneEnergy_density_inverse {p q : ℕ}
    (S : MatrixSpace p q → Bool) (kappa : ℝ)
    (hkappa : 0 < kappa) (hkappaOne : kappa ≤ 1)
    (hmean : 0 < Probability.avg (Probability.boolIndicator S))
    (henergy : kappa * Probability.avg (Probability.boolIndicator S) ≤
      projectionEnergy (rankOneFrequencies p q) (Probability.boolIndicator S)) :
    kappa ^ 3 / 11 ≤ Probability.avg (Probability.boolIndicator S) ∨
      (∃ (a : NonzeroVector p) (z : Fin q → F2),
        kappa ^ 3 / 11 ≤ conditionalRowAverage a.1 (Probability.boolIndicator S) z) ∨
      (∃ (b : NonzeroVector q) (z : Fin p → F2),
        kappa ^ 3 / 11 ≤ conditionalRowAverage b.1
          (fun T : MatrixSpace q p => Probability.boolIndicator S T.transpose) z) := by
  classical
  let f := Probability.boolIndicator S
  let mu := Probability.avg f
  let W := projectionEnergy (rankOneFrequencies p q) f
  let delta := kappa ^ 3 / 11
  have hf : ∀ x, 0 ≤ f x := by
    intro x
    simp [f, Probability.boolIndicator]
    split <;> norm_num
  have hWpos : 0 < W := lt_of_lt_of_le (mul_pos hkappa hmean) henergy
  have hWmean : W ≤ mu := by
    calc
      W ≤ ∑ A : MatrixSpace p q, matrixFourierCoeff f A ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg (fun A => sq_nonneg _)
      _ = Probability.avg (fun x => f x ^ 2) := (matrixFourier_parseval f).symm
      _ = mu := by
        apply Probability.avg_eq_of_const
        intro x
        by_cases hx : S x <;> simp [f, Probability.boolIndicator, hx]
  have hdelta : 0 < delta := by dsimp [delta]; positivity
  have hdeltaOne : delta ≤ 1 := by
    have hpow := pow_le_pow_left₀ hkappa.le hkappaOne 3
    dsimp [delta]
    norm_num at hpow
    linarith
  by_contra h
  push Not at h
  obtain ⟨hmu, hrow, hcol⟩ := h
  have hmoment := rankOneProjection_fourth_moment_le f hf delta hmu.le
    (fun a z => (hrow a z).le) (fun b z => (hcol b z).le)
  have hWdelta : W < delta := hWmean.trans_lt hmu
  have hsq : W ^ 2 < delta * W := by
    nlinarith [mul_pos hWpos (sub_pos.mpr hWdelta)]
  have hdeltaSq : delta ^ 2 ≤ delta := by
    nlinarith [mul_nonneg hdelta.le (sub_nonneg.mpr hdeltaOne)]
  have hfourth : Probability.avg (fun x => projection (rankOneFrequencies p q) f x ^ 4) <
      11 * delta * W := by
    have hmul := mul_le_mul_of_nonneg_right hdeltaSq hWpos.le
    change Probability.avg (fun x => projection (rankOneFrequencies p q) f x ^ 4) ≤
      7 * W ^ 2 + 4 * delta ^ 2 * W at hmoment
    nlinarith only [hmoment, hsq, hmul]
  have hholder := Probability.avg_boolIndicator_mul_pow_four_le S
    (projection (rankOneFrequencies p q) f)
  rw [projection_correlation] at hholder
  have hbound : W ^ 4 < mu ^ 3 * (11 * delta * W) :=
    hholder.trans_lt (mul_lt_mul_of_pos_left hfourth (pow_pos hmean 3))
  have hcubic : W ^ 3 < 11 * delta * mu ^ 3 := by
    apply lt_of_mul_lt_mul_right (a := W) _ hWpos.le
    nlinarith only [hbound]
  have hlower : (kappa * mu) ^ 3 ≤ W ^ 3 :=
    pow_le_pow_left₀ (mul_pos hkappa hmean).le henergy 3
  have hcontr := hlower.trans_lt hcubic
  dsimp [delta] at hcontr
  nlinarith only [hcontr]

end Grassmann.BilinearForms
