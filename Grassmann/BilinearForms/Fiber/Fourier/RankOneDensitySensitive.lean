import Probability.Average.Basic
import Probability.Average.IndicatorHolder
import Grassmann.BilinearForms.Fiber.Fourier.RankOneMoment

/-! Density-sensitive fourth moments and a quadratic matrix rank-one inverse. -/

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms Boolean
open scoped BigOperators

/-- Young's inequality at the exact energy/moment exponents supplied by
indicator Holder. It absorbs the quadratic energy term in the signed bound. -/
theorem rankOne_energy_young_le (E M mu : ℝ) (hM : 0 ≤ M) (hmu : 0 ≤ mu)
    (hholder : E ^ 4 ≤ mu ^ 3 * M) :
    14 * E ^ 2 ≤ M + 49 * mu ^ 3 := by
  have hmucube : 0 ≤ mu ^ 3 := pow_nonneg hmu 3
  have hscaled : (7 * E ^ 2) ^ 2 ≤ M * (49 * mu ^ 3) := by
    nlinarith only [hholder]
  nlinarith [sq_nonneg (M - 49 * mu ^ 3), sq_nonneg E]

/-- The actual signed nonzero rank-one projection of an indicator satisfies
a density-sensitive fourth-moment bound with exponent two. -/
theorem rankOneProjection_indicator_fourth_moment_densitySensitive_le {p q : ℕ}
    (S : MatrixSpace p q → Bool) (Delta : ℝ)
    (hmean : Probability.avg (Probability.boolIndicator S) ≤ Delta)
    (hrow : ∀ (a : NonzeroVector p) z,
      conditionalRowAverage a.1 (Probability.boolIndicator S) z ≤ Delta)
    (hcol : ∀ (b : NonzeroVector q) z,
      conditionalRowAverage b.1
        (fun T : MatrixSpace q p => Probability.boolIndicator S T.transpose) z ≤ Delta) :
    Probability.avg (fun x => projection (rankOneFrequencies p q) (Probability.boolIndicator S) x ^ 4) ≤
      57 * Delta ^ 2 * Probability.avg (Probability.boolIndicator S) := by
  classical
  let f := Probability.boolIndicator S
  let mu := Probability.avg f
  let E := projectionEnergy (rankOneFrequencies p q) f
  let M := Probability.avg (fun x => projection (rankOneFrequencies p q) f x ^ 4)
  have hf : ∀ x, 0 ≤ f x := by
    intro x
    simp [f, Probability.boolIndicator]
    split <;> norm_num
  have hmu : 0 ≤ mu := Probability.avg_nonneg hf
  have hM : 0 ≤ M := Probability.avg_nonneg (fun x => by positivity)
  have hEmu : E ≤ mu := by
    calc
      E ≤ ∑ A : MatrixSpace p q, matrixFourierCoeff f A ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg (fun A => sq_nonneg _)
      _ = Probability.avg (fun x => f x ^ 2) := (matrixFourier_parseval f).symm
      _ = mu := by
        apply Probability.avg_eq_of_const
        intro x
        by_cases hx : S x <;> simp [f, Probability.boolIndicator, hx]
  have hholder := Probability.avg_boolIndicator_mul_pow_four_le S
    (projection (rankOneFrequencies p q) f)
  rw [projection_correlation] at hholder
  have hyoung := rankOne_energy_young_le E M mu hM hmu hholder
  have hmoment := rankOneProjection_fourth_moment_le f hf Delta hmean hrow hcol
  change M ≤ 7 * E ^ 2 + 4 * Delta ^ 2 * E at hmoment
  have hlast : Delta ^ 2 * E ≤ Delta ^ 2 * mu :=
    mul_le_mul_of_nonneg_left hEmu (sq_nonneg Delta)
  have hmucube : mu ^ 3 ≤ Delta ^ 2 * mu := by
    have hsq : mu ^ 2 ≤ Delta ^ 2 := pow_le_pow_left₀ hmu hmean 2
    nlinarith only [mul_le_mul_of_nonneg_right hsq hmu]
  change M ≤ 57 * Delta ^ 2 * mu
  nlinarith only [hyoung, hmoment, hlast, hmucube]

/-- Positive rank-one indicator energy yields an actual row or column density
at least `kappa^2/8`, unless the whole space already has that density. -/
theorem rankOneEnergy_density_inverse_quadratic {p q : ℕ}
    (S : MatrixSpace p q → Bool) (kappa : ℝ) (hkappa : 0 < kappa)
    (hmean : 0 < Probability.avg (Probability.boolIndicator S))
    (henergy : kappa * Probability.avg (Probability.boolIndicator S) ≤
      projectionEnergy (rankOneFrequencies p q) (Probability.boolIndicator S)) :
    kappa ^ 2 / 8 ≤ Probability.avg (Probability.boolIndicator S) ∨
      (∃ (a : NonzeroVector p) (z : Fin q → F2),
        kappa ^ 2 / 8 ≤ conditionalRowAverage a.1 (Probability.boolIndicator S) z) ∨
      (∃ (b : NonzeroVector q) (z : Fin p → F2),
        kappa ^ 2 / 8 ≤ conditionalRowAverage b.1
          (fun T : MatrixSpace q p => Probability.boolIndicator S T.transpose) z) := by
  classical
  let f := Probability.boolIndicator S
  let mu := Probability.avg f
  let E := projectionEnergy (rankOneFrequencies p q) f
  let delta := kappa ^ 2 / 8
  by_contra h
  push Not at h
  obtain ⟨hmu, hrow, hcol⟩ := h
  have hmoment := rankOneProjection_indicator_fourth_moment_densitySensitive_le S delta
    hmu.le (fun a z => (hrow a z).le) (fun b z => (hcol b z).le)
  have hholder := Probability.avg_boolIndicator_mul_pow_four_le S
    (projection (rankOneFrequencies p q) f)
  rw [projection_correlation] at hholder
  have hlower : (kappa * mu) ^ 4 ≤ E ^ 4 :=
    pow_le_pow_left₀ (mul_pos hkappa hmean).le henergy 4
  have hupper : E ^ 4 ≤ mu ^ 3 * (57 * delta ^ 2 * mu) :=
    hholder.trans (mul_le_mul_of_nonneg_left hmoment (pow_nonneg hmean.le 3))
  have hcancel : kappa ^ 4 ≤ 57 * delta ^ 2 := by
    apply le_of_mul_le_mul_right (a := mu ^ 4) _ (pow_pos hmean 4)
    nlinarith only [hlower, hupper]
  have hkfour : 0 < kappa ^ 4 := pow_pos hkappa 4
  dsimp [delta] at hcancel
  nlinarith only [hcancel, hkfour]

end Grassmann.BilinearForms
