import PCP.MRLowDegree.Section5.DirectionSampling

/-!
# Subfield-direction Fourier survival bounds

Corollary 5.6 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear
size*, bounds the variance of a line sampler by expanding the
centered indicator in Fourier characters. After Parseval and the line-average
calculation, the remaining estimate has the following form: every nonzero
frequency survives a random subfield direction with probability at most
`1 / |K|`, so the total surviving Fourier energy is at most the nonzero energy
divided by `|K|`.

This file proves that weighted-frequency estimate for the
large-field dot-product survival event used in the sampler.
-/

namespace PCP.MRLowDegree
section


open scoped BigOperators
open Probability

noncomputable section

variable {K F : Type*} [Field K] [Fintype K] [Field F] [Algebra K F] [DecidableEq F]

/--
The probability, over a uniformly random subfield direction `y : Fin m → K`, that the
large-field frequency `ξ` is orthogonal to `y` (`∑ i, ξ i * y i = 0` in `F`), that is, that the
character of `ξ` is constant along `y`.
-/
def subfieldDirectionFourierSurvivalProb (m : ℕ) (ξ : Fin m → F) : ℝ :=
  eventProb
    (fun y : Fin m → K =>
      ∑ i : Fin m, ξ i * algebraMap K F (y i) = 0)

/--
The weighted nonzero-frequency survival mass `∑_{ξ ≠ 0} coeffSq ξ * Pr_y[ξ ⊥ y]` of the
subfield line sampler. The zero frequency is omitted because centered-energy (variance)
formulas do not include it.
-/
def subfieldDirectionFourierSurvivalMass
    [Fintype F] (m : ℕ) (coeffSq : (Fin m → F) → ℝ) : ℝ :=
  ∑ ξ : Fin m → F,
    if ξ = 0 then 0
    else coeffSq ξ * subfieldDirectionFourierSurvivalProb (K := K) (F := F) m ξ

/-- The nonzero Fourier energy `∑_{ξ ≠ 0} coeffSq ξ`. -/
def nonzeroFourierEnergy [Fintype F] (m : ℕ) (coeffSq : (Fin m → F) → ℝ) : ℝ :=
  ∑ ξ : Fin m → F, if ξ = 0 then 0 else coeffSq ξ

/--
Each nonzero frequency survives with probability at most `1 / |K|`, hence the
weighted nonzero survival mass is at most the nonzero Fourier energy divided
by `|K|`.
-/
theorem subfieldDirectionFourierSurvivalMass_le_inv_card_mul_nonzeroEnergy
    [Fintype F] {m : ℕ} (coeffSq : (Fin m → F) → ℝ)
    (hcoeff_nonneg : ∀ ξ : Fin m → F, 0 ≤ coeffSq ξ) :
    subfieldDirectionFourierSurvivalMass (K := K) (F := F) m coeffSq ≤
      nonzeroFourierEnergy m coeffSq * (1 / (Fintype.card K : ℝ)) := by
  classical
  unfold subfieldDirectionFourierSurvivalMass nonzeroFourierEnergy
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro ξ _hξ
  by_cases hzero : ξ = 0
  · simp [hzero]
  · simp only [hzero, ite_false]
    exact mul_le_mul_of_nonneg_left
      (embeddedCoordinateDotLinearMap.eventProb_eq_zero_le_inv_card_of_coeff_ne_zero
        (K := K) (F := F) (m := m) hzero)
      (hcoeff_nonneg ξ)

/-- Nonzero Fourier energy is bounded by total nonnegative Fourier energy. -/
theorem nonzeroFourierEnergy_le_totalEnergy
    [Fintype F] {m : ℕ} (coeffSq : (Fin m → F) → ℝ)
    (hcoeff_nonneg : ∀ ξ : Fin m → F, 0 ≤ coeffSq ξ) :
    nonzeroFourierEnergy m coeffSq ≤ ∑ ξ : Fin m → F, coeffSq ξ := by
  classical
  unfold nonzeroFourierEnergy
  apply Finset.sum_le_sum
  intro ξ _hξ
  by_cases hzero : ξ = 0
  · simpa [hzero] using hcoeff_nonneg (0 : Fin m → F)
  · simp [hzero]

/--
If total Fourier energy is at most `μ`, then the nonzero survival mass is at
most `μ / |K|`.
-/
theorem subfieldDirectionFourierSurvivalMass_le_mu_div_card_of_totalEnergy_le
    [Fintype F] {m : ℕ} (coeffSq : (Fin m → F) → ℝ) {μ : ℝ}
    (hcoeff_nonneg : ∀ ξ : Fin m → F, 0 ≤ coeffSq ξ)
    (henergy : (∑ ξ : Fin m → F, coeffSq ξ) ≤ μ) :
    subfieldDirectionFourierSurvivalMass (K := K) (F := F) m coeffSq ≤
      μ / (Fintype.card K : ℝ) := by
  have hsurvival :=
    subfieldDirectionFourierSurvivalMass_le_inv_card_mul_nonzeroEnergy
      (K := K) (F := F) (m := m) coeffSq hcoeff_nonneg
  have hnonzero :=
    (nonzeroFourierEnergy_le_totalEnergy
      (F := F) (m := m) coeffSq hcoeff_nonneg).trans henergy
  have hfactor_nonneg : 0 ≤ (1 / (Fintype.card K : ℝ)) := by
    positivity
  calc
    subfieldDirectionFourierSurvivalMass (K := K) (F := F) m coeffSq
        ≤ nonzeroFourierEnergy m coeffSq * (1 / (Fintype.card K : ℝ)) := hsurvival
    _ ≤ μ * (1 / (Fintype.card K : ℝ)) :=
        mul_le_mul_of_nonneg_right hnonzero hfactor_nonneg
    _ = μ / (Fintype.card K : ℝ) := by ring

/--
The line-sampler variance bound of Corollary 5.6: if the Fourier/Parseval calculation
bounds the centered line variance by the nonzero survival mass and the total Fourier energy is
at most `μ`, then the variance is at most `μ / |K|`.
-/
theorem lineSamplerVariance_le_mu_div_card_of_fourierSurvivalFormula
    [Fintype F] {m : ℕ} (coeffSq : (Fin m → F) → ℝ) {μ variance : ℝ}
    (hcoeff_nonneg : ∀ ξ : Fin m → F, 0 ≤ coeffSq ξ)
    (henergy : (∑ ξ : Fin m → F, coeffSq ξ) ≤ μ)
    (hvariance :
      variance ≤ subfieldDirectionFourierSurvivalMass (K := K) (F := F) m coeffSq) :
    variance ≤ μ / (Fintype.card K : ℝ) :=
  hvariance.trans
    (subfieldDirectionFourierSurvivalMass_le_mu_div_card_of_totalEnergy_le
      (K := K) (F := F) (m := m) coeffSq hcoeff_nonneg henergy)

end

end
end PCP.MRLowDegree
