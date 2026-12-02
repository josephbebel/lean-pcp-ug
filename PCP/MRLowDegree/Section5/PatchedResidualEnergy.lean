import PCP.MRLowDegree.Section5.LineEventVariance
import PCP.MRLowDegree.DimensionInduction.Pointwise.VarianceBudget

/-!
# Complement-event Fourier energy and a quartic line-sampler variance bound

For an event `A ⊆ F^m` with `μ = Pr[A]`, the subfield line sampler of Moshkovitz–Raz,
*Sub-constant error low degree test of almost-linear size*, has centered line variance at most
`μ / |K|` (`subfieldLineEventDensity_variance_le_eventProb_div_card`).  When `A` has measure
close to `1`, the sharper Parseval bound

  nonzero Fourier energy of `1_A - μ` `= μ(1 - μ) ≤ 1 - μ = Pr[¬A]`

gives line variance at most `Pr[¬A] / |K|`
(`subfieldLineEventDensity_variance_le_eventProb_compl_div_card`).  Combined with
`1 / |K| ≤ θ² / 256` for `θ = mrLemma9DimensionTheta K F m d0`, a complement of measure at
most `8 θ²` yields the quartic bound `θ⁴ / 32`
(`subfieldLineEventDensity_variance_le_theta_four_div_of_boundedSupport`).  This is used for
the point-agreement event `A = {x | B x = eval x P}` of an oracle `B` that agrees with the
candidate `P` off a small set, in `mrLemma9PointwiseQuarticSamplerVariance`.
-/

namespace PCP.MRLowDegree
section
open DHK

open scoped BigOperators
open Probability Codes

noncomputable section

variable {K F : Type*} [Field K] [Fintype K] [Field F] [Algebra K F] [DecidableEq F]

omit [DecidableEq F] in
/--
Parseval bound for the centered event indicator: the total character-coefficient energy of
`1_A - Pr[A]` is at most `Pr[¬A]`.

The energy equals the Bernoulli variance `μ - μ² = μ(1 - μ)`; since `μ ≤ 1`, this
is `≤ 1 - μ = Pr[¬A]`.
-/
theorem characterEnergy_centeredEventIndicator_le_eventProb_compl
    [Fintype F] {m : ℕ} (A : (Fin m → F) → Prop) :
    (∑ ψ : AddChar (Fin m → F) ℂ,
      Complex.normSq
        (addCharFourierCoeff (complexCenteredEventIndicator A) ψ)) ≤
      eventProb (fun x : Fin m → F => ¬ A x) := by
  classical
  let Z : (Fin m → F) → ℝ := fun z => Agreement.propIndicator (A z)
  let μ : ℝ := eventProb A
  have hmean : Probability.avg Z = μ := rfl
  have hsq_avg : Probability.avg (fun z => Z z ^ (2 : ℕ)) = μ := by
    change Probability.avg (fun z => Agreement.propIndicator (A z) ^ (2 : ℕ)) = eventProb A
    apply Probability.avg_eq_of_const
    intro z
    by_cases hz : A z
    · simp [Agreement.propIndicator, hz]
    · simp [Agreement.propIndicator, hz]
  have hcenter :
      Probability.avg (fun z => (Z z - μ) ^ (2 : ℕ)) = μ - μ ^ (2 : ℕ) := by
    rw [Grassmann.Affine.SecondMoment.avg_centered_sq_eq_avg_sq_sub_mean_sq Z hmean]
    rw [hsq_avg]
  have hparseval :
      (∑ ψ : AddChar (Fin m → F) ℂ,
        Complex.normSq
          (addCharFourierCoeff (complexCenteredEventIndicator A) ψ)) =
        Probability.avg (fun z => Complex.normSq (complexCenteredEventIndicator A z)) := by
    rw [sum_normSq_addCharFourierCoeff_eq_ustAvg_normSq]
  have hμ_le_one : μ ≤ 1 := eventProb_le_one A
  have hμ_nonneg : 0 ≤ μ := eventProb_nonneg A
  have hcompl : eventProb (fun x => ¬ A x) = 1 - μ := by
    simpa [μ] using eventProb_not_eq_one_sub A
  rw [hparseval, hcompl]
  calc
    Probability.avg (fun z => Complex.normSq (complexCenteredEventIndicator A z))
        = Probability.avg (fun z => (Z z - μ) ^ (2 : ℕ)) := by
          apply Probability.avg_eq_of_const
          intro z
          rw [complexCenteredEventIndicator_eq_ofReal_centered]
          change Complex.normSq
              (((Agreement.propIndicator (A z) - eventProb A : ℝ) : ℂ)) =
            (Agreement.propIndicator (A z) - eventProb A) ^ (2 : ℕ)
          rw [Complex.normSq_ofReal]; ring
    _ = μ - μ ^ (2 : ℕ) := hcenter
    _ ≤ 1 - μ := by nlinarith [hμ_le_one, hμ_nonneg]

/--
Centered line variance with the complement bound: the mean over `(y, z) ∈ K^m × F^m` of the
squared centered line average `|E_t (1_A - Pr[A])(z + t y)|²` is at most `Pr[¬A] / |K|`.
Compare `subfieldCenteredLineVariance_le_eventProb_div_card`.
-/
theorem subfieldCenteredLineVariance_le_eventProb_compl_div_card
    [Fintype F] {m : ℕ} (A : (Fin m → F) → Prop) :
    Probability.avg
        (fun sample : (Fin m → K) × (Fin m → F) =>
          Complex.normSq
            (affineLineAverage (complexCenteredEventIndicator A)
              (subfieldLineMap (K := K) (F := F) m sample.1) sample.2)) ≤
      eventProb (fun x : Fin m → F => ¬ A x) / (Fintype.card K : ℝ) :=
  (subfieldCharacterFrequencyData (K := K) (F := F) m).centeredLineVariance_le_mu_div_card A
    (characterEnergy_centeredEventIndicator_le_eventProb_compl A)

/--
Real event-density form: the second moment of the deviation of the subfield-line density of
`A` from `Pr[A]` is at most `Pr[¬A] / |K|`.  Compare
`subfieldLineEventDensity_variance_le_eventProb_div_card`.
-/
theorem subfieldLineEventDensity_variance_le_eventProb_compl_div_card
    [Fintype F] {m : ℕ} (A : (Fin m → F) → Prop) :
    Probability.avg
        (fun sample : (Fin m → K) × (Fin m → F) =>
          (subfieldLineEventDensity (K := K) (F := F) A sample - eventProb A) ^
            (2 : ℕ)) ≤
      eventProb (fun x : Fin m → F => ¬ A x) / (Fintype.card K : ℝ) := by
  classical
  have hcomplex :=
    subfieldCenteredLineVariance_le_eventProb_compl_div_card (K := K) (F := F) (m := m) A
  calc
    Probability.avg
        (fun sample : (Fin m → K) × (Fin m → F) =>
          (subfieldLineEventDensity (K := K) (F := F) A sample - eventProb A) ^ (2 : ℕ))
        =
      Probability.avg
        (fun sample : (Fin m → K) × (Fin m → F) =>
          Complex.normSq
            (affineLineAverage (complexCenteredEventIndicator A)
              (subfieldLineMap (K := K) (F := F) m sample.1) sample.2)) := by
        apply Probability.avg_eq_of_const
        intro sample
        rw [affineLineAverage_complexCenteredEventIndicator_eq_ofReal_density_sub]
        rw [Complex.normSq_ofReal]; ring
    _ ≤ eventProb (fun x : Fin m → F => ¬ A x) / (Fintype.card K : ℝ) := hcomplex

omit [Field F] [Algebra K F] [DecidableEq F] in
/--
If `0 ≤ ν ≤ 8 θ²` with `θ = mrLemma9DimensionTheta K F m d0`, then `ν / |K| ≤ θ⁴ / 32`, since
`1 / |K| ≤ θ² / 256` gives `ν / |K| ≤ 8 θ² · θ² / 256`.
-/
theorem boundedSupport_div_card_le_theta_four_div
    [Fintype F] (m d0 : ℕ) {ν : ℝ}
    (hν_nonneg : 0 ≤ ν)
    (hν_le : ν ≤ 8 * (mrLemma9DimensionTheta K F m d0) ^ (2 : ℕ)) :
    ν / (Fintype.card K : ℝ) ≤
      (mrLemma9DimensionTheta K F m d0) ^ (4 : ℕ) / 32 := by
  classical
  let theta : ℝ := mrLemma9DimensionTheta K F m d0
  have hcard_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hinv : 1 / (Fintype.card K : ℝ) ≤ theta ^ (2 : ℕ) / 256 :=
    inv_card_le_mrLemma9DimensionTheta_sq_div K F m d0
  have htheta_sq_nonneg : 0 ≤ theta ^ (2 : ℕ) := sq_nonneg _
  have hdiv : ν / (Fintype.card K : ℝ) = ν * (1 / (Fintype.card K : ℝ)) := by ring
  rw [hdiv]
  have hstep1 : ν * (1 / (Fintype.card K : ℝ)) ≤ ν * (theta ^ (2 : ℕ) / 256) :=
    mul_le_mul_of_nonneg_left hinv hν_nonneg
  have hstep2 :
      ν * (theta ^ (2 : ℕ) / 256) ≤
        (8 * theta ^ (2 : ℕ)) * (theta ^ (2 : ℕ) / 256) := by
    apply mul_le_mul_of_nonneg_right hν_le
    positivity
  have hstep3 :
      (8 * theta ^ (2 : ℕ)) * (theta ^ (2 : ℕ) / 256) = theta ^ (4 : ℕ) / 32 := by
    ring
  calc
    ν * (1 / (Fintype.card K : ℝ))
        ≤ ν * (theta ^ (2 : ℕ) / 256) := hstep1
    _ ≤ (8 * theta ^ (2 : ℕ)) * (theta ^ (2 : ℕ) / 256) := hstep2
    _ = theta ^ (4 : ℕ) / 32 := hstep3

/--
**Quartic line-sampler variance.**  If `Pr[¬A] ≤ 8 θ²` with
`θ = mrLemma9DimensionTheta K F m d0`, then the second moment of the deviation of the
subfield-line density of `A` from `Pr[A]` is at most `θ⁴ / 32`.

The proof combines `subfieldLineEventDensity_variance_le_eventProb_compl_div_card` with
`boundedSupport_div_card_le_theta_four_div`.
-/
theorem subfieldLineEventDensity_variance_le_theta_four_div_of_boundedSupport
    [Fintype F] {m : ℕ} (d0 : ℕ) (A : (Fin m → F) → Prop)
    (hsupp :
      eventProb (fun x : Fin m → F => ¬ A x) ≤
        8 * (mrLemma9DimensionTheta K F m d0) ^ (2 : ℕ)) :
    Probability.avg
        (fun sample : (Fin m → K) × (Fin m → F) =>
          (subfieldLineEventDensity (K := K) (F := F) A sample - eventProb A) ^
            (2 : ℕ)) ≤
      (mrLemma9DimensionTheta K F m d0) ^ (4 : ℕ) / 32 := by
  have hvar :=
    subfieldLineEventDensity_variance_le_eventProb_compl_div_card (K := K) (F := F) (m := m) A
  have hcompl_nonneg : 0 ≤ eventProb (fun x : Fin m → F => ¬ A x) :=
    eventProb_nonneg _
  exact hvar.trans
    (boundedSupport_div_card_le_theta_four_div (K := K) (F := F) (m := m) d0 hcompl_nonneg hsupp)

end

end
end PCP.MRLowDegree
