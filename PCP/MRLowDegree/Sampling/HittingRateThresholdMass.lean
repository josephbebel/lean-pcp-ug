import PCP.MRLowDegree.Sampling.HittingRateUnbiased
import PCP.MRLowDegree.Section6.PointConsistency.MassThreshold

/-!
# Threshold mass of the agreement hitting rate (Moshkovitz–Raz, Section 6.2, line samples)

This file combines two results of Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*:

* `agreementHittingRate_avg_eq_lowDegreeAgreementProb` (unbiasedness, Section 5.3): the mean
  hitting rate over line samples equals the global agreement probability
  `μ = lowDegreeAgreementProb B Q`;
* `div_le_eventProb_of_avg_ge` (reverse Markov, Section 6.2): for a function bounded above by
  `1`, a lower bound on its mean gives a lower bound on the probability that it is at least a
  threshold `level < 1`.

With `agreementHittingRate ≤ 1` they give

  `Pr_{sample}[level ≤ agreementHittingRate B Q] ≥ (lowDegreeAgreementProb B Q − level)/(1 − level)`

for `level < 1`. The bound is in terms of the global agreement probability, not the much
smaller probability of agreement on a whole line; Lemma 6.3 and the consolidation of
Section 8.3 use it once a heavy candidate is fixed.

The bound `agreementHittingRate ≤ 1` holds because the hitting rate is a probability over the
line parameter (`eventProb_eq_avg_propIndicator`, `eventProb_le_one`).
-/

namespace PCP.MRLowDegree
section

open DHK

open scoped BigOperators
open Probability

variable {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F] [DecidableEq F]
  [Algebra K F]

omit [Fintype K] [DecidableEq F] in
/-- The subfield-line event density is a probability over the line parameter, hence
`≤ 1`. The same statement is `PCP.MRLowDegree.subfieldLineEventDensity_le_one` in
`PCP.MRLowDegree.SpacePoint.Decoding.Boundary`, which this file does not import. -/
private theorem subfieldLineEventDensity_le_one {m : ℕ}
    (A : (Fin m → F) → Prop) (sample : (Fin m → K) × (Fin m → F)) :
    subfieldLineEventDensity (K := K) (F := F) A sample ≤ 1 := by
  unfold subfieldLineEventDensity
  rw [← eventProb_eq_avg_propIndicator
    (fun t : F => A (sample.2 + subfieldLineMap (K := K) (F := F) m sample.1 t))]
  exact eventProb_le_one _

omit [Fintype K] [DecidableEq F] in
/-- The agreement hitting rate is a probability, hence `≤ 1`. -/
theorem agreementHittingRate_le_one {m : ℕ}
    (B : (Fin m → F) → F) (Q : MvPolynomial (Fin m) F)
    (sample : (Fin m → K) × (Fin m → F)) :
    agreementHittingRate (K := K) (F := F) B Q sample ≤ 1 :=
  subfieldLineEventDensity_le_one (K := K) (F := F)
    (lowDegreeAgreementEvent (F := F) B Q) sample

omit [DecidableEq F] in
/-- **Line-sample threshold mass (Section 6.2).**  For `level < 1`, the probability over
subfield-line samples that the agreement hitting rate of `(B, Q)` is at least `level` is at
least `(lowDegreeAgreementProb B Q − level)/(1 − level)`.

The proof combines the unbiasedness `agreementHittingRate_avg_eq_lowDegreeAgreementProb` with
the reverse-Markov bound `div_le_eventProb_of_avg_ge` and `agreementHittingRate_le_one`. -/
theorem div_le_eventProb_level_le_agreementHittingRate {m : ℕ}
    (B : (Fin m → F) → F) (Q : MvPolynomial (Fin m) F) {level : ℝ} (hlevel : level < 1) :
    (Codes.ReedMuller.lowDegreeAgreementProb (K := F) (n := m) B Q - level) / (1 - level) ≤
      eventProb (fun sample : (Fin m → K) × (Fin m → F) =>
        level ≤ agreementHittingRate (K := K) (F := F) B Q sample) := by
  have hmean :
      Codes.ReedMuller.lowDegreeAgreementProb (K := F) (n := m) B Q =
        Probability.avg (fun sample : (Fin m → K) × (Fin m → F) =>
          agreementHittingRate (K := K) (F := F) B Q sample) :=
    (agreementHittingRate_avg_eq_lowDegreeAgreementProb (K := K) (F := F) B Q).symm
  exact div_le_eventProb_of_avg_ge
    (fun sample : (Fin m → K) × (Fin m → F) =>
      agreementHittingRate (K := K) (F := F) B Q sample)
    hlevel
    (fun sample => agreementHittingRate_le_one (K := K) (F := F) B Q sample)
    (le_of_eq hmean)

end
end PCP.MRLowDegree
