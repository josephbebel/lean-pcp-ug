import Grassmann.Affine.ReedMuller.PluralityDecoder

/-!
# Reed–Muller agreement from core agreement

From core agreement to global agreement for local views given by polynomials of total degree
`≤ d` over a finite field `K`:

* point-view-pair disagreement is bounded by the disagreement of a core sampler, assuming the
  core sampler induces the same disagreement probability (`hmarginal`);
* plurality decoding turns pair disagreement into local point error;
* the distance `1 - d / |K|` of the degree-`≤ d` code turns local point error plus the distance
  from the decoded function to a global polynomial into exact agreement on most views.

The main theorem is `badView_eventProb_le_of_core_disagreement_and_global_eval_error`. The
marginal condition and the global polynomial are hypotheses.
-/

namespace Grassmann.Affine

noncomputable section

namespace ReedMullerExactification

/-- Samples consisting of a point of `Kⁿ` and two local views. -/
abbrev PointViewPairSample (K View : Type*) (n : ℕ) :=
  (Fin n → K) × (View × View)

/-- The event that the two views of a point-view-pair sample give different values at the
point. -/
def pointViewPairDisagreement {K View : Type*} [CommSemiring K] {n : ℕ}
    (localPoly : View → MvPolynomial (Fin n) K)
    (sample : PointViewPairSample K View n) : Prop :=
  pointValue localPoly sample.1 sample.2.1 ≠ pointValue localPoly sample.1 sample.2.2

/--
`pointPairDisagreementAvg` is the probability of `pointViewPairDisagreement` under the uniform
distribution on point-view-pair samples.
-/
theorem pointPairDisagreementAvg_eq_eventProb_pointViewPairDisagreement
    {K View : Type*} [CommSemiring K] [Fintype K] [DecidableEq K]
    [Fintype View] {n : ℕ}
    (localPoly : View → MvPolynomial (Fin n) K) :
    pointPairDisagreementAvg localPoly =
      Probability.eventProb (pointViewPairDisagreement localPoly) := by
  let E : PointViewPairSample K View n → Prop := pointViewPairDisagreement localPoly
  change
    Probability.avg
        (fun x : Fin n → K =>
          Probability.eventProb
            (fun pair : View × View =>
              pointValue localPoly x pair.1 ≠ pointValue localPoly x pair.2)) =
      Probability.eventProb E
  rw [Probability.eventProb_prod_eq_avg_right E]
  simp [E, pointViewPairDisagreement]

/--
Reed–Muller agreement from core agreement. Let each view carry a polynomial of total degree
`≤ d`, with `d / |K| < 1`, and let `plurality x` be a most likely value at `x`. Suppose
point-view-pair disagreement has the same probability as its pullback along `coreToPointPair`
(`hmarginal`) and implies `coreDisag`, with `P(coreDisag) ≤ εCore`, and that `plurality` differs
from a global polynomial `globalPoly` of degree `≤ d` on at most an `εGlobal` fraction of points.
Then the local polynomial differs from `globalPoly` on at most a
`(εCore + εGlobal) / (1 - d / |K|)` fraction of views.
-/
theorem badView_eventProb_le_of_core_disagreement_and_global_eval_error
    {K View CoreSample : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype View] [Nonempty View] [Fintype CoreSample]
    {n d : ℕ}
    (localPoly : View → MvPolynomial (Fin n) K)
    (plurality : (Fin n → K) → K)
    (globalPoly : MvPolynomial (Fin n) K)
    (coreToPointPair : CoreSample → PointViewPairSample K View n)
    (coreDisag : CoreSample → Prop)
    {εCore εGlobal : ℝ}
    (hfield : (d : ℝ) / (Fintype.card K : ℝ) < 1)
    (hlocalDeg : ∀ view : View, (localPoly view).totalDegree ≤ d)
    (hglobalDeg : globalPoly.totalDegree ≤ d)
    (hmax :
      ∀ (x : Fin n → K) (a : K),
        Probability.eventProb (fun view : View => pointValue localPoly x view = a) ≤
          Probability.eventProb (fun view : View => pointValue localPoly x view = plurality x))
    (hmarginal :
      Probability.eventProb (pointViewPairDisagreement localPoly) =
        Probability.eventProb
          (fun sample : CoreSample =>
            pointViewPairDisagreement localPoly (coreToPointPair sample)))
    (hsubset :
      ∀ sample : CoreSample,
        pointViewPairDisagreement localPoly (coreToPointPair sample) → coreDisag sample)
    (hcore : Probability.eventProb coreDisag ≤ εCore)
    (hglobal :
      Probability.eventProb
          (fun x : Fin n → K => plurality x ≠ MvPolynomial.eval x globalPoly) ≤
        εGlobal) :
    Probability.eventProb (fun view : View => localPoly view ≠ globalPoly) ≤
      (εCore + εGlobal) / (1 - (d : ℝ) / (Fintype.card K : ℝ)) := by
  apply badView_eventProb_le_of_pair_disagreement_and_global_eval_error
    (localPoly := localPoly) (plurality := plurality) (globalPoly := globalPoly)
    (hfield := hfield) (hlocalDeg := hlocalDeg) (hglobalDeg := hglobalDeg)
    (hmax := hmax)
  · rw [pointPairDisagreementAvg_eq_eventProb_pointViewPairDisagreement localPoly]
    calc
      Probability.eventProb (pointViewPairDisagreement localPoly) =
          Probability.eventProb
            (fun sample : CoreSample =>
              pointViewPairDisagreement localPoly (coreToPointPair sample)) :=
            hmarginal
      _ ≤ Probability.eventProb coreDisag :=
            Probability.eventProb_mono hsubset
      _ ≤ εCore := hcore
  · exact hglobal

end ReedMullerExactification

end

end Grassmann.Affine
