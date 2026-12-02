import Grassmann.Affine.RobustSoundness.Interface
import Grassmann.Affine.ReedMuller.CoreAgreement

/-!
# Reed–Muller robust agreement from finite-difference soundness

Robust finite-difference soundness (`FiniteDifference.RobustReedMullerSoundness`) turns a bound on
the rejection probability of the plurality-decoded point function into a global polynomial close
to it; the Reed–Muller distance exactification of `Grassmann.Affine.ReedMuller.CoreAgreement` then
upgrades pointwise closeness to exact agreement of most local views with that polynomial. The two
theorems differ in how the point-pair disagreement is controlled: directly, or through a core
sampler.
-/

namespace Grassmann.Affine

noncomputable section

namespace ReedMullerExactification

/--
Robust low-degree agreement from pair disagreement and finite-difference soundness: if the
full finite-difference test rejects `plurality` with probability at most `δ`, then some global
polynomial of degree at most `d` differs from `localPoly view` with probability at most
`(εPair + R.errorBound δ) / (1 - d / |K|)`.
-/
theorem exists_globalPoly_badView_eventProb_le_of_pair_disagreement_and_reject
    {K View : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype View] [Nonempty View]
    {n d : ℕ}
    (R : FiniteDifference.RobustReedMullerSoundness K n d)
    (localPoly : View → MvPolynomial (Fin n) K)
    (plurality : (Fin n → K) → K)
    {εPair δ : ℝ}
    (hfield : (d : ℝ) / (Fintype.card K : ℝ) < 1)
    (hlocalDeg : ∀ view : View, (localPoly view).totalDegree ≤ d)
    (hmax :
      ∀ (x : Fin n → K) (a : K),
        Probability.eventProb (fun view : View => pointValue localPoly x view = a) ≤
          Probability.eventProb (fun view : View => pointValue localPoly x view = plurality x))
    (hpair : pointPairDisagreementAvg localPoly ≤ εPair)
    (hreject :
      Probability.eventProb
          (FiniteDifference.fullDerivativeReject
            (V := Fin n → K) (K := K) (d := d) plurality) ≤ δ) :
    ∃ globalPoly : MvPolynomial (Fin n) K,
      globalPoly.totalDegree ≤ d ∧
        Probability.eventProb (fun view : View => localPoly view ≠ globalPoly) ≤
          (εPair + R.errorBound δ) / (1 - (d : ℝ) / (Fintype.card K : ℝ)) := by
  rcases R.close_of_reject_le plurality δ hreject with
    ⟨globalPoly, hglobalDeg, hglobalClose⟩
  refine ⟨globalPoly, hglobalDeg, ?_⟩
  exact badView_eventProb_le_of_pair_disagreement_and_global_eval_error
    (localPoly := localPoly) (plurality := plurality) (globalPoly := globalPoly)
    (hfield := hfield) (hlocalDeg := hlocalDeg) (hglobalDeg := hglobalDeg)
    (hmax := hmax) (hpair := hpair) (hglobal := hglobalClose)

/--
Robust low-degree agreement from core disagreement and finite-difference soundness: as
`exists_globalPoly_badView_eventProb_le_of_pair_disagreement_and_reject`, with the point-pair
disagreement controlled by a core sampler whose disagreement event has probability at most
`εCore`. The bound is `(εCore + R.errorBound δ) / (1 - d / |K|)`.
-/
theorem exists_globalPoly_badView_eventProb_le_of_core_disagreement_and_reject
    {K View CoreSample : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype View] [Nonempty View] [Fintype CoreSample]
    {n d : ℕ}
    (R : FiniteDifference.RobustReedMullerSoundness K n d)
    (localPoly : View → MvPolynomial (Fin n) K)
    (plurality : (Fin n → K) → K)
    (coreToPointPair : CoreSample → PointViewPairSample K View n)
    (coreDisag : CoreSample → Prop)
    {εCore δ : ℝ}
    (hfield : (d : ℝ) / (Fintype.card K : ℝ) < 1)
    (hlocalDeg : ∀ view : View, (localPoly view).totalDegree ≤ d)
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
    (hreject :
      Probability.eventProb
          (FiniteDifference.fullDerivativeReject
            (V := Fin n → K) (K := K) (d := d) plurality) ≤ δ) :
    ∃ globalPoly : MvPolynomial (Fin n) K,
      globalPoly.totalDegree ≤ d ∧
        Probability.eventProb (fun view : View => localPoly view ≠ globalPoly) ≤
          (εCore + R.errorBound δ) / (1 - (d : ℝ) / (Fintype.card K : ℝ)) := by
  rcases R.close_of_reject_le plurality δ hreject with
    ⟨globalPoly, hglobalDeg, hglobalClose⟩
  refine ⟨globalPoly, hglobalDeg, ?_⟩
  exact badView_eventProb_le_of_core_disagreement_and_global_eval_error
    (localPoly := localPoly) (plurality := plurality) (globalPoly := globalPoly)
    (coreToPointPair := coreToPointPair) (coreDisag := coreDisag)
    (hfield := hfield) (hlocalDeg := hlocalDeg) (hglobalDeg := hglobalDeg)
    (hmax := hmax) (hmarginal := hmarginal) (hsubset := hsubset)
    (hcore := hcore) (hglobal := hglobalClose)

end ReedMullerExactification

end

end Grassmann.Affine
