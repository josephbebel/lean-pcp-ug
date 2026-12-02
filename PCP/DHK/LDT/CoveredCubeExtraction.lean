import PCP.DHK.LDT.CoveredCubeCertificate
import Codes.ReedMuller.LowDegreeExtractionAt

/-!
# Thresholded extraction from covered-cube Reed–Muller agreement

This file states covered-cube robust Reed–Muller agreement in the thresholded extraction form
`LowDegreeExtractionAt` used for the low-degree test of Dinur–Harsha–Kindler (DHK).

The covered-cube agreement theorem of `Grassmann.Affine`
(`exists_globalPoly_badView_eventProb_le_of_pair_disagreement_and_polynomialCoveredCube`) gives one
global polynomial of degree at most `d` that equals the local view except on a `β` fraction of
flats. If a candidate list has outside-list acceptance probability above `β`, this polynomial
cannot be in the list, because a listed polynomial explains every accepting sample whose local
view equals it. It is heavy, so it is the polynomial the extraction property asks for.
-/

namespace PCP.DHK
namespace ReedMuller

open scoped BigOperators
open Grassmann.Affine.ReedMullerExactification

noncomputable section

namespace CoveredCubeExtractionAt
open Probability Codes.ReedMuller

variable {K Rand : Type*}
variable [Field K] [Fintype K] [DecidableEq K]
variable [Fintype Rand]
variable {n h d : ℕ}

/--
Covered-cube robust Reed–Muller agreement gives thresholded low-degree extraction
(`LowDegreeExtractionAt`) with error `β` at every threshold `τ ≤ 1 - (εPair + β)`, where `εPair`
bounds the average pairwise disagreement of the local views and `β` bounds
`(εPair + ε) / (1 - d/|K|)` for the robust-soundness error `ε` of the covered-cube vertex error.
-/
theorem extractionAtOfCoveredCubeAgreement
    [Fintype (Grassmann.Affine.CarrierAffFlat.CoveredCubeSample K (Fin n → K) h d)]
    [Nonempty (Grassmann.Affine.CarrierAffFlat K (Fin n → K) h)]
    (R : Grassmann.Affine.FiniteDifference.RobustReedMullerSoundness K n d)
    (localPoly :
      Grassmann.Affine.CarrierAffFlat K (Fin n → K) h →
        MvPolynomial (Fin n) K)
    (plurality : (Fin n → K) → K)
    (point : Rand → Fin n → K)
    (viewOf : Rand → Grassmann.Affine.CarrierAffFlat K (Fin n → K) h)
    (accepts : Rand → Prop)
    {τ εPair β : ℝ}
    (hfield : (d : ℝ) / (Fintype.card K : ℝ) < 1)
    (hlocalDeg : ∀ S, (localPoly S).totalDegree ≤ d)
    (hmax :
      ∀ (x : Fin n → K) (a : K),
        eventProb
            (fun S : Grassmann.Affine.CarrierAffFlat K (Fin n → K) h =>
              Grassmann.Affine.ReedMullerExactification.pointValue localPoly x S = a) ≤
          eventProb
            (fun S : Grassmann.Affine.CarrierAffFlat K (Fin n → K) h =>
              Grassmann.Affine.ReedMullerExactification.pointValue localPoly x S = plurality x))
    (hpair :
      Grassmann.Affine.ReedMullerExactification.pointPairDisagreementAvg localPoly ≤ εPair)
    (hmarginal :
      eventProb (Grassmann.Affine.FiniteDifference.fullDerivativeReject (d := d) plurality) =
        eventProb
          (fun sample :
            Grassmann.Affine.CarrierAffFlat.CoveredCubeSample K (Fin n → K) h d =>
            Grassmann.Affine.FiniteDifference.fullDerivativeReject (d := d) plurality
              sample.toFull))
    (hcoveredBudget :
      (εPair + R.errorBound
        (Grassmann.Affine.ReedMullerExactification.coveredCubePolynomialVertexErrorSum
          (h := h) (d := d) localPoly plurality)) /
          (1 - (d : ℝ) / (Fintype.card K : ℝ)) ≤ β)
    (hτ : τ ≤ 1 - (εPair + β))
    (hacceptValue :
      ∀ R : Rand, accepts R →
        plurality (point R) =
          Grassmann.Affine.ReedMullerExactification.pointValue localPoly (point R) (viewOf R))
    (hviewMarginal :
      ∀ P : MvPolynomial (Fin n) K,
        eventProb (fun R : Rand => localPoly (viewOf R) ≠ P) ≤
          eventProb
            (fun S : Grassmann.Affine.CarrierAffFlat K (Fin n → K) h =>
              localPoly S ≠ P)) :
    LowDegreeExtractionAt (K := K) (Rand := Rand) (n := n)
      plurality point accepts d τ β where
  extracts := by
    intro candidates hgt
    classical
    let hex :=
      exists_globalPoly_badView_eventProb_le_of_pair_disagreement_and_polynomialCoveredCube
        (R := R) (localPoly := localPoly) (plurality := plurality)
        (hfield := hfield) (hlocalDegPoly := hlocalDeg)
        (hmax := hmax) (hpair := hpair) (hmarginal := hmarginal)
    let globalPoly := Classical.choose hex
    have hglobalSpec := Classical.choose_spec hex
    have hglobalDeg : globalPoly.totalDegree ≤ d := hglobalSpec.1
    have hbadRaw :
        eventProb
            (fun S : Grassmann.Affine.CarrierAffFlat K (Fin n → K) h =>
              localPoly S ≠ globalPoly) ≤
          (εPair + R.errorBound
            (Grassmann.Affine.ReedMullerExactification.coveredCubePolynomialVertexErrorSum
              (h := h) (d := d) localPoly plurality)) /
            (1 - (d : ℝ) / (Fintype.card K : ℝ)) := hglobalSpec.2
    have hbad :
        eventProb
            (fun S : Grassmann.Affine.CarrierAffFlat K (Fin n → K) h =>
              localPoly S ≠ globalPoly) ≤ β :=
      hbadRaw.trans hcoveredBudget
    have hagreeBase :
        1 -
            (Grassmann.Affine.ReedMullerExactification.pointPairDisagreementAvg localPoly +
              eventProb
                (fun S : Grassmann.Affine.CarrierAffFlat K (Fin n → K) h =>
                  localPoly S ≠ globalPoly)) ≤
          lowDegreeAgreementProb plurality globalPoly :=
      CoveredCubeCertificate.lowDegreeAgreementProb_ge_one_sub_pairDisagreement_add_badView
        (localPoly := localPoly) (plurality := plurality) (globalPoly := globalPoly)
        hmax
    have hagreeBudget :
        1 - (εPair + β) ≤
          1 -
            (Grassmann.Affine.ReedMullerExactification.pointPairDisagreementAvg localPoly +
              eventProb
                (fun S : Grassmann.Affine.CarrierAffFlat K (Fin n → K) h =>
                  localPoly S ≠ globalPoly)) := by
      nlinarith
    have hheavy : τ ≤ lowDegreeAgreementProb plurality globalPoly :=
      hτ.trans (hagreeBudget.trans hagreeBase)
    have hnot : globalPoly ∉ candidates := by
      intro hmem
      have houtside_le :
          eventProb (fun R : Rand =>
              accepts R ∧ outsideLowDegreeList point plurality candidates R) ≤ β := by
        exact
          (CoveredCubeCertificate.outsideLowDegreeList_accept_prob_le_badView_of_mem
            (localPoly := localPoly) (B := plurality) (point := point)
            (viewOf := viewOf) (accepts := accepts) (candidates := candidates)
            (globalPoly := globalPoly) hmem hacceptValue
            (hviewMarginal globalPoly)).trans hbad
      exact not_lt_of_ge houtside_le hgt
    exact ⟨globalPoly, hglobalDeg, hheavy, hnot⟩

end CoveredCubeExtractionAt

end

end ReedMuller
end PCP.DHK
