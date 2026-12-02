import PCP.DHK.ReedMuller.PrimeFieldDPCP
import PCP.MRLowDegree.ManifoldLDT.NonzeroPointMarginal

/-!
# Reed–Muller covered-cube soundness for the nonzero manifold sampler

This module specializes the prime-field covered-cube soundness bound of the Reed–Muller decodable
PCP (`sampledReedMullerDPCPBound_ofZModPrime_of_budget`) to the manifold-vs-point sampler with
distinguished parameter `t₀ ∈ Fˣ` (`manifoldNonzeroQuery`, from the low-degree test of
Moshkovitz–Raz).  The point-marginal hypothesis is discharged by
`PCP.MRLowDegree.pointMarginalDomination_manifoldNonzeroQuery`.
-/

namespace PCP.DHK
namespace ReedMuller

open scoped BigOperators

noncomputable section

namespace ZModPrimeCoveredCubeDPCP
open PCP.MRLowDegree.ReedMuller Codes.ReedMuller Probability Codes

variable {p : ℕ} [Fact p.Prime]
variable {n h d : ℕ}
variable [Fintype
  (Grassmann.Affine.CarrierAffFlat.CoveredCubeSample (ZMod p) (Fin n → ZMod p) h d)]
variable [Nonempty (Grassmann.Affine.CarrierAffFlat (ZMod p) (Fin n → ZMod p) h)]

/--
Reed–Muller covered-cube soundness for the nonzero manifold sampler over `ZMod p`, with all
candidate counts bounded by `L`: the bottom-candidate or local-consistency failure probability is
at most `β + L δBad + L² d / p + L δLocal`.

This is `sampledReedMullerDPCPBound_ofZModPrime_of_budget` with the queried point
`manifoldNonzeroQuery`; the point-marginal hypothesis is proved from the sampler.
-/
theorem sampledReedMullerDPCPBound_ofZModPrime_manifoldNonzero_of_budget
    (hd : d < p)
    (localPoly :
      Grassmann.Affine.CarrierAffFlat (ZMod p) (Fin n → ZMod p) h →
        MvPolynomial (Fin n) (ZMod p))
    (plurality : (Fin n → ZMod p) → ZMod p)
    (viewOf :
      ManifoldLDTNonzeroSample (ZMod p) (ZMod p) n →
        Grassmann.Affine.CarrierAffFlat (ZMod p) (Fin n → ZMod p) h)
    (accepts : ManifoldLDTNonzeroSample (ZMod p) (ZMod p) n → Prop)
    {τ εPair β listSizeBudget : ℝ}
    (heavyList : LowDegreeHeavyList (K := ZMod p) (n := n) plurality d τ)
    (hlocalDeg : ∀ S, (localPoly S).totalDegree ≤ d)
    (hmax :
      ∀ (x : Fin n → ZMod p) (a : ZMod p),
        eventProb
            (fun S : Grassmann.Affine.CarrierAffFlat (ZMod p) (Fin n → ZMod p) h =>
              Grassmann.Affine.ReedMullerExactification.pointValue localPoly x S = a) ≤
          eventProb
            (fun S : Grassmann.Affine.CarrierAffFlat (ZMod p) (Fin n → ZMod p) h =>
              Grassmann.Affine.ReedMullerExactification.pointValue localPoly x S = plurality x))
    (hpair :
      Grassmann.Affine.ReedMullerExactification.pointPairDisagreementAvg localPoly ≤ εPair)
    (hmarginal :
      eventProb (Grassmann.Affine.FiniteDifference.fullDerivativeReject (d := d) plurality) =
        eventProb
          (fun sample :
            Grassmann.Affine.CarrierAffFlat.CoveredCubeSample (ZMod p) (Fin n → ZMod p) h d =>
            Grassmann.Affine.FiniteDifference.fullDerivativeReject (d := d) plurality
              sample.toFull))
    (hcoveredBudget :
      (εPair +
        (Grassmann.Affine.FiniteDifference.zmodPrimePaperRobustReedMullerSoundness
          p n d hd).errorBound
          (Grassmann.Affine.ReedMullerExactification.coveredCubePolynomialVertexErrorSum
            (h := h) (d := d) localPoly plurality)) /
          (1 - (d : ℝ) / (Fintype.card (ZMod p) : ℝ)) ≤ β)
    (htau : τ ≤ 1 - (εPair + β))
    (hacceptValue :
      ∀ R : ManifoldLDTNonzeroSample (ZMod p) (ZMod p) n, accepts R →
        plurality (manifoldNonzeroQuery (K := ZMod p) (F := ZMod p) (m := n) R) =
          Grassmann.Affine.ReedMullerExactification.pointValue localPoly
            (manifoldNonzeroQuery (K := ZMod p) (F := ZMod p) (m := n) R) (viewOf R))
    (hviewMarginal :
      ∀ P : MvPolynomial (Fin n) (ZMod p),
        eventProb
            (fun R : ManifoldLDTNonzeroSample (ZMod p) (ZMod p) n =>
              localPoly (viewOf R) ≠ P) ≤
          eventProb
            (fun S : Grassmann.Affine.CarrierAffFlat (ZMod p) (Fin n → ZMod p) h =>
              localPoly S ≠ P))
    (hcard : (heavyList.candidates.card : ℝ) ≤ listSizeBudget)
    (Good : Finset {P : MvPolynomial (Fin n) (ZMod p) // P ∈ heavyList.candidates})
    (LocalBad :
      {P : MvPolynomial (Fin n) (ZMod p) // P ∈ heavyList.candidates} →
        ManifoldLDTNonzeroSample (ZMod p) (ZMod p) n → Prop)
    {δBad δLocal L : ℝ}
    (hBad :
      ∀ P : {P : MvPolynomial (Fin n) (ZMod p) // P ∈ heavyList.candidates},
        P ∉ Good →
          eventProb
              (fun R : ManifoldLDTNonzeroSample (ZMod p) (ZMod p) n =>
                accepts R ∧
                  plurality
                    (manifoldNonzeroQuery (K := ZMod p) (F := ZMod p) (m := n) R) =
                    MvPolynomial.eval
                      (manifoldNonzeroQuery (K := ZMod p) (F := ZMod p) (m := n) R) P.1) ≤
            δBad)
    (hLocal :
      ∀ P : {P : MvPolynomial (Fin n) (ZMod p) // P ∈ heavyList.candidates},
        P ∈ Good → eventProb (LocalBad P) ≤ δLocal)
    (hBadCard :
      (Fintype.card
        {P : {P : MvPolynomial (Fin n) (ZMod p) // P ∈ heavyList.candidates} //
          P ∉ Good} : ℝ) ≤ L)
    (hGoodCard : (Good.card : ℝ) ≤ L)
    (hPairCard : (Good.offDiag.card : ℝ) ≤ L ^ 2)
    (hδBad_nonneg : 0 ≤ δBad)
    (hδLocal_nonneg : 0 ≤ δLocal) :
    eventProb (fun R : ManifoldLDTNonzeroSample (ZMod p) (ZMod p) n =>
        (listCertificate
          (p := p)
          (Rand := ManifoldLDTNonzeroSample (ZMod p) (ZMod p) n)
          (n := n) (h := h) (d := d)
          hd localPoly plurality
          (manifoldNonzeroQuery (K := ZMod p) (F := ZMod p) (m := n))
          viewOf accepts heavyList hlocalDeg hmax hpair hmarginal
          hcoveredBudget htau hacceptValue hviewMarginal hcard).bottomCandidateEvent
            Good R ∨
          ListSoundness.goodIndexedEvent Good LocalBad R)
      ≤ β + L * δBad +
        L ^ 2 * ((d : ℝ) / (Fintype.card (ZMod p) : ℝ)) + L * δLocal := by
  exact
    sampledReedMullerDPCPBound_ofZModPrime_of_budget
      (p := p)
      (Rand := ManifoldLDTNonzeroSample (ZMod p) (ZMod p) n)
      (n := n) (h := h) (d := d)
      hd localPoly plurality
      (manifoldNonzeroQuery (K := ZMod p) (F := ZMod p) (m := n))
      viewOf accepts heavyList hlocalDeg hmax hpair hmarginal hcoveredBudget
      htau hacceptValue hviewMarginal hcard Good LocalBad
      (PCP.MRLowDegree.pointMarginalDomination_manifoldNonzeroQuery
        (K := ZMod p) (F := ZMod p) (m := n))
      hBad hLocal hBadCard hGoodCard hPairCard hδBad_nonneg hδLocal_nonneg

/--
The bound of `sampledReedMullerDPCPBound_ofZModPrime_manifoldNonzero_of_budget` with the heavy
list built from the plurality word (`canonicalPlotkinDeltaHeavyList`) under the Plotkin
field-size hypothesis, so no heavy list or list-size bound is supplied.
-/
theorem sampledReedMullerDPCPBound_ofZModPrime_manifoldNonzeroCanonicalPlotkinDelta_of_budget
    (hd : d < p)
    (localPoly :
      Grassmann.Affine.CarrierAffFlat (ZMod p) (Fin n → ZMod p) h →
        MvPolynomial (Fin n) (ZMod p))
    (plurality : (Fin n → ZMod p) → ZMod p)
    (viewOf :
      ManifoldLDTNonzeroSample (ZMod p) (ZMod p) n →
        Grassmann.Affine.CarrierAffFlat (ZMod p) (Fin n → ZMod p) h)
    (accepts : ManifoldLDTNonzeroSample (ZMod p) (ZMod p) n → Prop)
    {δ τ εPair β : ℝ}
    (hδ_pos : 0 < δ)
    (hδ_lt_two : δ < 2)
    (hδ_le_tau : δ ≤ τ)
    (hfield_delta : (d : ℝ) / (Fintype.card (ZMod p) : ℝ) ≤ δ ^ (2 : ℕ) / 4)
    (hlocalDeg : ∀ S, (localPoly S).totalDegree ≤ d)
    (hmax :
      ∀ (x : Fin n → ZMod p) (a : ZMod p),
        eventProb
            (fun S : Grassmann.Affine.CarrierAffFlat (ZMod p) (Fin n → ZMod p) h =>
              Grassmann.Affine.ReedMullerExactification.pointValue localPoly x S = a) ≤
          eventProb
            (fun S : Grassmann.Affine.CarrierAffFlat (ZMod p) (Fin n → ZMod p) h =>
              Grassmann.Affine.ReedMullerExactification.pointValue localPoly x S = plurality x))
    (hpair :
      Grassmann.Affine.ReedMullerExactification.pointPairDisagreementAvg localPoly ≤ εPair)
    (hmarginal :
      eventProb (Grassmann.Affine.FiniteDifference.fullDerivativeReject (d := d) plurality) =
        eventProb
          (fun sample :
            Grassmann.Affine.CarrierAffFlat.CoveredCubeSample (ZMod p) (Fin n → ZMod p) h d =>
            Grassmann.Affine.FiniteDifference.fullDerivativeReject (d := d) plurality
              sample.toFull))
    (hcoveredBudget :
      (εPair +
        (Grassmann.Affine.FiniteDifference.zmodPrimePaperRobustReedMullerSoundness
          p n d hd).errorBound
          (Grassmann.Affine.ReedMullerExactification.coveredCubePolynomialVertexErrorSum
            (h := h) (d := d) localPoly plurality)) /
          (1 - (d : ℝ) / (Fintype.card (ZMod p) : ℝ)) ≤ β)
    (htau : τ ≤ 1 - (εPair + β))
    (hacceptValue :
      ∀ R : ManifoldLDTNonzeroSample (ZMod p) (ZMod p) n, accepts R →
        plurality (manifoldNonzeroQuery (K := ZMod p) (F := ZMod p) (m := n) R) =
          Grassmann.Affine.ReedMullerExactification.pointValue localPoly
            (manifoldNonzeroQuery (K := ZMod p) (F := ZMod p) (m := n) R) (viewOf R))
    (hviewMarginal :
      ∀ P : MvPolynomial (Fin n) (ZMod p),
        eventProb
            (fun R : ManifoldLDTNonzeroSample (ZMod p) (ZMod p) n =>
              localPoly (viewOf R) ≠ P) ≤
          eventProb
            (fun S : Grassmann.Affine.CarrierAffFlat (ZMod p) (Fin n → ZMod p) h =>
              localPoly S ≠ P))
    (Good : Finset
      (CanonicalPlotkinDeltaCandidate
        (K := ZMod p) (n := n) (d := d) (τ := τ) plurality
        hδ_pos hδ_lt_two hfield_delta))
    (LocalBad :
      CanonicalPlotkinDeltaCandidate
        (K := ZMod p) (n := n) (d := d) (τ := τ) plurality
        hδ_pos hδ_lt_two hfield_delta →
        ManifoldLDTNonzeroSample (ZMod p) (ZMod p) n → Prop)
    {δBad δLocal L : ℝ}
    (hBad :
      ∀ P : CanonicalPlotkinDeltaCandidate
          (K := ZMod p) (n := n) (d := d) (τ := τ) plurality
          hδ_pos hδ_lt_two hfield_delta,
        P ∉ Good →
          eventProb
              (fun R : ManifoldLDTNonzeroSample (ZMod p) (ZMod p) n =>
                accepts R ∧
                  plurality
                    (manifoldNonzeroQuery (K := ZMod p) (F := ZMod p) (m := n) R) =
                    MvPolynomial.eval
                      (manifoldNonzeroQuery (K := ZMod p) (F := ZMod p) (m := n) R) P.1) ≤
            δBad)
    (hLocal :
      ∀ P : CanonicalPlotkinDeltaCandidate
          (K := ZMod p) (n := n) (d := d) (τ := τ) plurality
          hδ_pos hδ_lt_two hfield_delta,
        P ∈ Good → eventProb (LocalBad P) ≤ δLocal)
    (hBadCard :
      (Fintype.card
        {P : CanonicalPlotkinDeltaCandidate
            (K := ZMod p) (n := n) (d := d) (τ := τ) plurality
            hδ_pos hδ_lt_two hfield_delta //
          P ∉ Good} : ℝ) ≤ L)
    (hGoodCard : (Good.card : ℝ) ≤ L)
    (hPairCard : (Good.offDiag.card : ℝ) ≤ L ^ 2)
    (hδBad_nonneg : 0 ≤ δBad)
    (hδLocal_nonneg : 0 ≤ δLocal) :
    eventProb (fun R : ManifoldLDTNonzeroSample (ZMod p) (ZMod p) n =>
        ((CoveredCubeLDTInputs.ofZModPrimeCanonicalPlotkinDelta
          (p := p)
          (Rand := ManifoldLDTNonzeroSample (ZMod p) (ZMod p) n)
          (n := n) (h := h) (d := d)
          hd localPoly plurality
          (manifoldNonzeroQuery (K := ZMod p) (F := ZMod p) (m := n))
          viewOf accepts
          hδ_pos hδ_lt_two hδ_le_tau hfield_delta hlocalDeg hmax hpair
          hmarginal hcoveredBudget htau hacceptValue hviewMarginal).listCertificate).bottomCandidateEvent
            Good R ∨
          ListSoundness.goodIndexedEvent Good LocalBad R)
      ≤ β + L * δBad +
        L ^ 2 * ((d : ℝ) / (Fintype.card (ZMod p) : ℝ)) + L * δLocal := by
  exact
    sampledReedMullerDPCPBound_ofZModPrimeCanonicalPlotkinDelta_of_budget
      (p := p)
      (Rand := ManifoldLDTNonzeroSample (ZMod p) (ZMod p) n)
      (n := n) (h := h) (d := d)
      hd localPoly plurality
      (manifoldNonzeroQuery (K := ZMod p) (F := ZMod p) (m := n))
      viewOf accepts hδ_pos hδ_lt_two hδ_le_tau hfield_delta hlocalDeg
      hmax hpair hmarginal hcoveredBudget htau hacceptValue hviewMarginal
      Good LocalBad
      (PCP.MRLowDegree.pointMarginalDomination_manifoldNonzeroQuery
        (K := ZMod p) (F := ZMod p) (m := n))
      hBad hLocal hBadCard hGoodCard hPairCard hδBad_nonneg hδLocal_nonneg

end ZModPrimeCoveredCubeDPCP

end

end ReedMuller
end PCP.DHK
