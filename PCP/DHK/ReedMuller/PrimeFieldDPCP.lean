import PCP.DHK.ReedMuller.CanonicalCertificate

/-!
# Prime-field Reed–Muller covered-cube soundness

This file states the soundness bound of the Reed–Muller low-degree test in the decodable PCP of
Dinur–Harsha–Kindler over `ZMod p`, with the low-degree-test data as explicit hypotheses rather
than a `CoveredCubeLDTInputs` record.  One version takes a heavy list with a list-size bound;
the other builds the heavy list from the plurality word under the Plotkin field-size hypothesis.
-/

namespace PCP.DHK
namespace ReedMuller

open scoped BigOperators

noncomputable section

namespace ZModPrimeCoveredCubeDPCP
open Codes.ReedMuller Probability Codes

variable {p : ℕ} [Fact p.Prime]
variable {Rand : Type*} [Fintype Rand]
variable {n h d : ℕ}
variable [Fintype
  (Grassmann.Affine.CarrierAffFlat.CoveredCubeSample (ZMod p) (Fin n → ZMod p) h d)]
variable [Nonempty (Grassmann.Affine.CarrierAffFlat (ZMod p) (Fin n → ZMod p) h)]

/--
The low-degree list-decoder certificate over `ZMod p` obtained from the covered-cube robust
Reed–Muller theorem (`CoveredCubeLDTInputs.ofZModPrime`).
-/
def listCertificate
    (hd : d < p)
    (localPoly :
      Grassmann.Affine.CarrierAffFlat (ZMod p) (Fin n → ZMod p) h →
        MvPolynomial (Fin n) (ZMod p))
    (plurality : (Fin n → ZMod p) → ZMod p)
    (point : Rand → Fin n → ZMod p)
    (viewOf : Rand → Grassmann.Affine.CarrierAffFlat (ZMod p) (Fin n → ZMod p) h)
    (accepts : Rand → Prop)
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
      ∀ R : Rand, accepts R →
        plurality (point R) =
          Grassmann.Affine.ReedMullerExactification.pointValue localPoly (point R) (viewOf R))
    (hviewMarginal :
      ∀ P : MvPolynomial (Fin n) (ZMod p),
        eventProb (fun R : Rand => localPoly (viewOf R) ≠ P) ≤
          eventProb
            (fun S : Grassmann.Affine.CarrierAffFlat (ZMod p) (Fin n → ZMod p) h =>
              localPoly S ≠ P))
    (hcard : (heavyList.candidates.card : ℝ) ≤ listSizeBudget) :
    ExternalIngredients.ListDecoderCertificate
      Rand {P : MvPolynomial (Fin n) (ZMod p) // P ∈ heavyList.candidates} (ZMod p) :=
  (CoveredCubeLDTInputs.ofZModPrime
    (p := p) (Rand := Rand) (n := n) (h := h) (d := d) hd
    localPoly plurality point viewOf accepts
    (τ := τ) (εPair := εPair) (β := β) (listSizeBudget := listSizeBudget)
    heavyList hlocalDeg hmax hpair hmarginal hcoveredBudget htau
    hacceptValue hviewMarginal hcard).listCertificate

/--
Reed–Muller covered-cube soundness over `ZMod p`, with all candidate counts bounded by `L`: the
bottom-candidate or local-consistency failure probability is at most
`β + L δBad + L² d / p + L δLocal`.  This is
`CoveredCubeLDTInputs.sampledReedMullerDPCPBound_of_budget` with explicit hypotheses.
-/
theorem sampledReedMullerDPCPBound_ofZModPrime_of_budget
    (hd : d < p)
    (localPoly :
      Grassmann.Affine.CarrierAffFlat (ZMod p) (Fin n → ZMod p) h →
        MvPolynomial (Fin n) (ZMod p))
    (plurality : (Fin n → ZMod p) → ZMod p)
    (point : Rand → Fin n → ZMod p)
    (viewOf : Rand → Grassmann.Affine.CarrierAffFlat (ZMod p) (Fin n → ZMod p) h)
    (accepts : Rand → Prop)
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
      ∀ R : Rand, accepts R →
        plurality (point R) =
          Grassmann.Affine.ReedMullerExactification.pointValue localPoly (point R) (viewOf R))
    (hviewMarginal :
      ∀ P : MvPolynomial (Fin n) (ZMod p),
        eventProb (fun R : Rand => localPoly (viewOf R) ≠ P) ≤
          eventProb
            (fun S : Grassmann.Affine.CarrierAffFlat (ZMod p) (Fin n → ZMod p) h =>
              localPoly S ≠ P))
    (hcard : (heavyList.candidates.card : ℝ) ≤ listSizeBudget)
    (Good : Finset {P : MvPolynomial (Fin n) (ZMod p) // P ∈ heavyList.candidates})
    (LocalBad :
      {P : MvPolynomial (Fin n) (ZMod p) // P ∈ heavyList.candidates} → Rand → Prop)
    {δBad δLocal L : ℝ}
    (hPointMarginal :
      ∀ E : (Fin n → ZMod p) → Prop,
        eventProb (fun R : Rand => E (point R)) ≤ eventProb E)
    (hBad :
      ∀ P : {P : MvPolynomial (Fin n) (ZMod p) // P ∈ heavyList.candidates},
        P ∉ Good →
          eventProb
              (fun R : Rand =>
                accepts R ∧ plurality (point R) =
                  MvPolynomial.eval (point R) P.1) ≤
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
    eventProb (fun R : Rand =>
        (listCertificate (p := p) (Rand := Rand) (n := n) (h := h) (d := d)
          hd localPoly plurality point viewOf accepts heavyList hlocalDeg hmax
          hpair hmarginal hcoveredBudget htau hacceptValue hviewMarginal hcard).bottomCandidateEvent
            Good R ∨
          ListSoundness.goodIndexedEvent Good LocalBad R)
      ≤ β + L * δBad +
        L ^ 2 * ((d : ℝ) / (Fintype.card (ZMod p) : ℝ)) + L * δLocal := by
  classical
  let I :=
    CoveredCubeLDTInputs.ofZModPrime
      (p := p) (Rand := Rand) (n := n) (h := h) (d := d) hd
      localPoly plurality point viewOf accepts
      (τ := τ) (εPair := εPair) (β := β) (listSizeBudget := listSizeBudget)
      heavyList hlocalDeg hmax hpair hmarginal hcoveredBudget htau
      hacceptValue hviewMarginal hcard
  change eventProb (fun R : Rand =>
      I.listCertificate.bottomCandidateEvent Good R ∨
        ListSoundness.goodIndexedEvent Good LocalBad R)
    ≤ I.beta + L * δBad +
      L ^ 2 * ((d : ℝ) / (Fintype.card (ZMod p) : ℝ)) + L * δLocal
  exact
    CoveredCubeLDTInputs.sampledReedMullerDPCPBound_of_budget
      (K := ZMod p) (Rand := Rand) (n := n) (h := h) (d := d)
      I Good LocalBad hPointMarginal hBad hLocal hBadCard hGoodCard hPairCard
      hδBad_nonneg hδLocal_nonneg

/--
The bound of `sampledReedMullerDPCPBound_ofZModPrime_of_budget` with the heavy list built from
the plurality word (`canonicalPlotkinDeltaHeavyList`) under `0 < δ < 2`, `δ ≤ τ` and
`d / p ≤ δ² / 4`, so no heavy list or list-size bound is supplied.
-/
theorem sampledReedMullerDPCPBound_ofZModPrimeCanonicalPlotkinDelta_of_budget
    (hd : d < p)
    (localPoly :
      Grassmann.Affine.CarrierAffFlat (ZMod p) (Fin n → ZMod p) h →
        MvPolynomial (Fin n) (ZMod p))
    (plurality : (Fin n → ZMod p) → ZMod p)
    (point : Rand → Fin n → ZMod p)
    (viewOf : Rand → Grassmann.Affine.CarrierAffFlat (ZMod p) (Fin n → ZMod p) h)
    (accepts : Rand → Prop)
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
      ∀ R : Rand, accepts R →
        plurality (point R) =
          Grassmann.Affine.ReedMullerExactification.pointValue localPoly (point R) (viewOf R))
    (hviewMarginal :
      ∀ P : MvPolynomial (Fin n) (ZMod p),
        eventProb (fun R : Rand => localPoly (viewOf R) ≠ P) ≤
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
        hδ_pos hδ_lt_two hfield_delta → Rand → Prop)
    {δBad δLocal L : ℝ}
    (hPointMarginal :
      ∀ E : (Fin n → ZMod p) → Prop,
        eventProb (fun R : Rand => E (point R)) ≤ eventProb E)
    (hBad :
      ∀ P : CanonicalPlotkinDeltaCandidate
          (K := ZMod p) (n := n) (d := d) (τ := τ) plurality
          hδ_pos hδ_lt_two hfield_delta,
        P ∉ Good →
          eventProb
              (fun R : Rand =>
                accepts R ∧ plurality (point R) =
                  MvPolynomial.eval (point R) P.1) ≤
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
    eventProb (fun R : Rand =>
        ((CoveredCubeLDTInputs.ofZModPrimeCanonicalPlotkinDelta
          (p := p) (Rand := Rand) (n := n) (h := h) (d := d)
          hd localPoly plurality point viewOf accepts
          hδ_pos hδ_lt_two hδ_le_tau hfield_delta hlocalDeg hmax hpair
          hmarginal hcoveredBudget htau hacceptValue hviewMarginal).listCertificate).bottomCandidateEvent
            Good R ∨
          ListSoundness.goodIndexedEvent Good LocalBad R)
      ≤ β + L * δBad +
        L ^ 2 * ((d : ℝ) / (Fintype.card (ZMod p) : ℝ)) + L * δLocal := by
  classical
  let I :=
    CoveredCubeLDTInputs.ofZModPrimeCanonicalPlotkinDelta
      (p := p) (Rand := Rand) (n := n) (h := h) (d := d)
      hd localPoly plurality point viewOf accepts
      hδ_pos hδ_lt_two hδ_le_tau hfield_delta hlocalDeg hmax hpair hmarginal
      hcoveredBudget htau hacceptValue hviewMarginal
  change eventProb (fun R : Rand =>
      I.listCertificate.bottomCandidateEvent Good R ∨
        ListSoundness.goodIndexedEvent Good LocalBad R)
    ≤ I.beta + L * δBad +
      L ^ 2 * ((d : ℝ) / (Fintype.card (ZMod p) : ℝ)) + L * δLocal
  exact
    CoveredCubeLDTInputs.sampledReedMullerDPCPBound_of_budget
      (K := ZMod p) (Rand := Rand) (n := n) (h := h) (d := d)
      I Good LocalBad hPointMarginal hBad hLocal hBadCard hGoodCard hPairCard
      hδBad_nonneg hδLocal_nonneg

end ZModPrimeCoveredCubeDPCP

end

end ReedMuller
end PCP.DHK
