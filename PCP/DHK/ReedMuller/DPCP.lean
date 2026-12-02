import Grassmann.Affine.PrimeField.RobustAgreement
import PCP.DHK.LDT.CoveredCubeCertificate
import Codes.ReedMuller.SampledDistributionalSoundness

/-!
# Reed–Muller decodable-PCP soundness from the covered-cube low-degree test

This file derives the soundness bound of the Reed–Muller low-degree test in the decodable PCP
(dPCP) of Dinur–Harsha–Kindler from the covered-cube robust Reed–Muller agreement theorem for
affine flats (`Grassmann.Affine.PrimeField.RobustAgreement`).

The low-degree list decoder is `CoveredCubeLDTInputs.listCertificate`, built by
`listDecoderCertificateOfCoveredCubeAgreement` from the data in `CoveredCubeLDTInputs`.  The
remaining hypotheses of `sampledReedMullerDPCPBound` are the other verifier checks:

* a point marginal for the sampled query;
* bad-candidate soundness for candidates outside the good list;
* local-consistency soundness for good candidates.
-/

namespace PCP.DHK
namespace ReedMuller
open Codes.ReedMuller Probability

open scoped BigOperators

noncomputable section

variable {K Rand : Type*}
variable [Field K] [Fintype K] [DecidableEq K]
variable [Fintype Rand]
variable {n h d : ℕ}

/--
Hypotheses for the covered-cube low-degree-test (LDT) list decoder.

The structure holds a robust Reed–Muller soundness statement `R` for affine flats, the local
degree-`d` polynomials on flats with their plurality decoding, the sampled point and view, a
complete heavy list at threshold `tau` with size at most `listSizeBudget`, and the agreement and
error inequalities linking them.  The verifier checks other than list decoding are hypotheses of
the soundness theorems below.
-/
structure CoveredCubeLDTInputs
    [Fintype (Grassmann.Affine.CarrierAffFlat.CoveredCubeSample K (Fin n → K) h d)]
    [Nonempty (Grassmann.Affine.CarrierAffFlat K (Fin n → K) h)] where
  R : Grassmann.Affine.FiniteDifference.RobustReedMullerSoundness K n d
  localPoly :
    Grassmann.Affine.CarrierAffFlat K (Fin n → K) h →
      MvPolynomial (Fin n) K
  plurality : (Fin n → K) → K
  point : Rand → Fin n → K
  viewOf : Rand → Grassmann.Affine.CarrierAffFlat K (Fin n → K) h
  accepts : Rand → Prop
  tau : ℝ
  epsPair : ℝ
  beta : ℝ
  listSizeBudget : ℝ
  heavyList : LowDegreeHeavyList (K := K) (n := n) plurality d tau
  hfield : (d : ℝ) / (Fintype.card K : ℝ) < 1
  hlocalDeg : ∀ S, (localPoly S).totalDegree ≤ d
  hmax :
    ∀ (x : Fin n → K) (a : K),
      eventProb
          (fun S : Grassmann.Affine.CarrierAffFlat K (Fin n → K) h =>
            Grassmann.Affine.ReedMullerExactification.pointValue localPoly x S = a) ≤
        eventProb
          (fun S : Grassmann.Affine.CarrierAffFlat K (Fin n → K) h =>
            Grassmann.Affine.ReedMullerExactification.pointValue localPoly x S = plurality x)
  hpair :
    Grassmann.Affine.ReedMullerExactification.pointPairDisagreementAvg localPoly ≤ epsPair
  hmarginal :
    eventProb (Grassmann.Affine.FiniteDifference.fullDerivativeReject (d := d) plurality) =
      eventProb
        (fun sample :
          Grassmann.Affine.CarrierAffFlat.CoveredCubeSample K (Fin n → K) h d =>
          Grassmann.Affine.FiniteDifference.fullDerivativeReject (d := d) plurality
            sample.toFull)
  hcoveredBudget :
    (epsPair + R.errorBound
      (Grassmann.Affine.ReedMullerExactification.coveredCubePolynomialVertexErrorSum
        (h := h) (d := d) localPoly plurality)) /
        (1 - (d : ℝ) / (Fintype.card K : ℝ)) ≤ beta
  htau : tau ≤ 1 - (epsPair + beta)
  hacceptValue :
    ∀ R : Rand, accepts R →
      plurality (point R) =
        Grassmann.Affine.ReedMullerExactification.pointValue localPoly (point R) (viewOf R)
  hviewMarginal :
    ∀ P : MvPolynomial (Fin n) K,
      eventProb (fun R : Rand => localPoly (viewOf R) ≠ P) ≤
        eventProb
          (fun S : Grassmann.Affine.CarrierAffFlat K (Fin n → K) h =>
            localPoly S ≠ P)
  hcard : (heavyList.candidates.card : ℝ) ≤ listSizeBudget

namespace CoveredCubeLDTInputs
open Codes

variable [Fintype (Grassmann.Affine.CarrierAffFlat.CoveredCubeSample K (Fin n → K) h d)]
variable [Nonempty (Grassmann.Affine.CarrierAffFlat K (Fin n → K) h)]

/-- The LDT list-decoder certificate obtained from covered-cube agreement, with list error `beta`
and the heavy list as its candidates. -/
def listCertificate (I : CoveredCubeLDTInputs (K := K) (Rand := Rand) (n := n) (h := h) (d := d)) :
    ExternalIngredients.ListDecoderCertificate
      Rand {P : MvPolynomial (Fin n) K // P ∈ I.heavyList.candidates} K :=
  listDecoderCertificateOfCoveredCubeAgreement
    (R := I.R) (localPoly := I.localPoly) (plurality := I.plurality)
    (point := I.point) (viewOf := I.viewOf) (accepts := I.accepts)
    (H := I.heavyList) (hfield := I.hfield) (hlocalDeg := I.hlocalDeg)
    (hmax := I.hmax) (hpair := I.hpair) (hmarginal := I.hmarginal)
    (hcoveredBudget := I.hcoveredBudget) (hτ := I.htau)
    (hacceptValue := I.hacceptValue) (hviewMarginal := I.hviewMarginal)
    (hcard := I.hcard)

/-- The polynomial underlying a candidate of the heavy list. -/
def candidatePolynomial
    (I : CoveredCubeLDTInputs (K := K) (Rand := Rand) (n := n) (h := h) (d := d))
    (P : {P : MvPolynomial (Fin n) K // P ∈ I.heavyList.candidates}) :
    MvPolynomial (Fin n) K :=
  P.1

@[simp] theorem listCertificate_listError
    (I : CoveredCubeLDTInputs (K := K) (Rand := Rand) (n := n) (h := h) (d := d)) :
    (I.listCertificate).listError = I.beta := by
  simp [listCertificate, listDecoderCertificateOfCoveredCubeAgreement,
    LowDegreeHeavyList.toListDecoderCertificate]

@[simp] theorem listCertificate_listSizeBudget
    (I : CoveredCubeLDTInputs (K := K) (Rand := Rand) (n := n) (h := h) (d := d)) :
    (I.listCertificate).listSizeBudget = I.listSizeBudget := by
  simp [listCertificate, listDecoderCertificateOfCoveredCubeAgreement,
    LowDegreeHeavyList.toListDecoderCertificate]

@[simp] theorem listCertificate_accepts
    (I : CoveredCubeLDTInputs (K := K) (Rand := Rand) (n := n) (h := h) (d := d)) :
    (I.listCertificate).accepts = I.accepts := by
  simp [listCertificate, listDecoderCertificateOfCoveredCubeAgreement,
    LowDegreeHeavyList.toListDecoderCertificate]

@[simp] theorem listCertificate_observed
    (I : CoveredCubeLDTInputs (K := K) (Rand := Rand) (n := n) (h := h) (d := d))
    (R : Rand) :
    (I.listCertificate).observed R = I.plurality (I.point R) := by
  simp [listCertificate, listDecoderCertificateOfCoveredCubeAgreement,
    LowDegreeHeavyList.toListDecoderCertificate]

@[simp] theorem listCertificate_candidateValue
    (I : CoveredCubeLDTInputs (K := K) (Rand := Rand) (n := n) (h := h) (d := d))
    (P : {P : MvPolynomial (Fin n) K // P ∈ I.heavyList.candidates}) (R : Rand) :
    (I.listCertificate).candidateValue P R = MvPolynomial.eval (I.point R) P.1 := by
  simp [listCertificate, listDecoderCertificateOfCoveredCubeAgreement,
    LowDegreeHeavyList.toListDecoderCertificate]

/--
Soundness of the Reed–Muller low-degree test from covered-cube data: given a good sublist, the
probability of the bottom-candidate event or a local-consistency failure of a good candidate is at
most `beta + (#bad) δBad + (#ordered good pairs) d / |K| + (#good) δLocal`.
-/
theorem sampledReedMullerDPCPBound
    (I : CoveredCubeLDTInputs (K := K) (Rand := Rand) (n := n) (h := h) (d := d))
    (Good : Finset {P : MvPolynomial (Fin n) K // P ∈ I.heavyList.candidates})
    (LocalBad : {P : MvPolynomial (Fin n) K // P ∈ I.heavyList.candidates} → Rand → Prop)
    {δBad δLocal : ℝ}
    (hPointMarginal :
      ∀ E : (Fin n → K) → Prop,
        eventProb (fun R : Rand => E (I.point R)) ≤ eventProb E)
    (hBad :
      ∀ P : {P : MvPolynomial (Fin n) K // P ∈ I.heavyList.candidates}, P ∉ Good →
        eventProb
            (fun R : Rand =>
              I.accepts R ∧ I.plurality (I.point R) =
                MvPolynomial.eval (I.point R) P.1) ≤
          δBad)
    (hLocal :
      ∀ P : {P : MvPolynomial (Fin n) K // P ∈ I.heavyList.candidates}, P ∈ Good →
        eventProb (LocalBad P) ≤ δLocal) :
    eventProb (fun R : Rand =>
        (I.listCertificate).bottomCandidateEvent Good R ∨
          ListSoundness.goodIndexedEvent Good LocalBad R)
      ≤ I.beta +
        (Fintype.card
          {P : {P : MvPolynomial (Fin n) K // P ∈ I.heavyList.candidates} // P ∉ Good} : ℝ) *
            δBad +
          (Good.offDiag.card : ℝ) * ((d : ℝ) / (Fintype.card K : ℝ)) +
            (Good.card : ℝ) * δLocal := by
  classical
  have hmain :=
    sampledListDecoderError_bound
      (K := K) (Rand := Rand)
      (Candidate := {P : MvPolynomial (Fin n) K // P ∈ I.heavyList.candidates})
      (n := n) (d := d)
      (C := I.listCertificate) (point := I.point)
      (poly := I.candidatePolynomial) (Good := Good) (LocalBad := LocalBad)
      (hValue := by
        intro P R
        rfl)
      (hPointMarginal := hPointMarginal)
      (hDegree := by
        intro P _hP
        exact I.heavyList.degree_mem P.1 P.2)
      (hPoly_ne := by
        intro P Q _hP _hQ hne heq
        exact hne (Subtype.ext heq))
      (hBad := by
        intro P hP
        simpa using hBad P hP)
      (hLocal := hLocal)
  simpa using hmain

/--
The bound of `sampledReedMullerDPCPBound` with the candidate counts replaced by a common bound
`L`: at most `beta + L δBad + L² d / |K| + L δLocal`.
-/
theorem sampledReedMullerDPCPBound_of_budget
    (I : CoveredCubeLDTInputs (K := K) (Rand := Rand) (n := n) (h := h) (d := d))
    (Good : Finset {P : MvPolynomial (Fin n) K // P ∈ I.heavyList.candidates})
    (LocalBad : {P : MvPolynomial (Fin n) K // P ∈ I.heavyList.candidates} → Rand → Prop)
    {δBad δLocal L : ℝ}
    (hPointMarginal :
      ∀ E : (Fin n → K) → Prop,
        eventProb (fun R : Rand => E (I.point R)) ≤ eventProb E)
    (hBad :
      ∀ P : {P : MvPolynomial (Fin n) K // P ∈ I.heavyList.candidates}, P ∉ Good →
        eventProb
            (fun R : Rand =>
              I.accepts R ∧ I.plurality (I.point R) =
                MvPolynomial.eval (I.point R) P.1) ≤
          δBad)
    (hLocal :
      ∀ P : {P : MvPolynomial (Fin n) K // P ∈ I.heavyList.candidates}, P ∈ Good →
        eventProb (LocalBad P) ≤ δLocal)
    (hBadCard :
      (Fintype.card
        {P : {P : MvPolynomial (Fin n) K // P ∈ I.heavyList.candidates} // P ∉ Good} : ℝ) ≤ L)
    (hGoodCard : (Good.card : ℝ) ≤ L)
    (hPairCard : (Good.offDiag.card : ℝ) ≤ L ^ 2)
    (hδBad_nonneg : 0 ≤ δBad)
    (hδLocal_nonneg : 0 ≤ δLocal) :
    eventProb (fun R : Rand =>
        (I.listCertificate).bottomCandidateEvent Good R ∨
          ListSoundness.goodIndexedEvent Good LocalBad R)
      ≤ I.beta + L * δBad +
        L ^ 2 * ((d : ℝ) / (Fintype.card K : ℝ)) + L * δLocal := by
  classical
  have hmain :=
    sampledListDecoderError_bound_of_budget
      (K := K) (Rand := Rand)
      (Candidate := {P : MvPolynomial (Fin n) K // P ∈ I.heavyList.candidates})
      (n := n) (d := d)
      (C := I.listCertificate) (point := I.point)
      (poly := I.candidatePolynomial) (Good := Good) (LocalBad := LocalBad)
      (hValue := by
        intro P R
        rfl)
      (hPointMarginal := hPointMarginal)
      (hDegree := by
        intro P _hP
        exact I.heavyList.degree_mem P.1 P.2)
      (hPoly_ne := by
        intro P Q _hP _hQ hne heq
        exact hne (Subtype.ext heq))
      (hBad := by
        intro P hP
        simpa using hBad P hP)
      (hLocal := hLocal)
      (hBadCard := hBadCard) (hGoodCard := hGoodCard) (hPairCard := hPairCard)
      (hδBad_nonneg := hδBad_nonneg) (hδLocal_nonneg := hδLocal_nonneg)
  simpa using hmain

end CoveredCubeLDTInputs

section PrimeField

variable {p : ℕ} [Fact p.Prime]
variable {Rand : Type*} [Fintype Rand]
variable {n h d : ℕ}
variable [Fintype (Grassmann.Affine.CarrierAffFlat.CoveredCubeSample (ZMod p) (Fin n → ZMod p) h d)]
variable [Nonempty (Grassmann.Affine.CarrierAffFlat (ZMod p) (Fin n → ZMod p) h)]

/--
Covered-cube LDT inputs over `ZMod p` for `d < p`, with the robust Reed–Muller soundness field
instantiated by the prime-field theorem `zmodPrimePaperRobustReedMullerSoundness`.
-/
def CoveredCubeLDTInputs.ofZModPrime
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
        (Grassmann.Affine.FiniteDifference.zmodPrimePaperRobustReedMullerSoundness p n d hd).errorBound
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
    CoveredCubeLDTInputs (K := ZMod p) (Rand := Rand) (n := n) (h := h) (d := d) where
  R := Grassmann.Affine.FiniteDifference.zmodPrimePaperRobustReedMullerSoundness p n d hd
  localPoly := localPoly
  plurality := plurality
  point := point
  viewOf := viewOf
  accepts := accepts
  tau := τ
  epsPair := εPair
  beta := β
  listSizeBudget := listSizeBudget
  heavyList := heavyList
  hfield := Grassmann.Affine.FiniteDifference.zmod_degree_div_card_lt_one (p := p) (d := d) hd
  hlocalDeg := hlocalDeg
  hmax := hmax
  hpair := hpair
  hmarginal := hmarginal
  hcoveredBudget := hcoveredBudget
  htau := htau
  hacceptValue := hacceptValue
  hviewMarginal := hviewMarginal
  hcard := hcard

end PrimeField

end

end ReedMuller
end PCP.DHK
