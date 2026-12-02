import PCP.DHK.ReedMuller.DPCP
import Codes.ReedMuller.HeavyListExistence
import Codes.ReedMuller.PlotkinListBound

/-!
# Canonical Reed–Muller list certificates for the covered-cube low-degree test

`listDecoderCertificateOfCoveredCubeAgreement` turns a complete finite heavy Reed–Muller list into
a `ListDecoderCertificate` for the covered-cube low-degree test (LDT).  Here the list is
constructed rather than supplied: under the Plotkin field-size hypothesis `d / |K| ≤ δ² / 4` with
`δ < 2`, the list is the set of all polynomials of total degree at most `d` agreeing with the
plurality word on at least a `τ` fraction of points, and it has at most `2 / δ` elements.  The
file also builds the corresponding `CoveredCubeLDTInputs`, in general and over `ZMod p`.
-/

namespace PCP.DHK
namespace ReedMuller
open Codes.ReedMuller Probability Codes

open scoped BigOperators

noncomputable section

variable {K Rand : Type*}
variable [Field K] [Fintype K] [DecidableEq K]
variable [Fintype Rand]
variable {n h d : ℕ}

omit [Field K] [DecidableEq K] in
/--
If `0 < η < 2` and `d / |K| ≤ η² / 4`, then `d / |K| < 1`, the Schwartz–Zippel condition under
which the heavy Reed–Muller list is finite.
-/
theorem degree_div_card_lt_one_of_le_param_sq_div_four
    {η : ℝ} (hη_pos : 0 < η) (hη_lt_two : η < 2)
    (hfield : (d : ℝ) / (Fintype.card K : ℝ) ≤ η ^ (2 : ℕ) / 4) :
    (d : ℝ) / (Fintype.card K : ℝ) < 1 := by
  have hηsq_lt_four : η ^ (2 : ℕ) < 4 := by
    nlinarith [hη_pos, hη_lt_two]
  have hbudget : η ^ (2 : ℕ) / 4 < 1 := by
    nlinarith
  exact hfield.trans_lt hbudget

/--
The complete heavy Reed–Muller list at threshold `τ` (`lowDegreeHeavyListOfDegreeLtCard`), under
the Plotkin field-size hypothesis `d / |K| ≤ δ² / 4` with `0 < δ < 2`.
-/
def canonicalPlotkinDeltaHeavyList
    (plurality : (Fin n → K) → K) {δ τ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hfield_delta : (d : ℝ) / (Fintype.card K : ℝ) ≤ δ ^ (2 : ℕ) / 4) :
    LowDegreeHeavyList (K := K) (n := n) plurality d τ :=
  lowDegreeHeavyListOfDegreeLtCard
    (K := K) (n := n) (d := d) plurality τ
    (degree_div_card_lt_one_of_le_param_sq_div_four
      (K := K) (d := d) hδ_pos hδ_lt_two hfield_delta)

/-- The polynomials in `canonicalPlotkinDeltaHeavyList`, as a subtype. -/
abbrev CanonicalPlotkinDeltaCandidate
    (plurality : (Fin n → K) → K) {δ τ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hfield_delta : (d : ℝ) / (Fintype.card K : ℝ) ≤ δ ^ (2 : ℕ) / 4) :=
  {P : MvPolynomial (Fin n) K //
    P ∈ (canonicalPlotkinDeltaHeavyList
      (K := K) (n := n) (d := d) (τ := τ) plurality
      hδ_pos hδ_lt_two hfield_delta).candidates}

/--
The covered-cube Reed–Muller list certificate at threshold `τ`, with list-size bound `2 / τ`,
when `0 < τ < 2` and `d / |K| ≤ τ² / 4`.  The finite heavy list and its size bound are built
from the plurality word by low-degree injectivity and Plotkin's bound.
-/
def listDecoderCertificateOfCoveredCubeAgreementCanonicalPlotkin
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
    (hτ_pos : 0 < τ)
    (hτ_lt_two : τ < 2)
    (hfield_tau : (d : ℝ) / (Fintype.card K : ℝ) ≤ τ ^ (2 : ℕ) / 4)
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
    ExternalIngredients.ListDecoderCertificate
      Rand
      {P : MvPolynomial (Fin n) K //
        P ∈ (lowDegreeHeavyListOfDegreeLtCard
          (K := K) (n := n) (d := d) plurality τ
          (degree_div_card_lt_one_of_le_param_sq_div_four
            (K := K) (d := d) hτ_pos hτ_lt_two hfield_tau)).candidates} K := by
  let hfield_lt_one :=
    degree_div_card_lt_one_of_le_param_sq_div_four
      (K := K) (d := d) hτ_pos hτ_lt_two hfield_tau
  let H :=
    lowDegreeHeavyListOfDegreeLtCard
      (K := K) (n := n) (d := d) plurality τ hfield_lt_one
  exact
    listDecoderCertificateOfCoveredCubeAgreement
      (K := K) (Rand := Rand) (n := n) (h := h) (d := d)
      R localPoly plurality point viewOf accepts
      (τ := τ) (εPair := εPair) (β := β) (listSizeBudget := 2 / τ)
      H hfield_lt_one hlocalDeg hmax hpair hmarginal hcoveredBudget hτ
      hacceptValue hviewMarginal (by
        simpa [H] using H.card_le_two_div_tau hτ_pos hfield_tau)

/--
The covered-cube Reed–Muller list certificate at threshold `τ` from a field-size hypothesis
`d / |K| ≤ δ² / 4` at a smaller parameter `δ ≤ τ`, with list-size bound `2 / δ`.
-/
def listDecoderCertificateOfCoveredCubeAgreementCanonicalPlotkinDelta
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
    {δ τ εPair β : ℝ}
    (hδ_pos : 0 < δ)
    (hδ_lt_two : δ < 2)
    (hδ_le_tau : δ ≤ τ)
    (hfield_delta : (d : ℝ) / (Fintype.card K : ℝ) ≤ δ ^ (2 : ℕ) / 4)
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
    ExternalIngredients.ListDecoderCertificate
      Rand
      (CanonicalPlotkinDeltaCandidate
        (K := K) (n := n) (d := d) (τ := τ) plurality
        hδ_pos hδ_lt_two hfield_delta) K := by
  let hfield_lt_one :=
    degree_div_card_lt_one_of_le_param_sq_div_four
      (K := K) (d := d) hδ_pos hδ_lt_two hfield_delta
  let H := canonicalPlotkinDeltaHeavyList
    (K := K) (n := n) (d := d) (τ := τ) plurality
    hδ_pos hδ_lt_two hfield_delta
  have hτ_pos : 0 < τ := hδ_pos.trans_le hδ_le_tau
  have hfield_tau :
      (d : ℝ) / (Fintype.card K : ℝ) ≤ τ ^ (2 : ℕ) / 4 := by
    have hδ_nonneg : 0 ≤ δ := hδ_pos.le
    have hsq : δ ^ (2 : ℕ) ≤ τ ^ (2 : ℕ) :=
      pow_le_pow_left₀ hδ_nonneg hδ_le_tau 2
    exact hfield_delta.trans (div_le_div_of_nonneg_right hsq (by norm_num))
  have hcard : (H.candidates.card : ℝ) ≤ 2 / δ := by
    have hcard_tau : (H.candidates.card : ℝ) ≤ 2 / τ := by
      simpa [H] using H.card_le_two_div_tau hτ_pos hfield_tau
    have hbudget : 2 / τ ≤ 2 / δ := by
      exact div_le_div_of_nonneg_left (by norm_num) hδ_pos hδ_le_tau
    exact hcard_tau.trans hbudget
  exact
    listDecoderCertificateOfCoveredCubeAgreement
      (K := K) (Rand := Rand) (n := n) (h := h) (d := d)
      R localPoly plurality point viewOf accepts
      (τ := τ) (εPair := εPair) (β := β) (listSizeBudget := 2 / δ)
      H hfield_lt_one hlocalDeg hmax hpair hmarginal hcoveredBudget hτ
      hacceptValue hviewMarginal hcard

namespace CoveredCubeLDTInputs

/--
The covered-cube LDT inputs `CoveredCubeLDTInputs` built from the canonical heavy list
`canonicalPlotkinDeltaHeavyList` and its size bound `2 / δ`, under `0 < δ < 2`, `δ ≤ τ` and
`d / |K| ≤ δ² / 4`.
-/
def ofCanonicalPlotkinDelta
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
    {δ τ εPair β : ℝ}
    (hδ_pos : 0 < δ)
    (hδ_lt_two : δ < 2)
    (hδ_le_tau : δ ≤ τ)
    (hfield_delta : (d : ℝ) / (Fintype.card K : ℝ) ≤ δ ^ (2 : ℕ) / 4)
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
    CoveredCubeLDTInputs (K := K) (Rand := Rand) (n := n) (h := h) (d := d) := by
  let hfield_lt_one :=
    degree_div_card_lt_one_of_le_param_sq_div_four
      (K := K) (d := d) hδ_pos hδ_lt_two hfield_delta
  let H :=
    lowDegreeHeavyListOfDegreeLtCard
      (K := K) (n := n) (d := d) plurality τ hfield_lt_one
  have hτ_pos : 0 < τ := hδ_pos.trans_le hδ_le_tau
  have hfield_tau :
      (d : ℝ) / (Fintype.card K : ℝ) ≤ τ ^ (2 : ℕ) / 4 := by
    have hδ_nonneg : 0 ≤ δ := hδ_pos.le
    have hsq : δ ^ (2 : ℕ) ≤ τ ^ (2 : ℕ) :=
      pow_le_pow_left₀ hδ_nonneg hδ_le_tau 2
    exact hfield_delta.trans (div_le_div_of_nonneg_right hsq (by norm_num))
  refine
    { R := R
      localPoly := localPoly
      plurality := plurality
      point := point
      viewOf := viewOf
      accepts := accepts
      tau := τ
      epsPair := εPair
      beta := β
      listSizeBudget := 2 / δ
      heavyList := H
      hfield := hfield_lt_one
      hlocalDeg := hlocalDeg
      hmax := hmax
      hpair := hpair
      hmarginal := hmarginal
      hcoveredBudget := hcoveredBudget
      htau := hτ
      hacceptValue := hacceptValue
      hviewMarginal := hviewMarginal
      hcard := ?_ }
  have hcard_tau : (H.candidates.card : ℝ) ≤ 2 / τ := by
    simpa [H] using H.card_le_two_div_tau hτ_pos hfield_tau
  have hbudget : 2 / τ ≤ 2 / δ := by
    exact div_le_div_of_nonneg_left (by norm_num) hδ_pos hδ_le_tau
  exact hcard_tau.trans hbudget

end CoveredCubeLDTInputs

section PrimeField

variable {p : ℕ} [Fact p.Prime]
variable {Rand : Type*} [Fintype Rand]
variable {n h d : ℕ}
variable [Fintype (Grassmann.Affine.CarrierAffFlat.CoveredCubeSample (ZMod p) (Fin n → ZMod p) h d)]
variable [Nonempty (Grassmann.Affine.CarrierAffFlat (ZMod p) (Fin n → ZMod p) h)]

/--
The covered-cube LDT inputs over `ZMod p` for `d < p`: the prime-field case of
`CoveredCubeLDTInputs.ofCanonicalPlotkinDelta`, with robust Reed–Muller soundness
`zmodPrimePaperRobustReedMullerSoundness`.
-/
def CoveredCubeLDTInputs.ofZModPrimeCanonicalPlotkinDelta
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
        (Grassmann.Affine.FiniteDifference.zmodPrimePaperRobustReedMullerSoundness p n d hd).errorBound
          (Grassmann.Affine.ReedMullerExactification.coveredCubePolynomialVertexErrorSum
            (h := h) (d := d) localPoly plurality)) /
          (1 - (d : ℝ) / (Fintype.card (ZMod p) : ℝ)) ≤ β)
    (hτ : τ ≤ 1 - (εPair + β))
    (hacceptValue :
      ∀ R : Rand, accepts R →
        plurality (point R) =
          Grassmann.Affine.ReedMullerExactification.pointValue localPoly (point R) (viewOf R))
    (hviewMarginal :
      ∀ P : MvPolynomial (Fin n) (ZMod p),
        eventProb (fun R : Rand => localPoly (viewOf R) ≠ P) ≤
          eventProb
            (fun S : Grassmann.Affine.CarrierAffFlat (ZMod p) (Fin n → ZMod p) h =>
              localPoly S ≠ P)) :
    CoveredCubeLDTInputs (K := ZMod p) (Rand := Rand) (n := n) (h := h) (d := d) :=
  CoveredCubeLDTInputs.ofCanonicalPlotkinDelta
    (K := ZMod p) (Rand := Rand) (n := n) (h := h) (d := d)
    (Grassmann.Affine.FiniteDifference.zmodPrimePaperRobustReedMullerSoundness p n d hd)
    localPoly plurality point viewOf accepts
    hδ_pos hδ_lt_two hδ_le_tau hfield_delta hlocalDeg hmax hpair hmarginal
    hcoveredBudget hτ hacceptValue hviewMarginal

end PrimeField

end

end ReedMuller
end PCP.DHK
