import Grassmann.Affine.FiniteDifference.PolynomialEval
import Grassmann.Affine.ReedMuller.CoveredCubeAgreement

/-!
# Covered-cube agreement for ambient polynomial views

`Grassmann.Affine.ReedMuller.CoveredCubeAgreement` proves the covered-cube agreement theorem for an
explicit family of local functions on affine flats (`CarrierAffFlat.LocalFunction`), assuming
those functions have finite-difference degree at most `d` and agree with the local polynomials.
This file takes the local functions to be the restrictions of the local polynomials themselves and
derives the finite-difference degree bound from the total-degree bound, so the agreement theorems
need only `totalDegree ≤ d` for the local polynomials.
-/

namespace Grassmann.Affine

noncomputable section

namespace CarrierAffFlat

variable {K : Type*} [Field K] {n h d : ℕ}

/-- The restriction of an ambient polynomial `P` to the point set of the affine flat `S`. -/
def ambientPolynomialLocalFunction
    (S : CarrierAffFlat K (Fin n → K) h) (P : MvPolynomial (Fin n) K) :
    LocalFunction S :=
  fun x => MvPolynomial.eval x.1 P

/-- The ambient polynomial restriction evaluates to ordinary ambient polynomial evaluation. -/
theorem ambientPolynomialLocalFunction_evalAt
    (S : CarrierAffFlat K (Fin n → K) h) (P : MvPolynomial (Fin n) K)
    (x : Fin n → K) (hx : x ∈ S.carrier) :
    LocalFunction.evalAt (ambientPolynomialLocalFunction S P) x hx =
      MvPolynomial.eval x P := by
  rfl

/--
An ambient polynomial of total degree `≤ d`, restricted to an affine flat, has finite-difference
degree `≤ d` on that flat (`LocalFunction.CarrierDegreeLE`).
-/
theorem ambientPolynomialLocalFunction_carrierDegreeLE
    (S : CarrierAffFlat K (Fin n → K) h) (P : MvPolynomial (Fin n) K)
    (hP : P.totalDegree ≤ d) :
    LocalFunction.CarrierDegreeLE d (ambientPolynomialLocalFunction S P) := by
  intro x dirs hverts
  have hdeg :=
    FiniteDifference.degreeLE_eval_of_totalDegree_le (K := K) (d := d) P hP
  simpa [LocalFunction.CarrierDegreeLE, LocalFunction.carrierAlternatingCubeSum,
    ambientPolynomialLocalFunction, FiniteDifference.alternatingCubeSum]
    using hdeg x dirs

end CarrierAffFlat

namespace ReedMullerExactification

open scoped BigOperators

/--
Low-degree agreement from covered-cube local correction, for local polynomials of total degree at
most `d`: under the hypotheses of
`exists_globalPoly_badView_eventProb_le_of_pair_disagreement_and_coveredCube` (without the
local-function hypotheses), some global polynomial of degree at most `d` differs from `localPoly S`
with probability at most `(εPair + R.errorBound σ) / (1 - d / |K|)`, where `σ` is
`coveredCubePolynomialVertexErrorSum`.
-/
theorem exists_globalPoly_badView_eventProb_le_of_pair_disagreement_and_polynomialCoveredCube
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n h d : ℕ}
    [Fintype (CarrierAffFlat.CoveredCubeSample K (Fin n → K) h d)]
    [Nonempty (CarrierAffFlat K (Fin n → K) h)]
    (R : FiniteDifference.RobustReedMullerSoundness K n d)
    (localPoly : CarrierAffFlat K (Fin n → K) h → MvPolynomial (Fin n) K)
    (plurality : (Fin n → K) → K)
    {εPair : ℝ}
    (hfield : (d : ℝ) / (Fintype.card K : ℝ) < 1)
    (hlocalDegPoly : ∀ S, (localPoly S).totalDegree ≤ d)
    (hmax :
      ∀ (x : Fin n → K) (a : K),
        Probability.eventProb (fun S : CarrierAffFlat K (Fin n → K) h =>
          pointValue localPoly x S = a) ≤
        Probability.eventProb (fun S : CarrierAffFlat K (Fin n → K) h =>
          pointValue localPoly x S = plurality x))
    (hpair : pointPairDisagreementAvg localPoly ≤ εPair)
    (hmarginal :
      Probability.eventProb (FiniteDifference.fullDerivativeReject (d := d) plurality) =
        Probability.eventProb
          (fun sample : CarrierAffFlat.CoveredCubeSample K (Fin n → K) h d =>
            FiniteDifference.fullDerivativeReject (d := d) plurality sample.toFull)) :
    ∃ globalPoly : MvPolynomial (Fin n) K,
      globalPoly.totalDegree ≤ d ∧
        Probability.eventProb (fun S : CarrierAffFlat K (Fin n → K) h =>
            localPoly S ≠ globalPoly) ≤
          (εPair + R.errorBound
            (coveredCubePolynomialVertexErrorSum
              (h := h) (d := d) localPoly plurality)) /
            (1 - (d : ℝ) / (Fintype.card K : ℝ)) := by
  classical
  let P : ∀ S : CarrierAffFlat K (Fin n → K) h, CarrierAffFlat.LocalFunction S :=
    fun S => CarrierAffFlat.ambientPolynomialLocalFunction S (localPoly S)
  have hlocalCarrier :
      ∀ S : CarrierAffFlat K (Fin n → K) h,
        CarrierAffFlat.LocalFunction.CarrierDegreeLE d (P S) := by
    intro S
    exact CarrierAffFlat.ambientPolynomialLocalFunction_carrierDegreeLE
      S (localPoly S) (hlocalDegPoly S)
  have hrestrict :
      ∀ (S : CarrierAffFlat K (Fin n → K) h) (x : Fin n → K)
        (hx : x ∈ S.carrier),
          CarrierAffFlat.LocalFunction.evalAt (P S) x hx = pointValue localPoly x S := by
    intro S x hx
    simp [P, CarrierAffFlat.ambientPolynomialLocalFunction_evalAt, pointValue]
  exact exists_globalPoly_badView_eventProb_le_of_pair_disagreement_and_coveredCube
    (R := R) (localPoly := localPoly) (plurality := plurality)
    (P := P) (hfield := hfield) (hlocalDegPoly := hlocalDegPoly)
    (hlocalCarrier := hlocalCarrier) (hrestrict := hrestrict)
    (hmax := hmax) (hpair := hpair) (hmarginal := hmarginal)

/--
Uniform vertex-error version of
`exists_globalPoly_badView_eventProb_le_of_pair_disagreement_and_polynomialCoveredCube`: if every
vertex-error probability is at most `εVertex`, the bound holds with `2^(d+1) · εVertex` in place of
`σ`.
-/
theorem exists_globalPoly_badView_eventProb_le_of_pair_disagreement_and_polynomialCoveredCube_uniform
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n h d : ℕ}
    [Fintype (CarrierAffFlat.CoveredCubeSample K (Fin n → K) h d)]
    [Nonempty (CarrierAffFlat K (Fin n → K) h)]
    (R : FiniteDifference.RobustReedMullerSoundness K n d)
    (localPoly : CarrierAffFlat K (Fin n → K) h → MvPolynomial (Fin n) K)
    (plurality : (Fin n → K) → K)
    {εPair εVertex : ℝ}
    (hfield : (d : ℝ) / (Fintype.card K : ℝ) < 1)
    (hlocalDegPoly : ∀ S, (localPoly S).totalDegree ≤ d)
    (hmax :
      ∀ (x : Fin n → K) (a : K),
        Probability.eventProb (fun S : CarrierAffFlat K (Fin n → K) h =>
          pointValue localPoly x S = a) ≤
        Probability.eventProb (fun S : CarrierAffFlat K (Fin n → K) h =>
          pointValue localPoly x S = plurality x))
    (hpair : pointPairDisagreementAvg localPoly ≤ εPair)
    (hmarginal :
      Probability.eventProb (FiniteDifference.fullDerivativeReject (d := d) plurality) =
        Probability.eventProb
          (fun sample : CarrierAffFlat.CoveredCubeSample K (Fin n → K) h d =>
            FiniteDifference.fullDerivativeReject (d := d) plurality sample.toFull))
    (hvertex :
      ∀ bits : Fin (d + 1) → Bool,
        Probability.eventProb (coveredCubePolynomialVertexError localPoly plurality bits) ≤
          εVertex) :
    ∃ globalPoly : MvPolynomial (Fin n) K,
      globalPoly.totalDegree ≤ d ∧
        Probability.eventProb (fun S : CarrierAffFlat K (Fin n → K) h =>
            localPoly S ≠ globalPoly) ≤
          (εPair + R.errorBound ((2 ^ (d + 1) : ℝ) * εVertex)) /
            (1 - (d : ℝ) / (Fintype.card K : ℝ)) := by
  classical
  let P : ∀ S : CarrierAffFlat K (Fin n → K) h, CarrierAffFlat.LocalFunction S :=
    fun S => CarrierAffFlat.ambientPolynomialLocalFunction S (localPoly S)
  have hlocalCarrier :
      ∀ S : CarrierAffFlat K (Fin n → K) h,
        CarrierAffFlat.LocalFunction.CarrierDegreeLE d (P S) := by
    intro S
    exact CarrierAffFlat.ambientPolynomialLocalFunction_carrierDegreeLE
      S (localPoly S) (hlocalDegPoly S)
  have hrestrict :
      ∀ (S : CarrierAffFlat K (Fin n → K) h) (x : Fin n → K)
        (hx : x ∈ S.carrier),
          CarrierAffFlat.LocalFunction.evalAt (P S) x hx = pointValue localPoly x S := by
    intro S x hx
    simp [P, CarrierAffFlat.ambientPolynomialLocalFunction_evalAt, pointValue]
  exact exists_globalPoly_badView_eventProb_le_of_pair_disagreement_and_coveredCube_uniform
    (R := R) (localPoly := localPoly) (plurality := plurality)
    (P := P) (hfield := hfield) (hlocalDegPoly := hlocalDegPoly)
    (hlocalCarrier := hlocalCarrier) (hrestrict := hrestrict)
    (hmax := hmax) (hpair := hpair) (hmarginal := hmarginal)
    (hvertex := hvertex)

end ReedMullerExactification

end

end Grassmann.Affine
