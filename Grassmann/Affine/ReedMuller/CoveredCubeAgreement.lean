import Grassmann.Affine.ReedMuller.RobustAgreement

/-!
# Reed–Muller agreement from covered-cube local correction

This file combines covered-cube local correction with robust Reed–Muller soundness. Given local
polynomials of degree at most `d` on the `h`-dimensional affine flats of `Kⁿ`, and the
plurality-decoded point function, the covered-cube argument bounds the rejection probability of the
full `(d + 1)`-fold finite-difference test by the summed vertex-error probabilities. Robust
soundness then gives a global polynomial close to the plurality function, and Reed–Muller distance
upgrades this to exact agreement of most local polynomials with that global polynomial.

## Main results

* `exists_globalPoly_badView_eventProb_le_of_pair_disagreement_and_coveredCube`: the bound with
  the summed vertex-error probability `coveredCubePolynomialVertexErrorSum`.
* `exists_globalPoly_badView_eventProb_le_of_pair_disagreement_and_coveredCube_uniform`: the same
  bound when every vertex-error probability is at most `εVertex`.
-/

namespace Grassmann.Affine

noncomputable section

namespace ReedMullerExactification

open scoped BigOperators

/-- The event that, at the cube vertex indexed by `bits`, the plurality value differs from the
value of the local polynomial of the covering flat `sample.view`. -/
def coveredCubePolynomialVertexError
    {K : Type*} [Field K] {n h d : ℕ}
    (localPoly : CarrierAffFlat K (Fin n → K) h → MvPolynomial (Fin n) K)
    (plurality : (Fin n → K) → K)
    (bits : Fin (d + 1) → Bool)
    (sample : CarrierAffFlat.CoveredCubeSample K (Fin n → K) h d) : Prop :=
  plurality (FiniteDifference.cubePoint sample.base sample.dirs bits) ≠
    pointValue localPoly
      (FiniteDifference.cubePoint sample.base sample.dirs bits) sample.view

/-- The sum, over the `2^(d+1)` vertices of the cube, of the probability of
`coveredCubePolynomialVertexError` under the covered-cube sampler. -/
def coveredCubePolynomialVertexErrorSum
    {K : Type*} [Field K] [Fintype K] {n h d : ℕ}
    [Fintype (CarrierAffFlat.CoveredCubeSample K (Fin n → K) h d)]
    (localPoly : CarrierAffFlat K (Fin n → K) h → MvPolynomial (Fin n) K)
    (plurality : (Fin n → K) → K) : ℝ :=
  ∑ bits : Fin (d + 1) → Bool,
    Probability.eventProb (coveredCubePolynomialVertexError localPoly plurality bits)

/--
If each local function `P S` is the restriction to the flat `S` of the local polynomial
`localPoly S`, then the covered-cube `VertexDisagreement` event is exactly the local-polynomial
vertex-error event `coveredCubePolynomialVertexError`.
-/
theorem coveredCube_vertexDisagreement_iff_polynomialVertexError
    {K : Type*} [Field K] {n h d : ℕ}
    (localPoly : CarrierAffFlat K (Fin n → K) h → MvPolynomial (Fin n) K)
    (plurality : (Fin n → K) → K)
    (P : ∀ S : CarrierAffFlat K (Fin n → K) h, CarrierAffFlat.LocalFunction S)
    (hrestrict :
      ∀ (S : CarrierAffFlat K (Fin n → K) h) (x : Fin n → K)
        (hx : x ∈ S.carrier),
          CarrierAffFlat.LocalFunction.evalAt (P S) x hx = pointValue localPoly x S)
    (bits : Fin (d + 1) → Bool)
    (sample : CarrierAffFlat.CoveredCubeSample K (Fin n → K) h d) :
    FiniteDifference.VertexDisagreement plurality
        (CarrierAffFlat.coveredCubeLocalValue P sample)
        sample.base sample.dirs bits ↔
      coveredCubePolynomialVertexError localPoly plurality bits sample := by
  unfold FiniteDifference.VertexDisagreement coveredCubePolynomialVertexError
  rw [CarrierAffFlat.coveredCubeLocalValue_vertex P sample bits]
  rw [hrestrict sample.view
    (FiniteDifference.cubePoint sample.base sample.dirs bits) (sample.covers bits)]

/-- Event-probability form of `coveredCube_vertexDisagreement_iff_polynomialVertexError`. -/
theorem coveredCube_vertexDisagreement_eventProb_eq_polynomialVertexError
    {K : Type*} [Field K] [Fintype K] {n h d : ℕ}
    [Fintype (CarrierAffFlat.CoveredCubeSample K (Fin n → K) h d)]
    (localPoly : CarrierAffFlat K (Fin n → K) h → MvPolynomial (Fin n) K)
    (plurality : (Fin n → K) → K)
    (P : ∀ S : CarrierAffFlat K (Fin n → K) h, CarrierAffFlat.LocalFunction S)
    (hrestrict :
      ∀ (S : CarrierAffFlat K (Fin n → K) h) (x : Fin n → K)
        (hx : x ∈ S.carrier),
          CarrierAffFlat.LocalFunction.evalAt (P S) x hx = pointValue localPoly x S)
    (bits : Fin (d + 1) → Bool) :
    Probability.eventProb
        (fun sample : CarrierAffFlat.CoveredCubeSample K (Fin n → K) h d =>
          FiniteDifference.VertexDisagreement plurality
            (CarrierAffFlat.coveredCubeLocalValue P sample)
            sample.base sample.dirs bits) =
      Probability.eventProb (coveredCubePolynomialVertexError localPoly plurality bits) := by
  exact Probability.eventProb_equiv (Equiv.refl _)
    (fun sample : CarrierAffFlat.CoveredCubeSample K (Fin n → K) h d =>
      FiniteDifference.VertexDisagreement plurality
        (CarrierAffFlat.coveredCubeLocalValue P sample)
        sample.base sample.dirs bits)
    (coveredCubePolynomialVertexError localPoly plurality bits)
    (fun sample =>
      coveredCube_vertexDisagreement_iff_polynomialVertexError
        localPoly plurality P hrestrict bits sample)

/--
Low-degree agreement from covered-cube local correction. Suppose the local polynomials have degree
at most `d`, `d / |K| < 1`, the local functions `P S` have degree at most `d` on their flats and
restrict the local polynomials, `plurality` is a plurality value at every point, the average
point-pair disagreement is at most `εPair`, and the covered-cube sampler has the same rejection
marginal as the full cube sampler. Then there is a global polynomial of degree at most `d` that
differs from `localPoly S` with probability at most `(εPair + R.errorBound σ) / (1 - d / |K|)`,
where `σ` is `coveredCubePolynomialVertexErrorSum`.
-/
theorem exists_globalPoly_badView_eventProb_le_of_pair_disagreement_and_coveredCube
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n h d : ℕ}
    [Fintype (CarrierAffFlat.CoveredCubeSample K (Fin n → K) h d)]
    [Nonempty (CarrierAffFlat K (Fin n → K) h)]
    (R : FiniteDifference.RobustReedMullerSoundness K n d)
    (localPoly : CarrierAffFlat K (Fin n → K) h → MvPolynomial (Fin n) K)
    (plurality : (Fin n → K) → K)
    (P : ∀ S : CarrierAffFlat K (Fin n → K) h, CarrierAffFlat.LocalFunction S)
    {εPair : ℝ}
    (hfield : (d : ℝ) / (Fintype.card K : ℝ) < 1)
    (hlocalDegPoly : ∀ S, (localPoly S).totalDegree ≤ d)
    (hlocalCarrier :
      ∀ S : CarrierAffFlat K (Fin n → K) h,
        CarrierAffFlat.LocalFunction.CarrierDegreeLE d (P S))
    (hrestrict :
      ∀ (S : CarrierAffFlat K (Fin n → K) h) (x : Fin n → K)
        (hx : x ∈ S.carrier),
          CarrierAffFlat.LocalFunction.evalAt (P S) x hx = pointValue localPoly x S)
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
  have hcoveredReject :
      Probability.eventProb (FiniteDifference.fullDerivativeReject (d := d) plurality) ≤
        ∑ bits : Fin (d + 1) → Bool,
          Probability.eventProb
            (fun sample : CarrierAffFlat.CoveredCubeSample K (Fin n → K) h d =>
              FiniteDifference.VertexDisagreement plurality
                (CarrierAffFlat.coveredCubeLocalValue P sample)
                sample.base sample.dirs bits) :=
    CarrierAffFlat.fullDerivativeReject_eventProb_le_coveredCube_vertexErrorSum
      plurality P hlocalCarrier hmarginal
  have hsum :
      (∑ bits : Fin (d + 1) → Bool,
          Probability.eventProb
            (fun sample : CarrierAffFlat.CoveredCubeSample K (Fin n → K) h d =>
              FiniteDifference.VertexDisagreement plurality
                (CarrierAffFlat.coveredCubeLocalValue P sample)
                sample.base sample.dirs bits)) =
        coveredCubePolynomialVertexErrorSum (h := h) (d := d) localPoly plurality := by
    unfold coveredCubePolynomialVertexErrorSum
    apply Finset.sum_congr rfl
    intro bits _hbits
    exact coveredCube_vertexDisagreement_eventProb_eq_polynomialVertexError
      localPoly plurality P hrestrict bits
  have hreject :
      Probability.eventProb (FiniteDifference.fullDerivativeReject (d := d) plurality) ≤
        coveredCubePolynomialVertexErrorSum (h := h) (d := d) localPoly plurality := by
    rw [← hsum]
    exact hcoveredReject
  exact exists_globalPoly_badView_eventProb_le_of_pair_disagreement_and_reject
    (R := R) (localPoly := localPoly) (plurality := plurality)
    (hfield := hfield) (hlocalDeg := hlocalDegPoly) (hmax := hmax)
    (hpair := hpair) (hreject := hreject)

/--
Uniform vertex-error form of
`exists_globalPoly_badView_eventProb_le_of_pair_disagreement_and_coveredCube`: if every
vertex-error probability is at most `εVertex`, the bound holds with `2^(d+1) · εVertex` in place of
the summed vertex-error probability.
-/
theorem exists_globalPoly_badView_eventProb_le_of_pair_disagreement_and_coveredCube_uniform
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n h d : ℕ}
    [Fintype (CarrierAffFlat.CoveredCubeSample K (Fin n → K) h d)]
    [Nonempty (CarrierAffFlat K (Fin n → K) h)]
    (R : FiniteDifference.RobustReedMullerSoundness K n d)
    (localPoly : CarrierAffFlat K (Fin n → K) h → MvPolynomial (Fin n) K)
    (plurality : (Fin n → K) → K)
    (P : ∀ S : CarrierAffFlat K (Fin n → K) h, CarrierAffFlat.LocalFunction S)
    {εPair εVertex : ℝ}
    (hfield : (d : ℝ) / (Fintype.card K : ℝ) < 1)
    (hlocalDegPoly : ∀ S, (localPoly S).totalDegree ≤ d)
    (hlocalCarrier :
      ∀ S : CarrierAffFlat K (Fin n → K) h,
        CarrierAffFlat.LocalFunction.CarrierDegreeLE d (P S))
    (hrestrict :
      ∀ (S : CarrierAffFlat K (Fin n → K) h) (x : Fin n → K)
        (hx : x ∈ S.carrier),
          CarrierAffFlat.LocalFunction.evalAt (P S) x hx = pointValue localPoly x S)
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
  have hvertexCovered :
      ∀ bits : Fin (d + 1) → Bool,
        Probability.eventProb
          (fun sample : CarrierAffFlat.CoveredCubeSample K (Fin n → K) h d =>
            FiniteDifference.VertexDisagreement plurality
              (CarrierAffFlat.coveredCubeLocalValue P sample)
              sample.base sample.dirs bits) ≤ εVertex := by
    intro bits
    rw [coveredCube_vertexDisagreement_eventProb_eq_polynomialVertexError
      localPoly plurality P hrestrict bits]
    exact hvertex bits
  have hreject :
      Probability.eventProb (FiniteDifference.fullDerivativeReject (d := d) plurality) ≤
        (2 ^ (d + 1) : ℝ) * εVertex :=
    CarrierAffFlat.fullDerivativeReject_eventProb_le_coveredCube_vertexError
      plurality P hlocalCarrier hmarginal hvertexCovered
  exact exists_globalPoly_badView_eventProb_le_of_pair_disagreement_and_reject
    (R := R) (localPoly := localPoly) (plurality := plurality)
    (hfield := hfield) (hlocalDeg := hlocalDegPoly) (hmax := hmax)
    (hpair := hpair) (hreject := hreject)

end ReedMullerExactification

end

end Grassmann.Affine
