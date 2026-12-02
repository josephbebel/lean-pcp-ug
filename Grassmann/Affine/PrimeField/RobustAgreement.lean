import Grassmann.Affine.PrimeField.RobustReedMuller
import Grassmann.Affine.ReedMuller.CoveredCubePolynomialAgreement
import Grassmann.Affine.ReedMuller.RobustAgreement

/-!
# Prime-field robust low-degree agreement

The robust low-degree agreement theorems of `Grassmann.Affine.ReedMuller.RobustAgreement`,
`Grassmann.Affine.ReedMuller.CoveredCubePolynomialAgreement` and
`Grassmann.Affine.RobustSoundness.Interface`, specialized to `K = ZMod p` with `d < p`, where the
robust Reed–Muller soundness they take as a parameter is supplied by
`FiniteDifference.zmodPrimePaperRobustReedMullerSoundness`. Each statement concludes that some
global polynomial of total degree `≤ d` agrees with most local views (or with the given
function), with an explicit error bound.
-/

namespace Grassmann.Affine

noncomputable section

namespace ReedMullerExactification

/--
Prime-field robust low-degree agreement from pair disagreement and finite-difference rejection.
Let each view carry a polynomial of total degree `≤ d`, let `plurality x` be a most likely value
at `x`, suppose two independent views disagree at a uniform point with probability at most
`εPair`, and suppose the full finite-difference test rejects `plurality` with probability at most
`δ`. Then some global polynomial of degree `≤ d` differs from the local polynomial on at most a
`(εPair + errorBound δ) / (1 - d / p)` fraction of the views, where `errorBound` is that of
`FiniteDifference.zmodPrimePaperRobustReedMullerSoundness`.
-/
theorem zmodPrime_exists_globalPoly_badView_eventProb_le_of_pair_disagreement_and_reject
    {p : ℕ} [Fact p.Prime]
    {View : Type*} [Fintype View] [Nonempty View]
    {n d : ℕ} (hd : d < p)
    (localPoly : View → MvPolynomial (Fin n) (ZMod p))
    (plurality : (Fin n → ZMod p) → ZMod p)
    {εPair δ : ℝ}
    (hlocalDeg : ∀ view : View, (localPoly view).totalDegree ≤ d)
    (hmax :
      ∀ (x : Fin n → ZMod p) (a : ZMod p),
        Probability.eventProb (fun view : View => pointValue localPoly x view = a) ≤
          Probability.eventProb (fun view : View => pointValue localPoly x view = plurality x))
    (hpair : pointPairDisagreementAvg localPoly ≤ εPair)
    (hreject :
      Probability.eventProb
          (FiniteDifference.fullDerivativeReject
            (V := Fin n → ZMod p) (K := ZMod p) (d := d) plurality) ≤ δ) :
    ∃ globalPoly : MvPolynomial (Fin n) (ZMod p),
      globalPoly.totalDegree ≤ d ∧
        Probability.eventProb (fun view : View => localPoly view ≠ globalPoly) ≤
          (εPair + (FiniteDifference.zmodPrimePaperRobustReedMullerSoundness p n d hd).errorBound δ) /
            (1 - (d : ℝ) / (Fintype.card (ZMod p) : ℝ)) := by
  exact exists_globalPoly_badView_eventProb_le_of_pair_disagreement_and_reject
    (R := FiniteDifference.zmodPrimePaperRobustReedMullerSoundness p n d hd)
    (localPoly := localPoly) (plurality := plurality)
    (hfield := FiniteDifference.zmod_degree_div_card_lt_one (p := p) (d := d) hd)
    (hlocalDeg := hlocalDeg) (hmax := hmax) (hpair := hpair) (hreject := hreject)

/--
The same as `zmodPrime_exists_globalPoly_badView_eventProb_le_of_pair_disagreement_and_reject`,
with pair disagreement bounded through a core sampler: point-pair disagreement has the same
probability as its pullback along `coreToPointPair` (`hmarginal`), implies `coreDisag`, and
`P(coreDisag) ≤ εCore`. The bound is `(εCore + errorBound δ) / (1 - d / p)`.
-/
theorem zmodPrime_exists_globalPoly_badView_eventProb_le_of_core_disagreement_and_reject
    {p : ℕ} [Fact p.Prime]
    {View CoreSample : Type*} [Fintype View] [Nonempty View] [Fintype CoreSample]
    {n d : ℕ} (hd : d < p)
    (localPoly : View → MvPolynomial (Fin n) (ZMod p))
    (plurality : (Fin n → ZMod p) → ZMod p)
    (coreToPointPair : CoreSample → PointViewPairSample (ZMod p) View n)
    (coreDisag : CoreSample → Prop)
    {εCore δ : ℝ}
    (hlocalDeg : ∀ view : View, (localPoly view).totalDegree ≤ d)
    (hmax :
      ∀ (x : Fin n → ZMod p) (a : ZMod p),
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
            (V := Fin n → ZMod p) (K := ZMod p) (d := d) plurality) ≤ δ) :
    ∃ globalPoly : MvPolynomial (Fin n) (ZMod p),
      globalPoly.totalDegree ≤ d ∧
        Probability.eventProb (fun view : View => localPoly view ≠ globalPoly) ≤
          (εCore + (FiniteDifference.zmodPrimePaperRobustReedMullerSoundness p n d hd).errorBound δ) /
            (1 - (d : ℝ) / (Fintype.card (ZMod p) : ℝ)) := by
  exact exists_globalPoly_badView_eventProb_le_of_core_disagreement_and_reject
    (R := FiniteDifference.zmodPrimePaperRobustReedMullerSoundness p n d hd)
    (localPoly := localPoly) (plurality := plurality)
    (coreToPointPair := coreToPointPair) (coreDisag := coreDisag)
    (hfield := FiniteDifference.zmod_degree_div_card_lt_one (p := p) (d := d) hd)
    (hlocalDeg := hlocalDeg) (hmax := hmax) (hmarginal := hmarginal)
    (hsubset := hsubset) (hcore := hcore) (hreject := hreject)

/--
Prime-field robust low-degree agreement from covered-cube local correction, for local
polynomials of total degree `≤ d` on the `h`-flats of `(ZMod p)ⁿ`. If `plurality x` is a most
likely value at `x`, two independent flats through a uniform point disagree there with
probability at most `εPair`, and the finite-difference test on `plurality` has the same rejection
probability under the covered-cube sampler (`hmarginal`), then some global polynomial of degree
`≤ d` differs from the local polynomial on at most a `(εPair + errorBound σ) / (1 - d / p)`
fraction of the flats, where `σ` is `coveredCubePolynomialVertexErrorSum`.
-/
theorem zmodPrime_exists_globalPoly_badView_eventProb_le_of_pair_disagreement_and_polynomialCoveredCube
    {p : ℕ} [Fact p.Prime]
    {n h d : ℕ} (hd : d < p)
    [Fintype (CarrierAffFlat.CoveredCubeSample (ZMod p) (Fin n → ZMod p) h d)]
    [Nonempty (CarrierAffFlat (ZMod p) (Fin n → ZMod p) h)]
    (localPoly :
      CarrierAffFlat (ZMod p) (Fin n → ZMod p) h →
        MvPolynomial (Fin n) (ZMod p))
    (plurality : (Fin n → ZMod p) → ZMod p)
    {εPair : ℝ}
    (hlocalDeg : ∀ S, (localPoly S).totalDegree ≤ d)
    (hmax :
      ∀ (x : Fin n → ZMod p) (a : ZMod p),
        Probability.eventProb
            (fun S : CarrierAffFlat (ZMod p) (Fin n → ZMod p) h =>
              pointValue localPoly x S = a) ≤
          Probability.eventProb
            (fun S : CarrierAffFlat (ZMod p) (Fin n → ZMod p) h =>
              pointValue localPoly x S = plurality x))
    (hpair : pointPairDisagreementAvg localPoly ≤ εPair)
    (hmarginal :
      Probability.eventProb
          (FiniteDifference.fullDerivativeReject
            (V := Fin n → ZMod p) (K := ZMod p) (d := d) plurality) =
        Probability.eventProb
          (fun sample :
            CarrierAffFlat.CoveredCubeSample (ZMod p) (Fin n → ZMod p) h d =>
            FiniteDifference.fullDerivativeReject (d := d) plurality sample.toFull)) :
    ∃ globalPoly : MvPolynomial (Fin n) (ZMod p),
      globalPoly.totalDegree ≤ d ∧
        Probability.eventProb
            (fun S : CarrierAffFlat (ZMod p) (Fin n → ZMod p) h =>
              localPoly S ≠ globalPoly) ≤
          (εPair +
              (FiniteDifference.zmodPrimePaperRobustReedMullerSoundness p n d hd).errorBound
                (coveredCubePolynomialVertexErrorSum
                  (h := h) (d := d) localPoly plurality)) /
            (1 - (d : ℝ) / (Fintype.card (ZMod p) : ℝ)) := by
  exact
    exists_globalPoly_badView_eventProb_le_of_pair_disagreement_and_polynomialCoveredCube
      (R := FiniteDifference.zmodPrimePaperRobustReedMullerSoundness p n d hd)
      (localPoly := localPoly) (plurality := plurality)
      (hfield := FiniteDifference.zmod_degree_div_card_lt_one (p := p) (d := d) hd)
      (hlocalDegPoly := hlocalDeg) (hmax := hmax) (hpair := hpair)
      (hmarginal := hmarginal)

/--
Version of
`zmodPrime_exists_globalPoly_badView_eventProb_le_of_pair_disagreement_and_polynomialCoveredCube`
with every vertex-error probability at most `εVertex`; `σ` becomes `2^(d+1) · εVertex`.
-/
theorem zmodPrime_exists_globalPoly_badView_eventProb_le_of_pair_disagreement_and_polynomialCoveredCube_uniform
    {p : ℕ} [Fact p.Prime]
    {n h d : ℕ} (hd : d < p)
    [Fintype (CarrierAffFlat.CoveredCubeSample (ZMod p) (Fin n → ZMod p) h d)]
    [Nonempty (CarrierAffFlat (ZMod p) (Fin n → ZMod p) h)]
    (localPoly :
      CarrierAffFlat (ZMod p) (Fin n → ZMod p) h →
        MvPolynomial (Fin n) (ZMod p))
    (plurality : (Fin n → ZMod p) → ZMod p)
    {εPair εVertex : ℝ}
    (hlocalDeg : ∀ S, (localPoly S).totalDegree ≤ d)
    (hmax :
      ∀ (x : Fin n → ZMod p) (a : ZMod p),
        Probability.eventProb
            (fun S : CarrierAffFlat (ZMod p) (Fin n → ZMod p) h =>
              pointValue localPoly x S = a) ≤
          Probability.eventProb
            (fun S : CarrierAffFlat (ZMod p) (Fin n → ZMod p) h =>
              pointValue localPoly x S = plurality x))
    (hpair : pointPairDisagreementAvg localPoly ≤ εPair)
    (hmarginal :
      Probability.eventProb
          (FiniteDifference.fullDerivativeReject
            (V := Fin n → ZMod p) (K := ZMod p) (d := d) plurality) =
        Probability.eventProb
          (fun sample :
            CarrierAffFlat.CoveredCubeSample (ZMod p) (Fin n → ZMod p) h d =>
            FiniteDifference.fullDerivativeReject (d := d) plurality sample.toFull))
    (hvertex :
      ∀ bits : Fin (d + 1) → Bool,
        Probability.eventProb (coveredCubePolynomialVertexError localPoly plurality bits) ≤
          εVertex) :
    ∃ globalPoly : MvPolynomial (Fin n) (ZMod p),
      globalPoly.totalDegree ≤ d ∧
        Probability.eventProb
            (fun S : CarrierAffFlat (ZMod p) (Fin n → ZMod p) h =>
              localPoly S ≠ globalPoly) ≤
          (εPair +
              (FiniteDifference.zmodPrimePaperRobustReedMullerSoundness p n d hd).errorBound
                ((2 ^ (d + 1) : ℝ) * εVertex)) /
            (1 - (d : ℝ) / (Fintype.card (ZMod p) : ℝ)) := by
  exact
    exists_globalPoly_badView_eventProb_le_of_pair_disagreement_and_polynomialCoveredCube_uniform
      (R := FiniteDifference.zmodPrimePaperRobustReedMullerSoundness p n d hd)
      (localPoly := localPoly) (plurality := plurality)
      (hfield := FiniteDifference.zmod_degree_div_card_lt_one (p := p) (d := d) hd)
      (hlocalDegPoly := hlocalDeg) (hmax := hmax) (hpair := hpair)
      (hmarginal := hmarginal) (hvertex := hvertex)

end ReedMullerExactification

namespace CarrierAffFlat

/--
Prime-field covered-cube local correction. If every `h`-flat carries a local function of degree
`≤ d` and the finite-difference test on `f` has the same rejection probability under the
covered-cube sampler (`hmarginal`), then `f` differs from some polynomial of total degree `≤ d` on
at most an `errorBound σ` fraction of points, where `σ` is the sum over cube vertices of the
probability that `f` disagrees with the local function at that vertex.
-/
theorem zmodPrime_exists_reedMuller_close_of_coveredCube_localCorrection
    {p n h d : ℕ} [Fact p.Prime] (hd : d < p)
    [Fintype (CoveredCubeSample (ZMod p) (Fin n → ZMod p) h d)]
    (f : (Fin n → ZMod p) → ZMod p)
    (P : ∀ S : CarrierAffFlat (ZMod p) (Fin n → ZMod p) h, LocalFunction S)
    (hlocal :
      ∀ S : CarrierAffFlat (ZMod p) (Fin n → ZMod p) h,
        LocalFunction.CarrierDegreeLE d (P S))
    (hmarginal :
      Probability.eventProb (FiniteDifference.fullDerivativeReject (d := d) f) =
        Probability.eventProb
          (fun sample : CoveredCubeSample (ZMod p) (Fin n → ZMod p) h d =>
            FiniteDifference.fullDerivativeReject (d := d) f sample.toFull)) :
    ∃ Q : MvPolynomial (Fin n) (ZMod p),
      Q.totalDegree ≤ d ∧
        Probability.eventProb (fun x : Fin n → ZMod p => f x ≠ MvPolynomial.eval x Q) ≤
          (FiniteDifference.zmodPrimePaperRobustReedMullerSoundness p n d hd).errorBound
            (∑ bits : Fin (d + 1) → Bool,
              Probability.eventProb
                (fun sample : CoveredCubeSample (ZMod p) (Fin n → ZMod p) h d =>
                  FiniteDifference.VertexDisagreement f
                    (coveredCubeLocalValue P sample) sample.base sample.dirs bits)) := by
  exact exists_reedMuller_close_of_coveredCube_localCorrection
    (R := FiniteDifference.zmodPrimePaperRobustReedMullerSoundness p n d hd)
    (f := f) (P := P) (hlocal := hlocal) (hmarginal := hmarginal)

/--
Version of `zmodPrime_exists_reedMuller_close_of_coveredCube_localCorrection` with every
vertex-disagreement probability at most `ε`; the error is `errorBound (2^(d+1) · ε)`.
-/
theorem zmodPrime_exists_reedMuller_close_of_coveredCube_localCorrection_uniform
    {p n h d : ℕ} [Fact p.Prime] (hd : d < p)
    [Fintype (CoveredCubeSample (ZMod p) (Fin n → ZMod p) h d)]
    (f : (Fin n → ZMod p) → ZMod p)
    (P : ∀ S : CarrierAffFlat (ZMod p) (Fin n → ZMod p) h, LocalFunction S)
    {ε : ℝ}
    (hlocal :
      ∀ S : CarrierAffFlat (ZMod p) (Fin n → ZMod p) h,
        LocalFunction.CarrierDegreeLE d (P S))
    (hmarginal :
      Probability.eventProb (FiniteDifference.fullDerivativeReject (d := d) f) =
        Probability.eventProb
          (fun sample : CoveredCubeSample (ZMod p) (Fin n → ZMod p) h d =>
            FiniteDifference.fullDerivativeReject (d := d) f sample.toFull))
    (hvertex :
      ∀ bits : Fin (d + 1) → Bool,
        Probability.eventProb
          (fun sample : CoveredCubeSample (ZMod p) (Fin n → ZMod p) h d =>
            FiniteDifference.VertexDisagreement f
              (coveredCubeLocalValue P sample) sample.base sample.dirs bits) ≤ ε) :
    ∃ Q : MvPolynomial (Fin n) (ZMod p),
      Q.totalDegree ≤ d ∧
        Probability.eventProb (fun x : Fin n → ZMod p => f x ≠ MvPolynomial.eval x Q) ≤
          (FiniteDifference.zmodPrimePaperRobustReedMullerSoundness p n d hd).errorBound
            ((2 ^ (d + 1) : ℝ) * ε) := by
  exact exists_reedMuller_close_of_coveredCube_localCorrection_uniform
    (R := FiniteDifference.zmodPrimePaperRobustReedMullerSoundness p n d hd)
    (f := f) (P := P) (hlocal := hlocal) (hmarginal := hmarginal)
    (hvertex := hvertex)

end CarrierAffFlat

end

end Grassmann.Affine
