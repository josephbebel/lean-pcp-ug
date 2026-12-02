import Mathlib.Algebra.MvPolynomial.CommRing
import Grassmann.Affine.FiniteDifference.CoveredCube

/-!
# Robust finite-difference soundness

Robust soundness of the finite-difference low-degree test, stated as the structures
`RobustSoundness` (conclusion: a function of finite-difference degree `≤ d`) and
`RobustReedMullerSoundness` (conclusion: a polynomial of total degree `≤ d`). Given such a
structure, the theorems here combine it with covered-cube local correction: if local functions of
degree `≤ d` on the `h`-dimensional affine flats mostly agree with `f` at the vertices of covered
cubes, then `f` is close to a global low-degree function. Instances over `ZMod p` with `d < p` are
constructed in `Grassmann.Affine.PrimeField.RobustReedMuller`.
-/

namespace Grassmann.Affine

noncomputable section

namespace FiniteDifference

/--
Robust soundness of the degree-`≤ d` finite-difference test, with conclusion in
finite-difference form.

The field `close_of_reject_le` says: if the full `(d+1)`-fold derivative test rejects `f` with
probability at most `δ`, then `f` differs from some function of finite-difference degree `≤ d`
with probability at most `errorBound δ`.
-/
structure RobustSoundness
    (V K : Type*) [Fintype V] [AddCommGroup V] [Ring K] (d : ℕ) where
  errorBound : ℝ → ℝ
  close_of_reject_le :
    ∀ (f : V → K) (δ : ℝ),
      Probability.eventProb (fullDerivativeReject (d := d) f) ≤ δ →
        ∃ g : V → K,
          DegreeLE d g ∧ Probability.eventProb (fun x : V => f x ≠ g x) ≤ errorBound δ

/--
Robust Reed–Muller soundness over `Kⁿ`: if the full `(d+1)`-fold derivative test rejects `f` with
probability at most `δ`, then `f` differs from the evaluation of some polynomial of total degree
`≤ d` with probability at most `errorBound δ`.
-/
structure RobustReedMullerSoundness
    (K : Type*) [Field K] [Fintype K] (n d : ℕ) where
  errorBound : ℝ → ℝ
  close_of_reject_le :
    ∀ (f : (Fin n → K) → K) (δ : ℝ),
      Probability.eventProb (fullDerivativeReject (V := Fin n → K) (K := K) (d := d) f) ≤ δ →
        ∃ P : MvPolynomial (Fin n) K,
          P.totalDegree ≤ d ∧
            Probability.eventProb (fun x : Fin n → K => f x ≠ MvPolynomial.eval x P) ≤
              errorBound δ

end FiniteDifference

namespace CarrierAffFlat

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {h d : ℕ}

/--
Covered-cube local correction plus robust finite-difference soundness: if the local functions
`P S` have degree `≤ d` on their flats and the covered-cube sampler has the same rejection
marginal as the full sampler, then `f` is within `R.errorBound σ` of a function of
finite-difference degree `≤ d`, where `σ` is the summed covered-cube vertex-disagreement
probability.
-/
theorem exists_degreeLE_close_of_coveredCube_localCorrection
    [Fintype V] [Fintype (CoveredCubeSample K V h d)]
    (R : FiniteDifference.RobustSoundness V K d)
    (f : V → K) (P : ∀ S : CarrierAffFlat K V h, LocalFunction S)
    (hlocal :
      ∀ S : CarrierAffFlat K V h, LocalFunction.CarrierDegreeLE d (P S))
    (hmarginal :
      Probability.eventProb (FiniteDifference.fullDerivativeReject (d := d) f) =
        Probability.eventProb
          (fun sample : CoveredCubeSample K V h d =>
            FiniteDifference.fullDerivativeReject (d := d) f sample.toFull)) :
    ∃ g : V → K,
      FiniteDifference.DegreeLE d g ∧
        Probability.eventProb (fun x : V => f x ≠ g x) ≤
          R.errorBound
            (∑ bits : Fin (d + 1) → Bool,
              Probability.eventProb
                (fun sample : CoveredCubeSample K V h d =>
                  FiniteDifference.VertexDisagreement f
                    (coveredCubeLocalValue P sample) sample.base sample.dirs bits)) := by
  exact R.close_of_reject_le f _ <|
    fullDerivativeReject_eventProb_le_coveredCube_vertexErrorSum f P hlocal hmarginal

/--
Version of `exists_degreeLE_close_of_coveredCube_localCorrection` with every vertex-disagreement
probability at most `ε`; the error is `R.errorBound (2^(d+1) · ε)`.
-/
theorem exists_degreeLE_close_of_coveredCube_localCorrection_uniform
    [Fintype V] [Fintype (CoveredCubeSample K V h d)]
    (R : FiniteDifference.RobustSoundness V K d)
    (f : V → K) (P : ∀ S : CarrierAffFlat K V h, LocalFunction S)
    {ε : ℝ}
    (hlocal :
      ∀ S : CarrierAffFlat K V h, LocalFunction.CarrierDegreeLE d (P S))
    (hmarginal :
      Probability.eventProb (FiniteDifference.fullDerivativeReject (d := d) f) =
        Probability.eventProb
          (fun sample : CoveredCubeSample K V h d =>
            FiniteDifference.fullDerivativeReject (d := d) f sample.toFull))
    (hvertex :
      ∀ bits : Fin (d + 1) → Bool,
        Probability.eventProb
          (fun sample : CoveredCubeSample K V h d =>
            FiniteDifference.VertexDisagreement f
              (coveredCubeLocalValue P sample) sample.base sample.dirs bits) ≤ ε) :
    ∃ g : V → K,
      FiniteDifference.DegreeLE d g ∧
        Probability.eventProb (fun x : V => f x ≠ g x) ≤
          R.errorBound ((2 ^ (d + 1) : ℝ) * ε) := by
  exact R.close_of_reject_le f _ <|
    fullDerivativeReject_eventProb_le_coveredCube_vertexError f P hlocal hmarginal hvertex

/--
Covered-cube agreement over `Kⁿ` with polynomial conclusion: under the hypotheses of
`exists_degreeLE_close_of_coveredCube_localCorrection`, `f` is within `R.errorBound σ` of the
evaluation of a polynomial of total degree `≤ d`.
-/
theorem exists_reedMuller_close_of_coveredCube_localCorrection
    {n : ℕ} [Fintype K] [Fintype (CoveredCubeSample K (Fin n → K) h d)]
    (R : FiniteDifference.RobustReedMullerSoundness K n d)
    (f : (Fin n → K) → K)
    (P : ∀ S : CarrierAffFlat K (Fin n → K) h, LocalFunction S)
    (hlocal :
      ∀ S : CarrierAffFlat K (Fin n → K) h,
        LocalFunction.CarrierDegreeLE d (P S))
    (hmarginal :
      Probability.eventProb (FiniteDifference.fullDerivativeReject (d := d) f) =
        Probability.eventProb
          (fun sample : CoveredCubeSample K (Fin n → K) h d =>
            FiniteDifference.fullDerivativeReject (d := d) f sample.toFull)) :
    ∃ Q : MvPolynomial (Fin n) K,
      Q.totalDegree ≤ d ∧
        Probability.eventProb (fun x : Fin n → K => f x ≠ MvPolynomial.eval x Q) ≤
          R.errorBound
            (∑ bits : Fin (d + 1) → Bool,
              Probability.eventProb
                (fun sample : CoveredCubeSample K (Fin n → K) h d =>
                  FiniteDifference.VertexDisagreement f
                    (coveredCubeLocalValue P sample) sample.base sample.dirs bits)) := by
  exact R.close_of_reject_le f _ <|
    fullDerivativeReject_eventProb_le_coveredCube_vertexErrorSum f P hlocal hmarginal

/--
Version of `exists_reedMuller_close_of_coveredCube_localCorrection` with every vertex-disagreement
probability at most `ε`; the error is `R.errorBound (2^(d+1) · ε)`.
-/
theorem exists_reedMuller_close_of_coveredCube_localCorrection_uniform
    {n : ℕ} [Fintype K] [Fintype (CoveredCubeSample K (Fin n → K) h d)]
    (R : FiniteDifference.RobustReedMullerSoundness K n d)
    (f : (Fin n → K) → K)
    (P : ∀ S : CarrierAffFlat K (Fin n → K) h, LocalFunction S)
    {ε : ℝ}
    (hlocal :
      ∀ S : CarrierAffFlat K (Fin n → K) h,
        LocalFunction.CarrierDegreeLE d (P S))
    (hmarginal :
      Probability.eventProb (FiniteDifference.fullDerivativeReject (d := d) f) =
        Probability.eventProb
          (fun sample : CoveredCubeSample K (Fin n → K) h d =>
            FiniteDifference.fullDerivativeReject (d := d) f sample.toFull))
    (hvertex :
      ∀ bits : Fin (d + 1) → Bool,
        Probability.eventProb
          (fun sample : CoveredCubeSample K (Fin n → K) h d =>
            FiniteDifference.VertexDisagreement f
              (coveredCubeLocalValue P sample) sample.base sample.dirs bits) ≤ ε) :
    ∃ Q : MvPolynomial (Fin n) K,
      Q.totalDegree ≤ d ∧
        Probability.eventProb (fun x : Fin n → K => f x ≠ MvPolynomial.eval x Q) ≤
          R.errorBound ((2 ^ (d + 1) : ℝ) * ε) := by
  exact R.close_of_reject_le f _ <|
    fullDerivativeReject_eventProb_le_coveredCube_vertexError f P hlocal hmarginal hvertex

end CarrierAffFlat

end

end Grassmann.Affine
