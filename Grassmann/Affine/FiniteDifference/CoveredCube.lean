import Grassmann.Affine.Gluing.ExactLowDegree
import Grassmann.Affine.FiniteDifference.FullTest

/-!
# Rejection bound for the finite-difference test from local functions on flats

A `CoveredCubeSample` is a `(d + 1)`-dimensional cube in `V` together with an `h`-dimensional
affine flat containing all its vertices. Given a local function `P S` on every `h`-flat `S`, each
of local finite-difference degree `≤ d`, the finite-difference test on a covered cube can reject
`f` only when `f` disagrees with the local function of the covering flat at some vertex. This
bounds the rejection probability over covered-cube samples by a sum of vertex-disagreement
probabilities. The theorems for the full test (uniform base point and directions) assume as a
hypothesis `hmarginal` that its rejection probability equals the rejection probability over
covered-cube samples.
-/

namespace Grassmann.Affine

noncomputable section

namespace CarrierAffFlat

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {h d : ℕ}

/--
A `(d + 1)`-dimensional cube (base point and directions, `full`) together with an `h`-dimensional
affine flat `view` containing all of its vertices (`covers`).
-/
structure CoveredCubeSample (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    (h d : ℕ) where
  full : FiniteDifference.FullDerivativeSample V d
  view : CarrierAffFlat K V h
  covers : CoversCube view full.1 full.2

namespace CoveredCubeSample

/-- Base point of a covered-cube sample. -/
def base (sample : CoveredCubeSample K V h d) : V :=
  sample.full.1

/-- Directions of a covered-cube sample. -/
def dirs (sample : CoveredCubeSample K V h d) : Fin (d + 1) → V :=
  sample.full.2

/-- The sampled covered cube, forgetting the covering affine flat. -/
def toFull (sample : CoveredCubeSample K V h d) :
    FiniteDifference.FullDerivativeSample V d :=
  sample.full

end CoveredCubeSample

/--
The local function of the covering flat, extended by `0` off the flat. Only its values at cube
vertices are used, and those lie in the flat.
-/
def coveredCubeLocalValue
    (P : ∀ S : CarrierAffFlat K V h, LocalFunction S)
    (sample : CoveredCubeSample K V h d) (x : V) : K := by
  classical
  exact if hx : x ∈ sample.view.carrier then
    LocalFunction.evalAt (P sample.view) x hx
  else 0

/-- At a cube vertex, the extension agrees with the local function of the covering flat. -/
theorem coveredCubeLocalValue_vertex
    (P : ∀ S : CarrierAffFlat K V h, LocalFunction S)
    (sample : CoveredCubeSample K V h d) (bits : Fin (d + 1) → Bool) :
    coveredCubeLocalValue P sample
        (FiniteDifference.cubePoint sample.base sample.dirs bits) =
      LocalFunction.evalAt (P sample.view)
        (FiniteDifference.cubePoint sample.base sample.dirs bits)
        (sample.covers bits) := by
  classical
  have hmem :
      FiniteDifference.cubePoint sample.base sample.dirs bits ∈
        sample.view.carrier :=
    sample.covers bits
  simp [coveredCubeLocalValue, hmem]

/--
The alternating sum of the extended local function over the sampled cube equals the alternating
sum of the local function over the same cube inside the flat.
-/
theorem alternatingCubeSum_coveredCubeLocalValue
    (P : ∀ S : CarrierAffFlat K V h, LocalFunction S)
    (sample : CoveredCubeSample K V h d) :
    FiniteDifference.alternatingCubeSum
        (coveredCubeLocalValue P sample) sample.base sample.dirs =
      LocalFunction.carrierAlternatingCubeSum
        sample.view (P sample.view) sample.base sample.dirs sample.covers := by
  unfold FiniteDifference.alternatingCubeSum LocalFunction.carrierAlternatingCubeSum
  apply Finset.sum_congr rfl
  intro bits _hbits
  rw [coveredCubeLocalValue_vertex P sample bits]
  rfl

/--
If every local function has local finite-difference degree `≤ d`, then the extended local function
of each covered-cube sample has zero `(d + 1)`-fold alternating sum on the sampled cube.
-/
theorem alternatingCubeSum_coveredCubeLocalValue_eq_zero_of_local_degreeLE
    (P : ∀ S : CarrierAffFlat K V h, LocalFunction S)
    (hlocal :
      ∀ S : CarrierAffFlat K V h, LocalFunction.CarrierDegreeLE d (P S))
    (sample : CoveredCubeSample K V h d) :
    FiniteDifference.alternatingCubeSum
        (coveredCubeLocalValue P sample) sample.base sample.dirs = 0 := by
  rw [alternatingCubeSum_coveredCubeLocalValue P sample]
  exact hlocal sample.view sample.base sample.dirs sample.covers

/--
Over uniform covered-cube samples, the probability that the finite-difference test rejects `f` is
at most the sum over the `2^(d+1)` vertices of the probability that `f` disagrees with the local
function of the covering flat at that vertex.
-/
theorem coveredCubeReject_eventProb_le_vertexErrorSum
    [Fintype (CoveredCubeSample K V h d)]
    (f : V → K) (P : ∀ S : CarrierAffFlat K V h, LocalFunction S)
    (hlocal :
      ∀ S : CarrierAffFlat K V h, LocalFunction.CarrierDegreeLE d (P S)) :
    Probability.eventProb
        (fun sample : CoveredCubeSample K V h d =>
          FiniteDifference.fullDerivativeReject (d := d) f sample.toFull) ≤
      ∑ bits : Fin (d + 1) → Bool,
        Probability.eventProb
          (fun sample : CoveredCubeSample K V h d =>
            FiniteDifference.VertexDisagreement f
              (coveredCubeLocalValue P sample) sample.base sample.dirs bits) := by
  exact FiniteDifference.derivativeReject_eventProb_le_vertexErrorSum
    (r := d + 1) (Sample := CoveredCubeSample K V h d)
    f (coveredCubeLocalValue P)
    CoveredCubeSample.base CoveredCubeSample.dirs
    (alternatingCubeSum_coveredCubeLocalValue_eq_zero_of_local_degreeLE P hlocal)

/--
The bound of `coveredCubeReject_eventProb_le_vertexErrorSum` for the full finite-difference test,
under the hypothesis `hmarginal` that the full test and the covered-cube test reject `f` with the
same probability.
-/
theorem fullDerivativeReject_eventProb_le_coveredCube_vertexErrorSum
    [Fintype (CoveredCubeSample K V h d)] [Fintype V]
    (f : V → K) (P : ∀ S : CarrierAffFlat K V h, LocalFunction S)
    (hlocal :
      ∀ S : CarrierAffFlat K V h, LocalFunction.CarrierDegreeLE d (P S))
    (hmarginal :
      Probability.eventProb (FiniteDifference.fullDerivativeReject (d := d) f) =
        Probability.eventProb
          (fun sample : CoveredCubeSample K V h d =>
            FiniteDifference.fullDerivativeReject (d := d) f sample.toFull)) :
    Probability.eventProb (FiniteDifference.fullDerivativeReject (d := d) f) ≤
      ∑ bits : Fin (d + 1) → Bool,
        Probability.eventProb
          (fun sample : CoveredCubeSample K V h d =>
            FiniteDifference.VertexDisagreement f
              (coveredCubeLocalValue P sample) sample.base sample.dirs bits) := by
  rw [hmarginal]
  exact coveredCubeReject_eventProb_le_vertexErrorSum f P hlocal

/--
Under the hypothesis `hmarginal` of `fullDerivativeReject_eventProb_le_coveredCube_vertexErrorSum`,
if each vertex disagrees with probability at most `ε`, the full finite-difference test rejects `f`
with probability at most `2^(d+1) * ε`.
-/
theorem fullDerivativeReject_eventProb_le_coveredCube_vertexError
    [Fintype (CoveredCubeSample K V h d)] [Fintype V]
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
    Probability.eventProb (FiniteDifference.fullDerivativeReject (d := d) f) ≤
      (2 ^ (d + 1) : ℝ) * ε := by
  rw [hmarginal]
  exact FiniteDifference.derivativeReject_eventProb_le_vertexError
    (r := d + 1) (Sample := CoveredCubeSample K V h d)
    f (coveredCubeLocalValue P)
    CoveredCubeSample.base CoveredCubeSample.dirs
    (alternatingCubeSum_coveredCubeLocalValue_eq_zero_of_local_degreeLE P hlocal)
    hvertex

end CarrierAffFlat

end

end Grassmann.Affine
