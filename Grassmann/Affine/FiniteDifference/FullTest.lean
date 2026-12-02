import Grassmann.Affine.FiniteDifference.Degree
import Probability.Events.Zero

/-!
# The full finite-difference test

The finite-difference low-degree test with uniform samples: draw a base point `x` and `d + 1`
directions uniformly from `V`, and reject when the alternating cube sum of `f` is nonzero. Zero
rejection probability is equivalent to finite-difference degree `≤ d`
(`fullDerivativeReject_eventProb_eq_zero_iff_degreeLE`). The file also specializes the
local-to-global rejection bounds of `Grassmann.Affine.FiniteDifference.Basic` to this sampler.
-/

namespace Grassmann.Affine

noncomputable section

namespace FiniteDifference

variable {V K : Type*} {d : ℕ}

/-- A sample of the degree-`≤ d` finite-difference test: a base point and `d + 1` directions. -/
abbrev FullDerivativeSample (V : Type*) (d : ℕ) :=
  V × (Fin (d + 1) → V)

/-- Base point of a full finite-difference test sample. -/
def fullDerivativeBase (sample : FullDerivativeSample V d) : V :=
  sample.1

/-- Direction tuple of a full finite-difference test sample. -/
def fullDerivativeDirs (sample : FullDerivativeSample V d) : Fin (d + 1) → V :=
  sample.2

/-- The degree-`≤ d` finite-difference test rejects `f` on `sample`: the alternating sum of `f` over
the sampled `(d + 1)`-cube is nonzero. -/
def fullDerivativeReject [AddCommMonoid V] [Ring K]
    (f : V → K) (sample : FullDerivativeSample V d) : Prop :=
  SampleDerivativeReject f fullDerivativeBase fullDerivativeDirs sample

/-- Pointwise expansion of the full finite-difference rejection event. -/
theorem fullDerivativeReject_iff [AddCommMonoid V] [Ring K]
    (f : V → K) (sample : FullDerivativeSample V d) :
    fullDerivativeReject (d := d) f sample ↔
      alternatingCubeSum f sample.1 sample.2 ≠ 0 := by
  rfl

/-- Degree `≤ d` functions never reject the full finite-difference test. -/
theorem not_fullDerivativeReject_of_degreeLE [AddCommMonoid V] [Ring K]
    {f : V → K} (hdeg : DegreeLE d f) (sample : FullDerivativeSample V d) :
    ¬ fullDerivativeReject (d := d) f sample :=
  not_sampleDerivativeReject_of_degreeLE hdeg fullDerivativeBase fullDerivativeDirs sample

/--
If the full `(d + 1)`-cube test rejects `f` with probability zero, then `f` has finite-difference
degree `≤ d`.
-/
theorem degreeLE_of_fullDerivativeReject_eventProb_eq_zero
    [Fintype V] [Nonempty V] [AddCommMonoid V] [Ring K]
    {f : V → K}
    (hzero : Probability.eventProb (fullDerivativeReject (d := d) f) = 0) :
    DegreeLE d f := by
  intro x dirs
  have hnot :
      ¬ fullDerivativeReject (d := d) f (x, dirs) :=
    (Probability.eventProb_eq_zero_iff_forall_not
      (fullDerivativeReject (d := d) f)).1 hzero (x, dirs)
  exact not_not.mp hnot

/--
The full finite-difference test has zero rejection probability iff the tested
function has finite-difference degree at most `d`.
-/
theorem fullDerivativeReject_eventProb_eq_zero_iff_degreeLE
    [Fintype V] [Nonempty V] [AddCommMonoid V] [Ring K]
    {f : V → K} :
    Probability.eventProb (fullDerivativeReject (d := d) f) = 0 ↔ DegreeLE d f := by
  constructor
  · exact degreeLE_of_fullDerivativeReject_eventProb_eq_zero
  · intro hdeg
    rw [(Probability.eventProb_eq_zero_iff_forall_not
      (fullDerivativeReject (d := d) f)).2]
    exact not_fullDerivativeReject_of_degreeLE hdeg

/--
Local-to-global bound for the full sampler. If each sample carries a local function with zero
alternating sum on the sampled cube, and for each fixed vertex `f` disagrees with the local
function with probability at most `ε`, then the full test rejects with probability at most
`2^(d+1) ε`.
-/
theorem fullDerivativeReject_eventProb_le_vertexError
    [Fintype V] [AddCommMonoid V] [Ring K]
    (f : V → K) (localFn : FullDerivativeSample V d → V → K) {ε : ℝ}
    (hlocalZero :
      ∀ sample : FullDerivativeSample V d,
        alternatingCubeSum (localFn sample) sample.1 sample.2 = 0)
    (hvertex :
      ∀ bits : Fin (d + 1) → Bool,
        Probability.eventProb
          (fun sample : FullDerivativeSample V d =>
            VertexDisagreement f (localFn sample) sample.1 sample.2 bits) ≤ ε) :
    Probability.eventProb (fullDerivativeReject (d := d) f) ≤ (2 ^ (d + 1) : ℝ) * ε := by
  exact derivativeReject_eventProb_le_vertexError
    (r := d + 1) (Sample := FullDerivativeSample V d)
    f localFn fullDerivativeBase fullDerivativeDirs
    (by intro sample; exact hlocalZero sample)
    hvertex

/--
The bound of `fullDerivativeReject_eventProb_le_vertexError` with local functions of degree `≤ d`:
the rejection probability is at most `2^(d+1) ε`.
-/
theorem fullDerivativeReject_eventProb_le_vertexError_of_localDegreeLE
    [Fintype V] [AddCommMonoid V] [Ring K]
    (f : V → K) (localFn : FullDerivativeSample V d → V → K) {ε : ℝ}
    (hlocalDegree :
      ∀ sample : FullDerivativeSample V d, DegreeLE d (localFn sample))
    (hvertex :
      ∀ bits : Fin (d + 1) → Bool,
        Probability.eventProb
          (fun sample : FullDerivativeSample V d =>
            VertexDisagreement f (localFn sample) sample.1 sample.2 bits) ≤ ε) :
    Probability.eventProb (fullDerivativeReject (d := d) f) ≤ (2 ^ (d + 1) : ℝ) * ε := by
  exact fullDerivativeReject_eventProb_le_vertexError f localFn
    (fun sample => hlocalDegree sample sample.1 sample.2) hvertex

/--
Local-to-global bound for the full sampler with a separate error for each vertex: the rejection
probability is at most the sum over vertices of the vertex-disagreement probabilities.
-/
theorem fullDerivativeReject_eventProb_le_vertexErrorSum
    [Fintype V] [AddCommMonoid V] [Ring K]
    (f : V → K) (localFn : FullDerivativeSample V d → V → K)
    (hlocalZero :
      ∀ sample : FullDerivativeSample V d,
        alternatingCubeSum (localFn sample) sample.1 sample.2 = 0) :
    Probability.eventProb (fullDerivativeReject (d := d) f) ≤
      ∑ bits : Fin (d + 1) → Bool,
        Probability.eventProb
          (fun sample : FullDerivativeSample V d =>
            VertexDisagreement f (localFn sample) sample.1 sample.2 bits) := by
  exact derivativeReject_eventProb_le_vertexErrorSum
    (r := d + 1) (Sample := FullDerivativeSample V d)
    f localFn fullDerivativeBase fullDerivativeDirs
    (by intro sample; exact hlocalZero sample)

/--
The bound of `fullDerivativeReject_eventProb_le_vertexErrorSum` with local functions of degree
`≤ d`.
-/
theorem fullDerivativeReject_eventProb_le_vertexErrorSum_of_localDegreeLE
    [Fintype V] [AddCommMonoid V] [Ring K]
    (f : V → K) (localFn : FullDerivativeSample V d → V → K)
    (hlocalDegree :
      ∀ sample : FullDerivativeSample V d, DegreeLE d (localFn sample)) :
    Probability.eventProb (fullDerivativeReject (d := d) f) ≤
      ∑ bits : Fin (d + 1) → Bool,
        Probability.eventProb
          (fun sample : FullDerivativeSample V d =>
            VertexDisagreement f (localFn sample) sample.1 sample.2 bits) := by
  exact fullDerivativeReject_eventProb_le_vertexErrorSum f localFn
    (fun sample => hlocalDegree sample sample.1 sample.2)

/--
If every cube carries a local function with zero alternating sum and `f` agrees with it on all
vertices of the cube, then `f` has degree `≤ d`.
-/
theorem degreeLE_of_fullLocalCorrection
    [AddCommMonoid V] [Ring K]
    (f : V → K) (localFn : FullDerivativeSample V d → V → K)
    (hlocalZero :
      ∀ sample : FullDerivativeSample V d,
        alternatingCubeSum (localFn sample) sample.1 sample.2 = 0)
    (hvertex :
      ∀ (sample : FullDerivativeSample V d) (bits : Fin (d + 1) → Bool),
        f (cubePoint sample.1 sample.2 bits) =
          localFn sample (cubePoint sample.1 sample.2 bits)) :
    DegreeLE d f := by
  intro x dirs
  let sample : FullDerivativeSample V d := (x, dirs)
  have hsum := alternatingCubeSum_congr_on_vertices (K := K)
    (f := f) (g := localFn sample) (x := x) (dirs := dirs)
    (fun bits => hvertex sample bits)
  rw [hsum]
  exact hlocalZero sample

/--
If every cube carries a local function of degree `≤ d` and `f` agrees with it on all vertices of the
cube, then `f` has degree `≤ d`.
-/
theorem degreeLE_of_fullLocalCorrection_degreeLE
    [AddCommMonoid V] [Ring K]
    (f : V → K) (localFn : FullDerivativeSample V d → V → K)
    (hlocalDegree :
      ∀ sample : FullDerivativeSample V d, DegreeLE d (localFn sample))
    (hvertex :
      ∀ (sample : FullDerivativeSample V d) (bits : Fin (d + 1) → Bool),
        f (cubePoint sample.1 sample.2 bits) =
          localFn sample (cubePoint sample.1 sample.2 bits)) :
    DegreeLE d f := by
  exact degreeLE_of_fullLocalCorrection f localFn
    (fun sample => hlocalDegree sample sample.1 sample.2) hvertex

/--
If every sampled local function has zero alternating sum on its cube and each fixed vertex
disagreement event has probability zero, then the full test rejects `f` with probability zero, so
`f` has degree `≤ d`.
-/
theorem degreeLE_of_fullLocalCorrection_vertexError_eventProb_zero
    [Fintype V] [Nonempty V] [AddCommMonoid V] [Ring K]
    (f : V → K) (localFn : FullDerivativeSample V d → V → K)
    (hlocalZero :
      ∀ sample : FullDerivativeSample V d,
        alternatingCubeSum (localFn sample) sample.1 sample.2 = 0)
    (hvertexZero :
      ∀ bits : Fin (d + 1) → Bool,
        Probability.eventProb
          (fun sample : FullDerivativeSample V d =>
            VertexDisagreement f (localFn sample) sample.1 sample.2 bits) = 0) :
    DegreeLE d f := by
  have hreject_le :
      Probability.eventProb (fullDerivativeReject (d := d) f) ≤ 0 := by
    calc
      Probability.eventProb (fullDerivativeReject (d := d) f) ≤
          ∑ bits : Fin (d + 1) → Bool,
            Probability.eventProb
              (fun sample : FullDerivativeSample V d =>
                VertexDisagreement f (localFn sample) sample.1 sample.2 bits) :=
            fullDerivativeReject_eventProb_le_vertexErrorSum f localFn hlocalZero
      _ = 0 := by
            simp [hvertexZero]
  have hreject_zero :
      Probability.eventProb (fullDerivativeReject (d := d) f) = 0 := by
    exact le_antisymm hreject_le (Probability.eventProb_nonneg _)
  exact degreeLE_of_fullDerivativeReject_eventProb_eq_zero hreject_zero

/--
The statement of `degreeLE_of_fullLocalCorrection_vertexError_eventProb_zero` with local functions
of degree `≤ d`.
-/
theorem degreeLE_of_fullLocalCorrection_degreeLE_vertexError_eventProb_zero
    [Fintype V] [Nonempty V] [AddCommMonoid V] [Ring K]
    (f : V → K) (localFn : FullDerivativeSample V d → V → K)
    (hlocalDegree :
      ∀ sample : FullDerivativeSample V d, DegreeLE d (localFn sample))
    (hvertexZero :
      ∀ bits : Fin (d + 1) → Bool,
        Probability.eventProb
          (fun sample : FullDerivativeSample V d =>
            VertexDisagreement f (localFn sample) sample.1 sample.2 bits) = 0) :
    DegreeLE d f := by
  exact degreeLE_of_fullLocalCorrection_vertexError_eventProb_zero f localFn
    (fun sample => hlocalDegree sample sample.1 sample.2) hvertexZero

end FiniteDifference

end

end Grassmann.Affine
