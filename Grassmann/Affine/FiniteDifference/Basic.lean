import Grassmann.Affine.BLR.AffineExact
import Probability.Events.Basic

/-!
# Alternating cube sums and the local-to-global rejection bound

The finite-difference low-degree test samples a cube with base point `x` and directions
`dirs : Fin r → V` and checks that the alternating sum `alternatingCubeSum f x dirs` of `f` over the
`2^r` vertices vanishes. This file defines the cube vertices and the alternating sum, expands it
for `r = 1` (`f (x + h) - f x`) and `r = 2` (the parallelogram expression), and proves the
local-to-global rejection bound: if each sampled cube carries a local function with zero
alternating sum, then the test can reject `f` only when `f` disagrees with the local function at
some vertex, so a union bound over the `2^r` vertices bounds the rejection probability
(`derivativeReject_eventProb_le_vertexError`, `derivativeReject_eventProb_le_vertexErrorSum`).
-/

namespace Grassmann.Affine

open scoped BigOperators

noncomputable section

namespace FiniteDifference

variable {V K Sample : Type*} {r : ℕ}

/-- The vertex `x + ∑_{i : bits i} dirs i` of the cube based at `x` with directions `dirs`. -/
def cubePoint [AddCommMonoid V] (x : V) (dirs : Fin r → V) (bits : Fin r → Bool) : V :=
  x + ∑ i : Fin r, if bits i then dirs i else 0

/-- The number of coordinates `i` with `bits i = false`; it fixes the sign of a vertex in the
alternating cube sum. -/
def falseCount (bits : Fin r → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin r => bits i = false).card

/-- The alternating `r`-cube finite difference `∑_bits (-1)^(#false bits) f (cubePoint x dirs bits)`
of `f` at `x` along `dirs`. -/
def alternatingCubeSum [AddCommMonoid V] [Ring K]
    (f : V → K) (x : V) (dirs : Fin r → V) : K :=
  ∑ bits : Fin r → Bool,
    (-1 : K) ^ falseCount bits * f (cubePoint x dirs bits)

/-- The finite-difference test rejects `f` on `sample`: the alternating sum over the sampled cube
with base `base sample` and directions `dirs sample` is nonzero. -/
def SampleDerivativeReject [AddCommMonoid V] [Ring K]
    (f : V → K) (base : Sample → V) (dirs : Sample → Fin r → V)
    (sample : Sample) : Prop :=
  alternatingCubeSum f (base sample) (dirs sample) ≠ 0

/-- Explicit false-bit count for a one-dimensional Boolean cube. -/
theorem falseCount_fin_one (bits : Fin 1 → Bool) :
    falseCount bits = if bits 0 = false then 1 else 0 := by
  have hbits : bits = fun _ : Fin 1 => bits 0 := by
    funext i
    fin_cases i
    rfl
  by_cases h0 : bits 0 = false
  · rw [hbits]
    simp [falseCount, h0]
  · rw [hbits]
    simp [falseCount, h0]

/-- Explicit vertex formula for a one-dimensional Boolean cube. -/
theorem cubePoint_fin_one [AddCommMonoid V]
    (x : V) (dirs : Fin 1 → V) (bits : Fin 1 → Bool) :
    cubePoint x dirs bits = x + if bits 0 then dirs 0 else 0 := by
  unfold cubePoint
  rw [Fin.sum_univ_one]

/-- Expansion of the one-dimensional alternating cube sum. -/
theorem alternatingCubeSum_fin_one [AddCommMonoid V] [Ring K]
    (f : V → K) (x : V) (dirs : Fin 1 → V) :
    alternatingCubeSum f x dirs = f (x + dirs 0) - f x := by
  unfold alternatingCubeSum
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool)
    (fun bits : Fin 1 → Bool =>
      (-1 : K) ^ falseCount bits * f (cubePoint x dirs bits))
    (fun b : Bool =>
      (-1 : K) ^ (if b = false then 1 else 0) * f (x + if b then dirs 0 else 0))]
  · rw [Fintype.sum_bool]
    simp
    rw [sub_eq_add_neg]
  · intro bits
    rw [falseCount_fin_one bits, cubePoint_fin_one]
    simp [Equiv.funUnique]

/-- The one-dimensional alternating sum is nonzero exactly when `f (x + dirs 0) ≠ f x`. -/
theorem alternatingCubeSum_fin_one_ne_zero_iff [AddCommMonoid V] [Ring K]
    (f : V → K) (x : V) (dirs : Fin 1 → V) :
    alternatingCubeSum f x dirs ≠ 0 ↔ f (x + dirs 0) ≠ f x := by
  rw [alternatingCubeSum_fin_one]
  constructor
  · intro hdiff heq
    exact hdiff (by simp [heq])
  · intro hne hzero
    exact hne (sub_eq_zero.mp hzero)

/-- The base point `x` of a pair `(x, y)` viewed as a one-dimensional cube. -/
def pairBase (pair : V × V) : V :=
  pair.1

/-- The single direction `y - x` of a pair `(x, y)` viewed as a one-dimensional cube. -/
def pairDirection [Sub V] (pair : V × V) : Fin 1 → V :=
  fun _ => pair.2 - pair.1

/-- The far endpoint of the cube attached to `(x, y)` is `y`. -/
theorem pairBase_add_pairDirection [AddCommGroup V] (pair : V × V) :
    pairBase pair + pairDirection pair 0 = pair.2 := by
  unfold pairBase pairDirection
  abel

/--
On the cube attached to a pair `(x, y)`, the one-dimensional test rejects `f` exactly when
`f y ≠ f x`.
-/
theorem sampleDerivativeReject_pair_iff [AddCommGroup V] [Ring K]
    (f : V → K) (pair : V × V) :
    SampleDerivativeReject f pairBase pairDirection pair ↔ f pair.2 ≠ f pair.1 := by
  unfold SampleDerivativeReject
  rw [alternatingCubeSum_fin_one_ne_zero_iff]
  rw [pairBase_add_pairDirection]
  rfl

/-- Event-probability form of `sampleDerivativeReject_pair_iff`. -/
theorem derivativeReject_pair_eventProb_eq_pairDisagreement
    [Fintype V] [AddCommGroup V] [Ring K] (f : V → K) :
    Probability.eventProb (SampleDerivativeReject f pairBase pairDirection) =
      Probability.eventProb (fun pair : V × V => f pair.2 ≠ f pair.1) := by
  classical
  unfold Probability.eventProb
  apply congrArg Probability.avg
  funext pair
  by_cases hpair : f pair.2 ≠ f pair.1
  · have hreject : SampleDerivativeReject f pairBase pairDirection pair := by
      exact (sampleDerivativeReject_pair_iff f pair).2 hpair
    simp [hpair, hreject]
  · have hreject : ¬ SampleDerivativeReject f pairBase pairDirection pair := by
      intro h
      exact hpair ((sampleDerivativeReject_pair_iff f pair).1 h)
    simp [hpair, hreject]

/-- Explicit false-bit count for a two-dimensional Boolean cube. -/
theorem falseCount_fin_two (bits : Fin 2 → Bool) :
    falseCount bits =
      (if bits 0 = false then 1 else 0) + (if bits 1 = false then 1 else 0) := by
  have hbits : bits = ![bits 0, bits 1] := by
    funext i
    fin_cases i <;> simp
  by_cases h0 : bits 0 = false <;> by_cases h1 : bits 1 = false
  · rw [hbits]
    simp [falseCount, h0, h1]
    decide
  · rw [hbits]
    simp [falseCount, h0, h1]
    decide
  · rw [hbits]
    simp [falseCount, h0, h1]
    decide
  · rw [hbits]
    simp [falseCount, h0, h1]

/-- Explicit vertex formula for a two-dimensional Boolean cube. -/
theorem cubePoint_fin_two [AddCommMonoid V]
    (x : V) (dirs : Fin 2 → V) (bits : Fin 2 → Bool) :
    cubePoint x dirs bits =
      x + ((if bits 0 then dirs 0 else 0) + (if bits 1 then dirs 1 else 0)) := by
  unfold cubePoint
  rw [Fin.sum_univ_two]

/-- Expansion of the two-dimensional alternating cube sum. -/
theorem alternatingCubeSum_fin_two [AddCommMonoid V] [Ring K]
    (f : V → K) (x : V) (dirs : Fin 2 → V) :
    alternatingCubeSum f x dirs =
      f x - f (x + dirs 0) - f (x + dirs 1) + f (x + dirs 0 + dirs 1) := by
  unfold alternatingCubeSum
  rw [Fintype.sum_equiv (finTwoArrowEquiv Bool)
    (fun bits : Fin 2 → Bool =>
      (-1 : K) ^ falseCount bits * f (cubePoint x dirs bits))
    (fun p : Bool × Bool =>
      (-1 : K) ^ ((if p.1 = false then 1 else 0) + (if p.2 = false then 1 else 0)) *
        f (x + ((if p.1 then dirs 0 else 0) + (if p.2 then dirs 1 else 0))))]
  · rw [Fintype.sum_prod_type]
    repeat rw [Fintype.sum_bool]
    simp
    abel_nf
  · intro bits
    rw [falseCount_fin_two bits, cubePoint_fin_two]
    simp [finTwoArrowEquiv]

/--
A function satisfying the affine parallelogram identity has vanishing two-dimensional alternating
sum at every base point and pair of directions.
-/
theorem alternatingCubeSum_fin_two_eq_zero_of_parallelogram
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {f : V → K} (hpar : AffineBLR.ParallelogramIdentity f)
    (x : V) (dirs : Fin 2 → V) :
    alternatingCubeSum f x dirs = 0 := by
  rw [alternatingCubeSum_fin_two]
  have h := hpar x (dirs 0) (dirs 1)
  linear_combination h

/--
Alternating finite differences depend only on the values of the function on
the cube vertices.
-/
theorem alternatingCubeSum_congr_on_vertices [AddCommMonoid V] [Ring K]
    {f g : V → K} {x : V} {dirs : Fin r → V}
    (hagree : ∀ bits : Fin r → Bool,
      f (cubePoint x dirs bits) = g (cubePoint x dirs bits)) :
    alternatingCubeSum f x dirs = alternatingCubeSum g x dirs := by
  unfold alternatingCubeSum
  apply Finset.sum_congr rfl
  intro bits _hbits
  rw [hagree bits]

/-- `f` and `g` differ at the cube vertex `cubePoint x dirs bits`. -/
def VertexDisagreement [AddCommMonoid V]
    (f g : V → K) (x : V) (dirs : Fin r → V) (bits : Fin r → Bool) : Prop :=
  f (cubePoint x dirs bits) ≠ g (cubePoint x dirs bits)

/--
If `g` has zero alternating sum on a cube and `f` has nonzero alternating sum there, then `f` and
`g` differ at some vertex of the cube.
-/
theorem exists_vertexDisagreement_of_alternatingCubeSum_ne_zero
    [AddCommMonoid V] [Ring K]
    {f g : V → K} {x : V} {dirs : Fin r → V}
    (hzero : alternatingCubeSum g x dirs = 0)
    (hne : alternatingCubeSum f x dirs ≠ 0) :
    ∃ bits : Fin r → Bool, VertexDisagreement f g x dirs bits := by
  classical
  by_contra hnone
  have hagree :
      ∀ bits : Fin r → Bool,
        f (cubePoint x dirs bits) = g (cubePoint x dirs bits) := by
    intro bits
    by_contra hbad
    exact hnone ⟨bits, hbad⟩
  have hsum := alternatingCubeSum_congr_on_vertices (K := K) hagree
  exact hne (by rw [hsum, hzero])

/--
Union bound over Boolean cube vertices: the probability that some vertex is bad is at most the sum
over vertices of the probability that that vertex is bad.
-/
theorem eventProb_exists_cube_vertex_le_sum
    [Fintype Sample]
    (Bad : (Fin r → Bool) → Sample → Prop) :
    Probability.eventProb (fun sample : Sample => ∃ bits : Fin r → Bool, Bad bits sample) ≤
      ∑ bits : Fin r → Bool, Probability.eventProb (Bad bits) :=
  Probability.eventProb_exists_le_sum Bad

/--
Union bound over Boolean cube vertices: if every fixed vertex is bad with
probability at most `ε`, then some vertex is bad with probability at most
`2^r * ε`.
-/
theorem eventProb_exists_cube_vertex_le_card_mul
    [Fintype Sample]
    (Bad : (Fin r → Bool) → Sample → Prop) {ε : ℝ}
    (hBad : ∀ bits : Fin r → Bool, Probability.eventProb (Bad bits) ≤ ε) :
    Probability.eventProb (fun sample : Sample => ∃ bits : Fin r → Bool, Bad bits sample) ≤
      (2 ^ r : ℝ) * ε := by
  classical
  have hexists :
      Probability.eventProb (fun sample : Sample => ∃ bits : Fin r → Bool, Bad bits sample) ≤
        ∑ bits : Fin r → Bool, Probability.eventProb (Bad bits) :=
    Probability.eventProb_exists_le_sum Bad
  have hsum :
      (∑ bits : Fin r → Bool, Probability.eventProb (Bad bits)) ≤
        (Fintype.card (Fin r → Bool) : ℝ) * ε := by
    calc
      (∑ bits : Fin r → Bool, Probability.eventProb (Bad bits)) ≤
          ∑ _bits : Fin r → Bool, ε := by
            apply Finset.sum_le_sum
            intro bits _hbits
            exact hBad bits
      _ = (Fintype.card (Fin r → Bool) : ℝ) * ε := by
            simp [nsmul_eq_mul]
  have hcard : Fintype.card (Fin r → Bool) = 2 ^ r := by
    simp
  calc
    Probability.eventProb (fun sample : Sample => ∃ bits : Fin r → Bool, Bad bits sample)
        ≤ ∑ bits : Fin r → Bool, Probability.eventProb (Bad bits) := hexists
    _ ≤ (Fintype.card (Fin r → Bool) : ℝ) * ε := hsum
    _ = (2 ^ r : ℝ) * ε := by
      rw [hcard]
      norm_num

/--
A rejection event contained in the event that at least one cube vertex is bad has probability at
most `2^r * ε` when every fixed vertex is bad with probability at most `ε`.
-/
theorem eventProb_reject_le_cube_vertex_errors
    [Fintype Sample]
    (Reject : Sample → Prop) (Bad : (Fin r → Bool) → Sample → Prop) {ε : ℝ}
    (hsubset : ∀ sample : Sample, Reject sample → ∃ bits : Fin r → Bool, Bad bits sample)
    (hBad : ∀ bits : Fin r → Bool, Probability.eventProb (Bad bits) ≤ ε) :
    Probability.eventProb Reject ≤ (2 ^ r : ℝ) * ε := by
  exact (Probability.eventProb_mono hsubset).trans
    (eventProb_exists_cube_vertex_le_card_mul Bad hBad)

/--
A rejection event contained in the event that at least one cube vertex is bad has probability at
most the sum over vertices of their bad probabilities.
-/
theorem eventProb_reject_le_cube_vertex_error_sum
    [Fintype Sample]
    (Reject : Sample → Prop) (Bad : (Fin r → Bool) → Sample → Prop)
    (hsubset : ∀ sample : Sample, Reject sample → ∃ bits : Fin r → Bool, Bad bits sample) :
    Probability.eventProb Reject ≤ ∑ bits : Fin r → Bool, Probability.eventProb (Bad bits) :=
  (Probability.eventProb_mono hsubset).trans (eventProb_exists_cube_vertex_le_sum Bad)

/-- `f` differs from the local function `localFn sample` at vertex `bits` of the sampled cube. -/
def SampleVertexDisagreement [AddCommMonoid V]
    (f : V → K) (localFn : Sample → V → K)
    (base : Sample → V) (dirs : Sample → Fin r → V)
    (bits : Fin r → Bool) (sample : Sample) : Prop :=
  VertexDisagreement f (localFn sample) (base sample) (dirs sample) bits

/--
Local-to-global rejection bound. If each sampled local function `localFn sample` has zero
alternating sum on its cube, and for each fixed vertex `f` disagrees with the local function with
probability at most `ε`, then the finite-difference test rejects `f` with probability at most
`2^r * ε`.
-/
theorem derivativeReject_eventProb_le_vertexError
    [Fintype Sample] [AddCommMonoid V] [Ring K]
    (f : V → K) (localFn : Sample → V → K)
    (base : Sample → V) (dirs : Sample → Fin r → V) {ε : ℝ}
    (hlocalZero :
      ∀ sample : Sample,
        alternatingCubeSum (localFn sample) (base sample) (dirs sample) = 0)
    (hvertex :
      ∀ bits : Fin r → Bool,
        Probability.eventProb (SampleVertexDisagreement f localFn base dirs bits) ≤ ε) :
    Probability.eventProb (SampleDerivativeReject f base dirs) ≤ (2 ^ r : ℝ) * ε := by
  apply eventProb_reject_le_cube_vertex_errors
    (Reject := SampleDerivativeReject f base dirs)
    (Bad := SampleVertexDisagreement f localFn base dirs)
  · intro sample hreject
    exact exists_vertexDisagreement_of_alternatingCubeSum_ne_zero
      (hlocalZero sample) hreject
  · exact hvertex

/--
Local-to-global rejection bound with a separate error for each vertex: under the zero-sum
hypothesis of `derivativeReject_eventProb_le_vertexError`, the rejection probability is at most the
sum over the `2^r` vertices of the probability that `f` disagrees with the local function there.
-/
theorem derivativeReject_eventProb_le_vertexErrorSum
    [Fintype Sample] [AddCommMonoid V] [Ring K]
    (f : V → K) (localFn : Sample → V → K)
    (base : Sample → V) (dirs : Sample → Fin r → V)
    (hlocalZero :
      ∀ sample : Sample,
        alternatingCubeSum (localFn sample) (base sample) (dirs sample) = 0) :
    Probability.eventProb (SampleDerivativeReject f base dirs) ≤
      ∑ bits : Fin r → Bool,
        Probability.eventProb (SampleVertexDisagreement f localFn base dirs bits) := by
  apply eventProb_reject_le_cube_vertex_error_sum
  intro sample hreject
  exact exists_vertexDisagreement_of_alternatingCubeSum_ne_zero
    (hlocalZero sample) hreject

/--
Two-dimensional (affine) case of `derivativeReject_eventProb_le_vertexError`. If every sampled
local function satisfies the affine parallelogram identity and each fixed vertex disagrees with
probability at most `ε`, then the two-dimensional test rejects `f` with probability at most `4ε`.
-/
theorem affineDerivativeReject_eventProb_le_vertexError
    [Fintype Sample] [Field K] [AddCommGroup V] [Module K V]
    (f : V → K) (localFn : Sample → V → K)
    (base : Sample → V) (dirs : Sample → Fin 2 → V) {ε : ℝ}
    (hlocalParallelogram :
      ∀ sample : Sample, AffineBLR.ParallelogramIdentity (localFn sample))
    (hvertex :
      ∀ bits : Fin 2 → Bool,
        Probability.eventProb (SampleVertexDisagreement f localFn base dirs bits) ≤ ε) :
    Probability.eventProb (SampleDerivativeReject f base dirs) ≤ (4 : ℝ) * ε := by
  have hbound :
      Probability.eventProb (SampleDerivativeReject f base dirs) ≤ (2 ^ (2 : ℕ) : ℝ) * ε :=
    derivativeReject_eventProb_le_vertexError f localFn base dirs
      (fun sample =>
        alternatingCubeSum_fin_two_eq_zero_of_parallelogram
          (hlocalParallelogram sample) (base sample) (dirs sample))
      hvertex
  have hpow : (2 ^ (2 : ℕ) : ℝ) = 4 := by norm_num
  simpa [hpow] using hbound

/--
Two-dimensional (affine) case of `derivativeReject_eventProb_le_vertexErrorSum`: the rejection
probability is at most the sum of the four vertex-disagreement probabilities.
-/
theorem affineDerivativeReject_eventProb_le_vertexErrorSum
    [Fintype Sample] [Field K] [AddCommGroup V] [Module K V]
    (f : V → K) (localFn : Sample → V → K)
    (base : Sample → V) (dirs : Sample → Fin 2 → V)
    (hlocalParallelogram :
      ∀ sample : Sample, AffineBLR.ParallelogramIdentity (localFn sample)) :
    Probability.eventProb (SampleDerivativeReject f base dirs) ≤
      ∑ bits : Fin 2 → Bool,
        Probability.eventProb (SampleVertexDisagreement f localFn base dirs bits) := by
  exact derivativeReject_eventProb_le_vertexErrorSum f localFn base dirs
    (fun sample =>
      alternatingCubeSum_fin_two_eq_zero_of_parallelogram
        (hlocalParallelogram sample) (base sample) (dirs sample))

end FiniteDifference

end

end Grassmann.Affine
