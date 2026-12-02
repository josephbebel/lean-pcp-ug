import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Slice.Basic
import Slice.Dictator.Extraction
import Slice.Johnson.SpectralBounds
import Slice.Fourier.Monomial.Indicator
import Slice.Fourier.CenteredValues

/-!
# Inner product structure on slice functions

The unscaled inner product `stdInner f g = ∑_S f(S) g(S)` on functions `Slice n m → ℝ`, its
relation to `l2Inner`, and the transfer to `SliceEuclidean n m = EuclideanSpace ℝ (Slice n m)`.
The Markov operator of the Johnson walk becomes a symmetric operator `markovOpEuclidean` there,
and powers and polynomials of the operator transfer between the two representations, so that
the spectral theorem for symmetric operators applies.

The spectral theory of Johnson schemes is classical; see Delsarte's work on association
schemes.
-/

noncomputable section

namespace Slice.Fourier
open Probability

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

/-! ## Inner product space structure -/

/-- The unscaled inner product `⟪f, g⟫ = ∑_S f(S) g(S)` on `Slice n m → ℝ`; it is
`|Slice n m|` times `l2Inner`. -/
def stdInner (f g : Slice n m → ℝ) : ℝ := ∑ S : Slice n m, f S * g S

omit [DecidableEq (Fin n)] in
/-- `stdInner f g = |Slice n m| · l2Inner f g`. -/
lemma stdInner_eq_card_mul_l2Inner (hm : m ≤ n) (f g : Slice n m → ℝ) :
    stdInner f g = Fintype.card (Slice n m) * l2Inner f g := by
  unfold stdInner l2Inner avg
  rw [mul_div_assoc']
  symm
  rw [mul_comm, mul_div_cancel_right₀]
  simp only [Slice.card, ne_eq, Nat.cast_eq_zero]
  exact Nat.pos_iff_ne_zero.mp (Nat.choose_pos hm)

/-- `markovOpLinear` is symmetric with respect to `stdInner`; this follows from
`markov_selfAdjoint`. -/
lemma markovOpLinear_isSymmetric_stdInner (hm : m ≤ n) (f g : Slice n m → ℝ) :
    stdInner (markovOpLinear f) g = stdInner f (markovOpLinear g) := by
  have h := markov_selfAdjoint f g
  simp only [stdInner_eq_card_mul_l2Inner hm]
  rw [h]

/-- Functions on the slice as the Euclidean space `EuclideanSpace ℝ (Slice n m)`. -/
abbrev SliceEuclidean (n m : ℕ) : Type := EuclideanSpace ℝ (Slice n m)

/-- A function on the slice viewed as a vector of `SliceEuclidean n m`. -/
def toSliceEuclidean (f : Slice n m → ℝ) : SliceEuclidean n m := WithLp.toLp 2 f

/-- A vector of `SliceEuclidean n m` viewed as a function on the slice. -/
def fromSliceEuclidean (f : SliceEuclidean n m) : Slice n m → ℝ := WithLp.ofLp f

omit [DecidableEq (Fin n)] in
/-- The inner product on `SliceEuclidean` agrees with `stdInner`. -/
lemma inner_eq_stdInner_euclidean (f g : SliceEuclidean n m) :
    @inner ℝ (SliceEuclidean n m) _ f g = stdInner (fromSliceEuclidean f) (fromSliceEuclidean g) := by
  unfold stdInner fromSliceEuclidean
  simp only [PiLp.inner_apply]
  congr 1
  ext S
  -- On `ℝ`, the inner product is definitionally `b * a`; commute to match `stdInner`.
  have h : inner ℝ (f.ofLp S) (g.ofLp S) = (g.ofLp S) * (f.ofLp S) := by
    rfl
  simp [mul_comm]

/-- The Johnson walk operator `markovOpLinear`, transported to `SliceEuclidean n m`. -/
def markovOpEuclidean : SliceEuclidean n m →ₗ[ℝ] SliceEuclidean n m :=
  { toFun := fun f => toSliceEuclidean (markovOpLinear (fromSliceEuclidean f))
    map_add' := by intros; simp [toSliceEuclidean, fromSliceEuclidean]
    map_smul' := by intros; simp [toSliceEuclidean, fromSliceEuclidean] }

/-- `markovOpEuclidean` is a symmetric operator. -/
lemma markovOpEuclidean_isSymmetric (hm : m ≤ n) :
    LinearMap.IsSymmetric (markovOpEuclidean : SliceEuclidean n m →ₗ[ℝ] SliceEuclidean n m) := by
  intro f g
  rw [inner_eq_stdInner_euclidean, inner_eq_stdInner_euclidean]
  simp [markovOpEuclidean, toSliceEuclidean, fromSliceEuclidean]
  exact markovOpLinear_isSymmetric_stdInner hm _ _

omit [DecidableEq (Fin n)] in
/-- `fromSliceEuclidean ∘ toSliceEuclidean = id`. -/
@[simp]
lemma fromSliceEuclidean_toSliceEuclidean (f : Slice n m → ℝ) :
    fromSliceEuclidean (toSliceEuclidean f) = f := by
  simp only [fromSliceEuclidean, toSliceEuclidean, WithLp.ofLp_toLp]

omit [DecidableEq (Fin n)] in
/-- `toSliceEuclidean ∘ fromSliceEuclidean = id`. -/
@[simp]
lemma toSliceEuclidean_fromSliceEuclidean (v : SliceEuclidean n m) :
    toSliceEuclidean (fromSliceEuclidean v) = v := by
  simp only [fromSliceEuclidean, toSliceEuclidean, WithLp.toLp_ofLp]

/-- `markovOpEuclidean` is `markovOpLinear` conjugated by `toSliceEuclidean`. -/
lemma markovOpEuclidean_eq_conj (v : SliceEuclidean n m) :
    markovOpEuclidean v = toSliceEuclidean (markovOpLinear (fromSliceEuclidean v)) := rfl

/-- `markovOpLinear` is `markovOpEuclidean` conjugated by `fromSliceEuclidean`. -/
lemma markovOpLinear_eq_conj (f : Slice n m → ℝ) :
    markovOpLinear f = fromSliceEuclidean (markovOpEuclidean (toSliceEuclidean f)) := by
  simp only [markovOpEuclidean_eq_conj, fromSliceEuclidean_toSliceEuclidean]

/-- Powers of `markovOpLinear` correspond to powers of `markovOpEuclidean`. -/
lemma markovOpLinear_pow_transfer (k : ℕ) (f : Slice n m → ℝ) :
    (markovOpLinear ^ k) f = fromSliceEuclidean ((markovOpEuclidean ^ k) (toSliceEuclidean f)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ']
    show markovOpLinear ((markovOpLinear ^ k) f) =
         fromSliceEuclidean (markovOpEuclidean ((markovOpEuclidean ^ k) (toSliceEuclidean f)))
    rw [ih, markovOpLinear_eq_conj, toSliceEuclidean_fromSliceEuclidean]

/-- Polynomials in `markovOpLinear` correspond to the same polynomials in `markovOpEuclidean`. -/
lemma aeval_markovOp_transfer (p : Polynomial ℝ) (f : Slice n m → ℝ) :
    Polynomial.aeval (@markovOpLinear n m _) p f =
    fromSliceEuclidean (Polynomial.aeval (@markovOpEuclidean n m _) p (toSliceEuclidean f)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, hp, hq]
    simp only [fromSliceEuclidean, toSliceEuclidean]
    rfl
  | monomial k a =>
    simp only [Polynomial.aeval_monomial]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply]
    rw [markovOpLinear_pow_transfer]
    simp only [fromSliceEuclidean, toSliceEuclidean]
    rfl


end Slice.Fourier
