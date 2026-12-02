import PCP.Dinur.Spectral.ExpanderInterface
import PCP.Dinur.Spectral.MixingLemma
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Random-walk decay from the spectral gap (Dinur Proposition 2.5)

This file formalizes the spectral core of Dinur's **Proposition 2.5**.  Let `G` be a `d`-regular
graph with `λ(G) = lam`, let `A = adjCountMatrix G` be its (real symmetric / Hermitian) adjacency
matrix, and let

  `M = (1/d) · A`

be the **normalized adjacency operator**, here realized as the self-adjoint
linear map `normalizedAdj G d : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V`.
For a `d`-regular graph `M` is a contraction whose top eigenvector is the
all-ones vector with eigenvalue `1`, and all other eigenvalues are `≤ lam/d` in
absolute value.

Dinur's proof decomposes the start distribution `x = x^∥ + x^⊥`, where `x^∥` is
the all-ones (stationary) component and `x^⊥ ⟂ 𝟙`.  The `i`-th power `Mⁱ` decays
the perpendicular part by `(lam/d)ⁱ` (the spectral radius on `𝟙^⊥`).  The step
probability `p` is the quadratic form `⟨y, Mⁱ x⟩`; splitting off the stationary
term gives the main term `|F|/|E|` and a remainder bounded by `(lam/d)ⁱ` via
Cauchy–Schwarz.

## Spectral core

* `normalizedAdj G d` — the normalized adjacency operator as a `ℝ`-linear map on
  `EuclideanSpace ℝ V`, equal to `(d : ℝ)⁻¹ • toEuclideanLin (adjCountMatrix G)`.
* `normalizedAdj_isSymmetric` — `M` is symmetric (self-adjoint), inherited from
  the Hermitian adjacency matrix.
* `normalizedAdj_eigen` — every adjacency eigenvector `b i` is an eigenvector of
  `M` with eigenvalue `eigenvalues i / d`.
* `normalizedAdj_allOnes` — for a `d`-regular graph (`d > 0`) the all-ones vector
  is fixed by `M` (eigenvalue `1`).
* `normalizedAdj_pow_eigen` — the `k`-th iterate sends `b i` to
  `(eigenvalues i / d)^k • b i`.
* `eigenCoord` / `eigen_repr` — the eigenbasis coordinates of a vector and the
  reconstruction `x = ∑ eigenCoord x i • b i`.
* `normalizedAdj_pow_eq_eigenSum` — the iterate in eigen-coordinates.
* `norm_sq_eq_sum_eigenCoord_sq` — Parseval: `‖x‖² = ∑ (eigenCoord x i)²`.
* `normalizedAdj_pow_perp_norm_le` — **the decay bound**: if `x` has no top
  (all-ones) component and every non-top eigenvalue is `≤ lam` in absolute value,
  then `‖Mⁱ x‖ ≤ (lam/d)ⁱ · ‖x‖`.

## The Proposition 2.5 bound (probabilistic facts as hypotheses)

* `inner_normalizedAdj_pow_perp_le` — the Cauchy–Schwarz quadratic-form decay of
  the perpendicular part: `⟨y, Mⁱ x⊥⟩ ≤ (lam/d)ⁱ · ‖x⊥‖` for `‖y‖ ≤ 1`.
* `randomWalkDecay_prob_le` — the final Prop 2.5 envelope, written as the
  quadratic form `⟨y, Mⁱ x⟩` with the explicit `K`-distribution start vector
  `x = stat • 𝟙 + x⊥`, the edge-set indicator `y`, proven to be bounded by
  `|F|/|E| + (lam/d)ⁱ`.  The probabilistic `K`-distribution facts — the norm
  normalizations `‖y‖ ≤ 1`, `‖x⊥‖ ≤ 1` (from `‖x‖² ≤ d/(2|F|)`, with
  `y = (2|F|/d)•x`), the perpendicularity `x⊥ ⟂ 𝟙`, and the stationary-term
  identity `⟨y, Mⁱ (stat•𝟙)⟩ = |F|/|E|` — are explicit hypotheses, since the walk
  distribution is not modelled in this file.

## Implementation notes

Deriving the hypotheses of `randomWalkDecay_prob_le`, and from it the `RandomWalkDecay`
structure of `PCP.Dinur.Spectral.ExpanderInterface`, requires a model of the walk distribution
`K` and of the "step in `F`" event (the `p : ℕ → ℝ` sequence); neither is defined here.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

open scoped BigOperators RealInnerProductSpace
open Matrix Finset

variable {V S : Type*} [Fintype V] [DecidableEq V]

/-! ## The normalized adjacency operator `M = (1/d)·A` -/

/-- The **normalized adjacency operator** `M = (1/d) · A` of `G`, as a
`ℝ`-linear self-map of `EuclideanSpace ℝ V`, where `A = adjCountMatrix G`.  For a
`d`-regular graph this is a contraction with top eigenvalue `1` (the all-ones
eigenvector) and remaining eigenvalues `eigenvalues i / d`. -/
noncomputable def normalizedAdj (G : ConstraintGraph V S) (d : ℕ) :
    EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V :=
  (d : ℝ)⁻¹ • Matrix.toEuclideanLin G.adjCountMatrix

/-- `M x = (1/d) • (A x)` (the `EuclideanSpace`-image of `A *ᵥ x`). -/
theorem normalizedAdj_apply (G : ConstraintGraph V S) (d : ℕ)
    (x : EuclideanSpace ℝ V) :
    normalizedAdj G d x =
      (d : ℝ)⁻¹ • (Matrix.toEuclideanLin G.adjCountMatrix x) := rfl

/-- `toEuclideanLin (adjCountMatrix G)` is a symmetric (self-adjoint) operator,
inherited from the Hermitian adjacency matrix. -/
theorem toEuclideanLin_adjCountMatrix_isSymmetric (G : ConstraintGraph V S) :
    (Matrix.toEuclideanLin G.adjCountMatrix).IsSymmetric :=
  (Matrix.isSymmetric_toEuclideanLin_iff).mpr G.isHermitian_adjCountMatrix

/-- The normalized adjacency operator `M` is symmetric (self-adjoint). -/
theorem normalizedAdj_isSymmetric (G : ConstraintGraph V S) (d : ℕ) :
    (normalizedAdj G d).IsSymmetric := by
  intro x y
  simp only [normalizedAdj, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [toEuclideanLin_adjCountMatrix_isSymmetric G x y]

/-! ## Eigenstructure of `M` -/

/-- Each adjacency eigenvector `b i` is an eigenvector of `M = (1/d)·A` with
eigenvalue `eigenvalues i / d`. -/
theorem normalizedAdj_eigen (G : ConstraintGraph V S) (d : ℕ) (i : V) :
    normalizedAdj G d (G.isHermitian_adjCountMatrix.eigenvectorBasis i) =
      (G.eigenvalues i / d) •
        (G.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V) := by
  set hA := G.isHermitian_adjCountMatrix
  -- A (b i) = eigenvalues i • b i, so M (b i) = (1/d)·eigenvalues i • b i.
  have hev : Matrix.toEuclideanLin G.adjCountMatrix (hA.eigenvectorBasis i) =
      (G.eigenvalues i) • (hA.eigenvectorBasis i : EuclideanSpace ℝ V) := by
    have hmul := hA.mulVec_eigenvectorBasis i
    show (WithLp.equiv 2 (V → ℝ)).symm
        (G.adjCountMatrix *ᵥ (WithLp.equiv 2 (V → ℝ)) (hA.eigenvectorBasis i)) = _
    rw [show (WithLp.equiv 2 (V → ℝ)) (hA.eigenvectorBasis i) = ⇑(hA.eigenvectorBasis i) from rfl,
      hmul]
    rfl
  rw [normalizedAdj_apply, hev, smul_smul]
  congr 1
  rw [div_eq_inv_mul]

/-- For a `d`-regular graph (`d > 0`), the all-ones vector is fixed by `M`
(eigenvalue `1`): `M 𝟙 = 𝟙`. -/
theorem normalizedAdj_allOnes (G : ConstraintGraph V S) (d : ℕ) (hd0 : 0 < d)
    (hd : G.IsRegularWithLoops d) :
    normalizedAdj G d (indicatorVec (Finset.univ : Finset V)) =
      indicatorVec (Finset.univ : Finset V) := by
  -- A 𝟙 = d • 𝟙 (allOnes_eigen), so M 𝟙 = (1/d)·d • 𝟙 = 𝟙.
  have hAll : Matrix.toEuclideanLin G.adjCountMatrix
      (indicatorVec (Finset.univ : Finset V)) =
      (d : ℝ) • (indicatorVec (Finset.univ : Finset V)) := by
    have hraw := allOnes_eigen G d hd
    -- indicatorVec univ corresponds to the all-ones function `fun _ => 1`.
    have hone : (WithLp.equiv 2 (V → ℝ)) (indicatorVec (Finset.univ : Finset V))
        = fun _ : V => (1 : ℝ) := by
      funext i; simp [indicatorVec]
    show (WithLp.equiv 2 (V → ℝ)).symm
        (G.adjCountMatrix *ᵥ (WithLp.equiv 2 (V → ℝ))
          (indicatorVec (Finset.univ : Finset V))) = _
    rw [hone, hraw]
    ext i
    simp [indicatorVec]
  rw [normalizedAdj_apply, hAll, smul_smul]
  have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
  rw [inv_mul_cancel₀ hdne, one_smul]

/-- The `k`-th iterate of `M` sends `b i` to `(eigenvalues i / d)^k • b i`. -/
theorem normalizedAdj_pow_eigen (G : ConstraintGraph V S) (d : ℕ) (i : V) (k : ℕ) :
    (normalizedAdj G d ^ k) (G.isHermitian_adjCountMatrix.eigenvectorBasis i) =
      (G.eigenvalues i / d) ^ k •
        (G.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, Module.End.mul_apply, normalizedAdj_eigen, map_smul, ih,
        smul_smul, pow_succ]
      congr 1
      ring

/-! ## Eigenbasis coordinates and Parseval -/

/-- The `i`-th eigenbasis coordinate of `x`: `⟪b i, x⟫`. -/
noncomputable def eigenCoord (G : ConstraintGraph V S) (x : EuclideanSpace ℝ V)
    (i : V) : ℝ :=
  ⟪(G.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V), x⟫

/-- Eigenbasis reconstruction: `x = ∑ eigenCoord x i • b i`. -/
theorem eigen_repr (G : ConstraintGraph V S) (x : EuclideanSpace ℝ V) :
    x = ∑ i, G.eigenCoord x i •
      (G.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V) := by
  simpa [eigenCoord] using
    (G.isHermitian_adjCountMatrix.eigenvectorBasis.sum_repr' x).symm

/-- The `k`-th iterate of `M` in eigen-coordinates:
`Mᵏ x = ∑ (eigenvalues i / d)^k · eigenCoord x i • b i`. -/
theorem normalizedAdj_pow_eq_eigenSum (G : ConstraintGraph V S) (d : ℕ)
    (x : EuclideanSpace ℝ V) (k : ℕ) :
    (normalizedAdj G d ^ k) x =
      ∑ i, ((G.eigenvalues i / d) ^ k * G.eigenCoord x i) •
        (G.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V) := by
  conv_lhs => rw [eigen_repr G x]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, normalizedAdj_pow_eigen, smul_smul, mul_comm]

/-- **Parseval.**  `‖x‖² = ∑ (eigenCoord x i)²`. -/
theorem norm_sq_eq_sum_eigenCoord_sq (G : ConstraintGraph V S)
    (x : EuclideanSpace ℝ V) :
    ‖x‖ ^ 2 = ∑ i, (G.eigenCoord x i) ^ 2 := by
  have := G.isHermitian_adjCountMatrix.eigenvectorBasis.sum_sq_inner_right x
  simp only [eigenCoord]
  rw [← this]

/-- The squared norm of the iterate in eigen-coordinates:
`‖Mᵏ x‖² = ∑ ((eigenvalues i / d)^k · eigenCoord x i)²`. -/
theorem norm_sq_normalizedAdj_pow (G : ConstraintGraph V S) (d : ℕ)
    (x : EuclideanSpace ℝ V) (k : ℕ) :
    ‖(normalizedAdj G d ^ k) x‖ ^ 2 =
      ∑ i, ((G.eigenvalues i / d) ^ k * G.eigenCoord x i) ^ 2 := by
  set hA := G.isHermitian_adjCountMatrix
  set b := hA.eigenvectorBasis
  -- Mᵏ x = ∑ cᵢ • b i where cᵢ = (eigenvalues i/d)^k · eigenCoord x i.
  -- ‖∑ cᵢ • b i‖² = ∑ cᵢ² by orthonormality.
  rw [normalizedAdj_pow_eq_eigenSum G d x k]
  -- Use Parseval on the reconstructed vector: its eigenCoord is exactly cᵢ.
  have hcoord : ∀ j : V,
      G.eigenCoord (∑ i, ((G.eigenvalues i / d) ^ k * G.eigenCoord x i) •
        (b i : EuclideanSpace ℝ V)) j =
      (G.eigenvalues j / d) ^ k * G.eigenCoord x j := by
    intro j
    simp only [eigenCoord]
    rw [inner_sum]
    rw [Finset.sum_eq_single j]
    · rw [inner_smul_right]
      have : ⟪(b j : EuclideanSpace ℝ V), b j⟫ = (1 : ℝ) := by
        have h := b.orthonormal.1 j
        rw [real_inner_self_eq_norm_sq, h]; norm_num
      rw [this, mul_one]
    · intro i _ hij
      rw [inner_smul_right]
      have : ⟪(b j : EuclideanSpace ℝ V), b i⟫ = (0 : ℝ) := by
        have := b.orthonormal.2 (Ne.symm hij)
        simpa using this
      rw [this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hpar := norm_sq_eq_sum_eigenCoord_sq G
    (∑ i, ((G.eigenvalues i / d) ^ k * G.eigenCoord x i) • (b i : EuclideanSpace ℝ V))
  rw [hpar]
  apply Finset.sum_congr rfl
  intro j _
  rw [hcoord j]

/-! ## The spectral decay bound -/

/-- **Spectral decay** (the heart of Prop 2.5).  If `x` is perpendicular to the
all-ones (top) eigenvector — i.e. has zero `i₀`-coordinate — and every non-top
eigenvalue is `≤ lam` in absolute value, with `0 ≤ lam ≤ d`, then the `k`-th
iterate decays:

  `‖Mᵏ x‖ ≤ (lam/d)ᵏ · ‖x‖`.

This is the operator-norm decay of the normalized adjacency on `𝟙^⊥`. -/
theorem normalizedAdj_pow_perp_norm_le (G : ConstraintGraph V S) (d : ℕ)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlamd : lam ≤ d)
    (i₀ : V)
    (hgap : ∀ i : V, i ≠ i₀ → |G.eigenvalues i| ≤ lam)
    (x : EuclideanSpace ℝ V) (hperp : G.eigenCoord x i₀ = 0) (k : ℕ) :
    ‖(normalizedAdj G d ^ k) x‖ ≤ (lam / d) ^ k * ‖x‖ := by
  have _ : lam ≤ d := hlamd
  have hdpos : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  -- Compare squared norms; both sides are nonnegative.
  have hrhs_nn : (0 : ℝ) ≤ (lam / d) ^ k * ‖x‖ := by
    apply mul_nonneg (pow_nonneg (div_nonneg hlam0 hdpos) k) (norm_nonneg _)
  rw [← Real.sqrt_sq (norm_nonneg ((normalizedAdj G d ^ k) x)),
      ← Real.sqrt_sq hrhs_nn]
  apply Real.sqrt_le_sqrt
  -- ‖Mᵏ x‖² = ∑ ((μ_i)^k c_i)² ≤ (lam/d)^{2k} ∑ c_i² = ((lam/d)^k ‖x‖)².
  rw [norm_sq_normalizedAdj_pow G d x k, mul_pow,
      norm_sq_eq_sum_eigenCoord_sq G, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i = i₀
  · subst hi
    rw [hperp]
    simp
  · -- |eigenvalues i / d| ≤ lam/d, so (μ_i)^{2k} ≤ (lam/d)^{2k}.
    have hmu : |G.eigenvalues i / d| ≤ lam / d := by
      rw [abs_div, abs_of_nonneg hdpos]
      gcongr
      exact hgap i hi
    -- ((μ_i)^k · c_i)² = (μ_i)^{2k} · c_i² ≤ (lam/d)^{2k} · c_i².
    have hsq : (G.eigenvalues i / d) ^ 2 ≤ (lam / d) ^ 2 := by
      calc (G.eigenvalues i / d) ^ 2 = |G.eigenvalues i / d| ^ 2 := (sq_abs _).symm
        _ ≤ (lam / d) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hmu 2
    have hpow : (G.eigenvalues i / d) ^ (2 * k) ≤ (lam / d) ^ (2 * k) := by
      rw [pow_mul, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) hsq k
    have hsplit : ((G.eigenvalues i / d) ^ k * G.eigenCoord x i) ^ 2 =
        (G.eigenvalues i / d) ^ (2 * k) * (G.eigenCoord x i) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm k 2]
    have hrhs : ((lam / d) ^ k) ^ 2 = (lam / d) ^ (2 * k) := by
      rw [← pow_mul, mul_comm k 2]
    rw [hsplit, hrhs]
    exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)

/-! ## The quadratic-form split and the Prop 2.5 envelope

We now combine the decay bound into Dinur's Proposition 2.5.  The step
probability is `p = ⟨y, Mⁱ x⟩` where `x` is the `K`-distribution start vector
and `y = (2|F|/d) • x` the "step-in-`F`" indicator.  Decomposing `x = x∥ + x⊥`
with `x∥` the stationary (all-ones) component, the stationary part contributes
the main term `|F|/|E|` and the perpendicular part is bounded by `(lam/d)ⁱ`. -/

/-- **Quadratic-form decay on the perpendicular component.**  If `x⊥` has no
top (all-ones) eigen-component and `y` is any vector with `‖y‖ ≤ 1` (the
normalization Dinur's `y = (2|F|/d) x` satisfies via `‖x‖² ≤ d/(2|F|)`), then the
quadratic-form contribution of the perpendicular part decays:

  `⟨y, Mⁱ x⊥⟩ ≤ (lam/d)ⁱ · ‖x⊥‖`,

and in particular `≤ (lam/d)ⁱ` once `‖x⊥‖ ≤ 1`.  This is the Cauchy–Schwarz step
combined with `normalizedAdj_pow_perp_norm_le`. -/
theorem inner_normalizedAdj_pow_perp_le (G : ConstraintGraph V S) (d : ℕ)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlamd : lam ≤ d)
    (i₀ : V)
    (hgap : ∀ i : V, i ≠ i₀ → |G.eigenvalues i| ≤ lam)
    (y xperp : EuclideanSpace ℝ V) (hy : ‖y‖ ≤ 1)
    (hperp : G.eigenCoord xperp i₀ = 0) (k : ℕ) :
    ⟪y, (normalizedAdj G d ^ k) xperp⟫ ≤ (lam / d) ^ k * ‖xperp‖ := by
  -- Cauchy–Schwarz: ⟨y, Mᵏ x⊥⟩ ≤ ‖y‖ · ‖Mᵏ x⊥‖ ≤ 1 · (lam/d)ᵏ ‖x⊥‖.
  have hcs : ⟪y, (normalizedAdj G d ^ k) xperp⟫ ≤
      ‖y‖ * ‖(normalizedAdj G d ^ k) xperp‖ :=
    real_inner_le_norm _ _
  have hdecay := normalizedAdj_pow_perp_norm_le G d lam hlam0 hlamd i₀ hgap xperp hperp k
  calc ⟪y, (normalizedAdj G d ^ k) xperp⟫
      ≤ ‖y‖ * ‖(normalizedAdj G d ^ k) xperp‖ := hcs
    _ ≤ 1 * ((lam / d) ^ k * ‖xperp‖) := by
        apply mul_le_mul hy hdecay (norm_nonneg _) (by norm_num)
    _ = (lam / d) ^ k * ‖xperp‖ := by ring

/-- **Proposition 2.5 (Dinur), spectral envelope.**

Let `G` be `d`-regular (`d > 0`) with `λ(G) = lam`, `0 ≤ lam ≤ d`, and all
non-top eigenvalues `≤ lam` in absolute value.  Let `x` be the `K`-distribution
start vector decomposed as `x = stat • 𝟙 + xperp` with `xperp ⟂ 𝟙` (zero
`i₀`-coordinate), and let `y = (2|F|/d) • x` be the step-in-`F` indicator, with
the normalization `‖y‖ ≤ 1` and `‖xperp‖ ≤ 1` (both following from
`‖x‖² ≤ d/(2|F|)` in Dinur's proof).  Suppose the stationary contribution is the
main term, `⟪y, (normalizedAdj G d ^ i) (stat • indicatorVec univ)⟫ = Fcard/Ecard`.
Then the step probability `p i = ⟪y, Mⁱ x⟫` is bounded by

  `Fcard/Ecard + (lam/d)ⁱ`,

matching Proposition 2.5.  The decay of the perpendicular part is
`inner_normalizedAdj_pow_perp_le`; the stationary-term identity and the norm
normalizations are facts about the `K`-distribution, taken here as hypotheses. -/
theorem randomWalkDecay_prob_le (G : ConstraintGraph V S) (d : ℕ)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlamd : lam ≤ d)
    (i₀ : V) (hgap : ∀ i : V, i ≠ i₀ → |G.eigenvalues i| ≤ lam)
    (Fcard Ecard : ℕ) (i : ℕ)
    (stat : ℝ) (xperp y : EuclideanSpace ℝ V)
    (hy : ‖y‖ ≤ 1) (hxperp : ‖xperp‖ ≤ 1) (hperp : G.eigenCoord xperp i₀ = 0)
    (hstat : ⟪y, (normalizedAdj G d ^ i) (stat • indicatorVec (Finset.univ : Finset V))⟫
        = (Fcard : ℝ) / (Ecard : ℝ)) :
    ⟪y, (normalizedAdj G d ^ i)
        (stat • indicatorVec (Finset.univ : Finset V) + xperp)⟫ ≤
      (Fcard : ℝ) / (Ecard : ℝ) + (lam / d) ^ i := by
  -- Linearity: ⟨y, Mⁱ(x∥ + x⊥)⟩ = ⟨y, Mⁱ x∥⟩ + ⟨y, Mⁱ x⊥⟩.
  rw [map_add, inner_add_right, hstat]
  have hperp_bound := inner_normalizedAdj_pow_perp_le G d lam hlam0 hlamd i₀ hgap
    y xperp hy hperp i
  have hpow_nn : (0 : ℝ) ≤ (lam / d) ^ i :=
    pow_nonneg (div_nonneg hlam0 (Nat.cast_nonneg d)) i
  -- ⟨y, Mⁱ x⊥⟩ ≤ (lam/d)ⁱ ‖x⊥‖ ≤ (lam/d)ⁱ · 1 = (lam/d)ⁱ.
  have : ⟪y, (normalizedAdj G d ^ i) xperp⟫ ≤ (lam / d) ^ i := by
    calc ⟪y, (normalizedAdj G d ^ i) xperp⟫
        ≤ (lam / d) ^ i * ‖xperp‖ := hperp_bound
      _ ≤ (lam / d) ^ i * 1 := by apply mul_le_mul_of_nonneg_left hxperp hpow_nn
      _ = (lam / d) ^ i := mul_one _
  linarith

end ConstraintGraph
end
end PCP.Dinur
