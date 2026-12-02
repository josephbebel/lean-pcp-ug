import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Rayleigh-quotient bounds for real symmetric matrices

This module proves the eigenbasis expansions behind the Courant–Fischer characterization of the
eigenvalues of a real symmetric (`IsHermitian` over `ℝ`) matrix `A`, and the resulting Rayleigh
bound on the orthogonal complement of one eigenvector. Mathlib provides the orthonormal
eigenbasis (`Matrix.IsHermitian.eigenvectorBasis`), the eigenvalues
(`Matrix.IsHermitian.eigenvalues`) and the eigen-relation
(`Matrix.IsHermitian.mulVec_eigenvectorBasis`). Write `vᵢ = eigenvectorBasis i` and
`μ i = eigenvalues i`.

## Main results

* `quadForm_eq_eigen_sum`: the spectral expansion `⟪x, A x⟫ = ∑ i, μ i · ⟪vᵢ, x⟫²`.
* `normSq_eq_eigen_sum`: Parseval, `‖x‖² = ∑ i, ⟪vᵢ, x⟫²`.
* `quadForm_le_of_perp_top`: if `μ i ≤ c` for every `i ≠ i₀` and `⟪vᵢ₀, x⟫ = 0`, then
  `⟪x, A x⟫ ≤ c · ‖x‖²`. With `vᵢ₀` the top eigenvector this is the upper half of the
  Courant–Fischer characterization `λ₂ = max_{x ⟂ v₀, x ≠ 0} ⟪x, A x⟫ / ‖x‖²`, the
  second-eigenvalue bound used in Cheeger and expander arguments.
* `exists_eigenvalue_eq_of_eigenvector`: the eigenvalue of a nonzero eigenvector `x` occurs
  among the `μ i`.
* `quadForm_add_smul_one`, `quadForm_le_of_perp_top_add_smul_one`: the quadratic form and the
  Rayleigh bound for the diagonal shift `A + c • 1`.

The Rayleigh bound compares the two eigenbasis expansions term by term.
-/

namespace ForMathlib
namespace Spectral

open scoped BigOperators RealInnerProductSpace
open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `y ↦ (WithLp.equiv 2 _).symm (A *ᵥ WithLp.equiv 2 _ y)` is `Matrix.toEuclideanLin A`, by
definition. -/
theorem toEuclideanLin_apply' (A : Matrix n n ℝ) (y : EuclideanSpace ℝ n) :
    (WithLp.equiv 2 (n → ℝ)).symm (A *ᵥ (WithLp.equiv 2 (n → ℝ)) y) =
      Matrix.toEuclideanLin A y := rfl

/-- `toEuclideanLin` sends an eigenvector basis vector to its scalar multiple by the
eigenvalue. -/
theorem toEuclideanLin_eigenvectorBasis (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (i : n) :
    Matrix.toEuclideanLin A (hA.eigenvectorBasis i) =
      (hA.eigenvalues i) • (hA.eigenvectorBasis i : EuclideanSpace ℝ n) := by
  rw [← toEuclideanLin_apply']
  show (WithLp.equiv 2 (n → ℝ)).symm (A *ᵥ ⇑(hA.eigenvectorBasis i)) = _
  rw [hA.mulVec_eigenvectorBasis i]
  rfl

/-- **Spectral expansion of the quadratic form.**  For a real symmetric matrix `A`
with orthonormal eigenbasis `vᵢ = eigenvectorBasis i` and eigenvalues
`μ i = eigenvalues i`,
`⟪x, A x⟫ = ∑ i, μ i · ⟪vᵢ, x⟫²`.  (Over `ℝ`, `|⟪vᵢ, x⟫|² = ⟪vᵢ, x⟫²`.) -/
theorem quadForm_eq_eigen_sum (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ n) :
    ⟪x, Matrix.toEuclideanLin A x⟫ =
      ∑ i, hA.eigenvalues i * ⟪(hA.eigenvectorBasis i : EuclideanSpace ℝ n), x⟫ ^ 2 := by
  classical
  set b := hA.eigenvectorBasis with hb
  -- Expand `x` in the eigenbasis in the second slot of the inner product only.
  have hx : x = ∑ i, ⟪b i, x⟫ • (b i : EuclideanSpace ℝ n) := (b.sum_repr' x).symm
  conv_lhs => rw [show Matrix.toEuclideanLin A x
      = Matrix.toEuclideanLin A (∑ i, ⟪b i, x⟫ • (b i : EuclideanSpace ℝ n)) from by rw [← hx]]
  rw [map_sum, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, toEuclideanLin_eigenvectorBasis A hA i, inner_smul_right, inner_smul_right]
  rw [real_inner_comm x (b i)]
  ring

/-- **Parseval.**  `‖x‖² = ∑ i, ⟪vᵢ, x⟫²` for the orthonormal eigenbasis. -/
theorem normSq_eq_eigen_sum (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ n) :
    ‖x‖ ^ 2 = ∑ i, ⟪(hA.eigenvectorBasis i : EuclideanSpace ℝ n), x⟫ ^ 2 := by
  set b := hA.eigenvectorBasis with hb
  have h := b.sum_sq_norm_inner_right x
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.norm_eq_abs, sq_abs]

/-- **Rayleigh bound on the orthogonal complement of an eigenvector.**

If every eigenvalue except the one at index `i₀` is `≤ c`, and `x` is orthogonal
to the `i₀`-th eigenvector (`⟪vᵢ₀, x⟫ = 0`), then `⟪x, A x⟫ ≤ c · ‖x‖²`.

With `vᵢ₀` the top (Perron) eigenvector this is the upper half of the Courant–Fischer
characterization of the second eigenvalue. The hypothesis `x ⟂ vᵢ₀` removes the `i₀` term from
the eigen-expansion of `⟪x, A x⟫`, and each remaining term `μ i · ⟪vᵢ, x⟫²` is at most
`c · ⟪vᵢ, x⟫²`. -/
theorem quadForm_le_of_perp_top (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (c : ℝ) (i₀ : n)
    (hgap : ∀ i : n, i ≠ i₀ → hA.eigenvalues i ≤ c)
    (x : EuclideanSpace ℝ n)
    (hperp : ⟪(hA.eigenvectorBasis i₀ : EuclideanSpace ℝ n), x⟫ = 0) :
    ⟪x, Matrix.toEuclideanLin A x⟫ ≤ c * ‖x‖ ^ 2 := by
  classical
  rw [quadForm_eq_eigen_sum A hA x, normSq_eq_eigen_sum A hA x, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i = i₀
  · subst hi
    rw [hperp]; simp
  · -- μ i ≤ c, weight ≥ 0
    have hw : (0 : ℝ) ≤ ⟪(hA.eigenvectorBasis i : EuclideanSpace ℝ n), x⟫ ^ 2 :=
      sq_nonneg _
    exact mul_le_mul_of_nonneg_right (hgap i hi) hw

/-! ## Identifying the eigenvalue of an explicit eigenvector

Mathlib's `Matrix.IsHermitian.eigenvalues` lists the eigenvalues indexed by `n`, but does not
directly say which index carries the eigenvalue of an explicitly known eigenvector (e.g. the
all-ones Perron vector of a regular graph). The following lemma recovers that: if a nonzero
vector `x` is an eigenvector of `A` with eigenvalue `D` (`A x = D • x`), then `D` occurs among the
listed eigenvalues, i.e. there is an index `i₀` with `eigenvalues i₀ = D`.

The proof is the componentwise eigen-relation `μᵢ·⟪vᵢ,x⟫ = D·⟪vᵢ,x⟫` (both sides compute
`⟪vᵢ, A x⟫`), combined with Parseval (`∑ ⟪vᵢ,x⟫² = ‖x‖² > 0` since `x ≠ 0`), which forces some
`⟪vᵢ₀,x⟫ ≠ 0`, hence `μᵢ₀ = D`. -/

/-- The componentwise eigen-relation: if `A x = D • x`, then for every eigenbasis
index `i`, `eigenvalues i · ⟪vᵢ, x⟫ = D · ⟪vᵢ, x⟫`. Proof: `⟪vᵢ, A x⟫` equals
`eigenvalues i · ⟪vᵢ, x⟫` (expand `x` in the orthonormal eigenbasis and apply `A` termwise)
and also `D · ⟪vᵢ, x⟫` (using `A x = D • x`). -/
theorem eigen_inner_relation_of_eigenvector (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (D : ℝ) (x : EuclideanSpace ℝ n)
    (hx : Matrix.toEuclideanLin A x = D • x) (i : n) :
    hA.eigenvalues i * ⟪(hA.eigenvectorBasis i : EuclideanSpace ℝ n), x⟫ =
      D * ⟪(hA.eigenvectorBasis i : EuclideanSpace ℝ n), x⟫ := by
  classical
  set b := hA.eigenvectorBasis with hb
  -- `⟪vᵢ, A x⟫` computed two ways: via the diagonal action of `A` in the eigenbasis,
  -- and via the eigenvector hypothesis `A x = D • x`.
  have hself : ⟪(b i : EuclideanSpace ℝ n), Matrix.toEuclideanLin A x⟫ =
      hA.eigenvalues i * ⟪(b i : EuclideanSpace ℝ n), x⟫ := by
    -- expand `x` in the eigenbasis in the second slot
    have hx' : x = ∑ j, ⟪b j, x⟫ • (b j : EuclideanSpace ℝ n) := (b.sum_repr' x).symm
    conv_lhs => rw [show Matrix.toEuclideanLin A x
        = Matrix.toEuclideanLin A (∑ j, ⟪b j, x⟫ • (b j : EuclideanSpace ℝ n)) from by
          rw [← hx']]
    rw [map_sum, inner_sum]
    rw [Finset.sum_eq_single i]
    · rw [map_smul, toEuclideanLin_eigenvectorBasis A hA i, inner_smul_right, inner_smul_right]
      rw [orthonormal_iff_ite.mp b.orthonormal i i]
      simp; ring
    · intro j _ hji
      rw [map_smul, toEuclideanLin_eigenvectorBasis A hA j, inner_smul_right, inner_smul_right]
      rw [orthonormal_iff_ite.mp b.orthonormal i j]
      simp [hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hx, inner_smul_right] at hself
  rw [hself]

/-- **Eigenvalue of an explicit eigenvector.** If a nonzero vector `x` is an eigenvector of the
Hermitian matrix `A` with eigenvalue `D` (`A x = D • x`), then `D` appears among the
listed eigenvalues: there is an index `i₀` with `eigenvalues i₀ = D`. (Applied with
`x = 𝟙`, the all-ones Perron vector of a `D`-regular graph, this locates the top
eigenvalue `D` at an eigenbasis index.) -/
theorem exists_eigenvalue_eq_of_eigenvector (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (D : ℝ) (x : EuclideanSpace ℝ n) (hx0 : x ≠ 0)
    (hx : Matrix.toEuclideanLin A x = D • x) :
    ∃ i₀ : n, hA.eigenvalues i₀ = D := by
  classical
  -- Some eigen-coefficient ⟪vᵢ, x⟫ is nonzero, else Parseval forces ‖x‖ = 0.
  have hnormpos : (0 : ℝ) < ‖x‖ ^ 2 := by
    have : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    positivity
  have hpars := normSq_eq_eigen_sum A hA x
  rw [hpars] at hnormpos
  -- a sum of squares is positive, so some term is nonzero
  have hex : ∃ i : n, ⟪(hA.eigenvectorBasis i : EuclideanSpace ℝ n), x⟫ ^ 2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [Finset.sum_congr rfl (fun i _ => hcon i)] at hnormpos
    simp at hnormpos
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨i₀, ?_⟩
  have hne : ⟪(hA.eigenvectorBasis i₀ : EuclideanSpace ℝ n), x⟫ ≠ 0 := by
    intro h; exact hi₀ (by rw [h]; ring)
  have hrel := eigen_inner_relation_of_eigenvector A hA D x hx i₀
  exact mul_right_cancel₀ hne hrel

/-! ## Diagonal shift `A ↦ A + c • 1`

Adding `c` to the diagonal of `A` (the matrix `A + c • 1`) shifts the whole
spectrum by `c`. At the quadratic-form level this is
`⟪x, (A + c•1) x⟫ = ⟪x, A x⟫ + c‖x‖²`, which needs no reindexing of mathlib's eigenbasis.
In a Cheeger argument this handles adding self-loops to a graph: the Rayleigh bound on the
orthogonal complement of the top eigenvector of `A` shifts by `c`. -/

/-- The Euclidean linear map of the diagonal-shifted matrix `A + c • 1` acts as
`x ↦ A x + c • x` (linearity of `toEuclideanLin` plus the identity action of
`1`). -/
theorem toEuclideanLin_add_smul_one (A : Matrix n n ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ n) :
    Matrix.toEuclideanLin (A + c • (1 : Matrix n n ℝ)) x =
      Matrix.toEuclideanLin A x + c • x := by
  rw [← toEuclideanLin_apply', ← toEuclideanLin_apply']
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

omit [Fintype n] in
/-- `A + c • 1` is Hermitian when `A` is (a real scalar is self-adjoint, and the
identity matrix is Hermitian). -/
theorem isHermitian_add_smul_one {A : Matrix n n ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (A + c • (1 : Matrix n n ℝ)).IsHermitian :=
  hA.add ((Matrix.isHermitian_one).smul (IsSelfAdjoint.all c))

/-- **Quadratic form of the diagonal shift.**  `⟪x, (A + c•I) x⟫ = ⟪x, A x⟫ + c‖x‖²`.
The diagonal shift adds `c` times the squared norm to the quadratic form — the
form-level statement of the spectrum shift `μ ↦ μ + c`. -/
theorem quadForm_add_smul_one (A : Matrix n n ℝ) (c : ℝ) (x : EuclideanSpace ℝ n) :
    ⟪x, Matrix.toEuclideanLin (A + c • (1 : Matrix n n ℝ)) x⟫ =
      ⟪x, Matrix.toEuclideanLin A x⟫ + c * ‖x‖ ^ 2 := by
  rw [toEuclideanLin_add_smul_one, inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq]

/-- **Rayleigh bound for the diagonal shift.** If every eigenvalue of `A` except the one at
index `i₀` is `≤ c₀`, and `x ⟂ vᵢ₀` (the `i₀`-th eigenvector of `A`), then
`⟪x, (A + c•1) x⟫ ≤ (c₀ + c) · ‖x‖²`.

This is `quadForm_le_of_perp_top` combined with `quadForm_add_smul_one`: it gives the
second-eigenvalue Rayleigh bound for the shifted (e.g. self-looped) matrix without computing its
eigenbasis. -/
theorem quadForm_le_of_perp_top_add_smul_one (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (c₀ c : ℝ) (i₀ : n)
    (hgap : ∀ i : n, i ≠ i₀ → hA.eigenvalues i ≤ c₀)
    (x : EuclideanSpace ℝ n)
    (hperp : ⟪(hA.eigenvectorBasis i₀ : EuclideanSpace ℝ n), x⟫ = 0) :
    ⟪x, Matrix.toEuclideanLin (A + c • (1 : Matrix n n ℝ)) x⟫ ≤ (c₀ + c) * ‖x‖ ^ 2 := by
  rw [quadForm_add_smul_one]
  have hbase : ⟪x, Matrix.toEuclideanLin A x⟫ ≤ c₀ * ‖x‖ ^ 2 :=
    quadForm_le_of_perp_top A hA c₀ i₀ hgap x hperp
  nlinarith [hbase]

end Spectral
end ForMathlib
