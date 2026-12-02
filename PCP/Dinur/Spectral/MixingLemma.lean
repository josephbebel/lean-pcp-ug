import PCP.Dinur.Spectral.ExpanderInterface
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# The expander mixing lemma from a spectral-gap hypothesis (Dinur §2.1)

This module constructs an `ExpanderMixing G d lam` instance for a constraint
graph `G` from a spectral-gap hypothesis on its real symmetric adjacency
matrix `adjCountMatrix G` (the second-largest eigenvalue in absolute value is
`≤ lam`). `ExpanderMixing` is the mixing-lemma property of
`PCP.Dinur.Spectral.ExpanderInterface`; mathlib does not provide the expander mixing
lemma.

## The standard proof, and what is formalized here

Write `A = adjCountMatrix G`, a real symmetric (`IsHermitian`) matrix, with
orthonormal eigenbasis `v₀ … v_{n-1}` (from `Matrix.IsHermitian.eigenvectorBasis`)
and real eigenvalues `λ₀ … λ_{n-1}` (`Matrix.IsHermitian.eigenvalues`). For a
`d`-regular graph the all-ones vector `𝟙` is an eigenvector with eigenvalue `d`
(the Perron / top eigenvalue), and `‖𝟙‖² = n`.

For subsets `X, Y ⊆ V` let `𝟙_X, 𝟙_Y` be their indicator vectors in
`EuclideanSpace ℝ V`. The symmetrised edge count is the bilinear form
`e(X,Y) + e(Y,X) = ⟪𝟙_X, A 𝟙_Y⟫`. Expanding both indicators in the eigenbasis and
splitting off the top (all-ones) component:

  `⟪𝟙_X, A 𝟙_Y⟫ = (d / n) · |X| · |Y| + Σ_{i ≠ 0} λᵢ ⟪𝟙_X, vᵢ⟫ ⟪vᵢ, 𝟙_Y⟫`,

and the error term is bounded, using `|λᵢ| ≤ lam` for `i ≠ 0` and Cauchy–Schwarz
(`abs_inner_le_norm`, applied to the perpendicular components in the eigenbasis),
by `lam · ‖𝟙_X^⊥‖ · ‖𝟙_Y^⊥‖ ≤ lam · ‖𝟙_X‖ · ‖𝟙_Y‖ = lam · √(|X| |Y|)`.

## Main results

* `indicatorVec`, and the norm-squared identity `‖indicatorVec X‖² = |X|`
  (`norm_sq_indicatorVec`), hence `‖indicatorVec X‖ = √|X|`
  (`norm_indicatorVec`).
* `Real.sqrt (|X| * |Y|) = ‖𝟙_X‖ · ‖𝟙_Y‖` (`sqrt_card_mul`).
* `edgeCount_eq_bilinForm`: the *symmetrised* count `e(X,Y) + e(Y,X)` equals the
  `adjCount` bilinear form `⟪𝟙_X, A 𝟙_Y⟫` (the directed `e(X,Y)` alone equals it only for
  symmetric underlying multisets; see the lemma docstring for the convention).
* `allOnes_eigen`: the all-ones vector is the top eigenvector with eigenvalue
  `d` for a `d`-regular graph.
* `bilinForm_eq_double_sum`, `edgeCountBetween_eq_double_sum`,
  `bilinForm_eq_eigen_sum`: the dictionary lemmas (matrix entries ↔ counts ↔
  eigen-coordinates).
* `sum_abs_le_lam_mul_sqrt`: the discrete Cauchy–Schwarz bound on the error term.
* `spectral_split`: the eigenbasis expansion and the split of the distinguished all-ones
  (top, eigenvalue `d`) index from the rest, producing the main term
  `d|X||Y|/n` and the `lam`-bounded remainder (via Bessel and discrete Cauchy–Schwarz).
* `expanderMixing_bilinForm_of_spectralGap`: the expander mixing bound on the
  symmetrised count `e(X,Y) + e(Y,X)`.
* `expanderMixing_of_spectralGap`: the `ExpanderMixing` property. Since
  `ExpanderMixing.mixing` is stated on the *symmetrised* adjacency count
  `e(X,Y) + e(Y,X) = ⟨𝟙_X, A 𝟙_Y⟩` (the adjacency bilinear form of Dinur Lemma 2.2), it
  is literally the bound `expanderMixing_bilinForm_of_spectralGap`; no factor of two
  appears.
* `randomWalkDecay_of_spectralGap`: the `RandomWalkDecay` structure from its numeric
  bound, which is taken as a hypothesis (see its docstring).
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

open scoped BigOperators RealInnerProductSpace
open Matrix Finset

variable {V S : Type*} [Fintype V] [DecidableEq V]

/-! ## Indicator vectors in Euclidean space -/

/-- The indicator (characteristic) vector of `X ⊆ V` as an element of
`EuclideanSpace ℝ V`: `1` on `X`, `0` off it. -/
noncomputable def indicatorVec (X : Finset V) : EuclideanSpace ℝ V :=
  (WithLp.equiv 2 (V → ℝ)).symm (fun i => if i ∈ X then (1 : ℝ) else 0)

omit [Fintype V] in
@[simp]
theorem indicatorVec_apply (X : Finset V) (i : V) :
    indicatorVec X i = if i ∈ X then (1 : ℝ) else 0 := rfl

/-- The inner product of two indicator vectors counts the common elements:
`⟪𝟙_X, 𝟙_Y⟫ = |X ∩ Y|`. -/
theorem inner_indicatorVec (X Y : Finset V) :
    ⟪indicatorVec X, indicatorVec Y⟫ = ((X ∩ Y).card : ℝ) := by
  classical
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Pi.star_apply, star_trivial, indicatorVec, WithLp.equiv_symm_apply,
    WithLp.ofLp_toLp]
  have hterm : ∀ x : V,
      (if x ∈ Y then (1 : ℝ) else 0) * (if x ∈ X then (1 : ℝ) else 0)
        = if x ∈ X ∩ Y then (1 : ℝ) else 0 := by
    intro x
    by_cases hx : x ∈ X <;> by_cases hy : x ∈ Y <;>
      simp [hx, hy, Finset.mem_inter]
  simp_rw [hterm]
  rw [Finset.sum_boole]
  norm_cast
  congr 1
  ext x
  simp [Finset.mem_inter]

/-- The adjacency bilinear form `⟪𝟙_X, A 𝟙_Y⟫` written as a double sum over the
matrix entries: `∑ i, ∑ j, A i j · 𝟙_X i · 𝟙_Y j`. -/
theorem bilinForm_eq_double_sum (A : Matrix V V ℝ) (X Y : Finset V) :
    ⟪indicatorVec X,
        (WithLp.equiv 2 (V → ℝ)).symm (A *ᵥ
          (WithLp.equiv 2 (V → ℝ)) (indicatorVec Y))⟫ =
      ∑ i, ∑ j, A i j *
        (if i ∈ X then (1 : ℝ) else 0) * (if j ∈ Y then (1 : ℝ) else 0) := by
  classical
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Pi.star_apply, star_trivial, WithLp.equiv_symm_apply, WithLp.ofLp_toLp,
    indicatorVec, WithLp.equiv_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec]
  simp only [dotProduct]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- For a multiset over a finite type, its card equals the sum of pointwise
counts over the universe. -/
theorem card_eq_sum_count_univ {α : Type*} [Fintype α] [DecidableEq α]
    (M : Multiset α) :
    Multiset.card M = ∑ x : α, M.count x := by
  rw [← Multiset.toFinset_sum_count_eq M]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  rw [Multiset.count_eq_zero]
  rwa [Multiset.mem_toFinset] at hx

/-- `edgeCountBetween X Y` as a double sum over the matrix index set of the
underlying-edge counts: `e(X,Y) = ∑ i, ∑ j, (if i∈X ∧ j∈Y then count (i,j) M else 0)`. -/
theorem edgeCountBetween_eq_double_sum (G : ConstraintGraph V S) (X Y : Finset V) :
    (G.edgeCountBetween X Y : ℝ) =
      ∑ i, ∑ j, (Multiset.count (i, j) (underlyingMultiset G) : ℝ) *
        (if i ∈ X then (1 : ℝ) else 0) * (if j ∈ Y then (1 : ℝ) else 0) := by
  classical
  unfold edgeCountBetween
  rw [card_eq_sum_count_univ]
  rw [← Finset.sum_product']
  rw [Nat.cast_sum, Finset.univ_product_univ]
  apply Finset.sum_congr rfl
  intro p _
  rw [Multiset.count_filter]
  obtain ⟨i, j⟩ := p
  by_cases hi : i ∈ X <;> by_cases hj : j ∈ Y <;> simp [hi, hj]

/-- The squared Euclidean norm of an indicator vector is the cardinality of the
set: `‖𝟙_X‖² = |X|`. -/
theorem norm_sq_indicatorVec (X : Finset V) :
    ‖indicatorVec X‖ ^ 2 = (X.card : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_indicatorVec]
  simp

/-- The Euclidean norm of an indicator vector: `‖𝟙_X‖ = √|X|`. -/
theorem norm_indicatorVec (X : Finset V) :
    ‖indicatorVec X‖ = Real.sqrt (X.card : ℝ) := by
  have h := norm_sq_indicatorVec (V := V) X
  have hnn : (0 : ℝ) ≤ ‖indicatorVec X‖ := norm_nonneg _
  rw [← h, Real.sqrt_sq hnn]

/-- `√(|X| · |Y|) = ‖𝟙_X‖ · ‖𝟙_Y‖`: the right-hand side of the mixing-lemma
error bound, rewritten as a product of indicator-vector norms. -/
theorem sqrt_card_mul (X Y : Finset V) :
    Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) =
      ‖indicatorVec X‖ * ‖indicatorVec Y‖ := by
  rw [norm_indicatorVec, norm_indicatorVec,
    Real.sqrt_mul (by positivity)]

/-! ## The Cauchy–Schwarz bound on the error term

The error term in the mixing lemma is a `lam`-scaled bilinear pairing of the
perpendicular components of the two indicator vectors.  We record the abstract
Cauchy–Schwarz bound that controls it. -/

omit [DecidableEq V] in
/-- For any two vectors `x⊥, y⊥` in `EuclideanSpace ℝ V` and `lam ≥ 0`,
`lam · |⟪x⊥, y⊥⟫| ≤ lam · ‖x⊥‖ · ‖y⊥‖`: the Cauchy–Schwarz step (`abs_inner_le_norm`) of the
mixing-lemma proof, applied to the components perpendicular to the all-ones vector. -/
theorem mixing_error_bound_abstract (lam : ℝ) (hlam : 0 ≤ lam)
    (xperp yperp : EuclideanSpace ℝ V) :
    lam * |⟪xperp, yperp⟫| ≤ lam * (‖xperp‖ * ‖yperp‖) := by
  have hcs : |⟪xperp, yperp⟫| ≤ ‖xperp‖ * ‖yperp‖ :=
    abs_real_inner_le_norm xperp yperp
  exact mul_le_mul_of_nonneg_left hcs hlam

/-! ## The graph-combinatorial and spectral steps

The main steps of the mixing lemma: edge counts as a bilinear form
(`edgeCount_eq_bilinForm`), the all-ones top eigenvector (`allOnes_eigen`), and the
spectral split (`spectral_split`). -/

/-- **Edge counts as a bilinear form.** The *symmetrised* edge count
`e(X,Y) + e(Y,X)` equals the adjacency bilinear form `⟪𝟙_X, A 𝟙_Y⟫` evaluated at
the indicator vectors of `X` and `Y`, where `A = adjCountMatrix G`.

**Convention.** `adjCount i j = count (i,j) + count (j,i)` symmetrises both
orientations of every underlying edge. Hence the bilinear form
`∑ᵢⱼ adjCount i j · 𝟙_X i · 𝟙_Y j` counts each underlying edge `(a,b)` with
`a∈X, b∈Y` once (via the `count (i,j)` part with `i=a, j=b`) and each underlying
edge `(a,b)` with `a∈Y, b∈X` once (via the `count (j,i)` part), i.e. it is exactly
the directed count `e(X,Y)` plus the reversed directed count `e(Y,X)`. The directed
count `e(X,Y)` alone equals the bilinear form only when the underlying multiset is
symmetric (every `(a,b)` and `(b,a)` appear equally), as after Dinur's
edge-symmetrisation. -/
theorem edgeCount_eq_bilinForm (G : ConstraintGraph V S) (X Y : Finset V) :
    (G.edgeCountBetween X Y : ℝ) + (G.edgeCountBetween Y X : ℝ) =
      ⟪indicatorVec X,
        (WithLp.equiv 2 (V → ℝ)).symm (G.adjCountMatrix *ᵥ
          (WithLp.equiv 2 (V → ℝ)) (indicatorVec Y))⟫ := by
  classical
  rw [bilinForm_eq_double_sum, edgeCountBetween_eq_double_sum,
    edgeCountBetween_eq_double_sum]
  -- A i j = count (i,j) + count (j,i); expand and reindex the reversed term.
  have hA : ∀ i j : V, G.adjCountMatrix i j =
      (Multiset.count (i, j) (underlyingMultiset G) : ℝ) +
      (Multiset.count (j, i) (underlyingMultiset G) : ℝ) := by
    intro i j
    simp only [adjCountMatrix, Matrix.of_apply, adjCount, Nat.cast_add]
  rw [show (∑ i, ∑ j, G.adjCountMatrix i j *
        (if i ∈ X then (1 : ℝ) else 0) * (if j ∈ Y then (1 : ℝ) else 0)) =
      (∑ i, ∑ j, (Multiset.count (i, j) (underlyingMultiset G) : ℝ) *
        (if i ∈ X then (1 : ℝ) else 0) * (if j ∈ Y then (1 : ℝ) else 0)) +
      (∑ i, ∑ j, (Multiset.count (j, i) (underlyingMultiset G) : ℝ) *
        (if i ∈ X then (1 : ℝ) else 0) * (if j ∈ Y then (1 : ℝ) else 0)) from ?_]
  · -- The second sum equals e(Y,X) after swapping the two summation indices.
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hA]
    ring

/-- **All-ones is the top eigenvector.**  For a `d`-regular graph (with the
self-loop convention of `adjCount`), the all-ones vector `𝟙_V` is an eigenvector
of `adjCountMatrix G` with eigenvalue `d`. -/
theorem allOnes_eigen (G : ConstraintGraph V S) (d : ℕ)
    (hd : G.IsRegularWithLoops d) :
    G.adjCountMatrix *ᵥ (fun _ : V => (1 : ℝ)) = (fun _ : V => (d : ℝ)) := by
  -- The `i`-th entry is `∑ j, adjCount i j * 1 = ∑ j, adjCount i j = d`.
  funext i
  simp only [Matrix.mulVec, adjCountMatrix, Matrix.of_apply, dotProduct, mul_one]
  rw [← Nat.cast_sum]
  rw [hd i]

/-- The adjacency action `y ↦ (equiv).symm (A *ᵥ (equiv) y)` used in this file is the linear
map `Matrix.toEuclideanLin A`. -/
theorem bilinForm_arg_eq_toEuclideanLin (A : Matrix V V ℝ)
    (y : EuclideanSpace ℝ V) :
    (WithLp.equiv 2 (V → ℝ)).symm (A *ᵥ (WithLp.equiv 2 (V → ℝ)) y) =
      Matrix.toEuclideanLin A y := rfl

/-- **Eigenbasis expansion of the bilinear form.**  For a Hermitian matrix `A`
with orthonormal eigenbasis `v_i = b i` and eigenvalues `λ_i`,
`⟪𝟙_X, A 𝟙_Y⟫ = ∑ i, λ_i · ⟪𝟙_X, v_i⟫ · ⟪v_i, 𝟙_Y⟫`.  This is the spectral
decomposition of the bilinear form; the main term and remainder of the mixing
lemma are obtained by splitting this sum. -/
theorem bilinForm_eq_eigen_sum (G : ConstraintGraph V S) (X Y : Finset V) :
    ⟪indicatorVec X,
        (WithLp.equiv 2 (V → ℝ)).symm (G.adjCountMatrix *ᵥ
          (WithLp.equiv 2 (V → ℝ)) (indicatorVec Y))⟫ =
      ∑ i, G.eigenvalues i *
        ⟪indicatorVec X, (G.isHermitian_adjCountMatrix.eigenvectorBasis i :
            EuclideanSpace ℝ V)⟫ *
        ⟪(G.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V),
            indicatorVec Y⟫ := by
  classical
  set hA := G.isHermitian_adjCountMatrix
  set b := hA.eigenvectorBasis with hb
  rw [bilinForm_arg_eq_toEuclideanLin]
  -- Expand 𝟙_Y in the eigenbasis: 𝟙_Y = ∑ i ⟪b i, 𝟙_Y⟫ • b i.
  have hY : indicatorVec Y = ∑ i, ⟪b i, indicatorVec Y⟫ • (b i : EuclideanSpace ℝ V) :=
    (b.sum_repr' (indicatorVec Y)).symm
  conv_lhs => rw [hY]
  rw [map_sum]
  -- toEuclideanLin A (c • b i) = c • (A *ᵥ b i)-image = (eigenvalue i • c) • b i
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  have hev : Matrix.toEuclideanLin G.adjCountMatrix (b i) =
      (G.eigenvalues i) • (b i : EuclideanSpace ℝ V) := by
    have := hA.mulVec_eigenvectorBasis i
    have heq : Matrix.toEuclideanLin G.adjCountMatrix (b i) =
        (WithLp.equiv 2 (V → ℝ)).symm (G.adjCountMatrix *ᵥ
          (WithLp.equiv 2 (V → ℝ)) (b i)) := (bilinForm_arg_eq_toEuclideanLin _ _).symm
    rw [heq]
    show (WithLp.equiv 2 (V → ℝ)).symm (G.adjCountMatrix *ᵥ ⇑(b i)) = _
    rw [this]
    rfl
  rw [hev]
  simp only [inner_smul_right]
  ring

/-- **Discrete Cauchy–Schwarz error bound.**  If `|c i| ≤ lam` (with
`lam ≥ 0`) for all `i ∈ s`, then `|∑_{i∈s} c i · a i · b i| ≤ lam · √(∑ a²) · √(∑ b²)`.
This is the abstract bound on the mixing-lemma remainder. -/
theorem sum_abs_le_lam_mul_sqrt {ι : Type*} (s : Finset ι) (lam : ℝ) (hlam : 0 ≤ lam)
    (c a b : ι → ℝ) (hc : ∀ i ∈ s, |c i| ≤ lam) :
    |∑ i ∈ s, c i * a i * b i| ≤
      lam * Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  -- Step 1: |Σ c a b| ≤ Σ |c| |a| |b| ≤ lam Σ |a| |b|.
  have h1 : |∑ i ∈ s, c i * a i * b i| ≤ ∑ i ∈ s, lam * (|a i| * |b i|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro i hi
    rw [abs_mul, abs_mul]
    have : |c i| * |a i| * |b i| ≤ lam * |a i| * |b i| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right (hc i hi) (abs_nonneg _)
    calc |c i| * |a i| * |b i| ≤ lam * |a i| * |b i| := this
      _ = lam * (|a i| * |b i|) := by ring
  rw [← Finset.mul_sum] at h1
  -- Step 2: Σ |a||b| ≤ √(Σa²) √(Σb²) via discrete Cauchy–Schwarz.
  have hcs : (∑ i ∈ s, |a i| * |b i|) ≤
      Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
    have hsq : (∑ i ∈ s, |a i| * |b i|) ^ 2 ≤
        (∑ i ∈ s, |a i| ^ 2) * (∑ i ∈ s, |b i| ^ 2) :=
      sum_mul_sq_le_sq_mul_sq s (fun i => |a i|) (fun i => |b i|)
    have hnn : (0 : ℝ) ≤ ∑ i ∈ s, |a i| * |b i| :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
    rw [← Real.sqrt_mul (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
    simp only [sq_abs] at hsq
    calc ∑ i ∈ s, |a i| * |b i|
        = Real.sqrt ((∑ i ∈ s, |a i| * |b i|) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt ((∑ i ∈ s, a i ^ 2) * ∑ i ∈ s, b i ^ 2) := Real.sqrt_le_sqrt hsq
  calc |∑ i ∈ s, c i * a i * b i| ≤ lam * ∑ i ∈ s, |a i| * |b i| := h1
    _ ≤ lam * (Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs hlam
    _ = lam * Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by ring

/-- **Spectral split.**  Combining the eigenbasis expansion of the bilinear form
`⟪𝟙_X, A 𝟙_Y⟫` with the orthogonal decomposition against the all-ones (top)
eigenvector, the bilinear form equals the main term `d|X||Y|/n` plus a remainder
controlled by `lam · ‖𝟙_X‖ · ‖𝟙_Y‖` (using `|λᵢ| ≤ lam` for the non-top
eigenvalues and Cauchy–Schwarz on the perpendicular components). -/
theorem spectral_split (G : ConstraintGraph V S) (d : ℕ) (lam : ℝ)
    (hlam : 0 ≤ lam)
    (i₀ : V)
    -- The distinguished top index `i₀` carries the unit all-ones vector `𝟙_V / √n`,
    -- with eigenvalue `d`.
    (hi₀ : (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V)
        = (Real.sqrt (Fintype.card V))⁻¹ • indicatorVec (Finset.univ : Finset V))
    (hev₀ : G.eigenvalues i₀ = (d : ℝ))
    -- Every *other* eigenvalue is bounded by `lam` in absolute value.
    (hgap : ∀ i : V, i ≠ i₀ → |G.eigenvalues i| ≤ lam)
    (X Y : Finset V) :
    |⟪indicatorVec X,
        (WithLp.equiv 2 (V → ℝ)).symm (G.adjCountMatrix *ᵥ
          (WithLp.equiv 2 (V → ℝ)) (indicatorVec Y))⟫ -
        (d : ℝ) * X.card * Y.card / (Fintype.card V)| ≤
      lam * (‖indicatorVec X‖ * ‖indicatorVec Y‖) := by
  classical
  set hA := G.isHermitian_adjCountMatrix
  set b := hA.eigenvectorBasis with hb
  set n := Fintype.card V with hn
  -- abbreviations for the eigenbasis coordinate functions
  set a : V → ℝ := fun i => ⟪indicatorVec X, (b i : EuclideanSpace ℝ V)⟫ with ha
  set c : V → ℝ := fun i => ⟪(b i : EuclideanSpace ℝ V), indicatorVec Y⟫ with hc
  -- The bilinear form is the eigen-sum.
  rw [bilinForm_eq_eigen_sum]
  -- The all-ones-index coordinates: ⟪𝟙_X, b i₀⟫ = |X|/√n, ⟪b i₀, 𝟙_Y⟫ = |Y|/√n.
  have hcardpos : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have ha0 : a i₀ = (X.card : ℝ) / Real.sqrt n := by
    simp only [ha, hi₀, inner_smul_right, inner_indicatorVec]
    rw [Finset.inter_univ]
    rw [div_eq_inv_mul]
  have hc0 : c i₀ = (Y.card : ℝ) / Real.sqrt n := by
    simp only [hc, hi₀, inner_smul_left, inner_indicatorVec]
    rw [Finset.univ_inter]
    rw [map_inv₀, RCLike.conj_to_real]
    rw [div_eq_inv_mul]
  -- Split the eigen-sum into the top index and the rest.
  have hsplit : (∑ i, G.eigenvalues i * a i * c i) =
      G.eigenvalues i₀ * a i₀ * c i₀ +
      ∑ i ∈ Finset.univ.erase i₀, G.eigenvalues i * a i * c i := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
    ring
  rw [hsplit]
  -- The top index gives exactly the main term d|X||Y|/n.
  have hmain : G.eigenvalues i₀ * a i₀ * c i₀ =
      (d : ℝ) * X.card * Y.card / n := by
    rw [hev₀, ha0, hc0]
    by_cases hzero : n = 0
    · simp [hzero]
    · have hsqrtpos : (0 : ℝ) < Real.sqrt n :=
        Real.sqrt_pos.mpr (by positivity)
      field_simp
      rw [Real.sq_sqrt hcardpos]
      ring
  rw [hmain]
  rw [add_sub_cancel_left]
  -- Discrete Cauchy–Schwarz on the indices other than `i₀`.
  have herr := sum_abs_le_lam_mul_sqrt (Finset.univ.erase i₀) lam hlam
    G.eigenvalues a c (fun i hi => hgap i (Finset.ne_of_mem_erase hi))
  refine herr.trans ?_
  -- Bessel: Σ_{i≠i₀} a i² ≤ ‖𝟙_X‖², similarly for c.
  have hbessel_a : (∑ i ∈ Finset.univ.erase i₀, a i ^ 2) ≤ ‖indicatorVec X‖ ^ 2 := by
    have hfull : (∑ i : V, a i ^ 2) = ‖indicatorVec X‖ ^ 2 := by
      simp only [ha]
      have := b.sum_sq_inner_left (indicatorVec X)
      simpa using this
    calc (∑ i ∈ Finset.univ.erase i₀, a i ^ 2)
        ≤ ∑ i : V, a i ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          intro i _ _; positivity
      _ = ‖indicatorVec X‖ ^ 2 := hfull
  have hbessel_c : (∑ i ∈ Finset.univ.erase i₀, c i ^ 2) ≤ ‖indicatorVec Y‖ ^ 2 := by
    have hfull : (∑ i : V, c i ^ 2) = ‖indicatorVec Y‖ ^ 2 := by
      simp only [hc]
      have := b.sum_sq_inner_right (indicatorVec Y)
      simpa using this
    calc (∑ i ∈ Finset.univ.erase i₀, c i ^ 2)
        ≤ ∑ i : V, c i ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          intro i _ _; positivity
      _ = ‖indicatorVec Y‖ ^ 2 := hfull
  -- Combine: lam · √(Σa²) · √(Σc²) ≤ lam · ‖𝟙_X‖ · ‖𝟙_Y‖.
  have hsa : Real.sqrt (∑ i ∈ Finset.univ.erase i₀, a i ^ 2) ≤ ‖indicatorVec X‖ := by
    rw [show ‖indicatorVec X‖ = Real.sqrt (‖indicatorVec X‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm]
    exact Real.sqrt_le_sqrt hbessel_a
  have hsc : Real.sqrt (∑ i ∈ Finset.univ.erase i₀, c i ^ 2) ≤ ‖indicatorVec Y‖ := by
    rw [show ‖indicatorVec Y‖ = Real.sqrt (‖indicatorVec Y‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm]
    exact Real.sqrt_le_sqrt hbessel_c
  have hsa_nn : (0 : ℝ) ≤ Real.sqrt (∑ i ∈ Finset.univ.erase i₀, a i ^ 2) :=
    Real.sqrt_nonneg _
  have hsc_nn : (0 : ℝ) ≤ Real.sqrt (∑ i ∈ Finset.univ.erase i₀, c i ^ 2) :=
    Real.sqrt_nonneg _
  calc lam * Real.sqrt (∑ i ∈ Finset.univ.erase i₀, a i ^ 2) *
        Real.sqrt (∑ i ∈ Finset.univ.erase i₀, c i ^ 2)
      ≤ lam * ‖indicatorVec X‖ * ‖indicatorVec Y‖ := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hsa hlam
        · exact hsc
        · exact hsc_nn
        · exact mul_nonneg hlam (norm_nonneg _)
    _ = lam * (‖indicatorVec X‖ * ‖indicatorVec Y‖) := by ring

/-! ## The mixing-lemma construction

Assembling the pieces: given the spectral-gap hypotheses, the bilinear-form
identity, and the spectral split, we obtain the mixing bound — and hence an
`ExpanderMixing` instance. -/

/-- **Expander mixing lemma on the symmetrised count** (Dinur §2.1), from the count
identity `edgeCount_eq_bilinForm` and the spectral split `spectral_split`.

For a graph whose adjacency matrix has the all-ones vector as a *simple* top
eigenvector (the distinguished index `i₀`, eigenvalue `d`, normalized all-ones
eigenvector) and all other eigenvalues `≤ lam` in absolute value, the
*symmetrised* edge count `e(X,Y) + e(Y,X)` is within `lam · √(|X| |Y|)` of the
random-graph expectation `d|X||Y|/n`.

The symmetrised count `e(X,Y) + e(Y,X)` is exactly the adjacency bilinear form
`⟪𝟙_X, A 𝟙_Y⟫` (with `A` summing both orientations, the `adjCount` convention).
See `expanderMixing_of_spectralGap` for the `ExpanderMixing` form. -/
theorem expanderMixing_bilinForm_of_spectralGap (G : ConstraintGraph V S) (d : ℕ)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (i₀ : V)
    (hi₀ : (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V)
        = (Real.sqrt (Fintype.card V))⁻¹ • indicatorVec (Finset.univ : Finset V))
    (hev₀ : G.eigenvalues i₀ = (d : ℝ))
    (hgap : ∀ i : V, i ≠ i₀ → |G.eigenvalues i| ≤ lam)
    (X Y : Finset V) :
    |((G.edgeCountBetween X Y : ℝ) + (G.edgeCountBetween Y X : ℝ)) -
        (d : ℝ) * X.card * Y.card / (Fintype.card V)| ≤
      lam * Real.sqrt (X.card * Y.card) := by
  rw [edgeCount_eq_bilinForm G X Y, sqrt_card_mul X Y]
  exact spectral_split G d lam hlam i₀ hi₀ hev₀ hgap X Y

/-- **Expander mixing lemma**, as the `ExpanderMixing` property of
`PCP.Dinur.Spectral.ExpanderInterface`.

Under the spectral-gap hypotheses (the normalized all-ones vector is the eigenvector at
index `i₀` with eigenvalue `d`, all other eigenvalues are `≤ lam` in absolute value), the
**symmetrised (adjacency) edge count** `e(X,Y) + e(Y,X)` satisfies the mixing bound with
respect to the spectral degree `d` and second eigenvalue `lam`.

`ExpanderMixing.mixing` is stated on the symmetrised count
`e(X,Y) + e(Y,X) = ⟨𝟙_X, A 𝟙_Y⟩`, the adjacency bilinear form of Dinur Lemma 2.2 (with
`A = adjCountMatrix G` summing both orientations). The spectral degree `d` is the
`adjCount` row sum, consistent with that bilinear form, so no factor of two appears:
the statement is literally `expanderMixing_bilinForm_of_spectralGap`. -/
theorem expanderMixing_of_spectralGap (G : ConstraintGraph V S) (d : ℕ) (lam : ℝ)
    (hlam : 0 ≤ lam)
    (i₀ : V)
    (hi₀ : (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V)
        = (Real.sqrt (Fintype.card V))⁻¹ • indicatorVec (Finset.univ : Finset V))
    (hev₀ : G.eigenvalues i₀ = (d : ℝ))
    (hgap : ∀ i : V, i ≠ i₀ → |G.eigenvalues i| ≤ lam) :
    ExpanderMixing G d lam where
  mixing X Y :=
    expanderMixing_bilinForm_of_spectralGap G d lam hlam i₀ hi₀ hev₀ hgap X Y

/-! ## Proposition 2.5 (random-walk decay)

Dinur's Proposition 2.5 bounds the probability that an `(i+1)`-st random-walk
step lands in an edge set `F`. The `RandomWalkDecay` structure of
`PCP.Dinur.Spectral.ExpanderInterface` records only the numeric decay bound, for
abstract step probabilities; the probabilistic statement is developed in
`PCP.Dinur.Spectral.RandomWalkDecay`. -/

/-- **Random-walk decay** (Dinur Proposition 2.5) as a `RandomWalkDecay` structure.
For a `d`-regular graph and an abstract step-probability sequence `p`, the hypothesis `hp`
is the decay bound `p i ≤ |F|/|E| + (|lam|/d)^i` itself, and the theorem only restates it
as a `RandomWalkDecay`; nothing here relates `p` to the walk on `G`.

In Prop 2.5's proof the bound comes from decomposing the start distribution
`x = x^∥ + x^⊥` against the all-ones eigenvector, `‖Aⁱ x^⊥‖ ≤ λ̃ⁱ ‖x^⊥‖`
(operator-norm decay of the normalized adjacency on the perpendicular space, `λ̃ = lam/d`),
then Cauchy–Schwarz against the edge-set indicator `y`. -/
theorem randomWalkDecay_of_spectralGap (G : ConstraintGraph V S) (d : ℕ) (lam : ℝ)
    (hlam : 0 ≤ lam) (hd : G.IsRegularWithLoops d)
    (Fcard Ecard : ℕ) (p : ℕ → ℝ)
    (hp : ∀ i : ℕ, p i ≤ (Fcard : ℝ) / (Ecard : ℝ) + (|lam| / d) ^ i) :
    RandomWalkDecay G d lam Fcard Ecard p := by
  have _ : 0 ≤ lam := hlam
  have _ : G.IsRegularWithLoops d := hd
  exact ⟨fun i => hp i⟩

end ConstraintGraph
end
end PCP.Dinur
