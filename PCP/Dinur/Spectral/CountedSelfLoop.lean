import PCP.Dinur.Spectral.ExpanderInterface
import PCP.Dinur.Spectral.MixingLemma
import ForMathlib.LinearAlgebra.HermitianMinMax
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# The counted self-loop construction for the Cheeger transform (Dinur Cor. 2.4)

Dinur's Corollary 2.4 turns a `d`-regular *edge*-expander into a spectral expander
by adding self-loops, which shifts the spectrum to be nonnegative. In this file's
`adjCount` convention, adding `c` single-count loop edges per vertex increases
the degree from `d` to `d + 2c` and shifts the adjacency matrix by `2c·I`.
Thus `c = d` gives degree `3d` and shift `2d·I`, rather than degree doubling; the
construction is stated for general `c`. With a nonnegative spectrum, the second-largest
eigenvalue in absolute value coincides with the second-largest signed eigenvalue.

This file builds the construction and its elementary spectral facts:

* `addSelfLoopsCount G c`: the constraint graph `G` with `c` self-loop edges added at every
  vertex; `underlyingMultiset_addSelfLoopsCount` and `loopPairs_count` count the added
  endpoint pairs.
* `adjCount_addSelfLoopsCount`, `adjCountMatrix_addSelfLoopsCount`:
  `A(G + c loops) = A(G) + (2c)·I` (`adjCount` counts a self-loop twice, see
  `PCP.Dinur.Spectral.ExpanderInterface`).
* `isRegularWithLoops_addSelfLoopsCount`: `G + c loops` is `(d + 2c)`-regular.
* `adjCountMatrix_mulVec_one_addSelfLoopsCount`: the all-ones vector is an eigenvector of
  `G + c loops` with eigenvalue `d + 2c`.
* `quadForm_adjCountMatrix_ge_neg_degree`, `quadForm_adjCountMatrix_le_degree`: for a
  `d`-regular graph, `-d·‖x‖² ≤ ⟪x, A x⟫ ≤ d·‖x‖²` (signless-Laplacian and Laplacian
  identities), hence every eigenvalue lies in `[-d, d]`.
* `eigenvalues_addSelfLoopsCount_ge`, `abs_eigenvalues_addSelfLoopsCount_le`: the eigenvalues
  of `G + c loops` are `≥ 2c - d`, so for `2c ≥ d` a signed upper bound on an eigenvalue is
  an absolute one.
* `exists_top_index_addSelfLoopsCount`: the top eigenvalue `d + 2c` is attained at some index
  of the sorted eigenbasis.
* `isIrreducible_addSelfLoopsCount`: adding self-loops preserves irreducibility of the
  adjacency matrix.

The converse Cheeger level-set sweep is separate from this construction. The expander
family used by the Dinur formalization is built in `Expanders.ZigZag.Dinur.Spectral`.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

open scoped BigOperators RealInnerProductSpace
open Matrix Finset

variable {V S : Type*}

/-! ## The self-looped constraint graph `addSelfLoopsCount G c` -/

/-- A single self-loop edge at vertex `i`, with endpoints `i, i` and empty relation `∅`. Only
its endpoints matter for the adjacency computations of this file. -/
def loopEdge (i : V) : ConstraintEdge V S := ⟨i, i, ∅⟩

variable [Fintype V]

/-- The multiset of `c` self-loop edges at *every* vertex of `V`. -/
def selfLoopEdges (V S : Type*) [Fintype V] (c : ℕ) : Multiset (ConstraintEdge V S) :=
  (Finset.univ : Finset V).val.bind (fun i => Multiset.replicate c (loopEdge (S := S) i))

/-- The self-looped constraint graph: `G` with `c` self-loops added at each vertex
(the self-loop step of Dinur's Corollary 2.4). Self-loops are ordinary edges in the
`Multiset` edge model. -/
def addSelfLoopsCount (G : ConstraintGraph V S) (c : ℕ) : ConstraintGraph V S :=
  ⟨G.edges + selfLoopEdges V S c⟩

/-- The underlying endpoint-pair multiset of `addSelfLoopsCount G c` is the underlying
multiset of `G` plus the self-loop pairs `(i, i)` (each with multiplicity `c`). -/
theorem underlyingMultiset_addSelfLoopsCount (G : ConstraintGraph V S) (c : ℕ) :
    underlyingMultiset (addSelfLoopsCount G c) =
      underlyingMultiset G +
        (Finset.univ : Finset V).val.bind (fun i => Multiset.replicate c ((i, i) : V × V)) := by
  unfold underlyingMultiset addSelfLoopsCount selfLoopEdges
  rw [Multiset.map_add, Multiset.map_bind]
  congr 1
  apply Multiset.bind_congr
  intro i _
  rw [Multiset.map_replicate]
  rfl

variable [DecidableEq V]

/-- The count of an endpoint pair `(a, b)` among the added self-loop pairs:
`c` if `a = b`, else `0`. -/
theorem loopPairs_count (c : ℕ) (a b : V) :
    Multiset.count (a, b)
        ((Finset.univ : Finset V).val.bind
          (fun i => Multiset.replicate c ((i, i) : V × V))) =
      if a = b then c else 0 := by
  rw [Multiset.count_bind]
  rw [Multiset.map_congr rfl
    (g := fun i => if a = b ∧ i = a then c else 0) ?_]
  · -- sum over univ of `if a = b ∧ i = a then c else 0` is `if a = b then c else 0`
    by_cases hab : a = b
    · subst hab
      rw [show (fun i => if a = a ∧ i = a then c else 0)
            = (fun i => if i = a then c else 0) from by
        funext i; simp]
      rw [ite_eq_left rfl]
      -- ∑_{i ∈ univ} (if i = a then c else 0) = c
      rw [show ((Finset.univ : Finset V).val.map (fun i => if i = a then c else 0)).sum
            = ∑ i : V, (if i = a then c else 0) from rfl]
      rw [Finset.sum_ite_eq' Finset.univ a (fun _ => c)]
      simp
    · rw [ite_eq_right hab]
      rw [show (fun i => if a = b ∧ i = a then c else 0) = (fun _ => 0) from by
        funext i; rw [ite_eq_right (fun h => hab h.1)]]
      simp
  · intro i _
    rw [Multiset.count_replicate]
    by_cases hab : a = b
    · subst hab
      by_cases hia : i = a
      · subst hia; simp
      · rw [ite_eq_right (by rw [Prod.ext_iff]; rintro ⟨h1, _⟩; exact hia h1)]
        simp [hia]
    · rw [ite_eq_right (by rw [Prod.ext_iff]; rintro ⟨h1, h2⟩; exact hab (h1.symm.trans h2))]
      simp [hab]

/-- Adding `c` self-loops at every vertex raises `adjCount i i` by `2c` (a self-loop is
counted twice) and leaves `adjCount i j` unchanged for `i ≠ j`. -/
theorem adjCount_addSelfLoopsCount (G : ConstraintGraph V S) (c : ℕ) (i j : V) :
    (addSelfLoopsCount G c).adjCount i j =
      G.adjCount i j + (if i = j then 2 * c else 0) := by
  unfold adjCount
  rw [underlyingMultiset_addSelfLoopsCount, Multiset.count_add, Multiset.count_add,
    loopPairs_count, loopPairs_count]
  by_cases h : i = j
  · subst h; simp only [ite_eq_left]; omega
  · rw [ite_eq_right h, ite_eq_right (fun heq => h heq.symm), ite_eq_right h]
    ring

/-- `A(G + c loops) = A(G) + (2c)·I`: the diagonal
gains `2c` from the `c` self-loops (each counted twice by `adjCount`), the
off-diagonal is unchanged. -/
theorem adjCountMatrix_addSelfLoopsCount (G : ConstraintGraph V S) (c : ℕ) :
    (addSelfLoopsCount G c).adjCountMatrix =
      G.adjCountMatrix + ((2 * c : ℕ) : ℝ) • (1 : Matrix V V ℝ) := by
  ext i j
  simp only [adjCountMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  rw [adjCount_addSelfLoopsCount]
  by_cases h : i = j
  · subst h; simp
  · rw [ite_eq_right h]; simp [h]

/-- If `G` is `d`-regular (with loops), then
`addSelfLoopsCount G c` is `(d + 2c)`-regular: each row sum gains `2c` from the `c`
self-loops at that vertex. -/
theorem isRegularWithLoops_addSelfLoopsCount {G : ConstraintGraph V S} {d : ℕ}
    (hreg : G.IsRegularWithLoops d) (c : ℕ) :
    (addSelfLoopsCount G c).IsRegularWithLoops (d + 2 * c) := by
  intro i
  have : (∑ j : V, (addSelfLoopsCount G c).adjCount i j)
      = (∑ j : V, (G.adjCount i j + (if i = j then 2 * c else 0))) := by
    apply Finset.sum_congr rfl
    intro j _
    exact adjCount_addSelfLoopsCount G c i j
  rw [this, Finset.sum_add_distrib, hreg i]
  rw [Finset.sum_ite_eq Finset.univ i (fun _ => 2 * c)]
  simp

/-- The all-ones vector is an eigenvector of the self-looped graph `addSelfLoopsCount G c`
with eigenvalue `d + 2c`: `A(G + c loops) · 𝟙 = (d + 2c) · 𝟙`. This combines
`MixingLemma.allOnes_eigen` (eigenvalue `d` for the `d`-regular `G`) with the diagonal
`(2c)·I` shift. -/
theorem adjCountMatrix_mulVec_one_addSelfLoopsCount {G : ConstraintGraph V S} {d : ℕ}
    (hreg : G.IsRegularWithLoops d) (c : ℕ) :
    (addSelfLoopsCount G c).adjCountMatrix *ᵥ (fun _ : V => (1 : ℝ)) =
      (fun _ : V => ((d + 2 * c : ℕ) : ℝ)) := by
  rw [adjCountMatrix_addSelfLoopsCount, Matrix.add_mulVec, allOnes_eigen G d hreg,
    Matrix.smul_mulVec, Matrix.one_mulVec]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  push_cast
  ring

/-! ## The Rayleigh lower bound `⟪x, A x⟫ ≥ -d·‖x‖²` for a `d`-regular graph

A `d`-regular graph's adjacency eigenvalues are all `≥ -d`; equivalently the
*signless Laplacian* `A + d·I` is positive semidefinite.  We prove the
quadratic-form version `⟪x, A x⟫ ≥ -d·‖x‖²` at the matrix-entry level via
the signless-Laplacian identity
`2·⟪x,(A+d·I)x⟫ = ∑_{i,j} adjCount i j · (x_i + x_j)² ≥ 0`,
using the symmetry `adjCount i j = adjCount j i` and regularity
`∑_j adjCount i j = d`. After the self-loop shift this makes the spectrum nonnegative. -/

/-- The quadratic form `⟪x, A x⟫` written as a double sum over matrix entries:
`⟪x, A x⟫ = ∑ i, ∑ j, A i j · x_i · x_j`. -/
theorem quadForm_eq_double_sum (A : Matrix V V ℝ) (x : EuclideanSpace ℝ V) :
    ⟪x, Matrix.toEuclideanLin A x⟫ =
      ∑ i, ∑ j, A i j * x i * x j := by
  classical
  rw [← bilinForm_arg_eq_toEuclideanLin A x]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Pi.star_apply, star_trivial, WithLp.equiv_symm_apply, WithLp.ofLp_toLp,
    WithLp.equiv_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec]
  simp only [dotProduct]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  show A i j * (WithLp.equiv 2 (V → ℝ)) x j * (WithLp.equiv 2 (V → ℝ)) x i = A i j * x i * x j
  simp only [WithLp.equiv_apply]
  ring

/-- `‖x‖²` as a double sum weighted by the (regular) degree:
`d·‖x‖² = ∑ i, ∑ j, adjCount i j · x_i²` (each row sums to `d`). -/
theorem degree_normSq_eq_double_sum {G : ConstraintGraph V S} {d : ℕ}
    (hreg : G.IsRegularWithLoops d) (x : EuclideanSpace ℝ V) :
    (d : ℝ) * ‖x‖ ^ 2 = ∑ i, ∑ j, (G.adjCount i j : ℝ) * x i ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Pi.star_apply, star_trivial]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul]
  have hd : (∑ j : V, (G.adjCount i j : ℝ)) = (d : ℝ) := by
    rw [← Nat.cast_sum, hreg i]
  rw [hd]
  show (d : ℝ) * (x i * x i) = (d : ℝ) * x i ^ 2
  ring

/-- The signless-Laplacian double sum `∑_{i,j} adjCount i j · x_i²` equals its
`x_j²` twin, by swapping the summation indices and using the symmetry
`adjCount i j = adjCount j i`. -/
theorem sum_adjCount_sq_swap (G : ConstraintGraph V S) (x : EuclideanSpace ℝ V) :
    (∑ i, ∑ j, (G.adjCount i j : ℝ) * x i ^ 2) =
      ∑ i, ∑ j, (G.adjCount i j : ℝ) * x j ^ 2 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [adjCount_symm]

/-- **The signless-Laplacian identity.**  For a `d`-regular graph,
`2·(⟪x, A x⟫ + d·‖x‖²) = ∑_{i,j} adjCount i j · (x_i + x_j)²`.  The RHS is a sum of
nonnegative terms (`adjCount ≥ 0`), establishing positive semidefiniteness of the
signless Laplacian `A + d·I`. -/
theorem two_quadForm_add_degree_eq {G : ConstraintGraph V S} {d : ℕ}
    (hreg : G.IsRegularWithLoops d) (x : EuclideanSpace ℝ V) :
    2 * (⟪x, Matrix.toEuclideanLin G.adjCountMatrix x⟫ + (d : ℝ) * ‖x‖ ^ 2) =
      ∑ i, ∑ j, (G.adjCount i j : ℝ) * (x i + x j) ^ 2 := by
  rw [quadForm_eq_double_sum, degree_normSq_eq_double_sum hreg]
  have hAij : ∀ i j : V, G.adjCountMatrix i j = (G.adjCount i j : ℝ) := fun i j => rfl
  simp_rw [hAij]
  -- Expand the RHS termwise: A_ij (x_i + x_j)² = A_ij x_i² + 2 A_ij x_i x_j + A_ij x_j².
  rw [show (∑ i, ∑ j, (G.adjCount i j : ℝ) * (x i + x j) ^ 2)
        = (∑ i, ∑ j, (G.adjCount i j : ℝ) * x i ^ 2)
          + 2 * (∑ i, ∑ j, (G.adjCount i j : ℝ) * x i * x j)
          + (∑ i, ∑ j, (G.adjCount i j : ℝ) * x j ^ 2) from ?_]
  · -- symmetrize the x_j² sum back to the x_i² sum
    rw [← sum_adjCount_sq_swap]
    ring
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- **Rayleigh lower bound.**  For a `d`-regular graph, the adjacency
quadratic form is bounded below by `-d·‖x‖²`: `⟪x, A x⟫ ≥ -d·‖x‖²` (equivalently,
the signless Laplacian `A + d·I` is positive semidefinite, so every eigenvalue of
`A` is `≥ -d`). -/
theorem quadForm_adjCountMatrix_ge_neg_degree {G : ConstraintGraph V S} {d : ℕ}
    (hreg : G.IsRegularWithLoops d) (x : EuclideanSpace ℝ V) :
    -((d : ℝ) * ‖x‖ ^ 2) ≤ ⟪x, Matrix.toEuclideanLin G.adjCountMatrix x⟫ := by
  have hsum : (0 : ℝ) ≤ ∑ i, ∑ j, (G.adjCount i j : ℝ) * (x i + x j) ^ 2 := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    positivity
  have hid := two_quadForm_add_degree_eq hreg x
  rw [← hid] at hsum
  linarith

/-! ## The Laplacian upper bound `⟪x, A x⟫ ≤ d·‖x‖²` for a `d`-regular graph

The counterpart of the signless-Laplacian lower bound: a `d`-regular graph's
adjacency eigenvalues are all `≤ d`, equivalently the
graph *Laplacian* `d·I − A` is positive semidefinite.  We prove the
quadratic-form version `⟪x, A x⟫ ≤ d·‖x‖²` via the Laplacian identity
`2·(d·‖x‖² − ⟪x,A x⟫) = ∑_{i,j} adjCount i j · (x_i − x_j)² ≥ 0`,
reusing `degree_normSq_eq_double_sum`, `quadForm_eq_double_sum` and
`sum_adjCount_sq_swap`. With the `+2c` self-loop shift this identifies `d + 2c` as the top
eigenvalue of the self-looped graph. -/

/-- **The Laplacian identity.**  For a `d`-regular graph,
`2·(d·‖x‖² − ⟪x, A x⟫) = ∑_{i,j} adjCount i j · (x_i − x_j)²`.  The RHS is a sum of
nonnegative terms (`adjCount ≥ 0`), establishing positive semidefiniteness of the
graph Laplacian `d·I − A`. -/
theorem two_degree_sub_quadForm_eq {G : ConstraintGraph V S} {d : ℕ}
    (hreg : G.IsRegularWithLoops d) (x : EuclideanSpace ℝ V) :
    2 * ((d : ℝ) * ‖x‖ ^ 2 - ⟪x, Matrix.toEuclideanLin G.adjCountMatrix x⟫) =
      ∑ i, ∑ j, (G.adjCount i j : ℝ) * (x i - x j) ^ 2 := by
  rw [quadForm_eq_double_sum, degree_normSq_eq_double_sum hreg]
  have hAij : ∀ i j : V, G.adjCountMatrix i j = (G.adjCount i j : ℝ) := fun i j => rfl
  simp_rw [hAij]
  -- Expand the RHS termwise: A_ij (x_i − x_j)² = A_ij x_i² − 2 A_ij x_i x_j + A_ij x_j².
  rw [show (∑ i, ∑ j, (G.adjCount i j : ℝ) * (x i - x j) ^ 2)
        = (∑ i, ∑ j, (G.adjCount i j : ℝ) * x i ^ 2)
          - 2 * (∑ i, ∑ j, (G.adjCount i j : ℝ) * x i * x j)
          + (∑ i, ∑ j, (G.adjCount i j : ℝ) * x j ^ 2) from ?_]
  · -- symmetrize the x_j² sum back to the x_i² sum
    rw [← sum_adjCount_sq_swap]
    ring
  · rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- **Rayleigh upper bound.**  For a `d`-regular graph, the
adjacency quadratic form is bounded above by `d·‖x‖²`: `⟪x, A x⟫ ≤ d·‖x‖²`
(equivalently, the graph Laplacian `d·I − A` is positive semidefinite, so every
eigenvalue of `A` is `≤ d`). -/
theorem quadForm_adjCountMatrix_le_degree {G : ConstraintGraph V S} {d : ℕ}
    (hreg : G.IsRegularWithLoops d) (x : EuclideanSpace ℝ V) :
    ⟪x, Matrix.toEuclideanLin G.adjCountMatrix x⟫ ≤ (d : ℝ) * ‖x‖ ^ 2 := by
  have hsum : (0 : ℝ) ≤ ∑ i, ∑ j, (G.adjCount i j : ℝ) * (x i - x j) ^ 2 := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    positivity
  have hid := two_degree_sub_quadForm_eq hreg x
  rw [← hid] at hsum
  linarith

/-! ## Eigenvalues of a regular graph lie in `[-d, d]`, and the self-looped spectrum is
nonnegative

The Rayleigh bound `⟪x, A x⟫ ≥ -d·‖x‖²`, applied at each unit
eigenvector `vᵢ`, gives the eigenvalue lower bound `eigenvalues i ≥ -d`.  After the
self-loop shift `A ↦ A + (2c)·I` with `2c ≥ d`, every eigenvalue becomes `≥ 0`, so
the second-largest eigenvalue *in absolute value* equals the second-largest
*signed* eigenvalue. The Cheeger upper bound on those nonnegative eigenvalues is not proved
here; `abs_eigenvalues_addSelfLoopsCount_le` takes it as a hypothesis. -/

/-- The adjacency quadratic form evaluated at the `i`-th (unit) eigenvector equals
the `i`-th eigenvalue: `⟪vᵢ, A vᵢ⟫ = eigenvalues i`. -/
theorem quadForm_at_eigenvector (G : ConstraintGraph V S) (i : V) :
    ⟪(G.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V),
        Matrix.toEuclideanLin G.adjCountMatrix
          (G.isHermitian_adjCountMatrix.eigenvectorBasis i)⟫ =
      G.eigenvalues i := by
  set hA := G.isHermitian_adjCountMatrix
  rw [ForMathlib.Spectral.toEuclideanLin_eigenvectorBasis G.adjCountMatrix hA i]
  rw [inner_smul_right]
  rw [orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i i]
  simp [eigenvalues]

/-- **Eigenvalue lower bound.**  For a `d`-regular graph every adjacency
eigenvalue is `≥ -d`: apply the Rayleigh lower bound at the `i`-th unit
eigenvector and use `⟪vᵢ, A vᵢ⟫ = eigenvalues i`, `‖vᵢ‖ = 1`. -/
theorem eigenvalues_ge_neg_degree {G : ConstraintGraph V S} {d : ℕ}
    (hreg : G.IsRegularWithLoops d) (i : V) :
    -(d : ℝ) ≤ G.eigenvalues i := by
  set hA := G.isHermitian_adjCountMatrix
  have hnorm : ‖(hA.eigenvectorBasis i : EuclideanSpace ℝ V)‖ = 1 :=
    hA.eigenvectorBasis.orthonormal.1 i
  have hbound := quadForm_adjCountMatrix_ge_neg_degree hreg
    (hA.eigenvectorBasis i : EuclideanSpace ℝ V)
  rw [quadForm_at_eigenvector] at hbound
  rw [hnorm] at hbound
  simpa using hbound

/-- **Eigenvalue upper bound.**  For a `d`-regular graph every adjacency
eigenvalue is `≤ d`: apply the Rayleigh upper bound at the `i`-th unit eigenvector and use
`⟪vᵢ, A vᵢ⟫ = eigenvalues i`, `‖vᵢ‖ = 1`. -/
theorem eigenvalues_le_degree {G : ConstraintGraph V S} {d : ℕ}
    (hreg : G.IsRegularWithLoops d) (i : V) :
    G.eigenvalues i ≤ (d : ℝ) := by
  set hA := G.isHermitian_adjCountMatrix
  have hnorm : ‖(hA.eigenvectorBasis i : EuclideanSpace ℝ V)‖ = 1 :=
    hA.eigenvectorBasis.orthonormal.1 i
  have hbound := quadForm_adjCountMatrix_le_degree hreg
    (hA.eigenvectorBasis i : EuclideanSpace ℝ V)
  rw [quadForm_at_eigenvector] at hbound
  rw [hnorm] at hbound
  simpa using hbound

/-- **The self-looped spectrum is bounded below.**  For a `d`-regular graph, every
eigenvalue of the self-looped graph `addSelfLoopsCount G c` is `≥ 2c - d`; in
particular, for `2c ≥ d` (e.g. `c = d`) the whole spectrum is `≥ 0`,
so the second-largest eigenvalue in absolute value coincides with the
second-largest signed eigenvalue.

The proof evaluates the quadratic form of `A(G) + 2c·I` at the unit eigenvector: the
Rayleigh lower bound for `G` gives `≥ -d`, and the shift adds exactly `2c`. -/
theorem eigenvalues_addSelfLoopsCount_ge {G : ConstraintGraph V S} {d : ℕ}
    (hreg : G.IsRegularWithLoops d) (c : ℕ) (i : V) :
    (2 * c : ℝ) - d ≤ (addSelfLoopsCount G c).eigenvalues i := by
  set hA := G.isHermitian_adjCountMatrix
  set hA' := (addSelfLoopsCount G c).isHermitian_adjCountMatrix
  -- ⟪v_i', A' v_i'⟫ = eigenvalues' i, and A' = A + (2c)·I so the form ≥ (-d + 2c)‖v‖².
  have hnorm : ‖(hA'.eigenvectorBasis i : EuclideanSpace ℝ V)‖ = 1 :=
    hA'.eigenvectorBasis.orthonormal.1 i
  have hval : ⟪(hA'.eigenvectorBasis i : EuclideanSpace ℝ V),
        Matrix.toEuclideanLin (addSelfLoopsCount G c).adjCountMatrix
          (hA'.eigenvectorBasis i)⟫ = (addSelfLoopsCount G c).eigenvalues i :=
    quadForm_at_eigenvector (addSelfLoopsCount G c) i
  -- rewrite the form via the matrix identity A' = A + (2c)·I
  set v : EuclideanSpace ℝ V := (hA'.eigenvectorBasis i : EuclideanSpace ℝ V) with hv
  have hform : ⟪v, Matrix.toEuclideanLin (addSelfLoopsCount G c).adjCountMatrix v⟫
      = ⟪v, Matrix.toEuclideanLin G.adjCountMatrix v⟫ + (2 * c : ℝ) * ‖v‖ ^ 2 := by
    rw [adjCountMatrix_addSelfLoopsCount]
    have := ForMathlib.Spectral.quadForm_add_smul_one G.adjCountMatrix ((2 * c : ℕ) : ℝ) v
    push_cast at this ⊢
    rw [this]
  have hlow : -((d : ℝ) * ‖v‖ ^ 2) ≤ ⟪v, Matrix.toEuclideanLin G.adjCountMatrix v⟫ :=
    quadForm_adjCountMatrix_ge_neg_degree hreg v
  rw [hval] at hform
  rw [hnorm] at hform hlow
  simp only [one_pow, mul_one] at hform hlow
  linarith

/-- **The self-looped spectrum is bounded above.**  For a `d`-regular graph, every
eigenvalue of the self-looped graph `addSelfLoopsCount G c` is `≤ d + 2c`. As in
`eigenvalues_addSelfLoopsCount_ge`, the shift `+2c·I` adds exactly `2c` to the quadratic
form, which is `≤ d·‖x‖²` by `quadForm_adjCountMatrix_le_degree`. -/
theorem eigenvalues_addSelfLoopsCount_le {G : ConstraintGraph V S} {d : ℕ}
    (hreg : G.IsRegularWithLoops d) (c : ℕ) (i : V) :
    (addSelfLoopsCount G c).eigenvalues i ≤ (d + 2 * c : ℝ) := by
  set hA' := (addSelfLoopsCount G c).isHermitian_adjCountMatrix
  have hnorm : ‖(hA'.eigenvectorBasis i : EuclideanSpace ℝ V)‖ = 1 :=
    hA'.eigenvectorBasis.orthonormal.1 i
  have hval : ⟪(hA'.eigenvectorBasis i : EuclideanSpace ℝ V),
        Matrix.toEuclideanLin (addSelfLoopsCount G c).adjCountMatrix
          (hA'.eigenvectorBasis i)⟫ = (addSelfLoopsCount G c).eigenvalues i :=
    quadForm_at_eigenvector (addSelfLoopsCount G c) i
  set v : EuclideanSpace ℝ V := (hA'.eigenvectorBasis i : EuclideanSpace ℝ V) with hv
  have hform : ⟪v, Matrix.toEuclideanLin (addSelfLoopsCount G c).adjCountMatrix v⟫
      = ⟪v, Matrix.toEuclideanLin G.adjCountMatrix v⟫ + (2 * c : ℝ) * ‖v‖ ^ 2 := by
    rw [adjCountMatrix_addSelfLoopsCount]
    have := ForMathlib.Spectral.quadForm_add_smul_one G.adjCountMatrix ((2 * c : ℕ) : ℝ) v
    push_cast at this ⊢
    rw [this]
  have hup : ⟪v, Matrix.toEuclideanLin G.adjCountMatrix v⟫ ≤ (d : ℝ) * ‖v‖ ^ 2 :=
    quadForm_adjCountMatrix_le_degree hreg v
  rw [hval] at hform
  rw [hnorm] at hform hup
  simp only [one_pow, mul_one] at hform hup
  linarith

/-- **Two-sided bound from a one-sided one.**  For the self-looped
graph `addSelfLoopsCount G c` with `G` `d`-regular and `2c ≥ d` (so the spectrum is
`≥ 0`), a signed upper bound `eigenvalues i ≤ lam` (`hub`) gives the absolute
bound `|eigenvalues i| ≤ lam` that `SpectralGapWitness.gap` requires. In the application
`hub` is the Cheeger bound `λ₂ ≤ cheegerLam`. -/
theorem abs_eigenvalues_addSelfLoopsCount_le {G : ConstraintGraph V S} {d : ℕ}
    (hreg : G.IsRegularWithLoops d) {c : ℕ} (hc : d ≤ 2 * c) {lam : ℝ}
    (i : V) (hub : (addSelfLoopsCount G c).eigenvalues i ≤ lam) :
    |(addSelfLoopsCount G c).eigenvalues i| ≤ lam := by
  have hge := eigenvalues_addSelfLoopsCount_ge hreg c i
  have hnn : (0 : ℝ) ≤ (addSelfLoopsCount G c).eigenvalues i := by
    have : (0 : ℝ) ≤ (2 * c : ℝ) - d := by
      have : (d : ℝ) ≤ (2 * c : ℝ) := by exact_mod_cast hc
      linarith
    linarith
  rw [abs_of_nonneg hnn]
  exact hub

/-! ## The top eigenvalue `d + 2c` is attained

Combining the all-ones eigenvector (`adjCountMatrix_mulVec_one_addSelfLoopsCount`)
with the general index lemma `ForMathlib.Spectral.exists_eigenvalue_eq_of_eigenvector`, we
locate the eigenvalue `d + 2c` at an index `i₀` of the sorted eigenbasis.
Together with the upper bound `eigenvalues_addSelfLoopsCount_le` (every eigenvalue is
`≤ d + 2c`), this makes `i₀` a top index, which is the `SpectralGapWitness.top_eigenvalue`
data. It does not show that the `i₀`-eigenvector is the all-ones vector, which needs
simplicity of the top eigenvalue. -/

/-- The all-ones indicator vector `𝟙_univ ∈ EuclideanSpace ℝ V` is nonzero when `V`
is nonempty: its value at any vertex is `1 ≠ 0`. -/
theorem indicatorVec_univ_ne_zero [Nonempty V] :
    indicatorVec (Finset.univ : Finset V) ≠ (0 : EuclideanSpace ℝ V) := by
  intro h
  have hi : indicatorVec (Finset.univ : Finset V) (Classical.arbitrary V) = 0 := by
    rw [h]; rfl
  rw [indicatorVec_apply] at hi
  simp at hi

/-- The Euclidean-linear action of `(addSelfLoopsCount G c).adjCountMatrix` on the
all-ones indicator vector is the scalar `(d + 2c)` times that vector:
`toEuclideanLin A' 𝟙_univ = (d + 2c) • 𝟙_univ`. This is
`adjCountMatrix_mulVec_one_addSelfLoopsCount` in the `EuclideanSpace` form used by
`exists_eigenvalue_eq_of_eigenvector`. -/
theorem toEuclideanLin_adjCountMatrix_indicatorVec_univ {G : ConstraintGraph V S}
    {d : ℕ} (hreg : G.IsRegularWithLoops d) (c : ℕ) :
    Matrix.toEuclideanLin (addSelfLoopsCount G c).adjCountMatrix
        (indicatorVec (Finset.univ : Finset V)) =
      ((d + 2 * c : ℕ) : ℝ) • indicatorVec (Finset.univ : Finset V) := by
  have hone : (WithLp.equiv 2 (V → ℝ)) (indicatorVec (Finset.univ : Finset V))
      = (fun _ : V => (1 : ℝ)) := by
    funext i; simp [indicatorVec]
  rw [← ForMathlib.Spectral.toEuclideanLin_apply']
  rw [hone, adjCountMatrix_mulVec_one_addSelfLoopsCount hreg c]
  apply (WithLp.equiv 2 (V → ℝ)).injective
  funext i
  simp only [WithLp.equiv_apply, WithLp.equiv_symm_apply]
  rw [show (((d + 2 * c : ℕ) : ℝ) • indicatorVec (Finset.univ : Finset V)) i
        = ((d + 2 * c : ℕ) : ℝ) * indicatorVec (Finset.univ : Finset V) i from rfl]
  rw [indicatorVec_apply]
  simp

/-- **The top eigenvalue is attained.**  For a `d`-regular graph `G` on a
nonempty vertex type, the self-looped graph `addSelfLoopsCount G c` has a sorted-eigenbasis
index `i₀` with `eigenvalues i₀ = d + 2c`, and every index satisfies
`eigenvalues i ≤ d + 2c`.

This gives the `SpectralGapWitness.top_eigenvalue` data for the self-looped graph. It does
not give `top_eigenvector`, which needs the `i₀`-eigenvector to be proportional to the
all-ones vector (simplicity of the top eigenvalue for connected graphs). -/
theorem exists_top_index_addSelfLoopsCount [Nonempty V] {G : ConstraintGraph V S} {d : ℕ}
    (hreg : G.IsRegularWithLoops d) (c : ℕ) :
    ∃ i₀ : V, (addSelfLoopsCount G c).eigenvalues i₀ = ((d + 2 * c : ℕ) : ℝ) ∧
      ∀ i : V, (addSelfLoopsCount G c).eigenvalues i ≤ ((d + 2 * c : ℕ) : ℝ) := by
  obtain ⟨i₀, hi₀⟩ :=
    ForMathlib.Spectral.exists_eigenvalue_eq_of_eigenvector
      (addSelfLoopsCount G c).adjCountMatrix (addSelfLoopsCount G c).isHermitian_adjCountMatrix
      ((d + 2 * c : ℕ) : ℝ) (indicatorVec (Finset.univ : Finset V))
      indicatorVec_univ_ne_zero
      (toEuclideanLin_adjCountMatrix_indicatorVec_univ hreg c)
  refine ⟨i₀, hi₀, fun i => ?_⟩
  have := eigenvalues_addSelfLoopsCount_le hreg c i
  push_cast at this ⊢
  linarith

/-! ## Self-loops keep the graph strongly connected

Adding self-loops only increases matrix entries (`A' = A + 2c·I ≥ A` entrywise),
so strong connectivity (irreducibility) is preserved.  We prove this via the algebraic
characterization `isIrreducible_iff_exists_pow_pos`: a positive power entry of `A`
is dominated by the corresponding power entry of `A'` (entrywise power
monotonicity of nonnegative matrices). -/

/-- **Entrywise power monotonicity for nonnegative matrices.**  If `0 ≤ A i j` and
`A i j ≤ B i j` for all `i, j`, then `(A^k) i j ≤ (B^k) i j` for all `k, i, j`. -/
theorem pow_apply_le_of_le {A B : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) (k : ℕ) :
    ∀ i j, (A ^ k) i j ≤ (B ^ k) i j := by
  induction k with
  | zero => intro i j; simp
  | succ m ih =>
    intro i j
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_le_sum
    intro l _
    have h1 : 0 ≤ (A ^ m) i l := Matrix.pow_apply_nonneg hA m i l
    have h2 : (A ^ m) i l ≤ (B ^ m) i l := ih i l
    have h3 : A l j ≤ B l j := hAB l j
    have h4 : 0 ≤ A l j := hA l j
    exact mul_le_mul h2 h3 h4 (le_trans h1 h2)

/-- Every entry of `(addSelfLoopsCount G c).adjCountMatrix` dominates the corresponding
entry of `G.adjCountMatrix`: the self-loop shift `+2c·I` only adds (nonnegative)
mass on the diagonal. -/
theorem adjCountMatrix_le_addSelfLoopsCount (G : ConstraintGraph V S) (c : ℕ) (i j : V) :
    G.adjCountMatrix i j ≤ (addSelfLoopsCount G c).adjCountMatrix i j := by
  rw [adjCountMatrix_addSelfLoopsCount]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h; simp
  · rw [ite_eq_right h]; simp

/-- **Irreducibility is preserved.**  If `G.adjCountMatrix` is irreducible
(strongly connected), then so is `(addSelfLoopsCount G c).adjCountMatrix`: every
positive power entry of `A(G)` stays positive in `A(G + c loops)` by entrywise power
monotonicity. -/
theorem isIrreducible_addSelfLoopsCount {G : ConstraintGraph V S} (c : ℕ)
    (hirr : G.adjCountMatrix.IsIrreducible) :
    (addSelfLoopsCount G c).adjCountMatrix.IsIrreducible := by
  have hnnG : ∀ i j, 0 ≤ G.adjCountMatrix i j := fun i j => Nat.cast_nonneg _
  have hnnG' : ∀ i j, 0 ≤ (addSelfLoopsCount G c).adjCountMatrix i j :=
    fun i j => Nat.cast_nonneg _
  have hle : ∀ i j, G.adjCountMatrix i j ≤ (addSelfLoopsCount G c).adjCountMatrix i j :=
    adjCountMatrix_le_addSelfLoopsCount G c
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnnG']
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnnG] at hirr
  intro i j
  obtain ⟨k, hk, hpos⟩ := hirr i j
  refine ⟨k, hk, ?_⟩
  exact lt_of_lt_of_le hpos (pow_apply_le_of_le hnnG hle k i j)
