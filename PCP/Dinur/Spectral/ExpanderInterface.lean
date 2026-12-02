import PCP.Dinur.ConstraintGraph
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Multiset.Filter

/-!
# Spectral and expander definitions for Dinur gap amplification

This module connects the combinatorial constraint-graph data model
(`PCP.Dinur.ConstraintGraph`) with the spectral / expander facts that Dinur's
gap-amplification proof (*The PCP theorem by gap amplification*, Section 2.1,
Lemma 1.6/1.7, Proposition 2.5) relies upon. It has two parts.

## Spectral quantities of a constraint graph

Definitions computed directly from a `ConstraintGraph`:

* `underlyingMultiset`: the multiset of endpoint pairs of the labelled edges
  (forgetting the constraint relations);
* `adjCount i j`: the integer adjacency count between `i` and `j` (summing both
  orientations, see the self-loop convention below);
* `adjCountMatrix`: the real symmetric adjacency matrix, which is Hermitian over
  `ℝ` (`ℝ` has a trivial star), so its `eigenvalues` are available;
* `lambda2`: the second-largest eigenvalue in absolute value (`λ(G)` in Dinur Section 2.1),
  defined as the maximum of `|eigenvalue|` over all indices except one maximizer of the
  signed eigenvalue;
* `edgeCountBetween X Y`: the number of underlying edges with first endpoint in
  `X` and second endpoint in `Y` (the *directed* count `e(X,Y)`; the adjacency
  bilinear form of Lemma 2.2 is the symmetrized `e(X,Y) + e(Y,X)`).

## Spectral properties as propositions and structures

Regularity, the expander mixing lemma, the random-walk decay of Proposition 2.5, a bundled
expander, and an expander family. These are the hypotheses used by the preprocessing step
(`prep`, Lemma 1.7); the mixing lemma is proved in `PCP.Dinur.Spectral.MixingLemma` and the
expander family is constructed in `Expanders.ZigZag.Dinur.Spectral`.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

open scoped BigOperators

variable {V S : Type*}

/-! ## Spectral quantities of a constraint graph -/

/-- The underlying multigraph of `G`: the multiset of ordered endpoint pairs of
the labelled edges, forgetting the constraint relations.  Parallel edges and
self-loops are retained with their multiplicities. -/
def underlyingMultiset (G : ConstraintGraph V S) : Multiset (V × V) :=
  G.edges.map (fun e => (e.fst, e.snd))

variable [DecidableEq V]

/-- The (integer) adjacency count between vertices `i` and `j`: the number of
underlying edges oriented `i → j` plus the number oriented `j → i`.

**Self-loop convention.**  A self-loop at `i` (an edge with `fst = snd = i`)
contributes its `(i,i)` multiplicity to *both* `Multiset.count (i,i)` terms, so
`adjCount i i` double-counts each self-loop.  This matches the standard
adjacency-matrix convention where a self-loop adds `2` to the diagonal degree,
which is the degree convention of Dinur's self-loops on every vertex (Lemma 1.7). -/
def adjCount (G : ConstraintGraph V S) (i j : V) : ℕ :=
  Multiset.count (i, j) (underlyingMultiset G) +
    Multiset.count (j, i) (underlyingMultiset G)

/-- The adjacency count is symmetric in its two vertices. -/
theorem adjCount_symm (G : ConstraintGraph V S) (i j : V) :
    G.adjCount i j = G.adjCount j i := by
  unfold adjCount
  exact Nat.add_comm _ _

/-- The real adjacency matrix `A` with `A i j = adjCount i j`. -/
noncomputable def adjCountMatrix (G : ConstraintGraph V S) : Matrix V V ℝ :=
  Matrix.of fun i j => (G.adjCount i j : ℝ)

/-- The adjacency matrix is symmetric. -/
theorem isSymm_adjCountMatrix (G : ConstraintGraph V S) :
    (G.adjCountMatrix).IsSymm := by
  ext i j
  simp only [adjCountMatrix, Matrix.of_apply, Matrix.transpose_apply]
  exact_mod_cast (G.adjCount_symm j i)

/-- The adjacency matrix is Hermitian.  Over `ℝ` (which has a trivial star) the
conjugate transpose is the transpose, so Hermitian reduces to symmetric. -/
theorem isHermitian_adjCountMatrix (G : ConstraintGraph V S) :
    (G.adjCountMatrix).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact G.isSymm_adjCountMatrix

variable [Fintype V]

/-- The eigenvalues of `G`'s adjacency matrix, indexed by the vertex type `V`
(via `Matrix.IsHermitian.eigenvalues`).  These are the real eigenvalues of the
symmetric adjacency matrix; `λ₀ = d` is the top one for a `d`-regular graph
(Dinur Section 2.1, Theorem 2.3). -/
noncomputable def eigenvalues (G : ConstraintGraph V S) : V → ℝ :=
  (G.isHermitian_adjCountMatrix).eigenvalues

/-- `λ(G)`, the **second-largest eigenvalue of the adjacency matrix in absolute
value** (Dinur Section 2.1, Definition following Lemma 2.2).

We take the maximum of `|eigenvalue i|` over all indices `i` *except* one
maximiser `i₀` of the (signed) eigenvalue — i.e. excluding the top (Perron)
eigenvalue, which for a `d`-regular graph is `d` with the all-ones eigenvector.
This is the second eigenvalue used in the expander condition `λ(G) < d`. (The
spectral radius would include the Perron value `d`, making `λ(G) < d` unsatisfiable.)

When `V` has at most one vertex this is `0`. -/
noncomputable def lambda2 (G : ConstraintGraph V S) : ℝ :=
  if h : (Finset.univ : Finset V).Nonempty then
    if h2 : (Finset.univ.erase
        (((Finset.univ : Finset V).exists_max_image G.eigenvalues h).choose)).Nonempty then
      (Finset.univ.erase
          (((Finset.univ : Finset V).exists_max_image G.eigenvalues h).choose)).sup'
        h2 (fun i => |G.eigenvalues i|)
    else 0
  else 0

/-- `lambda2` is nonnegative (it is a supremum of absolute values, or `0`). -/
theorem lambda2_nonneg (G : ConstraintGraph V S) : 0 ≤ G.lambda2 := by
  rw [lambda2]
  split_ifs with h h2
  · obtain ⟨i, hi⟩ := h2
    exact le_trans (abs_nonneg (G.eigenvalues i))
      (Finset.le_sup' (fun i => |G.eigenvalues i|) hi)
  · exact le_refl 0
  · exact le_refl 0

/-- The number of underlying edges with first endpoint in `X` and second endpoint
in `Y` (counted with multiplicity).  This is the directed edge count `e(X, Y)`
used in the expander mixing lemma. -/
def edgeCountBetween (G : ConstraintGraph V S) (X Y : Finset V) : ℕ :=
  Multiset.card
    ((underlyingMultiset G).filter (fun p => p.1 ∈ X ∧ p.2 ∈ Y))

/-! ## Spectral properties as propositions and structures -/

/-- `IsRegularWithLoops G d`: every vertex has adjacency degree exactly `d`,
where the degree is `∑ j, adjCount i j` (with the self-loop double-count
convention of `adjCount`).  This is Dinur's "`d`-regular with self-loops"
hypothesis (Lemma 1.6, Lemma 1.7). -/
def IsRegularWithLoops (G : ConstraintGraph V S) (d : ℕ) : Prop :=
  ∀ i : V, (∑ j : V, G.adjCount i j) = d

/-- **Expander mixing lemma**, as a `Prop`.

For a `d`-regular graph with second eigenvalue `≤ lam`, the **adjacency edge
count** between any two subsets is close to its "random-graph" expectation
`d · |X| · |Y| / |V|`, with error at most `lam · √(|X|·|Y|)`
(Dinur Section 2.1, Lemma 2.2; cf. `PCP.DinurHarsha.DegreeReduction`).

**Normalization (as in Dinur Lemma 2.2).** Dinur's mixing lemma is stated
in terms of the *adjacency bilinear form* `⟨𝟙_X, A 𝟙_Y⟩`, where `A = adjCountMatrix G` is
the symmetric adjacency matrix whose `(i,j)` entry sums both orientations of every
underlying edge (`adjCount i j = count (i,j) + count (j,i)`).  In terms of the directed edge
count `edgeCountBetween`, this adjacency form is the **symmetrized count**
`e(X,Y) + e(Y,X)` (see `MixingLemma.edgeCount_eq_bilinForm`). Using the
symmetrized count makes the statement the adjacency bilinear-form bound of Lemma 2.2, with
the degree `d` the `adjCount` row sum and no extra factor of two.

It is proved from the spectral-gap hypotheses in
`MixingLemma.expanderMixing_of_spectralGap`. -/
structure ExpanderMixing (G : ConstraintGraph V S) (d : ℕ) (lam : ℝ) : Prop where
  /-- The mixing-lemma discrepancy bound on the symmetrized (adjacency) edge
  count `e(X,Y) + e(Y,X) = ⟨𝟙_X, A 𝟙_Y⟩`. -/
  mixing :
    ∀ X Y : Finset V,
      |((G.edgeCountBetween X Y : ℝ) + (G.edgeCountBetween Y X : ℝ)) -
          (d : ℝ) * X.card * Y.card / (Fintype.card V)| ≤
        lam * Real.sqrt (X.card * Y.card)

/-- **Random-walk decay** (Dinur Proposition 2.5), numeric form.

For a `d`-regular graph with `λ(G) = lam` and a set `F` of edges (without
self-loops), the probability that a random walk started from the
edge-endpoint distribution of `F` takes its `(i+1)`-st step in `F` is bounded
by `|F|/|E| + (|lam|/d)^i`.

The structure does not model the probabilistic objects (the walk distribution `K`, the
"step in `F`" event): for abstract step probabilities `p : ℕ → ℝ` it asserts only
`p i ≤ Fcard / Ecard + (|lam|/d)^i` for every `i`. The probabilistic statement is
developed in `PCP.Dinur.Spectral.RandomWalkDecay`. -/
structure RandomWalkDecay (G : ConstraintGraph V S) (d : ℕ) (lam : ℝ)
    (Fcard Ecard : ℕ) (p : ℕ → ℝ) : Prop where
  /-- The step-in-`F` probability decays geometrically toward `|F|/|E|`
  (Proposition 2.5). -/
  decay :
    ∀ i : ℕ,
      p i ≤ (Fcard : ℝ) / (Ecard : ℝ) + (|lam| / d) ^ i

/-- A bundled `[N, d, lam]`-expander constraint graph: a constraint graph that is
`d`-regular with self-loops, has second eigenvalue at most `lam`, and satisfies the expander
mixing lemma at `(d, lam)`.

Modelled on `PCP.DinurHarsha.Expander`: the spectral facts are fields
(`regular`, `mixing`, `lambda2_le`). This is the object
Dinur's preprocessing (Corollary 2.4 / Lemma 1.7) uses. -/
structure Expander (V S : Type*) [DecidableEq V] [Fintype V]
    (d : ℕ) (lam : ℝ) where
  /-- The underlying constraint graph. -/
  graph : ConstraintGraph V S
  /-- `graph` is `d`-regular with self-loops. -/
  regular : graph.IsRegularWithLoops d
  /-- `graph`'s second eigenvalue is at most `lam`. -/
  lambda2_le : graph.lambda2 ≤ lam
  /-- `graph` satisfies the expander mixing lemma at `(d, lam)`. -/
  mixing : ExpanderMixing graph d lam

/-- An **expander family** (Dinur Corollary 2.4: a family of constant-degree expanders, one
per vertex count; polynomial-time constructibility is not recorded).

For each vertex count `n` it provides a vertex type `vertexType n` of cardinality
`n` and, for `n ≥ 2`, a `degree`-regular expander on it with second eigenvalue at most
`lam`. The degree and eigenvalue bound are uniform constants across the family
(`0 < lam < degree`). -/
structure ExpanderFamily (S : Type*) where
  /-- The (constant) degree of every expander in the family. -/
  degree : ℕ
  /-- The (constant) second-eigenvalue bound of every expander in the family. -/
  lam : ℝ
  /-- The vertex type used at vertex count `n`. -/
  vertexType : ℕ → Type*
  /-- Each vertex type is finite. -/
  vertexFintype : ∀ n, Fintype (vertexType n)
  /-- Decidable equality on each vertex type. -/
  vertexDecEq : ∀ n, DecidableEq (vertexType n)
  /-- Each vertex type has exactly `n` vertices. -/
  card_vertexType : ∀ n, @Fintype.card (vertexType n) (vertexFintype n) = n
  /-- The expander on `n` vertices, for `n ≥ 2`.  (Edge/spectral expansion is
  vacuous for `n ≤ 1`: a graph on `≤ 1` vertex has no admissible cut, so
  `edgeExpansion = 0` and no uniform positive bound can hold there.  The
  preprocessing only ever applies expanders to non-trivial instances.) -/
  expander :
    ∀ n, 2 ≤ n → @Expander (vertexType n) S (vertexDecEq n) (vertexFintype n) degree lam
  /-- The degree is positive. -/
  degree_pos : 0 < degree
  /-- The second eigenvalue is strictly below the degree (`λ < d`, Lemma 1.7). -/
  lam_lt_degree : lam < (degree : ℝ)
  /-- The second-eigenvalue bound is positive. -/
  lam_pos : 0 < lam

end ConstraintGraph
end
end PCP.Dinur
