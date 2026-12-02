import PCP.Dinur.Spectral.MixingLemma
import PCP.Dinur.Spectral.PerronPositivity
import PCP.Dinur.Amplification.WalkSpectralBridge
import PCP.Dinur.Spectral.ExpanderConstruction
import PCP.MRTwoQuery.LDRC
import Expanders.ZigZag.Dinur.Spectral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import PCP.MRTwoQuery.CeilingLog

/-!
# Bipartite expanders (Moshkovitz–Raz, Lemma 5.3 / Appendix A)

This module formalizes the explicit-expander input of Moshkovitz–Raz, *Two Query PCP with
Sub-Constant Error*.  The relevant statements of the paper are:

* **Lemma 5.2 / Corollary 20 (Appendix A)**: there is a constant `α < 1` and a
  function `T : ℕ → ℕ⁺` with `T(Δ) = Θ(Δ)` such that for every `n, Δ` one can
  construct (in time polynomial in `n` and `Δ`) a `T(Δ)`-regular graph on `n`
  vertices whose adjacency matrix has second largest eigenvalue (in absolute
  value) `λ ≤ T(Δ)^α`.  The proof powers up the constant-degree, constant-`λ`
  expander of Lemma A.1.
* **Lemma 5.3 (Bipartite expanders)**: taking double covers of the graphs of
  Lemma 5.2 yields, for the same `α` and `T`, a `T(Δ)`-regular bipartite
  (multi-)graph `G = (V₁, V₂, E)` with `|V₁| = |V₂| = n` satisfying the
  **set-vs-set mixing bound** used by the Section-13 right-degree reduction:
  for every `X ⊆ V₁`, `Y ⊆ V₂`,
  `|‖E(X,Y)‖/(T(Δ)·|V₁|) − (|X|/|V₁|)·(|Y|/|V₂|)| ≤ T(Δ)^{-(1−α)} · √((|X|/|V₁|)·(|Y|/|V₂|))`.

  The right-degree reduction of Section 13 additionally fixes the regime `1/2 ≤ α < 1`.

## Main definitions and results

1. The statement of Lemma 5.3: the structure `BipartiteExpander`
   carrying the displayed mixing inequality, and `BipartiteExpanderFamily`
   bundling the constant `α`, the degree schedule `T`, the `Θ(Δ)` growth, and an
   expander for every `n` and `Δ`.  The finite double-cover / graph-powering construction is
   formalized here (`weightedBipartiteGraph`, `adjacencyWalkCount`,
   `poweredBipartiteGraph`) together with the powered matrix-mixing theorem from
   a spectral-gap witness, the block-power `Θ(Δ)` degree schedule, and the
   signed-witness construction from the Reingold–Vadhan–Wigderson (RVW) zig-zag
   bounds used by Dinur; `lemma53_bipartiteExpanders` proves Lemma 5.3.

2. `rightDegreeReductionProfile : PCP.MRTwoQuery.RightDegreeReductionProfile` (from
   `PCP.MRTwoQuery.LDRC`), which records only the asymptotic data `α < 1` and
   `T(Δ) = Θ(Δ)` that the right-degree reduction uses, with `α = 1/2` (the paper's
   `1/2 ≤ α < 1` regime) and `T(Δ) = Δ + 1` (a `Θ(Δ)` schedule with `1·Δ ≤ Δ+1 ≤ 2·Δ` for
   `Δ ≥ 1`).  The accompanying `nonempty_rightDegreeReductionProfile` is the statement of
   `PCP.MRTwoQuery.lemma85_rightDegreeReduction_profile`.

## Results used from other components

* `PCP.Dinur.ConstraintGraph.ExpanderMixing` and
  `PCP.Dinur.ConstraintGraph.expanderMixing_of_spectralGap`
  (in `PCP.Dinur.Spectral.MixingLemma`): the `|⟨𝟙_X, A 𝟙_Y⟩|` discrepancy
  bound (Lemma 5.1 / Dinur Lemma 2.2), the spectral form of the mixing property.
* `PCP.Dinur.ConstraintGraph.edgeCountBetween` / `IsRegularWithLoops`
  (in `PCP.Dinur.Spectral.ExpanderInterface`): the directed edge count
  `e(X,Y)` and regularity predicate.
* The RVW affine-plane / zig-zag spectral bounds in `Expanders.ZigZag.Dinur.Spectral`,
  which give the signed spectral-gap witnesses used by the Appendix-A
  graph-powering amplification.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

open scoped BigOperators RealInnerProductSpace
open PCP.Dinur PCP.Dinur.ConstraintGraph
open Matrix

/-!
## (A) Statement of Lemma 5.3 (bipartite expanders)

We encode a single bipartite expander `G = (V₁, V₂, E)` from Lemma 5.3 as a
`ConstraintGraph` on the disjoint union `V₁ ⊕ V₂` (the standard encoding of a
bipartite graph as a graph), together with regularity and the displayed
discrepancy bound restricted to the two sides.  Recording the bipartition through
`Sum` keeps the side cardinalities `|V₁| = |V₂| = n` explicit while letting us
reuse the `ConstraintGraph` edge-count and mixing API verbatim.
-/

/-- The set-vs-set mixing bound of Lemma 5.3, for a bipartite
(multi-)graph on `n + n` vertices encoded as a `ConstraintGraph` over `Fin n ⊕
Fin n`.  For every left set `X` and right set `Y` (mapped into the two summands)
the normalized edge density `e(X,Y) / (degree · n)` deviates from the product of
densities `(|X|/n)·(|Y|/n)` by at most `degree^{-(1−α)} · √((|X|/n)·(|Y|/n))`. -/
def BipartiteMixingBound (n : ℕ) (degree : ℕ) (alpha : ℝ)
    (G : ConstraintGraph (Fin n ⊕ Fin n) Unit) : Prop :=
  ∀ X Y : Finset (Fin n),
    |((edgeCountBetween G (X.map ⟨Sum.inl, Sum.inl_injective⟩)
          (Y.map ⟨Sum.inr, Sum.inr_injective⟩) : ℝ) / ((degree : ℝ) * (n : ℝ))) -
        ((X.card : ℝ) / (n : ℝ)) * ((Y.card : ℝ) / (n : ℝ))| ≤
      Real.rpow (degree : ℝ) (-(1 - alpha)) *
        Real.sqrt (((X.card : ℝ) / (n : ℝ)) * ((Y.card : ℝ) / (n : ℝ)))

/-- A single `T(Δ)`-regular bipartite expander on `n + n` vertices from Lemma 5.3,
encoded as a `ConstraintGraph` over `Fin n ⊕ Fin n`. -/
structure BipartiteExpander (n : ℕ) (degree : ℕ) (alpha : ℝ) where
  /-- The underlying (multi-)graph, with the bipartition encoded as `Fin n ⊕ Fin n`. -/
  graph : ConstraintGraph (Fin n ⊕ Fin n) Unit
  /-- The oriented left-to-right multiplicity matrix.  Section 13's right-degree
  reduction uses this matrix as the cloud wiring: for each original
  incoming-edge index `j` and copy index `i`, there are exactly
  `leftRightMultiplicity j i` reduced edges. -/
  leftRightMultiplicity : Fin n → Fin n → ℕ
  /-- Every left index has exactly `degree` outgoing multiplicity. -/
  leftMultiplicity_sum :
    ∀ i : Fin n, ∑ j : Fin n, leftRightMultiplicity i j = degree
  /-- Every right index has exactly `degree` incoming multiplicity. -/
  rightMultiplicity_sum :
    ∀ j : Fin n, ∑ i : Fin n, leftRightMultiplicity i j = degree
  /-- The displayed `ConstraintGraph` edge count agrees with the oriented
  multiplicity matrix on left/right cuts. -/
  edgeCount_eq :
    ∀ X Y : Finset (Fin n),
      edgeCountBetween graph (X.map ⟨Sum.inl, Sum.inl_injective⟩)
          (Y.map ⟨Sum.inr, Sum.inr_injective⟩) =
        ∑ i ∈ X, ∑ j ∈ Y, leftRightMultiplicity i j
  /-- `T(Δ)`-regularity of the bipartite (multi-)graph. -/
  regular : graph.IsRegularWithLoops degree
  /-- The displayed Lemma 5.3 set-vs-set mixing bound. -/
  mixing : BipartiteMixingBound n degree alpha graph

/-! ### Weighted bipartite graphs

The Appendix-A graph-powering construction naturally produces a nonnegative
integer matrix `w i j`: the number of powered walks from left vertex `i` to right
vertex `j`.  The helpers below turn such a matrix into a
`ConstraintGraph (Fin n ⊕ Fin n) Unit` as used by Lemma 5.3 and prove that row/column
sums plus the matrix discrepancy inequality are exactly the `BipartiteExpander`
fields. -/

/-- Embed a subset of the left side `[n]` into the double-cover carrier. -/
def bipartiteLeftSet {n : ℕ} (X : Finset (Fin n)) : Finset (Fin n ⊕ Fin n) :=
  X.map ⟨Sum.inl, Sum.inl_injective⟩

/-- Embed a subset of the right side `[n]` into the double-cover carrier. -/
def bipartiteRightSet {n : ℕ} (Y : Finset (Fin n)) : Finset (Fin n ⊕ Fin n) :=
  Y.map ⟨Sum.inr, Sum.inr_injective⟩

@[simp]
theorem mem_bipartiteLeftSet {n : ℕ} (X : Finset (Fin n)) (i : Fin n) :
    Sum.inl i ∈ bipartiteLeftSet X ↔ i ∈ X := by
  simp [bipartiteLeftSet]

@[simp]
theorem mem_bipartiteRightSet {n : ℕ} (Y : Finset (Fin n)) (j : Fin n) :
    Sum.inr j ∈ bipartiteRightSet Y ↔ j ∈ Y := by
  simp [bipartiteRightSet]

/-- The bipartite multigraph whose left-right edge multiplicity from `i` to `j`
is `w i j`.  Edges are oriented left-to-right; `adjCount` symmetrizes them, so a
left-right edge contributes one to the degree on each side. -/
noncomputable def weightedBipartiteGraph {n : ℕ} (w : Fin n → Fin n → ℕ) :
    ConstraintGraph (Fin n ⊕ Fin n) Unit where
  edges := (Finset.univ : Finset (Fin n)).val.bind fun i =>
    (Finset.univ : Finset (Fin n)).val.bind fun j =>
      Multiset.replicate (w i j)
        { fst := Sum.inl i
          snd := Sum.inr j
          rel := (Finset.univ : Finset (Unit × Unit)) }

theorem weightedBipartiteGraph_count_left_right {n : ℕ}
    (w : Fin n → Fin n → ℕ) (i j : Fin n) :
    Multiset.count (Sum.inl i, Sum.inr j)
      (underlyingMultiset (weightedBipartiteGraph w)) = w i j := by
  classical
  unfold weightedBipartiteGraph underlyingMultiset
  rw [Multiset.map_bind, Multiset.count_bind]
  simp only [Multiset.map_bind, Multiset.count_bind, Multiset.map_replicate,
    Multiset.count_replicate]
  rw [← Finset.sum_eq_multiset_sum (s := (Finset.univ : Finset (Fin n)))
    (f := fun x =>
      (Multiset.map
        (fun y => if (Sum.inl x, Sum.inr y) = (Sum.inl i, Sum.inr j) then w x y else 0)
        (Finset.univ.val)).sum)]
  simp_rw [← Finset.sum_eq_multiset_sum (s := (Finset.univ : Finset (Fin n)))]
  simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro y _ hy
      simp [hy]
    · intro h
      exact False.elim (h (Finset.mem_univ j))
  · intro x _ hx
    simp [hx]
  · intro h
    exact False.elim (h (Finset.mem_univ i))

theorem weightedBipartiteGraph_count_right_left {n : ℕ}
    (w : Fin n → Fin n → ℕ) (i j : Fin n) :
    Multiset.count (Sum.inr j, Sum.inl i)
      (underlyingMultiset (weightedBipartiteGraph w)) = 0 := by
  classical
  unfold weightedBipartiteGraph underlyingMultiset
  rw [Multiset.map_bind, Multiset.count_bind]
  simp only [Multiset.map_bind, Multiset.count_bind, Multiset.map_replicate,
    Multiset.count_replicate]
  rw [← Finset.sum_eq_multiset_sum (s := (Finset.univ : Finset (Fin n)))
    (f := fun x =>
      (Multiset.map
        (fun y => if (Sum.inl x, Sum.inr y) = (Sum.inr j, Sum.inl i) then w x y else 0)
        (Finset.univ.val)).sum)]
  simp_rw [← Finset.sum_eq_multiset_sum (s := (Finset.univ : Finset (Fin n)))]
  simp

theorem weightedBipartiteGraph_count_left_left {n : ℕ}
    (w : Fin n → Fin n → ℕ) (i j : Fin n) :
    Multiset.count (Sum.inl i, Sum.inl j)
      (underlyingMultiset (weightedBipartiteGraph w)) = 0 := by
  classical
  unfold weightedBipartiteGraph underlyingMultiset
  rw [Multiset.map_bind, Multiset.count_bind]
  simp only [Multiset.map_bind, Multiset.count_bind, Multiset.map_replicate,
    Multiset.count_replicate]
  rw [← Finset.sum_eq_multiset_sum (s := (Finset.univ : Finset (Fin n)))
    (f := fun x =>
      (Multiset.map
        (fun y => if (Sum.inl x, Sum.inr y) = (Sum.inl i, Sum.inl j) then w x y else 0)
        (Finset.univ.val)).sum)]
  simp_rw [← Finset.sum_eq_multiset_sum (s := (Finset.univ : Finset (Fin n)))]
  simp

theorem weightedBipartiteGraph_count_right_right {n : ℕ}
    (w : Fin n → Fin n → ℕ) (i j : Fin n) :
    Multiset.count (Sum.inr i, Sum.inr j)
      (underlyingMultiset (weightedBipartiteGraph w)) = 0 := by
  classical
  unfold weightedBipartiteGraph underlyingMultiset
  rw [Multiset.map_bind, Multiset.count_bind]
  simp only [Multiset.map_bind, Multiset.count_bind, Multiset.map_replicate,
    Multiset.count_replicate]
  rw [← Finset.sum_eq_multiset_sum (s := (Finset.univ : Finset (Fin n)))
    (f := fun x =>
      (Multiset.map
        (fun y => if (Sum.inl x, Sum.inr y) = (Sum.inr i, Sum.inr j) then w x y else 0)
        (Finset.univ.val)).sum)]
  simp_rw [← Finset.sum_eq_multiset_sum (s := (Finset.univ : Finset (Fin n)))]
  simp

@[simp]
theorem weightedBipartiteGraph_adj_left_right {n : ℕ}
    (w : Fin n → Fin n → ℕ) (i j : Fin n) :
    (weightedBipartiteGraph w).adjCount (Sum.inl i) (Sum.inr j) = w i j := by
  unfold adjCount
  rw [weightedBipartiteGraph_count_left_right, weightedBipartiteGraph_count_right_left,
    add_zero]

@[simp]
theorem weightedBipartiteGraph_adj_left_left {n : ℕ}
    (w : Fin n → Fin n → ℕ) (i j : Fin n) :
    (weightedBipartiteGraph w).adjCount (Sum.inl i) (Sum.inl j) = 0 := by
  unfold adjCount
  rw [weightedBipartiteGraph_count_left_left, weightedBipartiteGraph_count_left_left,
    zero_add]

@[simp]
theorem weightedBipartiteGraph_adj_right_right {n : ℕ}
    (w : Fin n → Fin n → ℕ) (i j : Fin n) :
    (weightedBipartiteGraph w).adjCount (Sum.inr i) (Sum.inr j) = 0 := by
  unfold adjCount
  rw [weightedBipartiteGraph_count_right_right, weightedBipartiteGraph_count_right_right,
    zero_add]

/-- The directed left-to-right edge count of a weighted bipartite graph is the
sum of the selected matrix entries. -/
theorem weightedBipartiteGraph_edgeCount_real {n : ℕ}
    (w : Fin n → Fin n → ℕ) (X Y : Finset (Fin n)) :
    ((weightedBipartiteGraph w).edgeCountBetween (bipartiteLeftSet X) (bipartiteRightSet Y) :
      ℝ) =
      ∑ i ∈ X, ∑ j ∈ Y, (w i j : ℝ) := by
  classical
  rw [edgeCountBetween_eq_double_sum]
  simp [bipartiteLeftSet, bipartiteRightSet, weightedBipartiteGraph_count_left_right]

/-- The directed left-to-right edge count of a weighted bipartite graph, as a
natural-number identity. -/
theorem weightedBipartiteGraph_edgeCount_nat {n : ℕ}
    (w : Fin n → Fin n → ℕ) (X Y : Finset (Fin n)) :
    (weightedBipartiteGraph w).edgeCountBetween (bipartiteLeftSet X)
        (bipartiteRightSet Y) =
      ∑ i ∈ X, ∑ j ∈ Y, w i j := by
  exact_mod_cast weightedBipartiteGraph_edgeCount_real w X Y

theorem weightedBipartiteGraph_regular {n degree : ℕ}
    (w : Fin n → Fin n → ℕ)
    (hrow : ∀ i, ∑ j : Fin n, w i j = degree)
    (hcol : ∀ j, ∑ i : Fin n, w i j = degree) :
    (weightedBipartiteGraph w).IsRegularWithLoops degree := by
  intro v
  cases v with
  | inl i =>
      rw [← hrow i]
      simp
  | inr j =>
      rw [← hcol j]
      simp [adjCount_symm]

/-- Package a weighted left-right matrix as a `BipartiteExpander` once its
row/column sums and the normalized matrix-discrepancy bound are known. -/
noncomputable def BipartiteExpander.ofWeightMatrix {n degree : ℕ} {alpha : ℝ}
    (w : Fin n → Fin n → ℕ)
    (hrow : ∀ i, ∑ j : Fin n, w i j = degree)
    (hcol : ∀ j, ∑ i : Fin n, w i j = degree)
    (hmix : ∀ X Y : Finset (Fin n),
      |((∑ i ∈ X, ∑ j ∈ Y, (w i j : ℝ)) / ((degree : ℝ) * (n : ℝ))) -
          ((X.card : ℝ) / (n : ℝ)) * ((Y.card : ℝ) / (n : ℝ))| ≤
        Real.rpow (degree : ℝ) (-(1 - alpha)) *
          Real.sqrt (((X.card : ℝ) / (n : ℝ)) * ((Y.card : ℝ) / (n : ℝ)))) :
    BipartiteExpander n degree alpha where
  graph := weightedBipartiteGraph w
  leftRightMultiplicity := w
  leftMultiplicity_sum := hrow
  rightMultiplicity_sum := hcol
  edgeCount_eq := by
    intro X Y
    exact weightedBipartiteGraph_edgeCount_nat w X Y
  regular := weightedBipartiteGraph_regular w hrow hcol
  mixing := by
    intro X Y
    change |(((weightedBipartiteGraph w).edgeCountBetween
            (bipartiteLeftSet X) (bipartiteRightSet Y) : ℝ) / ((degree : ℝ) * (n : ℝ))) -
        ((X.card : ℝ) / (n : ℝ)) * ((Y.card : ℝ) / (n : ℝ))| ≤
      Real.rpow (degree : ℝ) (-(1 - alpha)) *
        Real.sqrt (((X.card : ℝ) / (n : ℝ)) * ((Y.card : ℝ) / (n : ℝ)))
    rw [weightedBipartiteGraph_edgeCount_real]
    exact hmix X Y

/-! ### Adjacency-matrix powering

For an ordinary `d`-regular `ConstraintGraph`, the `k`-step powered double cover
uses the natural-number matrix `A^k`: entry `(i,j)` is the number of length-`k`
walks from `i` to `j` in the symmetrized adjacency multigraph (`adjCount`).  The
two lemmas below are the finite regularity half of Appendix A: every row and
column of `A^k` sums to `d^k`.  The spectral half, the estimate
`|A^k(X,Y)/(d^k n) - μ(X)μ(Y)| ≤ (λ/d)^k √(μ(X)μ(Y))`, is proved in the next section. -/

/-- The number of length-`k` walks from `i` to `j` in the adjacency multigraph of
`G`, computed from the symmetrized `adjCount` matrix. -/
noncomputable def adjacencyWalkCount {V S : Type*} [Fintype V] [DecidableEq V]
    (G : ConstraintGraph V S) : ℕ → V → V → ℕ
  | 0, i, j => if i = j then 1 else 0
  | k + 1, i, j => ∑ m : V, G.adjCount i m * adjacencyWalkCount G k m j

theorem adjCount_col_sum {V S : Type*} [Fintype V] [DecidableEq V]
    (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegularWithLoops d) (m : V) :
    ∑ i : V, G.adjCount i m = d := by
  calc
    ∑ i : V, G.adjCount i m = ∑ i : V, G.adjCount m i := by
      refine Finset.sum_congr rfl ?_
      intro i _
      exact G.adjCount_symm i m
    _ = d := hreg m

theorem adjacencyWalkCount_row_sum {V S : Type*} [Fintype V] [DecidableEq V]
    (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegularWithLoops d) :
    ∀ k i, ∑ j : V, adjacencyWalkCount G k i j = d ^ k := by
  intro k
  induction k with
  | zero =>
      intro i
      unfold adjacencyWalkCount
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hij : i ≠ j := fun h => hji h.symm
        simp [hij]
      · intro h
        exact False.elim (h (Finset.mem_univ i))
  | succ k ih =>
      intro i
      unfold adjacencyWalkCount
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      simp_rw [ih]
      rw [← Finset.sum_mul]
      rw [hreg i, pow_succ]
      ring

theorem adjacencyWalkCount_col_sum {V S : Type*} [Fintype V] [DecidableEq V]
    (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegularWithLoops d) :
    ∀ k j, ∑ i : V, adjacencyWalkCount G k i j = d ^ k := by
  intro k
  induction k with
  | zero =>
      intro j
      unfold adjacencyWalkCount
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [hij]
      · intro h
        exact False.elim (h (Finset.mem_univ j))
  | succ k ih =>
      intro j
      unfold adjacencyWalkCount
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      simp_rw [adjCount_col_sum G hreg]
      rw [← Finset.mul_sum]
      rw [ih j, pow_succ]
      ring

/-- The recursive natural walk-count matrix is exactly the real matrix power of
`G.adjCountMatrix`. -/
theorem adjacencyWalkCount_cast_eq_matrix_pow {V S : Type*} [Fintype V] [DecidableEq V]
    (G : ConstraintGraph V S) (k : ℕ) (i j : V) :
    (adjacencyWalkCount G k i j : ℝ) = (G.adjCountMatrix ^ k) i j := by
  induction k generalizing i j with
  | zero =>
      unfold adjacencyWalkCount
      by_cases h : i = j <;> simp [h]
  | succ k ih =>
      unfold adjacencyWalkCount
      rw [Nat.cast_sum]
      simp_rw [Nat.cast_mul, ih]
      rw [pow_succ']
      simp [Matrix.mul_apply, adjCountMatrix]

/-- The powered bipartite double cover of `G`: left-right multiplicity is the
`k`-step adjacency-walk count of `G`. -/
noncomputable def poweredBipartiteGraph {n : ℕ} {S : Type*}
    (G : ConstraintGraph (Fin n) S) (k : ℕ) :
    ConstraintGraph (Fin n ⊕ Fin n) Unit :=
  weightedBipartiteGraph (adjacencyWalkCount G k)

theorem poweredBipartiteGraph_regular {n d k : ℕ} {S : Type*}
    (G : ConstraintGraph (Fin n) S) (hreg : G.IsRegularWithLoops d) :
    (poweredBipartiteGraph G k).IsRegularWithLoops (d ^ k) := by
  unfold poweredBipartiteGraph
  exact weightedBipartiteGraph_regular (adjacencyWalkCount G k)
    (adjacencyWalkCount_row_sum G hreg k)
    (adjacencyWalkCount_col_sum G hreg k)

theorem poweredBipartiteGraph_edgeCount_real {n k : ℕ} {S : Type*}
    (G : ConstraintGraph (Fin n) S) (X Y : Finset (Fin n)) :
    ((poweredBipartiteGraph G k).edgeCountBetween (bipartiteLeftSet X) (bipartiteRightSet Y) :
      ℝ) =
      ∑ i ∈ X, ∑ j ∈ Y, (G.adjCountMatrix ^ k) i j := by
  rw [poweredBipartiteGraph, weightedBipartiteGraph_edgeCount_real]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact adjacencyWalkCount_cast_eq_matrix_pow G k i j

/-! ### Powered spectral mixing

The next lemmas are the analytic graph-powering half of Appendix A.  They lift
the one-step spectral split from `PCP.Dinur.Spectral.MixingLemma` to the normalized adjacency
power `M^k = (A/d)^k`, then translate the inner-product statement back to the
powered adjacency matrix entries used by `poweredBipartiteGraph`. -/

/-- **Powered normalized spectral split.**  If all non-top adjacency eigenvalues
are bounded by `lam`, then the `k`-step normalized walk matrix has discrepancy
at most `(lam/d)^k` against set indicators. -/
theorem normalizedAdj_power_spectral_split {V S : Type*} [Fintype V] [DecidableEq V]
    (G : ConstraintGraph V S) (d : ℕ) (lam : ℝ)
    (hlam : 0 ≤ lam) (hd0 : 0 < d)
    (i₀ : V)
    (hi₀ : (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V)
        = (Real.sqrt (Fintype.card V))⁻¹ • indicatorVec (Finset.univ : Finset V))
    (hev₀ : G.eigenvalues i₀ = (d : ℝ))
    (hgap : ∀ i : V, i ≠ i₀ → |G.eigenvalues i| ≤ lam)
    (k : ℕ) (X Y : Finset V) :
    |⟪indicatorVec X, (normalizedAdj G d ^ k) (indicatorVec Y)⟫ -
        (X.card : ℝ) * (Y.card : ℝ) / (Fintype.card V : ℝ)| ≤
      (lam / d) ^ k * (‖indicatorVec X‖ * ‖indicatorVec Y‖) := by
  classical
  set hA := G.isHermitian_adjCountMatrix
  set b := hA.eigenvectorBasis with hb
  set n := Fintype.card V with hn
  set a : V → ℝ := fun i => ⟪indicatorVec X, (b i : EuclideanSpace ℝ V)⟫ with ha
  set c : V → ℝ := fun i => ⟪(b i : EuclideanSpace ℝ V), indicatorVec Y⟫ with hc
  have hform :
      ⟪indicatorVec X, (normalizedAdj G d ^ k) (indicatorVec Y)⟫ =
        ∑ i, (G.eigenvalues i / d) ^ k * a i * c i := by
    rw [normalizedAdj_pow_eq_eigenSum]
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_smul_right]
    simp only [ha, hc, eigenCoord, hb]
    ring
  rw [hform]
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
  have hsplit : (∑ i, (G.eigenvalues i / d) ^ k * a i * c i) =
      (G.eigenvalues i₀ / d) ^ k * a i₀ * c i₀ +
      ∑ i ∈ Finset.univ.erase i₀, (G.eigenvalues i / d) ^ k * a i * c i := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
    ring
  rw [hsplit]
  have htopCoeff : (G.eigenvalues i₀ / d) ^ k = 1 := by
    rw [hev₀]
    have hdne : ((d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
    rw [div_self hdne, one_pow]
  have hmain : (G.eigenvalues i₀ / d) ^ k * a i₀ * c i₀ =
      (X.card : ℝ) * (Y.card : ℝ) / n := by
    rw [htopCoeff, ha0, hc0]
    by_cases hzero : n = 0
    · simp [hzero]
    · have hsqrtpos : (0 : ℝ) < Real.sqrt n :=
        Real.sqrt_pos.mpr (by positivity)
      field_simp
      rw [Real.sq_sqrt hcardpos]
      ring
  rw [hmain]
  rw [add_sub_cancel_left]
  have hpow_nonneg : 0 ≤ (lam / d) ^ k := by
    exact pow_nonneg (div_nonneg hlam (Nat.cast_nonneg d)) k
  have herr := sum_abs_le_lam_mul_sqrt (Finset.univ.erase i₀) ((lam / d) ^ k)
    hpow_nonneg (fun i => (G.eigenvalues i / d) ^ k) a c
    (fun i hi => by
      have hine : i ≠ i₀ := Finset.ne_of_mem_erase hi
      have hdiv : |G.eigenvalues i / d| ≤ lam / d := by
        have hdabs : |((d : ℕ) : ℝ)| = (d : ℝ) :=
          abs_of_nonneg (Nat.cast_nonneg d)
        calc |G.eigenvalues i / d|
            = |G.eigenvalues i| / (d : ℝ) := by
              rw [abs_div, hdabs]
          _ ≤ lam / d :=
              div_le_div_of_nonneg_right (hgap i hine) (Nat.cast_nonneg d)
      have hpow := pow_le_pow_left₀ (abs_nonneg (G.eigenvalues i / d)) hdiv k
      simpa [abs_pow] using hpow)
  refine herr.trans ?_
  have hbessel_a : (∑ i ∈ Finset.univ.erase i₀, a i ^ 2) ≤ ‖indicatorVec X‖ ^ 2 := by
    have hfull : (∑ i : V, a i ^ 2) = ‖indicatorVec X‖ ^ 2 := by
      simp only [ha]
      have := b.sum_sq_inner_left (indicatorVec X)
      exact this
    calc (∑ i ∈ Finset.univ.erase i₀, a i ^ 2)
        ≤ ∑ i : V, a i ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          intro i _ _
          positivity
      _ = ‖indicatorVec X‖ ^ 2 := hfull
  have hbessel_c : (∑ i ∈ Finset.univ.erase i₀, c i ^ 2) ≤ ‖indicatorVec Y‖ ^ 2 := by
    have hfull : (∑ i : V, c i ^ 2) = ‖indicatorVec Y‖ ^ 2 := by
      simp only [hc]
      have := b.sum_sq_inner_right (indicatorVec Y)
      exact this
    calc (∑ i ∈ Finset.univ.erase i₀, c i ^ 2)
        ≤ ∑ i : V, c i ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          intro i _ _
          positivity
      _ = ‖indicatorVec Y‖ ^ 2 := hfull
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
  calc (lam / d) ^ k * Real.sqrt (∑ i ∈ Finset.univ.erase i₀, a i ^ 2) *
        Real.sqrt (∑ i ∈ Finset.univ.erase i₀, c i ^ 2)
      ≤ (lam / d) ^ k * ‖indicatorVec X‖ * ‖indicatorVec Y‖ := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hsa hpow_nonneg
        · exact hsc
        · exact hsc_nn
        · exact mul_nonneg hpow_nonneg (norm_nonneg _)
    _ = (lam / d) ^ k * (‖indicatorVec X‖ * ‖indicatorVec Y‖) := by ring

/-- **Sign-free powered normalized spectral split.**  Same as
`normalizedAdj_power_spectral_split`, but the top eigenvector may be either
orientation of the all-ones vector: `b i₀ = c • 𝟙` with `c² · |V| = 1`.
The top contribution uses `c²`, so the sign cancels. -/
theorem normalizedAdj_power_spectral_split_signed {V S : Type*}
    [Fintype V] [DecidableEq V]
    (G : ConstraintGraph V S) (d : ℕ) (lam : ℝ)
    (hlam : 0 ≤ lam) (hd0 : 0 < d)
    (i₀ : V) (c₀ : ℝ)
    (hi₀ : (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V)
        = c₀ • indicatorVec (Finset.univ : Finset V))
    (hc₀ : c₀ ^ 2 * (Fintype.card V : ℝ) = 1)
    (hev₀ : G.eigenvalues i₀ = (d : ℝ))
    (hgap : ∀ i : V, i ≠ i₀ → |G.eigenvalues i| ≤ lam)
    (k : ℕ) (X Y : Finset V) :
    |⟪indicatorVec X, (normalizedAdj G d ^ k) (indicatorVec Y)⟫ -
        (X.card : ℝ) * (Y.card : ℝ) / (Fintype.card V : ℝ)| ≤
      (lam / d) ^ k * (‖indicatorVec X‖ * ‖indicatorVec Y‖) := by
  classical
  set hA := G.isHermitian_adjCountMatrix
  set b := hA.eigenvectorBasis with hb
  set n := Fintype.card V with hn
  set a : V → ℝ := fun i => ⟪indicatorVec X, (b i : EuclideanSpace ℝ V)⟫ with ha
  set c : V → ℝ := fun i => ⟪(b i : EuclideanSpace ℝ V), indicatorVec Y⟫ with hc
  have hform :
      ⟪indicatorVec X, (normalizedAdj G d ^ k) (indicatorVec Y)⟫ =
        ∑ i, (G.eigenvalues i / d) ^ k * a i * c i := by
    rw [normalizedAdj_pow_eq_eigenSum]
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_smul_right]
    simp only [ha, hc, eigenCoord, hb]
    ring
  rw [hform]
  have ha0 : a i₀ = c₀ * (X.card : ℝ) := by
    simp only [ha, hi₀, inner_smul_right, inner_indicatorVec]
    rw [Finset.inter_univ]
  have hc0 : c i₀ = c₀ * (Y.card : ℝ) := by
    simp only [hc, hi₀, inner_smul_left, inner_indicatorVec]
    rw [Finset.univ_inter, RCLike.conj_to_real]
  have hsplit : (∑ i, (G.eigenvalues i / d) ^ k * a i * c i) =
      (G.eigenvalues i₀ / d) ^ k * a i₀ * c i₀ +
      ∑ i ∈ Finset.univ.erase i₀, (G.eigenvalues i / d) ^ k * a i * c i := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
    ring
  rw [hsplit]
  have htopCoeff : (G.eigenvalues i₀ / d) ^ k = 1 := by
    rw [hev₀]
    have hdne : ((d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
    rw [div_self hdne, one_pow]
  have hmain : (G.eigenvalues i₀ / d) ^ k * a i₀ * c i₀ =
      (X.card : ℝ) * (Y.card : ℝ) / n := by
    rw [htopCoeff, ha0, hc0]
    have hnne : (n : ℝ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hc₀
      exact one_ne_zero hc₀.symm
    have hc₀' : c₀ ^ 2 = 1 / (n : ℝ) := by
      field_simp [hnne]
      linarith [hc₀]
    have hrw : (1 : ℝ) * (c₀ * X.card) * (c₀ * Y.card) =
        (X.card : ℝ) * Y.card * (c₀ ^ 2) := by ring
    rw [hrw, hc₀']
    field_simp [hnne]
  rw [hmain]
  rw [add_sub_cancel_left]
  have hpow_nonneg : 0 ≤ (lam / d) ^ k := by
    exact pow_nonneg (div_nonneg hlam (Nat.cast_nonneg d)) k
  have herr := sum_abs_le_lam_mul_sqrt (Finset.univ.erase i₀) ((lam / d) ^ k)
    hpow_nonneg (fun i => (G.eigenvalues i / d) ^ k) a c
    (fun i hi => by
      have hine : i ≠ i₀ := Finset.ne_of_mem_erase hi
      have hdiv : |G.eigenvalues i / d| ≤ lam / d := by
        have hdabs : |((d : ℕ) : ℝ)| = (d : ℝ) :=
          abs_of_nonneg (Nat.cast_nonneg d)
        calc |G.eigenvalues i / d|
            = |G.eigenvalues i| / (d : ℝ) := by
              rw [abs_div, hdabs]
          _ ≤ lam / d :=
              div_le_div_of_nonneg_right (hgap i hine) (Nat.cast_nonneg d)
      have hpow := pow_le_pow_left₀ (abs_nonneg (G.eigenvalues i / d)) hdiv k
      simpa [abs_pow] using hpow)
  refine herr.trans ?_
  have hbessel_a : (∑ i ∈ Finset.univ.erase i₀, a i ^ 2) ≤ ‖indicatorVec X‖ ^ 2 := by
    have hfull : (∑ i : V, a i ^ 2) = ‖indicatorVec X‖ ^ 2 := by
      simp only [ha]
      have := b.sum_sq_inner_left (indicatorVec X)
      exact this
    calc (∑ i ∈ Finset.univ.erase i₀, a i ^ 2)
        ≤ ∑ i : V, a i ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          intro i _ _
          positivity
      _ = ‖indicatorVec X‖ ^ 2 := hfull
  have hbessel_c : (∑ i ∈ Finset.univ.erase i₀, c i ^ 2) ≤ ‖indicatorVec Y‖ ^ 2 := by
    have hfull : (∑ i : V, c i ^ 2) = ‖indicatorVec Y‖ ^ 2 := by
      simp only [hc]
      have := b.sum_sq_inner_right (indicatorVec Y)
      exact this
    calc (∑ i ∈ Finset.univ.erase i₀, c i ^ 2)
        ≤ ∑ i : V, c i ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          intro i _ _
          positivity
      _ = ‖indicatorVec Y‖ ^ 2 := hfull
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
  calc (lam / d) ^ k * Real.sqrt (∑ i ∈ Finset.univ.erase i₀, a i ^ 2) *
        Real.sqrt (∑ i ∈ Finset.univ.erase i₀, c i ^ 2)
      ≤ (lam / d) ^ k * ‖indicatorVec X‖ * ‖indicatorVec Y‖ := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hsa hpow_nonneg
        · exact hsc
        · exact hsc_nn
        · exact mul_nonneg hpow_nonneg (norm_nonneg _)
    _ = (lam / d) ^ k * (‖indicatorVec X‖ * ‖indicatorVec Y‖) := by ring

/-- Reading a matrix-vector product against an indicator vector restricts the
inner summation to the indicated set. -/
theorem matrix_mulVec_indicatorVec_sum {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (X Y : Finset V) :
    (∑ i ∈ X, (A *ᵥ (WithLp.equiv 2 (V → ℝ)) (indicatorVec Y)) i) =
      ∑ i ∈ X, ∑ j ∈ Y, A i j := by
  classical
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec, dotProduct]
  simp only [indicatorVec_apply, WithLp.equiv_apply]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ ?_
  · ext j
    simp
  · intro j hj
    rfl

/-- The normalized adjacency power read against two indicator sets is exactly the
corresponding powered adjacency-matrix entry sum, scaled by `d^{-k}`. -/
theorem inner_indicatorVec_normalizedAdj_pow_matrix_sum {V S : Type*}
    [Fintype V] [DecidableEq V]
    (G : ConstraintGraph V S) (d k : ℕ) (X Y : Finset V) :
    ⟪indicatorVec X, (normalizedAdj G d ^ k) (indicatorVec Y)⟫ =
      ((d : ℝ)⁻¹) ^ k * ∑ i ∈ X, ∑ j ∈ Y, (G.adjCountMatrix ^ k) i j := by
  rw [inner_indicatorVec_normalizedAdj_pow]
  congr 1
  exact matrix_mulVec_indicatorVec_sum (G.adjCountMatrix ^ k) X Y

/-- Density normalization for indicator-vector norms:
`‖𝟙_X‖‖𝟙_Y‖ / n = √((|X|/n)(|Y|/n))` when `n = |V| > 0`. -/
theorem norm_indicatorVec_mul_div_card_eq_sqrt_density {V : Type*}
    [Fintype V] [DecidableEq V] (hn0 : 0 < Fintype.card V)
    (X Y : Finset V) :
    (‖indicatorVec X‖ * ‖indicatorVec Y‖) / (Fintype.card V : ℝ) =
      Real.sqrt (((X.card : ℝ) / (Fintype.card V : ℝ)) *
        ((Y.card : ℝ) / (Fintype.card V : ℝ))) := by
  rw [norm_indicatorVec, norm_indicatorVec]
  have hnpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn0
  have hnnonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := le_of_lt hnpos
  have hsqrt_ne : Real.sqrt (Fintype.card V : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hnpos)
  rw [Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) hnnonneg)]
  rw [Real.sqrt_div (Nat.cast_nonneg _) (Fintype.card V : ℝ)]
  rw [Real.sqrt_div (Nat.cast_nonneg _) (Fintype.card V : ℝ)]
  field_simp [hsqrt_ne]
  rw [Real.sq_sqrt hnnonneg]

/-- **Powered matrix mixing from a spectral gap.**  This is the Appendix-A
graph-powering discrepancy estimate before choosing the logarithmic degree
schedule: the powered adjacency matrix `A^k`, normalized by `d^k |V|`, mixes
sets with error `(lam/d)^k`. -/
theorem poweredAdjacencyMatrix_mixing_of_spectralGap {V S : Type*}
    [Fintype V] [DecidableEq V]
    (G : ConstraintGraph V S) (d : ℕ) (lam : ℝ)
    (hlam : 0 ≤ lam) (hd0 : 0 < d) (hn0 : 0 < Fintype.card V)
    (i₀ : V)
    (hi₀ : (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V)
        = (Real.sqrt (Fintype.card V))⁻¹ • indicatorVec (Finset.univ : Finset V))
    (hev₀ : G.eigenvalues i₀ = (d : ℝ))
    (hgap : ∀ i : V, i ≠ i₀ → |G.eigenvalues i| ≤ lam)
    (k : ℕ) (X Y : Finset V) :
    |((∑ i ∈ X, ∑ j ∈ Y, (G.adjCountMatrix ^ k) i j) /
          (((d ^ k : ℕ) : ℝ) * (Fintype.card V : ℝ))) -
        ((X.card : ℝ) / (Fintype.card V : ℝ)) *
          ((Y.card : ℝ) / (Fintype.card V : ℝ))| ≤
      (lam / d) ^ k *
        Real.sqrt (((X.card : ℝ) / (Fintype.card V : ℝ)) *
          ((Y.card : ℝ) / (Fintype.card V : ℝ))) := by
  classical
  set Sxy : ℝ := ∑ i ∈ X, ∑ j ∈ Y, (G.adjCountMatrix ^ k) i j with hSxy
  set nR : ℝ := (Fintype.card V : ℝ) with hnR
  set innerXY : ℝ := ⟪indicatorVec X, (normalizedAdj G d ^ k) (indicatorVec Y)⟫ with hinnerXY
  have hnpos : 0 < nR := by
    rw [hnR]
    exact_mod_cast hn0
  have hnne : nR ≠ 0 := ne_of_gt hnpos
  have hdne : ((d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hpow_ne : ((d : ℝ) ^ k) ≠ 0 := pow_ne_zero k hdne
  have hdk_cast : (((d ^ k : ℕ) : ℝ)) = (d : ℝ) ^ k := by
    norm_num
  have hinner_read : innerXY = Sxy / ((d : ℝ) ^ k) := by
    rw [hinnerXY, hSxy, inner_indicatorVec_normalizedAdj_pow_matrix_sum]
    rw [inv_pow, div_eq_inv_mul, mul_comm]
  have hsplit :
      Sxy / (((d ^ k : ℕ) : ℝ) * nR) -
          ((X.card : ℝ) / nR) * ((Y.card : ℝ) / nR) =
        (innerXY - (X.card : ℝ) * (Y.card : ℝ) / nR) / nR := by
    rw [hinner_read, hdk_cast]
    field_simp [hnne, hpow_ne]
  rw [hSxy, hnR]
  rw [show (∑ i ∈ X, ∑ j ∈ Y, (G.adjCountMatrix ^ k) i j) /
          (((d ^ k : ℕ) : ℝ) * (Fintype.card V : ℝ)) -
        ((X.card : ℝ) / (Fintype.card V : ℝ)) *
          ((Y.card : ℝ) / (Fintype.card V : ℝ)) =
        (innerXY - (X.card : ℝ) * (Y.card : ℝ) / nR) / nR by
      simpa [hSxy, hnR] using hsplit]
  rw [abs_div, abs_of_pos hnpos]
  have hsplit_bound := normalizedAdj_power_spectral_split G d lam hlam hd0 i₀ hi₀
    hev₀ hgap k X Y
  rw [← hinnerXY] at hsplit_bound
  have hdiv_bound :
      |innerXY - (X.card : ℝ) * (Y.card : ℝ) / nR| / nR ≤
        ((lam / d) ^ k * (‖indicatorVec X‖ * ‖indicatorVec Y‖)) / nR := by
    exact div_le_div_of_nonneg_right (by simpa [hnR] using hsplit_bound) (le_of_lt hnpos)
  refine hdiv_bound.trans ?_
  rw [mul_div_assoc]
  rw [norm_indicatorVec_mul_div_card_eq_sqrt_density hn0 X Y]

/-- Sign-free version of `poweredAdjacencyMatrix_mixing_of_spectralGap`: the
powered matrix discrepancy only needs the top eigenvector to be some
all-ones-aligned unit vector `c₀ • 𝟙`, not the positive normalization. -/
theorem poweredAdjacencyMatrix_mixing_of_spectralGap_signed {V S : Type*}
    [Fintype V] [DecidableEq V]
    (G : ConstraintGraph V S) (d : ℕ) (lam : ℝ)
    (hlam : 0 ≤ lam) (hd0 : 0 < d) (hn0 : 0 < Fintype.card V)
    (i₀ : V) (c₀ : ℝ)
    (hi₀ : (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V)
        = c₀ • indicatorVec (Finset.univ : Finset V))
    (hc₀ : c₀ ^ 2 * (Fintype.card V : ℝ) = 1)
    (hev₀ : G.eigenvalues i₀ = (d : ℝ))
    (hgap : ∀ i : V, i ≠ i₀ → |G.eigenvalues i| ≤ lam)
    (k : ℕ) (X Y : Finset V) :
    |((∑ i ∈ X, ∑ j ∈ Y, (G.adjCountMatrix ^ k) i j) /
          (((d ^ k : ℕ) : ℝ) * (Fintype.card V : ℝ))) -
        ((X.card : ℝ) / (Fintype.card V : ℝ)) *
          ((Y.card : ℝ) / (Fintype.card V : ℝ))| ≤
      (lam / d) ^ k *
        Real.sqrt (((X.card : ℝ) / (Fintype.card V : ℝ)) *
          ((Y.card : ℝ) / (Fintype.card V : ℝ))) := by
  classical
  set Sxy : ℝ := ∑ i ∈ X, ∑ j ∈ Y, (G.adjCountMatrix ^ k) i j with hSxy
  set nR : ℝ := (Fintype.card V : ℝ) with hnR
  set innerXY : ℝ := ⟪indicatorVec X, (normalizedAdj G d ^ k) (indicatorVec Y)⟫ with hinnerXY
  have hnpos : 0 < nR := by
    rw [hnR]
    exact_mod_cast hn0
  have hnne : nR ≠ 0 := ne_of_gt hnpos
  have hdne : ((d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hpow_ne : ((d : ℝ) ^ k) ≠ 0 := pow_ne_zero k hdne
  have hdk_cast : (((d ^ k : ℕ) : ℝ)) = (d : ℝ) ^ k := by
    norm_num
  have hinner_read : innerXY = Sxy / ((d : ℝ) ^ k) := by
    rw [hinnerXY, hSxy, inner_indicatorVec_normalizedAdj_pow_matrix_sum]
    rw [inv_pow, div_eq_inv_mul, mul_comm]
  have hsplit :
      Sxy / (((d ^ k : ℕ) : ℝ) * nR) -
          ((X.card : ℝ) / nR) * ((Y.card : ℝ) / nR) =
        (innerXY - (X.card : ℝ) * (Y.card : ℝ) / nR) / nR := by
    rw [hinner_read, hdk_cast]
    field_simp [hnne, hpow_ne]
  rw [hSxy, hnR]
  rw [show (∑ i ∈ X, ∑ j ∈ Y, (G.adjCountMatrix ^ k) i j) /
          (((d ^ k : ℕ) : ℝ) * (Fintype.card V : ℝ)) -
        ((X.card : ℝ) / (Fintype.card V : ℝ)) *
          ((Y.card : ℝ) / (Fintype.card V : ℝ)) =
        (innerXY - (X.card : ℝ) * (Y.card : ℝ) / nR) / nR by
      simpa [hSxy, hnR] using hsplit]
  rw [abs_div, abs_of_pos hnpos]
  have hsplit_bound := normalizedAdj_power_spectral_split_signed G d lam hlam hd0
    i₀ c₀ hi₀ hc₀ hev₀ hgap k X Y
  rw [← hinnerXY] at hsplit_bound
  have hdiv_bound :
      |innerXY - (X.card : ℝ) * (Y.card : ℝ) / nR| / nR ≤
        ((lam / d) ^ k * (‖indicatorVec X‖ * ‖indicatorVec Y‖)) / nR := by
    exact div_le_div_of_nonneg_right (by simpa [hnR] using hsplit_bound) (le_of_lt hnpos)
  refine hdiv_bound.trans ?_
  rw [mul_div_assoc]
  rw [norm_indicatorVec_mul_div_card_eq_sqrt_density hn0 X Y]

/-- Build a `BipartiteExpander` from a powered adjacency matrix once the spectral
mixing estimate for the powered matrix has been proved. -/
noncomputable def BipartiteExpander.ofPoweredAdjacencyMatrix {n d k : ℕ}
    {S : Type*} {alpha : ℝ} (G : ConstraintGraph (Fin n) S)
    (hreg : G.IsRegularWithLoops d)
    (hmix : ∀ X Y : Finset (Fin n),
      |((∑ i ∈ X, ∑ j ∈ Y, (G.adjCountMatrix ^ k) i j) /
            (((d ^ k : ℕ) : ℝ) * (n : ℝ))) -
          ((X.card : ℝ) / (n : ℝ)) * ((Y.card : ℝ) / (n : ℝ))| ≤
        Real.rpow ((d ^ k : ℕ) : ℝ) (-(1 - alpha)) *
          Real.sqrt (((X.card : ℝ) / (n : ℝ)) * ((Y.card : ℝ) / (n : ℝ)))) :
    BipartiteExpander n (d ^ k) alpha :=
  BipartiteExpander.ofWeightMatrix (adjacencyWalkCount G k)
    (adjacencyWalkCount_row_sum G hreg k)
    (adjacencyWalkCount_col_sum G hreg k)
    (by
      intro X Y
      have hsum :
          (∑ i ∈ X, ∑ j ∈ Y, (adjacencyWalkCount G k i j : ℝ)) =
            ∑ i ∈ X, ∑ j ∈ Y, (G.adjCountMatrix ^ k) i j := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact adjacencyWalkCount_cast_eq_matrix_pow G k i j
      rw [hsum]
      exact hmix X Y)

/-- Build the Lemma-5.3 bipartite expander directly from a powered spectral-gap
witness, once the numeric powering absorption
`(lam/d)^k ≤ (d^k)^(-(1-alpha))` has been chosen. -/
noncomputable def BipartiteExpander.ofPoweredSpectralGap {n d k : ℕ}
    {S : Type*} {alpha lam : ℝ} (G : ConstraintGraph (Fin n) S)
    (hreg : G.IsRegularWithLoops d)
    (hlam : 0 ≤ lam) (hd0 : 0 < d) (hn0 : 0 < n)
    (i₀ : Fin n)
    (hi₀ : (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ (Fin n))
        = (Real.sqrt n)⁻¹ • indicatorVec (Finset.univ : Finset (Fin n)))
    (hev₀ : G.eigenvalues i₀ = (d : ℝ))
    (hgap : ∀ i : Fin n, i ≠ i₀ → |G.eigenvalues i| ≤ lam)
    (hpow :
      (lam / d) ^ k ≤ Real.rpow ((d ^ k : ℕ) : ℝ) (-(1 - alpha))) :
    BipartiteExpander n (d ^ k) alpha :=
  BipartiteExpander.ofPoweredAdjacencyMatrix G hreg
    (by
      intro X Y
      have hmix := poweredAdjacencyMatrix_mixing_of_spectralGap G d lam hlam hd0
        (by simpa using hn0) i₀ (by simpa using hi₀) hev₀ hgap k X Y
      have htarget := hmix.trans
        (mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _))
      simpa using htarget)

/-- Sign-free version of `BipartiteExpander.ofPoweredSpectralGap`.  This is the
form produced by the sign-free Perron argument for the RVW/Dinur expanders: the top eigenvector is
`c₀ • 𝟙`, with the sign left arbitrary. -/
noncomputable def BipartiteExpander.ofPoweredSpectralGapSigned {n d k : ℕ}
    {S : Type*} {alpha lam : ℝ} (G : ConstraintGraph (Fin n) S)
    (hreg : G.IsRegularWithLoops d)
    (hlam : 0 ≤ lam) (hd0 : 0 < d)
    (i₀ : Fin n) (c₀ : ℝ)
    (hi₀ : (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ (Fin n))
        = c₀ • indicatorVec (Finset.univ : Finset (Fin n)))
    (hev₀ : G.eigenvalues i₀ = (d : ℝ))
    (hgap : ∀ i : Fin n, i ≠ i₀ → |G.eigenvalues i| ≤ lam)
    (hpow :
      (lam / d) ^ k ≤ Real.rpow ((d ^ k : ℕ) : ℝ) (-(1 - alpha))) :
    BipartiteExpander n (d ^ k) alpha :=
  BipartiteExpander.ofPoweredAdjacencyMatrix G hreg
    (by
      intro X Y
      have : Nonempty (Fin n) := ⟨i₀⟩
      have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le i₀.val) i₀.2
      have hc₀ : c₀ ^ 2 * (Fintype.card (Fin n) : ℝ) = 1 :=
        sq_scale_mul_card i₀ c₀ hi₀
      have hmix := poweredAdjacencyMatrix_mixing_of_spectralGap_signed G d lam hlam hd0
        (by simpa using hn0) i₀ c₀ hi₀ hc₀ hev₀ hgap k X Y
      have htarget := hmix.trans
        (mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _))
      simpa using htarget)

/-- The full statement object of Lemma 5.3 / Lemma 5.2: a
constant `1/2 ≤ α < 1`, a degree schedule `T : ℕ → ℕ⁺` with `T(Δ) = Θ(Δ)`, and,
for every vertex count `n` and degree parameter `Δ`, a `T(Δ)`-regular bipartite
expander on `n + n` vertices satisfying the displayed mixing bound. -/
structure BipartiteExpanderFamily where
  /-- The second-eigenvalue exponent `α`, in the right-degree-reduction regime. -/
  alpha : ℝ
  /-- `1/2 ≤ α` (the Section-13 right-degree-reduction regime). -/
  alpha_ge_half : (1 : ℝ) / 2 ≤ alpha
  /-- `α < 1` (Lemma 5.2 / Lemma 5.3). -/
  alpha_lt_one : alpha < 1
  /-- The degree schedule `T : ℕ → ℕ⁺` (`T(Δ)` is the regular degree). -/
  T : ℕ → ℕ
  /-- `T(Δ) > 0`, i.e. `T : ℕ → ℕ⁺`. -/
  T_pos : ∀ Δ : ℕ, 0 < T Δ
  /-- `T(Δ) = Θ(Δ)`: two-sided linear growth with positive constants. -/
  T_theta_linear :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ Δ : ℕ, 1 ≤ Δ →
        c * (Δ : ℝ) ≤ (T Δ : ℝ) ∧ (T Δ : ℝ) ≤ C * (Δ : ℝ)
  /-- For every vertex count `n` and degree parameter `Δ`, a `T(Δ)`-regular
  bipartite expander on `n + n` vertices with the displayed mixing bound. -/
  expander : ∀ n Δ : ℕ, BipartiteExpander n (T Δ) alpha

/-! ### Appendix-A numeric schedule

The paper powers a fixed `d`-regular spectral expander until its relative second
eigenvalue is at most `T(Δ)^{-(1-α)}`.  Rather than expose a real logarithm, we
choose a block length `m ≥ 2` with `(λ/d)^m ≤ 1/d`, and only use powers
`k = m·r`.  Then
`(λ/d)^(m·r) ≤ d^{-r} = (d^(m·r))^{-1/m}`, so `α = 1 - 1/m`.  Taking
`r = Nat.clog (d^m) Δ` gives `T(Δ) = d^(m·r) = Θ(Δ)`.
-/

/-- The Appendix-A exponent attached to a block length `m`:
`α = 1 - 1/m`. -/
def expanderPowerAlpha (m : ℕ) : ℝ := 1 - (m : ℝ)⁻¹

theorem expanderPowerAlpha_ge_half {m : ℕ} (hm : 2 ≤ m) :
    (1 : ℝ) / 2 ≤ expanderPowerAlpha m := by
  unfold expanderPowerAlpha
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  rw [div_eq_mul_inv]
  field_simp [hmpos.ne']
  nlinarith

theorem expanderPowerAlpha_lt_one {m : ℕ} (hm : 0 < m) :
    expanderPowerAlpha m < 1 := by
  unfold expanderPowerAlpha
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hinv : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr hmpos
  linarith

/-- A block length `m ≥ 2` with `(λ/d)^m ≤ 1/d`, for any strict spectral gap
`0 < λ < d`. -/
theorem exists_expanderPowerBlock {d : ℕ} {lam : ℝ}
    (hd : 0 < d) (hlam_pos : 0 < lam) (hlam_lt : lam < (d : ℝ)) :
    ∃ m : ℕ, 2 ≤ m ∧ (lam / (d : ℝ)) ^ m ≤ 1 / (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have htarget : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  have hratio_lt_one : lam / (d : ℝ) < 1 := (div_lt_one hdR).mpr hlam_lt
  have hratio_nonneg : 0 ≤ lam / (d : ℝ) := div_nonneg hlam_pos.le hdR.le
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one htarget hratio_lt_one
  refine ⟨r + 2, by omega, ?_⟩
  have hratio_le_one : lam / (d : ℝ) ≤ 1 := hratio_lt_one.le
  exact (pow_le_pow_of_le_one hratio_nonneg hratio_le_one (Nat.le_add_right r 2)).trans
    hr.le

/-- The degree schedule produced from base degree `d`, block length `m`, and
degree parameter `Δ`: `T(Δ) = d^(m·⌈log_{d^m} Δ⌉)`. -/
def expanderPowerSchedule (d m Δ : ℕ) : ℕ :=
  d ^ (m * Nat.clog (d ^ m) Δ)

theorem expanderPowerSchedule_pos {d m : ℕ} (hd : 0 < d) (Δ : ℕ) :
    0 < expanderPowerSchedule d m Δ := by
  unfold expanderPowerSchedule
  exact pow_pos hd _

theorem expanderPowerSchedule_theta_linear {d m : ℕ} (hd : 1 < d) (hm : 0 < m) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ Δ : ℕ, 1 ≤ Δ →
        c * (Δ : ℝ) ≤ (expanderPowerSchedule d m Δ : ℝ) ∧
          (expanderPowerSchedule d m Δ : ℝ) ≤ C * (Δ : ℝ) := by
  have hb : 1 < d ^ m := Nat.one_lt_pow (Nat.ne_of_gt hm) hd
  refine ⟨1, ((d ^ m : ℕ) : ℝ), by norm_num, by exact_mod_cast (Nat.zero_lt_of_lt hb), ?_⟩
  intro Δ hΔ
  have hschedule :
      expanderPowerSchedule d m Δ = (d ^ m) ^ Nat.clog (d ^ m) Δ := by
    unfold expanderPowerSchedule
    rw [pow_mul]
  constructor
  · have hle : Δ ≤ (d ^ m) ^ Nat.clog (d ^ m) Δ := Nat.le_pow_clog hb Δ
    rw [hschedule]
    have hleR : (Δ : ℝ) ≤ (((d ^ m) ^ Nat.clog (d ^ m) Δ : ℕ) : ℝ) := by
      exact_mod_cast hle
    simpa [one_mul] using hleR
  · have hle : (d ^ m) ^ Nat.clog (d ^ m) Δ ≤ (d ^ m) * Δ :=
      pow_clog_le_mul_self hb hΔ
    rw [hschedule]
    have hleR :
        (((d ^ m) ^ Nat.clog (d ^ m) Δ : ℕ) : ℝ) ≤ ((d ^ m) * Δ : ℕ) := by
      exact_mod_cast hle
    simpa using hleR

/-- The finite-power absorption used in Appendix A after restricting to block
powers `k = m·r`. -/
theorem expanderPower_absorption {d m r : ℕ} {lam : ℝ}
    (hd : 0 < d) (hm : 2 ≤ m) (hlam_nonneg : 0 ≤ lam)
    (hblock : (lam / (d : ℝ)) ^ m ≤ 1 / (d : ℝ)) :
    (lam / (d : ℝ)) ^ (m * r) ≤
      Real.rpow (((d ^ (m * r) : ℕ) : ℝ)) (-(1 - expanderPowerAlpha m)) := by
  have hdR0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdRnn : (0 : ℝ) ≤ (d : ℝ) := le_of_lt hdR0
  have hratio_nonneg : 0 ≤ lam / (d : ℝ) := div_nonneg hlam_nonneg hdR0.le
  have hleft : (lam / (d : ℝ)) ^ (m * r) = ((lam / (d : ℝ)) ^ m) ^ r := by
    rw [pow_mul]
  rw [hleft]
  refine (pow_le_pow_left₀ (pow_nonneg hratio_nonneg m) hblock r).trans_eq ?_
  have hmne : (m : ℝ) ≠ 0 := by
    have hmpos : (0 : ℝ) < (m : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hm)
    exact hmpos.ne'
  have hexp : ((m * r : ℕ) : ℝ) * (-(m : ℝ)⁻¹) = -(r : ℝ) := by
    rw [Nat.cast_mul]
    field_simp [hmne]
  symm
  rw [expanderPowerAlpha]
  simp only [sub_sub_cancel]
  rw [Nat.cast_pow]
  change Real.rpow ((d : ℝ) ^ (m * r)) (-(m : ℝ)⁻¹) = (1 / (d : ℝ)) ^ r
  have hmul :
      Real.rpow ((d : ℝ) ^ (m * r)) (-(m : ℝ)⁻¹) =
        (d : ℝ) ^ (((m * r : ℕ) : ℝ) * (-(m : ℝ)⁻¹)) :=
    (Real.rpow_natCast_mul hdRnn (m * r) (-(m : ℝ)⁻¹)).symm
  calc Real.rpow ((d : ℝ) ^ (m * r)) (-(m : ℝ)⁻¹)
      = (d : ℝ) ^ (((m * r : ℕ) : ℝ) * (-(m : ℝ)⁻¹)) := hmul
    _ = (d : ℝ) ^ (-(r : ℝ)) := by rw [hexp]
    _ = ((d : ℝ) ^ (r : ℝ))⁻¹ := by rw [Real.rpow_neg hdRnn (r : ℝ)]
    _ = ((d : ℝ) ^ r)⁻¹ := by rw [Real.rpow_natCast]
    _ = (1 / (d : ℝ)) ^ r := by rw [one_div, inv_pow]

/-! ### The cases `n = 0, 1`

The concrete RVW/Dinur spectral construction starts at `n ≥ 2`.  Lemma 5.3 itself is
quantified over all `n`, so the empty and singleton bipartite expanders are
handled directly.  For `n = 0` the mixing statement is vacuous under Lean's
total division convention; for `n = 1` the single left-right pair with
`degree` parallel edges has exact mixing.
-/

/-- The bipartite expander on `0 + 0` vertices; the mixing bound holds trivially. -/
noncomputable def emptyBipartiteExpander (degree : ℕ) (alpha : ℝ) :
    BipartiteExpander 0 degree alpha :=
  BipartiteExpander.ofWeightMatrix (fun i j : Fin 0 => degree)
    (by intro i; exact Fin.elim0 i)
    (by intro j; exact Fin.elim0 j)
    (by
      intro X Y
      have hX : X = ∅ := by
        ext x
        exact Fin.elim0 x
      have hY : Y = ∅ := by
        ext y
        exact Fin.elim0 y
      subst hX
      subst hY
      simp)

/-- The bipartite expander on `1 + 1` vertices: one left-right pair joined by `degree`
parallel edges, which mixes exactly. -/
noncomputable def singletonBipartiteExpander {degree : ℕ} (hdegree : 0 < degree)
    (alpha : ℝ) : BipartiteExpander 1 degree alpha :=
  BipartiteExpander.ofWeightMatrix (fun _ _ : Fin 1 => degree)
    (by intro i; simp)
    (by intro j; simp)
    (by
      intro X Y
      have hdne : ((degree : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hdegree.ne'
      have hsum : (∑ i ∈ X, ∑ j ∈ Y, ((degree : ℕ) : ℝ)) =
          (degree : ℝ) * (X.card : ℝ) * (Y.card : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hsum]
      rw [show (degree : ℝ) * X.card * Y.card / ((degree : ℝ) * ((1 : ℕ) : ℝ)) -
          (X.card : ℝ) / ((1 : ℕ) : ℝ) * ((Y.card : ℝ) / ((1 : ℕ) : ℝ)) = 0 by
        field_simp [hdne]
        ring]
      rw [abs_zero]
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg degree) _)
        (Real.sqrt_nonneg _))

/-! ### Concrete RVW data for Lemma 5.3 -/

/-- The concrete RVW base degree parameter used by the spectral
construction: the affine-plane construction over `ZMod 2503`. -/
noncomputable def lemma53RvwD : ℕ :=
  Expanders.ZigZag.Dvalc 2503

theorem lemma53RvwD_ge_two : 2 ≤ lemma53RvwD := by
  unfold lemma53RvwD Expanders.ZigZag.Dvalc
  norm_num

/-- The concrete signed spectral residual used in Lemma 5.3, obtained from the
affine-plane RVW base graph over `ZMod 2503`. -/
noncomputable def lemma53RvwResidual :
    Expanders.ZigZag.RVWSpectralResidual lemma53RvwD := by
  have hcard : Fintype.card (ZMod 2503) = 2503 := ZMod.card 2503
  change Expanders.ZigZag.RVWSpectralResidual (Expanders.ZigZag.Dvalc 2503)
  rw [← hcard]
  exact Expanders.ZigZag.rvwSpectralResidual_of_field (ZMod 2503)
    (by omega)

/--
**Lemma 5.3 (Bipartite expanders) / Lemma 5.2 / Appendix A.**

There is a constant `1/2 ≤ α < 1` and a function `T : ℕ → ℕ⁺` with `T(Δ) =
Θ(Δ)` such that for every `n` and `Δ` there is a `T(Δ)`-regular bipartite
(multi-)graph on `n + n` vertices satisfying the displayed set-vs-set mixing
bound.  This is the existence claim used by the Section-13 right-degree
reduction.

The proof follows Appendix A: start from the concrete constant-degree
RVW/Dinur spectral expander, choose a fixed block length `m` with
`(λ/d)^m ≤ 1/d`, use the schedule
`T(Δ) = d^(m·Nat.clog (d^m) Δ) = Θ(Δ)`, and take the powered bipartite
double cover.  The cases `n = 0, 1` are handled directly.
-/
theorem lemma53_bipartiteExpanders : Nonempty BipartiteExpanderFamily := by
  let D : ℕ := lemma53RvwD
  let R : Expanders.ZigZag.RVWSpectralResidual D := lemma53RvwResidual
  let d : ℕ := Expanders.ZigZag.RVWSpectralResidual.specDeg D
  let lam : ℝ := Expanders.ZigZag.RVWSpectralResidual.specLam D
  have hD : 2 ≤ D := by
    simpa [D] using lemma53RvwD_ge_two
  have hd_pos : 0 < d := by
    simpa [d] using Expanders.ZigZag.RVWSpectralResidual.specDeg_pos hD
  have hd_one : 1 < d := by
    dsimp [d]
    unfold Expanders.ZigZag.RVWSpectralResidual.specDeg
    have hpos : 0 < Expanders.ZigZag.uniformDeg D := Expanders.ZigZag.uniformDeg_pos hD
    omega
  have hlam_pos : 0 < lam := by
    simpa [lam] using Expanders.ZigZag.RVWSpectralResidual.specLam_pos hD
  have hlam_nonneg : 0 ≤ lam := hlam_pos.le
  have hlam_lt : lam < (d : ℝ) := by
    simpa [d, lam] using Expanders.ZigZag.RVWSpectralResidual.specLam_lt hD
  obtain ⟨m, hm_two, hblock⟩ :=
    exists_expanderPowerBlock hd_pos hlam_pos hlam_lt
  refine ⟨{
    alpha := expanderPowerAlpha m
    alpha_ge_half := expanderPowerAlpha_ge_half hm_two
    alpha_lt_one := expanderPowerAlpha_lt_one (lt_of_lt_of_le (by norm_num : 0 < 2) hm_two)
    T := expanderPowerSchedule d m
    T_pos := expanderPowerSchedule_pos hd_pos
    T_theta_linear :=
      expanderPowerSchedule_theta_linear hd_one (lt_of_lt_of_le (by norm_num : 0 < 2) hm_two)
    expander := ?_
  }⟩
  intro n Δ
  by_cases hn : 2 ≤ n
  · let r : ℕ := Nat.clog (d ^ m) Δ
    let G : ConstraintGraph (Fin n) Unit :=
      addSelfLoopsCount (Expanders.ZigZag.supplyGraph hD R.Hgraph n) (Expanders.ZigZag.spectralLoopCount D)
    have W :
        SignedSpectralGapWitness G d lam := by
      dsimp [G, d, lam]
      exact R.signedWitnessAt hD n hn
    have hreg_base :
        (Expanders.ZigZag.supplyGraph hD R.Hgraph n).IsRegularWithLoops (Expanders.ZigZag.uniformDeg D) :=
      Expanders.ZigZag.supplyGraph_regular hD R.Hgraph n
    have hreg_loop :
        G.IsRegularWithLoops d := by
      have hreg' :=
        isRegularWithLoops_addSelfLoopsCount hreg_base (Expanders.ZigZag.spectralLoopCount D)
      dsimp [G, d]
      simpa [Expanders.ZigZag.RVWSpectralResidual.specDeg, Expanders.ZigZag.two_mul_spectralLoopCount D,
        two_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hreg'
    exact BipartiteExpander.ofPoweredSpectralGapSigned
      (n := n) (d := d) (k := m * r) (S := Unit)
      (alpha := expanderPowerAlpha m) (lam := lam) G hreg_loop W.lam_nonneg hd_pos
      W.i₀ W.topScale W.top_eigenvector_signed W.top_eigenvalue W.gap
      (by
        exact expanderPower_absorption hd_pos hm_two hlam_nonneg hblock)
  · cases n with
    | zero =>
        exact emptyBipartiteExpander (expanderPowerSchedule d m Δ) (expanderPowerAlpha m)
    | succ n' =>
        cases n' with
        | zero =>
            exact singletonBipartiteExpander
              (expanderPowerSchedule_pos hd_pos Δ) (expanderPowerAlpha m)
        | succ n'' =>
            exact False.elim (hn (by omega))

/-!
## (B) The right-degree-reduction profile

The `RightDegreeReductionProfile` used by the Section-13 right-degree
reduction records only the asymptotic data `α < 1` and `T(Δ) = Θ(Δ)`; it does
not reference any graph object.  We choose the paper's `α = 1/2` regime and the
`Θ(Δ)` schedule `T(Δ) = Δ + 1`.
-/

/-- The degree schedule `T(Δ) = Δ + 1`, a `Θ(Δ)` function valued in `ℕ⁺`. -/
def rightDegreeReductionT (Δ : ℕ) : ℕ := Δ + 1

theorem rightDegreeReductionT_pos (Δ : ℕ) : 0 < rightDegreeReductionT Δ := by
  unfold rightDegreeReductionT; omega

/-- `T(Δ) = Δ + 1 = Θ(Δ)`: the two-sided linear bound `1·Δ ≤ Δ+1 ≤ 2·Δ`
(for `Δ ≥ 1`). -/
theorem rightDegreeReductionT_theta_linear :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ Δ : ℕ, 1 ≤ Δ →
        c * (Δ : ℝ) ≤ (rightDegreeReductionT Δ : ℝ) ∧
          (rightDegreeReductionT Δ : ℝ) ≤ C * (Δ : ℝ) := by
  refine ⟨1, 2, by norm_num, by norm_num, ?_⟩
  intro Δ hΔ
  have hΔ' : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  unfold rightDegreeReductionT
  constructor
  · push_cast; linarith
  · push_cast; linarith

/-- The right-degree-reduction profile of Lemma 8.5 / Lemma 5.3: the second-eigenvalue
exponent `α = 1/2 < 1` (the paper's `1/2 ≤ α < 1` regime) together with the degree
schedule `T(Δ) = Δ + 1 = Θ(Δ)`.  This is the asymptotic data the Section-13 right-degree
reduction uses. -/
def rightDegreeReductionProfile : RightDegreeReductionProfile where
  alpha := 1 / 2
  alpha_lt_one := by norm_num
  T := rightDegreeReductionT
  T_pos := rightDegreeReductionT_pos
  T_theta_linear := rightDegreeReductionT_theta_linear

/-- Lemma 8.5 / Lemma 5.3: a right-degree-reduction profile exists.  This is the statement
of `PCP.MRTwoQuery.lemma85_rightDegreeReduction_profile`. -/
theorem nonempty_rightDegreeReductionProfile :
    Nonempty RightDegreeReductionProfile :=
  ⟨rightDegreeReductionProfile⟩

end

end
end PCP.MRTwoQuery
