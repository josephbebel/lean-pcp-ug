import PCP.Dinur.Powering.Basic
import PCP.Dinur.Powering.WalkMeasure
import PCP.Dinur.BaseCase
import PCP.Dinur.Spectral.ExpanderInterface
import PCP.Dinur.Amplification.SuffixFactorization
import PCP.Dinur.Spectral.RandomWalkDecay
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# The canonical base graph of a `PoweringData` and the spectrum ↔ walk identity

The second-moment analysis of Dinur's Section 6 uses one graph `G` for three things: the spectral
gap, the rejecting fraction `F = G.unsatEdges σ`, and the walk statistics
(`ZiKernel`/`tailStat`), which are defined from `P.toGraph` and `P.rel`.  This file makes the
constraint graph of `P` explicit, so that all three refer to the same object.

## Main results

* **Step 1 (canonical base graph).**  `PoweringData.baseGraph`: the constraint
  graph of `P`, built exactly like `BaseCase.ofSimpleGraph` (one labelled edge per
  *dart*, i.e. both orientations of each undirected edge) but carrying `P.rel`
  instead of the inequality relation.
  * `numEdges_baseGraph`: `numEdges baseGraph = #darts`;
  * `numEdges_baseGraph_eq_card_mul`: `numEdges baseGraph = d · |V|` (regularity);
  * `mem_baseGraph_edges_iff` and `satisfiesEdge_baseGraph_iff`: the edge / unsat
    characterization.

* **Step 2 (`F` ↔ `ZiKernel`).**  `unsatEdges baseGraph σ` are exactly the darts
  `(u,v)` with `ZiKernel … u v = 1`:
  * `card_unsatEdges_baseGraph_eq`: `|F| = #{darts (u,v) : ZiKernel u v = 1}`;
  * `rejectingEdgeFrac_baseGraph_eq`: the rejecting fraction equals the
    single-step `ZiKernel` average `(∑_{(u,v) dart} ZiKernel u v) / (d·|V|)`.
  So the `ρ` of `expectZiZj_eq_rho_tailStat` is the same `ρ` as `rejectingEdgeFrac`.

* **Step 3 (spectrum ↔ walk identity).**
  `adjCountMatrix_baseGraph_eq`: `adjCountMatrix baseGraph = 2 • (toGraph.adjMatrix ℝ)`
  (each undirected edge → 2 darts, so `adjCount = count(i,j)+count(j,i) = 2·[Adj]`).
  Consequently (`isRegularWithLoops_baseGraph_two_mul`) `baseGraph` is
  `2d`-regular-with-loops, and the `d`-regular walk operator is
  `normalizedAdj baseGraph (2d) = (1/(2d))·adjCountMatrix = (1/d)·adjMatrix`.

These facts are used by `PoweringData.crossTerm_le_assembled`
(`PCP.Dinur.Amplification.KVector`), which proves the start-vector decay bound with base
`λ/(2d)`, and by `PoweringData.crossTerm_le_closed` and `PoweringData.lemma_6_3_closed`
(`PCP.Dinur.Amplification.CrossTermClosure`; Dinur Proposition 6.5 and Lemma 6.3).
-/

namespace PCP.Dinur
section

open ConstraintGraph
open scoped BigOperators
open Matrix

namespace PoweringData

variable {V S : Type*} [Fintype V] [DecidableEq V]

/-! ## Step 1: the canonical base graph of `P` -/

/-- The **canonical base graph** of a `PoweringData P`: the constraint graph whose
edges are the *darts* of `P.toGraph` (both orientations of each undirected edge),
each carrying the per-pair constraint `P.rel`.  This is `BaseCase.ofSimpleGraph`
with `rel := P.rel` instead of the inequality relation: the constraint
graph `G` whose powering `P` describes. -/
noncomputable def baseGraph (P : PoweringData V S) : ConstraintGraph V S where
  edges :=
    (Finset.univ : Finset P.toGraph.Dart).val.map
      (fun d => { fst := d.fst, snd := d.snd, rel := P.rel d.fst d.snd })

/-- The number of edges of `baseGraph` is the number of darts of `P.toGraph`. -/
theorem numEdges_baseGraph (P : PoweringData V S) :
    P.baseGraph.numEdges = Fintype.card P.toGraph.Dart := by
  simp only [numEdges, baseGraph, Multiset.card_map]
  rfl

/-- The number of edges of `baseGraph` is `d · |V|` (the dart count of a
`d`-regular graph: `#darts = ∑_v degree v = ∑_v d = d·|V|`). -/
theorem numEdges_baseGraph_eq_card_mul (P : PoweringData V S) :
    P.baseGraph.numEdges = P.d * Fintype.card V := by
  rw [numEdges_baseGraph, P.toGraph.dart_card_eq_sum_degrees]
  have hdeg : ∀ v : V, P.toGraph.degree v = P.d := fun v => P.regular v
  rw [Finset.sum_congr rfl (fun v _ => hdeg v)]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]

/-- Membership in `baseGraph.edges`: an edge is a base-graph edge iff it is the
dart-labelled edge `⟨d.fst, d.snd, P.rel d.fst d.snd⟩` of some dart `d`. -/
theorem mem_baseGraph_edges_iff (P : PoweringData V S) (e : ConstraintEdge V S) :
    e ∈ P.baseGraph.edges ↔
      ∃ d : P.toGraph.Dart,
        ({ fst := d.fst, snd := d.snd, rel := P.rel d.fst d.snd } : ConstraintEdge V S) = e := by
  unfold baseGraph
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]

/-- An assignment `σ` satisfies the dart-labelled edge of `d` iff `(σ d.fst, σ d.snd)`
is accepted by `P.rel d.fst d.snd`. -/
theorem satisfiesEdge_baseGraph_iff (P : PoweringData V S) [DecidableEq S]
    (σ : Assignment V S) (d : P.toGraph.Dart) :
    SatisfiesEdge σ
        ({ fst := d.fst, snd := d.snd, rel := P.rel d.fst d.snd } : ConstraintEdge V S) ↔
      (σ d.fst, σ d.snd) ∈ P.rel d.fst d.snd := by
  simp [SatisfiesEdge]

/-- An assignment satisfies the canonical base graph iff it has `(σ u, σ v) ∈ P.rel u v` for every
ordered adjacent pair `(u, v)` of `P.toGraph`. -/
theorem satisfies_baseGraph_iff_rel (P : PoweringData V S) [DecidableEq S]
    (σ : Assignment V S) :
    P.baseGraph.Satisfies σ ↔
      ∀ x y : V, P.toGraph.Adj x y → (σ x, σ y) ∈ P.rel x y := by
  constructor
  · intro hσ x y hxy
    let d : P.toGraph.Dart := ⟨(x, y), hxy⟩
    have hed :
        ({ fst := d.fst, snd := d.snd, rel := P.rel d.fst d.snd } :
          ConstraintEdge V S) ∈ P.baseGraph.edges := by
      rw [P.mem_baseGraph_edges_iff]
      exact ⟨d, rfl⟩
    simpa [d] using (P.satisfiesEdge_baseGraph_iff σ d).mp (hσ _ hed)
  · intro hrel e he
    rw [P.mem_baseGraph_edges_iff] at he
    rcases he with ⟨d, rfl⟩
    exact (P.satisfiesEdge_baseGraph_iff σ d).mpr (hrel d.fst d.snd d.adj)

/-- If the canonical base graph of a `PoweringData` instance is satisfiable, then
the powered graph is satisfiable as well, expressed in `UNSAT = 0` form. -/
theorem UNSAT_power_eq_zero_of_baseGraph_UNSAT_eq_zero [Fintype S] [DecidableEq S] [Nonempty S]
    (P : PoweringData V S) (t : ℕ) (hbase : P.baseGraph.UNSAT = 0) :
    (P.power t).UNSAT = 0 := by
  rcases (UNSAT_eq_zero_iff_satisfiable P.baseGraph).mp hbase with ⟨σ, hσ⟩
  exact P.UNSAT_power_eq_zero_of_unsat_eq_zero t σ
    ((P.satisfies_baseGraph_iff_rel σ).mp hσ)

/-! ## Step 2: the `F` ↔ `ZiKernel` link

The rejecting edges of `baseGraph` under the popular-opinion assignment
`σ = popularOpinion sigmaTilde` are exactly the darts `(u,v)` with
`ZiKernel … u v = 1`.  This makes the rejecting fraction `ρ = rejectingEdgeFrac`
equal to the single-step `ZiKernel` average over darts, which is the `ρ` that
`expectZiZj_eq_rho_tailStat` produces as the first-edge weight. -/

variable [Fintype S] [DecidableEq S]

/-- `ZiKernel` is `{0,1}`-valued: `ZiKernel … a b < 2`. -/
theorem ziKernel_lt_two [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (a b : V) :
    P.ZiKernel t sigmaTilde a b < 2 := by
  rw [ZiKernel]
  dsimp only
  split <;> norm_num

/-- For a dart `d` of `P.toGraph`, the base-graph edge `⟨d.fst, d.snd, rel⟩` is
*rejected* by `σ = popularOpinion sigmaTilde` iff `ZiKernel … d.fst d.snd = 1`
(the `F`-membership indicator).  The `Adj` conjunct of `ZiKernel` is automatic for
a dart, so rejection (the `∉ rel` clause) is the only content. -/
theorem not_satisfiesEdge_baseGraph_iff_ziKernel [Nonempty S]
    (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (d : P.toGraph.Dart) :
    (¬ SatisfiesEdge (P.popularOpinion t sigmaTilde)
        ({ fst := d.fst, snd := d.snd, rel := P.rel d.fst d.snd } : ConstraintEdge V S)) ↔
      P.ZiKernel t sigmaTilde d.fst d.snd = 1 := by
  rw [satisfiesEdge_baseGraph_iff, ZiKernel, ite_eq_iff]
  constructor
  · intro hrej
    exact Or.inl ⟨⟨d.adj, hrej⟩, rfl⟩
  · rintro (⟨⟨_, hrej⟩, _⟩ | ⟨_, h01⟩)
    · exact hrej
    · exact absurd h01 (by norm_num)

/-- The per-dart indicator identity: the `{0,1}` indicator of "the base-graph edge
of `d` rejects `σ`" equals `ZiKernel … d.fst d.snd`. -/
theorem indicator_unsat_eq_ziKernel [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (d : P.toGraph.Dart) :
    (if ¬ SatisfiesEdge (P.popularOpinion t sigmaTilde)
        ({ fst := d.fst, snd := d.snd, rel := P.rel d.fst d.snd } : ConstraintEdge V S)
      then (1 : ℕ) else 0) =
      P.ZiKernel t sigmaTilde d.fst d.snd := by
  rw [ZiKernel]
  refine if_congr ?_ rfl rfl
  -- `¬sat ↔ (Adj ∧ ∉rel)`: `sat ↔ ∈rel`, so `¬sat ↔ ∉rel`; and `Adj` is `d.adj`.
  rw [satisfiesEdge_baseGraph_iff]
  constructor
  · intro hrej; exact ⟨d.adj, hrej⟩
  · intro h; exact h.2

/-- **Step 2 (`F`-count ↔ `ZiKernel` sum).**  The number of rejecting base-graph
edges `|F|` equals the sum of the single-step `F`-indicator `ZiKernel` over all
darts `(u,v)` of `P.toGraph`:

  `|unsatEdges baseGraph σ| = ∑_{d : Dart} ZiKernel … d.fst d.snd`. -/
theorem card_unsatEdges_baseGraph_eq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) :
    Multiset.card (P.baseGraph.unsatEdges (P.popularOpinion t sigmaTilde)) =
      ∑ d : P.toGraph.Dart, P.ZiKernel t sigmaTilde d.fst d.snd := by
  classical
  rw [ConstraintGraph.unsatEdges, baseGraph, ← Multiset.countP_eq_card_filter,
    Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  exact P.indicator_unsat_eq_ziKernel t sigmaTilde d

/-- **Step 2 (rejecting fraction as the single-step `ZiKernel` average).**  The
rejecting fraction `ρ = |F|/|E|` of the canonical base graph equals the average of
the single-step `F`-indicator `ZiKernel` over all darts:

  `rejectingEdgeFrac t σ̃ baseGraph = (∑_{d : Dart} ZiKernel … d.fst d.snd) / (d·|V|)`.

Thus the `ρ` of `expectZiZj_eq_rho_tailStat` (the first-edge `ZiKernel` weight) is the *same*
`ρ` as the rejecting fraction.  Proven from `card_unsatEdges_baseGraph_eq` and
`numEdges_baseGraph_eq_card_mul`. -/
theorem rejectingEdgeFrac_baseGraph_eq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) :
    P.rejectingEdgeFrac t sigmaTilde P.baseGraph =
      (∑ d : P.toGraph.Dart, (P.ZiKernel t sigmaTilde d.fst d.snd : ℝ)) /
        ((P.d * Fintype.card V : ℕ) : ℝ) := by
  unfold rejectingEdgeFrac rejectingEdges
  rw [card_unsatEdges_baseGraph_eq, numEdges_baseGraph_eq_card_mul, Nat.cast_sum]

/-! ## Step 3: the spectrum ↔ walk matrix identity (orientation doubling) -/

omit [Fintype S] [DecidableEq S]

/-- The underlying multiset of `baseGraph` is the dart `toProd` multiset: forgetting
the constraint relations, a base-graph edge is just an ordered adjacent pair, i.e.
the `toProd` of a dart. -/
theorem underlyingMultiset_baseGraph (P : PoweringData V S) :
    underlyingMultiset P.baseGraph =
      (Finset.univ : Finset P.toGraph.Dart).val.map SimpleGraph.Dart.toProd := by
  unfold underlyingMultiset baseGraph
  rw [Multiset.map_map]
  rfl

/-- **Dart-count of an ordered pair.**  The number of base-graph edges oriented
`i → j` (i.e. the `(i,j)`-count of the underlying multiset) is `1` if `i,j` are
adjacent in `P.toGraph` and `0` otherwise: each ordered adjacent pair is the
`toProd` of exactly one dart. -/
theorem count_underlyingMultiset_baseGraph (P : PoweringData V S) (i j : V) :
    Multiset.count (i, j) (underlyingMultiset P.baseGraph) =
      if P.toGraph.Adj i j then 1 else 0 := by
  classical
  rw [underlyingMultiset_baseGraph, Multiset.count_map]
  by_cases hadj : P.toGraph.Adj i j
  · -- exactly one dart has `toProd = (i,j)`: the dart `⟨(i,j), hadj⟩`.
    rw [ite_eq_left hadj]
    rw [show ((Finset.univ : Finset P.toGraph.Dart).val.filter
        (fun d => (i, j) = d.toProd)) = {(⟨(i, j), hadj⟩ : P.toGraph.Dart)} from ?_]
    · rfl
    · refine Multiset.ext.mpr fun d => ?_
      rw [Multiset.count_filter]
      by_cases hd : d = ⟨(i, j), hadj⟩
      · subst hd
        simp
      · rw [ite_eq_right ?_, Multiset.count_singleton, ite_eq_right (by simpa using hd)]
        intro htp
        exact hd (SimpleGraph.Dart.ext _ _ htp.symm)
  · -- no dart has `toProd = (i,j)` since `(i,j)` is not adjacent.
    rw [ite_eq_right hadj]
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro d _ htp
    have hfst : i = d.fst := congrArg Prod.fst htp
    have hsnd : j = d.snd := congrArg Prod.snd htp
    exact hadj (hfst ▸ hsnd ▸ d.adj)

/-- **`adjCount baseGraph i j = if Adj i j then 2 else 0`.**  Both orientations of
an undirected edge are present (the dart doubling), so `adjCount = count(i,j) +
count(j,i) = 2·[Adj i j]`. -/
theorem adjCount_baseGraph (P : PoweringData V S) (i j : V) :
    P.baseGraph.adjCount i j = if P.toGraph.Adj i j then 2 else 0 := by
  unfold adjCount
  rw [count_underlyingMultiset_baseGraph, count_underlyingMultiset_baseGraph]
  by_cases hadj : P.toGraph.Adj i j
  · have hadj' : P.toGraph.Adj j i := hadj.symm
    simp [hadj, hadj']
  · have hadj' : ¬ P.toGraph.Adj j i := fun h => hadj h.symm
    simp [hadj, hadj']

/-- **Step 3 (matrix identity).**  The base graph's adjacency
matrix is *twice* the simple walk graph's adjacency matrix:
`adjCountMatrix baseGraph = 2 • (toGraph.adjMatrix ℝ)`.  Each undirected edge gives
two darts, so `adjCount = count(i,j) + count(j,i) = 2·[Adj i j]`.

Consequently the `d`-regular walk transition is
`normalizedAdj baseGraph (2d) = (1/(2d))·adjCountMatrix = (1/d)·adjMatrix`.  So
applying `randomWalkDecay_prob_le` requires the degree parameter `2d` (not `d`), and
the eigenvalues are those of `adjCountMatrix baseGraph = 2·(adjMatrix spectrum)`. -/
theorem adjCountMatrix_baseGraph_eq (P : PoweringData V S) :
    P.baseGraph.adjCountMatrix = (2 : ℝ) • (P.toGraph.adjMatrix ℝ) := by
  ext i j
  rw [adjCountMatrix, Matrix.of_apply, Matrix.smul_apply, SimpleGraph.adjMatrix_apply,
    smul_eq_mul, adjCount_baseGraph]
  by_cases hadj : P.toGraph.Adj i j
  · rw [ite_eq_left hadj, ite_eq_left hadj]; norm_num
  · rw [ite_eq_right hadj, ite_eq_right hadj]; norm_num

/-- **`baseGraph` is `2d`-regular-with-loops.**  Summing `adjCount baseGraph i j`
over `j` gives `2 · degree i = 2d` (each undirected incident edge contributes `2`
to the row sum, matching the self-loop double-count convention of `adjCount`).
This is the degree parameter for `normalizedAdj`/`randomWalkDecay_prob_le`. -/
theorem isRegularWithLoops_baseGraph_two_mul (P : PoweringData V S) :
    P.baseGraph.IsRegularWithLoops (2 * P.d) := by
  classical
  intro i
  have hsum : (∑ j : V, P.baseGraph.adjCount i j) =
      ∑ j : V, (if P.toGraph.Adj i j then 2 else 0) := by
    exact Finset.sum_congr rfl fun j _ => P.adjCount_baseGraph i j
  rw [hsum]
  -- ∑ if Adj then 2 else 0 = 2 · ∑ if Adj then 1 else 0 = 2 · degree i = 2d.
  have h2 : (∑ j : V, (if P.toGraph.Adj i j then (2 : ℕ) else 0)) =
      2 * ∑ j : V, (if P.toGraph.Adj i j then (1 : ℕ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : P.toGraph.Adj i j <;> simp [hj]
  rw [h2]
  have hfilt : (Finset.univ.filter fun j => P.toGraph.Adj i j) = P.toGraph.neighborFinset i := by
    ext j
    simp [SimpleGraph.mem_neighborFinset]
  have hdeg : (∑ j : V, (if P.toGraph.Adj i j then (1 : ℕ) else 0)) = P.toGraph.degree i := by
    rw [Finset.sum_boole, hfilt, SimpleGraph.card_neighborFinset_eq_degree, Nat.cast_id]
  rw [hdeg, P.regular i]

/-! ## The `d`-regular walk operator

The `2d`-regular-with-loops base graph yields, via `adjCountMatrix_baseGraph_eq`,
the `d`-regular walk transition `(1/d)·adjMatrix`: the orientation-doubling
factor `2` of `adjCountMatrix` cancels the doubled degree parameter `2d`.  This is
the operator to which the spectral bound for the cross terms applies
`randomWalkDecay_prob_le`. -/

/-- **The base-graph normalized operator at degree `2d` is the `d`-regular
walk operator `(1/d)·adjMatrix`.**  By `adjCountMatrix_baseGraph_eq`
(`adjCountMatrix baseGraph = 2 • adjMatrix`) and linearity of `toEuclideanLin`,
`normalizedAdj baseGraph (2d) = (2d)⁻¹ • (2 • toEuclideanLin adjMatrix)
= d⁻¹ • toEuclideanLin adjMatrix` (for `d > 0`).

This reconciles the two conventions of Step 3: applying
`randomWalkDecay_prob_le` requires the degree parameter `2d`, but the resulting
operator is exactly the `d`-regular walk `(1/d)·A` whose iterate powers
count walks (`adjMatrix_pow_mulVec_apply`). -/
theorem normalizedAdj_baseGraph_two_mul (P : PoweringData V S) (hd : 0 < P.d) :
    normalizedAdj P.baseGraph (2 * P.d) =
      ((P.d : ℝ)⁻¹) • Matrix.toEuclideanLin (P.toGraph.adjMatrix ℝ) := by
  unfold normalizedAdj
  rw [adjCountMatrix_baseGraph_eq, map_smul]
  -- `(2d)⁻¹ • (2 • toEuclideanLin A) = d⁻¹ • toEuclideanLin A`.
  rw [smul_smul]
  congr 1
  have hdne : (P.d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp

end PoweringData

end
end PCP.Dinur
