import Expanders.ZigZag.Dinur.ExpanderSupply

/-!
# Balanced vertex quotients: size-padding the RVW expander family

Dinur's `EdgeExpanderSupply` asks, for every `n`, for a `d'`-regular
edge expander on `Fin n`.  The Reingold–Vadhan–Wigderson (RVW) construction gives expanders
only at the sizes `N = (D⁴)^{t+1}` (`Expanders.ZigZag.rvwGraphFin`).  This file builds the
balanced vertex quotient that turns a size-`N` expander into a graph on `Fin n` for any
`n ≤ N`, by collapsing vertices along the residue map `i ↦ i % n` and then
regularizing with per-vertex self-loops.

## Main results

* Quotient cuts: `cutEdgeCount_mapVertices_eq` — the cut of a quotient graph equals the
  cut of the *preimage* under the (possibly non-injective) vertex map `f`.
* Self-loops: `addSelfLoopsBy` adds `c v` self-loops at each vertex `v`; it preserves every
  cut count (`cutEdgeCount_addSelfLoopsBy`) and raises the degree by `2·c v`
  (`degree_addSelfLoopsBy`).  The quotient degree of a `d`-regular graph is `|fiber|·d`
  (`degree_mapVertices_eq_fiber_card_mul`).
* Balanced fibers: `balancedSurj` is the residue surjection `Fin N → Fin n` (`i ↦ i % n`),
  surjective for `n ≤ N`, with fiber cardinalities between `N/n` and `N/n + 1`.
* The padded quotient `ConstraintGraph.paddedQuotient`: its cut counts are the preimage cut
  counts, and it is `d'`-regular when the loop counts make every degree `d'`
  (`paddedQuotient_regular`; such loop counts exist under a parity condition,
  `exists_loopCount_of_even`).
* Expansion: `le_edgeExpansion_of_forall_cut` bounds `edgeExpansion` cut by cut.  The
  expansion bound is applied to the smaller of a preimage cut and its complement
  (`cutEdgeCount_compl`), so the preimage itself need not have size at most `N/2`.
* The padded RVW graphs `paddedGraph`, with `paddedGraph_regular` and
  `paddedGraph_expansion_ge`, for a member chosen by `padStep`.

The expansion bound `paddedGraph_expansion_ge` takes a lower bound `hexp` on the edge
expansion of the base RVW member as a hypothesis.  `Expanders.ZigZag.Regularize` uses the
quotient lemmas of this file, with the smallest RVW member of size at least `n`, to build
Dinur's edge-expander supply.
-/

open scoped BigOperators

namespace Expanders.ZigZag

open PCP.Dinur PCP.Dinur.ConstraintGraph

namespace ConstraintGraph

variable {V W S : Type*}

/-! ## Quotient cuts pull back to preimage cuts -/

section CutCorrespondence

variable [DecidableEq V] [DecidableEq W] [Fintype V]

/-- **The cut-correspondence lemma.**  For a general vertex map `f : V → W`
(non-injective allowed), the crossing-edge count of a cut `X ⊆ W` of the quotient
`mapVertices f G` equals the crossing-edge count of the *preimage cut*
`f⁻¹(X) = {v | f v ∈ X}` of `G`.  A quotient edge crosses `X` iff the original
edge crosses the preimage of `X`. -/
theorem cutEdgeCount_mapVertices_eq (f : V → W) (G : ConstraintGraph V S)
    (X : Finset W) :
    (mapVertices f G).cutEdgeCount X =
      G.cutEdgeCount (Finset.univ.filter (fun v => f v ∈ X)) := by
  unfold cutEdgeCount
  rw [underlyingMultiset_mapVertices, Multiset.filter_map, Multiset.card_map]
  apply congrArg Multiset.card
  apply Multiset.filter_congr
  intro p _
  have hmem : ∀ v : V, (v ∈ Finset.univ.filter (fun v => f v ∈ X)) ↔ f v ∈ X := by
    intro v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [Function.comp, hmem]

end CutCorrespondence

/-! ## Per-vertex self-loop regularization

`mapVertices (balancedSurj …) G` has vertex degree `|fiber|·d`, varying across
vertices.  To reach an exact uniform degree we add a varying number
of self-loops `c v` at each vertex `v`.  Self-loops never cross any cut, so this leaves
`cutEdgeCount` (hence `edgeExpansion`) unchanged, while raising the degree of
each vertex `v` by `2·c v` (`adjCount` counts a self-loop twice). -/

section SelfLoops

variable [Fintype S] [DecidableEq S]

/-- The constraint edge that is a self-loop at `v` carrying the trivial (always
satisfied) constraint `Finset.univ : Finset (S × S)` (every alphabet pair is
accepted).  The choice of constraint is immaterial to cut/expansion analysis,
which depends only on the endpoints; the always-satisfied constraint matches
Dinur's `addSelfLoops` (so unsat is never increased). -/
def selfLoopEdge (S : Type*) [Fintype S] [DecidableEq S] (v : V) :
    ConstraintEdge V S :=
  { fst := v, snd := v, rel := (Finset.univ : Finset (S × S)) }

/-- **Per-vertex self-loop padding.**  Add `c v` self-loops at every vertex `v`.
This is the varying-multiplicity generalization of `addSelfLoops` (which is the
constant `c ≡ 1` case). -/
def addSelfLoopsBy [Fintype V] (G : ConstraintGraph V S) (c : V → ℕ) :
    ConstraintGraph V S where
  edges := G.edges +
    (Finset.univ : Finset V).val.bind
      (fun v => Multiset.replicate (c v) (selfLoopEdge S v))

variable [DecidableEq V] [Fintype V]

omit [DecidableEq V] in
/-- The underlying multiset of `addSelfLoopsBy G c` is `underlyingMultiset G`
plus, for each vertex `v`, `c v` copies of the diagonal pair `(v, v)`. -/
theorem underlyingMultiset_addSelfLoopsBy (G : ConstraintGraph V S) (c : V → ℕ) :
    underlyingMultiset (addSelfLoopsBy G c) =
      underlyingMultiset G +
        (Finset.univ : Finset V).val.bind
          (fun v => Multiset.replicate (c v) (v, v)) := by
  unfold underlyingMultiset addSelfLoopsBy
  rw [Multiset.map_add]
  congr 1
  rw [Multiset.map_bind]
  apply congrArg
  funext v
  rw [Multiset.map_replicate]
  rfl

omit [DecidableEq V] [Fintype V] in
/-- A diagonal pair `(v, v)` is never a cut edge: both disjuncts of the crossing
predicate require `v ∈ X ∧ v ∉ X`. -/
theorem diag_not_cut (X : Finset V) (v : V) :
    ¬ ((v ∈ X ∧ v ∉ X) ∨ (v ∉ X ∧ v ∈ X)) := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact h2 h1
  · exact h1 h2

/-- **Cut invariance of self-loop padding.**  Adding any number of
per-vertex self-loops does not change the crossing-edge count of any cut: the
added pairs are all diagonal `(v, v)` and diagonals never cross. -/
theorem cutEdgeCount_addSelfLoopsBy (G : ConstraintGraph V S) (c : V → ℕ)
    (X : Finset V) :
    (addSelfLoopsBy G c).cutEdgeCount X = G.cutEdgeCount X := by
  unfold cutEdgeCount
  rw [underlyingMultiset_addSelfLoopsBy, Multiset.filter_add]
  have hzero :
      (((Finset.univ : Finset V).val.bind
          (fun v => Multiset.replicate (c v) (v, v))).filter
        (fun p => (p.1 ∈ X ∧ p.2 ∉ X) ∨ (p.1 ∉ X ∧ p.2 ∈ X))) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro p hp
    rw [Multiset.mem_bind] at hp
    obtain ⟨v, _, hv⟩ := hp
    rw [Multiset.mem_replicate] at hv
    rw [hv.2]
    exact diag_not_cut X v
  rw [hzero, add_zero]

end SelfLoops

/-! ## The per-vertex degree of a vertex quotient

The incidence degree `∑_j adjCount i j` of vertex `i` in the quotient
`mapVertices f G` equals the total incidence degree of the *fiber* `f⁻¹(i)` in
`G`.  When `G` is `d`-regular this is exactly `|f⁻¹(i)|·d`. -/

section Degree

variable [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]

/-- For a multiset of pairs over a finite type, summing the `count (i, j)` over all
`j` gives the number of pairs whose first coordinate is `i`. -/
theorem sum_count_fst_eq (M : Multiset (W × W)) (i : W) :
    (∑ j : W, Multiset.count (i, j) M) =
      Multiset.card (M.filter (fun p => p.1 = i)) := by
  have key : Multiset.card (M.filter (fun p => p.1 = i)) =
      ∑ p : W × W, (if p.1 = i then Multiset.count p M else 0) := by
    rw [← Multiset.sum_count_eq_card (s := Finset.univ)
        (m := M.filter (fun p => p.1 = i)) (by intro a _; exact Finset.mem_univ a)]
    exact Finset.sum_congr rfl (fun p _ => Multiset.count_filter)
  rw [key, Fintype.sum_prod_type]
  rw [eq_comm, Finset.sum_eq_single i]
  · simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    simp [ha]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- For a multiset of pairs over a finite type, summing the `count (j, i)` over all
`j` gives the number of pairs whose second coordinate is `i`. -/
theorem sum_count_snd_eq (M : Multiset (W × W)) (i : W) :
    (∑ j : W, Multiset.count (j, i) M) =
      Multiset.card (M.filter (fun p => p.2 = i)) := by
  have key : Multiset.card (M.filter (fun p => p.2 = i)) =
      ∑ p : W × W, (if p.2 = i then Multiset.count p M else 0) := by
    rw [← Multiset.sum_count_eq_card (s := Finset.univ)
        (m := M.filter (fun p => p.2 = i)) (by intro a _; exact Finset.mem_univ a)]
    exact Finset.sum_congr rfl (fun p _ => Multiset.count_filter)
  rw [key, Fintype.sum_prod_type_right]
  rw [eq_comm, Finset.sum_eq_single i]
  · simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    simp [ha]
  · intro h; exact absurd (Finset.mem_univ i) h

omit [DecidableEq V] [Fintype V] in
/-- The incidence degree of `i` in `mapVertices f G` as a sum of two filtered
multiset cardinalities of the *original* underlying multiset: the edges whose
`f`-image of the first (resp. second) endpoint is `i`. -/
theorem degree_mapVertices_eq_filter (f : V → W) (G : ConstraintGraph V S) (i : W) :
    (∑ j : W, (mapVertices f G).adjCount i j) =
      Multiset.card ((underlyingMultiset G).filter (fun p => f p.1 = i)) +
        Multiset.card ((underlyingMultiset G).filter (fun p => f p.2 = i)) := by
  unfold adjCount
  rw [Finset.sum_add_distrib, sum_count_fst_eq, sum_count_snd_eq,
    underlyingMultiset_mapVertices]
  congr 1
  · rw [Multiset.filter_map, Multiset.card_map]
    rfl
  · rw [Multiset.filter_map, Multiset.card_map]
    rfl

/-- The incidence degree of `i` in `G` (over the original vertex type), as a sum
of two filtered cardinalities. -/
theorem degree_eq_filter (G : ConstraintGraph V S) (u : V) :
    (∑ j : V, G.adjCount u j) =
      Multiset.card ((underlyingMultiset G).filter (fun p => p.1 = u)) +
        Multiset.card ((underlyingMultiset G).filter (fun p => p.2 = u)) := by
  unfold adjCount
  rw [Finset.sum_add_distrib, sum_count_fst_eq, sum_count_snd_eq]

/-- The card of a filtered multiset over a finite type, as a count-weighted sum
over the universe of pairs. -/
theorem card_filter_eq_sum_count (M : Multiset (V × V)) (Q : V × V → Prop)
    [DecidablePred Q] :
    Multiset.card (M.filter Q) =
      ∑ p : V × V, (if Q p then Multiset.count p M else 0) := by
  rw [← Multiset.sum_count_eq_card (s := Finset.univ)
      (m := M.filter Q) (by intro a _; exact Finset.mem_univ a)]
  exact Finset.sum_congr rfl (fun p _ => Multiset.count_filter)

omit [Fintype W] in
/-- **Regrouping a "first-endpoint-in-fiber" filter** as a sum over the fiber of
"first-endpoint-equals-`u`" filters.  This is the multiset double-counting that
distributes the quotient incidence over the fiber. -/
theorem card_filter_fst_fiber (f : V → W) (M : Multiset (V × V)) (i : W) :
    Multiset.card (M.filter (fun p => f p.1 = i)) =
      ∑ u ∈ (Finset.univ.filter (fun u => f u = i)),
        Multiset.card (M.filter (fun p => p.1 = u)) := by
  rw [card_filter_eq_sum_count]
  simp_rw [card_filter_eq_sum_count]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp_rw [eq_comm (a := p.1)]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

omit [Fintype W] in
/-- The analogous regrouping for the second endpoint. -/
theorem card_filter_snd_fiber (f : V → W) (M : Multiset (V × V)) (i : W) :
    Multiset.card (M.filter (fun p => f p.2 = i)) =
      ∑ u ∈ (Finset.univ.filter (fun u => f u = i)),
        Multiset.card (M.filter (fun p => p.2 = u)) := by
  rw [card_filter_eq_sum_count]
  simp_rw [card_filter_eq_sum_count]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp_rw [eq_comm (a := p.2)]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- **The per-vertex degree of a vertex quotient is the fiber's total
degree.**  The incidence degree of `i` in `mapVertices f G` equals the sum over
the fiber `f⁻¹(i)` of the incidence degrees in `G`. -/
theorem degree_mapVertices_eq_fiber_sum (f : V → W) (G : ConstraintGraph V S)
    (i : W) :
    (∑ j : W, (mapVertices f G).adjCount i j) =
      ∑ u ∈ (Finset.univ.filter (fun u => f u = i)), (∑ j : V, G.adjCount u j) := by
  rw [degree_mapVertices_eq_filter]
  rw [card_filter_fst_fiber, card_filter_snd_fiber, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [degree_eq_filter]

/-- **The quotient degree of a `d`-regular graph is `|fiber|·d`.**  When `G` is
`d`-regular, every vertex `i` of `mapVertices f G` has incidence degree
`|f⁻¹(i)|·d`. -/
theorem degree_mapVertices_eq_fiber_card_mul (f : V → W) (G : ConstraintGraph V S)
    {d : ℕ} (hreg : G.IsRegularWithLoops d) (i : W) :
    (∑ j : W, (mapVertices f G).adjCount i j) =
      (Finset.univ.filter (fun u => f u = i)).card * d := by
  rw [degree_mapVertices_eq_fiber_sum]
  rw [Finset.sum_congr rfl (fun u _ => hreg u), Finset.sum_const, smul_eq_mul]

/-- The number of diagonal pairs with first (or second) coordinate `i` in the
self-loop block is exactly `c i` (each vertex `v` contributes `c v` copies of
`(v, v)`, only `v = i` matches). -/
theorem card_selfLoopBlock_filter (c : V → ℕ) (i : V)
    (sel : V × V → Prop) [DecidablePred sel] (hsel : ∀ v, sel (v, v) ↔ v = i) :
    Multiset.card
      (((Finset.univ : Finset V).val.bind
        (fun v => Multiset.replicate (c v) ((v, v) : V × V))).filter sel) = c i := by
  rw [Multiset.filter_bind, Multiset.card_bind]
  rw [Multiset.map_congr rfl (g := fun v => if v = i then c v else 0)]
  · rw [← Finset.sum_eq_multiset_sum]
    rw [Finset.sum_ite_eq' Finset.univ i (fun v => c v)]
    simp
  · intro v _
    simp only [Function.comp]
    by_cases h : sel (v, v)
    · rw [Multiset.filter_eq_self.mpr (by
        intro x hx; rw [Multiset.eq_of_mem_replicate hx]; exact h)]
      rw [Multiset.card_replicate, ite_eq_left ((hsel v).mp h)]
    · rw [Multiset.filter_eq_nil.mpr (by
        intro x hx; rw [Multiset.eq_of_mem_replicate hx]; exact h)]
      rw [Multiset.card_zero, ite_eq_right (fun he => h ((hsel v).mpr he))]

variable [Fintype S] [DecidableEq S]

/-- **The degree of `addSelfLoopsBy G c` at `i` is the original degree plus
`2·c i`**: each added loop at `i` contributes `1` to both the first- and
second-coordinate incidence. -/
theorem degree_addSelfLoopsBy (G : ConstraintGraph V S) (c : V → ℕ) (i : V) :
    (∑ j : V, (addSelfLoopsBy G c).adjCount i j) =
      (∑ j : V, G.adjCount i j) + 2 * c i := by
  rw [degree_eq_filter, degree_eq_filter, underlyingMultiset_addSelfLoopsBy]
  rw [Multiset.filter_add, Multiset.filter_add, Multiset.card_add, Multiset.card_add]
  rw [card_selfLoopBlock_filter c i (fun p => p.1 = i) (by intro v; rfl)]
  rw [card_selfLoopBlock_filter c i (fun p => p.2 = i) (by intro v; rfl)]
  ring

end Degree

end ConstraintGraph

/-! ## The balanced residue surjection `Fin N → Fin n` -/

section BalancedSurj

/-- The **balanced residue surjection** `Fin N → Fin n`, `i ↦ i % n`. -/
def balancedSurj (N n : ℕ) (hn : 0 < n) : Fin N → Fin n :=
  fun i => ⟨i.val % n, Nat.mod_lt _ hn⟩

@[simp] theorem balancedSurj_val (N n : ℕ) (hn : 0 < n) (i : Fin N) :
    (balancedSurj N n hn i).val = i.val % n := rfl

/-- The balanced surjection is surjective when `n ≤ N` (every residue class has a
representative `< N`, namely the residue itself). -/
theorem balancedSurj_surjective (N n : ℕ) (hn : 0 < n) (hnN : n ≤ N) :
    Function.Surjective (balancedSurj N n hn) := by
  intro j
  have hjN : j.val < N := lt_of_lt_of_le j.isLt hnN
  refine ⟨⟨j.val, hjN⟩, ?_⟩
  apply Fin.ext
  simp only [balancedSurj_val]
  exact Nat.mod_eq_of_lt j.isLt

end BalancedSurj

/-! ### Fiber-cardinality bounds for `balancedSurj` -/

section FiberBounds

/-- Membership in a `balancedSurj` fiber as a residue condition. -/
theorem mem_balancedSurj_fiber (N n : ℕ) (hn : 0 < n) (j : Fin n) (i : Fin N) :
    (i ∈ (Finset.univ : Finset (Fin N)).filter
        (fun i => balancedSurj N n hn i = j)) ↔ i.val % n = j.val := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; rw [← h]; rfl
  · intro h; apply Fin.ext; simpa using h

/-- The cardinality of the `balancedSurj` fiber over `j` is the number of `k < N` with
`k % n = j.val`. -/
theorem balancedSurj_fiber_card_eq (N n : ℕ) (hn : 0 < n) (j : Fin n) :
    ((Finset.univ : Finset (Fin N)).filter
        (fun i => balancedSurj N n hn i = j)).card =
      ((Finset.range N).filter (fun k => k % n = j.val)).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_coe]
  apply Fintype.card_congr
  refine
    { toFun := fun x => ⟨x.1.val, ?_⟩
      invFun := fun y => ⟨⟨y.1, ?_⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have := x.2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr x.1.isLt, ?_⟩
    have hx : balancedSurj N n hn x.1 = j := x.2
    have : (balancedSurj N n hn x.1).val = j.val := by rw [hx]
    simpa using this
  · have := y.2; rw [Finset.mem_filter, Finset.mem_range] at this; exact this.1
  · have := y.2; rw [Finset.mem_filter] at this
    apply Fin.ext; simpa using this.2
  · intro x; rfl
  · intro y; rfl

/-- The residue filter on `Finset.range N` rewritten via `Nat.ModEq` (so that
`Nat.count_modEq_card` applies): `k % n = j.val ↔ k ≡ j.val [MOD n]`, using
`j.val < n ⟹ j.val % n = j.val`. -/
theorem range_filter_mod_eq_count (N n : ℕ) (j : Fin n) :
    ((Finset.range N).filter (fun k => k % n = j.val)).card =
      Nat.count (fun x => x ≡ j.val [MOD n]) N := by
  rw [Nat.count_eq_card_filter_range]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro k _
  unfold Nat.ModEq
  rw [Nat.mod_eq_of_lt j.isLt]

/-- **Exact fiber cardinality.**  The `balancedSurj` fiber over `j` has
cardinality `N/n + (1 if j.val < N % n else 0)`, via `Nat.count_modEq_card`. -/
theorem balancedSurj_fiber_card (N n : ℕ) (hn : 0 < n) (j : Fin n) :
    ((Finset.univ : Finset (Fin N)).filter
        (fun i => balancedSurj N n hn i = j)).card =
      N / n + (if j.val < N % n then 1 else 0) := by
  rw [balancedSurj_fiber_card_eq, range_filter_mod_eq_count N n j,
    Nat.count_modEq_card N hn j.val, Nat.mod_eq_of_lt j.isLt]

/-- `N/n ≤ |fiber j|`:  the floor lower bound on fiber cardinality. -/
theorem balancedSurj_fiber_card_lower (N n : ℕ) (hn : 0 < n) (j : Fin n) :
    N / n ≤ ((Finset.univ : Finset (Fin N)).filter
        (fun i => balancedSurj N n hn i = j)).card := by
  rw [balancedSurj_fiber_card N n hn j]; omega

/-- `|fiber j| ≤ N/n + 1`:  the ceiling upper bound on fiber cardinality. -/
theorem balancedSurj_fiber_card_upper (N n : ℕ) (hn : 0 < n) (j : Fin n) :
    ((Finset.univ : Finset (Fin N)).filter
        (fun i => balancedSurj N n hn i = j)).card ≤ N / n + 1 := by
  rw [balancedSurj_fiber_card N n hn j]; split <;> omega

/-- The preimage `{i : Fin N | balancedSurj i ∈ S}` decomposes as the disjoint
union of the fibers over `j ∈ S`, hence its card is `∑_{j ∈ S} |fiber j|`. -/
theorem card_balancedSurj_preimage (N n : ℕ) (hn : 0 < n) (S : Finset (Fin n)) :
    ((Finset.univ : Finset (Fin N)).filter
        (fun i => balancedSurj N n hn i ∈ S)).card =
      ∑ j ∈ S, ((Finset.univ : Finset (Fin N)).filter
        (fun i => balancedSurj N n hn i = j)).card := by
  rw [← Finset.card_biUnion]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro h; exact ⟨balancedSurj N n hn i, h, rfl⟩
    · rintro ⟨j, hj, hij⟩; rwa [hij]
  · intro a _ b _ hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi hi'
    rw [Finset.mem_filter] at hi hi'
    exact hab (hi.2 ▸ hi'.2)

/-- **Lower bound on the preimage cardinality.**
`|preimage(S)| ≥ |S|·⌊N/n⌋`, from the per-fiber lower bound `⌊N/n⌋ ≤ |fiber j|`. -/
theorem card_balancedSurj_preimage_lower (N n : ℕ) (hn : 0 < n) (S : Finset (Fin n)) :
    S.card * (N / n) ≤
      ((Finset.univ : Finset (Fin N)).filter
        (fun i => balancedSurj N n hn i ∈ S)).card := by
  rw [card_balancedSurj_preimage N n hn S]
  calc S.card * (N / n) = ∑ _j ∈ S, (N / n) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ j ∈ S, ((Finset.univ : Finset (Fin N)).filter
          (fun i => balancedSurj N n hn i = j)).card :=
        Finset.sum_le_sum (fun j _ => balancedSurj_fiber_card_lower N n hn j)

/-- **Upper bound on the preimage cardinality.**
`|preimage(S)| ≤ |S|·(⌊N/n⌋ + 1)`, from the per-fiber upper bound. -/
theorem card_balancedSurj_preimage_upper (N n : ℕ) (hn : 0 < n) (S : Finset (Fin n)) :
    ((Finset.univ : Finset (Fin N)).filter
        (fun i => balancedSurj N n hn i ∈ S)).card ≤
      S.card * (N / n + 1) := by
  rw [card_balancedSurj_preimage N n hn S]
  calc ∑ j ∈ S, ((Finset.univ : Finset (Fin N)).filter
          (fun i => balancedSurj N n hn i = j)).card
      ≤ ∑ _j ∈ S, (N / n + 1) :=
        Finset.sum_le_sum (fun j _ => balancedSurj_fiber_card_upper N n hn j)
    _ = S.card * (N / n + 1) := by rw [Finset.sum_const, smul_eq_mul]

end FiberBounds

/-! ## The padded quotient: cut counts, regularity and expansion

* `paddedQuotient` — the balanced quotient followed by self-loop padding.
* `paddedQuotient_cutEdgeCount` — its cut count equals the preimage cut count of
  the base graph.
* `paddedQuotient_regular` — exact `d'`-regularity, given loop
  counts `c` that make every degree `d'`; `exists_loopCount_of_even` constructs
  such a `c` under a parity condition.
-/

namespace ConstraintGraph

open ZigZag.ConstraintGraph

variable {V W S : Type*} [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]
  [Fintype S] [DecidableEq S]

/-- **The padded balanced quotient.**  Collapse `G`'s vertices along `f`, then add
`c i` self-loops at each quotient vertex `i`.  Cut counts are preserved
(`paddedQuotient_cutEdgeCount`); the loops adjust the degrees. -/
noncomputable def paddedQuotient (f : V → W) (G : ConstraintGraph V S) (c : W → ℕ) :
    ConstraintGraph W S :=
  addSelfLoopsBy (mapVertices f G) c

/-- **Cut count of the padded quotient = preimage cut count.**  Self-loops never
cross (`cutEdgeCount_addSelfLoopsBy`), and the quotient cut pulls back to the preimage cut
(`cutEdgeCount_mapVertices_eq`). -/
theorem paddedQuotient_cutEdgeCount (f : V → W) (G : ConstraintGraph V S)
    (c : W → ℕ) (X : Finset W) :
    (paddedQuotient f G c).cutEdgeCount X =
      G.cutEdgeCount (Finset.univ.filter (fun v => f v ∈ X)) := by
  unfold paddedQuotient
  rw [cutEdgeCount_addSelfLoopsBy, cutEdgeCount_mapVertices_eq]

/-- **Exact `d'`-regularity of the padded quotient**: if `G` is `d`-regular and
`|f⁻¹(i)|·d + 2·c i = d'` for every `i` (hypothesis `hc`), then `paddedQuotient f G c` is
`d'`-regular. -/
theorem paddedQuotient_regular (f : V → W) (G : ConstraintGraph V S) {d d' : ℕ}
    (hreg : G.IsRegularWithLoops d) (c : W → ℕ)
    (hc : ∀ i, (Finset.univ.filter (fun u => f u = i)).card * d + 2 * c i = d') :
    (paddedQuotient f G c).IsRegularWithLoops d' := by
  intro i
  unfold paddedQuotient
  rw [degree_addSelfLoopsBy, degree_mapVertices_eq_fiber_card_mul f G hreg i]
  exact hc i

omit [DecidableEq V] [Fintype W] in
/-- **Existence of the parity-fixing loop count.**  If every fiber's
`d`-degree is `≤ d'` and has the same parity as `d'`, the half-slack loop count
`c i = (d' − |f⁻¹(i)|·d)/2` satisfies the hypothesis of `paddedQuotient_regular`. -/
theorem exists_loopCount_of_even (f : V → W) {d d' : ℕ}
    (hfib : ∀ i : W, (Finset.univ.filter (fun u => f u = i)).card * d ≤ d')
    (hpar : ∀ i : W, (Finset.univ.filter (fun u => f u = i)).card * d % 2 = d' % 2) :
    ∃ c : W → ℕ,
      ∀ i, (Finset.univ.filter (fun u => f u = i)).card * d + 2 * c i = d' := by
  refine ⟨fun i => (d' - (Finset.univ.filter (fun u => f u = i)).card * d) / 2, ?_⟩
  intro i
  simp only
  have hle := hfib i
  have hpe := hpar i
  -- `d' - deg` is even and nonneg, so `deg + 2·((d'-deg)/2) = d'`.
  omega

/-! ### Lower bounds on edge expansion -/

omit [Fintype S] [DecidableEq S] in
/-- `edgeExpansion G ≤ cutEdgeCount G P / |P|` for any admissible nonempty cut `P`
(the `inf'_le` direction).  Combined with `h ≤ edgeExpansion`, this gives the
crossing-edge lower bound `h·|P| ≤ cutEdgeCount G P`. -/
theorem edgeExpansion_le_cutRatio (G : ConstraintGraph W S) (P : Finset W)
    (hne : P.Nonempty) (hadm : 2 * P.card ≤ Fintype.card W) :
    G.edgeExpansion ≤ (G.cutEdgeCount P : ℝ) / P.card :=
  edgeExpansion_le_of_admissible_cut G P hne hadm _ (le_refl _)

omit [Fintype S] [DecidableEq S] in
/-- **The crossing-edge lower bound** for an admissible preimage cut: if
`h ≤ edgeExpansion G` and `P` is admissible+nonempty, then
`h·|P| ≤ cutEdgeCount G P`. -/
theorem cutEdgeCount_ge_of_expansion (G : ConstraintGraph W S) {h : ℝ}
    (hexp : h ≤ G.edgeExpansion) (P : Finset W) (hne : P.Nonempty)
    (hadm : 2 * P.card ≤ Fintype.card W) :
    h * P.card ≤ (G.cutEdgeCount P : ℝ) := by
  have hPpos : (0 : ℝ) < P.card := by
    exact_mod_cast Finset.card_pos.mpr hne
  have hle : h ≤ (G.cutEdgeCount P : ℝ) / P.card :=
    le_trans hexp (edgeExpansion_le_cutRatio G P hne hadm)
  rw [le_div_iff₀ hPpos] at hle
  exact hle

omit [Fintype S] [DecidableEq S] in
/-- **Complement invariance of the cut count.**  `cutEdgeCount G X = cutEdgeCount
G Xᶜ`: an edge crosses the cut `X` iff it crosses `Xᶜ` (the crossing predicate is
symmetric under `X ↦ Xᶜ`).  This lets the expansion bound be applied to whichever
of `X, Xᶜ` is the *admissible* (smaller) side. -/
theorem cutEdgeCount_compl (G : ConstraintGraph W S) (X : Finset W) :
    G.cutEdgeCount X = G.cutEdgeCount Xᶜ := by
  unfold ConstraintGraph.cutEdgeCount
  congr 1
  apply Multiset.filter_congr
  intro p _
  simp only [Finset.mem_compl]
  tauto

omit [DecidableEq W] in
/-- A singleton `{w}` is an admissible nonempty cut whenever `2 ≤ card W`. -/
theorem singleton_admissible_cut (w : W) (hW : 2 ≤ Fintype.card W) :
    ({w} : Finset W).Nonempty ∧ 2 * ({w} : Finset W).card ≤ Fintype.card W := by
  refine ⟨Finset.singleton_nonempty w, ?_⟩
  rw [Finset.card_singleton]; omega

omit [Fintype S] [DecidableEq S] in
/-- **Lower-bounding `edgeExpansion` cut-by-cut** (the `le_inf'` direction).  If
`2 ≤ card W` and every admissible nonempty cut has ratio `≥ b`, then
`edgeExpansion G ≥ b`.  The hypothesis `2 ≤ card W` makes the family of admissible cuts
nonempty (it contains a singleton), so `edgeExpansion` is not the degenerate value `0`. -/
theorem le_edgeExpansion_of_forall_cut (G : ConstraintGraph W S) (b : ℝ)
    (hW : 2 ≤ Fintype.card W)
    (hb : ∀ X : Finset W, X.Nonempty → 2 * X.card ≤ Fintype.card W →
      b ≤ (G.cutEdgeCount X : ℝ) / X.card) :
    b ≤ G.edgeExpansion := by
  rw [edgeExpansion]
  have hwne : (Finset.univ : Finset W).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨w, _⟩ := hwne
  have hmem : ({w} : Finset W) ∈ (Finset.univ : Finset (Finset W)).filter
      (fun X => X.Nonempty ∧ 2 * X.card ≤ Fintype.card W) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, singleton_admissible_cut w hW⟩
  have hcuts : ((Finset.univ : Finset (Finset W)).filter
      (fun X => X.Nonempty ∧ 2 * X.card ≤ Fintype.card W)).Nonempty := ⟨_, hmem⟩
  rw [dite_eq_left hcuts]
  refine Finset.le_inf' hcuts _ ?_
  intro X hX
  rw [Finset.mem_filter] at hX
  exact hb X hX.2.1 hX.2.2

end ConstraintGraph

/-! ## The size-padded family

The balanced quotient gives a graph on `Fin n` for any `n ≥ 2`, using an RVW
member of size at least `n`.  Regularity depends on the chosen self-loop counts;
the expansion estimate uses a cut or its complement in the base graph. -/

open ZigZag.ConstraintGraph

variable {D : ℕ}

/-- A choice of RVW step `t` whose member has at least `n` vertices (so the
balanced quotient of that member onto `Fin n` is surjective), chosen from
`card_Vtype_unbounded`. -/
noncomputable def padStep (hD : 2 ≤ D) (n : ℕ) : ℕ :=
  (card_Vtype_unbounded hD n).choose

theorem n_le_padSize (hD : 2 ≤ D) (n : ℕ) :
    n ≤ Fintype.card (Vtype D (padStep hD n)) :=
  (card_Vtype_unbounded hD n).choose_spec

/-- **The size-padded RVW graph on `Fin n`.**  Take the RVW
member of step `padStep hD n` (at least `n` vertices), transport it to `Fin N`, take the
balanced quotient onto `Fin n` along `i ↦ i % n`, then add `c i` self-loops at each vertex
`i`.  The loop counts `c` are a parameter; loop counts achieving exact
regularity come from `exists_loopCount_of_even`. -/
noncomputable def paddedGraph (hD : 2 ≤ D)
    (H : RotationGraph (Fin ((D * D) * (D * D))) D) (n : ℕ) (hn : 2 ≤ n)
    (c : Fin n → ℕ) : ConstraintGraph (Fin n) Unit :=
  ConstraintGraph.paddedQuotient
    (balancedSurj (Fintype.card (Vtype D (padStep hD n))) n (by omega))
    (rvwGraphFin H (padStep hD n)) c

/-- Preimage of the complement equals the complement of the preimage (total map). -/
theorem filter_preimage_compl {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    (f : V → W) (S : Finset W) :
    ((Finset.univ : Finset V).filter (fun v => f v ∈ S))ᶜ
      = (Finset.univ : Finset V).filter (fun v => f v ∈ Sᶜ) := by
  ext v
  simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Per-cut expansion bound for the padded graph.**
For a nonempty cut `S` of `Fin n` with `2|S| ≤ n`, the padded-graph cut
ratio at `S` is at least `h`, where `h ≥ 0` lower-bounds the base graph's edge
expansion.  The padded cut count at `S` is the base cut count at the preimage `P`; both
`|P|` and `|Pᶜ|` are at least `|S|`; and the crossing-edge bound is applied to whichever of
`P, Pᶜ` has at most `N/2` elements, using `cutEdgeCount_compl`. -/
theorem paddedGraph_cutRatio_ge (hD : 2 ≤ D)
    (H : RotationGraph (Fin ((D * D) * (D * D))) D) (n : ℕ) (hn : 2 ≤ n)
    (c : Fin n → ℕ) {h : ℝ} (hh : 0 ≤ h)
    (hexp : h ≤ (rvwGraphFin H (padStep hD n)).edgeExpansion)
    (S : Finset (Fin n)) (hSne : S.Nonempty) (hSadm : 2 * S.card ≤ n) :
    h ≤ ((paddedGraph hD H n hn c).cutEdgeCount S : ℝ) / S.card := by
  set N := Fintype.card (Vtype D (padStep hD n)) with hN
  set f := balancedSurj N n (by omega : 0 < n) with hf
  set P := (Finset.univ : Finset (Fin N)).filter (fun i => f i ∈ S) with hP
  -- cut count of padded graph = cut count of base on preimage
  have hcut : (paddedGraph hD H n hn c).cutEdgeCount S =
      (rvwGraphFin H (padStep hD n)).cutEdgeCount P := by
    unfold paddedGraph
    rw [ConstraintGraph.paddedQuotient_cutEdgeCount]
  have hnN : n ≤ N := n_le_padSize hD n
  have hfloor1 : 1 ≤ N / n := (Nat.one_le_div_iff (by omega)).mpr hnN
  have hScardpos : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hSne
  have hScard1 : 1 ≤ S.card := Finset.card_pos.mpr hSne
  -- `|P| ≥ |S|` (each of the `|S|` fibers is nonempty since `⌊N/n⌋ ≥ 1`).
  have hPlow : S.card * (N / n) ≤ P.card := card_balancedSurj_preimage_lower N n (by omega) S
  have hPge : S.card ≤ P.card := le_trans (Nat.le_mul_of_pos_right S.card hfloor1) hPlow
  -- `Pᶜ = preimage(Sᶜ)`, hence `|Pᶜ| ≥ |Sᶜ| = n − |S| ≥ |S|` (since `2|S| ≤ n`).
  have hPc : Pᶜ = (Finset.univ : Finset (Fin N)).filter (fun i => f i ∈ Sᶜ) :=
    filter_preimage_compl f S
  have hPclow : Sᶜ.card * (N / n) ≤ Pᶜ.card := by
    rw [hPc]; exact card_balancedSurj_preimage_lower N n (by omega) Sᶜ
  have hScompl : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hPcge : S.card ≤ Pᶜ.card := by
    have h1 : Sᶜ.card ≤ Pᶜ.card := le_trans (Nat.le_mul_of_pos_right Sᶜ.card hfloor1) hPclow
    omega
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  -- The base cut count is `≥ h·|S|`, applying expansion to the side of size at most `N/2`.
  have hbase : h * S.card ≤ ((rvwGraphFin H (padStep hD n)).cutEdgeCount P : ℝ) := by
    by_cases hPadm : 2 * P.card ≤ N
    · -- `P` itself is admissible.
      have hcross : h * P.card ≤ ((rvwGraphFin H (padStep hD n)).cutEdgeCount P : ℝ) :=
        ConstraintGraph.cutEdgeCount_ge_of_expansion _ hexp P hPne
          (by rw [Fintype.card_fin]; exact hPadm)
      have hmul : h * (S.card : ℝ) ≤ h * (P.card : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ hh; exact_mod_cast hPge
      linarith
    · -- `Pᶜ` is admissible; use complement-invariance of the cut count.
      have hPle : P.card ≤ N := by
        have := Finset.card_le_univ P; rwa [Fintype.card_fin] at this
      have hPccard : Pᶜ.card = N - P.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hPcadm : 2 * Pᶜ.card ≤ Fintype.card (Fin N) := by
        rw [Fintype.card_fin, hPccard]; omega
      have hPcne : Pᶜ.Nonempty := Finset.card_pos.mp (by omega)
      have hcrossc : h * Pᶜ.card ≤ ((rvwGraphFin H (padStep hD n)).cutEdgeCount Pᶜ : ℝ) :=
        ConstraintGraph.cutEdgeCount_ge_of_expansion _ hexp Pᶜ hPcne hPcadm
      have heq : (rvwGraphFin H (padStep hD n)).cutEdgeCount P =
          (rvwGraphFin H (padStep hD n)).cutEdgeCount Pᶜ :=
        ConstraintGraph.cutEdgeCount_compl _ P
      have hmul : h * (S.card : ℝ) ≤ h * (Pᶜ.card : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ hh; exact_mod_cast hPcge
      rw [heq]; linarith
  rw [hcut, le_div_iff₀ hScardpos]
  linarith [hbase]

/-- **Edge-expansion lower bound for the size-padded graph.**
For every `n ≥ 2`, the padded balanced quotient on `Fin n` has edge expansion at
least `h`, where `h ≥ 0` lower-bounds the base RVW member's edge expansion.  This follows
from `le_edgeExpansion_of_forall_cut` and `paddedGraph_cutRatio_ge`. -/
theorem paddedGraph_expansion_ge (hD : 2 ≤ D)
    (H : RotationGraph (Fin ((D * D) * (D * D))) D) (n : ℕ) (hn : 2 ≤ n)
    (c : Fin n → ℕ) {h : ℝ} (hh : 0 ≤ h)
    (hexp : h ≤ (rvwGraphFin H (padStep hD n)).edgeExpansion) :
    h ≤ (paddedGraph hD H n hn c).edgeExpansion := by
  have hcardW : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  refine ConstraintGraph.le_edgeExpansion_of_forall_cut _ h hcardW ?_
  intro X hXne hXadm
  rw [Fintype.card_fin] at hXadm
  exact paddedGraph_cutRatio_ge hD H n hn c hh hexp X hXne hXadm

/-- **Exact `d'`-regularity of the size-padded graph**, given loop counts `c` with
`|fiber_i|·(2D²) + 2·c i = d'` for every `i` (such a `c` is constructed by
`exists_loopCount_of_even` under a parity condition).  It follows from
`paddedQuotient_regular` and the `2(D²)`-regularity of the base RVW member. -/
theorem paddedGraph_regular (hD : 2 ≤ D)
    (H : RotationGraph (Fin ((D * D) * (D * D))) D) (n : ℕ) (hn : 2 ≤ n)
    (c : Fin n → ℕ) {d' : ℕ}
    (hc : ∀ i : Fin n,
      (Finset.univ.filter
          (fun u => balancedSurj (Fintype.card (Vtype D (padStep hD n))) n
            (by omega) u = i)).card * (2 * (D * D)) + 2 * c i = d') :
    (paddedGraph hD H n hn c).IsRegularWithLoops d' := by
  unfold paddedGraph
  exact ConstraintGraph.paddedQuotient_regular _ _ (rvwGraphFin_regular H (padStep hD n)) c hc

end Expanders.ZigZag
