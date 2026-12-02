import PCP.RazSafra.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Raz–Safra 1997 — Lemma 2 (transitive-subgraph extraction)

This file formalises the central combinatorial step from §5 of
Raz–Safra, "A Sub-Constant Error-Probability Low-Degree Test, and a Sub-Constant
Error-Probability PCP Characterization of NP" (STOC 1997, cited as RS97):

  > **Lemma 2** Any graph `G = (V, E)` has a transitive subgraph
  > `G' = (V, E')` with `E' ⊆ E` such that
  > `ψ(E') ≥ ψ(E) - 3·√β(G)`.

Here ψ is the edge probability (`edgeProb` in `PCP.RazSafra.Basic`) and β(G) is
the non-transitivity parameter (`commonNeighborProb` bound).  The proof
is purely combinatorial — no polynomial geometry — so this lemma can
be specialised to *any* graph satisfying a β bound, not only the RS97
consistency graph.

The paper's algorithm builds a sequence `G_0 = G, G_1, …, G_l = G'`
by applying one of two cleanup steps at each iteration:

* **Step 1.**  If some vertex `v` has neighbourhood probability
  `ψ(N(v)) ≤ √β(G)`, drop all edges containing `v`.
* **Step 2.**  Otherwise, pick a vertex `v` disconnected from some
  vertex in its connected component `C(v)` (such a `v` exists when the
  graph is not transitive); drop all edges between `N(v)` and
  `C(v) \ N(v)`.

The bound `3·√β(G)` follows by accounting the edge mass dropped in
each step: step-1 contributions sum to `≤ 2√β(G)` (one per distinct
vertex), step-2 contributions sum to `≤ √β(G)` (disjoint "cross"
rectangles, each accounting for a fraction `≤ √β(G)` of its own area).

This file contains:

* `IsTransitive E` — RS97 §5 transitivity (no non-transitive triplets).
* `nonTransitiveTriplet` — the explicit triplet predicate.
* `vertexNeighborhoodProb E v` — ψ(N(v)) under the uniform
  distribution.
* `rs97_lemma2_via_step12_data` — the `3·√β(G)` arithmetic, given the
  Step-1/Step-2 deletion data and a cover of the deleted edges.
* `rs97_lemma2_weak` — existence of a transitive subrelation with the trivial loss bound.

The `d = 3` Theorem 10 uses `PCP.RazSafra.Lemma2Bridge`, which runs the graph-deletion
process of `PCP.LDT.GraphDeletion` and proves Lemma 2 in component-partition form with loss
`5·√β`.  The `3·√β` statement is `rs97_lemma2_statement` in
`PCP.RazSafra.Deferred.TightLemma2`.
-/

namespace PCP.RazSafra
section

open scoped BigOperators
open Classical

noncomputable section

variable {V : Type*} [Fintype V]

/-! ### Edge probability bound -/

/-- The edge probability of any relation is at most `1`. -/
lemma edgeProb_le_one (E : V → V → Prop) : edgeProb E ≤ 1 := by
  classical
  unfold edgeProb
  by_cases hN : Fintype.card V = 0
  · rw [hN]; simp
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hN
  have hV_sq_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by positivity
  rw [div_le_one hV_sq_pos]
  have h_card_le : (Finset.univ.filter (fun p : V × V => E p.1 p.2)).card ≤
      (Finset.univ : Finset (V × V)).card :=
    Finset.card_filter_le _ _
  have h_univ : ((Finset.univ : Finset (V × V)).card : ℝ) =
      (Fintype.card V : ℝ) ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod]
    push_cast
    ring
  have hle : ((Finset.univ.filter (fun p : V × V => E p.1 p.2)).card : ℝ) ≤
      ((Finset.univ : Finset (V × V)).card : ℝ) := by exact_mod_cast h_card_le
  linarith [hle, h_univ.le]

/-- Edge probability is non-negative. -/
lemma edgeProb_nonneg (E : V → V → Prop) : 0 ≤ edgeProb E := by
  unfold edgeProb
  positivity

/-! ### Transitivity -/

/--
**Non-transitive triplet** (RS97 §5).  Three vertices `v₁, v₂, v₃`
form a non-transitive triplet of `E` if exactly two of the three
inner pairs `(v₁, v₂)`, `(v₁, v₃)`, `(v₂, v₃)` are edges of `E`.

Following the paper's algorithm, we focus on the case where the
*missing* pair is `(v₁, v₂)` and the two edge pairs are `(v₁, v₃)`
and `(v₃, v₂)` — this is exactly the "common neighbour over a
non-edge" pattern witnessed by `commonNeighborEvent`.
-/
def nonTransitiveTriplet (E : V → V → Prop) (v₁ v₂ v₃ : V) : Prop :=
  ¬ E v₁ v₂ ∧ E v₁ v₃ ∧ E v₃ v₂

/-- A graph (relation) is **transitive** if it has no non-transitive
triplets. -/
def IsTransitive (E : V → V → Prop) : Prop :=
  ∀ v₁ v₂ v₃ : V, ¬ nonTransitiveTriplet E v₁ v₂ v₃

/--
**Zero non-transitivity forces transitivity** (RS97 §5, base case).

If `E` has β-bound `0` — i.e. no non-edge has any common neighbour —
then `E` is transitive.  This is the `β = 0` case of Lemma 2, where
the edge loss `3·√0 = 0`, so `E' = E` suffices.

*Proof:* a non-transitive triplet `(v₁, v₂, v₃)` exhibits `v₃` as a
common neighbour of the non-edge `(v₁, v₂)`, giving
`commonNeighborProb E v₁ v₂ ≥ 1/|V| > 0`, contradicting the bound `≤ 0`.
-/
lemma betaBoundLe_zero_imp_transitive
    (E : V → V → Prop) (hβ : BetaBoundLe E 0) :
    IsTransitive E := by
  classical
  intro v₁ v₂ v₃ htri
  obtain ⟨hnotedge, h13, h32⟩ := htri
  -- `v₃` is a common neighbour of the non-edge `(v₁, v₂)`.
  have hmem : v₃ ∈ Finset.univ.filter (fun w : V => E v₁ w ∧ E w v₂) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h13, h32⟩
  have hcard_pos : 0 < (Finset.univ.filter (fun w : V => E v₁ w ∧ E w v₂)).card :=
    Finset.card_pos.mpr ⟨v₃, hmem⟩
  -- Hence the common-neighbour probability is strictly positive.
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₁⟩
    exact_mod_cast this
  have hprob_pos : 0 < commonNeighborProb E v₁ v₂ := by
    unfold commonNeighborProb
    apply div_pos _ hV_pos
    exact_mod_cast hcard_pos
  -- But the β = 0 bound forces it `≤ 0`.
  have hprob_le : commonNeighborProb E v₁ v₂ ≤ 0 := hβ v₁ v₂ hnotedge
  linarith

/-! ### Vertex neighbourhood probability -/

/--
**Vertex neighbourhood probability** ψ(N(v)) of RS97 §5.

The probability under a uniform random vertex `w` that `w` is a
neighbour of `v`, i.e. that `(v, w) ∈ E`.
-/
def vertexNeighborhoodProb (E : V → V → Prop) (v : V) : ℝ :=
  ((Finset.univ.filter (fun w : V => E v w)).card : ℝ) /
    (Fintype.card V : ℝ)

/-- The vertex neighbourhood probability is non-negative. -/
lemma vertexNeighborhoodProb_nonneg (E : V → V → Prop) (v : V) :
    0 ≤ vertexNeighborhoodProb E v := by
  unfold vertexNeighborhoodProb
  positivity

/-- The vertex neighbourhood probability is at most 1. -/
lemma vertexNeighborhoodProb_le_one (E : V → V → Prop) (v : V) :
    vertexNeighborhoodProb E v ≤ 1 := by
  unfold vertexNeighborhoodProb
  by_cases h : Fintype.card V = 0
  · -- empty type: card = 0, filter card = 0, 0/0 = 0
    rw [h]; simp
  · have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero h
    rw [div_le_one hpos]
    have hle : (Finset.univ.filter (fun w : V => E v w)).card ≤
        (Finset.univ : Finset V).card :=
      Finset.card_filter_le _ _
    have hle' : ((Finset.univ.filter (fun w : V => E v w)).card : ℝ) ≤
        ((Finset.univ : Finset V).card : ℝ) := by exact_mod_cast hle
    simpa [Finset.card_univ] using hle'

/-! ### Lemma 2 assembly pieces -/

/--
**Symmetric difference of two relations**: edges in `E` but not in `E'`.
We use this to state the edge loss `ψ(E ∖ E')`.
-/
def relDiff (E E' : V → V → Prop) : V → V → Prop :=
  fun u v => E u v ∧ ¬ E' u v

/-! ### Step-1 accounting -/

/--
**Edges incident to a vertex.**  The relation pairing `(u, w)` if
either `u = v` or `w = v`, and `E u w` holds.  This is the set of
edges deleted in a single Step-1 deletion.
-/
def edgesAtVertex (E : V → V → Prop) (v : V) : V → V → Prop :=
  fun u w => (u = v ∨ w = v) ∧ E u w

/--
**Step-1 edge-removal count bound** for *symmetric* relations.

For a symmetric relation `E`, the edges incident to a vertex `v` come
in pairs `{(v, w), (w, v)}` for `w ∈ N(v)`, so the count of incident
ordered edges is at most `2 |N(v)|`.

This is the elementary counting fact behind the paper's Step-1
accounting `ψ(edges-at-v) ≤ 2 · ψ(N(v)) / |V|`.  Symmetry of the
consistency graph `G_T` is `Pairwise.symm` in `PCP.RazSafra.Basic`,
so this auxiliary suffices for the RS97 use case.

The proof splits incident edges into left and right fibers, bounds their
union cardinality, and identifies each fiber with the neighborhood.
-/
lemma card_edgesAtVertex_le_of_symm
    (E : V → V → Prop) (hE_symm : ∀ u w, E u w → E w u) (v : V) :
    (Finset.univ.filter
        (fun p : V × V => (p.1 = v ∨ p.2 = v) ∧ E p.1 p.2)).card ≤
      2 * (Finset.univ.filter (fun w : V => E v w)).card := by
  classical
  -- Split the LHS set into two halves: (p.1 = v) and (p.2 = v).
  set L : Finset (V × V) :=
    Finset.univ.filter (fun p : V × V => (p.1 = v ∨ p.2 = v) ∧ E p.1 p.2)
    with hL
  set Lleft : Finset (V × V) :=
    Finset.univ.filter (fun p : V × V => p.1 = v ∧ E p.1 p.2)
    with hLleft
  set Lright : Finset (V × V) :=
    Finset.univ.filter (fun p : V × V => p.2 = v ∧ E p.1 p.2)
    with hLright
  set N : Finset V := Finset.univ.filter (fun w : V => E v w) with hN
  -- L ⊆ Lleft ∪ Lright.
  have h_split : L ⊆ Lleft ∪ Lright := by
    intro p hp
    rw [hL, Finset.mem_filter] at hp
    rcases hp.2 with ⟨hcase, hE⟩
    rcases hcase with hp1 | hp2
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1, hE⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2, hE⟩)
  -- |L| ≤ |Lleft| + |Lright|.
  have h_card_le : L.card ≤ Lleft.card + Lright.card :=
    (Finset.card_le_card h_split).trans (Finset.card_union_le _ _)
  -- |Lleft| = |N|: the bijection p ↦ p.2 sends (v, w) to w.
  have h_left_eq : Lleft.card = N.card := by
    apply Finset.card_bij (fun (p : V × V) (_ : p ∈ Lleft) => p.2)
    · intro p hp
      rw [hLleft, Finset.mem_filter] at hp
      obtain ⟨_, hp1, hE⟩ := hp
      have hEv : E v p.2 := hp1 ▸ hE
      rw [hN, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hEv⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [hLleft, Finset.mem_filter] at hp₁ hp₂
      have h1 : p₁.1 = v := hp₁.2.1
      have h2 : p₂.1 = v := hp₂.2.1
      refine Prod.ext ?_ heq
      rw [h1, h2]
    · intro w hw
      rw [hN, Finset.mem_filter] at hw
      refine ⟨(v, w), ?_, rfl⟩
      rw [hLleft, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, rfl, hw.2⟩
  -- |Lright| = |N|: the bijection p ↦ p.1 sends (u, v) to u, using symmetry.
  have h_right_eq : Lright.card = N.card := by
    apply Finset.card_bij (fun (p : V × V) (_ : p ∈ Lright) => p.1)
    · intro p hp
      rw [hLright, Finset.mem_filter] at hp
      obtain ⟨_, hp2, hE⟩ := hp
      have hEv : E v p.1 := hE_symm _ _ (hp2 ▸ hE)
      rw [hN, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hEv⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [hLright, Finset.mem_filter] at hp₁ hp₂
      have h1 : p₁.2 = v := hp₁.2.1
      have h2 : p₂.2 = v := hp₂.2.1
      refine Prod.ext heq ?_
      rw [h1, h2]
    · intro u hu
      rw [hN, Finset.mem_filter] at hu
      have hEvu : E v u := hu.2
      refine ⟨(u, v), ?_, rfl⟩
      rw [hLright, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, rfl, hE_symm _ _ hEvu⟩
  have h_total : L.card ≤ N.card + N.card :=
    calc L.card
        ≤ Lleft.card + Lright.card := h_card_le
      _ = N.card + N.card := by rw [h_left_eq, h_right_eq]
  linarith

/--
**Cumulative Step-1 deletion bound.**

The edge probability of edges incident to *any vertex in a finset `S`* is
at most `2·(∑_{v ∈ S} ψ(N(v)))/|V|`.  This is the union bound underlying
the paper's Step-1 accounting: each Step-1 iteration touches a distinct
vertex `v_i`, and per-iteration contributes `≤ 2·ψ(N_i(v_i))/|V|`.

Combined with the loop invariant `ψ(N_i(v_i)) ≤ √β`, the sum is at most
`2·|S|·√β/|V| ≤ 2·√β` (since `|S| ≤ |V|`).
-/
lemma edgeProb_edgesAtFinset_le_of_symm
    (E : V → V → Prop) (hE_symm : ∀ u w, E u w → E w u) (S : Finset V) :
    ((Finset.univ.filter
        (fun p : V × V => (p.1 ∈ S ∨ p.2 ∈ S) ∧ E p.1 p.2)).card : ℝ) ≤
      2 * ∑ v ∈ S, ((Finset.univ.filter (fun w : V => E v w)).card : ℝ) := by
  classical
  -- The set of S-incident edges is contained in the union over `v ∈ S`
  -- of the edges incident to a single vertex.
  set Tot : Finset (V × V) := Finset.univ.filter
    (fun p : V × V => (p.1 ∈ S ∨ p.2 ∈ S) ∧ E p.1 p.2)
    with hTot
  set vAt : V → Finset (V × V) := fun v =>
    Finset.univ.filter (fun p : V × V => (p.1 = v ∨ p.2 = v) ∧ E p.1 p.2)
    with hvAt
  -- Each pair in `Tot` lies in some `vAt v` for `v ∈ S`.
  have h_in_union : Tot ⊆ S.biUnion vAt := by
    intro p hp
    rw [hTot, Finset.mem_filter] at hp
    rcases hp.2 with ⟨hcase, hE⟩
    rcases hcase with hp1 | hp2
    · refine Finset.mem_biUnion.mpr ⟨p.1, hp1, ?_⟩
      rw [hvAt, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Or.inl rfl, hE⟩
    · refine Finset.mem_biUnion.mpr ⟨p.2, hp2, ?_⟩
      rw [hvAt, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Or.inr rfl, hE⟩
  -- Count: |Tot| ≤ ∑_{v ∈ S} |vAt v| ≤ ∑_{v ∈ S} 2|N(v)|.
  have h_card_le_sum : (Tot.card : ℝ) ≤ ∑ v ∈ S, ((vAt v).card : ℝ) := by
    have hsub : Tot.card ≤ (S.biUnion vAt).card := Finset.card_le_card h_in_union
    have hunion : (S.biUnion vAt).card ≤ ∑ v ∈ S, (vAt v).card :=
      Finset.card_biUnion_le
    have htrans : Tot.card ≤ ∑ v ∈ S, (vAt v).card := hsub.trans hunion
    exact_mod_cast htrans
  have h_per_vertex : ∀ v ∈ S,
      ((vAt v).card : ℝ) ≤
        2 * ((Finset.univ.filter (fun w : V => E v w)).card : ℝ) := by
    intro v _
    have := card_edgesAtVertex_le_of_symm E hE_symm v
    exact_mod_cast this
  have h_sum_bound :
      (∑ v ∈ S, ((vAt v).card : ℝ)) ≤
      ∑ v ∈ S, 2 * ((Finset.univ.filter (fun w : V => E v w)).card : ℝ) := by
    refine Finset.sum_le_sum (fun v hv => ?_)
    exact h_per_vertex v hv
  have h_pull_const :
      (∑ v ∈ S, 2 * ((Finset.univ.filter (fun w : V => E v w)).card : ℝ)) =
      2 * ∑ v ∈ S, ((Finset.univ.filter (fun w : V => E v w)).card : ℝ) := by
    rw [Finset.mul_sum]
  linarith

/--
**Step-1 cumulative accounting (RS97 §5).**

If `E` is symmetric and every vertex `v ∈ S` has neighbourhood probability
`ψ(N(v)) ≤ √β`, then the edge probability of all `S`-incident edges is at
most `2·√β`.

This is the aggregate of the per-iteration Step-1 bound from the paper:
each iteration deletes edges at a low-neighbourhood vertex (distinct
across iterations); summing the per-iteration loss `2·√β · (1/|V|)` over
at most `|V|` distinct vertices gives the `2·√β` total.
-/
lemma edgeProb_edgesAtFinset_le_of_low_neighborhood
    (E : V → V → Prop) (hE_symm : ∀ u w, E u w → E w u) (S : Finset V)
    {β : ℝ} (_hβ_nonneg : 0 ≤ β)
    (hS_low : ∀ v ∈ S, vertexNeighborhoodProb E v ≤ Real.sqrt β) :
    edgeProb (fun u v => (u ∈ S ∨ v ∈ S) ∧ E u v) ≤ 2 * Real.sqrt β := by
  classical
  unfold edgeProb
  by_cases hN : Fintype.card V = 0
  · -- Vacuous case: V is empty, both sides are 0.
    rw [hN]; simp [Real.sqrt_nonneg]
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hN
  have hV_sq_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by positivity
  have hsqrt_nn : (0 : ℝ) ≤ Real.sqrt β := Real.sqrt_nonneg _
  -- Step 1: |Tot| ≤ 2 · ∑_{v ∈ S} |N(v)|.
  have h_count := edgeProb_edgesAtFinset_le_of_symm E hE_symm S
  -- Step 2: ∑_{v ∈ S} |N(v)| ≤ |S| · √β · |V| (using hS_low).
  have h_sum_le :
      ∑ v ∈ S, ((Finset.univ.filter (fun w : V => E v w)).card : ℝ) ≤
        (S.card : ℝ) * (Real.sqrt β * (Fintype.card V : ℝ)) := by
    have h_per : ∀ v ∈ S,
        ((Finset.univ.filter (fun w : V => E v w)).card : ℝ) ≤
          Real.sqrt β * (Fintype.card V : ℝ) := by
      intro v hv
      have h := hS_low v hv
      unfold vertexNeighborhoodProb at h
      rw [div_le_iff₀ hV_pos] at h
      linarith
    have hsum := Finset.sum_le_sum (s := S) (fun v hv => h_per v hv)
    have hconst : (∑ _v ∈ S, Real.sqrt β * (Fintype.card V : ℝ)) =
        (S.card : ℝ) * (Real.sqrt β * (Fintype.card V : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  -- Step 3: |S| ≤ |V|.
  have h_card_le : (S.card : ℝ) ≤ (Fintype.card V : ℝ) := by
    have : S.card ≤ Fintype.card V := Finset.card_le_univ S
    exact_mod_cast this
  rw [div_le_iff₀ hV_sq_pos]
  simp only [] -- beta-reduce the filter predicate to match the bound from `h_count`
  have h1 : ((Finset.univ.filter
        (fun p : V × V => (p.1 ∈ S ∨ p.2 ∈ S) ∧ E p.1 p.2)).card : ℝ) ≤
      2 * (∑ v ∈ S, ((Finset.univ.filter (fun w : V => E v w)).card : ℝ)) :=
    h_count
  have h2 :
      2 * (∑ v ∈ S, ((Finset.univ.filter (fun w : V => E v w)).card : ℝ)) ≤
      2 * ((S.card : ℝ) * (Real.sqrt β * (Fintype.card V : ℝ))) := by
    have := h_sum_le
    linarith
  have h3 :
      2 * ((S.card : ℝ) * (Real.sqrt β * (Fintype.card V : ℝ))) ≤
      2 * ((Fintype.card V : ℝ) * (Real.sqrt β * (Fintype.card V : ℝ))) := by
    have hprod_nn : 0 ≤ Real.sqrt β * (Fintype.card V : ℝ) := by
      exact mul_nonneg hsqrt_nn (le_of_lt hV_pos)
    have := mul_le_mul_of_nonneg_right h_card_le hprod_nn
    linarith
  have h4 :
      2 * ((Fintype.card V : ℝ) * (Real.sqrt β * (Fintype.card V : ℝ))) =
      2 * Real.sqrt β * (Fintype.card V : ℝ) ^ 2 := by ring
  linarith

/-! ### Step-2 cumulative accounting -/

/--
**Step-2 cumulative deletion bound (RS97 §5, second half).**

Given a family of pairs `(N_i, D_i)` of finsets of `V` indexed by a
finite type `I`, together with:

* **High-neighborhood selection** (Step-2 condition):
  `√β ≤ |N_i| / |V|` for each `i`,
* **Disjoint cross-products** (from sequential algorithm execution):
  the rectangles `D_i × N_i` for distinct `i` are pairwise disjoint,
  giving `∑_i |D_i|·|N_i| ≤ |V|²`,
* **Per-iteration deletion bound** (from the β-bound applied at each
  step): `deleted_i ≤ β·|D_i|/|V|` for each `i`,

the **total** deletion is at most `√β`:
```
∑_i deleted_i ≤ √β.
```

This is the second half of Lemma 2's accounting; combined with the
Step-1 cumulative bound `≤ 2·√β` proved above, the full Lemma 2
budget `3·√β` follows.

*Proof strategy* (RS97 §5):
```
∑ deleted_i  ≤  ∑ β · ψ(D_i)                  (per-iteration)
             =  √β · ∑ √β · ψ(D_i)
             ≤  √β · ∑ ψ(N_i) · ψ(D_i)        (using √β ≤ ψ(N_i))
             =  √β · ∑ ψ(T_i)                 (T_i = D_i × N_i)
             ≤  √β · 1                        (disjoint T_i)
             =  √β.
```
-/
lemma step2_cumulative_bound
    {I : Type*} [Fintype I]
    (N D : I → Finset V)
    {β : ℝ} (hβ_nonneg : 0 ≤ β)
    (hN_large : ∀ i : I,
      Real.sqrt β ≤ ((N i).card : ℝ) / (Fintype.card V : ℝ))
    (hrect_sum : ∑ i : I, (((D i).card : ℝ) * ((N i).card : ℝ)) ≤
      ((Fintype.card V : ℝ)) ^ 2)
    (deleted : I → ℝ)
    (hdeleted_nonneg : ∀ i : I, 0 ≤ deleted i)
    (hdeleted : ∀ i : I,
      deleted i ≤ β * ((D i).card : ℝ) / (Fintype.card V : ℝ)) :
    (∑ i : I, deleted i) ≤ Real.sqrt β := by
  classical
  have hsqrt_nn : (0 : ℝ) ≤ Real.sqrt β := Real.sqrt_nonneg β
  by_cases hN : Fintype.card V = 0
  · -- V is empty: hrect_sum gives ∑ |D_i|·|N_i| ≤ 0 so each ≥ 0 product is 0,
    -- hence each (D i).card / |V| = 0/0 = 0 and deleted i ≤ 0.
    have h_each_zero : ∀ i : I, deleted i = 0 := by
      intro i
      have h := hdeleted i
      rw [hN] at h
      push_cast at h
      have : β * ((D i).card : ℝ) / 0 = 0 := by simp
      rw [this] at h
      exact le_antisymm h (hdeleted_nonneg i)
    rw [Finset.sum_congr rfl (fun i _ => h_each_zero i)]
    simp [hsqrt_nn]
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hN
  have hV_sq_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by positivity
  have hV_sq_ne : ((Fintype.card V : ℝ)) ^ 2 ≠ 0 := ne_of_gt hV_sq_pos
  have hsqrt_sq : Real.sqrt β * Real.sqrt β = β :=
    Real.mul_self_sqrt hβ_nonneg
  -- Per-iteration bound: deleted i ≤ √β · |D_i| · |N_i| / |V|².
  have h_per : ∀ i : I, deleted i ≤
      Real.sqrt β * (((D i).card : ℝ) * (N i).card) /
        ((Fintype.card V : ℝ)) ^ 2 := by
    intro i
    have h1 := hdeleted i
    have h2 := hN_large i
    have hDi : (0 : ℝ) ≤ ((D i).card : ℝ) := Nat.cast_nonneg _
    have hpD : (0 : ℝ) ≤ ((D i).card : ℝ) / (Fintype.card V : ℝ) :=
      div_nonneg hDi (le_of_lt hV_pos)
    -- Multiply h2 by ψ(D_i) ≥ 0:  √β · ψ(D) ≤ ψ(N) · ψ(D).
    have h_mul : Real.sqrt β * (((D i).card : ℝ) / (Fintype.card V : ℝ)) ≤
        ((N i).card / (Fintype.card V : ℝ)) *
          (((D i).card : ℝ) / (Fintype.card V : ℝ)) :=
      mul_le_mul_of_nonneg_right h2 hpD
    -- Multiply by √β ≥ 0:  β · ψ(D) ≤ √β · ψ(N) · ψ(D).
    have h_mul2 :
        Real.sqrt β *
          (Real.sqrt β * (((D i).card : ℝ) / (Fintype.card V : ℝ))) ≤
        Real.sqrt β *
          (((N i).card / (Fintype.card V : ℝ)) *
            (((D i).card : ℝ) / (Fintype.card V : ℝ))) :=
      mul_le_mul_of_nonneg_left h_mul hsqrt_nn
    -- LHS = β · ψ(D); RHS = √β · |D|·|N| / |V|².
    have hLHS :
        Real.sqrt β *
          (Real.sqrt β * (((D i).card : ℝ) / (Fintype.card V : ℝ))) =
          β * ((D i).card : ℝ) / (Fintype.card V : ℝ) := by
      rw [← mul_assoc, hsqrt_sq, mul_div_assoc]
    have hRHS :
        Real.sqrt β *
          (((N i).card / (Fintype.card V : ℝ)) *
            (((D i).card : ℝ) / (Fintype.card V : ℝ))) =
          Real.sqrt β * (((D i).card : ℝ) * (N i).card) /
            ((Fintype.card V : ℝ)) ^ 2 := by
      field_simp
    rw [hLHS, hRHS] at h_mul2
    linarith
  have h_sum : (∑ i : I, deleted i) ≤
      ∑ i : I, Real.sqrt β * (((D i).card : ℝ) * (N i).card) /
        ((Fintype.card V : ℝ)) ^ 2 :=
    Finset.sum_le_sum (fun i _ => h_per i)
  have h_sum_eq :
      (∑ i : I, Real.sqrt β * (((D i).card : ℝ) * (N i).card) /
        ((Fintype.card V : ℝ)) ^ 2) =
      Real.sqrt β *
        (∑ i : I, (((D i).card : ℝ) * (N i).card)) /
        ((Fintype.card V : ℝ)) ^ 2 := by
    rw [← Finset.sum_div, ← Finset.mul_sum]
  rw [h_sum_eq] at h_sum
  -- `hrect_sum`: ∑ |D_i|·|N_i| ≤ |V|²
  have h_bound :
      Real.sqrt β *
        (∑ i : I, (((D i).card : ℝ) * (N i).card)) /
        ((Fintype.card V : ℝ)) ^ 2 ≤
      Real.sqrt β * ((Fintype.card V : ℝ)) ^ 2 /
        ((Fintype.card V : ℝ)) ^ 2 :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrect_sum hsqrt_nn)
      (le_of_lt hV_sq_pos)
  have h_cancel :
      Real.sqrt β * ((Fintype.card V : ℝ)) ^ 2 /
        ((Fintype.card V : ℝ)) ^ 2 = Real.sqrt β := by
    field_simp
  linarith

/-! ### Edge-probability subadditivity helpers -/

/--
**Edge probability is monotone in the relation.**  If `A ⊆ B` as
relations, then `ψ(A) ≤ ψ(B)`.
-/
lemma edgeProb_mono {A B : V → V → Prop} (h : ∀ u v, A u v → B u v) :
    edgeProb A ≤ edgeProb B := by
  classical
  unfold edgeProb
  by_cases hN : Fintype.card V = 0
  · rw [hN]; simp
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by
    have : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hN
    positivity
  apply div_le_div_of_nonneg_right _ (le_of_lt hV_pos)
  have hsub : Finset.univ.filter (fun p : V × V => A p.1 p.2) ⊆
      Finset.univ.filter (fun p : V × V => B p.1 p.2) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, h p.1 p.2 hp.2⟩
  exact_mod_cast Finset.card_le_card hsub

/--
**Subadditivity of edge probability on a union of relations.**

`ψ(A ∪ B) ≤ ψ(A) + ψ(B)`.
-/
lemma edgeProb_union_le (A B : V → V → Prop) :
    edgeProb (fun u v => A u v ∨ B u v) ≤ edgeProb A + edgeProb B := by
  classical
  unfold edgeProb
  by_cases hN : Fintype.card V = 0
  · rw [hN]; simp
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by
    have : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hN
    positivity
  set FA : Finset (V × V) :=
    Finset.univ.filter (fun p : V × V => A p.1 p.2) with hFA
  set FB : Finset (V × V) :=
    Finset.univ.filter (fun p : V × V => B p.1 p.2) with hFB
  set FAB : Finset (V × V) :=
    Finset.univ.filter (fun p : V × V => A p.1 p.2 ∨ B p.1 p.2) with hFAB
  have h_eq : FAB = FA ∪ FB := by
    ext p
    rw [hFAB, hFA, hFB, Finset.mem_filter, Finset.mem_union,
      Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨_, hA | hB⟩
      · exact Or.inl ⟨Finset.mem_univ _, hA⟩
      · exact Or.inr ⟨Finset.mem_univ _, hB⟩
    · rintro (⟨_, hA⟩ | ⟨_, hB⟩)
      · exact ⟨Finset.mem_univ _, Or.inl hA⟩
      · exact ⟨Finset.mem_univ _, Or.inr hB⟩
  simp only [] at *  -- beta-reduce the filter predicate so that `h_eq` applies
  rw [show (Finset.univ.filter
        (fun p : V × V => A p.1 p.2 ∨ B p.1 p.2)) = FA ∪ FB from h_eq]
  have h_card_union : (FA ∪ FB).card ≤ FA.card + FB.card := Finset.card_union_le _ _
  have h_cast : ((FA ∪ FB).card : ℝ) ≤ (FA.card : ℝ) + (FB.card : ℝ) := by
    exact_mod_cast h_card_union
  calc ((FA ∪ FB).card : ℝ) / ((Fintype.card V : ℝ) ^ 2)
      ≤ ((FA.card : ℝ) + (FB.card : ℝ)) / ((Fintype.card V : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right h_cast (le_of_lt hV_pos)
    _ = (FA.card : ℝ) / ((Fintype.card V : ℝ) ^ 2) +
        (FB.card : ℝ) / ((Fintype.card V : ℝ) ^ 2) := by rw [add_div]

/-! ### Lemma 2 from cumulative bounds (assembly) -/

/--
**RS97 Lemma 2 — assembly from the cumulative Step-1 + Step-2 bounds.**

If we can exhibit a transitive subrelation `E' ⊆ E` such that the edge
loss `relDiff E E'` is covered by a union `A ∪ B` with
`ψ(A) ≤ 2·√β` and `ψ(B) ≤ √β`, then RS97 Lemma 2 holds with edge loss
`≤ 3·√β`.

This combines the Step-1 cumulative bound
(`edgeProb_edgesAtFinset_le_of_low_neighborhood`) and the Step-2
cumulative bound (`step2_cumulative_bound`) into the final `3·√β`
budget by subadditivity.

The remaining algorithmic content of Lemma 2 — constructing `A`, `B`,
and `E'` from the deletion process so that `relDiff E E' ⊆ A ∪ B` —
requires the full paper deletion trace and its accounting invariants.
`runAlgorithm` below only supplies the weak loss bound.
-/
theorem rs97_lemma2_from_cumulative_bounds
    (E E' : V → V → Prop) (hsub : ∀ u v, E' u v → E u v)
    (hE'_trans : IsTransitive E')
    (A B : V → V → Prop) {β : ℝ}
    (hA_bound : edgeProb A ≤ 2 * Real.sqrt β)
    (hB_bound : edgeProb B ≤ Real.sqrt β)
    (h_cover : ∀ u v, relDiff E E' u v → A u v ∨ B u v) :
    (∀ u v, E' u v → E u v) ∧ IsTransitive E' ∧
      edgeProb (relDiff E E') ≤ 3 * Real.sqrt β := by
  refine ⟨hsub, hE'_trans, ?_⟩
  -- ψ(relDiff) ≤ ψ(A ∪ B) ≤ ψ(A) + ψ(B) ≤ 2√β + √β = 3√β
  have h_mono : edgeProb (relDiff E E') ≤
      edgeProb (fun u v => A u v ∨ B u v) := edgeProb_mono h_cover
  have h_subadd : edgeProb (fun u v => A u v ∨ B u v) ≤
      edgeProb A + edgeProb B := edgeProb_union_le A B
  linarith

/--
**RS97 Lemma 2 — concrete form from explicit Step-1 + Step-2 data.**

This specialises `rs97_lemma2_from_cumulative_bounds` to the
data produced by the paper's deletion algorithm:

* `S : Finset V` — Step-1 vertices (one per Step-1 iteration), each
  with low neighbourhood `ψ(N(v)) ≤ √β`.
* `N D : I → Finset V` — Step-2 rectangles `T_i = D_i × N_i`, one per
  Step-2 iteration, with disjoint cross-products and high-neighbourhood
  `√β ≤ ψ(N_i)`.
* `step2DelRel : V → V → Prop` — the union of edges deleted in Step-2
  iterations, with edge probability bounded by the per-iteration
  cumulative sum.

If a transitive subrelation `E' ⊆ E` exists whose edge loss is
contained in `(S-incident edges) ∪ step2DelRel`, then
`ψ(relDiff E E') ≤ 3·√β`.

What remains of RS97 Lemma 2 beyond this statement is the construction of the data and of
the cover from a run of the deletion algorithm.
-/
theorem rs97_lemma2_via_step12_data
    (E E' : V → V → Prop)
    (hsub : ∀ u v, E' u v → E u v)
    (hE'_trans : IsTransitive E')
    (hE_symm : ∀ u w, E u w → E w u)
    (S : Finset V)
    {β : ℝ} (hβ_nonneg : 0 ≤ β)
    (hS_low : ∀ v ∈ S, vertexNeighborhoodProb E v ≤ Real.sqrt β)
    {I : Type*} [Fintype I]
    (N D : I → Finset V)
    (hN_large : ∀ i,
      Real.sqrt β ≤ ((N i).card : ℝ) / (Fintype.card V : ℝ))
    (hrect_sum : ∑ i : I, (((D i).card : ℝ) * (N i).card) ≤
      ((Fintype.card V : ℝ)) ^ 2)
    (deleted : I → ℝ)
    (hdeleted_nonneg : ∀ i : I, 0 ≤ deleted i)
    (hdeleted : ∀ i : I,
      deleted i ≤ β * ((D i).card : ℝ) / (Fintype.card V : ℝ))
    (step2DelRel : V → V → Prop)
    (h_step2_bound : edgeProb step2DelRel ≤ ∑ i : I, deleted i)
    (h_cover : ∀ u v, relDiff E E' u v →
      ((u ∈ S ∨ v ∈ S) ∧ E u v) ∨ step2DelRel u v) :
    (∀ u v, E' u v → E u v) ∧ IsTransitive E' ∧
      edgeProb (relDiff E E') ≤ 3 * Real.sqrt β := by
  -- Set A = S-incident edges (∩ E).  Bound ψ(A) ≤ 2·√β via Step-1.
  have h_step1_bound :
      edgeProb (fun u v => (u ∈ S ∨ v ∈ S) ∧ E u v) ≤ 2 * Real.sqrt β :=
    edgeProb_edgesAtFinset_le_of_low_neighborhood E hE_symm S hβ_nonneg hS_low
  -- Set B = step2DelRel.  Bound ψ(B) ≤ √β via Step-2 cumulative.
  have h_step2_cum : (∑ i : I, deleted i) ≤ Real.sqrt β :=
    step2_cumulative_bound N D hβ_nonneg hN_large hrect_sum deleted
      hdeleted_nonneg hdeleted
  have h_step2_total : edgeProb step2DelRel ≤ Real.sqrt β :=
    le_trans h_step2_bound h_step2_cum
  exact rs97_lemma2_from_cumulative_bounds E E' hsub hE'_trans
    (fun u v => (u ∈ S ∨ v ∈ S) ∧ E u v) step2DelRel
    h_step1_bound h_step2_total h_cover

/-! ### Algorithm: pivot data and existence -/

/--
**Pivot data for one iteration of the RS97 deletion algorithm.**

At each step the algorithm picks ONE of:

* a **Step-1 pivot** — a vertex `v` with low neighbourhood
  `ψ(N(v)) ≤ √β`, which causes the algorithm to delete all edges
  incident to `v`;
* a **Step-2 pivot** — a non-transitive triplet `(v_a, v_b, v_c)` with
  high neighbourhood `√β < ψ(N(v_a))`, which causes the algorithm to
  delete an entire bipartite rectangle.

This sum type captures the case-split at one iteration.
-/
inductive PivotData (E : V → V → Prop) (β : ℝ) where
  /-- Step-1: a vertex with neighbourhood probability `≤ √β`. -/
  | step1 (v : V) (hlow : vertexNeighborhoodProb E v ≤ Real.sqrt β) :
      PivotData E β
  /-- Step-2: a non-transitive triplet whose central vertex has
      neighbourhood probability `> √β`. -/
  | step2 (v_a v_b v_c : V)
      (htri : nonTransitiveTriplet E v_a v_b v_c)
      (hhigh : Real.sqrt β < vertexNeighborhoodProb E v_a) :
      PivotData E β

/--
**Pivot existence**: for any non-transitive relation `E` with β-bound,
some pivot data exists.

If some vertex has low neighbourhood, take it as Step-1.  Otherwise all
vertices have high neighbourhood; since `E` is not transitive, pick a
non-transitive triplet and use the central vertex (which has high
neighbourhood) as the Step-2 pivot.
-/
lemma exists_pivotData
    (E : V → V → Prop) (hnotTrans : ¬ IsTransitive E)
    {β : ℝ} (_hβ_nonneg : 0 ≤ β) :
    Nonempty (PivotData (V := V) E β) := by
  classical
  -- Case split on whether some vertex has low neighbourhood.
  by_cases hlow : ∃ v : V, vertexNeighborhoodProb E v ≤ Real.sqrt β
  · obtain ⟨v, hv⟩ := hlow
    exact ⟨PivotData.step1 v hv⟩
  · -- All vertices high.
    push Not at hlow
    -- E not transitive → exists a non-transitive triplet.
    have h_tri : ∃ v_a v_b v_c : V, nonTransitiveTriplet E v_a v_b v_c := by
      unfold IsTransitive at hnotTrans
      push Not at hnotTrans
      exact hnotTrans
    obtain ⟨v_a, v_b, v_c, htri⟩ := h_tri
    exact ⟨PivotData.step2 v_a v_b v_c htri (hlow v_a)⟩

/-! ### Single-step result of applying the algorithm -/

/--
**One-step deletion**.  Apply a single pivot:

* `step1 v _`  → delete all edges incident to `v`,
* `step2 v_a _ _ _ _`  → delete all edges incident to `v_a` (a degenerate
  stand-in for the RS97 rectangle, which uses connected components; this
  version makes termination easy).

This is a strict subrelation of `E` for any pivot at a non-isolated
vertex; the strict decrease in edge count is the termination measure.
-/
def applyPivot (E : V → V → Prop) {β : ℝ}
    (p : PivotData (V := V) E β) : V → V → Prop :=
  match p with
  | PivotData.step1 v _ =>
      fun u w => E u w ∧ u ≠ v ∧ w ≠ v
  | PivotData.step2 v_a _ _ _ _ =>
      fun u w => E u w ∧ u ≠ v_a ∧ w ≠ v_a

/--
Applying a pivot produces a sub-relation of `E`.
-/
lemma applyPivot_subrelation (E : V → V → Prop) {β : ℝ}
    (p : PivotData (V := V) E β) :
    ∀ u v, applyPivot E p u v → E u v := by
  intro u v h
  rcases p <;> exact h.1

/-! ### Edge count as termination measure -/

/--
**Edge count** of a relation `E` over a finite vertex type, counted
as ordered pairs.  This is the termination measure for the Lemma 2
recursion: each pivot application strictly decreases it.
-/
def edgeCount (E : V → V → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : V × V => E p.1 p.2)).card

/-- Edge count of a strict subrelation is strictly less. -/
lemma edgeCount_lt_of_strict_sub
    (E E' : V → V → Prop)
    (hsub : ∀ u v, E' u v → E u v)
    (u₀ v₀ : V) (hE : E u₀ v₀) (hnE' : ¬ E' u₀ v₀) :
    edgeCount E' < edgeCount E := by
  classical
  unfold edgeCount
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset (fun p hp => ?_) |>.mpr ⟨(u₀, v₀), ?_, ?_⟩
  · rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hsub p.1 p.2 hp.2⟩
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hE⟩
  · rw [Finset.mem_filter]
    push Not
    intro _
    exact hnE'

/--
**Pivot application strictly decreases the edge count**, provided the
pivot is at a non-isolated vertex.

* For a Step-1 pivot `v`, the vertex has at least one edge incident
  in `E`; that edge is deleted.
* For a Step-2 pivot `v_a` from a non-transitive triplet, the centre
  has at least two edges (to `v_b` and `v_c`); at least one is deleted.
-/
lemma edgeCount_applyPivot_lt
    (E : V → V → Prop) {β : ℝ} (p : PivotData (V := V) E β)
    (hex_edge : ∃ u v : V,
      E u v ∧ ¬ applyPivot E p u v) :
    edgeCount (applyPivot E p) < edgeCount E := by
  obtain ⟨u, v, hE, hnE'⟩ := hex_edge
  exact edgeCount_lt_of_strict_sub E (applyPivot E p)
    (applyPivot_subrelation E p) u v hE hnE'

/--
**For a Step-1 pivot at vertex `v`** with `E v w` for some `w`, the
pivot strictly decreases the edge count.
-/
lemma edgeCount_step1_lt
    (E : V → V → Prop) (v : V) {β : ℝ}
    (hlow : vertexNeighborhoodProb E v ≤ Real.sqrt β)
    (w : V) (hEw : E v w) :
    edgeCount (applyPivot E (PivotData.step1 v hlow)) < edgeCount E := by
  refine edgeCount_applyPivot_lt E _ ⟨v, w, hEw, ?_⟩
  -- After step-1 deletion, the edge (v, w) is gone because u = v.
  intro h
  exact h.2.1 rfl

/--
**For a Step-2 pivot at the centre `v_a`** of a non-transitive triplet,
the edge `(v_a, v_c)` is deleted (since `v_a = v_a`).
-/
lemma edgeCount_step2_lt
    (E : V → V → Prop) (v_a v_b v_c : V) {β : ℝ}
    (htri : nonTransitiveTriplet E v_a v_b v_c)
    (hhigh : Real.sqrt β < vertexNeighborhoodProb E v_a) :
    edgeCount (applyPivot E (PivotData.step2 v_a v_b v_c htri hhigh)) <
      edgeCount E := by
  refine edgeCount_applyPivot_lt E _ ⟨v_a, v_c, htri.2.1, ?_⟩
  intro h
  exact h.2.1 rfl

/--
**Single-edge deletion**: drop one specific edge from `E`.  This is
the simplest possible deletion step, used in the existence proof of a
transitive subrelation below, where only termination is needed, not a
loss bound.  The Step-1 / Step-2 deletions of the paper's algorithm, whose
loss the Lemma 2 bound controls, are `applyPivot`.
-/
def deleteOneEdge (E : V → V → Prop) (u₀ v₀ : V) : V → V → Prop :=
  fun u v => E u v ∧ ¬ (u = u₀ ∧ v = v₀)

omit [Fintype V] in
/-- `deleteOneEdge` is a sub-relation. -/
lemma deleteOneEdge_subrelation (E : V → V → Prop) (u₀ v₀ : V) :
    ∀ u v, deleteOneEdge E u₀ v₀ u v → E u v := fun _ _ h => h.1

/-- `deleteOneEdge` strictly decreases the edge count when the
deleted edge is present. -/
lemma edgeCount_deleteOneEdge_lt (E : V → V → Prop) (u₀ v₀ : V)
    (hE : E u₀ v₀) :
    edgeCount (deleteOneEdge E u₀ v₀) < edgeCount E := by
  refine edgeCount_lt_of_strict_sub E (deleteOneEdge E u₀ v₀)
    (deleteOneEdge_subrelation E u₀ v₀) u₀ v₀ hE ?_
  intro h
  exact h.2 ⟨rfl, rfl⟩

/--
**Existence of a transitive subrelation** by recursion on edge count.

For any finite-vertex relation `E`, there exists a sub-relation `E' ⊆ E`
that is transitive.  The proof iteratively deletes one offending edge
from each non-transitive triplet; termination follows from the strict
decrease in edge count.

This is the *existence* part of Lemma 2, with no bound on `ψ(loss)`.  It needs no β-bound
assumption; bounding the loss requires the RS97 §5 algorithm and its accounting.
-/
theorem exists_transitive_subrelation
    (E : V → V → Prop) :
    ∃ E' : V → V → Prop,
      (∀ u v, E' u v → E u v) ∧ IsTransitive E' := by
  classical
  -- Strong induction on the edge count.
  suffices h : ∀ n : ℕ, ∀ E : V → V → Prop, edgeCount E = n →
      ∃ E' : V → V → Prop, (∀ u v, E' u v → E u v) ∧ IsTransitive E' by
    exact h (edgeCount E) E rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E hcount
    by_cases hTrans : IsTransitive E
    · exact ⟨E, fun _ _ h => h, hTrans⟩
    · -- E not transitive: extract a non-transitive triplet, delete one edge,
      -- recurse.
      have h_tri : ∃ v_a v_b v_c : V, nonTransitiveTriplet E v_a v_b v_c := by
        unfold IsTransitive at hTrans
        push Not at hTrans
        exact hTrans
      obtain ⟨v_a, v_b, v_c, htri⟩ := h_tri
      -- Delete the edge (v_a, v_c) (which exists since (v_a, v_b, v_c) is
      -- non-transitive: ¬E v_a v_b ∧ E v_a v_c ∧ E v_c v_b).
      set E' := deleteOneEdge E v_a v_c with hE'_def
      have h_lt : edgeCount E' < edgeCount E :=
        edgeCount_deleteOneEdge_lt E v_a v_c htri.2.1
      have h_lt_n : edgeCount E' < n := hcount ▸ h_lt
      obtain ⟨E'', hsub'', htrans''⟩ := ih (edgeCount E') h_lt_n E' rfl
      refine ⟨E'', ?_, htrans''⟩
      intro u v huv
      exact deleteOneEdge_subrelation E v_a v_c u v (hsub'' u v huv)

/-- If `E` is already transitive, take `E' = E` and the edge loss is `0`. -/
lemma rs97_lemma2_of_transitive
    (E : V → V → Prop) (hE : IsTransitive E) {β : ℝ}
    (_hβ : BetaBoundLe E β) (_hβ_nonneg : 0 ≤ β) :
    ∃ E' : V → V → Prop,
      (∀ u v, E' u v → E u v) ∧
      IsTransitive E' ∧
      edgeProb (relDiff E E') ≤ 3 * Real.sqrt β := by
  refine ⟨E, fun _ _ h => h, hE, ?_⟩
  -- relDiff E E = ∅: 0 ≤ 3√β.
  have h_diff_empty : ∀ u v, ¬ relDiff E E u v := by
    intro u v ⟨_, h⟩; exact h ‹E u v›
  have h_eq_zero : edgeProb (relDiff E E) = 0 := by
    unfold edgeProb
    have : Finset.univ.filter (fun p : V × V => relDiff E E p.1 p.2) = ∅ := by
      ext p; simp [h_diff_empty p.1 p.2]
    rw [this]; simp
  rw [h_eq_zero]
  have : (0 : ℝ) ≤ Real.sqrt β := Real.sqrt_nonneg _
  linarith

/-! ### Connected components for the algorithm

We use the **reflexive transitive closure** of the symmetric relation
`E` as the connectivity relation.  For a symmetric `E`, this coincides
with the usual graph connectivity.
-/

/--
**Reachability**: the reflexive transitive closure of a relation `E`.
Two vertices `u, v` are reachable from each other if there is a chain
`u = u₀, u₁, …, u_n = v` with each consecutive pair related by `E`.
-/
def reachable (E : V → V → Prop) : V → V → Prop :=
  Relation.ReflTransGen E

omit [Fintype V] in
/-- Reflexivity of `reachable`. -/
lemma reachable_refl (E : V → V → Prop) (v : V) : reachable E v v :=
  Relation.ReflTransGen.refl

omit [Fintype V] in
/-- Transitivity of `reachable`. -/
lemma reachable_trans (E : V → V → Prop) {u v w : V}
    (h₁ : reachable E u v) (h₂ : reachable E v w) :
    reachable E u w :=
  Relation.ReflTransGen.trans h₁ h₂

omit [Fintype V] in
/-- A single edge gives reachability. -/
lemma reachable_of_edge (E : V → V → Prop) {u v : V} (h : E u v) :
    reachable E u v :=
  Relation.ReflTransGen.single h

omit [Fintype V] in
/--
**Symmetric reachability** for a symmetric relation `E`: if `reachable
E u v` then `reachable E v u`.
-/
lemma reachable_symm (E : V → V → Prop)
    (hE_symm : ∀ u v, E u v → E v u) :
    ∀ u v, reachable E u v → reachable E v u := by
  intro u v h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hb ih => exact Relation.ReflTransGen.head (hE_symm _ _ hb) ih

/--
**Connected component** of a vertex `v` in `E`: the finset of all
vertices reachable from `v`.
-/
noncomputable def componentOf (E : V → V → Prop) (v : V) :
    Finset V := by
  classical
  exact (Finset.univ : Finset V).filter (fun u => reachable E v u)

/-- A vertex is in its own component. -/
lemma self_mem_componentOf (E : V → V → Prop) (v : V) :
    v ∈ componentOf E v := by
  classical
  unfold componentOf
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, reachable_refl E v⟩

/-- Neighbours are in the component (for any relation). -/
lemma neighbor_mem_componentOf (E : V → V → Prop) {v w : V}
    (hE : E v w) : w ∈ componentOf E v := by
  classical
  unfold componentOf
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, reachable_of_edge E hE⟩

/-! ### Step-2 rectangle: the bipartite cut at a high-N pivot

Given a vertex `v` and a relation `E`, the **Step-2 rectangle** is
`(C(v) \ N(v)) × N(v)`, where `C(v)` is the connected component and
`N(v)` is the neighbourhood of `v` in `E`.  The algorithm deletes all
edges in `E ∩ rectangle`.
-/

/-- Neighbourhood of `v` in `E` (as a Finset). -/
noncomputable def neighborhoodFinset
    (E : V → V → Prop) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w => E v w)

/--
**Step-2 rectangle pieces**: `D(v) := C(v) \ N(v)` (the "disconnected
side" — vertices in `v`'s component but not its neighbours).
-/
noncomputable def step2D (E : V → V → Prop) (v : V) :
    Finset V := componentOf E v \ neighborhoodFinset E v

/-- Step-2 deletion: edges with one endpoint in `D(v)` and the other
in `N(v)`. -/
noncomputable def step2Deletion (E : V → V → Prop) (v : V) :
    V → V → Prop :=
  fun u w => E u w ∧
    ((u ∈ step2D E v ∧ w ∈ neighborhoodFinset E v) ∨
     (u ∈ neighborhoodFinset E v ∧ w ∈ step2D E v))

/-- Step-2 result: delete the rectangle edges from `E`. -/
noncomputable def applyStep2Rectangle
    (E : V → V → Prop) (v : V) : V → V → Prop :=
  fun u w => E u w ∧ ¬ step2Deletion E v u w

/-- Applying a Step-2 rectangle deletion yields a sub-relation. -/
lemma applyStep2Rectangle_subrelation
    (E : V → V → Prop) (v : V) :
    ∀ u w, applyStep2Rectangle E v u w → E u w :=
  fun _ _ h => h.1

/-! ### Algorithm state and one-step transition

We package the algorithm's running state — the current relation, the
accumulated Step-1 vertex finset, and the accumulated Step-2 rectangle
list — into a structure.  The recursion below maintains this state
across iterations.
-/

/--
**Algorithm state.**  Carries the algorithm's current data as the
deletion loop progresses.  Indexed by the *original* relation
`E_orig` (which never changes) and the bound `β`.
-/
structure AlgoState (E_orig : V → V → Prop) (β : ℝ) where
  /-- Current relation (always a sub-relation of `E_orig`). -/
  Ecur : V → V → Prop
  /-- Sub-relation invariant. -/
  hsub : ∀ u v, Ecur u v → E_orig u v
  /-- Step-1 vertices collected so far. -/
  S : Finset V
  /-- All Step-1 vertices had low neighbourhood in `E_orig` when added. -/
  hS_low : ∀ v ∈ S, vertexNeighborhoodProb E_orig v ≤ Real.sqrt β
  /-- Step-2 deletions so far (union over all rectangles applied). -/
  step2Del : V → V → Prop
  /-- A real-valued bound on the Step-2 edge probability accumulated. -/
  step2Bound : ℝ
  /-- The accumulated Step-2 edge probability is bounded by `step2Bound`. -/
  hstep2 : edgeProb step2Del ≤ step2Bound

/--
**Initial state.**  Start with `Ecur = E_orig`, empty `S`, empty
`step2Del`, zero Step-2 bound.
-/
noncomputable def AlgoState.initial
    (E_orig : V → V → Prop) (β : ℝ) : AlgoState (V := V) E_orig β where
  Ecur := E_orig
  hsub := fun _ _ h => h
  S := ∅
  hS_low := fun v hv => by simp at hv
  step2Del := fun _ _ => False
  step2Bound := 0
  hstep2 := by
    -- ψ(∅) = 0
    unfold edgeProb
    have hfilter :
        (Finset.univ.filter (fun p : V × V => False)).card = 0 := by
      rw [Finset.card_eq_zero]
      ext p; simp
    simp only [hfilter, Nat.cast_zero, zero_div, le_refl]

/-! ### One-step transition

Given a non-transitive algorithm state, advance by one deletion.  The strict decrease in
`edgeCount` is the termination measure.

`algoStep` deletes a single edge of a non-transitive triplet. This keeps the `AlgoState`
invariants without touching `S` or `step2Del`, but it does not follow the paper's Step-1/Step-2
pivots: those would have to preserve `hS_low` (the paper's Step-1 pivot is chosen by its
neighbourhood in the *current* graph, not in `E_orig`) and the disjointness of Step-2
rectangles.
-/

/--
**Bundled one-step result**: the new `AlgoState` plus a proof that
`edgeCount` strictly decreased.

`algoStep` uses `deleteOneEdge` of an explicit non-transitive-triplet edge, which always
decreases the edge count strictly (the deleted edge exists).

The RS97 algorithm would use `applyPivot` with a Step-1 or
Step-2 pivot; the single-edge version gives termination but only the trivial
loss bound.
-/
structure AlgoStepResult (E_orig : V → V → Prop) (β : ℝ)
    (oldEcur : V → V → Prop) where
  newState : AlgoState (V := V) E_orig β
  decrease : edgeCount newState.Ecur < edgeCount oldEcur

/--
**One-step transition**: pick a non-transitive triplet and delete its
"middle" edge `(v_a, v_c)`.  Returns the new state bundled with the
decrease witness.
-/
noncomputable def algoStep (E_orig : V → V → Prop) {β : ℝ}
    (state : AlgoState (V := V) E_orig β)
    (hnotTrans : ¬ IsTransitive state.Ecur) :
    AlgoStepResult (V := V) E_orig β state.Ecur :=
  let h_tri : ∃ v_a v_b v_c : V,
      nonTransitiveTriplet state.Ecur v_a v_b v_c := by
    classical
    unfold IsTransitive at hnotTrans
    push Not at hnotTrans
    exact hnotTrans
  let v_a : V := h_tri.choose
  let h_tri2 : ∃ v_b v_c : V,
      nonTransitiveTriplet state.Ecur v_a v_b v_c := h_tri.choose_spec
  let v_b : V := h_tri2.choose
  let h_tri3 : ∃ v_c : V,
      nonTransitiveTriplet state.Ecur v_a v_b v_c := h_tri2.choose_spec
  let v_c : V := h_tri3.choose
  let htriplet : nonTransitiveTriplet state.Ecur v_a v_b v_c :=
    h_tri3.choose_spec
  -- The middle component of the triplet gives `state.Ecur v_a v_c`.
  let hac : state.Ecur v_a v_c := htriplet.2.1
  {
    newState := {
      Ecur := deleteOneEdge state.Ecur v_a v_c,
      hsub := fun u w h => state.hsub u w
        (deleteOneEdge_subrelation state.Ecur v_a v_c u w h),
      S := state.S,
      hS_low := state.hS_low,
      step2Del := state.step2Del,
      step2Bound := state.step2Bound,
      hstep2 := state.hstep2
    },
    decrease := edgeCount_deleteOneEdge_lt state.Ecur v_a v_c hac
  }

/--
**Strict decrease**.  Applying `algoStep` strictly decreases the edge
count.  Since `algoStep` uses `deleteOneEdge` of an explicit non-
transitive-triplet edge `(v_a, v_c)` (which exists by the triplet
structure), the decrease follows from `edgeCount_deleteOneEdge_lt`.

The bundled `decrease` field records the strict decrease for the triplet
selected by `algoStep`; this lemma projects that proved field.
-/
lemma edgeCount_algoStep_lt (E_orig : V → V → Prop) {β : ℝ}
    (state : AlgoState (V := V) E_orig β)
    (hnotTrans : ¬ IsTransitive state.Ecur) :
    edgeCount (algoStep E_orig state hnotTrans).newState.Ecur <
      edgeCount state.Ecur :=
  (algoStep E_orig state hnotTrans).decrease

/-! ### Main recursion (run the algorithm to completion) -/

/--
**Run the algorithm to completion**: iterate `algoStep` until `Ecur`
is transitive.  By strong induction on `edgeCount`, the recursion
terminates and produces an `AlgoState` with transitive `Ecur`.

The recursion uses `Nat.strongRecOn` on the edge count.
-/
noncomputable def runAlgorithm (E_orig : V → V → Prop) {β : ℝ} :
    { final : AlgoState (V := V) E_orig β // IsTransitive final.Ecur } := by
  classical
  -- We prove a stronger statement parameterised by edge count, using
  -- `Nat.strongRecOn` (works on `Type`-valued motives, unlike
  -- `Nat.strong_induction_on` which targets `Prop`).
  suffices h : ∀ (n : ℕ), ∀ (state : AlgoState (V := V) E_orig β),
      edgeCount state.Ecur = n →
      { final : AlgoState (V := V) E_orig β // IsTransitive final.Ecur } by
    exact h (edgeCount (AlgoState.initial (V := V) E_orig β).Ecur)
      (AlgoState.initial (V := V) E_orig β) rfl
  intro n
  refine Nat.strongRecOn n (fun n ih state hcount => ?_)
  by_cases hTrans : IsTransitive state.Ecur
  · exact ⟨state, hTrans⟩
  · let result := algoStep E_orig state hTrans
    have h_lt : edgeCount result.newState.Ecur < n :=
      hcount ▸ result.decrease
    exact ih (edgeCount result.newState.Ecur) h_lt result.newState rfl

/-! ### What the paper's loss bound additionally needs

`rs97_lemma2_via_step12_data` turns Step-1/Step-2 deletion data into the `3·√β` bound. Producing
that data from a run of the paper's algorithm requires:

1. a **single-step transition** that, given a non-transitive state with the current
   `β`-bound, advances by exactly one Step-1 or Step-2 iteration, strictly decreasing the edge
   count, with **termination** retaining the accounting data (`runAlgorithm` proves
   termination only for the single-edge recursion);
2. the **cover invariant**: after the recursion completes (Ecur transitive),
   `relDiff E_orig final.Ecur ⊆ (S-incident edges) ∪ step2Del`;
3. the **disjointness invariant** for Step-2 rectangles: for distinct
   iterations `i ≠ i'`, `T_i = D_i × N_i` and `T_{i'} = D_{i'} × N_{i'}`
   are disjoint subsets of `V × V`.  This depends on the choice
   `D_i = C_i \ N_i(v_a)` (the connected component of the pivot minus its neighbours);
   RS97 §5 asserts it without detailed proof;
4. the **per-iteration deletion bound** for Step-2: `ψ(deleted_i) ≤
   β · ψ(D_i)`, which uses the original-`E` β-bound applied to non-
   edges of the current `E_i` (this requires the additional invariant
   that `v_i` and `v ∈ D_i` are also non-adjacent in `E_orig`).

Items 3 and 4 are invariants of the specific pivot-selection strategy, which RS97 §5 treats as
clear.  They are not formalized in this file.  Given them, the data would be built by recursion
on the edge count: pick a pivot with `exists_pivotData`, recurse on the smaller relation, and
extend the returned data by the new Step-1 vertex (added to `S`) or the new Step-2 rectangle.
-/

/-! ### Weak Lemma 2

The weak version of Lemma 2 — existence of a transitive subrelation
with the *trivial* `ψ(loss) ≤ 1` bound — follows from
`runAlgorithm`.  This covers the easy regime `β ≥ 1/9`
of RS97 Lemma 2, where `3·√β ≥ 1`.
-/

/--
**Weak RS97 Lemma 2** (existence with trivial loss bound).

For any finite-vertex relation `E`, there exists a transitive
sub-relation `E' ⊆ E` with `ψ(relDiff E E') ≤ 1`.

`runAlgorithm` produces
a transitive `E' ⊆ E` by repeatedly deleting non-transitive-triplet
edges, and the loss is bounded trivially by `edgeProb_le_one`.

The RS97 bound `3·√β` for the case `β < 1/9` requires
deletion tracking through the algorithm; see the section above for the invariants involved.
-/
theorem rs97_lemma2_weak (E : V → V → Prop) :
    ∃ E' : V → V → Prop,
      (∀ u v, E' u v → E u v) ∧
      IsTransitive E' ∧
      edgeProb (relDiff E E') ≤ 1 := by
  obtain ⟨final, htrans⟩ := runAlgorithm (V := V) E (β := (0 : ℝ))
  refine ⟨final.Ecur, final.hsub, htrans, ?_⟩
  exact edgeProb_le_one _

end

end
end PCP.RazSafra
