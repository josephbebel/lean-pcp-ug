import Games.FeigeKilian.Orientation
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Feige--Kilian: expansion of random regular graphs

The random-graph argument of Section 5.1 of Feige--Kilian counts the edges induced by small vertex
sets. This file relates that count to the cut-expansion predicate `edgeExpansionAtLeast` for
regular graphs, and proves the union-bound and extraction steps: if, in a finite family of
`δ`-regular graphs, fewer graphs than the whole family have a small set with too many induced
edges, some graph in the family expands every small set. The asymptotic version takes the
vanishing of the bad-graph ratio as a hypothesis; the enumeration estimate for random regular
graphs that supplies it is not part of this file.
-/

namespace Games.FeigeKilian
section

open scoped BigOperators
open Filter
open scoped Topology
noncomputable section
open Classical

/-- The number of edges of `H` with both endpoints in `Q`, i.e. the number of edges of the
induced subgraph on `Q`. `internalNeighborSum H Q` counts the same edges with orientation, hence
is twice this number (`internalNeighborSum_eq_twice_internalEdgeCount`). -/
noncomputable def internalEdgeCount
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] (Q : Finset V) : ℕ :=
  let K : SimpleGraph Q := SimpleGraph.comap (fun v : Q => v.1) H
  K.edgeFinset.card

theorem internalNeighborSum_eq_twice_internalEdgeCount
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] (Q : Finset V) :
    internalNeighborSum H Q = 2 * internalEdgeCount H Q := by
  classical
  let K : SimpleGraph Q := SimpleGraph.comap (fun v : Q => v.1) H
  have hsum : internalNeighborSum H Q = ∑ v : Q, K.degree v := by
    unfold internalNeighborSum
    rw [← Finset.sum_attach]
    simp only [Finset.univ_eq_attach]
    apply Finset.sum_congr rfl
    intro v hv
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hmap :
        (K.neighborFinset v).map (Function.Embedding.subtype (fun x => x ∈ Q)) =
          (H.neighborFinset v.1).filter (fun u => u ∈ Q) := by
      ext u
      simp [K, SimpleGraph.comap_adj]
    have hcard := congrArg Finset.card hmap
    simpa using hcard.symm
  rw [hsum]
  change (∑ v : Q, K.degree v) = 2 * K.edgeFinset.card
  exact K.sum_degrees_eq_twice_card_edges

/-- In a `δ`-regular graph every vertex set `Q` induces at most `δ * |Q| / 2` edges, in the form
`2 * internalEdgeCount H Q ≤ δ * |Q|`. -/
theorem internalEdgeCount_le_half_degree_card
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] (δ : ℕ) (Q : Finset V)
    (hreg : H.IsRegularOfDegree δ) :
    2 * internalEdgeCount H Q ≤ δ * Q.card := by
  have hsum := internalNeighborSum_eq_external_add H δ Q hreg
  rw [internalNeighborSum_eq_twice_internalEdgeCount] at hsum
  omega

/-- For a `δ`-regular graph, the cut condition `edgeExpansionAtLeast H δ k Q`, i.e.
`4 * δ * |Q| ≤ 4 * E(Q, Qᶜ) + k * |Q|`, is equivalent to `4 * E(Q, Q) ≤ k * |Q|`, where `E(Q, Q)`
is the oriented count `internalNeighborSum H Q` of edges inside `Q`. -/
theorem edgeExpansionAtLeast_iff_internalNeighborSum_le
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] (δ k : ℕ) (Q : Finset V)
    (hreg : H.IsRegularOfDegree δ) :
    edgeExpansionAtLeast H δ k Q ↔
      4 * internalNeighborSum H Q ≤ k * Q.card := by
  have hsum := internalNeighborSum_eq_external_add H δ Q hreg
  have hscale :
      4 * δ * Q.card =
        4 * (internalNeighborSum H Q + externalNeighborSum H Q) := by
    calc
      4 * δ * Q.card = 4 * (δ * Q.card) := by ring
      _ = 4 * (internalNeighborSum H Q + externalNeighborSum H Q) := by rw [hsum]
  constructor
  · intro h
    change 4 * δ * Q.card ≤ 4 * externalNeighborSum H Q + k * Q.card at h
    rw [hscale] at h
    simp only [Nat.mul_add] at h
    omega
  · intro h
    change 4 * δ * Q.card ≤ 4 * externalNeighborSum H Q + k * Q.card
    rw [hscale]
    simp only [Nat.mul_add]
    omega

/-- The expansion condition in terms of the number of undirected edges inside `Q`:
`8 * internalEdgeCount H Q ≤ k * |Q|`. The factor `8` combines the two orientations counted by
`internalNeighborSum` and the factor `4` in `edgeExpansionAtLeast`. -/
theorem edgeExpansionAtLeast_iff_internalEdgeCount_le
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] (δ k : ℕ) (Q : Finset V)
    (hreg : H.IsRegularOfDegree δ) :
    edgeExpansionAtLeast H δ k Q ↔
      8 * internalEdgeCount H Q ≤ k * Q.card := by
  rw [edgeExpansionAtLeast_iff_internalNeighborSum_le H δ k Q hreg,
    internalNeighborSum_eq_twice_internalEdgeCount]
  omega

/-- The number of vertex sets of size at most `m` is at most `∑_{j ≤ m} (|V| choose j)`. -/
theorem admissible_vertex_set_count_le_choose_sum
    {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ) :
    ((Finset.univ : Finset (Finset V)).filter (fun Q => Q.card ≤ m)).card ≤
      ∑ j ∈ Finset.range (m + 1), Nat.choose (Fintype.card V) j := by
  classical
  let patterns : Finset (Finset V) :=
    (Finset.univ : Finset (Finset V)).filter (fun Q => Q.card ≤ m)
  let slices : Finset (Finset V) :=
    (Finset.range (m + 1)).biUnion
      (fun j => Finset.powersetCard j (Finset.univ : Finset V))
  have hcover : patterns ⊆ slices := by
    intro Q hQ
    have hQ' := Finset.mem_filter.mp hQ
    apply Finset.mem_biUnion.mpr
    refine ⟨Q.card, ?_, ?_⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hQ'.2)
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩
  have hpatterns :
      patterns.card =
        ((Finset.univ : Finset (Finset V)).filter (fun Q => Q.card ≤ m)).card := by
    rfl
  calc
    ((Finset.univ : Finset (Finset V)).filter (fun Q => Q.card ≤ m)).card =
        patterns.card := hpatterns.symm
    _ ≤ slices.card := Finset.card_le_card hcover
    _ ≤ ∑ j ∈ Finset.range (m + 1),
        (Finset.powersetCard j (Finset.univ : Finset V)).card := by
      simpa [slices] using
        (Finset.card_biUnion_le (s := Finset.range (m + 1))
          (t := fun j => Finset.powersetCard j (Finset.univ : Finset V)))
    _ = ∑ j ∈ Finset.range (m + 1), Nat.choose (Fintype.card V) j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.card_powersetCard]
      simp

/-- Union bound over vertex sets: if, for each set `Q` with `|Q| ≤ m`, at most `b` graphs of the
family have more than `k * |Q| / 8` edges inside `Q`, and the number of such sets times `b` is
less than the size of the family, then fewer graphs than the whole family have some such bad set. -/
theorem bad_graph_count_lt_of_fixed_set_count
    {V : Type*} [Fintype V] [DecidableEq V]
    (graphs : Finset (SimpleGraph V)) (k m b : ℕ)
    (hfixed : ∀ Q : Finset V, Q.card ≤ m →
      (graphs.filter (fun H =>
        ¬ (8 * internalEdgeCount H Q ≤ k * Q.card))).card ≤ b)
    (hcount :
      (Finset.univ.filter (fun Q : Finset V => Q.card ≤ m)).card * b < graphs.card) :
    (graphs.filter (fun H =>
      ∃ Q : Finset V, Q.card ≤ m ∧
        ¬ (8 * internalEdgeCount H Q ≤ k * Q.card))).card < graphs.card := by
  classical
  let admissible : Finset (Finset V) :=
    Finset.univ.filter (fun Q : Finset V => Q.card ≤ m)
  let badAt : Finset V → Finset (SimpleGraph V) := fun Q =>
    graphs.filter (fun H => ¬ (8 * internalEdgeCount H Q ≤ k * Q.card))
  let bad : Finset (SimpleGraph V) := graphs.filter (fun H =>
    ∃ Q : Finset V, Q.card ≤ m ∧
      ¬ (8 * internalEdgeCount H Q ≤ k * Q.card))
  let union : Finset (SimpleGraph V) := admissible.biUnion badAt
  have hsubset : bad ⊆ union := by
    intro H hH
    rcases (Finset.mem_filter.mp hH).2 with ⟨Q, hQ, hbad⟩
    rw [Finset.mem_biUnion]
    refine ⟨Q, ?_, ?_⟩
    · simp [admissible, hQ]
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hH).1, hbad⟩
  have hunion : union.card ≤ admissible.card * b := by
    change (admissible.biUnion badAt).card ≤ admissible.card * b
    apply Finset.card_biUnion_le_card_mul admissible badAt b
    intro Q hQ
    apply hfixed Q
    exact (Finset.mem_filter.mp hQ).2
  have hcount' : admissible.card * b < graphs.card := by
    simpa [admissible] using hcount
  have hbad : bad.card < graphs.card :=
    lt_of_le_of_lt (Finset.card_le_card hsubset)
      (lt_of_le_of_lt hunion hcount')
  simpa [bad] using hbad

/-- The union bound `bad_graph_count_lt_of_fixed_set_count` with the number of vertex sets of
size at most `m` replaced by `∑_{j ≤ m} (|V| choose j)`. -/
theorem bad_graph_count_lt_of_fixed_set_count_choose_sum
    {V : Type*} [Fintype V] [DecidableEq V]
    (graphs : Finset (SimpleGraph V)) (k m b : ℕ)
    (hfixed : ∀ Q : Finset V, Q.card ≤ m →
      (graphs.filter (fun H =>
        ¬ (8 * internalEdgeCount H Q ≤ k * Q.card))).card ≤ b)
    (hcount :
      (∑ j ∈ Finset.range (m + 1), Nat.choose (Fintype.card V) j) * b < graphs.card) :
    (graphs.filter (fun H =>
      ∃ Q : Finset V, Q.card ≤ m ∧
        ¬ (8 * internalEdgeCount H Q ≤ k * Q.card))).card < graphs.card := by
  have hsets := admissible_vertex_set_count_le_choose_sum (V := V) m
  have hcount' :
      (Finset.univ.filter (fun Q : Finset V => Q.card ≤ m)).card * b < graphs.card := by
    exact (Nat.mul_le_mul_right b hsets).trans_lt hcount
  exact bad_graph_count_lt_of_fixed_set_count graphs k m b hfixed hcount'

/-- Extraction step of the Section 5 argument: if every graph of a finite family is `δ`-regular and
fewer graphs than the whole family have a set `Q` with `|Q| ≤ m` and
`k * |Q| < 8 * internalEdgeCount H Q`, then some `δ`-regular graph satisfies
`edgeExpansionAtLeast H δ k Q` for every `Q` with `|Q| ≤ m`. -/
theorem exists_expanding_regular_graph_of_bad_count_lt
    {V : Type*} [Fintype V] [DecidableEq V]
    (graphs : Finset (SimpleGraph V)) (δ k m : ℕ)
    (hreg : ∀ H ∈ graphs, H.IsRegularOfDegree δ)
    (hbad :
      (graphs.filter (fun H =>
        ∃ Q : Finset V, Q.card ≤ m ∧
          ¬ (8 * internalEdgeCount H Q ≤ k * Q.card))).card < graphs.card) :
    ∃ H : SimpleGraph V,
      H.IsRegularOfDegree δ ∧
        ∀ Q : Finset V, Q.card ≤ m → edgeExpansionAtLeast H δ k Q := by
  classical
  let bad : Finset (SimpleGraph V) := graphs.filter (fun H =>
    ∃ Q : Finset V, Q.card ≤ m ∧
      ¬ (8 * internalEdgeCount H Q ≤ k * Q.card))
  have hbad_card : bad.card < graphs.card := by
    simpa [bad] using hbad
  obtain ⟨H, hHgraphs, hHbad⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card hbad_card
  refine ⟨H, hreg H hHgraphs, ?_⟩
  intro Q hQ
  rw [edgeExpansionAtLeast_iff_internalEdgeCount_le H δ k Q (hreg H hHgraphs)]
  by_contra hnot
  apply hHbad
  simp only [bad, Finset.mem_filter]
  exact ⟨hHgraphs, Q, hQ, hnot⟩

/-- Asymptotic form of the Section 5 random-graph step: for families of `δ`-regular graphs on
`Fin n` that are eventually nonempty and whose fraction of bad graphs (those with a set of size at
most `m n` inducing too many edges) tends to `0`, eventually some `δ`-regular graph on `Fin n`
expands every set of size at most `m n`. The convergence of the bad fraction is a hypothesis;
the enumeration estimate for random regular graphs is not proved here. -/
theorem eventually_exists_expanding_regular_graph_of_bad_ratio_tendsto_zero
    (graphs : ∀ n : ℕ, Finset (SimpleGraph (Fin n)))
    (δ k : ℕ) (m : ℕ → ℕ)
    (hreg : ∀ n : ℕ, ∀ H ∈ graphs n, H.IsRegularOfDegree δ)
    (hpositive : ∀ᶠ n : ℕ in atTop, 0 < (graphs n).card)
    (hprob :
      Tendsto
        (fun n : ℕ =>
          (((graphs n).filter (fun H =>
            ∃ Q : Finset (Fin n), Q.card ≤ m n ∧
              ¬ (8 * internalEdgeCount H Q ≤ k * Q.card))).card : ℝ) /
            ((graphs n).card : ℝ))
        atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,
      ∃ H : SimpleGraph (Fin n),
        H.IsRegularOfDegree δ ∧
          ∀ Q : Finset (Fin n), Q.card ≤ m n →
            edgeExpansionAtLeast H δ k Q := by
  classical
  have hratio : ∀ᶠ n : ℕ in atTop,
      (((graphs n).filter (fun H =>
        ∃ Q : Finset (Fin n), Q.card ≤ m n ∧
          ¬ (8 * internalEdgeCount H Q ≤ k * Q.card))).card : ℝ) /
        ((graphs n).card : ℝ) < 1 := by
    filter_upwards [hprob.eventually
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    intro n hn
    simpa using hn
  filter_upwards [hpositive, hratio] with n hnpos hnratio
  have hden : (0 : ℝ) < ((graphs n).card : ℝ) := by
    exact_mod_cast hnpos
  have hbadreal :
      (((graphs n).filter (fun H =>
        ∃ Q : Finset (Fin n), Q.card ≤ m n ∧
          ¬ (8 * internalEdgeCount H Q ≤ k * Q.card))).card : ℝ) <
        ((graphs n).card : ℝ) := by
    have hbadreal' := (div_lt_iff₀ hden).mp hnratio
    simpa only [one_mul] using hbadreal'
  have hbad :
      ((graphs n).filter (fun H =>
        ∃ Q : Finset (Fin n), Q.card ≤ m n ∧
          ¬ (8 * internalEdgeCount H Q ≤ k * Q.card))).card <
        (graphs n).card := by
    exact_mod_cast hbadreal
  exact exists_expanding_regular_graph_of_bad_count_lt
    (graphs n) δ k (m n) (hreg n) hbad

end
end
end Games.FeigeKilian
