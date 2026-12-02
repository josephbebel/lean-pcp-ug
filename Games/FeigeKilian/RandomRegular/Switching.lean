import Games.FeigeKilian.Configuration.Graph
import Games.FeigeKilian.RandomGraph
import Games.FeigeKilian.RandomRegular.PairingEvent
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Feige–Kilian: the switching argument for simple regular graphs

The fixed-set estimate for random `d`-regular graphs in Feige–Kilian's argument is proved by a
switching argument on simple regular graphs. This file proves its steps. A two-switch
(`twoSwitch`) replaces edges `ab`, `xy` by `ax`, `by`; under the usual four-vertex hypotheses it
preserves every vertex degree. The simple `d`-regular graphs on `Fin n` are split into strata by the
number of edges inside a fixed set `Q` (`simpleRegularGraphStratum`), and double counting of
switches between consecutive strata (`switchWitnessEquiv`) gives

`|S_{j+1}| * 2(j+1)(d(n - 2|Q|) + 2(j+1) - 2d²) ≤ |S_j| * (|Q| d - 2j)²`

(`card_adjacentStratum_mul_switchLower_le`). Iterating it bounds the number of graphs with more
than `k |Q| / 8` edges inside `Q` (`simpleGraphBadCarrier`) in terms of all simple `d`-regular
graphs (`card_simpleGraphBadCarrier_mul_raw_switch_denominator_le`).
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped Sym2

/-- The two-switch of `G` at `a, b, x, y`: delete the edges `ab` and `xy`, then add `ax` and `by`.

The hypotheses under which this is a degree-preserving switch of a simple graph (`ab`, `xy` edges,
`ax`, `by` non-edges, four distinct vertices) are hypotheses of the theorems below, not part of
the definition. -/
def twoSwitch {V : Type*} (G : SimpleGraph V) (a b x y : V) : SimpleGraph V :=
  (G.deleteEdges ({s(a, b), s(x, y)} : Set (Sym2 V))) ⊔
    SimpleGraph.fromEdgeSet ({s(a, x), s(b, y)} : Set (Sym2 V))

/-- Under the two-switch hypotheses, switching back along the two new edges (`twoSwitch` at
`a, x, b, y`) recovers `G`. This lets a switch be inverted from its image without choosing an
orientation of an unordered edge. -/
theorem twoSwitch_involutive
    {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (a b x y : V)
    (hdistinct : a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y)
    (hab : G.Adj a b) (hxy : G.Adj x y)
    (hax : ¬ G.Adj a x) (hby : ¬ G.Adj b y) :
    twoSwitch (twoSwitch G a b x y) a x b y = G := by
  classical
  ext u v
  simp [twoSwitch]
  constructor
  · intro h
    rcases h with h | h
    · exact h.1
    · rcases h.1 with (⟨hua, hvb⟩ | ⟨hub, hva⟩) | ⟨hux, hvy⟩ | ⟨huy, hvx⟩
      · subst u
        subst v
        exact hab
      · subst u
        subst v
        exact SimpleGraph.Adj.symm hab
      · subst u
        subst v
        exact hxy
      · subst u
        subst v
        exact SimpleGraph.Adj.symm hxy
  · intro huv
    by_cases hspecial :
        (u = a ∧ v = b ∨ u = b ∧ v = a) ∨
          u = x ∧ v = y ∨ u = y ∧ v = x
    · right
      exact ⟨hspecial, by
        rcases hspecial with (⟨hua, hvb⟩ | ⟨hub, hva⟩) | ⟨hux, hvy⟩ | ⟨huy, hvx⟩
        · subst u
          subst v
          exact hdistinct.1
        · subst u
          subst v
          exact Ne.symm hdistinct.1
        · subst u
          subst v
          exact hdistinct.2.2.2.2.2
        · subst u
          subst v
          exact Ne.symm hdistinct.2.2.2.2.2⟩
    · left
      refine ⟨huv, ?_⟩
      constructor
      · constructor
        · intro hua hvx
          subst u
          subst v
          exact hax huv
        · intro hux hva
          subst u
          subst v
          exact hax (SimpleGraph.Adj.symm huv)
      constructor
      · constructor
        · intro hub hvy
          subst u
          subst v
          exact hby huv
        · intro huy hvb
          subst u
          subst v
          exact hby (SimpleGraph.Adj.symm huv)
      constructor
      · constructor
        · intro hua hvb
          exact hspecial (Or.inl (Or.inl ⟨hua, hvb⟩))
        · intro hub hva
          exact hspecial (Or.inl (Or.inr ⟨hub, hva⟩))
      · constructor
        · intro hux hvy
          exact hspecial (Or.inr (Or.inl ⟨hux, hvy⟩))
        · intro huy hvx
          exact hspecial (Or.inr (Or.inr ⟨huy, hvx⟩))

theorem twoSwitch_neighborFinset_at_a
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b x y : V)
    [DecidableRel G.Adj] [DecidableRel (twoSwitch G a b x y).Adj]
    (hdistinct : a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y) :
    (twoSwitch G a b x y).neighborFinset a =
      insert x ((G.neighborFinset a).erase b) := by
  classical
  ext z
  rw [SimpleGraph.mem_neighborFinset]
  simp [twoSwitch]
  aesop

theorem twoSwitch_neighborFinset_at_b
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b x y : V)
    [DecidableRel G.Adj] [DecidableRel (twoSwitch G a b x y).Adj]
    (hdistinct : a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y) :
    (twoSwitch G a b x y).neighborFinset b =
      insert y ((G.neighborFinset b).erase a) := by
  classical
  ext z
  rw [SimpleGraph.mem_neighborFinset]
  simp [twoSwitch]
  aesop

theorem twoSwitch_neighborFinset_at_x
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b x y : V)
    [DecidableRel G.Adj] [DecidableRel (twoSwitch G a b x y).Adj]
    (hdistinct : a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y) :
    (twoSwitch G a b x y).neighborFinset x =
      insert a ((G.neighborFinset x).erase y) := by
  classical
  ext z
  rw [SimpleGraph.mem_neighborFinset]
  simp [twoSwitch]
  aesop

theorem twoSwitch_neighborFinset_at_y
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b x y : V)
    [DecidableRel G.Adj] [DecidableRel (twoSwitch G a b x y).Adj]
    (hdistinct : a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y) :
    (twoSwitch G a b x y).neighborFinset y =
      insert b ((G.neighborFinset y).erase x) := by
  classical
  ext z
  rw [SimpleGraph.mem_neighborFinset]
  simp [twoSwitch]
  aesop

/-- If `a, b ∈ Q`, `x, y ∉ Q` and `ab` is an edge, the two-switch at `a, b, x, y` lowers the
sum over `Q` of the number of neighbors in `Q` by exactly `2`: it removes the internal edge `ab`,
and the other changed edges have an endpoint outside `Q`. -/
theorem twoSwitch_internalNeighborSum_eq_sub_two
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b x y : V) (Q : Finset V)
    [DecidableRel G.Adj] [DecidableRel (twoSwitch G a b x y).Adj]
    (hdistinct : a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y)
    (hab : G.Adj a b) (haQ : a ∈ Q) (hbQ : b ∈ Q)
    (hxQ : x ∉ Q) (hyQ : y ∉ Q) :
    internalNeighborSum (twoSwitch G a b x y) Q =
      internalNeighborSum G Q - 2 := by
  classical
  have hterm :
      ∀ v ∈ Q,
        (((twoSwitch G a b x y).neighborFinset v).filter (fun u => u ∈ Q)).card +
            (if v = a then 1 else if v = b then 1 else 0) =
          ((G.neighborFinset v).filter (fun u => u ∈ Q)).card := by
    intro v hv
    by_cases hva : v = a
    · subst v
      rw [twoSwitch_neighborFinset_at_a G a b x y hdistinct]
      have hbmem : b ∈ (G.neighborFinset a).filter (fun u => u ∈ Q) := by
        simp [SimpleGraph.mem_neighborFinset, hab, hbQ]
      rw [Finset.filter_insert, Finset.filter_erase]
      simp only [hxQ, ↓reduceIte, Finset.card_erase_of_mem hbmem]
      have hpos : 0 < ((G.neighborFinset a).filter (fun u => u ∈ Q)).card :=
        Finset.card_pos.mpr ⟨b, hbmem⟩
      exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hpos))
    by_cases hvb : v = b
    · subst v
      rw [twoSwitch_neighborFinset_at_b G a b x y hdistinct]
      have hamem : a ∈ (G.neighborFinset b).filter (fun u => u ∈ Q) := by
        simp [SimpleGraph.mem_neighborFinset, SimpleGraph.Adj.symm hab, haQ]
      rw [Finset.filter_insert, Finset.filter_erase]
      simp only [hyQ, ↓reduceIte, Finset.card_erase_of_mem hamem]
      have hpos : 0 < ((G.neighborFinset b).filter (fun u => u ∈ Q)).card :=
        Finset.card_pos.mpr ⟨a, hamem⟩
      simp [Ne.symm hdistinct.1]
      exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hpos))
    have hvx : v ≠ x := by
      intro h
      subst v
      exact hxQ hv
    have hvy : v ≠ y := by
      intro h
      subst v
      exact hyQ hv
    have hneigh :
        (twoSwitch G a b x y).neighborFinset v = G.neighborFinset v := by
      ext z
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      simp [twoSwitch, hva, hvb, hvx, hvy]
    rw [hneigh]
    simp only [hva, hvb, ↓reduceIte, Nat.add_zero]
  unfold internalNeighborSum
  have hsum := Finset.sum_congr rfl hterm
  rw [Finset.sum_add_distrib] at hsum
  have hindicator :
      (∑ v ∈ Q, if v = a then 1 else if v = b then 1 else 0) = 2 := by
    have hsplit :
        ∀ v, (if v = a then 1 else if v = b then 1 else 0) =
          (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
      intro v
      by_cases hva : v = a
      · subst v
        simp [hdistinct.1]
      · by_cases hvb : v = b
        · subst v
          simp [Ne.symm hdistinct.1]
        · simp [hva, hvb]
    calc
      (∑ v ∈ Q, if v = a then 1 else if v = b then 1 else 0) =
          ∑ v ∈ Q, ((if v = a then 1 else 0) + (if v = b then 1 else 0)) := by
            apply Finset.sum_congr rfl
            intro v hv
            exact hsplit v
      _ = (∑ v ∈ Q, if v = a then 1 else 0) +
          (∑ v ∈ Q, if v = b then 1 else 0) := by
            rw [Finset.sum_add_distrib]
      _ = 2 := by
        simp [Finset.sum_ite_eq', haQ, hbQ]
  rw [hindicator] at hsum
  omega

theorem twoSwitch_internalEdgeCount_eq_sub_one
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b x y : V) (Q : Finset V)
    [DecidableRel G.Adj] [DecidableRel (twoSwitch G a b x y).Adj]
    (hdistinct : a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y)
    (hab : G.Adj a b) (haQ : a ∈ Q) (hbQ : b ∈ Q)
    (hxQ : x ∉ Q) (hyQ : y ∉ Q) :
    internalEdgeCount (twoSwitch G a b x y) Q = internalEdgeCount G Q - 1 := by
  have hsum := twoSwitch_internalNeighborSum_eq_sub_two G a b x y Q
    hdistinct hab haQ hbQ hxQ hyQ
  rw [internalNeighborSum_eq_twice_internalEdgeCount,
    internalNeighborSum_eq_twice_internalEdgeCount] at hsum
  omega

theorem twoSwitch_filteredNeighborFinset_at_a_eq_add_one
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b x y : V) (Q : Finset V)
    [DecidableRel G.Adj] [DecidableRel (twoSwitch G a x b y).Adj]
    (hdistinct : a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y)
    (hab : ¬ G.Adj a b) (hxQ : x ∉ Q) (hbQ : b ∈ Q) :
    (((twoSwitch G a x b y).neighborFinset a).filter (fun u => u ∈ Q)).card =
      ((G.neighborFinset a).filter (fun u => u ∈ Q)).card + 1 := by
  classical
  have hdistInv :
      a ≠ x ∧ a ≠ b ∧ a ≠ y ∧ x ≠ b ∧ x ≠ y ∧ b ≠ y := by
    exact ⟨hdistinct.2.1, hdistinct.1, hdistinct.2.2.1,
      Ne.symm hdistinct.2.2.2.1, hdistinct.2.2.2.2.2,
      hdistinct.2.2.2.2.1⟩
  rw [twoSwitch_neighborFinset_at_a G a x b y hdistInv]
  rw [Finset.filter_insert, Finset.filter_erase]
  have hxbad : x ∉ (G.neighborFinset a).filter (fun u => u ∈ Q) := by
    simp [hxQ]
  have hbnot : b ∉ (G.neighborFinset a).filter (fun u => u ∈ Q) := by
    simp [SimpleGraph.mem_neighborFinset, hab]
  simp [hxbad, hbnot, hbQ]

theorem twoSwitch_filteredNeighborFinset_at_b_eq_add_one
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b x y : V) (Q : Finset V)
    [DecidableRel G.Adj] [DecidableRel (twoSwitch G a x b y).Adj]
    (hdistinct : a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y)
    (hab : ¬ G.Adj a b) (hyQ : y ∉ Q) (haQ : a ∈ Q) :
    (((twoSwitch G a x b y).neighborFinset b).filter (fun u => u ∈ Q)).card =
      ((G.neighborFinset b).filter (fun u => u ∈ Q)).card + 1 := by
  classical
  have hdistInv :
      a ≠ x ∧ a ≠ b ∧ a ≠ y ∧ x ≠ b ∧ x ≠ y ∧ b ≠ y := by
    exact ⟨hdistinct.2.1, hdistinct.1, hdistinct.2.2.1,
      Ne.symm hdistinct.2.2.2.1, hdistinct.2.2.2.2.2,
      hdistinct.2.2.2.2.1⟩
  rw [twoSwitch_neighborFinset_at_x G a x b y hdistInv]
  rw [Finset.filter_insert, Finset.filter_erase]
  have hybad : y ∉ (G.neighborFinset b).filter (fun u => u ∈ Q) := by
    simp [hyQ]
  have hanot : a ∉ (G.neighborFinset b).filter (fun u => u ∈ Q) := by
    intro ha
    apply hab
    exact SimpleGraph.Adj.symm ((SimpleGraph.mem_neighborFinset G b a).1
      (Finset.mem_filter.mp ha).1)
  simp [hybad, hanot, haQ]

theorem twoSwitch_internalNeighborSum_eq_add_two
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b x y : V) (Q : Finset V)
    [DecidableRel G.Adj] [DecidableRel (twoSwitch G a x b y).Adj]
    (hdistinct : a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y)
    (hab : ¬ G.Adj a b) (haQ : a ∈ Q) (hbQ : b ∈ Q)
    (hxQ : x ∉ Q) (hyQ : y ∉ Q) :
    internalNeighborSum (twoSwitch G a x b y) Q =
      internalNeighborSum G Q + 2 := by
  classical
  have hterm :
      ∀ v ∈ Q,
        (((twoSwitch G a x b y).neighborFinset v).filter (fun u => u ∈ Q)).card =
          ((G.neighborFinset v).filter (fun u => u ∈ Q)).card +
            (if v = a then 1 else if v = b then 1 else 0) := by
    intro v hv
    by_cases hva : v = a
    · subst v
      rw [twoSwitch_filteredNeighborFinset_at_a_eq_add_one
        G a b x y Q hdistinct hab hxQ hbQ]
      simp only [↓reduceIte]
    by_cases hvb : v = b
    · subst v
      rw [twoSwitch_filteredNeighborFinset_at_b_eq_add_one
        G a b x y Q hdistinct hab hyQ haQ]
      simp [Ne.symm hdistinct.1]
    have hvx : v ≠ x := by
      intro h
      subst v
      exact hxQ hv
    have hvy : v ≠ y := by
      intro h
      subst v
      exact hyQ hv
    have hneigh :
        (twoSwitch G a x b y).neighborFinset v = G.neighborFinset v := by
      ext z
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      simp [twoSwitch, hva, hvb, hvx, hvy]
    rw [hneigh]
    simp only [hva, hvb, ↓reduceIte, Nat.add_zero]
  unfold internalNeighborSum
  have hsum := Finset.sum_congr rfl hterm
  rw [Finset.sum_add_distrib] at hsum
  have hindicator :
      (∑ v ∈ Q, if v = a then 1 else if v = b then 1 else 0) = 2 := by
    have hsplit :
        ∀ v, (if v = a then 1 else if v = b then 1 else 0) =
          (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
      intro v
      by_cases hva : v = a
      · subst v
        simp [hdistinct.1]
      · by_cases hvb : v = b
        · subst v
          simp [Ne.symm hdistinct.1]
        · simp [hva, hvb]
    calc
      (∑ v ∈ Q, if v = a then 1 else if v = b then 1 else 0) =
          ∑ v ∈ Q, ((if v = a then 1 else 0) + (if v = b then 1 else 0)) := by
            apply Finset.sum_congr rfl
            intro v hv
            exact hsplit v
      _ = (∑ v ∈ Q, if v = a then 1 else 0) +
          (∑ v ∈ Q, if v = b then 1 else 0) := by
            rw [Finset.sum_add_distrib]
      _ = 2 := by
        simp [Finset.sum_ite_eq', haQ, hbQ]
  rw [hindicator] at hsum
  exact hsum

theorem twoSwitch_internalEdgeCount_eq_add_one
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b x y : V) (Q : Finset V)
    [DecidableRel G.Adj] [DecidableRel (twoSwitch G a x b y).Adj]
    (hdistinct : a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y)
    (hab : ¬ G.Adj a b) (haQ : a ∈ Q) (hbQ : b ∈ Q)
    (hxQ : x ∉ Q) (hyQ : y ∉ Q) :
    internalEdgeCount (twoSwitch G a x b y) Q = internalEdgeCount G Q + 1 := by
  have hsum := twoSwitch_internalNeighborSum_eq_add_two G a b x y Q
    hdistinct hab haQ hbQ hxQ hyQ
  rw [internalNeighborSum_eq_twice_internalEdgeCount,
    internalNeighborSum_eq_twice_internalEdgeCount] at hsum
  omega

/-- A neighbor-set replacement by one deleted and one inserted neighbor preserves degree. -/
theorem degree_eq_of_neighborFinset_eq_insert_erase
    {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) (v old new : V)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hneigh : H.neighborFinset v = insert new ((G.neighborFinset v).erase old))
    (hold : G.Adj v old) (hnew : ¬ G.Adj v new) :
    H.degree v = G.degree v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    hneigh, Finset.card_insert_eq_ite]
  have holdmem : old ∈ G.neighborFinset v :=
    (SimpleGraph.mem_neighborFinset G v old).2 hold
  have hnewnot : new ∉ (G.neighborFinset v).erase old := by
    simp [SimpleGraph.mem_neighborFinset, hnew]
  simp only [hnewnot, ↓reduceIte]
  rw [Finset.card_erase_of_mem holdmem]
  rw [SimpleGraph.card_neighborFinset_eq_degree]
  have hpos : 0 < G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨old, holdmem⟩
  exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hpos))

/-- A two-switch preserves every vertex degree under the two-switch hypotheses: `ab` and `xy` are
edges, `ax` and `by` are non-edges, and the four endpoints are distinct. -/
theorem twoSwitch_degree_eq
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b x y : V)
    [DecidableRel G.Adj] [DecidableRel (twoSwitch G a b x y).Adj]
    (hdistinct : a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y)
    (hab : G.Adj a b) (hxy : G.Adj x y)
    (hax : ¬ G.Adj a x) (hby : ¬ G.Adj b y) (v : V) :
    (twoSwitch G a b x y).degree v = G.degree v := by
  classical
  by_cases hva : v = a
  · subst v
    exact degree_eq_of_neighborFinset_eq_insert_erase G
      (twoSwitch G a b x y) a b x
      (twoSwitch_neighborFinset_at_a G a b x y hdistinct) hab hax
  by_cases hvb : v = b
  · subst v
    exact degree_eq_of_neighborFinset_eq_insert_erase G
      (twoSwitch G a b x y) b a y
      (twoSwitch_neighborFinset_at_b G a b x y hdistinct)
      (SimpleGraph.Adj.symm hab) hby
  by_cases hvx : v = x
  · subst v
    have hxa : ¬ G.Adj x a := by
      intro h
      exact hax (SimpleGraph.Adj.symm h)
    exact degree_eq_of_neighborFinset_eq_insert_erase G
      (twoSwitch G a b x y) x y a
      (twoSwitch_neighborFinset_at_x G a b x y hdistinct) hxy hxa
  by_cases hvy : v = y
  · subst v
    have hyb : ¬ G.Adj y b := by
      intro h
      exact hby (SimpleGraph.Adj.symm h)
    exact degree_eq_of_neighborFinset_eq_insert_erase G
      (twoSwitch G a b x y) y x b
      (twoSwitch_neighborFinset_at_y G a b x y hdistinct)
      (SimpleGraph.Adj.symm hxy) hyb
  · have hneigh :
        (twoSwitch G a b x y).neighborFinset v = G.neighborFinset v := by
      ext z
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      simp [twoSwitch, hva, hvb, hvx, hvy]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hneigh,
      SimpleGraph.card_neighborFinset_eq_degree]

theorem twoSwitch_isRegularOfDegree
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b x y : V) (d : ℕ)
    [DecidableRel G.Adj] [DecidableRel (twoSwitch G a b x y).Adj]
    (hreg : G.IsRegularOfDegree d)
    (hdistinct : a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y)
    (hab : G.Adj a b) (hxy : G.Adj x y)
    (hax : ¬ G.Adj a x) (hby : ¬ G.Adj b y) :
    (twoSwitch G a b x y).IsRegularOfDegree d := by
  intro v
  rw [twoSwitch_degree_eq G a b x y hdistinct hab hxy hax hby v,
    hreg.degree_eq]

/-- The stratum `j` of simple `d`-regular graphs on `Fin n` with respect to `Q`: those with exactly
`j` edges inside `Q`. -/
def simpleRegularGraphStratum (n d : ℕ) (Q : Finset (Fin n)) (j : ℕ) :=
  {G : simpleRegularGraphCarrier n d // internalEdgeCount G.1 Q = j}

noncomputable instance simpleRegularGraphStratumFintype
    (n d : ℕ) (Q : Finset (Fin n)) (j : ℕ) :
    Fintype (simpleRegularGraphStratum n d Q j) := by
  unfold simpleRegularGraphStratum
  infer_instance

/-- The down-switch from stratum `j` to stratum `j - 1`: for `a, b ∈ Q` and `x, y ∉ Q` distinct,
with `ab`, `xy` edges and `ax`, `by` non-edges, the two-switch at `a, b, x, y` removes one
internal edge and keeps the graph `d`-regular. -/
noncomputable def twoSwitchDownStratum
    {n d j : ℕ} (Q : Finset (Fin n))
    (G : simpleRegularGraphStratum n d Q j) (a b x y : Fin n)
    (hdistinct : a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y)
    (hab : G.1.1.Adj a b) (hxy : G.1.1.Adj x y)
    (haQ : a ∈ Q) (hbQ : b ∈ Q) (hxQ : x ∉ Q) (hyQ : y ∉ Q)
    (hax : ¬ G.1.1.Adj a x) (hby : ¬ G.1.1.Adj b y) :
    simpleRegularGraphStratum n d Q (j - 1) := by
  let H : SimpleGraph (Fin n) := twoSwitch G.1.1 a b x y
  have hreg : H.IsRegularOfDegree d := by
    apply twoSwitch_isRegularOfDegree G.1.1 a b x y d
      G.1.2 hdistinct hab hxy hax hby
  refine ⟨⟨H, hreg⟩, ?_⟩
  dsimp [H]
  have hE := twoSwitch_internalEdgeCount_eq_sub_one G.1.1 a b x y Q
    hdistinct hab haQ hbQ hxQ hyQ
  rw [hE, G.2]

/-- The up-switch from stratum `j` to stratum `j + 1`: for `a, b ∈ Q` and `x, y ∉ Q` distinct,
with `ax`, `by` edges and `ab`, `xy` non-edges, the two-switch at `a, x, b, y` adds the internal
edge `ab` and keeps the graph `d`-regular. -/
noncomputable def twoSwitchUpStratum
    {n d j : ℕ} (Q : Finset (Fin n))
    (G : simpleRegularGraphStratum n d Q j) (a b x y : Fin n)
    (hdistinct : a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y)
    (hax : G.1.1.Adj a x) (hby : G.1.1.Adj b y)
    (hab : ¬ G.1.1.Adj a b) (hxy : ¬ G.1.1.Adj x y)
    (haQ : a ∈ Q) (hbQ : b ∈ Q) (hxQ : x ∉ Q) (hyQ : y ∉ Q) :
    simpleRegularGraphStratum n d Q (j + 1) := by
  have hdistInv :
      a ≠ x ∧ a ≠ b ∧ a ≠ y ∧ x ≠ b ∧ x ≠ y ∧ b ≠ y := by
    exact ⟨hdistinct.2.1, hdistinct.1, hdistinct.2.2.1,
      Ne.symm hdistinct.2.2.2.1, hdistinct.2.2.2.2.2,
      hdistinct.2.2.2.2.1⟩
  let H : SimpleGraph (Fin n) := twoSwitch G.1.1 a x b y
  have hreg : H.IsRegularOfDegree d := by
    apply twoSwitch_isRegularOfDegree G.1.1 a x b y d
      G.1.2 hdistInv hax hby hab hxy
  refine ⟨⟨H, hreg⟩, ?_⟩
  dsimp [H]
  have hE := twoSwitch_internalEdgeCount_eq_add_one G.1.1 a b x y Q
    hdistinct hab haQ hbQ hxQ hyQ
  rw [hE, G.2]

/-- Ordered quadruples `(a, b, x, y)` of vertices. -/
abbrev Tuple4 (V : Type*) := V × V × V × V

/-- The condition for `(a, b, x, y)` to be a down-switch of `G` in stratum `j + 1`: `a, b ∈ Q`,
`x, y ∉ Q`, the four vertices are distinct, `ab` and `xy` are edges, and `ax` and `by` are
non-edges. -/
def downCondition {n d j : ℕ} (Q : Finset (Fin n))
    (G : simpleRegularGraphStratum n d Q (j + 1)) (t : Tuple4 (Fin n)) : Prop :=
  let a := t.1
  let b := t.2.1
  let x := t.2.2.1
  let y := t.2.2.2
  a ∈ Q ∧ b ∈ Q ∧ x ∉ Q ∧ y ∉ Q ∧
    (a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y) ∧
    G.1.1.Adj a b ∧ G.1.1.Adj x y ∧
    ¬ G.1.1.Adj a x ∧ ¬ G.1.1.Adj b y

/-- The condition for `(a, b, x, y)` to be an up-switch of `G` in stratum `j`: `a, b ∈ Q`,
`x, y ∉ Q`, the four vertices are distinct, `ax` and `by` are edges, and `ab` and `xy` are
non-edges. -/
def upCondition {n d j : ℕ} (Q : Finset (Fin n))
    (G : simpleRegularGraphStratum n d Q j) (t : Tuple4 (Fin n)) : Prop :=
  let a := t.1
  let b := t.2.1
  let x := t.2.2.1
  let y := t.2.2.2
  a ∈ Q ∧ b ∈ Q ∧ x ∉ Q ∧ y ∉ Q ∧
    (a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y) ∧
    G.1.1.Adj a x ∧ G.1.1.Adj b y ∧
    ¬ G.1.1.Adj a b ∧ ¬ G.1.1.Adj x y

/-- Pairs of a graph in stratum `j + 1` and a down-switch of it. -/
abbrev DownWitness (n d j : ℕ) (Q : Finset (Fin n)) :=
  {z : simpleRegularGraphStratum n d Q (j + 1) × Tuple4 (Fin n) //
    downCondition Q z.1 z.2}

/-- Pairs of a graph in stratum `j` and an up-switch of it. -/
abbrev UpWitness (n d j : ℕ) (Q : Finset (Fin n)) :=
  {z : simpleRegularGraphStratum n d Q j × Tuple4 (Fin n) //
    upCondition Q z.1 z.2}

/-- Performing a down-switch: the switched graph in stratum `j`, with the same quadruple, which is
an up-switch of it. -/
noncomputable def downToUp {n d j : ℕ} (Q : Finset (Fin n))
    (z : DownWitness n d j Q) : UpWitness n d j Q := by
  rcases z with ⟨⟨G, t⟩, hz⟩
  let a := t.1
  let b := t.2.1
  let x := t.2.2.1
  let y := t.2.2.2
  simp [downCondition] at hz
  rcases hz with ⟨haQ, hbQ, hxQ, hyQ, hdistinct, hab, hxy, hax, hby⟩
  let HGraph : SimpleGraph (Fin n) := twoSwitch G.1.1 a b x y
  have hreg : HGraph.IsRegularOfDegree d := by
    dsimp [HGraph]
    exact twoSwitch_isRegularOfDegree G.1.1 a b x y d
      G.1.2 hdistinct hab hxy hax hby
  have hcount : internalEdgeCount HGraph Q = j := by
    dsimp [HGraph]
    have hE := twoSwitch_internalEdgeCount_eq_sub_one G.1.1 a b x y Q
      hdistinct hab haQ hbQ hxQ hyQ
    rw [hE, G.2]
    omega
  let H : simpleRegularGraphStratum n d Q j := ⟨⟨HGraph, hreg⟩, hcount⟩
  have hstate :
      HGraph.Adj a x ∧ HGraph.Adj b y ∧
        ¬ HGraph.Adj a b ∧ ¬ HGraph.Adj x y := by
    dsimp [HGraph]
    simp [twoSwitch]
    aesop
  refine ⟨⟨H, t⟩, ?_⟩
  simpa [upCondition, a, b, x, y] using
    (show a ∈ Q ∧ b ∈ Q ∧ x ∉ Q ∧ y ∉ Q ∧
        (a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y) ∧
        H.1.1.Adj a x ∧ H.1.1.Adj b y ∧
        ¬ H.1.1.Adj a b ∧ ¬ H.1.1.Adj x y from
      ⟨haQ, hbQ, hxQ, hyQ, hdistinct, hstate.1, hstate.2.1,
        hstate.2.2.1, hstate.2.2.2⟩)

/-- Performing an up-switch: the switched graph in stratum `j + 1`, with the same quadruple, which
is a down-switch of it. -/
noncomputable def upToDown {n d j : ℕ} (Q : Finset (Fin n))
    (z : UpWitness n d j Q) : DownWitness n d j Q := by
  rcases z with ⟨⟨G, t⟩, hz⟩
  let a := t.1
  let b := t.2.1
  let x := t.2.2.1
  let y := t.2.2.2
  simp [upCondition] at hz
  rcases hz with ⟨haQ, hbQ, hxQ, hyQ, hdistinct, hax, hby, hab, hxy⟩
  let HGraph : SimpleGraph (Fin n) := twoSwitch G.1.1 a x b y
  have hdistInv :
      a ≠ x ∧ a ≠ b ∧ a ≠ y ∧ x ≠ b ∧ x ≠ y ∧ b ≠ y := by
    exact ⟨hdistinct.2.1, hdistinct.1, hdistinct.2.2.1,
      Ne.symm hdistinct.2.2.2.1, hdistinct.2.2.2.2.2,
      hdistinct.2.2.2.2.1⟩
  have hreg : HGraph.IsRegularOfDegree d := by
    dsimp [HGraph]
    exact twoSwitch_isRegularOfDegree G.1.1 a x b y d
      G.1.2 hdistInv hax hby hab hxy
  have hcount : internalEdgeCount HGraph Q = j + 1 := by
    dsimp [HGraph]
    have hE := twoSwitch_internalEdgeCount_eq_add_one G.1.1 a b x y Q
      hdistinct hab haQ hbQ hxQ hyQ
    rw [hE, G.2]
  let H : simpleRegularGraphStratum n d Q (j + 1) := ⟨⟨HGraph, hreg⟩, hcount⟩
  have hstate :
      HGraph.Adj a b ∧ HGraph.Adj x y ∧
        ¬ HGraph.Adj a x ∧ ¬ HGraph.Adj b y := by
    dsimp [HGraph]
    simp [twoSwitch]
    aesop
  refine ⟨⟨H, t⟩, ?_⟩
  simpa [downCondition, a, b, x, y] using
    (show a ∈ Q ∧ b ∈ Q ∧ x ∉ Q ∧ y ∉ Q ∧
        (a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y) ∧
        H.1.1.Adj a b ∧ H.1.1.Adj x y ∧
        ¬ H.1.1.Adj a x ∧ ¬ H.1.1.Adj b y from
      ⟨haQ, hbQ, hxQ, hyQ, hdistinct, hstate.1, hstate.2.1,
        hstate.2.2.1, hstate.2.2.2⟩)

theorem downToUp_graph {n d j : ℕ} (Q : Finset (Fin n))
    (z : DownWitness n d j Q) :
    (downToUp Q z).1.1.1.1 =
      twoSwitch z.1.1.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2 := by
  rcases z with ⟨⟨G, t⟩, hz⟩
  simp [downCondition] at hz
  rcases hz with ⟨haQ, hbQ, hxQ, hyQ, hdistinct, hab, hxy, hax, hby⟩
  simp [downToUp]

theorem downToUp_tuple {n d j : ℕ} (Q : Finset (Fin n))
    (z : DownWitness n d j Q) :
    (downToUp Q z).1.2 = z.1.2 := by
  rcases z with ⟨⟨G, t⟩, hz⟩
  simp [downCondition] at hz
  rcases hz with ⟨haQ, hbQ, hxQ, hyQ, hdistinct, hab, hxy, hax, hby⟩
  simp [downToUp]

theorem upToDown_graph {n d j : ℕ} (Q : Finset (Fin n))
    (z : UpWitness n d j Q) :
    (upToDown Q z).1.1.1.1 =
      twoSwitch z.1.1.1.1 z.1.2.1 z.1.2.2.2.1 z.1.2.2.1 z.1.2.2.2.2 := by
  rcases z with ⟨⟨G, t⟩, hz⟩
  simp [upCondition] at hz
  rcases hz with ⟨haQ, hbQ, hxQ, hyQ, hdistinct, hax, hby, hab, hxy⟩
  simp [upToDown]

theorem upToDown_tuple {n d j : ℕ} (Q : Finset (Fin n))
    (z : UpWitness n d j Q) :
    (upToDown Q z).1.2 = z.1.2 := by
  rcases z with ⟨⟨G, t⟩, hz⟩
  simp [upCondition] at hz
  rcases hz with ⟨haQ, hbQ, hxQ, hyQ, hdistinct, hax, hby, hab, hxy⟩
  simp [upToDown]

theorem upToDown_downToUp {n d j : ℕ} (Q : Finset (Fin n))
    (z : DownWitness n d j Q) :
    upToDown Q (downToUp Q z) = z := by
  have hz := z.2
  simp [downCondition] at hz
  rcases hz with ⟨haQ, hbQ, hxQ, hyQ, hdistinct, hab, hxy, hax, hby⟩
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    simpa only [upToDown_graph, downToUp_graph, downToUp_tuple] using
      (twoSwitch_involutive z.1.1.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2
        hdistinct hab hxy hax hby)
  · simp only [upToDown_tuple, downToUp_tuple]

theorem downToUp_upToDown {n d j : ℕ} (Q : Finset (Fin n))
    (z : UpWitness n d j Q) :
    downToUp Q (upToDown Q z) = z := by
  have hz := z.2
  simp [upCondition] at hz
  rcases hz with ⟨haQ, hbQ, hxQ, hyQ, hdistinct, hax, hby, hab, hxy⟩
  have hdistInv :
      z.1.2.1 ≠ z.1.2.2.2.1 ∧ z.1.2.1 ≠ z.1.2.2.1 ∧
        z.1.2.1 ≠ z.1.2.2.2.2 ∧ z.1.2.2.2.1 ≠ z.1.2.2.1 ∧
        z.1.2.2.2.1 ≠ z.1.2.2.2.2 ∧ z.1.2.2.1 ≠ z.1.2.2.2.2 := by
    exact ⟨hdistinct.2.1, hdistinct.1, hdistinct.2.2.1,
      Ne.symm hdistinct.2.2.2.1, hdistinct.2.2.2.2.2,
      hdistinct.2.2.2.2.1⟩
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    simpa only [downToUp_graph, upToDown_graph, upToDown_tuple] using
      (twoSwitch_involutive z.1.1.1.1 z.1.2.1 z.1.2.2.2.1 z.1.2.2.1 z.1.2.2.2.2
        hdistInv hax hby hab hxy)
  · simp only [downToUp_tuple, upToDown_tuple]

/-- Down-switch pairs from stratum `j + 1` and up-switch pairs from stratum `j` are in bijection;
this is the double counting at the heart of the switching argument. -/
noncomputable def switchWitnessEquiv {n d j : ℕ} (Q : Finset (Fin n)) :
    DownWitness n d j Q ≃ UpWitness n d j Q where
  toFun := downToUp Q
  invFun := upToDown Q
  left_inv := upToDown_downToUp Q
  right_inv := downToUp_upToDown Q

theorem card_downWitness_eq_card_upWitness {n d j : ℕ}
    (Q : Finset (Fin n)) :
    Fintype.card (DownWitness n d j Q) =
      Fintype.card (UpWitness n d j Q) :=
  Fintype.card_congr (switchWitnessEquiv Q)

/-- The down-switches of a fixed graph `G` in stratum `j + 1`. -/
abbrev DownTupleFiber {n d j : ℕ} (Q : Finset (Fin n))
    (G : simpleRegularGraphStratum n d Q (j + 1)) :=
  {t : Tuple4 (Fin n) // downCondition Q G t}

/-- The up-switches of a fixed graph `G` in stratum `j`. -/
abbrev UpTupleFiber {n d j : ℕ} (Q : Finset (Fin n))
    (G : simpleRegularGraphStratum n d Q j) :=
  {t : Tuple4 (Fin n) // upCondition Q G t}

/-- Choices of `a, b ∈ Q`, a neighbor `x ∉ Q` of `a` and a neighbor `y ∉ Q` of `b`; every
up-switch of `G` arises from such a choice, which bounds the number of up-switches. -/
abbrev UpNeighborChoice {n d j : ℕ} (Q : Finset (Fin n))
    (G : simpleRegularGraphStratum n d Q j) :=
  Σ a : {v // v ∈ Q}, Σ b : {v // v ∈ Q},
    ({u : Fin n // u ∈
      (G.1.1.neighborFinset a.1).filter (fun u => u ∉ Q)} ×
      {u : Fin n // u ∈
        (G.1.1.neighborFinset b.1).filter (fun u => u ∉ Q)})

/-- The quadruple `(a, b, x, y)` of a choice in `UpNeighborChoice`. -/
def upNeighborChoiceTuple {n d j : ℕ} (Q : Finset (Fin n))
    (G : simpleRegularGraphStratum n d Q j) :
    UpNeighborChoice Q G → Tuple4 (Fin n) :=
  fun z => (z.1.1, z.2.1.1, z.2.2.1.1, z.2.2.2.1)

/-- An up-switch, viewed as a choice in `UpNeighborChoice`; this map is injective. -/
noncomputable def upTupleFiberToNeighborChoice {n d j : ℕ}
    (Q : Finset (Fin n)) (G : simpleRegularGraphStratum n d Q j) :
    UpTupleFiber Q G → UpNeighborChoice Q G := by
  intro z
  rcases z with ⟨t, hz⟩
  simp [upCondition] at hz
  rcases hz with ⟨haQ, hbQ, hxQ, hyQ, hdistinct, hax, hby, hab, hxy⟩
  refine ⟨⟨t.1, haQ⟩, ⟨⟨t.2.1, hbQ⟩, ?_⟩⟩
  exact ⟨⟨t.2.2.1,
      Finset.mem_filter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G.1.1 t.1 t.2.2.1).2 hax, hxQ⟩⟩,
    ⟨t.2.2.2,
      Finset.mem_filter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G.1.1 t.2.1 t.2.2.2).2 hby, hyQ⟩⟩⟩

theorem upTupleFiberToNeighborChoice_tuple {n d j : ℕ}
    (Q : Finset (Fin n)) (G : simpleRegularGraphStratum n d Q j)
    (z : UpTupleFiber Q G) :
    upNeighborChoiceTuple Q G (upTupleFiberToNeighborChoice Q G z) = z.1 := by
  rcases z with ⟨t, hz⟩
  simp [upTupleFiberToNeighborChoice, upNeighborChoiceTuple]

theorem upTupleFiberToNeighborChoice_injective {n d j : ℕ}
    (Q : Finset (Fin n)) (G : simpleRegularGraphStratum n d Q j) :
    Function.Injective (upTupleFiberToNeighborChoice Q G) := by
  intro z w h
  apply Subtype.ext
  rw [← upTupleFiberToNeighborChoice_tuple Q G z,
    ← upTupleFiberToNeighborChoice_tuple Q G w, h]

theorem card_upNeighborChoice {n d j : ℕ}
    (Q : Finset (Fin n)) (G : simpleRegularGraphStratum n d Q j) :
    Fintype.card (UpNeighborChoice Q G) = (Q.card * d - 2 * j) ^ 2 := by
  have hsum :
      (∑ a : {v // v ∈ Q},
          ((G.1.1.neighborFinset a.1).filter (fun u => u ∉ Q)).card) =
        externalNeighborSum G.1.1 Q := by
    unfold externalNeighborSum
    exact Finset.sum_coe_sort Q (fun v =>
      ((G.1.1.neighborFinset v).filter (fun u => u ∉ Q)).card)
  have hsumval : externalNeighborSum G.1.1 Q = d * Q.card - 2 * j := by
    have hreg := internalNeighborSum_eq_external_add G.1.1 d Q G.1.2
    rw [internalNeighborSum_eq_twice_internalEdgeCount, G.2] at hreg
    omega
  change Fintype.card
      (Σ a : {v // v ∈ Q}, Σ b : {v // v ∈ Q},
        ({u : Fin n // u ∈
          (G.1.1.neighborFinset a.1).filter (fun u => u ∉ Q)} ×
        {u : Fin n // u ∈
          (G.1.1.neighborFinset b.1).filter (fun u => u ∉ Q)})) = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe]
  rw [← Finset.sum_mul_sum]
  simp only [hsum, hsumval]
  have hmul : d * Q.card = Q.card * d := Nat.mul_comm _ _
  rw [hmul]
  simp [pow_two]

theorem card_upTupleFiber_le {n d j : ℕ}
    (Q : Finset (Fin n)) (G : simpleRegularGraphStratum n d Q j) :
    Fintype.card (UpTupleFiber Q G) ≤ (Q.card * d - 2 * j) ^ 2 := by
  have hcard := Fintype.card_le_of_injective
    (upTupleFiberToNeighborChoice Q G)
    (upTupleFiberToNeighborChoice_injective Q G)
  rw [card_upNeighborChoice Q G] at hcard
  exact hcard

theorem sum_upTupleFiber_le {n d j : ℕ}
    (Q : Finset (Fin n)) :
    (∑ G : simpleRegularGraphStratum n d Q j,
        Fintype.card (UpTupleFiber Q G)) ≤
      Fintype.card (simpleRegularGraphStratum n d Q j) *
        (Q.card * d - 2 * j) ^ 2 := by
  calc
    (∑ G : simpleRegularGraphStratum n d Q j,
        Fintype.card (UpTupleFiber Q G)) ≤
        ∑ G : simpleRegularGraphStratum n d Q j,
          (Q.card * d - 2 * j) ^ 2 := by
          exact Finset.sum_le_sum (fun G _ => card_upTupleFiber_le Q G)
    _ = Fintype.card (simpleRegularGraphStratum n d Q j) *
        (Q.card * d - 2 * j) ^ 2 := by
      simp

lemma externalNeighborSum_eq_cutPairSum
    {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (Q : Finset V) :
    externalNeighborSum H Q =
      ∑ v ∈ Q, ∑ u ∈ Qᶜ, if H.Adj v u then 1 else 0 := by
  classical
  unfold externalNeighborSum
  apply Finset.sum_congr rfl
  intro v hv
  have hfilter :
      (H.neighborFinset v).filter (fun u => u ∉ Q) =
        Qᶜ.filter (fun u => H.Adj v u) := by
    ext u
    simp [SimpleGraph.mem_neighborFinset, and_comm]
  rw [hfilter, Finset.card_filter]

lemma externalNeighborSum_compl_eq
    {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (Q : Finset V) :
    externalNeighborSum H Q = externalNeighborSum H Qᶜ := by
  rw [externalNeighborSum_eq_cutPairSum H Q,
    externalNeighborSum_eq_cutPairSum H Qᶜ]
  have hcompl : (Qᶜ)ᶜ = Q := by
    ext u
    simp
  rw [hcompl]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  by_cases huv : H.Adj v u
  · simp [huv, SimpleGraph.Adj.symm huv]
  · have huv' : ¬ H.Adj u v := by
      intro h
      exact huv (SimpleGraph.Adj.symm h)
    simpa [huv'] using huv

theorem internalNeighborSum_compl_eq_add
    {n d j : ℕ} (Q : Finset (Fin n))
    (G : simpleRegularGraphStratum n d Q j)
    (hhalf : 2 * Q.card ≤ n) :
    internalNeighborSum G.1.1 Qᶜ =
      internalNeighborSum G.1.1 Q + d * (n - 2 * Q.card) := by
  have hQ := internalNeighborSum_eq_external_add G.1.1 d Q G.1.2
  have hQc := internalNeighborSum_eq_external_add G.1.1 d Qᶜ G.1.2
  rw [← externalNeighborSum_compl_eq G.1.1 Q] at hQc
  have hcard : Qᶜ.card = n - Q.card := by
    simpa using (Finset.card_compl Q)
  rw [hcard] at hQc
  rw [Nat.mul_sub_left_distrib] at hQc
  have hmul : d * (n - 2 * Q.card) =
      d * n - 2 * (d * Q.card) := by
    rw [Nat.mul_sub_left_distrib]
    simp [Nat.mul_assoc, Nat.mul_comm]
  rw [hmul]
  have h2 : 2 * (d * Q.card) ≤ d * n := by
    have hmulhalf := Nat.mul_le_mul_left d hhalf
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hmulhalf
  omega

/-- Ordered internal edges of `G`: a vertex `a ∈ Q` with a neighbor `b ∈ Q`. There are
`2 (j + 1)` of them in stratum `j + 1` (`card_downInternalChoice`). -/
abbrev DownInternalChoice {n d j : ℕ} (Q : Finset (Fin n))
    (G : simpleRegularGraphStratum n d Q (j + 1)) :=
  Σ a : {v // v ∈ Q},
    {b : Fin n // b ∈ (G.1.1.neighborFinset a.1).filter (fun u => u ∈ Q)}

/-- Ordered edges of `G` outside `Q`: a vertex `x ∉ Q` with a neighbor `y ∉ Q`. -/
abbrev DownExternalChoice {n d j : ℕ} (Q : Finset (Fin n))
    (G : simpleRegularGraphStratum n d Q (j + 1)) :=
  Σ x : {v // v ∈ Qᶜ},
    {y : Fin n // y ∈ (G.1.1.neighborFinset x.1).filter (fun u => u ∈ Qᶜ)}

/-- Pairs of an ordered internal edge `ab` and an ordered external edge `xy`. -/
abbrev DownEdgePairChoice {n d j : ℕ} (Q : Finset (Fin n))
    (G : simpleRegularGraphStratum n d Q (j + 1)) :=
  DownInternalChoice Q G × DownExternalChoice Q G

/-- The pair `(ab, xy)` fails to be a down-switch because `ax` is an edge. -/
def downBadAX {n d j : ℕ} (Q : Finset (Fin n))
    (G : simpleRegularGraphStratum n d Q (j + 1))
    (z : DownEdgePairChoice Q G) : Prop := by
  rcases z with ⟨⟨a, b⟩, ⟨x, y⟩⟩
  exact G.1.1.Adj a.1 x.1

/-- The pair `(ab, xy)` fails to be a down-switch because `by` is an edge. -/
def downBadBY {n d j : ℕ} (Q : Finset (Fin n))
    (G : simpleRegularGraphStratum n d Q (j + 1))
    (z : DownEdgePairChoice Q G) : Prop := by
  rcases z with ⟨⟨a, b⟩, ⟨x, y⟩⟩
  exact G.1.1.Adj b.1 y.1

/-- Pairs `(ab, xy)` with neither `ax` nor `by` an edge; these are exactly down-switches. -/
abbrev DownGoodPair {n d j : ℕ} (Q : Finset (Fin n))
    (G : simpleRegularGraphStratum n d Q (j + 1)) :=
  {z : DownEdgePairChoice Q G // ¬ (downBadAX Q G z ∨ downBadBY Q G z)}

/-- The quadruple `(a, b, x, y)` of a pair in `DownGoodPair`. -/
def downGoodPairToTuple {n d j : ℕ} (Q : Finset (Fin n))
    (G : simpleRegularGraphStratum n d Q (j + 1)) :
    DownGoodPair Q G → Tuple4 (Fin n) := by
  intro z
  rcases z with ⟨⟨⟨a, b⟩, ⟨x, y⟩⟩, hz⟩
  exact (a.1, b.1, x.1, y.1)

theorem downGoodPairToTuple_downCondition {n d j : ℕ}
    (Q : Finset (Fin n)) (G : simpleRegularGraphStratum n d Q (j + 1))
    (z : DownGoodPair Q G) :
    downCondition Q G (downGoodPairToTuple Q G z) := by
  rcases z with ⟨⟨⟨⟨a, haQ⟩, ⟨b, hbmem⟩⟩,
      ⟨⟨x, hxQc⟩, ⟨y, hymem⟩⟩⟩, hz⟩
  have hax : ¬ G.1.1.Adj a x := by
    intro h
    apply hz
    left
    simpa [downBadAX] using h
  have hby : ¬ G.1.1.Adj b y := by
    intro h
    apply hz
    right
    simpa [downBadBY] using h
  have hbQ : b ∈ Q := (Finset.mem_filter.mp hbmem).2
  have hyQc : y ∈ Qᶜ := (Finset.mem_filter.mp hymem).2
  have hxQ : x ∉ Q := Finset.mem_compl.mp hxQc
  have hyQ : y ∉ Q := Finset.mem_compl.mp hyQc
  have hab : G.1.1.Adj a b :=
    (SimpleGraph.mem_neighborFinset G.1.1 a b).1
      (Finset.mem_filter.mp hbmem).1
  have hxy : G.1.1.Adj x y :=
    (SimpleGraph.mem_neighborFinset G.1.1 x y).1
      (Finset.mem_filter.mp hymem).1
  have haxb : a ≠ x := by
    intro h
    exact hxQ (h ▸ haQ)
  have hay : a ≠ y := by
    intro h
    exact hyQ (h ▸ haQ)
  have hbx : b ≠ x := by
    intro h
    exact hxQ (h ▸ hbQ)
  have hby' : b ≠ y := by
    intro h
    exact hyQ (h ▸ hbQ)
  have hab' : a ≠ b := hab.ne
  have hxy' : x ≠ y := hxy.ne
  simp only [downGoodPairToTuple, downCondition]
  exact ⟨haQ, hbQ, hxQ, hyQ,
    ⟨hab', haxb, hay, hbx, hby', hxy'⟩,
    hab, hxy, hax, hby⟩

theorem downGoodPairToTuple_injective {n d j : ℕ}
    (Q : Finset (Fin n)) (G : simpleRegularGraphStratum n d Q (j + 1)) :
    Function.Injective (downGoodPairToTuple Q G) := by
  intro z w h
  apply Subtype.ext
  rcases z with ⟨⟨⟨⟨a, haQ⟩, ⟨b, hbmem⟩⟩,
      ⟨⟨x, hxQc⟩, ⟨y, hymem⟩⟩⟩, hz⟩
  rcases w with ⟨⟨⟨⟨a', haQ'⟩, ⟨b', hbmem'⟩⟩,
      ⟨⟨x', hxQc'⟩, ⟨y', hymem'⟩⟩⟩, hz'⟩
  simp only [downGoodPairToTuple] at h
  cases h
  rfl

/-- A pair in `DownGoodPair`, viewed as a down-switch of `G`; this map is injective. -/
def downGoodPairToDownFiber {n d j : ℕ}
    (Q : Finset (Fin n)) (G : simpleRegularGraphStratum n d Q (j + 1)) :
    DownGoodPair Q G → DownTupleFiber Q G := by
  intro z
  exact ⟨downGoodPairToTuple Q G z,
    downGoodPairToTuple_downCondition Q G z⟩

theorem downGoodPairToDownFiber_injective {n d j : ℕ}
    (Q : Finset (Fin n)) (G : simpleRegularGraphStratum n d Q (j + 1)) :
    Function.Injective (downGoodPairToDownFiber Q G) := by
  intro z w h
  exact downGoodPairToTuple_injective Q G (congrArg Subtype.val h)

theorem card_downInternalChoice {n d j : ℕ}
    (Q : Finset (Fin n)) (G : simpleRegularGraphStratum n d Q (j + 1)) :
    Fintype.card (DownInternalChoice Q G) = 2 * (j + 1) := by
  have hcard :
      Fintype.card (DownInternalChoice Q G) =
        ∑ a : {v // v ∈ Q},
          ((G.1.1.neighborFinset a.1).filter (fun u => u ∈ Q)).card := by
    change Fintype.card
        (Σ a : {v // v ∈ Q},
          {b : Fin n // b ∈
            (G.1.1.neighborFinset a.1).filter (fun u => u ∈ Q)}) =
      _
    rw [Fintype.card_sigma]
    simp only [Fintype.card_coe]
  have hsum :
      (∑ a : {v // v ∈ Q},
          ((G.1.1.neighborFinset a.1).filter (fun u => u ∈ Q)).card) =
        internalNeighborSum G.1.1 Q := by
    unfold internalNeighborSum
    exact Finset.sum_coe_sort Q (fun v =>
      ((G.1.1.neighborFinset v).filter (fun u => u ∈ Q)).card)
  rw [hcard, hsum, internalNeighborSum_eq_twice_internalEdgeCount, G.2]

theorem card_downExternalChoice {n d j : ℕ}
    (Q : Finset (Fin n)) (G : simpleRegularGraphStratum n d Q (j + 1))
    (hhalf : 2 * Q.card ≤ n) :
    Fintype.card (DownExternalChoice Q G) =
      d * (n - 2 * Q.card) + 2 * (j + 1) := by
  have hcard :
      Fintype.card (DownExternalChoice Q G) =
        ∑ x : {v // v ∈ Qᶜ},
          ((G.1.1.neighborFinset x.1).filter (fun u => u ∈ Qᶜ)).card := by
    change Fintype.card
        (Σ x : {v // v ∈ Qᶜ},
          {y : Fin n // y ∈
            (G.1.1.neighborFinset x.1).filter (fun u => u ∈ Qᶜ)}) =
      _
    rw [Fintype.card_sigma]
    simp only [Fintype.card_coe]
  have hsum :
      (∑ x : {v // v ∈ Qᶜ},
          ((G.1.1.neighborFinset x.1).filter (fun u => u ∈ Qᶜ)).card) =
        internalNeighborSum G.1.1 Qᶜ := by
    unfold internalNeighborSum
    exact Finset.sum_coe_sort Qᶜ (fun v =>
      ((G.1.1.neighborFinset v).filter (fun u => u ∈ Qᶜ)).card)
  rw [hcard, hsum, internalNeighborSum_compl_eq_add Q G hhalf,
    internalNeighborSum_eq_twice_internalEdgeCount, G.2]
  omega

/-- An ordered internal edge `ab` followed by a neighbor `x` of `a` and a neighbor `y` of `x`; it
contains the pairs with `ax` an edge, and has `2 (j + 1) d²` elements. -/
abbrev DownAXCarrier {n d j : ℕ} (Q : Finset (Fin n))
    (G : simpleRegularGraphStratum n d Q (j + 1)) :=
  Σ i : DownInternalChoice Q G,
    Σ x : {u : Fin n // u ∈ G.1.1.neighborFinset i.1.1},
      {y : Fin n // y ∈ G.1.1.neighborFinset x.1}

/-- An ordered internal edge `ab` followed by a neighbor `y` of `b` and a neighbor `x` of `y`; it
contains the pairs with `by` an edge, and has `2 (j + 1) d²` elements. -/
abbrev DownBYCarrier {n d j : ℕ} (Q : Finset (Fin n))
    (G : simpleRegularGraphStratum n d Q (j + 1)) :=
  Σ i : DownInternalChoice Q G,
    Σ y : {u : Fin n // u ∈ G.1.1.neighborFinset i.2.1},
      {x : Fin n // x ∈ G.1.1.neighborFinset y.1}

theorem card_downAXCarrier {n d j : ℕ}
    (Q : Finset (Fin n)) (G : simpleRegularGraphStratum n d Q (j + 1)) :
    Fintype.card (DownAXCarrier Q G) =
      Fintype.card (DownInternalChoice Q G) * d ^ 2 := by
  have hinner (i : DownInternalChoice Q G) :
      Fintype.card
          (Σ x : {u : Fin n // u ∈ G.1.1.neighborFinset i.1.1},
            {y : Fin n // y ∈ G.1.1.neighborFinset x.1}) =
        d * d := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree]
    simp [G.1.2.degree_eq]
  calc
    Fintype.card (DownAXCarrier Q G) =
        ∑ i : DownInternalChoice Q G,
          Fintype.card
            (Σ x : {u : Fin n // u ∈ G.1.1.neighborFinset i.1.1},
              {y : Fin n // y ∈ G.1.1.neighborFinset x.1}) := by
      change Fintype.card
          (Σ i : DownInternalChoice Q G,
            Σ x : {u : Fin n // u ∈ G.1.1.neighborFinset i.1.1},
              {y : Fin n // y ∈ G.1.1.neighborFinset x.1}) =
        _
      rw [Fintype.card_sigma]
    _ = ∑ _i : DownInternalChoice Q G, d * d := by
      simp_rw [hinner]
    _ = Fintype.card (DownInternalChoice Q G) * d ^ 2 := by
      simp [pow_two, mul_assoc, mul_comm]

theorem card_downBYCarrier {n d j : ℕ}
    (Q : Finset (Fin n)) (G : simpleRegularGraphStratum n d Q (j + 1)) :
    Fintype.card (DownBYCarrier Q G) =
      Fintype.card (DownInternalChoice Q G) * d ^ 2 := by
  have hinner (i : DownInternalChoice Q G) :
      Fintype.card
          (Σ y : {u : Fin n // u ∈ G.1.1.neighborFinset i.2.1},
            {x : Fin n // x ∈ G.1.1.neighborFinset y.1}) =
        d * d := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree]
    simp [G.1.2.degree_eq]
  calc
    Fintype.card (DownBYCarrier Q G) =
        ∑ i : DownInternalChoice Q G,
          Fintype.card
            (Σ y : {u : Fin n // u ∈ G.1.1.neighborFinset i.2.1},
              {x : Fin n // x ∈ G.1.1.neighborFinset y.1}) := by
      change Fintype.card
          (Σ i : DownInternalChoice Q G,
            Σ y : {u : Fin n // u ∈ G.1.1.neighborFinset i.2.1},
              {x : Fin n // x ∈ G.1.1.neighborFinset y.1}) =
        _
      rw [Fintype.card_sigma]
    _ = ∑ _i : DownInternalChoice Q G, d * d := by
      simp_rw [hinner]
    _ = Fintype.card (DownInternalChoice Q G) * d ^ 2 := by
      simp [pow_two, mul_assoc, mul_comm]

/-- The injection of the pairs with `ax` an edge into `DownAXCarrier`. -/
noncomputable def downBadAXToCarrier {n d j : ℕ}
    (Q : Finset (Fin n)) (G : simpleRegularGraphStratum n d Q (j + 1)) :
    {z : DownEdgePairChoice Q G // downBadAX Q G z} → DownAXCarrier Q G := by
  intro z
  rcases z with ⟨⟨i, ⟨x, y⟩⟩, hz⟩
  have hax : G.1.1.Adj i.1.1 x.1 := by
    simpa [downBadAX] using hz
  refine ⟨i, ⟨x.1,
      (SimpleGraph.mem_neighborFinset G.1.1 i.1.1 x.1).2 hax⟩,
    ⟨y.1, ?_⟩⟩
  exact (SimpleGraph.mem_neighborFinset G.1.1 x.1 y.1).2
    ((SimpleGraph.mem_neighborFinset G.1.1 x.1 y.1).1
      (Finset.mem_filter.mp y.2).1)

theorem downBadAXToCarrier_injective {n d j : ℕ}
    (Q : Finset (Fin n)) (G : simpleRegularGraphStratum n d Q (j + 1)) :
    Function.Injective (downBadAXToCarrier Q G) := by
  intro z w h
  rcases z with ⟨⟨i, ⟨x, y⟩⟩, hz⟩
  rcases w with ⟨⟨i', ⟨x', y'⟩⟩, hz'⟩
  have hi : i = i' := congrArg (fun q => q.1) h
  subst i'
  have hx : x = x' :=
    Subtype.ext (congrArg (fun q => (q.2.1).1) h)
  subst x'
  have hy : y = y' :=
    Subtype.ext (congrArg (fun q => (q.2.2).1) h)
  subst y'
  apply Subtype.ext
  rfl

/-- The injection of the pairs with `by` an edge into `DownBYCarrier`. -/
noncomputable def downBadBYToCarrier {n d j : ℕ}
    (Q : Finset (Fin n)) (G : simpleRegularGraphStratum n d Q (j + 1)) :
    {z : DownEdgePairChoice Q G // downBadBY Q G z} → DownBYCarrier Q G := by
  intro z
  rcases z with ⟨⟨i, ⟨x, y⟩⟩, hz⟩
  have hby : G.1.1.Adj i.2.1 y.1 := by
    simpa [downBadBY] using hz
  refine ⟨i, ⟨y.1,
      (SimpleGraph.mem_neighborFinset G.1.1 i.2.1 y.1).2 hby⟩,
    ⟨x.1, ?_⟩⟩
  exact (SimpleGraph.mem_neighborFinset G.1.1 y.1 x.1).2
    (SimpleGraph.Adj.symm
      ((SimpleGraph.mem_neighborFinset G.1.1 x.1 y.1).1
        (Finset.mem_filter.mp y.2).1))

theorem downBadBYToCarrier_injective {n d j : ℕ}
    (Q : Finset (Fin n)) (G : simpleRegularGraphStratum n d Q (j + 1)) :
    Function.Injective (downBadBYToCarrier Q G) := by
  intro z w h
  rcases z with ⟨⟨i, ⟨x, y⟩⟩, hz⟩
  rcases w with ⟨⟨i', ⟨x', y'⟩⟩, hz'⟩
  have hi : i = i' := congrArg (fun q => q.1) h
  subst i'
  have hx : x = x' :=
    Subtype.ext (congrArg (fun q => (q.2.2).1) h)
  subst x'
  have hy : y = y' :=
    Subtype.ext (congrArg (fun q => (q.2.1).1) h)
  subst y'
  apply Subtype.ext
  rfl

theorem card_downBadAX_le {n d j : ℕ}
    (Q : Finset (Fin n)) (G : simpleRegularGraphStratum n d Q (j + 1)) :
    Fintype.card {z : DownEdgePairChoice Q G // downBadAX Q G z} ≤
      Fintype.card (DownInternalChoice Q G) * d ^ 2 := by
  have hcard := Fintype.card_le_of_injective
    (downBadAXToCarrier Q G) (downBadAXToCarrier_injective Q G)
  rw [card_downAXCarrier Q G] at hcard
  exact hcard

theorem card_downBadBY_le {n d j : ℕ}
    (Q : Finset (Fin n)) (G : simpleRegularGraphStratum n d Q (j + 1)) :
    Fintype.card {z : DownEdgePairChoice Q G // downBadBY Q G z} ≤
      Fintype.card (DownInternalChoice Q G) * d ^ 2 := by
  have hcard := Fintype.card_le_of_injective
    (downBadBYToCarrier Q G) (downBadBYToCarrier_injective Q G)
  rw [card_downBYCarrier Q G] at hcard
  exact hcard

theorem card_subtype_not_or_ge_mul_sub
    {α β : Type} [Fintype α] [Fintype β]
    (p q : α × β → Prop) (K : ℕ)
    (hp : Fintype.card {z : α × β // p z} ≤ Fintype.card α * K)
    (hq : Fintype.card {z : α × β // q z} ≤ Fintype.card α * K) :
    Fintype.card {z : α × β // ¬ (p z ∨ q z)} ≥
      Fintype.card α * (Fintype.card β - 2 * K) := by
  have hor := Fintype.card_subtype_or p q
  have hbad :
      Fintype.card {z : α × β // p z ∨ q z} ≤
        Fintype.card α * K + Fintype.card α * K :=
    hor.trans (Nat.add_le_add hp hq)
  have hsub := Nat.sub_le_sub_left hbad (Fintype.card (α × β))
  rw [Fintype.card_prod] at hsub
  have hcomp := Fintype.card_subtype_compl
    (fun z : α × β => p z ∨ q z)
  rw [Fintype.card_prod] at hcomp
  calc
    Fintype.card α * (Fintype.card β - 2 * K) =
        Fintype.card α * Fintype.card β -
          (Fintype.card α * K + Fintype.card α * K) := by
      rw [Nat.mul_sub_left_distrib]
      congr 1
      rw [two_mul, Nat.mul_add]
    _ ≤ Fintype.card α * Fintype.card β -
        Fintype.card {z : α × β // p z ∨ q z} := hsub
    _ = Fintype.card {z : α × β // ¬ (p z ∨ q z)} := hcomp.symm

theorem card_downGoodPair_ge {n d j : ℕ}
    (Q : Finset (Fin n)) (G : simpleRegularGraphStratum n d Q (j + 1)) :
    Fintype.card (DownGoodPair Q G) ≥
      Fintype.card (DownInternalChoice Q G) *
        (Fintype.card (DownExternalChoice Q G) - 2 * d ^ 2) := by
  change Fintype.card {z : DownEdgePairChoice Q G //
      ¬ (downBadAX Q G z ∨ downBadBY Q G z)} ≥ _
  exact card_subtype_not_or_ge_mul_sub
    (p := fun z : DownEdgePairChoice Q G => downBadAX Q G z)
    (q := fun z : DownEdgePairChoice Q G => downBadBY Q G z)
    (K := d ^ 2) (card_downBadAX_le Q G) (card_downBadBY_le Q G)

theorem card_downTupleFiber_ge {n d j : ℕ}
    (Q : Finset (Fin n)) (G : simpleRegularGraphStratum n d Q (j + 1))
    (hd : 4 ≤ d) (hsmall : d * Q.card ≤ n) :
    2 * (j + 1) *
        (d * (n - 2 * Q.card) + 2 * (j + 1) - 2 * d ^ 2) ≤
      Fintype.card (DownTupleFiber Q G) := by
  have hd2 : 2 ≤ d := by omega
  have hhalf : 2 * Q.card ≤ d * Q.card :=
    Nat.mul_le_mul_right Q.card hd2
  have hhalf' : 2 * Q.card ≤ n := hhalf.trans hsmall
  have hgood := card_downGoodPair_ge Q G
  have hinj := Fintype.card_le_of_injective
    (downGoodPairToDownFiber Q G)
    (downGoodPairToDownFiber_injective Q G)
  rw [card_downInternalChoice Q G,
    card_downExternalChoice Q G hhalf'] at hgood
  exact hgood.trans hinj

/-- Down-switch pairs, regrouped by the graph: a sigma type over stratum `j + 1`. -/
noncomputable def downWitnessSigmaEquiv {n d j : ℕ} (Q : Finset (Fin n)) :
    DownWitness n d j Q ≃
      Σ G : simpleRegularGraphStratum n d Q (j + 1), DownTupleFiber Q G where
  toFun z := ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
  invFun z := ⟨⟨z.1, z.2.1⟩, z.2.2⟩
  left_inv z := by
    rcases z with ⟨⟨G, t⟩, hz⟩
    rfl
  right_inv z := by
    rcases z with ⟨G, ⟨t, ht⟩⟩
    rfl

/-- Up-switch pairs, regrouped by the graph: a sigma type over stratum `j`. -/
noncomputable def upWitnessSigmaEquiv {n d j : ℕ} (Q : Finset (Fin n)) :
    UpWitness n d j Q ≃
      Σ G : simpleRegularGraphStratum n d Q j, UpTupleFiber Q G where
  toFun z := ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
  invFun z := ⟨⟨z.1, z.2.1⟩, z.2.2⟩
  left_inv z := by
    rcases z with ⟨⟨G, t⟩, hz⟩
    rfl
  right_inv z := by
    rcases z with ⟨G, ⟨t, ht⟩⟩
    rfl

theorem card_downWitness_eq_sum_downTupleFiber {n d j : ℕ}
    (Q : Finset (Fin n)) :
    Fintype.card (DownWitness n d j Q) =
      ∑ G : simpleRegularGraphStratum n d Q (j + 1),
        Fintype.card (DownTupleFiber Q G) := by
  rw [Fintype.card_congr (downWitnessSigmaEquiv Q), Fintype.card_sigma]

theorem card_upWitness_eq_sum_upTupleFiber {n d j : ℕ}
    (Q : Finset (Fin n)) :
    Fintype.card (UpWitness n d j Q) =
      ∑ G : simpleRegularGraphStratum n d Q j,
        Fintype.card (UpTupleFiber Q G) := by
  rw [Fintype.card_congr (upWitnessSigmaEquiv Q), Fintype.card_sigma]

theorem sum_downTupleFiber_eq_sum_upTupleFiber {n d j : ℕ}
    (Q : Finset (Fin n)) :
    (∑ G : simpleRegularGraphStratum n d Q (j + 1),
        Fintype.card (DownTupleFiber Q G)) =
      ∑ G : simpleRegularGraphStratum n d Q j,
        Fintype.card (UpTupleFiber Q G) := by
  rw [← card_downWitness_eq_sum_downTupleFiber,
    card_downWitness_eq_card_upWitness, card_upWitness_eq_sum_upTupleFiber]

/-- The switching inequality between consecutive strata, for `d ≥ 4` and `d |Q| ≤ n`:
`|S_{j+1}| * 2(j+1)(d(n - 2|Q|) + 2(j+1) - 2d²) ≤ |S_j| * (|Q| d - 2j)²`. Every graph in
`S_{j+1}` has at least the left factor of down-switches, every graph in `S_j` at most
`(|Q| d - 2j)²` up-switches, and the two sets of switches are in bijection. -/
theorem card_adjacentStratum_mul_switchLower_le {n d j : ℕ}
    (Q : Finset (Fin n)) (hd : 4 ≤ d) (hsmall : d * Q.card ≤ n) :
    Fintype.card (simpleRegularGraphStratum n d Q (j + 1)) *
        (2 * (j + 1) *
          (d * (n - 2 * Q.card) + 2 * (j + 1) - 2 * d ^ 2)) ≤
      Fintype.card (simpleRegularGraphStratum n d Q j) *
        (Q.card * d - 2 * j) ^ 2 := by
  have hdown :
      Fintype.card (simpleRegularGraphStratum n d Q (j + 1)) *
          (2 * (j + 1) *
            (d * (n - 2 * Q.card) + 2 * (j + 1) - 2 * d ^ 2)) ≤
        ∑ G : simpleRegularGraphStratum n d Q (j + 1),
          Fintype.card (DownTupleFiber Q G) := by
    calc
      Fintype.card (simpleRegularGraphStratum n d Q (j + 1)) *
          (2 * (j + 1) *
            (d * (n - 2 * Q.card) + 2 * (j + 1) - 2 * d ^ 2)) =
          ∑ _G : simpleRegularGraphStratum n d Q (j + 1),
            (2 * (j + 1) *
              (d * (n - 2 * Q.card) + 2 * (j + 1) - 2 * d ^ 2)) := by
            simp
      _ ≤ ∑ G : simpleRegularGraphStratum n d Q (j + 1),
          Fintype.card (DownTupleFiber Q G) := by
        exact Finset.sum_le_sum (fun G _ =>
          card_downTupleFiber_ge Q G hd hsmall)
  rw [sum_downTupleFiber_eq_sum_upTupleFiber Q] at hdown
  exact hdown.trans (sum_upTupleFiber_le Q)

theorem switching_upper_sq_le_two_mul_card_switch_lower_bracket
    {n d j : ℕ} (Q : Finset (Fin n)) (hd : 4 ≤ d)
    (hq : 6 ≤ Q.card) (hsmall : d * Q.card ≤ n)
    (hqj : Q.card ≤ j) :
    (Q.card * d - 2 * j) ^ 2 ≤
      2 * Q.card *
        (d * (n - 2 * Q.card) + 2 * (j + 1) - 2 * d ^ 2) := by
  have hsub : d * Q.card - 2 * Q.card ≤ n - 2 * Q.card := by
    omega
  have hmul : d * (d * Q.card - 2 * Q.card) ≤
      d * (n - 2 * Q.card) :=
    Nat.mul_le_mul_left d hsub
  have hjmul : 2 * (Q.card + 1) ≤ 2 * (j + 1) := by
    omega
  have hsum :
      d * (d * Q.card - 2 * Q.card) + 2 * (Q.card + 1) ≤
        d * (n - 2 * Q.card) + 2 * (j + 1) := by
    omega
  have hlow :
      d * (d * Q.card - 2 * Q.card) + 2 * (Q.card + 1) - 2 * d ^ 2 ≤
        d * (n - 2 * Q.card) + 2 * (j + 1) - 2 * d ^ 2 := by
    exact Nat.sub_le_sub_right hsum _
  have hqd : Q.card * d - 2 * j ≤ Q.card * (d - 2) := by
    have hq2j : 2 * Q.card ≤ 2 * j :=
      Nat.mul_le_mul_left 2 hqj
    have hqd0 : Q.card * d - 2 * j ≤ Q.card * d - 2 * Q.card :=
      Nat.sub_le_sub_left hq2j _
    calc
      Q.card * d - 2 * j ≤ Q.card * d - 2 * Q.card := hqd0
      _ = Q.card * (d - 2) := by
        rw [Nat.mul_sub_left_distrib]
        simp [Nat.mul_comm]
  have hsq :
      (Q.card * d - 2 * j) ^ 2 ≤ (Q.card * (d - 2)) ^ 2 := by
    exact Nat.pow_le_pow_left hqd 2
  have hpoly_pre :
      (Q.card * (d - 2)) ^ 2 + 2 * Q.card * (2 * d ^ 2) ≤
        2 * Q.card *
          (d * (d * Q.card - 2 * Q.card) + 2 * (Q.card + 1)) := by
    have hinner : d * Q.card - 2 * Q.card = Q.card * (d - 2) := by
      rw [Nat.mul_sub_left_distrib]
      simp [Nat.mul_comm]
    rw [hinner]
    obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le hd
    obtain ⟨q', hq'⟩ := Nat.exists_eq_add_of_le hq
    rw [hd', hq']
    have hd2 : 4 + d' - 2 = d' + 2 := by
      omega
    rw [hd2]
    have h1 : 0 ≤ d' ^ 2 * q' := by positivity
    have h2 : 0 ≤ d' ^ 2 := by positivity
    have h3 : 0 ≤ d' * q' := by positivity
    have h4 : 0 ≤ d' := by positivity
    have h5 : 0 ≤ q' := by positivity
    have h6 : 0 ≤ d' ^ 2 * q' ^ 2 := by positivity
    have h7 : 0 ≤ d' * q' ^ 2 := by positivity
    have h8 : 0 ≤ d' ^ 2 * q' ^ 2 := by positivity
    nlinarith [h1, h2, h3, h4, h5, h6, h7, h8]
  have hpoly :
      (Q.card * (d - 2)) ^ 2 ≤
        2 * Q.card *
          (d * (d * Q.card - 2 * Q.card) + 2 * (Q.card + 1) - 2 * d ^ 2) := by
    rw [Nat.mul_sub_left_distrib (2 * Q.card)
      (d * (d * Q.card - 2 * Q.card) + 2 * (Q.card + 1)) (2 * d ^ 2)]
    omega
  calc
    (Q.card * d - 2 * j) ^ 2 ≤ (Q.card * (d - 2)) ^ 2 := hsq
    _ ≤ 2 * Q.card *
        (d * (d * Q.card - 2 * Q.card) + 2 * (Q.card + 1) - 2 * d ^ 2) := hpoly
    _ ≤ 2 * Q.card *
        (d * (n - 2 * Q.card) + 2 * (j + 1) - 2 * d ^ 2) := by
      have hmul2 := Nat.mul_le_mul_left (2 * Q.card) hlow
      exact hmul2

theorem card_adjacentStratum_mul_succ_le_card_mul_of_switchLower_pos
    {n d j : ℕ} (Q : Finset (Fin n)) (hd : 4 ≤ d)
    (hq : 6 ≤ Q.card) (hsmall : d * Q.card ≤ n)
    (hqj : Q.card ≤ j) :
    (j + 1) * Fintype.card (simpleRegularGraphStratum n d Q (j + 1)) ≤
      Q.card * Fintype.card (simpleRegularGraphStratum n d Q j) := by
  have hsub : d * Q.card - 2 * Q.card ≤ n - 2 * Q.card := by
    omega
  have hmul : d * (d * Q.card - 2 * Q.card) ≤
      d * (n - 2 * Q.card) :=
    Nat.mul_le_mul_left d hsub
  have hjmul : 2 * (Q.card + 1) ≤ 2 * (j + 1) := by
    omega
  have hsum :
      d * (d * Q.card - 2 * Q.card) + 2 * (Q.card + 1) ≤
        d * (n - 2 * Q.card) + 2 * (j + 1) := by
    omega
  have hstrict :
      2 * d ^ 2 <
        d * (d * Q.card - 2 * Q.card) + 2 * (Q.card + 1) := by
    have hinner : d * Q.card - 2 * Q.card = Q.card * (d - 2) := by
      rw [Nat.mul_sub_left_distrib]
      simp [Nat.mul_comm]
    rw [hinner]
    obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le hd
    obtain ⟨q', hq'⟩ := Nat.exists_eq_add_of_le hq
    rw [hd', hq']
    have hd2 : 4 + d' - 2 = d' + 2 := by
      omega
    rw [hd2]
    have h1 : 0 ≤ d' ^ 2 * q' := by positivity
    have h2 : 0 ≤ d' ^ 2 := by positivity
    have h3 : 0 ≤ d' * q' := by positivity
    have h4 : 0 ≤ d' := by positivity
    have h5 : 0 ≤ q' := by positivity
    have h6 : 0 ≤ d' ^ 2 * q' ^ 2 := by positivity
    have h7 : 0 ≤ d' * q' ^ 2 := by positivity
    have h8 : 0 ≤ d' ^ 2 * q' ^ 2 := by positivity
    nlinarith [h1, h2, h3, h4, h5, h6, h7, h8]
  have hbracket :
      0 < d * (n - 2 * Q.card) + 2 * (j + 1) - 2 * d ^ 2 := by
    apply (Nat.sub_pos_iff_lt).2
    omega
  have hupper :=
    switching_upper_sq_le_two_mul_card_switch_lower_bracket
      Q hd hq hsmall hqj
  have hagg := card_adjacentStratum_mul_switchLower_le (j := j) Q hd hsmall
  let B := d * (n - 2 * Q.card) + 2 * (j + 1) - 2 * d ^ 2
  have hB : 0 < B := by
    apply Nat.pos_of_mul_pos_left
    have hpos' : 0 < 2 * (j + 1) * B := by
      dsimp [B]
      exact Nat.mul_pos (by omega) hbracket
    exact hpos'
  have h2B : 0 < 2 * B := Nat.mul_pos (by norm_num) hB
  have hchain :
      Fintype.card (simpleRegularGraphStratum n d Q (j + 1)) *
          (2 * (j + 1) * B) ≤
        Fintype.card (simpleRegularGraphStratum n d Q j) *
          (2 * Q.card * B) := by
    have hright := Nat.mul_le_mul_left
      (Fintype.card (simpleRegularGraphStratum n d Q j)) hupper
    change Fintype.card (simpleRegularGraphStratum n d Q (j + 1)) *
        (2 * (j + 1) * B) ≤
      Fintype.card (simpleRegularGraphStratum n d Q j) *
        (2 * Q.card * B)
    calc
      Fintype.card (simpleRegularGraphStratum n d Q (j + 1)) *
          (2 * (j + 1) * B) ≤
        Fintype.card (simpleRegularGraphStratum n d Q j) *
          (Q.card * d - 2 * j) ^ 2 := by
            simpa [B] using hagg
      _ ≤ Fintype.card (simpleRegularGraphStratum n d Q j) *
          (2 * Q.card * B) := hright
  have hchain' :
      ((j + 1) *
          Fintype.card (simpleRegularGraphStratum n d Q (j + 1))) *
          (2 * B) ≤
        (Q.card *
          Fintype.card (simpleRegularGraphStratum n d Q j)) *
          (2 * B) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hchain
  exact Nat.le_of_mul_le_mul_right hchain' h2B

theorem card_stratum_mul_prod_succ_le_pow_card
    {n d s : ℕ} (Q : Finset (Fin n)) (hd : 4 ≤ d)
    (hq : 6 ≤ Q.card) (hsmall : d * Q.card ≤ n) :
    (∏ i ∈ Finset.range s, (Q.card + i + 1)) *
          Fintype.card (simpleRegularGraphStratum n d Q (Q.card + s)) ≤
        Q.card ^ s *
          Fintype.card (simpleRegularGraphStratum n d Q Q.card) := by
  induction s with
  | zero =>
      simp
  | succ s ih =>
      have hstep :=
        card_adjacentStratum_mul_succ_le_card_mul_of_switchLower_pos
          (j := Q.card + s) Q hd hq hsmall (by omega)
      have hstep' :
          (Q.card + s + 1) *
              Fintype.card (simpleRegularGraphStratum n d Q (Q.card + s + 1)) ≤
            Q.card *
              Fintype.card (simpleRegularGraphStratum n d Q (Q.card + s)) := by
        simpa [Nat.add_assoc] using hstep
      have hstep_mul := Nat.mul_le_mul_left
        (∏ i ∈ Finset.range s, (Q.card + i + 1)) hstep'
      have ih_mul := Nat.mul_le_mul_left Q.card ih
      simp only [Finset.prod_range_succ]
      calc
        (∏ i ∈ Finset.range s, (Q.card + i + 1)) *
              (Q.card + s + 1) *
              Fintype.card (simpleRegularGraphStratum n d Q (Q.card + s + 1)) ≤
            (∏ i ∈ Finset.range s, (Q.card + i + 1)) *
              (Q.card *
                Fintype.card (simpleRegularGraphStratum n d Q (Q.card + s))) := by
          simpa [mul_assoc] using hstep_mul
        _ ≤ Q.card *
              (Q.card ^ s *
                Fintype.card (simpleRegularGraphStratum n d Q Q.card)) := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using ih_mul
        _ = Q.card ^ (s + 1) *
              Fintype.card (simpleRegularGraphStratum n d Q Q.card) := by
          rw [pow_succ]
          ring

/-- The switching inequality iterated `s` times from stratum `|Q|`, with the factors of
`card_adjacentStratum_mul_switchLower_le` kept unsimplified:
`(∏_{i<s} 2(|Q|+i+1)(d(n - 2|Q|) + 2(|Q|+i+1) - 2d²)) |S_{|Q|+s}| ≤
(∏_{i<s} (|Q| d - 2(|Q|+i))²) |S_{|Q|}|`. -/
theorem card_stratum_mul_raw_switch_product_le
    {n d s : ℕ} (Q : Finset (Fin n)) (hd : 4 ≤ d)
    (hsmall : d * Q.card ≤ n) :
    (∏ i ∈ Finset.range s,
        (2 * (Q.card + i + 1) *
          (d * (n - 2 * Q.card) + 2 * (Q.card + i + 1) - 2 * d ^ 2))) *
        Fintype.card (simpleRegularGraphStratum n d Q (Q.card + s)) ≤
      (∏ i ∈ Finset.range s,
        (Q.card * d - 2 * (Q.card + i)) ^ 2) *
        Fintype.card (simpleRegularGraphStratum n d Q Q.card) := by
  induction s with
  | zero =>
      simp
  | succ s ih =>
      have hstep :=
        card_adjacentStratum_mul_switchLower_le
          (j := Q.card + s) Q hd hsmall
      have hstep' :
          Fintype.card (simpleRegularGraphStratum n d Q (Q.card + s + 1)) *
              (2 * (Q.card + s + 1) *
                (d * (n - 2 * Q.card) + 2 * (Q.card + s + 1) - 2 * d ^ 2)) ≤
            Fintype.card (simpleRegularGraphStratum n d Q (Q.card + s)) *
              (Q.card * d - 2 * (Q.card + s)) ^ 2 := by
        simpa [Nat.add_assoc] using hstep
      have hD :=
        Nat.mul_le_mul_left
          (∏ i ∈ Finset.range s,
            (2 * (Q.card + i + 1) *
              (d * (n - 2 * Q.card) + 2 * (Q.card + i + 1) - 2 * d ^ 2)))
          hstep'
      have hN :=
        Nat.mul_le_mul_right
          ((Q.card * d - 2 * (Q.card + s)) ^ 2)
          ih
      have hmain :
          ((∏ i ∈ Finset.range s,
              (2 * (Q.card + i + 1) *
                (d * (n - 2 * Q.card) + 2 * (Q.card + i + 1) - 2 * d ^ 2))) *
              (2 * (Q.card + s + 1) *
                (d * (n - 2 * Q.card) + 2 * (Q.card + s + 1) - 2 * d ^ 2))) *
              Fintype.card (simpleRegularGraphStratum n d Q (Q.card + s + 1)) ≤
            ((∏ i ∈ Finset.range s,
              (Q.card * d - 2 * (Q.card + i)) ^ 2) *
              (Q.card * d - 2 * (Q.card + s)) ^ 2) *
              Fintype.card (simpleRegularGraphStratum n d Q Q.card) := by
        calc
          _ = (∏ i ∈ Finset.range s,
                (2 * (Q.card + i + 1) *
                  (d * (n - 2 * Q.card) + 2 * (Q.card + i + 1) - 2 * d ^ 2))) *
                (Fintype.card (simpleRegularGraphStratum n d Q (Q.card + s + 1)) *
                  (2 * (Q.card + s + 1) *
                    (d * (n - 2 * Q.card) + 2 * (Q.card + s + 1) - 2 * d ^ 2))) := by
            ring
          _ ≤ (∏ i ∈ Finset.range s,
                (2 * (Q.card + i + 1) *
                  (d * (n - 2 * Q.card) + 2 * (Q.card + i + 1) - 2 * d ^ 2))) *
                (Fintype.card (simpleRegularGraphStratum n d Q (Q.card + s)) *
                  (Q.card * d - 2 * (Q.card + s)) ^ 2) := hD
          _ = ((∏ i ∈ Finset.range s,
                (2 * (Q.card + i + 1) *
                  (d * (n - 2 * Q.card) + 2 * (Q.card + i + 1) - 2 * d ^ 2))) *
                Fintype.card (simpleRegularGraphStratum n d Q (Q.card + s))) *
                (Q.card * d - 2 * (Q.card + s)) ^ 2 := by
            ring
          _ ≤ ((∏ i ∈ Finset.range s,
                (Q.card * d - 2 * (Q.card + i)) ^ 2) *
                Fintype.card (simpleRegularGraphStratum n d Q Q.card)) *
                (Q.card * d - 2 * (Q.card + s)) ^ 2 := by
            simpa [mul_assoc, mul_left_comm, mul_comm] using hN
          _ = ((∏ i ∈ Finset.range s,
                (Q.card * d - 2 * (Q.card + i)) ^ 2) *
                (Q.card * d - 2 * (Q.card + s)) ^ 2) *
                Fintype.card (simpleRegularGraphStratum n d Q Q.card) := by
            ring
      simpa [Finset.prod_range_succ, Nat.add_assoc, mul_assoc, mul_left_comm, mul_comm] using hmain

theorem card_stratum_tail_mul_gap_le_card_mul
    {n d r t : ℕ} (Q : Finset (Fin n)) (hd : 4 ≤ d)
    (hq : 6 ≤ Q.card) (hsmall : d * Q.card ≤ n)
    (hqr : Q.card ≤ r) :
    (r + 1 - Q.card) *
        (∑ i ∈ Finset.range t,
          Fintype.card (simpleRegularGraphStratum n d Q (r + 1 + i))) ≤
      Q.card * Fintype.card (simpleRegularGraphStratum n d Q r) := by
  let S : ℕ → ℕ :=
    fun j => Fintype.card (simpleRegularGraphStratum n d Q j)
  have hstep : ∀ j : ℕ, Q.card ≤ j →
      (j + 1) * S (j + 1) ≤ Q.card * S j := by
    intro j hj
    dsimp [S]
    exact card_adjacentStratum_mul_succ_le_card_mul_of_switchLower_pos
      Q hd hq hsmall hj
  let c := r + 1 - Q.card
  have hclaim : ∀ s : ℕ,
      c * (∑ i ∈ Finset.range s, S (r + 1 + i)) + Q.card * S (r + s) ≤
        Q.card * S r := by
    intro s
    induction s with
    | zero =>
        simp
    | succ s ih =>
        have hs := hstep (r + s) (by omega)
        have hcoeff : c + Q.card = r + 1 := by
          dsimp [c]
          omega
        have hcoef_le :
            (c + Q.card) * S (r + s + 1) ≤
              (r + s + 1) * S (r + s + 1) := by
          apply Nat.mul_le_mul_right
          omega
        have hstep2 :
            c * S (r + s + 1) + Q.card * S (r + s + 1) ≤
              Q.card * S (r + s) := by
          have hcoef := hcoef_le.trans hs
          simpa [Nat.add_mul, add_assoc, add_comm, add_left_comm] using hcoef
        rw [Finset.sum_range_succ]
        have hidx1 : r + 1 + s = r + s + 1 := by omega
        have hidx2 : r + (s + 1) = r + s + 1 := by omega
        rw [hidx1, hidx2]
        simp only [Nat.mul_add]
        calc
          c * (∑ i ∈ Finset.range s, S (r + 1 + i)) +
                c * S (r + s + 1) + Q.card * S (r + s + 1) ≤
              c * (∑ i ∈ Finset.range s, S (r + 1 + i)) +
                Q.card * S (r + s) := by
            simpa [add_assoc] using
              (Nat.add_le_add_left hstep2
                (c * (∑ i ∈ Finset.range s, S (r + 1 + i))))
          _ ≤ Q.card * S r := by
            simpa [add_assoc] using ih
  have hlast := hclaim t
  have hdrop :
      c * (∑ i ∈ Finset.range t, S (r + 1 + i)) ≤
        c * (∑ i ∈ Finset.range t, S (r + 1 + i)) + Q.card * S (r + t) :=
    Nat.le_add_right _ _
  have hfinal := hdrop.trans hlast
  simpa [S, c] using hfinal

theorem card_adjacentStratum_le_div_of_switchLower_pos {n d j : ℕ}
    (Q : Finset (Fin n)) (hd : 4 ≤ d) (hsmall : d * Q.card ≤ n)
    (hpos :
      0 < 2 * (j + 1) *
        (d * (n - 2 * Q.card) + 2 * (j + 1) - 2 * d ^ 2)) :
    Fintype.card (simpleRegularGraphStratum n d Q (j + 1)) ≤
      (Fintype.card (simpleRegularGraphStratum n d Q j) *
        (Q.card * d - 2 * j) ^ 2) /
        (2 * (j + 1) *
          (d * (n - 2 * Q.card) + 2 * (j + 1) - 2 * d ^ 2)) := by
  exact (Nat.le_div_iff_mul_le hpos).2
    (card_adjacentStratum_mul_switchLower_le Q hd hsmall)

theorem nat_ge_six_of_two_mul_lt_le_choose_two {q e : ℕ}
    (hthr : 2 * q < e) (he : e ≤ q.choose 2) : 6 ≤ q := by
  by_contra hq
  have hq5 : q ≤ 5 := by omega
  interval_cases q <;> norm_num [Nat.choose] at hthr he ⊢ <;> omega

theorem internalEdgeCount_le_choose_two {n d : ℕ}
    (Q : Finset (Fin n)) (G : simpleRegularGraphCarrier n d) :
    internalEdgeCount G.1 Q ≤ Q.card.choose 2 := by
  unfold internalEdgeCount
  let K : SimpleGraph Q := SimpleGraph.comap (fun v : Q => v.1) G.1
  have h := K.card_edgeFinset_le_card_choose_two
  simpa [K] using h

theorem switchLower_pos_of_bad_stratum {n d k j : ℕ}
    (Q : Finset (Fin n))
    (G : simpleRegularGraphStratum n d Q (j + 1))
    (hd : 4 ≤ d) (hk : 16 ≤ k) (hsmall : d * Q.card ≤ n)
    (hbad : ¬ (8 * (j + 1) ≤ k * Q.card)) :
    0 < 2 * (j + 1) *
      (d * (n - 2 * Q.card) + 2 * (j + 1) - 2 * d ^ 2) := by
  have hE := internalEdgeCount_le_choose_two Q G.1
  rw [G.2] at hE
  have hthr : 2 * Q.card < j + 1 := by
    have hkq := Nat.mul_le_mul_right Q.card hk
    omega
  have hq6 : 6 ≤ Q.card :=
    nat_ge_six_of_two_mul_lt_le_choose_two hthr hE
  have hd2 : 2 ≤ d := by omega
  have h2q_d : 2 * Q.card ≤ d * Q.card :=
    Nat.mul_le_mul_right Q.card hd2
  have h2q : 2 * Q.card ≤ n := h2q_d.trans hsmall
  have hsub : d * Q.card - 2 * Q.card ≤ n - 2 * Q.card :=
    Nat.sub_le_sub_right hsmall (2 * Q.card)
  have hdecomp : d * Q.card - 2 * Q.card =
      Q.card * (d - 2) := by
    rw [Nat.mul_sub_left_distrib]
    simp [Nat.mul_comm]
  rw [hdecomp] at hsub
  have hlin : 2 * d ≤ 6 * (d - 2) := by omega
  have hqmul : 2 * d ≤ Q.card * (d - 2) :=
    hlin.trans (Nat.mul_le_mul_right (d - 2) hq6)
  have hprod := Nat.mul_le_mul_left d hqmul
  have hlower : 2 * d ^ 2 ≤ d * (n - 2 * Q.card) := by
    apply le_trans ?_ (Nat.mul_le_mul_left d hsub)
    simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using hprod
  have hinnerpos :
      0 < d * (n - 2 * Q.card) + 2 * (j + 1) - 2 * d ^ 2 := by
    omega
  exact Nat.mul_pos (by omega) hinnerpos

theorem switchNumerator_two_mul_le_of_bad_stratum {n d k j : ℕ}
    (Q : Finset (Fin n))
    (G : simpleRegularGraphStratum n d Q (j + 1))
    (hd : 4 ≤ d) (hk : 16 ≤ k) (hsmall : d * Q.card ≤ n)
    (hbad : ¬ (8 * (j + 1) ≤ k * Q.card)) :
    2 * (Q.card * d - 2 * j) ^ 2 ≤
      2 * (j + 1) *
        (d * (n - 2 * Q.card) + 2 * (j + 1) - 2 * d ^ 2) := by
  have hE := internalEdgeCount_le_choose_two Q G.1
  rw [G.2] at hE
  have he : 2 * Q.card < j + 1 := by
    have hkq := Nat.mul_le_mul_right Q.card hk
    omega
  have hq6 : 6 ≤ Q.card :=
    nat_ge_six_of_two_mul_lt_le_choose_two he hE
  have hbase :
      Q.card ^ 2 * (d - 4) ^ 2 ≤
        (2 * Q.card + 1) *
          (d * Q.card * (d - 2) + 4 * Q.card + 2 -
            2 * d ^ 2) := by
    let u := d - 4
    have hqmul : 6 * u ≤ Q.card * u :=
      Nat.mul_le_mul_right u hq6
    have hq2 : 6 * 2 ≤ Q.card * 2 :=
      Nat.mul_le_mul_right 2 hq6
    have hraw :
        2 * (u + 4) ^ 2 ≤
          (u + 4) * Q.card * (u + 2) + 4 * Q.card + 2 := by
      nlinarith
    have hraw' :
        (2 * Q.card + 1) * (2 * (u + 4) ^ 2) ≤
          (2 * Q.card + 1) *
            ((u + 4) * Q.card * (u + 2) + 4 * Q.card + 2) :=
      Nat.mul_le_mul_left (2 * Q.card + 1) hraw
    have hpoly :
        Q.card ^ 2 * u ^ 2 ≤
          (2 * Q.card + 1) *
            ((u + 4) * Q.card * (u + 2) + 4 * Q.card + 2 -
              2 * (u + 4) ^ 2) := by
      rw [Nat.mul_sub_left_distrib]
      apply (Nat.le_sub_iff_add_le hraw').2
      nlinarith [hqmul, hq2]
    have hdeq : u + 4 = d := by
      dsimp [u]
      omega
    have hdm2 : u + 2 = d - 2 := by
      dsimp [u]
      omega
    calc
      Q.card ^ 2 * (d - 4) ^ 2 = Q.card ^ 2 * u ^ 2 := by
        rfl
      _ ≤ (2 * Q.card + 1) *
            ((u + 4) * Q.card * (u + 2) + 4 * Q.card + 2 -
              2 * (u + 4) ^ 2) := hpoly
      _ = (2 * Q.card + 1) *
            (d * Q.card * (d - 2) + 4 * Q.card + 2 - 2 * d ^ 2) := by
        rw [hdeq, hdm2]
  have h4q : 4 * Q.card ≤ 2 * j := by
    omega
  have hp0 : Q.card * d - 2 * j ≤ Q.card * d - 4 * Q.card :=
    Nat.sub_le_sub_left h4q (Q.card * d)
  have hfactorp : Q.card * d - 4 * Q.card = Q.card * (d - 4) := by
    rw [Nat.mul_sub_left_distrib]
    simp [Nat.mul_comm]
  have hp : Q.card * d - 2 * j ≤ Q.card * (d - 4) :=
    hp0.trans_eq hfactorp
  have hp2 := Nat.pow_le_pow_left hp 2
  have hp2' :
      (Q.card * d - 2 * j) ^ 2 ≤ Q.card ^ 2 * (d - 4) ^ 2 := by
    simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using hp2
  have hsub : d * Q.card - 2 * Q.card ≤ n - 2 * Q.card :=
    Nat.sub_le_sub_right hsmall (2 * Q.card)
  have hfactor :
      d * (d * Q.card - 2 * Q.card) =
        d * Q.card * (d - 2) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    simp [mul_assoc, mul_comm]
  have hprod := Nat.mul_le_mul_left d hsub
  have hrawlow :
      d * Q.card * (d - 2) + 4 * Q.card + 2 ≤
        d * (n - 2 * Q.card) + 2 * (j + 1) := by
    calc
      d * Q.card * (d - 2) + 4 * Q.card + 2 =
          d * (d * Q.card - 2 * Q.card) + 4 * Q.card + 2 := by
            rw [hfactor]
      _ ≤ d * (n - 2 * Q.card) + 4 * Q.card + 2 := by
        exact Nat.add_le_add_right hprod (4 * Q.card + 2)
      _ ≤ d * (n - 2 * Q.card) + 2 * (j + 1) := by
        omega
  have hinner :
      d * Q.card * (d - 2) + 4 * Q.card + 2 - 2 * d ^ 2 ≤
        d * (n - 2 * Q.card) + 2 * (j + 1) - 2 * d ^ 2 :=
    Nat.sub_le_sub_right hrawlow (2 * d ^ 2)
  have hebound : 2 * Q.card + 1 ≤ j + 1 := by
    omega
  have hmul1 := Nat.mul_le_mul_right
    (d * (n - 2 * Q.card) + 2 * (j + 1) - 2 * d ^ 2) hebound
  have hmul2 := Nat.mul_le_mul_left (2 * Q.card + 1) hinner
  have hmain :
      (Q.card * d - 2 * j) ^ 2 ≤
        (j + 1) *
          (d * (n - 2 * Q.card) + 2 * (j + 1) - 2 * d ^ 2) :=
    hp2'.trans (hbase.trans (hmul2.trans hmul1))
  have hdouble := Nat.mul_le_mul_left 2 hmain
  simpa [mul_assoc] using hdouble

/-- For a bad index (`8 (j + 1) > k |Q|`) with `d ≥ 4`, `k ≥ 16` and `d |Q| ≤ n`, stratum `j + 1`
has at most half as many graphs as stratum `j`. -/
theorem card_adjacentStratum_two_mul_le_of_bad_index {n d k j : ℕ}
    (Q : Finset (Fin n)) (hd : 4 ≤ d) (hk : 16 ≤ k)
    (hsmall : d * Q.card ≤ n)
    (hbad : ¬ (8 * (j + 1) ≤ k * Q.card)) :
    2 * Fintype.card (simpleRegularGraphStratum n d Q (j + 1)) ≤
      Fintype.card (simpleRegularGraphStratum n d Q j) := by
  by_cases hzero :
      Fintype.card (simpleRegularGraphStratum n d Q (j + 1)) = 0
  · rw [hzero]
    exact Nat.zero_le _
  · have hcardpos :
        0 < Fintype.card (simpleRegularGraphStratum n d Q (j + 1)) :=
      Nat.pos_of_ne_zero hzero
    have hnonempty :
        Nonempty (simpleRegularGraphStratum n d Q (j + 1)) :=
      Fintype.card_pos_iff.mp hcardpos
    let G : simpleRegularGraphStratum n d Q (j + 1) :=
      Classical.choice hnonempty
    have hpos :
        0 < 2 * (j + 1) *
          (d * (n - 2 * Q.card) + 2 * (j + 1) - 2 * d ^ 2) :=
      switchLower_pos_of_bad_stratum Q G hd hk hsmall hbad
    have hcap :=
      switchNumerator_two_mul_le_of_bad_stratum Q G hd hk hsmall hbad
    have hagg :=
      card_adjacentStratum_mul_switchLower_le (j := j) Q hd hsmall
    let A := Fintype.card (simpleRegularGraphStratum n d Q (j + 1))
    let B := Fintype.card (simpleRegularGraphStratum n d Q j)
    let N := (Q.card * d - 2 * j) ^ 2
    let L := 2 * (j + 1) *
      (d * (n - 2 * Q.card) + 2 * (j + 1) - 2 * d ^ 2)
    change 2 * A ≤ B
    change A * L ≤ B * N at hagg
    change 2 * N ≤ L at hcap
    change 0 < L at hpos
    by_cases hnum : N = 0
    · have hprod : A * L ≤ 0 := by
        simpa [hnum] using hagg
      have hprod0 : A * L = 0 := Nat.eq_zero_of_le_zero hprod
      have hA0 : A = 0 := by
        rcases Nat.mul_eq_zero.mp hprod0 with hA0 | hL0
        · exact hA0
        · exact False.elim ((Nat.ne_of_gt hpos) hL0)
      rw [hA0]
      exact Nat.zero_le _
    · have hnumpos : 0 < N := Nat.pos_of_ne_zero hnum
      have hleft := Nat.mul_le_mul_left A hcap
      have hchain := hleft.trans hagg
      have hchain' : (2 * A) * N ≤ B * N := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hchain
      exact Nat.le_of_mul_le_mul_right hchain' hnumpos

theorem sum_stratum_tail_le_of_bad_start {n d k j t : ℕ}
    (Q : Finset (Fin n)) (hd : 4 ≤ d) (hk : 16 ≤ k)
    (hsmall : d * Q.card ≤ n)
    (hbad : ¬ (8 * (j + 1) ≤ k * Q.card)) :
    (∑ i ∈ Finset.range t,
      Fintype.card (simpleRegularGraphStratum n d Q (j + 1 + i))) ≤
      Fintype.card (simpleRegularGraphStratum n d Q j) := by
  have hclaim : ∀ s : ℕ,
      (∑ i ∈ Finset.range s,
        Fintype.card (simpleRegularGraphStratum n d Q (j + 1 + i))) +
        Fintype.card (simpleRegularGraphStratum n d Q (j + s)) ≤
      Fintype.card (simpleRegularGraphStratum n d Q j) := by
    intro s
    induction s with
    | zero =>
        simp
    | succ s ih =>
        have hbad_s : ¬ (8 * (j + s + 1) ≤ k * Q.card) := by
          omega
        have hstep :=
          card_adjacentStratum_two_mul_le_of_bad_index
            (j := j + s) Q hd hk hsmall hbad_s
        have hstep' :
            2 * Fintype.card (simpleRegularGraphStratum n d Q (j + s + 1)) ≤
              Fintype.card (simpleRegularGraphStratum n d Q (j + s)) := by
          simpa [Nat.add_assoc] using hstep
        rw [Finset.sum_range_succ]
        have hlast :
            Fintype.card (simpleRegularGraphStratum n d Q (j + 1 + s)) =
              Fintype.card (simpleRegularGraphStratum n d Q (j + s + 1)) := by
          have hidx : j + 1 + s = j + s + 1 := by omega
          rw [hidx]
        have hlast2 :
            Fintype.card (simpleRegularGraphStratum n d Q (j + (s + 1))) =
              Fintype.card (simpleRegularGraphStratum n d Q (j + s + 1)) := by
          have hidx : j + (s + 1) = j + s + 1 := by omega
          rw [hidx]
        rw [hlast, hlast2]
        omega
  have hlast := hclaim t
  omega

theorem card_adjacentStratum_le_div_of_bad_index {n d k j : ℕ}
    (Q : Finset (Fin n)) (hd : 4 ≤ d) (hk : 16 ≤ k)
    (hsmall : d * Q.card ≤ n)
    (hbad : ¬ (8 * (j + 1) ≤ k * Q.card)) :
    Fintype.card (simpleRegularGraphStratum n d Q (j + 1)) ≤
      (Fintype.card (simpleRegularGraphStratum n d Q j) *
        (Q.card * d - 2 * j) ^ 2) /
        (2 * (j + 1) *
          (d * (n - 2 * Q.card) + 2 * (j + 1) - 2 * d ^ 2)) := by
  by_cases hzero :
      Fintype.card (simpleRegularGraphStratum n d Q (j + 1)) = 0
  · rw [hzero]
    exact Nat.zero_le _
  · have hcardpos :
        0 < Fintype.card (simpleRegularGraphStratum n d Q (j + 1)) :=
      Nat.pos_of_ne_zero hzero
    have hnonempty :
        Nonempty (simpleRegularGraphStratum n d Q (j + 1)) :=
      Fintype.card_pos_iff.mp hcardpos
    let G : simpleRegularGraphStratum n d Q (j + 1) :=
      Classical.choice hnonempty
    have hpos :
        0 < 2 * (j + 1) *
          (d * (n - 2 * Q.card) + 2 * (j + 1) - 2 * d ^ 2) :=
      switchLower_pos_of_bad_stratum Q G hd hk hsmall hbad
    exact card_adjacentStratum_le_div_of_switchLower_pos Q hd hsmall hpos

/-- The stratum of a simple `d`-regular graph: its number of edges inside `Q`, which is at most
`|Q| d`. -/
noncomputable def simpleRegularGraphStratumIndex {n d : ℕ}
    (Q : Finset (Fin n)) (G : simpleRegularGraphCarrier n d) :
    Fin (Q.card * d + 1) :=
  ⟨internalEdgeCount G.1 Q, by
    have h := internalEdgeCount_le_half_degree_card G.1 d Q G.2
    have h' : 2 * internalEdgeCount G.1 Q ≤ Q.card * d := by
      simpa [Nat.mul_comm] using h
    omega⟩

/-- The graphs with stratum index `j` are in bijection with the stratum
`simpleRegularGraphStratum n d Q j`. -/
noncomputable def simpleRegularGraphStratumFiberEquiv
    {n d : ℕ} (Q : Finset (Fin n))
    {j : Fin (Q.card * d + 1)} :
    {G : simpleRegularGraphCarrier n d //
        simpleRegularGraphStratumIndex Q G = j} ≃
      simpleRegularGraphStratum n d Q j.1 where
  toFun z := by
    have hindex : internalEdgeCount z.1.1 Q = j.1 := by
      exact congrArg Fin.val z.2
    exact ⟨z.1, hindex⟩
  invFun z := by
    refine ⟨z.1, ?_⟩
    apply Fin.ext
    exact z.2
  left_inv z := by
    apply Subtype.ext
    rfl
  right_inv z := by
    apply Subtype.ext
    rfl

theorem card_simpleRegularGraphCarrier_eq_sum_strata
    {n d : ℕ} (Q : Finset (Fin n)) :
    Fintype.card (simpleRegularGraphCarrier n d) =
      ∑ j : Fin (Q.card * d + 1),
        Fintype.card (simpleRegularGraphStratum n d Q j.1) := by
  let f : simpleRegularGraphCarrier n d → Fin (Q.card * d + 1) :=
    fun G => simpleRegularGraphStratumIndex Q G
  calc
    Fintype.card (simpleRegularGraphCarrier n d) =
        Fintype.card (Σ j : Fin (Q.card * d + 1),
          {G : simpleRegularGraphCarrier n d // f G = j}) := by
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm
    _ = ∑ j : Fin (Q.card * d + 1),
        Fintype.card {G : simpleRegularGraphCarrier n d // f G = j} := by
      rw [Fintype.card_sigma]
    _ = ∑ j : Fin (Q.card * d + 1),
        Fintype.card (simpleRegularGraphStratum n d Q j.1) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact Fintype.card_congr (simpleRegularGraphStratumFiberEquiv Q)

/-- The bad graphs with stratum index `j` correspond to stratum `j` when `j` is a bad index
(`8 j > k |Q|`), and to the empty type otherwise. -/
noncomputable def simpleGraphBadStratumFiberEquiv
    {n d k : ℕ} (Q : Finset (Fin n))
    {j : Fin (Q.card * d + 1)} :
    {G : simpleGraphBadCarrier n d k Q //
        simpleRegularGraphStratumIndex Q G.1 = j} ≃
      {_G : simpleRegularGraphStratum n d Q j.1 //
        ¬ (8 * j.1 ≤ k * Q.card)} where
  toFun z := by
    have hindex : internalEdgeCount z.1.1.1 Q = j.1 := by
      exact congrArg Fin.val z.2
    refine ⟨⟨z.1.1, hindex⟩, ?_⟩
    intro hbadj
    apply z.1.2
    simpa [hindex] using hbadj
  invFun z := by
    have hbad : ¬ (8 * internalEdgeCount z.1.1.1 Q ≤ k * Q.card) := by
      intro h
      apply z.2
      simpa [z.1.2] using h
    refine ⟨⟨z.1.1, hbad⟩, ?_⟩
    apply Fin.ext
    exact z.1.2
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv z := by
    apply Subtype.ext
    rfl

theorem card_simpleGraphBadCarrier_eq_sum_strata
    {n d k : ℕ} (Q : Finset (Fin n)) :
    Fintype.card (simpleGraphBadCarrier n d k Q) =
      ∑ j : Fin (Q.card * d + 1),
        if ¬ (8 * j.1 ≤ k * Q.card) then
          Fintype.card {_G : simpleRegularGraphStratum n d Q j.1 //
            ¬ (8 * j.1 ≤ k * Q.card)}
        else 0 := by
  let f : simpleGraphBadCarrier n d k Q → Fin (Q.card * d + 1) :=
    fun G => simpleRegularGraphStratumIndex Q G.1
  calc
    Fintype.card (simpleGraphBadCarrier n d k Q) =
        Fintype.card (Σ j : Fin (Q.card * d + 1),
          {G : simpleGraphBadCarrier n d k Q // f G = j}) := by
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm
    _ = ∑ j : Fin (Q.card * d + 1),
        Fintype.card {G : simpleGraphBadCarrier n d k Q // f G = j} := by
      rw [Fintype.card_sigma]
    _ = ∑ j : Fin (Q.card * d + 1),
        if ¬ (8 * j.1 ≤ k * Q.card) then
          Fintype.card {_G : simpleRegularGraphStratum n d Q j.1 //
            ¬ (8 * j.1 ≤ k * Q.card)}
        else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hbad : ¬ (8 * j.1 ≤ k * Q.card)
      · rw [ite_eq_left hbad]
        exact Fintype.card_congr (simpleGraphBadStratumFiberEquiv Q)
      · rw [ite_eq_right hbad]
        refine Fintype.card_eq_zero_iff.mpr ⟨fun z => ?_⟩
        apply hbad
        have hindex : f z = j := by
          simpa [f] using z.2
        have hval := congrArg Fin.val hindex
        have hnot := z.1.2
        change ¬ (8 * internalEdgeCount z.1.1.1 Q ≤ k * Q.card) at hnot
        change internalEdgeCount z.1.1.1 Q = j.1 at hval
        omega

theorem card_simpleGraphBadCarrier_eq_stratum_tail
    {n d k : ℕ} (Q : Finset (Fin n)) :
    Fintype.card (simpleGraphBadCarrier n d k Q) =
      ∑ i ∈ Finset.range
          ((Q.card * d + 1) - (k * Q.card / 8 + 1)),
        Fintype.card
          (simpleRegularGraphStratum n d Q (k * Q.card / 8 + 1 + i)) := by
  let b := k * Q.card / 8 + 1
  let N := Q.card * d + 1
  let badIndices : Finset (Fin N) :=
    Finset.univ.filter (fun j : Fin N => ¬ (8 * j.1 ≤ k * Q.card))
  have hguard (j : ℕ) :
      ¬ (8 * j ≤ k * Q.card) ↔ b ≤ j := by
    dsimp [b]
    omega
  have hcard (j : Fin N)
      (hj : ¬ (8 * j.1 ≤ k * Q.card)) :
      Fintype.card
          {G : simpleRegularGraphStratum n d Q j.1 //
            ¬ (8 * j.1 ≤ k * Q.card)} =
        Fintype.card (simpleRegularGraphStratum n d Q j.1) := by
    let e :
        {G : simpleRegularGraphStratum n d Q j.1 //
            ¬ (8 * j.1 ≤ k * Q.card)} ≃
          simpleRegularGraphStratum n d Q j.1 :=
      { toFun := fun z => z.1
        invFun := fun G => ⟨G, hj⟩
        left_inv := by
          intro z
          apply Subtype.ext
          rfl
        right_inv := by
          intro G
          rfl }
    exact Fintype.card_congr e
  have hshift :
      (∑ j ∈ badIndices,
          Fintype.card (simpleRegularGraphStratum n d Q j.1)) =
        ∑ i ∈ Finset.range (N - b),
          Fintype.card (simpleRegularGraphStratum n d Q (b + i)) := by
    apply Finset.sum_bij (fun j hj => j.1 - b)
    · intro j hj
      have hjbad := Finset.mem_filter.mp hj |>.2
      have hjb : b ≤ j.1 := (hguard j.1).1 hjbad
      apply Finset.mem_range.mpr
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      apply Fin.ext
      have hj₁b : b ≤ j₁.1 :=
        (hguard j₁.1).1 (Finset.mem_filter.mp hj₁ |>.2)
      have hj₂b : b ≤ j₂.1 :=
        (hguard j₂.1).1 (Finset.mem_filter.mp hj₂ |>.2)
      omega
    · intro i hi
      have hiN : i < N - b := Finset.mem_range.mp hi
      have hbin : b + i < N := by
        simpa [Nat.add_comm] using (Nat.lt_sub_iff_add_lt.mp hiN)
      refine ⟨⟨b + i, hbin⟩, ?_, ?_⟩
      · change ⟨b + i, hbin⟩ ∈
          Finset.univ.filter (fun j : Fin N => ¬ (8 * j.1 ≤ k * Q.card))
        apply Finset.mem_filter.mpr
        constructor
        · exact Finset.mem_univ _
        · exact (hguard (b + i)).2 (Nat.le_add_right b i)
      · exact Nat.add_sub_cancel_left b i
    · intro j hj
      have hjb : b ≤ j.1 :=
        (hguard j.1).1 (Finset.mem_filter.mp hj |>.2)
      have hidx : b + (j.1 - b) = j.1 :=
        Nat.add_sub_of_le hjb
      exact congrArg (fun r =>
        Fintype.card (simpleRegularGraphStratum n d Q r)) hidx.symm
  rw [card_simpleGraphBadCarrier_eq_sum_strata Q]
  rw [← Finset.sum_filter]
  have hfiltered :
      (∑ j ∈ badIndices,
          Fintype.card
            {G : simpleRegularGraphStratum n d Q j.1 //
              ¬ (8 * j.1 ≤ k * Q.card)}) =
        ∑ j ∈ badIndices,
          Fintype.card (simpleRegularGraphStratum n d Q j.1) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact hcard j (Finset.mem_filter.mp hj |>.2)
  change (∑ j ∈ badIndices,
      Fintype.card
        {G : simpleRegularGraphStratum n d Q j.1 //
          ¬ (8 * j.1 ≤ k * Q.card)}) =
      _
  rw [hfiltered, hshift]

/-- For `d ≥ 4`, `k ≥ 16` and `d |Q| ≤ n`, the number of graphs with more than `k |Q| / 8` edges
inside `Q` is at most the size of the stratum `k |Q| / 8`, by the halving of
`card_adjacentStratum_two_mul_le_of_bad_index` summed over the tail. -/
theorem card_simpleGraphBadCarrier_le_prebad_stratum {n d k : ℕ}
    (Q : Finset (Fin n)) (hd : 4 ≤ d) (hk : 16 ≤ k)
    (hsmall : d * Q.card ≤ n) :
    Fintype.card (simpleGraphBadCarrier n d k Q) ≤
      Fintype.card
        (simpleRegularGraphStratum n d Q (k * Q.card / 8)) := by
  let b := k * Q.card / 8 + 1
  let N := Q.card * d + 1
  rw [card_simpleGraphBadCarrier_eq_stratum_tail Q]
  have hbad : ¬ (8 * (k * Q.card / 8 + 1) ≤ k * Q.card) := by
    omega
  have htail :=
    sum_stratum_tail_le_of_bad_start
      (j := k * Q.card / 8) (t := N - b) Q hd hk hsmall hbad
  simpa [b, N, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htail

/-- The iterated switching inequality, comparing the graphs with more than `k |Q| / 8` edges
inside `Q` with all simple `d`-regular graphs: for `d ≥ 4`, `k ≥ 16` and `d |Q| ≤ n`, the number
of bad graphs times the product of the switching lower factors over `i < k |Q| / 8 - |Q|` is at
most the number of all graphs times the product of the upper factors `(|Q| d - 2(|Q| + i))²`.
The arithmetic comparison of the two products is done separately. -/
theorem card_simpleGraphBadCarrier_mul_raw_switch_denominator_le
    {n d k : ℕ} (Q : Finset (Fin n)) (hd : 4 ≤ d)
    (hk : 16 ≤ k) (hsmall : d * Q.card ≤ n) :
    Fintype.card (simpleGraphBadCarrier n d k Q) *
        (∏ i ∈ Finset.range (k * Q.card / 8 - Q.card),
          (2 * (Q.card + i + 1) *
            (d * (n - 2 * Q.card) + 2 * (Q.card + i + 1) - 2 * d ^ 2))) ≤
      Fintype.card (simpleRegularGraphCarrier n d) *
        (∏ i ∈ Finset.range (k * Q.card / 8 - Q.card),
          (Q.card * d - 2 * (Q.card + i)) ^ 2) := by
  let s := k * Q.card / 8 - Q.card
  have hqr : Q.card ≤ k * Q.card / 8 := by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 8)).2
    have hkq : 16 * Q.card ≤ k * Q.card :=
      Nat.mul_le_mul_right Q.card hk
    omega
  have hbad :=
    card_simpleGraphBadCarrier_le_prebad_stratum Q hd hk hsmall
  have hprod :=
    card_stratum_mul_raw_switch_product_le
      (s := s) Q hd hsmall
  have hidx : Q.card + s = k * Q.card / 8 := by
    dsimp [s]
    exact Nat.add_sub_of_le hqr
  have hpre :
      Fintype.card (simpleGraphBadCarrier n d k Q) *
          (∏ i ∈ Finset.range s,
            (2 * (Q.card + i + 1) *
              (d * (n - 2 * Q.card) + 2 * (Q.card + i + 1) - 2 * d ^ 2))) ≤
        Fintype.card (simpleRegularGraphStratum n d Q (k * Q.card / 8)) *
          (∏ i ∈ Finset.range s,
            (2 * (Q.card + i + 1) *
              (d * (n - 2 * Q.card) + 2 * (Q.card + i + 1) - 2 * d ^ 2))) := by
    exact Nat.mul_le_mul_right _ hbad
  have hprod' :
      Fintype.card (simpleRegularGraphStratum n d Q (k * Q.card / 8)) *
          (∏ i ∈ Finset.range s,
            (2 * (Q.card + i + 1) *
              (d * (n - 2 * Q.card) + 2 * (Q.card + i + 1) - 2 * d ^ 2))) ≤
        Fintype.card (simpleRegularGraphStratum n d Q Q.card) *
          (∏ i ∈ Finset.range s,
            (Q.card * d - 2 * (Q.card + i)) ^ 2) := by
    simpa [hidx, mul_comm, mul_left_comm, mul_assoc] using hprod
  have hstratum_le :
      Fintype.card (simpleRegularGraphStratum n d Q Q.card) ≤
        Fintype.card (simpleRegularGraphCarrier n d) := by
    change Fintype.card {G : simpleRegularGraphCarrier n d //
      internalEdgeCount G.1 Q = Q.card} ≤
        Fintype.card (simpleRegularGraphCarrier n d)
    exact Fintype.card_subtype_le _
  have hlast :
      Fintype.card (simpleRegularGraphStratum n d Q Q.card) *
          (∏ i ∈ Finset.range s, (Q.card * d - 2 * (Q.card + i)) ^ 2) ≤
        Fintype.card (simpleRegularGraphCarrier n d) *
          (∏ i ∈ Finset.range s, (Q.card * d - 2 * (Q.card + i)) ^ 2) :=
    Nat.mul_le_mul_right _ hstratum_le
  calc
    Fintype.card (simpleGraphBadCarrier n d k Q) *
          (∏ i ∈ Finset.range s,
            (2 * (Q.card + i + 1) *
              (d * (n - 2 * Q.card) + 2 * (Q.card + i + 1) - 2 * d ^ 2))) ≤
        Fintype.card (simpleRegularGraphStratum n d Q (k * Q.card / 8)) *
          (∏ i ∈ Finset.range s,
            (2 * (Q.card + i + 1) *
              (d * (n - 2 * Q.card) + 2 * (Q.card + i + 1) - 2 * d ^ 2))) := hpre
    _ ≤ Fintype.card (simpleRegularGraphStratum n d Q Q.card) *
          (∏ i ∈ Finset.range s, (Q.card * d - 2 * (Q.card + i)) ^ 2) := hprod'
    _ ≤ Fintype.card (simpleRegularGraphCarrier n d) *
          (∏ i ∈ Finset.range s, (Q.card * d - 2 * (Q.card + i)) ^ 2) := hlast

end
end
end Games.FeigeKilian
