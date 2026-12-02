import Grassmann.Affine.Graph.Expansion

/-!
# A crude conductance bound for connected finite graphs

In a finite graph in which every nonempty proper vertex set `S` has an edge leaving it (which
holds when the graph is connected), the edge boundary of `S` has at least one edge. Normalizing
by `d * |S|` for any `d > 0` (for a `d`-regular graph, the volume of `S`) gives the explicit
lower bound `1 / (d * |V|)` on the conductance of every cut
(`FiniteGraph.conductance_lower_bound_of_crossing`); normalizing by the volume gives
`1 / (Δ * |V|)` when all degrees are at most `Δ`. The file also has the variants for
connected graphs, for graphs containing a connected spanning subgraph, and for cuts with
`|S| ≤ |V| / 2`.
-/

namespace Grassmann.Affine

open scoped BigOperators

noncomputable section

namespace FiniteGraph

variable {V : Type*}

/-! ## Walk connectedness and crossing cuts -/

/-- Directed walks for a relation-valued finite graph. -/
inductive Walk (adj : V → V → Prop) : V → V → Prop
  | nil (x : V) : Walk adj x x
  | cons {x y z : V} : adj x y → Walk adj y z → Walk adj x z

namespace Walk

/-- A walk remains a walk after enlarging the edge relation. -/
theorem mono {adj₁ adj₂ : V → V → Prop}
    (hsub : ∀ x y : V, adj₁ x y → adj₂ x y)
    {x y : V} (w : Walk adj₁ x y) :
    Walk adj₂ x y := by
  induction w with
  | nil x =>
      exact Walk.nil x
  | cons hxy wy ih =>
      exact Walk.cons (hsub _ _ hxy) ih

/-- A walk from a set to its complement contains a crossing edge. -/
theorem exists_crossing_of_mem_not_mem [DecidableEq V]
    {adj : V → V → Prop} {S : Finset V} {x y : V}
    (w : Walk adj x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ u ∈ S, ∃ v : V, v ∉ S ∧ adj u v := by
  induction w with
  | nil x =>
      exact False.elim (hy hx)
  | cons huv vw ih =>
      rename_i u v z
      by_cases hvS : v ∈ S
      · exact ih hvS hy
      · exact ⟨u, hx, v, hvS, huv⟩

end Walk

/-- Relation-connectedness is preserved when the edge relation is enlarged. -/
theorem walk_connected_mono {adj₁ adj₂ : V → V → Prop}
    (hsub : ∀ x y : V, adj₁ x y → adj₂ x y)
    (hconnected : ∀ x y : V, Walk adj₁ x y) :
    ∀ x y : V, Walk adj₂ x y := by
  intro x y
  exact (hconnected x y).mono hsub

/-- Relation-connectedness implies every nonempty proper cut has a crossing edge. -/
theorem crossing_of_walk_connected
    [Fintype V] [DecidableEq V] [Nonempty V]
    (adj : V → V → Prop)
    (hconnected : ∀ x y : V, Walk adj x y) :
    ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      ∃ x ∈ S, ∃ y : V, y ∉ S ∧ adj x y := by
  classical
  intro S hS_nonempty hS_proper
  rcases hS_nonempty with ⟨x, hxS⟩
  have hcompl : ∃ y : V, y ∉ S := by
    by_contra hnone
    apply hS_proper
    ext y
    constructor
    · intro hy
      simp
    · intro _hy
      by_contra hyS
      exact hnone ⟨y, hyS⟩
  rcases hcompl with ⟨y, hyS⟩
  exact (hconnected x y).exists_crossing_of_mem_not_mem hxS hyS

/-- Out-degree in a finite directed graph relation. -/
def degreeCount [Fintype V] (adj : V → V → Prop)
    [DecidableRel adj] (x : V) : ℕ :=
  (Finset.univ.filter fun y : V => adj x y).card

/-- Directed volume of a finite set. -/
def volumeCount [Fintype V] [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] (S : Finset V) : ℕ :=
  ∑ x ∈ S, degreeCount adj x

/-- Number of directed edges crossing from a finite set to its complement. -/
def boundaryEdgeCount [Fintype V] [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] (S : Finset V) : ℕ :=
  ∑ x ∈ S, (Finset.univ.filter fun y : V => y ∉ S ∧ adj x y).card

/-- A single outgoing edge makes the corresponding degree positive. -/
theorem degreeCount_pos_of_edge
    [Fintype V] (adj : V → V → Prop) [DecidableRel adj]
    {x y : V} (hxy : adj x y) :
    0 < degreeCount adj x := by
  classical
  unfold degreeCount
  exact Finset.card_pos.mpr ⟨y, by simp [hxy]⟩

/-- A set containing a vertex of positive degree has positive directed volume. -/
theorem volumeCount_pos_of_mem_degree_pos
    [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    {S : Finset V} {x : V} (hx : x ∈ S) (hdeg : 0 < degreeCount adj x) :
    0 < volumeCount adj S := by
  classical
  have hle : degreeCount adj x ≤ volumeCount adj S := by
    exact Finset.single_le_sum (fun z _hz => Nat.zero_le _) hx
  exact lt_of_lt_of_le hdeg hle

/-- A uniform degree cap bounds the volume of any finite set. -/
theorem volumeCount_le_card_mul_degreeCap
    [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    {Δ : ℕ} (hdegree_le : ∀ x : V, degreeCount adj x ≤ Δ)
    (S : Finset V) :
    volumeCount adj S ≤ S.card * Δ := by
  classical
  unfold volumeCount
  calc
    (∑ x ∈ S, degreeCount adj x) ≤ ∑ _x ∈ S, Δ := by
      exact Finset.sum_le_sum fun x _hx => hdegree_le x
    _ = S.card * Δ := by
      simp [Finset.sum_const]

/-- A single crossing edge makes the directed boundary count positive. -/
theorem boundaryEdgeCount_pos_of_crossing
    [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    {S : Finset V} {x y : V}
    (hx : x ∈ S) (hy : y ∉ S) (hxy : adj x y) :
    0 < boundaryEdgeCount adj S := by
  classical
  let T : Finset V := Finset.univ.filter fun z : V => z ∉ S ∧ adj x z
  have hyT : y ∈ T := by
    simp [T, hy, hxy]
  have hinner_pos : 0 < T.card :=
    Finset.card_pos.mpr ⟨y, hyT⟩
  have hinner_le :
      T.card ≤ boundaryEdgeCount adj S := by
    simpa [boundaryEdgeCount, T] using
      (Finset.single_le_sum
        (s := S)
        (f := fun z : V =>
          (Finset.univ.filter fun y : V => y ∉ S ∧ adj z y).card)
        (fun z _hz => Nat.zero_le _) hx)
  exact lt_of_lt_of_le hinner_pos hinner_le

/--
If every nonempty proper vertex set has an outgoing edge, then for every `d > 0` and every
nonempty proper `S`, `1 / (d * |V|) ≤ |∂S| / (d * |S|)`, where `|∂S|` is the number of edges
leaving `S`. No regularity is assumed; for a `d`-regular graph the right side is the conductance
of `S`.
-/
theorem conductance_lower_bound_of_crossing
    [Fintype V] [DecidableEq V] [Nonempty V]
    (adj : V → V → Prop) [DecidableRel adj] {d : ℕ}
    (hd : 0 < d)
    (hcrossing :
      ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
        ∃ x ∈ S, ∃ y : V, y ∉ S ∧ adj x y)
    {S : Finset V} (hS_nonempty : S.Nonempty) (hS_proper : S ≠ Finset.univ) :
    1 / ((d : ℝ) * (Fintype.card V : ℝ)) ≤
      (boundaryEdgeCount adj S : ℝ) / ((d : ℝ) * (S.card : ℝ)) := by
  classical
  rcases hcrossing S hS_nonempty hS_proper with ⟨x, hxS, y, hyS, hxy⟩
  have hboundary_pos :
      0 < boundaryEdgeCount adj S :=
    boundaryEdgeCount_pos_of_crossing adj hxS hyS hxy
  have hboundary_one :
      (1 : ℝ) ≤ (boundaryEdgeCount adj S : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hboundary_pos
  have hS_pos_nat : 0 < S.card :=
    Finset.card_pos.mpr hS_nonempty
  have hS_pos : 0 < (S.card : ℝ) := by
    exact_mod_cast hS_pos_nat
  have hV_pos : 0 < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hd_pos : 0 < (d : ℝ) := by
    exact_mod_cast hd
  have hS_leV : (S.card : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Finset.card_le_univ S
  have hden_left : 0 < (d : ℝ) * (Fintype.card V : ℝ) :=
    mul_pos hd_pos hV_pos
  have hden_right : 0 < (d : ℝ) * (S.card : ℝ) :=
    mul_pos hd_pos hS_pos
  rw [div_le_div_iff₀ hden_left hden_right]
  nlinarith

/--
The bound of `conductance_lower_bound_of_crossing` for nonempty `S` with `|S| ≤ |V| / 2`, the
usual domain of conductance.
-/
theorem conductance_lower_bound_of_crossing_half_cut
    [Fintype V] [DecidableEq V] [Nonempty V]
    (adj : V → V → Prop) [DecidableRel adj] {d : ℕ}
    (hd : 0 < d)
    (hcrossing :
      ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
        ∃ x ∈ S, ∃ y : V, y ∉ S ∧ adj x y)
    {S : Finset V} (hS_nonempty : S.Nonempty)
    (hS_half : (S.card : ℝ) ≤ (Fintype.card V : ℝ) / 2) :
    1 / ((d : ℝ) * (Fintype.card V : ℝ)) ≤
      (boundaryEdgeCount adj S : ℝ) / ((d : ℝ) * (S.card : ℝ)) := by
  classical
  have hS_proper : S ≠ Finset.univ := by
    intro hS
    have hV_pos : 0 < (Fintype.card V : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hle : (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
      simpa [hS] using hS_half
    nlinarith
  exact conductance_lower_bound_of_crossing adj hd hcrossing hS_nonempty hS_proper

/--
If every nonempty proper vertex set has an outgoing edge and every vertex has out-degree at most
`Δ`, then `1 / (Δ * |V|) ≤ |∂S| / vol(S)` for every nonempty proper `S`.
-/
theorem volume_conductance_lower_bound_of_crossing
    [Fintype V] [DecidableEq V] [Nonempty V]
    (adj : V → V → Prop) [DecidableRel adj] {Δ : ℕ}
    (hΔ : 0 < Δ) (hdegree_le : ∀ x : V, degreeCount adj x ≤ Δ)
    (hcrossing :
      ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
        ∃ x ∈ S, ∃ y : V, y ∉ S ∧ adj x y)
    {S : Finset V} (hS_nonempty : S.Nonempty) (hS_proper : S ≠ Finset.univ) :
    1 / ((Δ : ℝ) * (Fintype.card V : ℝ)) ≤
      (boundaryEdgeCount adj S : ℝ) / (volumeCount adj S : ℝ) := by
  classical
  rcases hcrossing S hS_nonempty hS_proper with ⟨x, hxS, y, hyS, hxy⟩
  have hboundary_pos :
      0 < boundaryEdgeCount adj S :=
    boundaryEdgeCount_pos_of_crossing adj hxS hyS hxy
  have hboundary_one :
      (1 : ℝ) ≤ (boundaryEdgeCount adj S : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hboundary_pos
  have hdegree_pos : 0 < degreeCount adj x :=
    degreeCount_pos_of_edge adj hxy
  have hvolume_pos_nat : 0 < volumeCount adj S :=
    volumeCount_pos_of_mem_degree_pos adj hxS hdegree_pos
  have hvolume_pos : 0 < (volumeCount adj S : ℝ) := by
    exact_mod_cast hvolume_pos_nat
  have hvolume_le_nat :
      volumeCount adj S ≤ S.card * Δ :=
    volumeCount_le_card_mul_degreeCap adj hdegree_le S
  have hvolume_le : (volumeCount adj S : ℝ) ≤ (S.card : ℝ) * (Δ : ℝ) := by
    exact_mod_cast hvolume_le_nat
  have hS_leV : (S.card : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Finset.card_le_univ S
  have hV_pos : 0 < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hΔ_pos : 0 < (Δ : ℝ) := by
    exact_mod_cast hΔ
  have hden_left : 0 < (Δ : ℝ) * (Fintype.card V : ℝ) :=
    mul_pos hΔ_pos hV_pos
  rw [div_le_div_iff₀ hden_left hvolume_pos]
  nlinarith

/-- Connected version of the maximum-degree conductance bound. -/
theorem volume_conductance_lower_bound_of_connected
    [Fintype V] [DecidableEq V] [Nonempty V]
    (adj : V → V → Prop) [DecidableRel adj] {Δ : ℕ}
    (hΔ : 0 < Δ) (hdegree_le : ∀ x : V, degreeCount adj x ≤ Δ)
    (hconnected : ∀ x y : V, Walk adj x y)
    {S : Finset V} (hS_nonempty : S.Nonempty) (hS_proper : S ≠ Finset.univ) :
    1 / ((Δ : ℝ) * (Fintype.card V : ℝ)) ≤
      (boundaryEdgeCount adj S : ℝ) / (volumeCount adj S : ℝ) := by
  exact volume_conductance_lower_bound_of_crossing adj hΔ hdegree_le
    (crossing_of_walk_connected adj hconnected) hS_nonempty hS_proper

/--
For a connected graph (walks between all pairs of vertices) and any `d > 0`, every nonempty
proper `S` satisfies `1 / (d * |V|) ≤ |∂S| / (d * |S|)`.
-/
theorem conductance_lower_bound_of_connected
    [Fintype V] [DecidableEq V] [Nonempty V]
    (adj : V → V → Prop) [DecidableRel adj] {d : ℕ}
    (hd : 0 < d) (hconnected : ∀ x y : V, Walk adj x y)
    {S : Finset V} (hS_nonempty : S.Nonempty) (hS_proper : S ≠ Finset.univ) :
    1 / ((d : ℝ) * (Fintype.card V : ℝ)) ≤
      (boundaryEdgeCount adj S : ℝ) / ((d : ℝ) * (S.card : ℝ)) := by
  exact conductance_lower_bound_of_crossing adj hd
    (crossing_of_walk_connected adj hconnected) hS_nonempty hS_proper

/-- Half-cut version of `conductance_lower_bound_of_connected`. -/
theorem conductance_lower_bound_of_connected_half_cut
    [Fintype V] [DecidableEq V] [Nonempty V]
    (adj : V → V → Prop) [DecidableRel adj] {d : ℕ}
    (hd : 0 < d) (hconnected : ∀ x y : V, Walk adj x y)
    {S : Finset V} (hS_nonempty : S.Nonempty)
    (hS_half : (S.card : ℝ) ≤ (Fintype.card V : ℝ) / 2) :
    1 / ((d : ℝ) * (Fintype.card V : ℝ)) ≤
      (boundaryEdgeCount adj S : ℝ) / ((d : ℝ) * (S.card : ℝ)) := by
  exact conductance_lower_bound_of_crossing_half_cut adj hd
    (crossing_of_walk_connected adj hconnected) hS_nonempty hS_half

/--
If `adj₂` contains a connected spanning subgraph `adj₁`, then for every `d > 0` and every
nonempty proper `S`, `1 / (d * |V|) ≤ |∂S| / (d * |S|)` for the edges of `adj₂`.
-/
theorem conductance_lower_bound_of_connected_subgraph
    [Fintype V] [DecidableEq V] [Nonempty V]
    (adj₁ adj₂ : V → V → Prop) [DecidableRel adj₂] {d : ℕ}
    (hd : 0 < d) (hsub : ∀ x y : V, adj₁ x y → adj₂ x y)
    (hconnected : ∀ x y : V, Walk adj₁ x y)
    {S : Finset V} (hS_nonempty : S.Nonempty) (hS_proper : S ≠ Finset.univ) :
    1 / ((d : ℝ) * (Fintype.card V : ℝ)) ≤
      (boundaryEdgeCount adj₂ S : ℝ) / ((d : ℝ) * (S.card : ℝ)) := by
  exact conductance_lower_bound_of_connected adj₂ hd
    (walk_connected_mono hsub hconnected) hS_nonempty hS_proper

/-- Half-cut version of the connected spanning subgraph conductance bound. -/
theorem conductance_lower_bound_of_connected_subgraph_half_cut
    [Fintype V] [DecidableEq V] [Nonempty V]
    (adj₁ adj₂ : V → V → Prop) [DecidableRel adj₂] {d : ℕ}
    (hd : 0 < d) (hsub : ∀ x y : V, adj₁ x y → adj₂ x y)
    (hconnected : ∀ x y : V, Walk adj₁ x y)
    {S : Finset V} (hS_nonempty : S.Nonempty)
    (hS_half : (S.card : ℝ) ≤ (Fintype.card V : ℝ) / 2) :
    1 / ((d : ℝ) * (Fintype.card V : ℝ)) ≤
      (boundaryEdgeCount adj₂ S : ℝ) / ((d : ℝ) * (S.card : ℝ)) := by
  exact conductance_lower_bound_of_connected_half_cut adj₂ hd
    (walk_connected_mono hsub hconnected) hS_nonempty hS_half

end FiniteGraph

end

end Grassmann.Affine
