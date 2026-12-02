import Games.FeigeKilian.Explicit.MGG
import Games.FeigeKilian.RandomRegular.UnionBound

/-!
# Feige--Kilian: the MGG lift on a canonical vertex type

The Margulis--Gabber--Galil (MGG) lift of `Games.FeigeKilian.Explicit.MGG` is defined on its
algebraic vertex type `MGGLift.LVtx m`.  This file transports it along a vertex equivalence to the
canonical type `Fin (5 * m ^ 2)` used for the configuration-model family of regular graphs,
together with its 8-regularity and small-set expansion (`mgg_canonical_expanding_graph`).  The
transport moves the graph by the equivalence, moves the induced edge count along the induced graph
isomorphism, and then applies the MGG expansion theorem.

As a consequence the set of 8-regular simple graphs on `Fin (5 * m ^ 2)` is nonempty, which turns
a vanishing ratio of bad graphs into the existence of an expanding graph along the subsequence
`n = 5 r ^ 2`.
-/

namespace Games.FeigeKilian
section

open scoped BigOperators
open scoped Topology
open Classical
open Filter
open PCP.DinurReingold

noncomputable section

/-- The degree of a vertex does not depend on the `DecidableRel` instance used to build its
neighbor finset. -/
theorem simpleGraphDegree_decidableRel_congr
    {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableEq V]
    (v : V) {di dj : DecidableRel H.Adj} :
    @SimpleGraph.degree V H v
        (@Subtype.fintype V (fun x => x ∈ H.neighborSet v)
          (@SimpleGraph.neighborSet.memDecidable V H v di) inferInstance) =
      @SimpleGraph.degree V H v
        (@Subtype.fintype V (fun x => x ∈ H.neighborSet v)
          (@SimpleGraph.neighborSet.memDecidable V H v dj) inferInstance) := by
  let fi : Fintype (H.neighborSet v) :=
    @Subtype.fintype V (fun x => x ∈ H.neighborSet v)
      (@SimpleGraph.neighborSet.memDecidable V H v di)
      inferInstance
  let fj : Fintype (H.neighborSet v) :=
    @Subtype.fintype V (fun x => x ∈ H.neighborSet v)
      (@SimpleGraph.neighborSet.memDecidable V H v dj)
      inferInstance
  have hneighbor :
      @SimpleGraph.neighborFinset V H v fi =
        @SimpleGraph.neighborFinset V H v fj := by
    ext u
    rw [@SimpleGraph.mem_neighborFinset V H v fi u,
      @SimpleGraph.mem_neighborFinset V H v fj u]
  change (@SimpleGraph.neighborFinset V H v fi).card =
    (@SimpleGraph.neighborFinset V H v fj).card
  exact congrArg Finset.card hneighbor

/-- `edgeExpansionAtLeast` does not depend on the `DecidableRel` instance for adjacency. -/
theorem edgeExpansionAtLeast_decidableRel_congr
    {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableEq V] (d k : ℕ) (Q : Finset V)
    {di dj : DecidableRel H.Adj} :
    @edgeExpansionAtLeast V H inferInstance di inferInstance d k Q ↔
      @edgeExpansionAtLeast V H inferInstance dj inferInstance d k Q := by
  let fi : ∀ v : V, Fintype (H.neighborSet v) := fun v =>
    @Subtype.fintype V (fun x => x ∈ H.neighborSet v)
      (@SimpleGraph.neighborSet.memDecidable V H v di)
      inferInstance
  let fj : ∀ v : V, Fintype (H.neighborSet v) := fun v =>
    @Subtype.fintype V (fun x => x ∈ H.neighborSet v)
      (@SimpleGraph.neighborSet.memDecidable V H v dj)
      inferInstance
  have hneighbor (v : V) :
      @SimpleGraph.neighborFinset V H v (fi v) =
        @SimpleGraph.neighborFinset V H v (fj v) := by
    ext u
    rw [@SimpleGraph.mem_neighborFinset V H v (fi v) u,
      @SimpleGraph.mem_neighborFinset V H v (fj v) u]
  have hsum :
      (∑ v ∈ Q, ((@SimpleGraph.neighborFinset V H v (fi v)).filter
        (fun u => u ∉ Q)).card) =
      ∑ v ∈ Q, ((@SimpleGraph.neighborFinset V H v (fj v)).filter
        (fun u => u ∉ Q)).card := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [hneighbor v]
  change
    (4 * d * Q.card ≤ 4 *
        (∑ v ∈ Q, ((@SimpleGraph.neighborFinset V H v (fi v)).filter
          (fun u => u ∉ Q)).card) + k * Q.card) ↔
      4 * d * Q.card ≤ 4 *
        (∑ v ∈ Q, ((@SimpleGraph.neighborFinset V H v (fj v)).filter
          (fun u => u ∉ Q)).card) + k * Q.card
  rw [hsum]

/-- The number of edges spanned by `Q` in the image of `G` under a vertex equivalence `e` equals the
number spanned by `e.symm '' Q` in `G`. -/
theorem internalEdgeCount_map_equiv
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (e : V ≃ W) (Q : Finset W) :
    internalEdgeCount (G.map e) Q =
      internalEdgeCount G (Q.map e.symm.toEmbedding) := by
  classical
  unfold internalEdgeCount
  let P := Q.map e.symm.toEmbedding
  let φ : G ≃g G.map e := SimpleGraph.Iso.map e G
  have φPQ : Set.BijOn φ (↑P : Set V) (↑Q : Set W) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      change e x ∈ Q
      rcases Finset.mem_map.1 hx with ⟨y, hy, hye⟩
      rw [← hye] at *
      simpa using hy
    · intro x hx y hy hxy
      exact e.injective hxy
    · intro y hy
      refine ⟨e.symm y, ?_, ?_⟩
      · apply Finset.mem_map.2
        exact ⟨y, hy, rfl⟩
      · change e (e.symm y) = y
        exact e.apply_symm_apply y
  let i := φ.induce φPQ
  have hi := SimpleGraph.Iso.card_edgeFinset_eq i
  change (SimpleGraph.comap Subtype.val (G.map e)).edgeFinset.card =
    (SimpleGraph.comap Subtype.val G).edgeFinset.card
  exact hi.symm

/-- The image of a `d`-regular graph under a vertex equivalence is `d`-regular. -/
theorem isRegularOfDegree_map_equiv
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} (e : V ≃ W) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) :
    (G.map e).IsRegularOfDegree d := by
  intro w
  obtain ⟨v, rfl⟩ := e.surjective w
  rw [← hreg.degree_eq v]
  exact (SimpleGraph.Iso.map e G).degree_eq v

/-- Expansion of all vertex sets of size at most `|V| / 8` transfers along a vertex equivalence. -/
theorem edgeExpansionAtLeast_map_equiv
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} (e : V ≃ W) {d k : ℕ}
    (hreg : G.IsRegularOfDegree d)
    (hexpand : ∀ Q : Finset V, Q.card ≤ Fintype.card V / 8 →
      edgeExpansionAtLeast G d k Q) :
    ∀ Q : Finset W, Q.card ≤ Fintype.card W / 8 →
      edgeExpansionAtLeast (G.map e) d k Q := by
  classical
  have hreg' := isRegularOfDegree_map_equiv e hreg
  intro Q hQ
  let P := Q.map e.symm.toEmbedding
  have hPcard : P.card = Q.card := Finset.card_map _
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e
  have hPbound : P.card ≤ Fintype.card V / 8 := by
    rw [hPcard, hcard]
    exact hQ
  have hsource := hexpand P hPbound
  have hsource' :
      8 * internalEdgeCount G P ≤ k * P.card := by
    exact (edgeExpansionAtLeast_iff_internalEdgeCount_le G d k P hreg).1 hsource
  apply (edgeExpansionAtLeast_iff_internalEdgeCount_le (G.map e) d k Q hreg').2
  rw [internalEdgeCount_map_equiv G e Q]
  simpa [P] using hsource'

/-- For `m ≥ 2` there is an 8-regular graph on `Fin (5 * m ^ 2)` (the MGG lift) in which every
vertex set of size at most `5 m^2 / 8` satisfies `edgeExpansionAtLeast` with degree `8` and slack
`29`. -/
theorem mgg_canonical_expanding_graph
    (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    ∃ H : SimpleGraph (Fin (5 * m ^ 2)),
      H.IsRegularOfDegree 8 ∧
        ∀ Q : Finset (Fin (5 * m ^ 2)), Q.card ≤ (5 * m ^ 2) / 8 →
          edgeExpansionAtLeast H 8 29 Q := by
  let G := regularGraphToSimpleGraph (MGGLift.liftGraph (m := m))
  let : DecidableRel G.Adj := Classical.decRel _
  have hreg : G.IsRegularOfDegree 8 := by
    apply regularGraphToSimpleGraph_isRegularOfDegree_of_no_parallel
    intro e f h
    simpa only [MGGLift.liftGraph_fst, MGGLift.liftGraph_snd] using
      MGGLift.liftGraph_no_parallel hm e f h
  have hexpand : ∀ Q : Finset (MGGLift.LVtx m),
      Q.card ≤ Fintype.card (MGGLift.LVtx m) / 8 →
        edgeExpansionAtLeast G 8 29 Q := by
    intro Q hQ
    exact mgg_edge_expansion_at_least_29_of_div m hm Q hQ
  let hcard : Fintype.card (MGGLift.LVtx m) = 5 * m ^ 2 := by
    rw [MGGLift.card_LVtx]
  let eV : MGGLift.LVtx m ≃ Fin (5 * m ^ 2) :=
    Fintype.equivFinOfCardEq hcard
  have hmap := edgeExpansionAtLeast_map_equiv eV hreg hexpand
  refine ⟨G.map eV, ?_, ?_⟩
  · intro w
    obtain ⟨v, rfl⟩ := eV.surjective w
    rw [← hreg.degree_eq v]
    exact (simpleGraphDegree_decidableRel_congr (H := G.map eV) (v := eV v)).symm.trans
      ((SimpleGraph.Iso.map eV G).degree_eq v)
  · intro Q hQ
    apply (edgeExpansionAtLeast_decidableRel_congr
      (H := G.map eV) 8 29 Q).1
    apply hmap Q
    simpa [hcard] using hQ

/-- For `m ≥ 2` there is at least one 8-regular simple graph on `Fin (5 * m ^ 2)`; the MGG lift is
one. -/
theorem simpleRegularGraphFinset_card_pos_of_mgg
    (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    0 < (simpleRegularGraphFinset (5 * m ^ 2) 8).card := by
  obtain ⟨H, hreg, _hexpand⟩ := mgg_canonical_expanding_graph m hm
  have hmem : H ∈ simpleRegularGraphFinset (5 * m ^ 2) 8 := by
    unfold simpleRegularGraphFinset
    refine Finset.mem_image.2 ⟨⟨H, hreg⟩, Finset.mem_univ _, rfl⟩
  exact Finset.card_pos.mpr ⟨H, hmem⟩

/-- Along the vertex counts `5 r ^ 2`: if eventually `16 ≤ K r` and `8 B r ≤ 5 r ^ 2`, and the ratio
of the bound on bad graphs (`simpleGraphBadUniformBound`, summed over the at most `B r`-element
sets) to the number of 8-regular graphs tends to `0`, then eventually there is an 8-regular graph
on `Fin (5 * r ^ 2)` in which every set of at most `B r` vertices satisfies `edgeExpansionAtLeast`
with slack `K r`.  The ratio hypothesis is the random-regular counting input of Section 5.1; the
MGG lift supplies only the nonemptiness that turns the vanishing ratio into a strict comparison of
cardinalities. -/
theorem eventually_exists_expanding_simple_regular_graph_of_uniform_bound_ratio_tendsto_zero_on_mgg_subsequence
    (K B : ℕ → ℕ)
    (hK : ∀ᶠ r : ℕ in atTop, 16 ≤ K r)
    (hsmall : ∀ᶠ r : ℕ in atTop, 8 * B r ≤ 5 * r ^ 2)
    (hratio :
      Tendsto
        (fun r : ℕ =>
          (((∑ j ∈ Finset.range (B r + 1), Nat.choose (5 * r ^ 2) j) *
              simpleGraphBadUniformBound (5 * r ^ 2) 8 (K r) (B r) : ℕ) : ℝ) /
            ((simpleRegularGraphFinset (5 * r ^ 2) 8).card : ℝ))
        atTop (𝓝 0)) :
    ∀ᶠ r : ℕ in atTop,
      ∃ H : SimpleGraph (Fin (5 * r ^ 2)),
        H.IsRegularOfDegree 8 ∧
          ∀ Q : Finset (Fin (5 * r ^ 2)), Q.card ≤ B r →
            edgeExpansionAtLeast H 8 (K r) Q := by
  have hpositive : ∀ᶠ r : ℕ in atTop,
      0 < (simpleRegularGraphFinset (5 * r ^ 2) 8).card := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with r hr
    let : NeZero r := ⟨by omega⟩
    exact simpleRegularGraphFinset_card_pos_of_mgg r hr
  have hupper : ∀ᶠ r : ℕ in atTop,
      (((∑ j ∈ Finset.range (B r + 1), Nat.choose (5 * r ^ 2) j) *
          simpleGraphBadUniformBound (5 * r ^ 2) 8 (K r) (B r) : ℕ) : ℝ) /
        ((simpleRegularGraphFinset (5 * r ^ 2) 8).card : ℝ) < 1 := by
    filter_upwards [hratio.eventually
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr
    simpa using hr
  filter_upwards [hK, hsmall, hpositive, hupper] with
    r hKr hsmallr hposr hupperr
  have hden : (0 : ℝ) < ((simpleRegularGraphFinset (5 * r ^ 2) 8).card : ℝ) := by
    exact_mod_cast hposr
  have hcountreal :
      (((∑ j ∈ Finset.range (B r + 1), Nat.choose (5 * r ^ 2) j) *
          simpleGraphBadUniformBound (5 * r ^ 2) 8 (K r) (B r) : ℕ) : ℝ) <
        ((simpleRegularGraphFinset (5 * r ^ 2) 8).card : ℝ) := by
    have hcountreal' := (div_lt_iff₀ hden).mp hupperr
    simpa only [one_mul] using hcountreal'
  have hcount :
      (∑ j ∈ Finset.range (B r + 1), Nat.choose (5 * r ^ 2) j) *
          simpleGraphBadUniformBound (5 * r ^ 2) 8 (K r) (B r) <
        (simpleRegularGraphFinset (5 * r ^ 2) 8).card := by
    exact_mod_cast hcountreal
  exact exists_expanding_simple_regular_graph_of_configuration_uniform_bound
    ⟨20 * r ^ 2, by ring⟩ (by norm_num) hKr hsmallr hcount

end
end
end Games.FeigeKilian
