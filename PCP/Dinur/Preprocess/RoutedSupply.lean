import PCP.Dinur.Preprocess.Routed
import PCP.Dinur.Preprocess.ExpanderEdges
import PCP.Dinur.Transport
import Expanders.ZigZag.Dinur.Supply

/-!
# Routed `prep₁` with cloud graphs from an expander family

This file instantiates the routed degree-reduction step of `PCP.Dinur.Preprocess.Routed`
(Lemma 4.1 of I. Dinur, *The PCP theorem by gap amplification*) with an
`EdgeExpanderSupply`: a family of `d`-regular graphs on `Fin n`, one for each `n`, whose edge
expansion is at least a fixed `h > 0` for `n ≥ 2`. For each original vertex `v`, the family's
graph on `Fin (card (OutgoingDart G v))` is transported onto the cloud of outgoing darts
over `v`.

The transported clouds are `E.d`-regular and keep the edge-expansion bound, so routed `prep₁`
is `(E.d+1)`-regular, has `(E.d+1)|E|` edges, and, when `G` has at least one edge, satisfies
`UNSAT(prep₁ G) ≥ UNSAT(G) / ((E.d+1)(K+1))` for `K = edgeExpanderSupplyK E`, a natural
number with `2 ≤ E.h K` (`prep1ToFinOfSupply_soundness`, `prep1ToFinSoundnessFactor_eq`).
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

open scoped BigOperators

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

namespace RoutedPrep1

/-- Relabel every edge of a graph to the equality constraint, preserving
endpoints.  Edge expansion and regularity depend only on endpoints, so this is used to turn
a transported expander into a cloud of equality constraints. -/
def equalityRelabel {W : Type*} (H : ConstraintGraph W S) : ConstraintGraph W S where
  edges := H.edges.map (fun e =>
    ({ fst := e.fst, snd := e.snd, rel := eqRel S } : ConstraintEdge W S))

omit [Fintype V] [DecidableEq V] in
@[simp] theorem underlyingMultiset_equalityRelabel {W : Type*}
    (H : ConstraintGraph W S) :
    underlyingMultiset (equalityRelabel H) = underlyingMultiset H := by
  unfold equalityRelabel underlyingMultiset
  rw [Multiset.map_map]
  rfl

omit [Fintype V] [DecidableEq V] in
@[simp] theorem cutEdgeCount_equalityRelabel {W : Type*} [DecidableEq W]
    (H : ConstraintGraph W S) (X : Finset W) :
    (equalityRelabel H).cutEdgeCount X = H.cutEdgeCount X := by
  unfold cutEdgeCount
  rw [underlyingMultiset_equalityRelabel]

omit [Fintype V] [DecidableEq V] in
@[simp] theorem edgeExpansion_equalityRelabel {W : Type*} [Fintype W] [DecidableEq W]
    (H : ConstraintGraph W S) :
    (equalityRelabel H).edgeExpansion = H.edgeExpansion := by
  unfold edgeExpansion
  simp_rw [cutEdgeCount_equalityRelabel]

/-- The cloud edges obtained by transporting the expander-family graph on
`Fin (card cloud)` to the outgoing-dart cloud over each vertex. -/
noncomputable def cloudEdgesOfSupply (E : EdgeExpanderSupply S)
    (G : ConstraintGraph V S) : CloudEdges G :=
  fun v =>
    let e : Fin (Fintype.card (MultisetPowering.OutgoingDart G v)) ≃
        MultisetPowering.OutgoingDart G v :=
      (Fintype.equivFin (MultisetPowering.OutgoingDart G v)).symm
    (E.graph (Fintype.card (MultisetPowering.OutgoingDart G v))).edges.map
      (fun edge => (e edge.fst, e edge.snd))

omit [Fintype V] in
/-- The cloud graph built from `cloudEdgesOfSupply` is the transported expander-family
graph with all constraints relabelled to equality. -/
theorem cloudGraph_cloudEdgesOfSupply (E : EdgeExpanderSupply S)
    (G : ConstraintGraph V S) (v : V) :
    cloudGraph G (cloudEdgesOfSupply E G) v =
      equalityRelabel
        (Expanders.ZigZag.ConstraintGraph.mapVertices
          ((Fintype.equivFin (MultisetPowering.OutgoingDart G v)).symm)
          (E.graph (Fintype.card (MultisetPowering.OutgoingDart G v)))) := by
  unfold cloudGraph cloudEdgesOfSupply equalityRelabel
  unfold Expanders.ZigZag.ConstraintGraph.mapVertices Expanders.ZigZag.ConstraintGraph.mapEdge
  rw [Multiset.map_map, Multiset.map_map]
  rfl

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- The transported expander-family graphs give `E.d`-regular cloud edges. -/
theorem cloudEdgesOfSupply_isRegular (E : EdgeExpanderSupply S)
    (G : ConstraintGraph V S) :
    CloudEdges.IsRegular G (cloudEdgesOfSupply E G) E.d := by
  intro v a
  unfold cloudEdgesOfSupply
  set e : Fin (Fintype.card (MultisetPowering.OutgoingDart G v)) ≃
      MultisetPowering.OutgoingDart G v :=
    (Fintype.equivFin (MultisetPowering.OutgoingDart G v)).symm with he
  set H : ConstraintGraph (Fin (Fintype.card (MultisetPowering.OutgoingDart G v))) S :=
    E.graph (Fintype.card (MultisetPowering.OutgoingDart G v)) with hH
  have hfst :
      ((H.edges.map (fun edge => (e edge.fst, e edge.snd))).filter
          (fun p => p.1 = a)).card =
        (H.edges.filter (fun edge => edge.fst = e.symm a)).card := by
    rw [Multiset.filter_map, Multiset.card_map]
    congr 1
    exact Multiset.filter_congr (fun edge _ => e.eq_symm_apply.symm)
  have hsnd :
      ((H.edges.map (fun edge => (e edge.fst, e edge.snd))).filter
          (fun p => p.2 = a)).card =
        (H.edges.filter (fun edge => edge.snd = e.symm a)).card := by
    rw [Multiset.filter_map, Multiset.card_map]
    congr 1
    exact Multiset.filter_congr (fun edge _ => e.eq_symm_apply.symm)
  rw [hfst, hsnd]
  have hdeg : H.degreeOn (e.symm a) = E.d := by
    rw [hH]
    exact isRegular_of_isRegularWithLoops
      (E.regular (Fintype.card (MultisetPowering.OutgoingDart G v))) (e.symm a)
  unfold degreeOn at hdeg
  exact hdeg

/-- Routed `prep₁` with clouds from the expander family `E` is `(E.d + 1)`-regular. -/
theorem prep1_isRegular_ofSupply (E : EdgeExpanderSupply S)
    (G : ConstraintGraph V S) :
    (prep1 G (cloudEdgesOfSupply E G)).IsRegular (E.d + 1) :=
  prep1_isRegular G (cloudEdgesOfSupply E G) (cloudEdgesOfSupply_isRegular E G)

omit [Fintype V] in
/-- Each transported cloud graph has edge expansion at least `E.h` whenever the cloud has at
least two vertices. -/
theorem cloudEdgesOfSupply_expansion_ge (E : EdgeExpanderSupply S)
    (G : ConstraintGraph V S) (v : V)
    (hv : 2 ≤ Fintype.card (MultisetPowering.OutgoingDart G v)) :
    E.h ≤ (cloudGraph G (cloudEdgesOfSupply E G) v).edgeExpansion := by
  rw [cloudGraph_cloudEdgesOfSupply, edgeExpansion_equalityRelabel,
    Expanders.ZigZag.ConstraintGraph.edgeExpansion_mapVertices]
  exact E.expansion_ge (Fintype.card (MultisetPowering.OutgoingDart G v)) hv

/-- A positive real expansion constant admits a natural multiplier `K` with
`2 ≤ h*K`. -/
theorem exists_nat_two_le_mul_of_pos {h : ℝ} (hh : 0 < h) :
    ∃ K : ℕ, (2 : ℝ) ≤ h * (K : ℝ) := by
  rcases exists_nat_gt (2 / h) with ⟨K, hK⟩
  refine ⟨K, ?_⟩
  have hmul : h * (2 / h) < h * (K : ℝ) :=
    mul_lt_mul_of_pos_left hK hh
  have hcancel : h * (2 / h) = 2 := by
    field_simp [ne_of_gt hh]
  linarith

/-- A natural number `K` with `2 ≤ E.h * K`, chosen once for the expander family `E`; it is
the multiplier in the routed `prep₁` charging bound. -/
noncomputable def edgeExpanderSupplyK (E : EdgeExpanderSupply S) : ℕ :=
  Classical.choose (exists_nat_two_le_mul_of_pos E.h_pos)

omit [Fintype S] [DecidableEq S] in
/-- `edgeExpanderSupplyK E` satisfies `2 ≤ E.h * K`. -/
theorem edgeExpanderSupplyK_spec (E : EdgeExpanderSupply S) :
    (2 : ℝ) ≤ E.h * (edgeExpanderSupplyK E : ℝ) :=
  Classical.choose_spec (exists_nat_two_le_mul_of_pos E.h_pos)

/-- Soundness of routed `prep₁` with clouds from an expander family `E`, for any natural `K`
with `2 ≤ E.h * K`. Positive expansion is needed only for clouds with at least two darts,
which is what the family provides. -/
theorem prep1_soundness_of_edgeExpanderSupply [Nonempty S] (E : EdgeExpanderSupply S)
    (G : ConstraintGraph V S) (K : ℕ)
    (hK : (2 : ℝ) ≤ E.h * (K : ℝ)) :
    ((G.numEdges : ℝ) / ((prep1 G (cloudEdgesOfSupply E G)).numEdges : ℝ)) /
        ((K : ℝ) + 1) * G.UNSAT
      ≤ (prep1 G (cloudEdgesOfSupply E G)).UNSAT := by
  exact prep1_soundness_of_conditionalCloudExpansion G (cloudEdgesOfSupply E G) K E.h_pos hK
    (cloudEdgesOfSupply_expansion_ge E G)

/-- Soundness of routed `prep₁` with clouds from an expander family, with
`K = edgeExpanderSupplyK E`. -/
theorem prep1_soundness_of_edgeExpanderSupplyK [Nonempty S] (E : EdgeExpanderSupply S)
    (G : ConstraintGraph V S) :
    ((G.numEdges : ℝ) / ((prep1 G (cloudEdgesOfSupply E G)).numEdges : ℝ)) /
        ((edgeExpanderSupplyK E : ℝ) + 1) * G.UNSAT
      ≤ (prep1 G (cloudEdgesOfSupply E G)).UNSAT := by
  exact prep1_soundness_of_edgeExpanderSupply E G (edgeExpanderSupplyK E)
    (edgeExpanderSupplyK_spec E)

/-- Routed `prep₁` with clouds from an expander family, with its vertex type relabelled to
`Fin (card (CloudVertex G))`, so that results stated for graphs on `Fin n` apply to it. -/
noncomputable def prep1ToFinOfSupply (E : EdgeExpanderSupply S)
    (G : ConstraintGraph V S) :
    ConstraintGraph (Fin (Fintype.card (CloudVertex G))) S :=
  Expanders.ZigZag.ConstraintGraph.toFin (prep1 G (cloudEdgesOfSupply E G))

/-- Canonicalizing the routed `prep₁` output to `Fin` preserves size. -/
theorem prep1ToFinOfSupply_size (E : EdgeExpanderSupply S)
    (G : ConstraintGraph V S) :
    (prep1ToFinOfSupply E G).size = (prep1 G (cloudEdgesOfSupply E G)).size := by
  unfold prep1ToFinOfSupply
  exact size_toFin (prep1 G (cloudEdgesOfSupply E G))

/-- Canonicalizing the routed `prep₁` output to `Fin` preserves `UNSAT`. -/
theorem prep1ToFinOfSupply_UNSAT [Nonempty S] (E : EdgeExpanderSupply S)
    (G : ConstraintGraph V S) :
    (prep1ToFinOfSupply E G).UNSAT = (prep1 G (cloudEdgesOfSupply E G)).UNSAT := by
  unfold prep1ToFinOfSupply
  exact UNSAT_toFin (prep1 G (cloudEdgesOfSupply E G))

/-- The canonical `Fin`-typed routed `prep₁` output is regular. -/
theorem prep1ToFinOfSupply_isRegular (E : EdgeExpanderSupply S)
    (G : ConstraintGraph V S) :
    (prep1ToFinOfSupply E G).IsRegular (E.d + 1) := by
  unfold prep1ToFinOfSupply
  exact isRegular_toFin (prep1_isRegular_ofSupply E G)

/-- The soundness factor `(|E(G)| / |E(prep₁ G)|) / (K + 1)` of routed `prep₁` with clouds
from the expander family `E` and `K = edgeExpanderSupplyK E`. -/
noncomputable def prep1ToFinSoundnessFactor (E : EdgeExpanderSupply S)
    (G : ConstraintGraph V S) : ℝ :=
  ((G.numEdges : ℝ) / ((prep1 G (cloudEdgesOfSupply E G)).numEdges : ℝ)) /
    ((edgeExpanderSupplyK E : ℝ) + 1)

/-- If `G` has an edge, so does routed `prep₁` with clouds from an expander family: the
inter-cloud edges include one edge for every original edge. -/
theorem prep1OfSupply_numEdges_pos (E : EdgeExpanderSupply S)
    (G : ConstraintGraph V S) (hnumEdges : 0 < G.numEdges) :
    0 < (prep1 G (cloudEdgesOfSupply E G)).numEdges := by
  rw [prep1_numEdges]
  omega

/-- The edge count of routed `prep₁` with clouds from an expander family is
`(E.d+1)|E|`: there are `2|E|` cloud vertices and the graph is `(E.d+1)`-regular, so the
handshake lemma applies. -/
theorem prep1OfSupply_numEdges_eq (E : EdgeExpanderSupply S)
    (G : ConstraintGraph V S) :
    (prep1 G (cloudEdgesOfSupply E G)).numEdges = (E.d + 1) * G.numEdges := by
  let H := prep1 G (cloudEdgesOfSupply E G)
  have hsum : (∑ a : CloudVertex G, H.degreeOn a) = 2 * H.numEdges := H.sum_degreeOn
  have hreg : H.IsRegular (E.d + 1) := prep1_isRegular_ofSupply E G
  have hsum_reg :
      (∑ a : CloudVertex G, H.degreeOn a) = Fintype.card (CloudVertex G) * (E.d + 1) := by
    calc
      (∑ a : CloudVertex G, H.degreeOn a) = ∑ _a : CloudVertex G, (E.d + 1) := by
        apply Finset.sum_congr rfl
        intro a _
        exact hreg a
      _ = Fintype.card (CloudVertex G) * (E.d + 1) := by
        simp
  rw [hsum_reg, card_cloudVertex] at hsum
  have htwice : 2 * ((E.d + 1) * G.numEdges) = 2 * H.numEdges := by
    rw [← hsum]
    ring_nf
  exact (Nat.mul_left_cancel (by decide : 0 < 2) htwice).symm

/-- The size of `prep1ToFinOfSupply E G` is `(E.d+3)|E|`: one cloud vertex for each of the
`2|E|` directed incidences, plus `(E.d+1)|E|` edges. -/
theorem prep1ToFinOfSupply_size_eq (E : EdgeExpanderSupply S)
    (G : ConstraintGraph V S) :
    (prep1ToFinOfSupply E G).size = (E.d + 3) * G.numEdges := by
  rw [prep1ToFinOfSupply_size]
  unfold ConstraintGraph.size
  rw [card_cloudVertex]
  change 2 * G.numEdges + (prep1 G (cloudEdgesOfSupply E G)).numEdges =
    (E.d + 3) * G.numEdges
  rw [prep1OfSupply_numEdges_eq]
  ring

/-- `prep1ToFinOfSupply E G` has size at most `(E.d + 3) · G.size`. -/
theorem prep1ToFinOfSupply_size_le_source (E : EdgeExpanderSupply S)
    (G : ConstraintGraph V S) :
    ((prep1ToFinOfSupply E G).size : ℝ) ≤
      ((E.d + 3 : ℕ) : ℝ) * (G.size : ℝ) := by
  have hnum_le : G.numEdges ≤ G.size := by
    unfold ConstraintGraph.size ConstraintGraph.numEdges
    omega
  have hnat : (prep1ToFinOfSupply E G).size ≤ (E.d + 3) * G.size := by
    rw [prep1ToFinOfSupply_size_eq]
    exact Nat.mul_le_mul_left (E.d + 3) hnum_le
  exact_mod_cast hnat

/-- The explicit routed `prep₁` soundness factor is positive whenever the source
graph has at least one edge occurrence. -/
theorem prep1ToFinSoundnessFactor_pos (E : EdgeExpanderSupply S)
    (G : ConstraintGraph V S) (hnumEdges : 0 < G.numEdges) :
    0 < prep1ToFinSoundnessFactor E G := by
  unfold prep1ToFinSoundnessFactor
  apply div_pos
  · apply div_pos
    · exact_mod_cast hnumEdges
    · exact_mod_cast prep1OfSupply_numEdges_pos E G hnumEdges
  · positivity

/-- Closed form of the routed `prep₁` soundness factor for graphs with at least one edge:
it equals `1 / ((E.d + 1) (K + 1))`, a constant depending only on the expander family. -/
theorem prep1ToFinSoundnessFactor_eq (E : EdgeExpanderSupply S)
    (G : ConstraintGraph V S) (hnumEdges : 0 < G.numEdges) :
    prep1ToFinSoundnessFactor E G =
      1 / (((E.d + 1 : ℕ) : ℝ) * ((edgeExpanderSupplyK E : ℝ) + 1)) := by
  unfold prep1ToFinSoundnessFactor
  rw [prep1OfSupply_numEdges_eq]
  have hG : (G.numEdges : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hnumEdges)
  have hd : (((E.d + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hK : (edgeExpanderSupplyK E : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hG, hd, hK, Nat.cast_mul, Nat.cast_add]
  have hnat : G.numEdges * (E.d + 1) = (E.d + 1) * G.numEdges := by
    ring
  exact_mod_cast hnat

/-- Soundness of routed `prep₁` on the vertex type `Fin (card (CloudVertex G))`:
`prep1ToFinSoundnessFactor E G * UNSAT(G) ≤ UNSAT(prep₁ G)`. -/
theorem prep1ToFinOfSupply_soundness [Nonempty S] (E : EdgeExpanderSupply S)
    (G : ConstraintGraph V S) :
    prep1ToFinSoundnessFactor E G * G.UNSAT
      ≤ (prep1ToFinOfSupply E G).UNSAT := by
  unfold prep1ToFinSoundnessFactor
  rw [prep1ToFinOfSupply_UNSAT]
  exact prep1_soundness_of_edgeExpanderSupplyK E G

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- If the source graph has at least one edge occurrence, then the full routed
cloud-vertex type has at least two vertices, since each edge gives two darts. -/
theorem two_le_card_cloudVertex_of_numEdges_pos (G : ConstraintGraph V S)
    (hnumEdges : 0 < G.numEdges) :
    2 ≤ Fintype.card (CloudVertex G) := by
  rw [card_cloudVertex]
  omega

end RoutedPrep1

end ConstraintGraph
end
end PCP.Dinur
