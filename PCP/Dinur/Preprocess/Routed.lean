import PCP.Dinur.Preprocess.Expander
import PCP.Dinur.Powering.Multiset
import PCP.Dinur.Cheeger.Converse
import Mathlib.Tactic.Ring

/-!
# Routed degree-reduction preprocessing

The `prep₁` cloud construction of Lemma 4.1 of I. Dinur, *The PCP theorem by gap
amplification*, with each inter-cloud edge attached to the two endpoint occurrences of the
original edge it replaces.

The `prep1` of `PCP.Dinur.Preprocess.Expander` attaches every inter-cloud edge to the `0`-th
vertex of each cloud. That suffices for completeness, but it puts all original incidences at
one cloud vertex, so that graph is not regular as Dinur's degree-reduction step requires.

Here a cloud vertex is an outgoing edge occurrence (`MultisetPowering.Dart`) of the original
graph. Parallel edges and self-loop incidences stay distinct, and the inter-cloud edge for
occurrence `r` connects exactly the two darts `(r, true)` and `(r, false)`.

## Main results

* `prep1_isRegular`: if every cloud graph is `r`-regular, `prep1` is `(r+1)`-regular.
* `prep1_completeness`: `prep1` of a satisfiable graph is satisfiable.
* `prep1_soundness_of_cloudExpansion`, `prep1_soundness_of_conditionalCloudExpansion`: Dinur's
  Lemma 4.1 soundness, `UNSAT(G) · |E(G)| / (|E(prep1 G)| (K+1)) ≤ UNSAT(prep1 G)` whenever the
  cloud graphs have edge expansion at least `h` and `2 ≤ h K`.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph
namespace RoutedPrep1

open scoped BigOperators

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-- Cloud vertices are directed incidence occurrences of `G`.  The cloud over
`v` is the subtype of darts whose source is `v`. -/
abbrev CloudVertex (G : ConstraintGraph V S) : Type _ :=
  MultisetPowering.Dart G

/-- Intra-cloud expander edges, one multiset for each original vertex. -/
abbrev CloudEdges (G : ConstraintGraph V S) : Type _ :=
  (v : V) →
    Multiset (MultisetPowering.OutgoingDart G v × MultisetPowering.OutgoingDart G v)

/-- Every cloud graph is `r`-regular: each dart of the cloud over `v` is an endpoint of
exactly `r` cloud edges, counted with multiplicity and orientation. -/
def CloudEdges.IsRegular (G : ConstraintGraph V S) (cloudEdges : CloudEdges G)
    (r : ℕ) : Prop :=
  ∀ v (a : MultisetPowering.OutgoingDart G v),
    ((cloudEdges v).filter (fun e => e.1 = a)).card +
      ((cloudEdges v).filter (fun e => e.2 = a)).card = r

/-- The constraint graph induced by one routed cloud.  Its vertices are the
outgoing darts from `v`; its edges are the equality edges supplied for that
cloud. -/
def cloudGraph (G : ConstraintGraph V S) (cloudEdges : CloudEdges G) (v : V) :
    ConstraintGraph (MultisetPowering.OutgoingDart G v) S where
  edges := (cloudEdges v).map (fun p =>
    ({ fst := p.1, snd := p.2, rel := eqRel S } :
      ConstraintEdge (MultisetPowering.OutgoingDart G v) S))

/-- Intra-cloud equality edges. -/
def prep1IntraEdges (G : ConstraintGraph V S) (cloudEdges : CloudEdges G) :
    Multiset (ConstraintEdge (CloudVertex G) S) :=
  (Finset.univ : Finset V).val.bind (fun v =>
    (cloudEdges v).map (fun p =>
      ({ fst := p.1.1, snd := p.2.1, rel := eqRel S } :
        ConstraintEdge (CloudVertex G) S)))

/-- The inter-cloud edges: for each edge occurrence `r` of `G`, an edge from the dart
`(r, true)` to the dart `(r, false)` carrying the constraint of `r`. -/
noncomputable def prep1InterEdges (G : ConstraintGraph V S) :
    Multiset (ConstraintEdge (CloudVertex G) S) :=
  (Finset.univ : Finset (MultisetPowering.Occ G)).val.map (fun r =>
    ({ fst := (r, true), snd := (r, false), rel := (MultisetPowering.occAt G r).rel } :
      ConstraintEdge (CloudVertex G) S))

/-- The routed degree-reduction graph `prep₁`: the intra-cloud equality edges together with
one inter-cloud edge per original edge occurrence. -/
noncomputable def prep1 (G : ConstraintGraph V S) (cloudEdges : CloudEdges G) :
    ConstraintGraph (CloudVertex G) S where
  edges := prep1IntraEdges G cloudEdges + prep1InterEdges G

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- The routed cloud has one vertex per directed incidence, hence `2 |E|`
vertices. -/
theorem card_cloudVertex (G : ConstraintGraph V S) :
    Fintype.card (CloudVertex G) = 2 * G.numEdges := by
  unfold CloudVertex MultisetPowering.Dart MultisetPowering.Occ
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    MultisetPowering.occList_length]
  ring

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- The routed inter-cloud part has one edge per original edge occurrence. -/
theorem prep1InterEdges_card (G : ConstraintGraph V S) :
    Multiset.card (prep1InterEdges G) = G.numEdges := by
  unfold prep1InterEdges MultisetPowering.Occ
  rw [Multiset.card_map, ← Finset.card_def, Finset.card_univ, Fintype.card_fin,
    MultisetPowering.occList_length]

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- Every cloud vertex/dart is incident to exactly one routed inter-cloud edge. -/
theorem prep1InterEdges_degreeOn (G : ConstraintGraph V S) (a : CloudVertex G) :
    ((prep1InterEdges G).filter (fun e => e.fst = a)).card +
      ((prep1InterEdges G).filter (fun e => e.snd = a)).card = 1 := by
  rcases a with ⟨r, b⟩
  cases b
  · have hfst :
        ((prep1InterEdges G).filter
          (fun e : ConstraintEdge (CloudVertex G) S => e.fst = (r, false))).card = 0 := by
      unfold prep1InterEdges
      rw [Multiset.filter_map, Multiset.card_map]
      simp
    have hsnd :
        ((prep1InterEdges G).filter
          (fun e : ConstraintEdge (CloudVertex G) S => e.snd = (r, false))).card = 1 := by
      unfold prep1InterEdges
      rw [Multiset.filter_map, Multiset.card_map]
      simp
      rw [← Finset.filter_val (s := (Finset.univ : Finset (MultisetPowering.Occ G)))
        (p := fun x => x = r), ← Finset.card_def]
      rw [Finset.filter_eq']
      simp
    omega
  · have hfst :
        ((prep1InterEdges G).filter
          (fun e : ConstraintEdge (CloudVertex G) S => e.fst = (r, true))).card = 1 := by
      unfold prep1InterEdges
      rw [Multiset.filter_map, Multiset.card_map]
      simp
      rw [← Finset.filter_val (s := (Finset.univ : Finset (MultisetPowering.Occ G)))
        (p := fun x => x = r), ← Finset.card_def]
      rw [Finset.filter_eq']
      simp
    have hsnd :
        ((prep1InterEdges G).filter
          (fun e : ConstraintEdge (CloudVertex G) S => e.snd = (r, true))).card = 0 := by
      unfold prep1InterEdges
      rw [Multiset.filter_map, Multiset.card_map]
      simp
    omega

omit [DecidableEq V] in
/-- The routed intra-cloud edge count is the sum of the cloud edge counts. -/
theorem prep1IntraEdges_card (G : ConstraintGraph V S) (cloudEdges : CloudEdges G) :
    Multiset.card (prep1IntraEdges G cloudEdges) =
      ∑ v : V, Multiset.card (cloudEdges v) := by
  unfold prep1IntraEdges
  rw [Multiset.card_bind]
  simp only [Function.comp, Multiset.card_map]
  rw [Finset.sum_eq_multiset_sum]

omit [DecidableEq V] in
/-- The first-endpoint incidence count of the intra-cloud edges at a dart is the
corresponding first-endpoint degree inside its source cloud. -/
theorem prep1IntraEdges_fst_degree (G : ConstraintGraph V S) (cloudEdges : CloudEdges G)
    (a : CloudVertex G) :
    ((prep1IntraEdges G cloudEdges).filter (fun e => e.fst = a)).card =
      ((cloudEdges (MultisetPowering.dartSrc G a)).filter
        (fun e => e.1 = (⟨a, rfl⟩ : MultisetPowering.OutgoingDart G
          (MultisetPowering.dartSrc G a)))).card := by
  have hcount :
      ((prep1IntraEdges G cloudEdges).filter (fun e => e.fst = a)).card =
        ∑ v : V, ((cloudEdges v).filter (fun e => e.1.1 = a)).card := by
    unfold prep1IntraEdges
    rw [Multiset.filter_bind, Multiset.card_bind]
    simp only [Function.comp_apply, Multiset.filter_map, Multiset.card_map]
    rw [Finset.sum_eq_multiset_sum]
  rw [hcount]
  rw [Finset.sum_eq_single (MultisetPowering.dartSrc G a)]
  · congr 1
    apply Multiset.filter_congr
    intro e _
    constructor
    · intro h
      exact Subtype.ext h
    · intro h
      exact congrArg Subtype.val h
  · intro v _ hv
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro e _ h
    have hsrc : MultisetPowering.dartSrc G a = v := by
      rw [← h]
      exact e.1.2
    exact hv hsrc.symm
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

omit [DecidableEq V] in
/-- The second-endpoint incidence count of the intra-cloud edges at a dart is the
corresponding second-endpoint degree inside its source cloud. -/
theorem prep1IntraEdges_snd_degree (G : ConstraintGraph V S) (cloudEdges : CloudEdges G)
    (a : CloudVertex G) :
    ((prep1IntraEdges G cloudEdges).filter (fun e => e.snd = a)).card =
      ((cloudEdges (MultisetPowering.dartSrc G a)).filter
        (fun e => e.2 = (⟨a, rfl⟩ : MultisetPowering.OutgoingDart G
          (MultisetPowering.dartSrc G a)))).card := by
  have hcount :
      ((prep1IntraEdges G cloudEdges).filter (fun e => e.snd = a)).card =
        ∑ v : V, ((cloudEdges v).filter (fun e => e.2.1 = a)).card := by
    unfold prep1IntraEdges
    rw [Multiset.filter_bind, Multiset.card_bind]
    simp only [Function.comp_apply, Multiset.filter_map, Multiset.card_map]
    rw [Finset.sum_eq_multiset_sum]
  rw [hcount]
  rw [Finset.sum_eq_single (MultisetPowering.dartSrc G a)]
  · congr 1
    apply Multiset.filter_congr
    intro e _
    constructor
    · intro h
      exact Subtype.ext h
    · intro h
      exact congrArg Subtype.val h
  · intro v _ hv
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro e _ h
    have hsrc : MultisetPowering.dartSrc G a = v := by
      rw [← h]
      exact e.2.2
    exact hv hsrc.symm
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

omit [DecidableEq V] in
theorem prep1IntraEdges_degreeOn (G : ConstraintGraph V S) (cloudEdges : CloudEdges G)
    {r : ℕ} (hcloud : CloudEdges.IsRegular G cloudEdges r) (a : CloudVertex G) :
    ((prep1IntraEdges G cloudEdges).filter (fun e => e.fst = a)).card +
      ((prep1IntraEdges G cloudEdges).filter (fun e => e.snd = a)).card = r := by
  rw [prep1IntraEdges_fst_degree, prep1IntraEdges_snd_degree]
  exact hcloud (MultisetPowering.dartSrc G a)
    (⟨a, rfl⟩ : MultisetPowering.OutgoingDart G (MultisetPowering.dartSrc G a))

omit [DecidableEq V] in
/-- If every cloud expander is `r`-regular, routed `prep₁` is `(r+1)`-regular:
the cloud contributes `r` incidences and the routed original edge contributes
one incidence at each dart. -/
theorem prep1_isRegular (G : ConstraintGraph V S) (cloudEdges : CloudEdges G)
    {r : ℕ} (hcloud : CloudEdges.IsRegular G cloudEdges r) :
    (prep1 G cloudEdges).IsRegular (r + 1) := by
  intro a
  unfold degreeOn prep1
  rw [Multiset.filter_add, Multiset.filter_add, Multiset.card_add, Multiset.card_add]
  have hintra := prep1IntraEdges_degreeOn G cloudEdges hcloud a
  have hinter := prep1InterEdges_degreeOn G a
  omega

omit [DecidableEq V] in
/-- Edge count of routed `prep₁`. -/
theorem prep1_numEdges (G : ConstraintGraph V S) (cloudEdges : CloudEdges G) :
    (prep1 G cloudEdges).numEdges =
      (∑ v : V, Multiset.card (cloudEdges v)) + G.numEdges := by
  show Multiset.card (prep1 G cloudEdges).edges = _
  unfold prep1
  rw [Multiset.card_add, prep1IntraEdges_card, prep1InterEdges_card]

omit [DecidableEq V] in
/-- The size (vertices plus edges) of routed `prep₁`. -/
theorem prep1_size (G : ConstraintGraph V S) (cloudEdges : CloudEdges G) :
    (prep1 G cloudEdges).size =
      2 * G.numEdges + ((∑ v : V, Multiset.card (cloudEdges v)) + G.numEdges) := by
  unfold ConstraintGraph.size
  rw [← card_cloudVertex G]
  congr 1
  rw [show Multiset.card (prep1 G cloudEdges).edges = (prep1 G cloudEdges).numEdges from rfl,
    prep1_numEdges]

/-- Extend an assignment of `G` constantly along each incidence cloud. -/
noncomputable def cloudExtend (G : ConstraintGraph V S) (σ : Assignment V S) :
    Assignment (CloudVertex G) S :=
  fun a => σ (MultisetPowering.dartSrc G a)

omit [DecidableEq V] in
theorem cloudExtend_satisfies_intra (G : ConstraintGraph V S)
    (cloudEdges : CloudEdges G) (σ : Assignment V S)
    {e : ConstraintEdge (CloudVertex G) S} (he : e ∈ prep1IntraEdges G cloudEdges) :
    SatisfiesEdge (cloudExtend G σ) e := by
  unfold prep1IntraEdges at he
  rw [Multiset.mem_bind] at he
  obtain ⟨v, _, he⟩ := he
  rw [Multiset.mem_map] at he
  obtain ⟨p, _, rfl⟩ := he
  unfold SatisfiesEdge cloudExtend
  rw [p.1.2, p.2.2]
  simp

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
theorem cloudExtend_satisfies_inter (G : ConstraintGraph V S)
    (σ : Assignment V S)
    {e : ConstraintEdge (CloudVertex G) S} (he : e ∈ prep1InterEdges G)
    (hσ : G.Satisfies σ) :
    SatisfiesEdge (cloudExtend G σ) e := by
  unfold prep1InterEdges at he
  rw [Multiset.mem_map] at he
  obtain ⟨r, _, rfl⟩ := he
  unfold SatisfiesEdge cloudExtend
  simp [MultisetPowering.dartSrc, MultisetPowering.dartEdge]
  exact hσ (MultisetPowering.occAt G r) (MultisetPowering.occAt_mem_edges G r)

omit [DecidableEq V] in
/-- A satisfying assignment of `G` extends to a satisfying assignment of the
routed `prep₁`. -/
theorem cloudExtend_satisfies (G : ConstraintGraph V S) (cloudEdges : CloudEdges G)
    (σ : Assignment V S) (hσ : G.Satisfies σ) :
    (prep1 G cloudEdges).Satisfies (cloudExtend G σ) := by
  intro e he
  unfold prep1 at he
  rw [Multiset.mem_add] at he
  rcases he with hi | hi
  · exact cloudExtend_satisfies_intra G cloudEdges σ hi
  · exact cloudExtend_satisfies_inter G σ hi hσ

/-- Completeness of routed `prep₁`: if `UNSAT(G) = 0` then `UNSAT(prep₁ G) = 0`. -/
theorem prep1_completeness (G : ConstraintGraph V S) (cloudEdges : CloudEdges G)
    [Nonempty S] (hG : G.UNSAT = 0) :
    (prep1 G cloudEdges).UNSAT = 0 := by
  rw [UNSAT_eq_zero_iff_satisfiable] at hG ⊢
  obtain ⟨σ, hσ⟩ := hG
  exact ⟨cloudExtend G σ, cloudExtend_satisfies G cloudEdges σ hσ⟩

section Soundness

variable [Nonempty S]

/-- The number of outgoing darts in `v`'s cloud carrying the symbol `a`. -/
noncomputable def cloudCount (G : ConstraintGraph V S) (σ' : Assignment (CloudVertex G) S)
    (v : V) (a : S) : ℕ :=
  (Finset.univ.filter
    (fun d : MultisetPowering.OutgoingDart G v => σ' d.1 = a)).card

/-- The plurality value in the outgoing-dart cloud over `v`. -/
noncomputable def pluralityValue (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) (v : V) : S :=
  (Finset.exists_max_image (Finset.univ : Finset S)
    (fun a => cloudCount G σ' v a) Finset.univ_nonempty).choose

omit [Fintype V] in
/-- The selected plurality value is an argmax in its cloud. -/
theorem cloudCount_le_pluralityValue (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) (v : V) (a : S) :
    cloudCount G σ' v a ≤ cloudCount G σ' v (pluralityValue G σ' v) :=
  ((Finset.exists_max_image (Finset.univ : Finset S)
    (fun a => cloudCount G σ' v a) Finset.univ_nonempty).choose_spec.2 a
    (Finset.mem_univ a))

/-- The plurality assignment induced on the original graph. -/
noncomputable def pluralityAssign (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) : Assignment V S :=
  fun v => pluralityValue G σ' v

/-- The set of cloud vertices in `v`'s cloud carrying a fixed symbol. -/
noncomputable def symbolClass (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) (v : V) (a : S) :
    Finset (MultisetPowering.OutgoingDart G v) :=
  Finset.univ.filter (fun d : MultisetPowering.OutgoingDart G v => σ' d.1 = a)

omit [Fintype V] [Fintype S] [Nonempty S] in
theorem symbolClass_card_eq_cloudCount (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) (v : V) (a : S) :
    (symbolClass G σ' v a).card = cloudCount G σ' v a := by
  rfl

omit [Fintype V] in
/-- Non-plurality color classes are admissible cuts in their cloud: the class
has size at most half the cloud. -/
theorem two_mul_symbolClass_card_le (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) (v : V) {a : S}
    (ha : a ≠ pluralityValue G σ' v) :
    2 * (symbolClass G σ' v a).card ≤
      Fintype.card (MultisetPowering.OutgoingDart G v) := by
  let p := pluralityValue G σ' v
  let A := symbolClass G σ' v a
  let P := symbolClass G σ' v p
  have hA_le_P : A.card ≤ P.card := by
    dsimp [A, P]
    rw [symbolClass_card_eq_cloudCount, symbolClass_card_eq_cloudCount]
    exact cloudCount_le_pluralityValue G σ' v a
  have hdisj : Disjoint A P := by
    rw [Finset.disjoint_left]
    intro x hxA hxP
    have hxAval : σ' x.1 = a := by
      simpa [A, symbolClass] using (Finset.mem_filter.mp hxA).2
    have hxPval : σ' x.1 = p := by
      simpa [P, symbolClass] using (Finset.mem_filter.mp hxP).2
    exact ha (hxAval.symm.trans hxPval)
  have hcardUnion : (A ∪ P).card = A.card + P.card :=
    Finset.card_union_of_disjoint hdisj
  have hsubset : A ∪ P ⊆ (Finset.univ : Finset (MultisetPowering.OutgoingDart G v)) := by
    intro x _
    exact Finset.mem_univ x
  have hle : A.card + P.card ≤ Fintype.card (MultisetPowering.OutgoingDart G v) := by
    have := Finset.card_le_card hsubset
    rw [hcardUnion] at this
    simpa using this
  have hAeq : A.card = (symbolClass G σ' v a).card := rfl
  omega

/-- Restrict a routed-cloud assignment to the local cloud graph over `v`. -/
def cloudAssign (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) (v : V) :
    Assignment (MultisetPowering.OutgoingDart G v) S :=
  fun d => σ' d.1

omit [Fintype V] [DecidableEq V] [Fintype S] [Nonempty S] in
/-- A single admissible cut has at least `h * |cut|` crossing edges when
`h ≤ edgeExpansion`. -/
theorem cutEdgeCount_ge_of_expansion {W T : Type*} [Fintype W] [DecidableEq W]
    [DecidableEq T] (H : ConstraintGraph W T) {h : ℝ} (hexp : h ≤ H.edgeExpansion)
    (P : Finset W) (hne : P.Nonempty)
    (hadm : 2 * P.card ≤ Fintype.card W) :
    h * (P.card : ℝ) ≤ (H.cutEdgeCount P : ℝ) := by
  have hcard : (0 : ℝ) < (P.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hne
  have hratio :
      H.edgeExpansion ≤ (H.cutEdgeCount P : ℝ) / (P.card : ℝ) :=
    edgeExpansion_le_of_admissible_cut H P hne hadm
      ((H.cutEdgeCount P : ℝ) / (P.card : ℝ)) (le_refl _)
  have hle : h ≤ (H.cutEdgeCount P : ℝ) / (P.card : ℝ) :=
    le_trans hexp hratio
  rw [le_div_iff₀ hcard] at hle
  exact hle

omit [Fintype V] in
/-- Expansion lower bound for one non-plurality symbol-class cut, before
charging it to rejected equality edges. -/
theorem h_mul_symbolClass_card_le_cloudCutCount (G : ConstraintGraph V S)
    (cloudEdges : CloudEdges G) (σ' : Assignment (CloudVertex G) S)
    (v : V) {a : S} {h : ℝ}
    (hexp : h ≤ (cloudGraph G cloudEdges v).edgeExpansion)
    (ha : a ≠ pluralityValue G σ' v) :
    h * ((symbolClass G σ' v a).card : ℝ) ≤
      ((cloudGraph G cloudEdges v).cutEdgeCount (symbolClass G σ' v a) : ℝ) := by
  by_cases hne : (symbolClass G σ' v a).Nonempty
  · exact cutEdgeCount_ge_of_expansion (cloudGraph G cloudEdges v) hexp
      (symbolClass G σ' v a) hne (two_mul_symbolClass_card_le G σ' v ha)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty, Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _

omit [Fintype V] in
/-- A nonempty non-plurality symbol class can occur only in a cloud of size at
least two.  Hence routed `prep₁` can use cloud expanders whose positive edge-expansion
guarantee holds only for `n ≥ 2` vertices: a singleton cloud has no nonempty
non-plurality class. -/
theorem two_le_card_outgoingDart_of_symbolClass_nonempty (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) (v : V) {a : S}
    (ha : a ≠ pluralityValue G σ' v)
    (hne : (symbolClass G σ' v a).Nonempty) :
    2 ≤ Fintype.card (MultisetPowering.OutgoingDart G v) := by
  have hpos : 0 < (symbolClass G σ' v a).card :=
    Finset.card_pos.mpr hne
  have hle := two_mul_symbolClass_card_le G σ' v ha
  omega

omit [Fintype V] in
/-- Conditional expansion lower bound for one non-plurality symbol class.  The
expansion hypothesis is needed only once the symbol class is nonempty; the
plurality bound then proves the ambient cloud has at least two vertices. -/
theorem h_mul_symbolClass_card_le_cloudCutCount_of_conditionalExpansion
    (G : ConstraintGraph V S) (cloudEdges : CloudEdges G)
    (σ' : Assignment (CloudVertex G) S) (v : V) {a : S} {h : ℝ}
    (hexp : 2 ≤ Fintype.card (MultisetPowering.OutgoingDart G v) →
      h ≤ (cloudGraph G cloudEdges v).edgeExpansion)
    (ha : a ≠ pluralityValue G σ' v) :
    h * ((symbolClass G σ' v a).card : ℝ) ≤
      ((cloudGraph G cloudEdges v).cutEdgeCount (symbolClass G σ' v a) : ℝ) := by
  by_cases hne : (symbolClass G σ' v a).Nonempty
  · exact cutEdgeCount_ge_of_expansion (cloudGraph G cloudEdges v)
      (hexp (two_le_card_outgoingDart_of_symbolClass_nonempty G σ' v ha hne))
      (symbolClass G σ' v a) hne (two_mul_symbolClass_card_le G σ' v ha)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty, Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _

omit [Fintype V] [Nonempty S] in
/-- A cloud edge crossing a fixed symbol class rejects the cloud equality
constraint under the restricted assignment. -/
theorem cloudCrossing_rejects (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) (v : V) (a : S)
    (p : MultisetPowering.OutgoingDart G v × MultisetPowering.OutgoingDart G v)
    (hp : (p.1 ∈ symbolClass G σ' v a ∧ p.2 ∉ symbolClass G σ' v a) ∨
        (p.1 ∉ symbolClass G σ' v a ∧ p.2 ∈ symbolClass G σ' v a)) :
    ¬ SatisfiesEdge (cloudAssign G σ' v)
      ({ fst := p.1, snd := p.2, rel := eqRel S } :
        ConstraintEdge (MultisetPowering.OutgoingDart G v) S) := by
  unfold SatisfiesEdge cloudAssign
  simp only [mem_eqRel]
  rcases hp with hp | hp
  · intro h
    have hp1 : σ' p.1.1 = a := by
      exact (Finset.mem_filter.mp hp.1).2
    have hp2 : p.2 ∈ symbolClass G σ' v a := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm.trans hp1⟩
    exact hp.2 hp2
  · intro h
    have hp2 : σ' p.2.1 = a := by
      exact (Finset.mem_filter.mp hp.2).2
    have hp1 : p.1 ∈ symbolClass G σ' v a := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.trans hp2⟩
    exact hp.1 hp1

omit [Fintype V] [Nonempty S] in
/-- For one cloud and one symbol class, every cut edge is an unsatisfied
equality edge in the local cloud graph. -/
theorem cloudCutEdgeCount_le_unsatCount (G : ConstraintGraph V S)
    (cloudEdges : CloudEdges G) (σ' : Assignment (CloudVertex G) S)
    (v : V) (a : S) :
    (cloudGraph G cloudEdges v).cutEdgeCount (symbolClass G σ' v a) ≤
      (cloudGraph G cloudEdges v).unsatCount (cloudAssign G σ' v) := by
  unfold cutEdgeCount unsatCount unsatEdges cloudGraph underlyingMultiset
  simp only [Multiset.filter_map, Multiset.card_map, Function.comp_apply]
  apply Multiset.card_le_card
  rw [Multiset.le_filter]
  constructor
  · exact Multiset.filter_le _ _
  · intro p hp
    exact cloudCrossing_rejects G σ' v a p (Multiset.mem_filter.mp hp).2

omit [Fintype V] in
/-- The local step of Dinur's argument: expansion of a non-plurality symbol class
forces rejected equality edges in its cloud. -/
theorem h_mul_symbolClass_card_le_cloudUnsat (G : ConstraintGraph V S)
    (cloudEdges : CloudEdges G) (σ' : Assignment (CloudVertex G) S)
    (v : V) {a : S} {h : ℝ}
    (hexp : h ≤ (cloudGraph G cloudEdges v).edgeExpansion)
    (ha : a ≠ pluralityValue G σ' v) :
    h * ((symbolClass G σ' v a).card : ℝ) ≤
      ((cloudGraph G cloudEdges v).unsatCount (cloudAssign G σ' v) : ℝ) := by
  refine le_trans (h_mul_symbolClass_card_le_cloudCutCount G cloudEdges σ' v hexp ha) ?_
  exact_mod_cast cloudCutEdgeCount_le_unsatCount G cloudEdges σ' v a

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S] in
/-- Generic finite double counting for a multiset: if every element belongs to
at most two `P`-classes whenever it satisfies `Q`, and to no `P`-classes
otherwise, then the total class-filter count is at most twice the `Q` count. -/
theorem sum_card_filter_le_two_card_filter {α β : Type*} (A : Finset α)
    (m : Multiset β) (P : α → β → Prop) (Q : β → Prop)
    [∀ a b, Decidable (P a b)] [DecidablePred Q]
    (hpoint : ∀ b, (A.filter (fun a => P a b)).card ≤ if Q b then 2 else 0) :
    (∑ a ∈ A, Multiset.card (m.filter (fun c => P a c))) ≤
      2 * Multiset.card (m.filter Q) := by
  refine Multiset.induction_on m ?base ?step
  · simp
  · intro b m ih
    by_cases hbQ : Q b
    · have hpoint_b : (A.filter (fun a => P a b)).card ≤ 2 := by
        have := hpoint b
        rw [ite_eq_left hbQ] at this
        exact this
      calc
        (∑ a ∈ A, Multiset.card ((b ::ₘ m).filter (fun c => P a c)))
            = (∑ a ∈ A, ((if P a b then 1 else 0) +
                Multiset.card (m.filter (fun c => P a c)))) := by
              have hcard_if :
                  ∀ a : α, Multiset.card (if P a b then ({b} : Multiset β) else 0) =
                    if P a b then 1 else 0 := by
                intro a
                by_cases hP : P a b <;> simp [hP]
              simp [Multiset.filter_cons, hcard_if]
        _ = (A.filter (fun a => P a b)).card +
              ∑ a ∈ A, Multiset.card (m.filter (fun c => P a c)) := by
              rw [Finset.sum_add_distrib]
              have hones :
                  (∑ a ∈ A, (if P a b then 1 else 0)) =
                    (A.filter (fun a => P a b)).card := by
                rw [Finset.card_eq_sum_ones, Finset.sum_filter]
              rw [hones]
        _ ≤ 2 + 2 * Multiset.card (m.filter Q) :=
              Nat.add_le_add hpoint_b ih
        _ = 2 * Multiset.card ((b ::ₘ m).filter Q) := by
              simp [hbQ, Nat.mul_add]
              omega
    · have hpoint_b : (A.filter (fun a => P a b)).card ≤ 0 := by
        have := hpoint b
        rw [ite_eq_right hbQ] at this
        exact this
      calc
        (∑ a ∈ A, Multiset.card ((b ::ₘ m).filter (fun c => P a c)))
            = (∑ a ∈ A, ((if P a b then 1 else 0) +
                Multiset.card (m.filter (fun c => P a c)))) := by
              have hcard_if :
                  ∀ a : α, Multiset.card (if P a b then ({b} : Multiset β) else 0) =
                    if P a b then 1 else 0 := by
                intro a
                by_cases hP : P a b <;> simp [hP]
              simp [Multiset.filter_cons, hcard_if]
        _ = (A.filter (fun a => P a b)).card +
              ∑ a ∈ A, Multiset.card (m.filter (fun c => P a c)) := by
              rw [Finset.sum_add_distrib]
              have hones :
                  (∑ a ∈ A, (if P a b then 1 else 0)) =
                    (A.filter (fun a => P a b)).card := by
                rw [Finset.card_eq_sum_ones, Finset.sum_filter]
              rw [hones]
        _ ≤ 0 + 2 * Multiset.card (m.filter Q) :=
              Nat.add_le_add hpoint_b ih
        _ = 2 * Multiset.card ((b ::ₘ m).filter Q) := by
              simp [hbQ]

/-- Cloud vertices whose value disagrees with the plurality of their source
cloud. -/
noncomputable def disagreeSet (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) : Finset (CloudVertex G) :=
  Finset.univ.filter
    (fun d => σ' d ≠ pluralityValue G σ' (MultisetPowering.dartSrc G d))

/-- The bad outgoing darts inside a single source cloud. -/
noncomputable def badDartsInCloud (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) (v : V) :
    Finset (MultisetPowering.OutgoingDart G v) :=
  Finset.univ.filter (fun d => σ' d.1 ≠ pluralityValue G σ' v)

omit [Fintype V] in
/-- Bad darts in one cloud are the disjoint union of their non-plurality symbol
classes. -/
theorem badDartsInCloud_card_eq_sum_symbolClass (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) (v : V) :
    (badDartsInCloud G σ' v).card =
      ∑ a ∈ (Finset.univ.filter (fun a : S => a ≠ pluralityValue G σ' v)),
        (symbolClass G σ' v a).card := by
  let badSymbols : Finset S :=
    Finset.univ.filter (fun a : S => a ≠ pluralityValue G σ' v)
  have hdu := Finset.disjiUnion_filter_eq
    (s := (Finset.univ : Finset (MultisetPowering.OutgoingDart G v)))
    (t := badSymbols) (f := fun d => σ' d.1)
  have hcard := congrArg Finset.card hdu
  rw [Finset.card_disjiUnion] at hcard
  symm
  simpa [badDartsInCloud, symbolClass, badSymbols] using hcard

omit [Fintype V] in
/-- For a fixed cloud edge, at most two non-plurality symbol classes can cross
it, and no class crosses it if the equality constraint is satisfied. -/
theorem badSymbolCrossing_card_le_two_unsat (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) (v : V)
    (p : MultisetPowering.OutgoingDart G v × MultisetPowering.OutgoingDart G v) :
    ((Finset.univ.filter (fun a : S => a ≠ pluralityValue G σ' v)).filter
      (fun a =>
        (p.1 ∈ symbolClass G σ' v a ∧ p.2 ∉ symbolClass G σ' v a) ∨
          (p.1 ∉ symbolClass G σ' v a ∧ p.2 ∈ symbolClass G σ' v a))).card ≤
      if ¬ SatisfiesEdge (cloudAssign G σ' v)
        ({ fst := p.1, snd := p.2, rel := eqRel S } :
          ConstraintEdge (MultisetPowering.OutgoingDart G v) S) then 2 else 0 := by
  by_cases hunsat :
      ¬ SatisfiesEdge (cloudAssign G σ' v)
        ({ fst := p.1, snd := p.2, rel := eqRel S } :
          ConstraintEdge (MultisetPowering.OutgoingDart G v) S)
  · rw [ite_eq_left hunsat]
    have hsubset :
        ((Finset.univ.filter (fun a : S => a ≠ pluralityValue G σ' v)).filter
          (fun a =>
            (p.1 ∈ symbolClass G σ' v a ∧ p.2 ∉ symbolClass G σ' v a) ∨
              (p.1 ∉ symbolClass G σ' v a ∧ p.2 ∈ symbolClass G σ' v a))) ⊆
          ({σ' p.1.1, σ' p.2.1} : Finset S) := by
      intro a ha
      have hcross := (Finset.mem_filter.mp ha).2
      rcases hcross with hcross | hcross
      · have hp1 : σ' p.1.1 = a := (Finset.mem_filter.mp hcross.1).2
        simp [hp1]
      · have hp2 : σ' p.2.1 = a := (Finset.mem_filter.mp hcross.2).2
        simp [hp2]
    refine le_trans (Finset.card_le_card hsubset) ?_
    by_cases hsame : σ' p.1.1 = σ' p.2.1 <;> simp [hsame]
  · rw [ite_eq_right hunsat]
    have hsat :
        SatisfiesEdge (cloudAssign G σ' v)
          ({ fst := p.1, snd := p.2, rel := eqRel S } :
            ConstraintEdge (MultisetPowering.OutgoingDart G v) S) := not_not.mp hunsat
    have heq : σ' p.1.1 = σ' p.2.1 := by
      unfold SatisfiesEdge cloudAssign at hsat
      simpa using hsat
    rw [Nat.le_zero, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have hcross := (Finset.mem_filter.mp ha).2
    rcases hcross with hcross | hcross
    · have hp1 : σ' p.1.1 = a := (Finset.mem_filter.mp hcross.1).2
      have hp2 : p.2 ∈ symbolClass G σ' v a :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm.trans hp1⟩
      exact hcross.2 hp2
    · have hp2 : σ' p.2.1 = a := (Finset.mem_filter.mp hcross.2).2
      have hp1 : p.1 ∈ symbolClass G σ' v a :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans hp2⟩
      exact hcross.1 hp1

omit [Fintype V] in
/-- Summing symbol-class cuts inside one cloud double-counts rejected equality
edges at most twice. -/
theorem sum_cloudCutEdgeCount_symbolClass_le_two_unsat (G : ConstraintGraph V S)
    (cloudEdges : CloudEdges G) (σ' : Assignment (CloudVertex G) S) (v : V) :
    (∑ a ∈ (Finset.univ.filter (fun a : S => a ≠ pluralityValue G σ' v)),
        (cloudGraph G cloudEdges v).cutEdgeCount (symbolClass G σ' v a)) ≤
      2 * (cloudGraph G cloudEdges v).unsatCount (cloudAssign G σ' v) := by
  unfold cutEdgeCount unsatCount unsatEdges cloudGraph underlyingMultiset
  simp only [Multiset.filter_map, Multiset.card_map, Function.comp_apply]
  exact sum_card_filter_le_two_card_filter
    (Finset.univ.filter (fun a : S => a ≠ pluralityValue G σ' v))
    (cloudEdges v)
    (fun a p =>
      (p.1 ∈ symbolClass G σ' v a ∧ p.2 ∉ symbolClass G σ' v a) ∨
        (p.1 ∉ symbolClass G σ' v a ∧ p.2 ∈ symbolClass G σ' v a))
    (fun p =>
      ¬ SatisfiesEdge (cloudAssign G σ' v)
        ({ fst := p.1, snd := p.2, rel := eqRel S } :
          ConstraintEdge (MultisetPowering.OutgoingDart G v) S))
    (badSymbolCrossing_card_le_two_unsat G σ' v)

omit [Fintype V] in
/-- One-cloud expansion estimate: bad darts in a cloud are paid for by rejected
intra-cloud equality edges, with the factor two from double-counting cut edges
by endpoint symbols. -/
theorem h_mul_badDartsInCloud_card_le_two_cloudUnsat (G : ConstraintGraph V S)
    (cloudEdges : CloudEdges G) (σ' : Assignment (CloudVertex G) S)
    (v : V) {h : ℝ}
    (hexp : h ≤ (cloudGraph G cloudEdges v).edgeExpansion) :
    h * ((badDartsInCloud G σ' v).card : ℝ) ≤
      2 * ((cloudGraph G cloudEdges v).unsatCount (cloudAssign G σ' v) : ℝ) := by
  let badSymbols : Finset S :=
    Finset.univ.filter (fun a : S => a ≠ pluralityValue G σ' v)
  have hbad := congrArg (fun n : ℕ => (n : ℝ))
    (badDartsInCloud_card_eq_sum_symbolClass G σ' v)
  simp only [Nat.cast_sum] at hbad
  rw [hbad, Finset.mul_sum]
  change (∑ a ∈ badSymbols, h * ((symbolClass G σ' v a).card : ℝ)) ≤
    2 * ((cloudGraph G cloudEdges v).unsatCount (cloudAssign G σ' v) : ℝ)
  calc
    (∑ a ∈ badSymbols, h * ((symbolClass G σ' v a).card : ℝ))
        ≤ ∑ a ∈ badSymbols,
            ((cloudGraph G cloudEdges v).cutEdgeCount (symbolClass G σ' v a) : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro a ha
          have ha' : a ≠ pluralityValue G σ' v := (Finset.mem_filter.mp ha).2
          exact h_mul_symbolClass_card_le_cloudCutCount G cloudEdges σ' v hexp ha'
    _ ≤ 2 * ((cloudGraph G cloudEdges v).unsatCount (cloudAssign G σ' v) : ℝ) := by
          exact_mod_cast
            (by simpa [badSymbols] using
              sum_cloudCutEdgeCount_symbolClass_le_two_unsat G cloudEdges σ' v)

omit [Fintype V] in
/-- One-cloud expansion estimate with a conditional expansion hypothesis.  This
form handles small clouds: singleton clouds contribute no non-plurality mass, so no
positive expansion lower bound is needed for them. -/
theorem h_mul_badDartsInCloud_card_le_two_cloudUnsat_of_conditionalExpansion
    (G : ConstraintGraph V S) (cloudEdges : CloudEdges G)
    (σ' : Assignment (CloudVertex G) S) (v : V) {h : ℝ}
    (hexp : 2 ≤ Fintype.card (MultisetPowering.OutgoingDart G v) →
      h ≤ (cloudGraph G cloudEdges v).edgeExpansion) :
    h * ((badDartsInCloud G σ' v).card : ℝ) ≤
      2 * ((cloudGraph G cloudEdges v).unsatCount (cloudAssign G σ' v) : ℝ) := by
  let badSymbols : Finset S :=
    Finset.univ.filter (fun a : S => a ≠ pluralityValue G σ' v)
  have hbad := congrArg (fun n : ℕ => (n : ℝ))
    (badDartsInCloud_card_eq_sum_symbolClass G σ' v)
  simp only [Nat.cast_sum] at hbad
  rw [hbad, Finset.mul_sum]
  change (∑ a ∈ badSymbols, h * ((symbolClass G σ' v a).card : ℝ)) ≤
    2 * ((cloudGraph G cloudEdges v).unsatCount (cloudAssign G σ' v) : ℝ)
  calc
    (∑ a ∈ badSymbols, h * ((symbolClass G σ' v a).card : ℝ))
        ≤ ∑ a ∈ badSymbols,
            ((cloudGraph G cloudEdges v).cutEdgeCount (symbolClass G σ' v a) : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro a ha
          have ha' : a ≠ pluralityValue G σ' v := (Finset.mem_filter.mp ha).2
          exact h_mul_symbolClass_card_le_cloudCutCount_of_conditionalExpansion
            G cloudEdges σ' v hexp ha'
    _ ≤ 2 * ((cloudGraph G cloudEdges v).unsatCount (cloudAssign G σ' v) : ℝ) := by
          exact_mod_cast
            (by simpa [badSymbols] using
              sum_cloudCutEdgeCount_symbolClass_le_two_unsat G cloudEdges σ' v)

omit [DecidableEq V] [Nonempty S] in
/-- The sum of rejected local cloud-graph equality edges is exactly the rejected
intra-edge count in routed `prep₁`. -/
theorem sum_cloudGraph_unsatCount_eq_prep1IntraUnsat (G : ConstraintGraph V S)
    (cloudEdges : CloudEdges G) (σ' : Assignment (CloudVertex G) S) :
    (∑ v : V, (cloudGraph G cloudEdges v).unsatCount (cloudAssign G σ' v)) =
      Multiset.card ((prep1IntraEdges G cloudEdges).filter
        (fun e => ¬ SatisfiesEdge σ' e)) := by
  unfold prep1IntraEdges unsatCount unsatEdges cloudGraph cloudAssign
  rw [Multiset.filter_bind, Multiset.card_bind]
  simp only [Function.comp_apply, Multiset.filter_map, Multiset.card_map]
  rw [Finset.sum_eq_multiset_sum]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro v _
  apply congrArg Multiset.card
  apply Multiset.filter_congr
  intro p _
  unfold SatisfiesEdge
  simp

omit [DecidableEq V] [Nonempty S] in
/-- Rejected intra-cloud edges are a sub-multiset of all rejected routed
`prep₁` edges. -/
theorem card_prep1IntraUnsat_le_unsatCount (G : ConstraintGraph V S)
    (cloudEdges : CloudEdges G) (σ' : Assignment (CloudVertex G) S) :
    Multiset.card ((prep1IntraEdges G cloudEdges).filter
      (fun e => ¬ SatisfiesEdge σ' e)) ≤
      (prep1 G cloudEdges).unsatCount σ' := by
  unfold unsatCount unsatEdges prep1
  rw [Multiset.filter_add, Multiset.card_add]
  exact Nat.le_add_right _ _

/-- The routed inter edge for occurrence `r`. -/
noncomputable def routedInterEdge (G : ConstraintGraph V S)
    (r : MultisetPowering.Occ G) : ConstraintEdge (CloudVertex G) S :=
  { fst := (r, true), snd := (r, false), rel := (MultisetPowering.occAt G r).rel }

omit [Fintype V] in
/-- The pointwise charging step for routed `prep₁`: if an original occurrence is
rejected by the plurality assignment, then either its routed inter edge is
rejected by `σ'`, or one endpoint dart disagrees with its source-cloud
plurality. -/
theorem prep1_charging_pointwise (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) (r : MultisetPowering.Occ G)
    (hF : ¬ SatisfiesEdge (pluralityAssign G σ') (MultisetPowering.occAt G r)) :
    ¬ SatisfiesEdge σ' (routedInterEdge G r) ∨
      (routedInterEdge G r).fst ∈ disagreeSet G σ' ∨
        (routedInterEdge G r).snd ∈ disagreeSet G σ' := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hsat, hfst, hsnd⟩ := hcon
  have hfst' :
      σ' (routedInterEdge G r).fst =
        pluralityValue G σ' (MultisetPowering.dartSrc G (routedInterEdge G r).fst) := by
    by_contra h
    exact hfst (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hsnd' :
      σ' (routedInterEdge G r).snd =
        pluralityValue G σ' (MultisetPowering.dartSrc G (routedInterEdge G r).snd) := by
    by_contra h
    exact hsnd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  apply hF
  unfold SatisfiesEdge at hsat
  unfold SatisfiesEdge pluralityAssign
  simp [routedInterEdge, MultisetPowering.dartSrc, MultisetPowering.dartEdge] at hfst' hsnd' ⊢
  rw [← hfst', ← hsnd']
  exact hsat

/-- Predicate that the routed inter edge for occurrence `r` is rejected by
`σ'`. -/
noncomputable def interRerouteUnsat (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S)
    (r : MultisetPowering.Occ G) : Prop :=
  ¬ SatisfiesEdge σ' (routedInterEdge G r)

noncomputable instance (G : ConstraintGraph V S) (σ' : Assignment (CloudVertex G) S)
    (r : MultisetPowering.Occ G) : Decidable (interRerouteUnsat G σ' r) :=
  inferInstanceAs (Decidable (¬ _))

omit [Fintype V] [DecidableEq V] [Fintype S] [Nonempty S] in
/-- The number of rejected routed inter edges is the number of occurrence
indices whose routed inter edge is rejected. -/
theorem card_interUnsat_eq (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) :
    Multiset.card ((prep1InterEdges G).filter (fun e => ¬ SatisfiesEdge σ' e)) =
      Multiset.card ((Finset.univ : Finset (MultisetPowering.Occ G)).val.filter
        (fun r => interRerouteUnsat G σ' r)) := by
  unfold prep1InterEdges interRerouteUnsat routedInterEdge
  rw [Multiset.filter_map, Multiset.card_map]
  rfl

omit [DecidableEq V] [Nonempty S] in
/-- The inter-cloud rejected count is bounded by the full routed `prep₁`
rejected-edge count. -/
theorem card_interUnsat_le_unsatCount (G : ConstraintGraph V S)
    (cloudEdges : CloudEdges G) (σ' : Assignment (CloudVertex G) S) :
    Multiset.card ((prep1InterEdges G).filter (fun e => ¬ SatisfiesEdge σ' e)) ≤
      (prep1 G cloudEdges).unsatCount σ' := by
  unfold unsatCount unsatEdges prep1
  rw [Multiset.filter_add]
  refine le_trans ?_ (Multiset.card_le_card (Multiset.le_add_left _ _))
  exact le_rfl

/-- Original occurrences rejected by the plurality assignment but whose routed
inter edge is accepted by `σ'`.  These are the occurrences that the pointwise
charging lemma charges to a disagreement endpoint. -/
def disagreeCharged (G : ConstraintGraph V S) (σ' : Assignment (CloudVertex G) S)
    (r : MultisetPowering.Occ G) : Prop :=
  ¬ SatisfiesEdge (pluralityAssign G σ') (MultisetPowering.occAt G r) ∧
    ¬ interRerouteUnsat G σ' r

noncomputable instance (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) (r : MultisetPowering.Occ G) :
    Decidable (disagreeCharged G σ' r) := Classical.dec _

/-- The occurrence indices charged to a disagreement endpoint. -/
noncomputable def chargedOccurrences (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) : Finset (MultisetPowering.Occ G) :=
  Finset.univ.filter (fun r => disagreeCharged G σ' r)

omit [Fintype V] in
theorem chargedOccurrences_card_eq (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) :
    (chargedOccurrences G σ').card =
      Multiset.card ((Finset.univ : Finset (MultisetPowering.Occ G)).val.filter
        (fun r => disagreeCharged G σ' r)) := by
  unfold chargedOccurrences
  rw [← Finset.filter_val
    (s := (Finset.univ : Finset (MultisetPowering.Occ G)))
    (p := fun r => disagreeCharged G σ' r), ← Finset.card_def]

/-- Choose a disagreement endpoint for a charged occurrence. -/
noncomputable def chargedEndpoint (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) (r : MultisetPowering.Occ G) :
    CloudVertex G :=
  if (routedInterEdge G r).fst ∈ disagreeSet G σ' then
    (routedInterEdge G r).fst
  else
    (routedInterEdge G r).snd

omit [Fintype V] in
theorem chargedEndpoint_occ (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) (r : MultisetPowering.Occ G) :
    (chargedEndpoint G σ' r).1 = r := by
  unfold chargedEndpoint routedInterEdge
  by_cases h : (r, true) ∈ disagreeSet G σ' <;> simp [h]

omit [Fintype V] in
theorem chargedEndpoint_mem_disagreeSet (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) {r : MultisetPowering.Occ G}
    (hr : r ∈ chargedOccurrences G σ') :
    chargedEndpoint G σ' r ∈ disagreeSet G σ' := by
  have hcharged : disagreeCharged G σ' r := (Finset.mem_filter.mp hr).2
  have hpoint := prep1_charging_pointwise G σ' r hcharged.1
  unfold chargedEndpoint
  by_cases hfst : (routedInterEdge G r).fst ∈ disagreeSet G σ'
  · simp [hfst]
  · simp [hfst]
    rcases hpoint with hinter | hbad
    · exact False.elim (hcharged.2 hinter)
    · rcases hbad with hfst' | hsnd
      · exact False.elim (hfst hfst')
      · exact hsnd

/-- The chosen charged endpoint, as an element of the sigma type of all clouds. -/
noncomputable def chargedEndpointSigma (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) (r : MultisetPowering.Occ G) :
    Sigma (MultisetPowering.OutgoingDart G) :=
  ⟨MultisetPowering.dartSrc G (chargedEndpoint G σ' r),
    ⟨chargedEndpoint G σ' r, rfl⟩⟩

theorem chargedEndpointSigma_mem_badDarts (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) {r : MultisetPowering.Occ G}
    (hr : r ∈ chargedOccurrences G σ') :
    chargedEndpointSigma G σ' r ∈
      (Finset.univ : Finset V).sigma (fun v => badDartsInCloud G σ' v) := by
  have hend := chargedEndpoint_mem_disagreeSet G σ' hr
  unfold disagreeSet at hend
  unfold chargedEndpointSigma badDartsInCloud
  simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hend ⊢
  exact hend

theorem chargedOccurrences_card_le_sum_badDarts (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) :
    (chargedOccurrences G σ').card ≤
      ∑ v : V, (badDartsInCloud G σ' v).card := by
  classical
  have hle :
      (chargedOccurrences G σ').card ≤
        ((Finset.univ : Finset V).sigma (fun v => badDartsInCloud G σ' v)).card := by
    refine Finset.card_le_card_of_injOn (chargedEndpointSigma G σ') ?_ ?_
    · intro r hr
      exact chargedEndpointSigma_mem_badDarts G σ' hr
    · intro r _ s _ h
      have hocc := congrArg (fun x : Sigma (MultisetPowering.OutgoingDart G) => x.2.1.1) h
      simpa [chargedEndpointSigma, chargedEndpoint_occ] using hocc
  rw [Finset.card_sigma] at hle
  exact hle

/-- The aggregate cloud-expansion estimate: if every cloud graph has edge expansion at least
`h ≥ 0`, then `h` times the number of charged occurrences is at most twice the number of
edges of `prep₁` rejected by `σ'`. -/
theorem h_mul_chargedOccurrences_card_le_two_prep1_unsat
    (G : ConstraintGraph V S) (cloudEdges : CloudEdges G)
    (σ' : Assignment (CloudVertex G) S) {h : ℝ} (hh : 0 ≤ h)
    (hexp : ∀ v : V, h ≤ (cloudGraph G cloudEdges v).edgeExpansion) :
    h * ((chargedOccurrences G σ').card : ℝ) ≤
      2 * ((prep1 G cloudEdges).unsatCount σ' : ℝ) := by
  have hcharged :
      ((chargedOccurrences G σ').card : ℝ) ≤
        ∑ v : V, ((badDartsInCloud G σ' v).card : ℝ) := by
    exact_mod_cast chargedOccurrences_card_le_sum_badDarts G σ'
  have hlocal :
      h * (∑ v : V, ((badDartsInCloud G σ' v).card : ℝ)) ≤
        ∑ v : V, 2 * ((cloudGraph G cloudEdges v).unsatCount (cloudAssign G σ' v) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro v _
    exact h_mul_badDartsInCloud_card_le_two_cloudUnsat G cloudEdges σ' v (hexp v)
  have hsum :
      (∑ v : V, ((cloudGraph G cloudEdges v).unsatCount (cloudAssign G σ' v) : ℝ)) =
        (Multiset.card ((prep1IntraEdges G cloudEdges).filter
          (fun e => ¬ SatisfiesEdge σ' e)) : ℝ) := by
    exact_mod_cast sum_cloudGraph_unsatCount_eq_prep1IntraUnsat G cloudEdges σ'
  have hintra :
      (Multiset.card ((prep1IntraEdges G cloudEdges).filter
        (fun e => ¬ SatisfiesEdge σ' e)) : ℝ) ≤
        ((prep1 G cloudEdges).unsatCount σ' : ℝ) := by
    exact_mod_cast card_prep1IntraUnsat_le_unsatCount G cloudEdges σ'
  calc
    h * ((chargedOccurrences G σ').card : ℝ)
        ≤ h * (∑ v : V, ((badDartsInCloud G σ' v).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hcharged hh
    _ ≤ ∑ v : V, 2 * ((cloudGraph G cloudEdges v).unsatCount (cloudAssign G σ' v) : ℝ) :=
          hlocal
    _ = 2 * (∑ v : V,
          ((cloudGraph G cloudEdges v).unsatCount (cloudAssign G σ' v) : ℝ)) := by
          rw [Finset.mul_sum]
    _ = 2 * (Multiset.card ((prep1IntraEdges G cloudEdges).filter
          (fun e => ¬ SatisfiesEdge σ' e)) : ℝ) := by
          rw [hsum]
    _ ≤ 2 * ((prep1 G cloudEdges).unsatCount σ' : ℝ) :=
          mul_le_mul_of_nonneg_left hintra (by norm_num)

/-- Aggregate routed cloud-expansion estimate with conditional per-cloud
expansion.  Expansion is requested only for clouds of size at least two; the
one-cloud proof shows smaller clouds have no non-plurality contribution. -/
theorem h_mul_chargedOccurrences_card_le_two_prep1_unsat_of_conditionalExpansion
    (G : ConstraintGraph V S) (cloudEdges : CloudEdges G)
    (σ' : Assignment (CloudVertex G) S) {h : ℝ} (hh : 0 ≤ h)
    (hexp : ∀ v : V, 2 ≤ Fintype.card (MultisetPowering.OutgoingDart G v) →
      h ≤ (cloudGraph G cloudEdges v).edgeExpansion) :
    h * ((chargedOccurrences G σ').card : ℝ) ≤
      2 * ((prep1 G cloudEdges).unsatCount σ' : ℝ) := by
  have hcharged :
      ((chargedOccurrences G σ').card : ℝ) ≤
        ∑ v : V, ((badDartsInCloud G σ' v).card : ℝ) := by
    exact_mod_cast chargedOccurrences_card_le_sum_badDarts G σ'
  have hlocal :
      h * (∑ v : V, ((badDartsInCloud G σ' v).card : ℝ)) ≤
        ∑ v : V, 2 * ((cloudGraph G cloudEdges v).unsatCount (cloudAssign G σ' v) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro v _
    exact h_mul_badDartsInCloud_card_le_two_cloudUnsat_of_conditionalExpansion
      G cloudEdges σ' v (hexp v)
  have hsum :
      (∑ v : V, ((cloudGraph G cloudEdges v).unsatCount (cloudAssign G σ' v) : ℝ)) =
        (Multiset.card ((prep1IntraEdges G cloudEdges).filter
          (fun e => ¬ SatisfiesEdge σ' e)) : ℝ) := by
    exact_mod_cast sum_cloudGraph_unsatCount_eq_prep1IntraUnsat G cloudEdges σ'
  have hintra :
      (Multiset.card ((prep1IntraEdges G cloudEdges).filter
        (fun e => ¬ SatisfiesEdge σ' e)) : ℝ) ≤
        ((prep1 G cloudEdges).unsatCount σ' : ℝ) := by
    exact_mod_cast card_prep1IntraUnsat_le_unsatCount G cloudEdges σ'
  calc
    h * ((chargedOccurrences G σ').card : ℝ)
        ≤ h * (∑ v : V, ((badDartsInCloud G σ' v).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hcharged hh
    _ ≤ ∑ v : V, 2 * ((cloudGraph G cloudEdges v).unsatCount (cloudAssign G σ' v) : ℝ) :=
          hlocal
    _ = 2 * (∑ v : V,
          ((cloudGraph G cloudEdges v).unsatCount (cloudAssign G σ' v) : ℝ)) := by
          rw [Finset.mul_sum]
    _ = 2 * (Multiset.card ((prep1IntraEdges G cloudEdges).filter
          (fun e => ¬ SatisfiesEdge σ' e)) : ℝ) := by
          rw [hsum]
    _ ≤ 2 * ((prep1 G cloudEdges).unsatCount σ' : ℝ) :=
          mul_le_mul_of_nonneg_left hintra (by norm_num)

/-- Integer form of the routed cloud-expansion estimate: choose any natural
`K` with `2 ≤ h*K`, and charged occurrences are bounded by `K` times the
rejected routed edge count. -/
theorem chargedOccurrences_card_le_K_mul_unsat_of_cloudExpansion
    (G : ConstraintGraph V S) (cloudEdges : CloudEdges G)
    (K : ℕ) {h : ℝ} (hh : 0 < h) (hK : (2 : ℝ) ≤ h * (K : ℝ))
    (hexp : ∀ v : V, h ≤ (cloudGraph G cloudEdges v).edgeExpansion)
    (σ' : Assignment (CloudVertex G) S) :
    Multiset.card ((Finset.univ : Finset (MultisetPowering.Occ G)).val.filter
      (fun r => disagreeCharged G σ' r)) ≤
      K * (prep1 G cloudEdges).unsatCount σ' := by
  rw [← chargedOccurrences_card_eq G σ']
  have hmain := h_mul_chargedOccurrences_card_le_two_prep1_unsat
    G cloudEdges σ' hh.le hexp
  have hright :
      2 * ((prep1 G cloudEdges).unsatCount σ' : ℝ) ≤
        h * ((K * (prep1 G cloudEdges).unsatCount σ' : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    nlinarith [hK, Nat.cast_nonneg (α := ℝ) K,
      Nat.cast_nonneg (α := ℝ) ((prep1 G cloudEdges).unsatCount σ')]
  have hmul :
      h * ((chargedOccurrences G σ').card : ℝ) ≤
        h * ((K * (prep1 G cloudEdges).unsatCount σ' : ℕ) : ℝ) :=
    le_trans hmain hright
  have hcard :
      ((chargedOccurrences G σ').card : ℝ) ≤
        ((K * (prep1 G cloudEdges).unsatCount σ' : ℕ) : ℝ) :=
    le_of_mul_le_mul_left hmul hh
  exact_mod_cast hcard

/-- Integer routed cloud-expansion estimate with conditional per-cloud
expansion. -/
theorem chargedOccurrences_card_le_K_mul_unsat_of_conditionalCloudExpansion
    (G : ConstraintGraph V S) (cloudEdges : CloudEdges G)
    (K : ℕ) {h : ℝ} (hh : 0 < h) (hK : (2 : ℝ) ≤ h * (K : ℝ))
    (hexp : ∀ v : V, 2 ≤ Fintype.card (MultisetPowering.OutgoingDart G v) →
      h ≤ (cloudGraph G cloudEdges v).edgeExpansion)
    (σ' : Assignment (CloudVertex G) S) :
    Multiset.card ((Finset.univ : Finset (MultisetPowering.Occ G)).val.filter
      (fun r => disagreeCharged G σ' r)) ≤
      K * (prep1 G cloudEdges).unsatCount σ' := by
  rw [← chargedOccurrences_card_eq G σ']
  have hmain := h_mul_chargedOccurrences_card_le_two_prep1_unsat_of_conditionalExpansion
    G cloudEdges σ' hh.le hexp
  have hright :
      2 * ((prep1 G cloudEdges).unsatCount σ' : ℝ) ≤
        h * ((K * (prep1 G cloudEdges).unsatCount σ' : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    nlinarith [hK, Nat.cast_nonneg (α := ℝ) K,
      Nat.cast_nonneg (α := ℝ) ((prep1 G cloudEdges).unsatCount σ')]
  have hmul :
      h * ((chargedOccurrences G σ').card : ℝ) ≤
        h * ((K * (prep1 G cloudEdges).unsatCount σ' : ℕ) : ℝ) :=
    le_trans hmain hright
  have hcard :
      ((chargedOccurrences G σ').card : ℝ) ≤
        ((K * (prep1 G cloudEdges).unsatCount σ' : ℕ) : ℝ) :=
    le_of_mul_le_mul_left hmul hh
  exact_mod_cast hcard

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S] in
/-- Filtering occurrence indices by an edge predicate has the same cardinality
as filtering the original edge multiset by that predicate. -/
theorem card_occ_filter_eq (G : ConstraintGraph V S)
    (p : ConstraintEdge V S → Prop) [DecidablePred p] :
    Multiset.card ((Finset.univ : Finset (MultisetPowering.Occ G)).val.filter
        (fun r => p (MultisetPowering.occAt G r))) =
      Multiset.card (G.edges.filter p) := by
  rw [← Finset.filter_val
    (s := (Finset.univ : Finset (MultisetPowering.Occ G)))
    (p := fun r => p (MultisetPowering.occAt G r)), ← Finset.card_def]
  rw [← MultisetPowering.card_occ_subtype (G := G) (p := p)]
  rw [Fintype.card_subtype]

omit [Fintype V] in
/-- Occurrence-level charging partition: every original occurrence rejected by
the plurality assignment is counted either as a rejected routed inter edge or as
a disagree-charged occurrence. -/
theorem prep1_charging_occurrences (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) :
    Multiset.card ((Finset.univ : Finset (MultisetPowering.Occ G)).val.filter
        (fun r => ¬ SatisfiesEdge (pluralityAssign G σ') (MultisetPowering.occAt G r))) ≤
      Multiset.card ((Finset.univ : Finset (MultisetPowering.Occ G)).val.filter
        (fun r => interRerouteUnsat G σ' r)) +
        Multiset.card ((Finset.univ : Finset (MultisetPowering.Occ G)).val.filter
          (fun r => disagreeCharged G σ' r)) := by
  let allOcc := (Finset.univ : Finset (MultisetPowering.Occ G)).val
  have hpart :
      allOcc.filter
          (fun r => ¬ SatisfiesEdge (pluralityAssign G σ') (MultisetPowering.occAt G r)) =
        (allOcc.filter
          (fun r => ¬ SatisfiesEdge (pluralityAssign G σ') (MultisetPowering.occAt G r))).filter
            (fun r => interRerouteUnsat G σ' r) +
        (allOcc.filter
          (fun r => ¬ SatisfiesEdge (pluralityAssign G σ') (MultisetPowering.occAt G r))).filter
            (fun r => ¬ interRerouteUnsat G σ' r) :=
    (Multiset.filter_add_not _ _).symm
  change Multiset.card (allOcc.filter
        (fun r => ¬ SatisfiesEdge (pluralityAssign G σ') (MultisetPowering.occAt G r))) ≤
      Multiset.card (allOcc.filter (fun r => interRerouteUnsat G σ' r)) +
        Multiset.card (allOcc.filter (fun r => disagreeCharged G σ' r))
  rw [hpart, Multiset.card_add]
  gcongr
  · exact Multiset.filter_le _ _
  · rw [Multiset.filter_filter]
    apply le_of_eq
    apply Multiset.filter_congr
    intro r _
    unfold disagreeCharged
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

omit [Fintype V] in
/-- The occurrence-filter presentation of rejected plurality edges is exactly
`G.unsatCount` under the plurality assignment. -/
theorem unsatCount_plurality_eq_occFilter (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) :
    G.unsatCount (pluralityAssign G σ') =
      Multiset.card ((Finset.univ : Finset (MultisetPowering.Occ G)).val.filter
        (fun r => ¬ SatisfiesEdge (pluralityAssign G σ') (MultisetPowering.occAt G r))) := by
  unfold unsatCount unsatEdges
  rw [← card_occ_filter_eq (G := G)
    (p := fun e => ¬ SatisfiesEdge (pluralityAssign G σ') e)]

omit [Fintype V] in
/-- Routed aggregate charging, in the same form as `prep1_charging` of
`PCP.Dinur.Preprocess.Expander`: the plurality-unsatisfied original edge count is
bounded by rejected routed inter edges plus the residual disagree-charged occurrences. -/
theorem prep1_charging (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) :
    G.unsatCount (pluralityAssign G σ') ≤
      Multiset.card ((prep1InterEdges G).filter (fun e => ¬ SatisfiesEdge σ' e)) +
        Multiset.card ((Finset.univ : Finset (MultisetPowering.Occ G)).val.filter
          (fun r => disagreeCharged G σ' r)) := by
  rw [unsatCount_plurality_eq_occFilter, card_interUnsat_eq]
  exact prep1_charging_occurrences G σ'

/-- The plurality-unsatisfied edge count of `G` is at most the rejected-edge count of `prep₁`
plus the number of charged occurrences, since inter edges are a sub-multiset of all
`prep₁` edges. -/
theorem prep1_unsatCount_plurality_le (G : ConstraintGraph V S)
    (cloudEdges : CloudEdges G) (σ' : Assignment (CloudVertex G) S) :
    G.unsatCount (pluralityAssign G σ') ≤
      (prep1 G cloudEdges).unsatCount σ' +
        Multiset.card ((Finset.univ : Finset (MultisetPowering.Occ G)).val.filter
          (fun r => disagreeCharged G σ' r)) := by
  refine le_trans (prep1_charging G σ') ?_
  gcongr
  exact card_interUnsat_le_unsatCount G cloudEdges σ'

/-- Conditional soundness of routed `prep₁`: if for every assignment `σ'` the charged
occurrences number at most `K` times the edges of `prep₁` rejected by `σ'`, then
`(|E(G)| / |E(prep₁)|) / (K + 1) · UNSAT(G) ≤ UNSAT(prep₁)`. -/
theorem prep1_soundness (G : ConstraintGraph V S) (cloudEdges : CloudEdges G)
    (K : ℕ)
    (hexp : ∀ σ' : Assignment (CloudVertex G) S,
      Multiset.card ((Finset.univ : Finset (MultisetPowering.Occ G)).val.filter
        (fun r => disagreeCharged G σ' r)) ≤
        K * (prep1 G cloudEdges).unsatCount σ') :
    ((G.numEdges : ℝ) / ((prep1 G cloudEdges).numEdges : ℝ)) / ((K : ℝ) + 1) * G.UNSAT
      ≤ (prep1 G cloudEdges).UNSAT := by
  obtain ⟨σ', hσ'⟩ := (prep1 G cloudEdges).exists_unsatFracOn_eq_UNSAT
  set σ : Assignment V S := pluralityAssign G σ' with hσdef
  have hcomb : (G.unsatCount σ : ℝ) ≤
      ((K : ℝ) + 1) * ((prep1 G cloudEdges).unsatCount σ' : ℝ) := by
    have h1 := prep1_unsatCount_plurality_le G cloudEdges σ'
    have h2 := hexp σ'
    have hnat : G.unsatCount σ ≤ (K + 1) * (prep1 G cloudEdges).unsatCount σ' := by
      have hrw : (K + 1) * (prep1 G cloudEdges).unsatCount σ' =
          (prep1 G cloudEdges).unsatCount σ' + K * (prep1 G cloudEdges).unsatCount σ' := by
        rw [add_one_mul, Nat.add_comm]
      rw [hrw]
      exact le_trans h1 (Nat.add_le_add_left h2 _)
    exact_mod_cast hnat
  rcases Nat.eq_zero_or_pos G.numEdges with hm | hm
  · rw [hm]
    simp only [Nat.cast_zero, zero_div, zero_mul]
    exact UNSAT_nonneg _
  have hmpos : (0 : ℝ) < (G.numEdges : ℝ) := by exact_mod_cast hm
  have htot : (prep1 G cloudEdges).numEdges =
      (∑ v : V, Multiset.card (cloudEdges v)) + G.numEdges :=
    prep1_numEdges G cloudEdges
  have htot_pos : (0 : ℝ) < ((prep1 G cloudEdges).numEdges : ℝ) := by
    rw [htot]
    push_cast
    have hsum : (0 : ℝ) ≤ ∑ v : V, ((cloudEdges v).card : ℝ) := by positivity
    exact add_pos_of_nonneg_of_pos hsum hmpos
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hUNSAT_G : G.UNSAT ≤ (G.unsatCount σ : ℝ) / (G.numEdges : ℝ) :=
    UNSAT_le G σ
  rw [← hσ']
  unfold unsatFracOn
  set e : ℝ := (G.numEdges : ℝ) with he
  set p : ℝ := ((prep1 G cloudEdges).numEdges : ℝ) with hp
  set u : ℝ := ((prep1 G cloudEdges).unsatCount σ' : ℝ) with hu
  set g : ℝ := (G.unsatCount σ : ℝ) with hg
  have hcoef_nonneg : (0 : ℝ) ≤ e / p / ((K : ℝ) + 1) :=
    div_nonneg (div_nonneg hmpos.le htot_pos.le) hK1.le
  calc e / p / ((K : ℝ) + 1) * G.UNSAT
      ≤ e / p / ((K : ℝ) + 1) * (g / e) :=
        mul_le_mul_of_nonneg_left hUNSAT_G hcoef_nonneg
    _ = g / (p * ((K : ℝ) + 1)) := by
        have hene : e ≠ 0 := ne_of_gt hmpos
        have hpne : p ≠ 0 := ne_of_gt htot_pos
        have hkne : (K : ℝ) + 1 ≠ 0 := ne_of_gt hK1
        field_simp
    _ ≤ (((K : ℝ) + 1) * u) / (p * ((K : ℝ) + 1)) :=
        div_le_div_of_nonneg_right hcomb (by positivity)
    _ = u / p := by
        have hpne : p ≠ 0 := ne_of_gt htot_pos
        have hkne : (K : ℝ) + 1 ≠ 0 := ne_of_gt hK1
        field_simp

/-- Soundness of routed `prep₁` from per-cloud edge expansion (Lemma 4.1 of Dinur's paper):
if every cloud graph has edge expansion at least `h > 0` and `K` is a natural number with
`2 ≤ h*K`, then `(|E(G)| / |E(prep₁)|) / (K + 1) · UNSAT(G) ≤ UNSAT(prep₁)`. -/
theorem prep1_soundness_of_cloudExpansion (G : ConstraintGraph V S)
    (cloudEdges : CloudEdges G) (K : ℕ) {h : ℝ} (hh : 0 < h)
    (hK : (2 : ℝ) ≤ h * (K : ℝ))
    (hexp : ∀ v : V, h ≤ (cloudGraph G cloudEdges v).edgeExpansion) :
    ((G.numEdges : ℝ) / ((prep1 G cloudEdges).numEdges : ℝ)) / ((K : ℝ) + 1) * G.UNSAT
      ≤ (prep1 G cloudEdges).UNSAT := by
  exact prep1_soundness G cloudEdges K
    (chargedOccurrences_card_le_K_mul_unsat_of_cloudExpansion G cloudEdges K hh hK hexp)

/-- Soundness of routed `prep₁` (Lemma 4.1 of Dinur's paper) when edge expansion at least
`h` is assumed only for clouds with at least two darts. Smaller clouds have no
non-plurality symbol class, so they need no expansion bound. -/
theorem prep1_soundness_of_conditionalCloudExpansion (G : ConstraintGraph V S)
    (cloudEdges : CloudEdges G) (K : ℕ) {h : ℝ} (hh : 0 < h)
    (hK : (2 : ℝ) ≤ h * (K : ℝ))
    (hexp : ∀ v : V, 2 ≤ Fintype.card (MultisetPowering.OutgoingDart G v) →
      h ≤ (cloudGraph G cloudEdges v).edgeExpansion) :
    ((G.numEdges : ℝ) / ((prep1 G cloudEdges).numEdges : ℝ)) / ((K : ℝ) + 1) * G.UNSAT
      ≤ (prep1 G cloudEdges).UNSAT := by
  exact prep1_soundness G cloudEdges K
    (chargedOccurrences_card_le_K_mul_unsat_of_conditionalCloudExpansion
      G cloudEdges K hh hK hexp)

end Soundness

end RoutedPrep1
end ConstraintGraph
end
end PCP.Dinur
