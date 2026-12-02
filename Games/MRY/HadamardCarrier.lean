import Games.MRY.ConstraintGraphBridge

/-!
# The completed occurrence-local Hadamard carrier

In the contrived powering example of the appendix of Moshkovitz–Ramnarayan–Yuen (MRY), each
assignment-tester gadget is replaced by its complete supported carrier before powering. The module
`PCP.Dinur.MainStep.HadamardLongCodeLocal` supplies the balanced Hadamard gadget of one edge
occurrence and its constant rejection bound. This file carries out the completion step for those
gadgets: one complete block per edge occurrence, on the vertex type restricted to the union of
the gadget supports, followed by the regularization `mryRegularize`. The main results are that
satisfiability of the two-step power implies satisfiability of the source graph
(`hadamardOccurrenceSupportRegularizedCompleteCompose_power_satisfiable_implies_source_satisfiable`)
and the quantitative bound
`hadamardOccurrenceSupportRegularizedCompleteCompose_source_UNSAT_le_constant_mul_power_UNSAT`,
with its edge-game form
`edgeGame_hadamardOccurrenceSupport_source_value_le_constant_mul_power_UNSAT`.
-/

namespace Games.MRY
open Probability

open PCP
open PCP.Dinur
open PCP.Dinur.ConstraintGraph
open PCP.Dinur.ConstraintGraph.MultisetPowering
open PCP.Dinur.LongCode

noncomputable section

universe u v

variable {V : Type u} {S : Type v}
variable [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable [Nonempty S]

/-! ## Support-restricted complete gadgets -/

/-- The union of the vertices used by the occurrence-local balanced gadgets. -/
noncomputable def hadamardOccurrenceSupport (G : ConstraintGraph V S) :
    Finset (OccHadGVar G) := by
  classical
  exact Finset.univ.filter
    (fun x => ∃ r : Occ G,
      x ∈ supportVertices (occHadBalancedGadgetGraph G r))

/-- The vertex type of the completed carrier: the occurrence-local variables in
`hadamardOccurrenceSupport G`. -/
abbrev hadamardOccurrenceSupportVertex (G : ConstraintGraph V S) :=
  {x : OccHadGVar G // x ∈ hadamardOccurrenceSupport G}

/-- The supported vertices of one occurrence-local Hadamard gadget. -/
abbrev hadamardOccurrenceLocalVertex (G : ConstraintGraph V S) (r : Occ G) :=
  {x : hadamardOccurrenceSupportVertex G //
    x.1 ∈ supportVertices (occHadBalancedGadgetGraph G r)}

/-- The complete supported carrier for one source-edge occurrence.  Its relation is the
intersection of all raw relations at each ordered endpoint pair. -/
noncomputable def hadamardOccurrenceSupportCompletedGadget
    (G : ConstraintGraph V S) (r : Occ G) :
    ConstraintGraph (hadamardOccurrenceSupportVertex G) (Fin 8) where
  edges :=
    ((Finset.univ : Finset (hadamardOccurrenceLocalVertex G r)).product
      (Finset.univ : Finset (hadamardOccurrenceLocalVertex G r))).val.map
      (fun p =>
        { fst := p.1.1, snd := p.2.1,
          rel := completeCarrierRel (occHadBalancedGadgetGraph G r)
            p.1.1.1 p.2.1.1 })

/-- The completed occurrence-local Hadamard composition, with one complete gadget block per
source-edge occurrence. -/
noncomputable def hadamardOccurrenceSupportCompleteCompose
    (G : ConstraintGraph V S) :
    ConstraintGraph (hadamardOccurrenceSupportVertex G) (Fin 8) where
  edges :=
    (Finset.univ : Finset (Occ G)).val.bind
      (fun r => (hadamardOccurrenceSupportCompletedGadget G r).edges)

/-- Restrict a raw occurrence-local proof to the supported carrier. -/
def hadamardOccurrenceSupportRestrictAssignment
    (G : ConstraintGraph V S)
    (σ : Assignment (OccHadGVar G) (Fin 8)) :
    Assignment (hadamardOccurrenceSupportVertex G) (Fin 8) :=
  fun x => σ x.1

/-- Extend a supported-carrier proof to all occurrence-local variables, by `0` outside the
support. -/
def hadamardOccurrenceSupportExtendAssignment
    (G : ConstraintGraph V S)
    (τ : Assignment (hadamardOccurrenceSupportVertex G) (Fin 8)) :
    Assignment (OccHadGVar G) (Fin 8) :=
  fun x => if h : x ∈ hadamardOccurrenceSupport G then τ ⟨x, h⟩ else 0

/-! ## Constant local support model -/

/-- A fixed-alphabet model for the two endpoint `X` blocks and the three local
Hadamard gadget branches of one occurrence. -/
abbrev hadamardOccurrenceLocalVarModel (S : Type*) [Fintype S] [DecidableEq S] :=
  (HadCoord S ⊕ HadCoord S) ⊕
    (LongCodeInput (sHadE S) ⊕
      (BCoin (sHadE S) ⊕
        (Fin (sHadE S) × LongCodeInput (sHadE S))))

/-- Map the fixed local model into the variables used by one occurrence gadget. -/
noncomputable def hadamardOccurrenceLocalVarMap
    (G : ConstraintGraph V S) (r : Occ G) :
    hadamardOccurrenceLocalVarModel S → OccHadGVar G
  | Sum.inl (Sum.inl q) => OccHadGVar.X (occHadEdge G r).fst q
  | Sum.inl (Sum.inr q) => OccHadGVar.X (occHadEdge G r).snd q
  | Sum.inr (Sum.inl f) => OccHadGVar.L r f
  | Sum.inr (Sum.inr (Sum.inl c)) => OccHadGVar.ZT r c
  | Sum.inr (Sum.inr (Sum.inr p)) => OccHadGVar.ZP r p

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- Every raw balanced gadget edge has both endpoints in the fixed local model. -/
theorem hadamardOccurrenceGadget_edge_endpoints_mem_localVarImage
    (G : ConstraintGraph V S) (r : Occ G)
    {e : ConstraintEdge (OccHadGVar G) (Fin 8)}
    (he : e ∈ (occHadBalancedGadgetGraph G r).edges) :
    e.fst ∈ (Finset.univ : Finset (hadamardOccurrenceLocalVarModel S)).image
        (hadamardOccurrenceLocalVarMap G r) ∧
      e.snd ∈ (Finset.univ : Finset (hadamardOccurrenceLocalVarModel S)).image
        (hadamardOccurrenceLocalVarMap G r) := by
  simp only [occHadBalancedGadgetGraph, Multiset.mem_add] at he
  rcases he with (he | he) | he
  · rw [occHadBalancedTEdges] at he
    have hbase : e ∈ occHadTEdges G r := mem_of_mem_replicateMultiset he
    rw [occHadTEdges, Multiset.mem_map] at hbase
    obtain ⟨⟨c, j⟩, _, rfl⟩ := hbase
    fin_cases j
    · constructor
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inr (Sum.inl c)), Finset.mem_univ _, ?_⟩
        rfl
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inl
              (rep (hadPsiE (occHadEdge G r).rel) (bLoc c 0))),
            Finset.mem_univ _, ?_⟩
        rfl
    · constructor
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inr (Sum.inl c)), Finset.mem_univ _, ?_⟩
        rfl
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inl
              (rep (hadPsiE (occHadEdge G r).rel) (bLoc c 1))),
            Finset.mem_univ _, ?_⟩
        rfl
    · constructor
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inr (Sum.inl c)), Finset.mem_univ _, ?_⟩
        rfl
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inl
              (rep (hadPsiE (occHadEdge G r).rel) (bLoc c 2))),
            Finset.mem_univ _, ?_⟩
        rfl
  · rw [occHadBalancedPEdges] at he
    have hbase : e ∈ occHadPEdges G r := mem_of_mem_replicateMultiset he
    rw [occHadPEdges, Multiset.mem_map] at hbase
    obtain ⟨⟨⟨i, f⟩, j⟩, _, rfl⟩ := hbase
    fin_cases j
    · constructor
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inr (Sum.inr (i, f))), Finset.mem_univ _, ?_⟩
        rfl
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inl (rep (hadPsiE (occHadEdge G r).rel) f)),
            Finset.mem_univ _, ?_⟩
        rfl
    · constructor
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inr (Sum.inr (i, f))), Finset.mem_univ _, ?_⟩
        rfl
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inl
              (rep (hadPsiE (occHadEdge G r).rel) (addBasis i f))),
            Finset.mem_univ _, ?_⟩
        rfl
    · constructor
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inr (Sum.inr (i, f))), Finset.mem_univ _, ?_⟩
        rfl
      · rcases h : (hadCoordEquiv S).symm i with q | q
        · refine Finset.mem_image.mpr
            ⟨Sum.inl (Sum.inl q), Finset.mem_univ _, ?_⟩
          simp [occHadPEdge, occHadXVar, h, hadamardOccurrenceLocalVarMap]
        · refine Finset.mem_image.mpr
            ⟨Sum.inl (Sum.inr q), Finset.mem_univ _, ?_⟩
          simp [occHadPEdge, occHadXVar, h, hadamardOccurrenceLocalVarMap]
  · rw [occHadBalancedWEdges] at he
    have hw : e = occHadWEdge G r := Multiset.eq_of_mem_replicate he
    subst hw
    constructor <;>
      refine Finset.mem_image.mpr
        ⟨Sum.inl (Sum.inl (Classical.arbitrary (HadCoord S))),
          Finset.mem_univ _, ?_⟩
    · simp [occHadWEdge, hadamardOccurrenceLocalVarMap]
    · simp [occHadWEdge, hadamardOccurrenceLocalVarMap]

omit [DecidableEq V] [Nonempty S] in
/-- Every supported raw gadget vertex is in the fixed local model image. -/
theorem hadamardOccurrenceGadget_support_mem_localVarImage
    (G : ConstraintGraph V S) (r : Occ G) {x : OccHadGVar G}
    (hx : x ∈ supportVertices (occHadBalancedGadgetGraph G r)) :
    x ∈ (Finset.univ : Finset (hadamardOccurrenceLocalVarModel S)).image
      (hadamardOccurrenceLocalVarMap G r) := by
  unfold supportVertices at hx
  obtain ⟨_, ⟨e, he, hxe⟩⟩ := Finset.mem_filter.mp hx
  rcases hxe with hxe | hxe
  · subst x
    exact (hadamardOccurrenceGadget_edge_endpoints_mem_localVarImage G r he).1
  · subst x
    exact (hadamardOccurrenceGadget_edge_endpoints_mem_localVarImage G r he).2

omit [DecidableEq V] [Nonempty S] in
/-- The supported vertices of one completed occurrence gadget have an
alphabet-only cardinality bound. -/
theorem hadamardOccurrenceGadget_support_card_le_localVarModel_card
    (G : ConstraintGraph V S) (r : Occ G) :
    (supportVertices (occHadBalancedGadgetGraph G r)).card ≤
      Fintype.card (hadamardOccurrenceLocalVarModel S) := by
  calc
    (supportVertices (occHadBalancedGadgetGraph G r)).card ≤
        ((Finset.univ : Finset (hadamardOccurrenceLocalVarModel S)).image
          (hadamardOccurrenceLocalVarMap G r)).card := by
      apply Finset.card_le_card
      intro x hx
      exact hadamardOccurrenceGadget_support_mem_localVarImage G r hx
    _ ≤ (Finset.univ : Finset (hadamardOccurrenceLocalVarModel S)).card :=
      Finset.card_image_le
    _ = Fintype.card (hadamardOccurrenceLocalVarModel S) := Finset.card_univ

/-- Forgetting the global-support proof identifies the local carrier with the
support subtype of the raw occurrence gadget. -/
noncomputable def hadamardOccurrenceLocalVertexEquiv
    (G : ConstraintGraph V S) (r : Occ G) :
    hadamardOccurrenceLocalVertex G r ≃
      {x : OccHadGVar G // x ∈ supportVertices (occHadBalancedGadgetGraph G r)} where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x :=
    ⟨⟨x.1, by
        unfold hadamardOccurrenceSupport
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨r, x.2⟩⟩⟩, x.2⟩
  left_inv x := rfl
  right_inv x := rfl

omit [DecidableEq V] [Nonempty S] in
/-- The local carrier used by one completed occurrence gadget has an
alphabet-only cardinality bound. -/
theorem hadamardOccurrenceLocalVertex_card_le_localVarModel_card
    (G : ConstraintGraph V S) (r : Occ G) :
    (Finset.univ : Finset (hadamardOccurrenceLocalVertex G r)).card ≤
      Fintype.card (hadamardOccurrenceLocalVarModel S) := by
  rw [Finset.card_univ]
  calc
    Fintype.card (hadamardOccurrenceLocalVertex G r) =
        Fintype.card {x : OccHadGVar G //
          x ∈ supportVertices (occHadBalancedGadgetGraph G r)} :=
      Fintype.card_congr (hadamardOccurrenceLocalVertexEquiv G r)
    _ = (supportVertices (occHadBalancedGadgetGraph G r)).card := by
      simp
    _ ≤ Fintype.card (hadamardOccurrenceLocalVarModel S) :=
      hadamardOccurrenceGadget_support_card_le_localVarModel_card G r

/-! ## Exact carrier facts -/

omit [DecidableEq V] [Nonempty S] in
/-- One completed occurrence block contains one edge for every ordered pair of supported
local vertices. -/
theorem hadamardOccurrenceSupportCompletedGadget_numEdges
    (G : ConstraintGraph V S) (r : Occ G) :
    (hadamardOccurrenceSupportCompletedGadget G r).numEdges =
      (Finset.univ : Finset (hadamardOccurrenceLocalVertex G r)).card ^ 2 := by
  unfold hadamardOccurrenceSupportCompletedGadget ConstraintGraph.numEdges
  rw [Multiset.card_map]
  simp [pow_two]

omit [DecidableEq V] [Nonempty S] in
theorem hadamardOccurrenceSupportCompleteCompose_numEdges
    (G : ConstraintGraph V S) :
    (hadamardOccurrenceSupportCompleteCompose G).numEdges =
      ((Finset.univ : Finset (Occ G)).val.map
        (fun r => (Finset.univ : Finset (hadamardOccurrenceLocalVertex G r)).card ^ 2)).sum := by
  unfold hadamardOccurrenceSupportCompleteCompose ConstraintGraph.numEdges
  rw [Multiset.card_bind]
  have hmap :
      (Finset.univ : Finset (Occ G)).val.map
          (Multiset.card ∘
            fun r => (hadamardOccurrenceSupportCompletedGadget G r).edges) =
        (Finset.univ : Finset (Occ G)).val.map
          (fun r => (Finset.univ : Finset (hadamardOccurrenceLocalVertex G r)).card ^ 2) := by
    apply Multiset.map_congr rfl
    intro r _
    exact hadamardOccurrenceSupportCompletedGadget_numEdges G r
  rw [hmap]

omit [DecidableEq V] [Nonempty S] in
/-- Every ordered pair of supported local vertices occurs in the completed gadget. -/
theorem hadamardOccurrenceSupportCompletedGadget_has_all_local_edges
    (G : ConstraintGraph V S) (r : Occ G)
    (x y : hadamardOccurrenceLocalVertex G r) :
    ∃ e ∈ (hadamardOccurrenceSupportCompletedGadget G r).edges,
      e.fst = x.1 ∧ e.snd = y.1 := by
  let e : ConstraintEdge (hadamardOccurrenceSupportVertex G) (Fin 8) :=
    { fst := x.1, snd := y.1,
      rel := completeCarrierRel (occHadBalancedGadgetGraph G r) x.1.1 y.1.1 }
  refine ⟨e, ?_, rfl, rfl⟩
  unfold hadamardOccurrenceSupportCompletedGadget
  exact Multiset.mem_map.mpr
    ⟨(x, y),
      Finset.mem_val.mpr
        (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩),
      rfl⟩

omit [DecidableEq V] [Nonempty S] in
theorem hadamardOccurrenceSupportCompletedGadget_satisfies_of_raw
    (G : ConstraintGraph V S) (r : Occ G)
    (σ : Assignment (OccHadGVar G) (Fin 8))
    (hsat : (occHadBalancedGadgetGraph G r).Satisfies σ) :
    (hadamardOccurrenceSupportCompletedGadget G r).Satisfies
      (hadamardOccurrenceSupportRestrictAssignment G σ) := by
  intro c hc
  unfold hadamardOccurrenceSupportCompletedGadget at hc
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hc
  have hrel :
      (σ p.1.1.1, σ p.2.1.1) ∈
        completeCarrierRel (occHadBalancedGadgetGraph G r) p.1.1.1 p.2.1.1 := by
    unfold completeCarrierRel
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro e he hfst hsnd
    have heSat := hsat e he
    simpa [SatisfiesEdge, hfst, hsnd] using heSat
  simpa [SatisfiesEdge, hadamardOccurrenceSupportRestrictAssignment] using hrel

omit [DecidableEq V] [Nonempty S] in
theorem hadamardOccurrenceSupportRaw_satisfies_of_completed
    (G : ConstraintGraph V S) (r : Occ G)
    (τ : Assignment (hadamardOccurrenceSupportVertex G) (Fin 8))
    (hsat : (hadamardOccurrenceSupportCompletedGadget G r).Satisfies τ) :
    (occHadBalancedGadgetGraph G r).Satisfies
      (hadamardOccurrenceSupportExtendAssignment G τ) := by
  intro e he
  have hfst := mem_supportVertices_fst (occHadBalancedGadgetGraph G r) e he
  have hsnd := mem_supportVertices_snd (occHadBalancedGadgetGraph G r) e he
  have hglobalfst : e.fst ∈ hadamardOccurrenceSupport G := by
    unfold hadamardOccurrenceSupport
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, ⟨r, hfst⟩⟩
  have hglobalsnd : e.snd ∈ hadamardOccurrenceSupport G := by
    unfold hadamardOccurrenceSupport
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, ⟨r, hsnd⟩⟩
  let xf : hadamardOccurrenceLocalVertex G r :=
    ⟨⟨e.fst, hglobalfst⟩, hfst⟩
  let xs : hadamardOccurrenceLocalVertex G r :=
    ⟨⟨e.snd, hglobalsnd⟩, hsnd⟩
  have hecomp :
      ({ fst := xf.1, snd := xs.1,
          rel := completeCarrierRel (occHadBalancedGadgetGraph G r) e.fst e.snd } :
        ConstraintEdge (hadamardOccurrenceSupportVertex G) (Fin 8)) ∈
      (hadamardOccurrenceSupportCompletedGadget G r).edges := by
    unfold hadamardOccurrenceSupportCompletedGadget
    exact Multiset.mem_map.mpr
      ⟨(xf, xs),
        Finset.mem_val.mpr
          (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩),
        rfl⟩
  have hpair :
      (τ xf.1, τ xs.1) ∈
        completeCarrierRel (occHadBalancedGadgetGraph G r) e.fst e.snd := by
    simpa [SatisfiesEdge] using hsat _ hecomp
  have hpairFiltered := Finset.mem_filter.mp hpair
  simpa [SatisfiesEdge, hadamardOccurrenceSupportExtendAssignment, hglobalfst,
    hglobalsnd, xf, xs] using hpairFiltered.2 e he rfl rfl

omit [DecidableEq V] [Nonempty S] in
/-- The raw balanced gadget of an occurrence is satisfiable iff its completed gadget is. -/
theorem hadamardOccurrenceSupportCompletedGadget_satisfiable_iff
    (G : ConstraintGraph V S) (r : Occ G) :
    (occHadBalancedGadgetGraph G r).Satisfiable ↔
      (hadamardOccurrenceSupportCompletedGadget G r).Satisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨hadamardOccurrenceSupportRestrictAssignment G σ,
      hadamardOccurrenceSupportCompletedGadget_satisfies_of_raw G r σ hσ⟩
  · rintro ⟨τ, hτ⟩
    exact ⟨hadamardOccurrenceSupportExtendAssignment G τ,
      hadamardOccurrenceSupportRaw_satisfies_of_completed G r τ hτ⟩

omit [DecidableEq V] [Nonempty S] in
/-- A supported shared Hadamard coordinate can occur only in source-edge
incidences at its source vertex. -/
theorem hadamardOccurrenceSupport_x_mem_endpoint
    (G : ConstraintGraph V S) (r : Occ G) (w : V) (q : HadCoord S)
    (hx : OccHadGVar.X w q ∈
      supportVertices (occHadBalancedGadgetGraph G r)) :
    (occAt G r).fst = w ∨ (occAt G r).snd = w := by
  have himage := hadamardOccurrenceGadget_support_mem_localVarImage G r hx
  obtain ⟨m, hm, hxm⟩ := Finset.mem_image.mp himage
  cases m with
  | inl m =>
      cases m with
      | inl q' =>
          simp [hadamardOccurrenceLocalVarMap] at hxm
          exact Or.inl hxm.1
      | inr q' =>
          simp [hadamardOccurrenceLocalVarMap] at hxm
          exact Or.inr hxm.1
  | inr m =>
      cases m with
      | inl f => simp [hadamardOccurrenceLocalVarMap] at hxm
      | inr m =>
          cases m with
          | inl c => simp [hadamardOccurrenceLocalVarMap] at hxm
          | inr p => simp [hadamardOccurrenceLocalVarMap] at hxm

omit [DecidableEq V] [Nonempty S] in
/-- An occurrence-local Hadamard variable cannot be supported by two different
source-edge occurrences. -/
theorem hadamardOccurrenceSupport_local_mem_same_occurrence
    (G : ConstraintGraph V S) {r r' : Occ G}
    {x : OccHadGVar G}
    (hx : x ∈ supportVertices (occHadBalancedGadgetGraph G r'))
    (hshape :
      (∃ f, x = OccHadGVar.L r f) ∨
        (∃ c, x = OccHadGVar.ZT r c) ∨
        (∃ p, x = OccHadGVar.ZP r p)) :
    r' = r := by
  obtain ⟨m, hm, hxm⟩ :=
    Finset.mem_image.mp (hadamardOccurrenceGadget_support_mem_localVarImage G r' hx)
  rcases hshape with ⟨f, rfl⟩ | ⟨c, rfl⟩ | ⟨p, rfl⟩
  · cases m with
    | inl m => cases m with
      | inl q => simp [hadamardOccurrenceLocalVarMap] at hxm
      | inr q => simp [hadamardOccurrenceLocalVarMap] at hxm
    | inr m => cases m with
      | inl f' =>
          simp [hadamardOccurrenceLocalVarMap] at hxm
          exact hxm.1
      | inr m => cases m with
        | inl c => simp [hadamardOccurrenceLocalVarMap] at hxm
        | inr p => simp [hadamardOccurrenceLocalVarMap] at hxm
  · cases m with
    | inl m => cases m with
      | inl q => simp [hadamardOccurrenceLocalVarMap] at hxm
      | inr q => simp [hadamardOccurrenceLocalVarMap] at hxm
    | inr m => cases m with
      | inl f => simp [hadamardOccurrenceLocalVarMap] at hxm
      | inr m => cases m with
        | inl c' =>
            simp [hadamardOccurrenceLocalVarMap] at hxm
            exact hxm.1
        | inr p => simp [hadamardOccurrenceLocalVarMap] at hxm
  · cases m with
    | inl m => cases m with
      | inl q => simp [hadamardOccurrenceLocalVarMap] at hxm
      | inr q => simp [hadamardOccurrenceLocalVarMap] at hxm
    | inr m => cases m with
      | inl f => simp [hadamardOccurrenceLocalVarMap] at hxm
      | inr m => cases m with
        | inl c => simp [hadamardOccurrenceLocalVarMap] at hxm
        | inr p' =>
            simp [hadamardOccurrenceLocalVarMap] at hxm
            exact hxm.1

omit [DecidableEq V] [Nonempty S] in
/-- The incidence degree of one supported carrier vertex is bounded by the
sum of the complete local blocks containing it. -/
theorem hadamardOccurrenceSupportCompleteCompose_degreeOn_le
    (G : ConstraintGraph V S)
    (u : hadamardOccurrenceSupportVertex G) :
    (hadamardOccurrenceSupportCompleteCompose G).degreeOn u ≤
      2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 *
        Fintype.card {r : Occ G //
          u.1 ∈ supportVertices (occHadBalancedGadgetGraph G r)} := by
  classical
  let K : ℕ := Fintype.card (hadamardOccurrenceLocalVarModel S)
  let P : Occ G → Prop :=
    fun r => u.1 ∈ supportVertices (occHadBalancedGadgetGraph G r)
  have hfilter_fst (r : Occ G) :
      ((hadamardOccurrenceSupportCompletedGadget G r).edges.filter
        (fun e => e.fst = u)).card ≤
        if P r then K ^ 2 else 0 := by
    by_cases hr : P r
    · rw [ite_eq_left hr]
      calc
        ((hadamardOccurrenceSupportCompletedGadget G r).edges.filter
            (fun e => e.fst = u)).card ≤
            (hadamardOccurrenceSupportCompletedGadget G r).numEdges := by
              exact Multiset.card_le_card (Multiset.filter_le _ _)
        _ = (Finset.univ : Finset (hadamardOccurrenceLocalVertex G r)).card ^ 2 :=
          hadamardOccurrenceSupportCompletedGadget_numEdges G r
        _ ≤ K ^ 2 := by
          apply Nat.pow_le_pow_left
          exact hadamardOccurrenceLocalVertex_card_le_localVarModel_card G r
    · rw [ite_eq_right hr]
      have hnil :
          (hadamardOccurrenceSupportCompletedGadget G r).edges.filter
              (fun e => e.fst = u) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro e he
        obtain ⟨p, _hp, rfl⟩ := Multiset.mem_map.mp he
        intro hfst
        have hfst' : (p.1.1 : OccHadGVar G) = u.1 :=
          congrArg Subtype.val hfst
        exact hr (by simpa [P, hfst'] using p.1.2)
      rw [hnil]
      simp
  have hfilter_snd (r : Occ G) :
      ((hadamardOccurrenceSupportCompletedGadget G r).edges.filter
        (fun e => e.snd = u)).card ≤
        if P r then K ^ 2 else 0 := by
    by_cases hr : P r
    · rw [ite_eq_left hr]
      calc
        ((hadamardOccurrenceSupportCompletedGadget G r).edges.filter
            (fun e => e.snd = u)).card ≤
            (hadamardOccurrenceSupportCompletedGadget G r).numEdges := by
              exact Multiset.card_le_card (Multiset.filter_le _ _)
        _ = (Finset.univ : Finset (hadamardOccurrenceLocalVertex G r)).card ^ 2 :=
          hadamardOccurrenceSupportCompletedGadget_numEdges G r
        _ ≤ K ^ 2 := by
          apply Nat.pow_le_pow_left
          exact hadamardOccurrenceLocalVertex_card_le_localVarModel_card G r
    · rw [ite_eq_right hr]
      have hnil :
          (hadamardOccurrenceSupportCompletedGadget G r).edges.filter
              (fun e => e.snd = u) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro e he
        obtain ⟨p, _hp, rfl⟩ := Multiset.mem_map.mp he
        intro hsnd
        have hsnd' : (p.2.1 : OccHadGVar G) = u.1 :=
          congrArg Subtype.val hsnd
        exact hr (by simpa [P, hsnd'] using p.2.2)
      rw [hnil]
      simp
  have hsum :
      (∑ r : Occ G, if P r then K ^ 2 else 0) =
        K ^ 2 * Fintype.card {r : Occ G // P r} := by
    have hsum' :
        K ^ 2 * Fintype.card {r : Occ G // P r} =
          ∑ r : Occ G, if P r then K ^ 2 else 0 := by
      rw [← Finset.sum_filter]
      simp [Fintype.card_subtype]
      ring
    exact hsum'.symm
  unfold hadamardOccurrenceSupportCompleteCompose ConstraintGraph.degreeOn
  rw [Multiset.filter_bind, Multiset.card_bind]
  rw [Multiset.filter_bind, Multiset.card_bind]
  change (∑ r : Occ G,
      ((hadamardOccurrenceSupportCompletedGadget G r).edges.filter
        (fun e => e.fst = u)).card) +
      ∑ r : Occ G,
        ((hadamardOccurrenceSupportCompletedGadget G r).edges.filter
          (fun e => e.snd = u)).card ≤ _
  calc
    _ ≤ (∑ r : Occ G, if P r then K ^ 2 else 0) +
          ∑ r : Occ G, if P r then K ^ 2 else 0 := by
      exact add_le_add
        (Finset.sum_le_sum (s := Finset.univ) (fun r _ => hfilter_fst r))
        (Finset.sum_le_sum (s := Finset.univ) (fun r _ => hfilter_snd r))
    _ = 2 * K ^ 2 * Fintype.card {r : Occ G // P r} := by
      rw [hsum]
      ring
    _ = 2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 *
        Fintype.card {r : Occ G //
          u.1 ∈ supportVertices (occHadBalancedGadgetGraph G r)} := by
      rfl

omit [Nonempty S] in
/-- If `G` is `D`-regular, the maximum degree of the completed composition is at most
`2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1)`. -/
theorem hadamardOccurrenceSupportCompleteCompose_mryMaxDegree_le
    (G : ConstraintGraph V S) {D : ℕ} (hreg : G.IsRegular D) :
    mryMaxDegree (hadamardOccurrenceSupportCompleteCompose G) ≤
      2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) := by
  classical
  have hX (w : V) (q : HadCoord S) :
      Fintype.card {r : Occ G // OccHadGVar.X w q ∈
          supportVertices (occHadBalancedGadgetGraph G r)} ≤ G.degreeOn w := by
    rw [Fintype.card_subtype]
    calc
      (Finset.univ.filter (fun r : Occ G =>
          OccHadGVar.X w q ∈ supportVertices (occHadBalancedGadgetGraph G r))).card ≤
          Fintype.card {r : Occ G //
            (occAt G r).fst = w ∨ (occAt G r).snd = w} := by
        rw [Fintype.card_subtype]
        apply Finset.card_le_card
        intro r hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hadamardOccurrenceSupport_x_mem_endpoint G r w q
            (Finset.mem_filter.mp hr).2⟩
      _ ≤ G.degreeOn w := occurrenceSupport_occurrence_endpoint_count_le G w
  have hLocal {r : Occ G} {x : OccHadGVar G}
      (hshape :
        (∃ f, x = OccHadGVar.L r f) ∨
          (∃ c, x = OccHadGVar.ZT r c) ∨
          (∃ p, x = OccHadGVar.ZP r p)) :
      Fintype.card {r' : Occ G // x ∈
          supportVertices (occHadBalancedGadgetGraph G r')} ≤ 1 := by
    rw [Fintype.card_le_one_iff]
    intro a b
    apply Subtype.ext
    exact (hadamardOccurrenceSupport_local_mem_same_occurrence G a.2 hshape).trans
      (hadamardOccurrenceSupport_local_mem_same_occurrence G b.2 hshape).symm
  unfold mryMaxDegree
  apply Finset.sup_le
  intro u hu
  have hdeg := hadamardOccurrenceSupportCompleteCompose_degreeOn_le G u
  rcases u with ⟨x, hx⟩
  cases x with
  | X w q =>
      calc
        (hadamardOccurrenceSupportCompleteCompose G).degreeOn
            ⟨OccHadGVar.X w q, hx⟩ ≤
            2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 *
              Fintype.card {r : Occ G // OccHadGVar.X w q ∈
                supportVertices (occHadBalancedGadgetGraph G r)} := hdeg
        _ ≤ 2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 *
              G.degreeOn w := by
          exact Nat.mul_le_mul_left _ (hX w q)
        _ = 2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * D := by
          rw [hreg w]
        _ ≤ 2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) := by
          exact Nat.mul_le_mul_left _ (Nat.le_add_right D 1)
  | L r f =>
      calc
        (hadamardOccurrenceSupportCompleteCompose G).degreeOn
            ⟨OccHadGVar.L r f, hx⟩ ≤
            2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 *
              Fintype.card {r' : Occ G // OccHadGVar.L r f ∈
                supportVertices (occHadBalancedGadgetGraph G r')} := hdeg
        _ ≤ 2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * 1 := by
          exact Nat.mul_le_mul_left _
            (hLocal (r := r) (x := OccHadGVar.L r f) (Or.inl ⟨f, rfl⟩))
        _ ≤ 2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) := by
          apply Nat.mul_le_mul_left
          omega

  | ZT r c =>
      calc
        (hadamardOccurrenceSupportCompleteCompose G).degreeOn
            ⟨OccHadGVar.ZT r c, hx⟩ ≤
            2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 *
              Fintype.card {r' : Occ G // OccHadGVar.ZT r c ∈
                supportVertices (occHadBalancedGadgetGraph G r')} := hdeg
        _ ≤ 2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * 1 := by
          exact Nat.mul_le_mul_left _
            (hLocal (r := r) (x := OccHadGVar.ZT r c)
              (Or.inr (Or.inl ⟨c, rfl⟩)))
        _ ≤ 2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) := by
          apply Nat.mul_le_mul_left
          omega

  | ZP r p =>
      calc
        (hadamardOccurrenceSupportCompleteCompose G).degreeOn
            ⟨OccHadGVar.ZP r p, hx⟩ ≤
            2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 *
              Fintype.card {r' : Occ G // OccHadGVar.ZP r p ∈
                supportVertices (occHadBalancedGadgetGraph G r')} := hdeg
        _ ≤ 2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * 1 := by
          exact Nat.mul_le_mul_left _
            (hLocal (r := r) (x := OccHadGVar.ZP r p)
              (Or.inr (Or.inr ⟨p, rfl⟩)))
        _ ≤ 2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) := by
          apply Nat.mul_le_mul_left
          omega

/-! ## Step-3 regularization -/

/-- The regularized carrier `mryRegularize (hadamardOccurrenceSupportCompleteCompose G)`, whose
two-step power is taken in Step 3. -/
abbrev hadamardOccurrenceSupportRegularizedCompleteCompose
    (G : ConstraintGraph V S) :
    ConstraintGraph (hadamardOccurrenceSupportVertex G) (Fin 8) :=
  mryRegularize (hadamardOccurrenceSupportCompleteCompose G)

omit [DecidableEq V] [Nonempty S] in
theorem hadamardOccurrenceSupportRegularizedCompleteCompose_isRegular
    (G : ConstraintGraph V S) :
    (hadamardOccurrenceSupportRegularizedCompleteCompose G).IsRegular
      (2 * (mryMaxDegree (hadamardOccurrenceSupportCompleteCompose G) + 1)) :=
  mryRegularize_isRegular (hadamardOccurrenceSupportCompleteCompose G)

omit [DecidableEq V] [Nonempty S] in
theorem hadamardOccurrenceSupportRegularizedCompleteCompose_hasSelfLoops
    (G : ConstraintGraph V S) :
    (hadamardOccurrenceSupportRegularizedCompleteCompose G).HasSelfLoops :=
  mryRegularize_hasSelfLoops (hadamardOccurrenceSupportCompleteCompose G)

omit [DecidableEq V] [Nonempty S] in
theorem hadamardOccurrenceSupportRegularizedCompleteCompose_original_mem
    (G : ConstraintGraph V S)
    {e : ConstraintEdge (hadamardOccurrenceSupportVertex G) (Fin 8)}
    (he : e ∈ (hadamardOccurrenceSupportCompleteCompose G).edges) :
    e ∈ (hadamardOccurrenceSupportRegularizedCompleteCompose G).edges :=
  mryRegularize_original_mem (hadamardOccurrenceSupportCompleteCompose G) he

omit [DecidableEq V] [Nonempty S] in
theorem hadamardOccurrenceSupportRegularizedCompleteCompose_satisfiable_iff
    (G : ConstraintGraph V S) :
    (hadamardOccurrenceSupportCompleteCompose G).Satisfiable ↔
      (hadamardOccurrenceSupportRegularizedCompleteCompose G).Satisfiable :=
  mryRegularize_satisfiable_iff (hadamardOccurrenceSupportCompleteCompose G)

omit [DecidableEq V] [Nonempty S] in
theorem hadamardOccurrenceSupportRegularizedCompleteCompose_numEdges
    (G : ConstraintGraph V S) :
    (hadamardOccurrenceSupportRegularizedCompleteCompose G).numEdges =
      2 * (hadamardOccurrenceSupportCompleteCompose G).numEdges +
        ∑ v : hadamardOccurrenceSupportVertex G,
              (mryMaxDegree (hadamardOccurrenceSupportCompleteCompose G) -
              (hadamardOccurrenceSupportCompleteCompose G).degreeOn v + 1) :=
  mryRegularize_numEdges (hadamardOccurrenceSupportCompleteCompose G)

omit [DecidableEq V] [Nonempty S] in
/-- The shared support carrier is bounded by the disjoint occurrence count and
the fixed local Hadamard variable model. -/
theorem hadamardOccurrenceSupportVertex_card_le_occurrenceCount_mul_localModel
    (G : ConstraintGraph V S) :
    Fintype.card (hadamardOccurrenceSupportVertex G) ≤
      G.numEdges * Fintype.card (hadamardOccurrenceLocalVarModel S) := by
  classical
  have hsub :
      hadamardOccurrenceSupport G ⊆
        (Finset.univ : Finset (Occ G)).biUnion
          (fun r => supportVertices (occHadBalancedGadgetGraph G r)) := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    obtain ⟨r, hr⟩ := hx'
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hr⟩
  calc
    Fintype.card (hadamardOccurrenceSupportVertex G) =
        (hadamardOccurrenceSupport G).card := by
      simp [hadamardOccurrenceSupportVertex]
    _ ≤ ((Finset.univ : Finset (Occ G)).biUnion
          (fun r => supportVertices (occHadBalancedGadgetGraph G r))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ r : Occ G,
        (supportVertices (occHadBalancedGadgetGraph G r)).card := by
      simpa using
        (Finset.card_biUnion_le
          (s := (Finset.univ : Finset (Occ G)))
          (t := fun r => supportVertices (occHadBalancedGadgetGraph G r)))
    _ ≤ ∑ _r : Occ G, Fintype.card (hadamardOccurrenceLocalVarModel S) := by
      apply Finset.sum_le_sum
      intro r hr
      exact hadamardOccurrenceGadget_support_card_le_localVarModel_card G r
    _ = G.numEdges * Fintype.card (hadamardOccurrenceLocalVarModel S) := by
      rw [← card_occ_had G]
      simp

omit [DecidableEq V] [Nonempty S] in
theorem hadamardOccurrenceSupportRegularizedCompleteCompose_gadget_endpoints_in_ball
    (G : ConstraintGraph V S) (r : Occ G) {d : ℕ}
    (hreg : (hadamardOccurrenceSupportRegularizedCompleteCompose G).IsRegular d)
    (x : hadamardOccurrenceLocalVertex G r)
    {f : ConstraintEdge (hadamardOccurrenceSupportVertex G) (Fin 8)}
    (hf : f ∈ (hadamardOccurrenceSupportCompletedGadget G r).edges) :
    f.fst ∈ ballFinset (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg 2 x.1 ∧
      f.snd ∈ ballFinset (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg 2 x.1 := by
  have hsub : ∀ g, g ∈ (hadamardOccurrenceSupportCompletedGadget G r).edges →
      g ∈ (hadamardOccurrenceSupportRegularizedCompleteCompose G).edges := by
    intro g hg
    apply hadamardOccurrenceSupportRegularizedCompleteCompose_original_mem G
    unfold hadamardOccurrenceSupportCompleteCompose
    rw [Multiset.mem_bind]
    exact ⟨r, by simp, hg⟩
  unfold hadamardOccurrenceSupportCompletedGadget at hf
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hf
  constructor
  · obtain ⟨g, hg, hgfst, hgsnd⟩ :=
      hadamardOccurrenceSupportCompletedGadget_has_all_local_edges G r x p.1
    exact mem_ballFinset_of_ordered_edge
      (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg
      ⟨g, hsub g hg, hgfst, hgsnd⟩

  · obtain ⟨g, hg, hgfst, hgsnd⟩ :=
      hadamardOccurrenceSupportCompletedGadget_has_all_local_edges G r x p.2
    exact mem_ballFinset_of_ordered_edge
      (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg
      ⟨g, hsub g hg, hgfst, hgsnd⟩

omit [Fintype V] in
theorem hadamardOccurrenceGadget_satisfies_implies_decoded_edge_satisfies
    (G : ConstraintGraph V S) (r : Occ G)
    (σ : Assignment (OccHadGVar G) (Fin 8))
    (hsat : (occHadBalancedGadgetGraph G r).Satisfies σ) :
    SatisfiesEdge (occHadDecodeVal G σ) (occHadEdge G r) := by
  let c := appendixBStrongSoundnessConstant fkn_FirstTwoLevels
  have hc : 0 < c :=
    appendixBStrongSoundnessConstant_pos fkn_FirstTwoLevels
  have hsound :
      ∀ (ψ : LongCodeInput (sHadE S))
        (σ : Fin (sHadE S) → Bool)
        (A : LongCodeWord (sHadE S)),
        Folded ψ A → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
          (∀ a : Fin (sHadE S) → Bool, ψ a = true →
            δ ≤ rdistBits σ a) →
          min (c / 8) (δ / 4) ≤
            modifiedRejectProb
              (ConcreteAppendixBTest (sHadE S)) σ A :=
    concrete_modifiedReject_lb_full_explicit
      (s := sHadE S) fkn_FirstTwoLevels
  by_contra hfail
  have hbound := occHadBalancedGadget_reject_lb hsound G σ r hfail
  have hzero : (occHadBalancedGadgetGraph G r).unsatCount σ = 0 :=
    (satisfies_iff_unsatCount_eq_zero _ σ).mp hsat
  rw [hzero] at hbound
  have hpos : 0 <
      hadBalancedBeta c * (hadBalancedGadgetEdgesCount S : ℝ) :=
    mul_pos (hadBalancedBeta_pos hc)
      (by exact_mod_cast hadBalancedGadgetEdgesCount_pos (S := S))
  exact (not_lt_of_ge hbound) (by simpa using hpos)

set_option maxHeartbeats 1500000 in
/-- **Zero-error Step 3 extraction.** If the two-step power of the regularized
occurrence-local completed carrier is satisfiable, then the source constraint graph is
satisfiable. The proof follows the cloud argument of the appendix: decode one globally consistent
assignment from the satisfied power, restrict it to every completed local gadget, and apply the
soundness of the Hadamard gadget to each source occurrence. -/
theorem hadamardOccurrenceSupportRegularizedCompleteCompose_power_satisfiable_implies_source_satisfiable
    (G : ConstraintGraph V S) {d : ℕ}
    (hreg :
      (hadamardOccurrenceSupportRegularizedCompleteCompose G).IsRegular d)
    (hpower :
      (power (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg 2).Satisfiable) :
    G.Satisfiable := by
  let R := hadamardOccurrenceSupportRegularizedCompleteCompose G
  have hcover : ∀ u x : hadamardOccurrenceSupportVertex G,
      x ∈ ballFinset R hreg 2 u →
        ∃ choices : Fin 2 → Fin d,
          walkEnd R hreg 2 u choices = x ∧
          ({fst := u, snd := x, rel := poweredRel R hreg 2 u x} :
            ConstraintEdge (hadamardOccurrenceSupportVertex G)
              (BallAlphabet (S := Fin 8) d 2)) ∈ powerEdges R hreg 2 := by
    intro u x hx
    exact exists_power_edge_from_to_of_ball_of_has_self_loops R hreg
      (hadamardOccurrenceSupportRegularizedCompleteCompose_hasSelfLoops G) u x hx
  obtain ⟨τ, hτ⟩ := hpower
  obtain ⟨σ, hdecode⟩ :=
    exists_global_decode_of_power_satisfies_of_ball_coverage R hreg hcover τ hτ
  have hRsat : R.Satisfies σ :=
    satisfies_of_power_satisfies_of_global_decode_of_has_self_loops R hreg
      (hadamardOccurrenceSupportRegularizedCompleteCompose_hasSelfLoops G)
      τ σ hdecode hτ
  let σraw : Assignment (OccHadGVar G) (Fin 8) :=
    hadamardOccurrenceSupportExtendAssignment G σ
  have hsource : ∀ r : Occ G,
      SatisfiesEdge (occHadDecodeVal G σraw) (occHadEdge G r) := by
    intro r
    have hcomp :
        (hadamardOccurrenceSupportCompletedGadget G r).Satisfies σ := by
      intro e he
      have heC :
          e ∈ (hadamardOccurrenceSupportCompleteCompose G).edges := by
        unfold hadamardOccurrenceSupportCompleteCompose
        rw [Multiset.mem_bind]
        exact ⟨r, by simp, he⟩
      have heR : e ∈ R.edges := by
        simpa [R] using
          hadamardOccurrenceSupportRegularizedCompleteCompose_original_mem G heC
      exact hRsat e heR
    have hraw :
        (occHadBalancedGadgetGraph G r).Satisfies σraw :=
      hadamardOccurrenceSupportRaw_satisfies_of_completed G r σ hcomp
    exact hadamardOccurrenceGadget_satisfies_implies_decoded_edge_satisfies
      G r σraw hraw
  refine ⟨occHadDecodeVal G σraw, ?_⟩
  intro e he
  have hmem : e ∈ occList G := by
    unfold occList
    exact Multiset.mem_toList.mpr he
  obtain ⟨r, hr⟩ := List.mem_iff_get.mp hmem
  have hsource_r := hsource r
  have hoc : occAt G r = e := hr
  change SatisfiesEdge (occHadDecodeVal G σraw) (occAt G r) at hsource_r
  rw [hoc] at hsource_r
  exact hsource_r

theorem hadamardOccurrenceCenterValid_yields_local_source_witness
    (G : ConstraintGraph V S) (r : Occ G) {d : ℕ}
    (hreg :
      (hadamardOccurrenceSupportRegularizedCompleteCompose G).IsRegular d)
    (τ : Assignment (hadamardOccurrenceSupportVertex G)
      (BallAlphabet (S := Fin 8) d 2))
    (x : hadamardOccurrenceLocalVertex G r)
    (hvalid :
      poweredCenterValid (hadamardOccurrenceSupportRegularizedCompleteCompose G)
        hreg τ x.1) :
    ∃ σ : Assignment (OccHadGVar G) (Fin 8),
      (occHadBalancedGadgetGraph G r).Satisfies σ ∧
        SatisfiesEdge (occHadDecodeVal G σ) (occHadEdge G r) := by
  obtain ⟨ω, hpin, hlocal⟩ := hvalid
  have hcomp :
      (hadamardOccurrenceSupportCompletedGadget G r).Satisfies ω := by
    intro e he
    have heR :
        e ∈ (hadamardOccurrenceSupportRegularizedCompleteCompose G).edges := by
      apply hadamardOccurrenceSupportRegularizedCompleteCompose_original_mem G
      unfold hadamardOccurrenceSupportCompleteCompose
      rw [Multiset.mem_bind]
      exact ⟨r, by simp, he⟩
    have hmem :
        e ∈ occList (hadamardOccurrenceSupportRegularizedCompleteCompose G) := by
      unfold occList
      exact Multiset.mem_toList.mpr heR
    obtain ⟨q, hq⟩ := List.mem_iff_get.mp hmem
    have hoc :
        occAt (hadamardOccurrenceSupportRegularizedCompleteCompose G) q = e := hq
    have hball :=
      hadamardOccurrenceSupportRegularizedCompleteCompose_gadget_endpoints_in_ball
        G r hreg x he
    have hfst :
        (occAt (hadamardOccurrenceSupportRegularizedCompleteCompose G) q).fst ∈
          ballFinset (hadamardOccurrenceSupportRegularizedCompleteCompose G)
            hreg 2 x.1 := by
      rw [hoc]
      exact hball.1
    have hsnd :
        (occAt (hadamardOccurrenceSupportRegularizedCompleteCompose G) q).snd ∈
          ballFinset (hadamardOccurrenceSupportRegularizedCompleteCompose G)
            hreg 2 x.1 := by
      rw [hoc]
      exact hball.2
    have hsat := hlocal q
      (Finset.mem_union_left _ hfst) (Finset.mem_union_left _ hsnd)
    simpa [hoc] using hsat
  have hraw :
      (occHadBalancedGadgetGraph G r).Satisfies
        (hadamardOccurrenceSupportExtendAssignment G ω) :=
    hadamardOccurrenceSupportRaw_satisfies_of_completed G r ω hcomp
  refine ⟨hadamardOccurrenceSupportExtendAssignment G ω, hraw, ?_⟩
  exact hadamardOccurrenceGadget_satisfies_implies_decoded_edge_satisfies G r
    (hadamardOccurrenceSupportExtendAssignment G ω) hraw

theorem hadamardOccurrenceAcceptedCenter_yields_source_edge_satisfies
    (G : ConstraintGraph V S) (r : Occ G) {d : ℕ}
    (hreg :
      (hadamardOccurrenceSupportRegularizedCompleteCompose G).IsRegular d)
    (τ : Assignment (hadamardOccurrenceSupportVertex G)
      (BallAlphabet (S := Fin 8) d 2))
    (x : hadamardOccurrenceLocalVertex G r)
    (haccept : ∀ y : hadamardOccurrenceLocalVertex G r,
      (τ x.1, τ y.1) ∈
        poweredRel (hadamardOccurrenceSupportRegularizedCompleteCompose G)
          hreg 2 x.1 y.1) :
    SatisfiesEdge
      (occHadDecodeVal G
        (hadamardOccurrenceSupportExtendAssignment G
          (poweredReadAssignment
            (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg τ)))
      (occHadEdge G r) := by
  let R := hadamardOccurrenceSupportRegularizedCompleteCompose G
  let σ : Assignment (hadamardOccurrenceSupportVertex G) (Fin 8) :=
    poweredReadAssignment R hreg τ
  have hcomp :
      (hadamardOccurrenceSupportCompletedGadget G r).Satisfies σ := by
    intro e he
    have heball :=
      hadamardOccurrenceSupportRegularizedCompleteCompose_gadget_endpoints_in_ball
        G r hreg x he
    unfold hadamardOccurrenceSupportCompletedGadget at he
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp he
    obtain ⟨ifst, hifst⟩ := seat_surjOn_ball R hreg 2 x.1 heball.1
    obtain ⟨isnd, hisnd⟩ := seat_surjOn_ball R hreg 2 x.1 heball.2
    have hrel_fst :
        (τ x.1, τ p.1.1) ∈ poweredRel R hreg 2 x.1 p.1.1 :=
      haccept p.1
    have hrel_snd :
        (τ x.1, τ p.2.1) ∈ poweredRel R hreg 2 x.1 p.2.1 :=
      haccept p.2
    have hagreefst :=
      poweredAssignment_agrees_with_readAssignment
        R hreg τ ifst hifst hrel_fst
    have hagreesnd :=
      poweredAssignment_agrees_with_readAssignment
        R hreg τ isnd hisnd hrel_snd
    obtain ⟨ω, hpin, _hpin_p, hlocal⟩ :=
      (mem_poweredRel R hreg 2 x.1 p.1.1).mp hrel_fst
    have hωfst : ω p.1.1 = σ p.1.1 := by
      calc
        ω p.1.1 = ω (seat R hreg 2 x.1 ifst) := by rw [hifst]
        _ = τ x.1 ifst := (hpin ifst).symm
        _ = σ p.1.1 := by simpa [σ] using hagreefst
    have hωsnd : ω p.2.1 = σ p.2.1 := by
      calc
        ω p.2.1 = ω (seat R hreg 2 x.1 isnd) := by rw [hisnd]
        _ = τ x.1 isnd := (hpin isnd).symm
        _ = σ p.2.1 := by simpa [σ] using hagreesnd
    let eR : ConstraintEdge (hadamardOccurrenceSupportVertex G) (Fin 8) :=
      { fst := p.1.1, snd := p.2.1,
        rel := completeCarrierRel (occHadBalancedGadgetGraph G r)
          p.1.1.1 p.2.1.1 }
    have heC : eR ∈
        (hadamardOccurrenceSupportCompletedGadget G r).edges := by
      unfold hadamardOccurrenceSupportCompletedGadget
      exact Multiset.mem_map.mpr ⟨p, hp, rfl⟩
    have heR : eR ∈
        (hadamardOccurrenceSupportRegularizedCompleteCompose G).edges := by
      apply hadamardOccurrenceSupportRegularizedCompleteCompose_original_mem G
      unfold hadamardOccurrenceSupportCompleteCompose
      rw [Multiset.mem_bind]
      exact ⟨r, by simp, heC⟩
    have hmem : eR ∈ occList R := by
      unfold occList
      exact Multiset.mem_toList.mpr heR
    obtain ⟨q, hq⟩ := List.mem_iff_get.mp hmem
    have hoc : occAt R q = eR := hq
    have hsatω : SatisfiesEdge ω eR := by
      have hqfst : (occAt R q).fst ∈ ballFinset R hreg 2 x.1 := by
        rw [hoc]
        exact heball.1
      have hqsnd : (occAt R q).snd ∈ ballFinset R hreg 2 x.1 := by
        rw [hoc]
        exact heball.2
      simpa [hoc] using hlocal q
        (Finset.mem_union_left _ hqfst)
        (Finset.mem_union_left _ hqsnd)
    change SatisfiesEdge σ eR
    unfold SatisfiesEdge at hsatω ⊢
    rw [← hωfst, ← hωsnd]
    exact hsatω
  have hraw :
      (occHadBalancedGadgetGraph G r).Satisfies
        (hadamardOccurrenceSupportExtendAssignment G σ) :=
    hadamardOccurrenceSupportRaw_satisfies_of_completed G r σ hcomp
  exact hadamardOccurrenceGadget_satisfies_implies_decoded_edge_satisfies G r
    (hadamardOccurrenceSupportExtendAssignment G σ) hraw

set_option maxHeartbeats 800000 in
theorem hadamardOccurrence_exists_rejected_power_edge_of_unsatisfied_source_occurrence
    (G : ConstraintGraph V S) (r : Occ G) {d : ℕ}
    (hreg :
      (hadamardOccurrenceSupportRegularizedCompleteCompose G).IsRegular d)
    (τ : Assignment (hadamardOccurrenceSupportVertex G)
      (BallAlphabet (S := Fin 8) d 2))
    (x : hadamardOccurrenceLocalVertex G r)
    (hfail :
      ¬ SatisfiesEdge
        (occHadDecodeVal G
          (hadamardOccurrenceSupportExtendAssignment G
            (poweredReadAssignment
              (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg τ)))
        (occHadEdge G r)) :
    ∃ y : hadamardOccurrenceLocalVertex G r, ∃ choices : Fin 2 → Fin d,
      (τ x.1, τ y.1) ∉
        poweredRel (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg 2
          x.1 y.1 ∧
      walkEnd (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg 2
          x.1 choices = y.1 ∧
      ({fst := x.1, snd := y.1,
          rel := poweredRel (hadamardOccurrenceSupportRegularizedCompleteCompose G)
            hreg 2 x.1 y.1} :
        ConstraintEdge (hadamardOccurrenceSupportVertex G)
          (BallAlphabet (S := Fin 8) d 2)) ∈
        powerEdges (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg 2 := by
  let R := hadamardOccurrenceSupportRegularizedCompleteCompose G
  have hnotall : ¬ ∀ y : hadamardOccurrenceLocalVertex G r,
      (τ x.1, τ y.1) ∈ poweredRel R hreg 2 x.1 y.1 := by
    intro hall
    exact hfail (hadamardOccurrenceAcceptedCenter_yields_source_edge_satisfies
      G r hreg τ x (by simpa [R] using hall))
  obtain ⟨y, hy⟩ := not_forall.mp hnotall
  have hyball : y.1 ∈ ballFinset R hreg 2 x.1 := by
    obtain ⟨e, he, _hfst, hsnd⟩ :=
      hadamardOccurrenceSupportCompletedGadget_has_all_local_edges G r x y
    have hball :=
      hadamardOccurrenceSupportRegularizedCompleteCompose_gadget_endpoints_in_ball
        G r hreg x he
    rw [hsnd] at hball
    exact hball.2
  obtain ⟨choices, hwalk, hepow⟩ :=
    exists_power_edge_from_to_of_ball_of_has_self_loops
      R hreg (hadamardOccurrenceSupportRegularizedCompleteCompose_hasSelfLoops G)
      x.1 y.1 hyball
  refine ⟨y, choices, ?_, hwalk, ?_⟩
  · simpa [R] using hy
  · simpa [R] using hepow

set_option maxHeartbeats 1500000 in
/-- The rejection count of Step 3: the number of edges of `G` rejected by the assignment decoded
from the read-off assignment of `τ` is at most the number of edges of the two-step power rejected
by `τ`. -/
theorem hadamardOccurrenceReadAssignment_unsatCount_le_power_unsatCount
    (G : ConstraintGraph V S) {d : ℕ}
    (hreg :
      (hadamardOccurrenceSupportRegularizedCompleteCompose G).IsRegular d)
    (τ : Assignment (hadamardOccurrenceSupportVertex G)
      (BallAlphabet (S := Fin 8) d 2)) :
    G.unsatCount
        (occHadDecodeVal G
          (hadamardOccurrenceSupportExtendAssignment G
            (poweredReadAssignment
              (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg τ))) ≤
      (power (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg 2).unsatCount τ := by
  classical
  let R := hadamardOccurrenceSupportRegularizedCompleteCompose G
  let σ : Assignment (hadamardOccurrenceSupportVertex G) (Fin 8) :=
    poweredReadAssignment R hreg τ
  let σraw : Assignment (OccHadGVar G) (Fin 8) :=
    hadamardOccurrenceSupportExtendAssignment G σ
  let c₀ : BCoin (sHadE S) :=
    Classical.choice (inferInstance : Nonempty (BCoin (sHadE S)))
  have hcenter : ∀ r : Occ G, ∃ x : hadamardOccurrenceLocalVertex G r,
      x.1.1 = OccHadGVar.ZT r c₀ := by
    intro r
    have hc : OccHadGVar.ZT r c₀ ∈
        supportVertices (occHadBalancedGadgetGraph G r) := by
      unfold supportVertices
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      refine ⟨occHadTEdge G r c₀ 0, ?_, ?_⟩
      · unfold occHadBalancedGadgetGraph
        rw [Multiset.mem_add]
        left
        rw [Multiset.mem_add]
        left
        unfold occHadBalancedTEdges replicateMultiset
        rw [Multiset.mem_bind]
        refine ⟨occHadTEdge G r c₀ 0, ?_, ?_⟩
        · unfold occHadTEdges
          rw [Multiset.mem_map]
          exact ⟨(c₀, 0), Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
        · rw [Multiset.mem_replicate]
          exact ⟨ne_of_gt (hadBranchDenP_pos (S := S)), rfl⟩
      · exact Or.inl rfl
    have hglobal : OccHadGVar.ZT r c₀ ∈ hadamardOccurrenceSupport G := by
      unfold hadamardOccurrenceSupport
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨r, hc⟩⟩
    exact ⟨⟨⟨OccHadGVar.ZT r c₀, hglobal⟩, hc⟩, rfl⟩
  let center : (r : Occ G) → hadamardOccurrenceLocalVertex G r :=
    fun r => Classical.choose (hcenter r)
  have hcenter_spec (r : Occ G) :
      (center r).1.1 = OccHadGVar.ZT r c₀ :=
    Classical.choose_spec (hcenter r)
  let badSource : Occ G → Prop :=
    fun r => ¬ SatisfiesEdge (occHadDecodeVal G σraw) (occHadEdge G r)
  let badPower :
      (hadamardOccurrenceSupportVertex G × (Fin 2 → Fin d)) → Prop :=
    fun p =>
      ¬ SatisfiesEdge τ
        (let v := walkEnd R hreg 2 p.1 p.2
         {fst := p.1, snd := v, rel := poweredRel R hreg 2 p.1 v})
  let witness :
      ∀ r : {r : Occ G // badSource r},
        ∃ y : hadamardOccurrenceLocalVertex G r.1, ∃ choices : Fin 2 → Fin d,
          (τ (center r.1).1, τ y.1) ∉ poweredRel R hreg 2
              (center r.1).1 y.1 ∧
          walkEnd R hreg 2 (center r.1).1 choices = y.1 ∧
          ({fst := (center r.1).1, snd := y.1,
              rel := poweredRel R hreg 2 (center r.1).1 y.1} :
            ConstraintEdge (hadamardOccurrenceSupportVertex G)
              (BallAlphabet (S := Fin 8) d 2)) ∈ powerEdges R hreg 2 := by
    intro r
    have hfail :
        ¬ SatisfiesEdge
          (occHadDecodeVal G
            (hadamardOccurrenceSupportExtendAssignment G
              (poweredReadAssignment R hreg τ)))
          (occHadEdge G r.1) := by
      simpa [σraw, σ, R] using r.2
    simpa [R] using
      (hadamardOccurrence_exists_rejected_power_edge_of_unsatisfied_source_occurrence
        G r.1 hreg τ (center r.1) hfail)
  let yOf :
      ∀ r : {r : Occ G // badSource r}, hadamardOccurrenceLocalVertex G r.1 :=
    fun r => Classical.choose (witness r)
  let choicesOf :
      ∀ r : {r : Occ G // badSource r}, Fin 2 → Fin d :=
    fun r => Classical.choose (Classical.choose_spec (witness r))
  have witness_spec (r : {r : Occ G // badSource r}) :
      (τ (center r.1).1, τ (yOf r).1) ∉ poweredRel R hreg 2
          (center r.1).1 (yOf r).1 ∧
        walkEnd R hreg 2 (center r.1).1 (choicesOf r) = (yOf r).1 ∧
        ({fst := (center r.1).1, snd := (yOf r).1,
            rel := poweredRel R hreg 2 (center r.1).1 (yOf r).1} :
          ConstraintEdge (hadamardOccurrenceSupportVertex G)
            (BallAlphabet (S := Fin 8) d 2)) ∈ powerEdges R hreg 2 :=
    Classical.choose_spec (Classical.choose_spec (witness r))
  have hbadOf (r : {r : Occ G // badSource r}) :
      badPower ((center r.1).1, choicesOf r) := by
    rcases witness_spec r with ⟨hy, hwalk, _hepow⟩
    have hbadedge : ¬ SatisfiesEdge τ
        ({fst := (center r.1).1, snd := (yOf r).1,
          rel := poweredRel R hreg 2 (center r.1).1 (yOf r).1} :
          ConstraintEdge (hadamardOccurrenceSupportVertex G)
            (BallAlphabet (S := Fin 8) d 2)) := by
      simpa [SatisfiesEdge] using hy
    change ¬ SatisfiesEdge τ
      (let v := walkEnd R hreg 2 (center r.1).1 (choicesOf r)
       {fst := (center r.1).1, snd := v,
        rel := poweredRel R hreg 2 (center r.1).1 v})
    rw [hwalk]
    exact hbadedge
  let f :
      {r : Occ G // badSource r} →
        {p : hadamardOccurrenceSupportVertex G × (Fin 2 → Fin d) // badPower p} :=
    fun r => ⟨((center r.1).1, choicesOf r), hbadOf r⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hcenter_eq :
        (center a.1).1 = (center b.1).1 := by
      have hp0 := congrArg
        (fun q :
            {p : hadamardOccurrenceSupportVertex G × (Fin 2 → Fin d) // badPower p} =>
          q.1.1) hab
      dsimp [f] at hp0
      exact hp0
    have hvar :
        (center a.1).1.1 = (center b.1).1.1 :=
      congrArg Subtype.val hcenter_eq
    have hzt :
        OccHadGVar.ZT a.1 c₀ = OccHadGVar.ZT b.1 c₀ := by
      rw [hcenter_spec a.1, hcenter_spec b.1] at hvar
      exact hvar
    have habval : a.1 = b.1 := by
      injection hzt
    exact Subtype.ext habval
  have hsource :
      Fintype.card {r : Occ G // badSource r} =
        G.unsatCount (occHadDecodeVal G σraw) := by
    dsimp [badSource]
    change Fintype.card
        {r : Occ G // ¬ SatisfiesEdge
          (occHadDecodeVal G σraw) (occAt G r)} =
      G.unsatCount (occHadDecodeVal G σraw)
    rw [card_occ_subtype G (fun e : ConstraintEdge V S =>
      ¬ SatisfiesEdge (occHadDecodeVal G σraw) e)]
    rfl
  have hpow :
      (power R hreg 2).unsatCount τ =
        ∑ u : hadamardOccurrenceSupportVertex G,
          ((Finset.univ : Finset (Fin 2 → Fin d)).filter
            (fun choices =>
              ¬ SatisfiesEdge τ
                (let v := walkEnd R hreg 2 u choices
                 {fst := u, snd := v, rel := poweredRel R hreg 2 u v}))).card := by
    unfold ConstraintGraph.unsatCount ConstraintGraph.unsatEdges power powerEdges
    rw [Multiset.filter_bind, Multiset.card_bind, ← Finset.sum_eq_multiset_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [Function.comp_apply]
    rw [← Multiset.countP_eq_card_filter, Multiset.countP_map]
    rw [← Finset.filter_val, ← Finset.card_def]
  have hpower :
      Fintype.card
          {p : hadamardOccurrenceSupportVertex G × (Fin 2 → Fin d) // badPower p} =
        (power R hreg 2).unsatCount τ := by
    dsimp [badPower]
    rw [Fintype.card_subtype]
    rw [Finset.card_eq_sum_ones]
    rw [Finset.sum_filter]
    rw [← Finset.univ_product_univ]
    rw [Finset.sum_product]
    rw [hpow]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  calc
    G.unsatCount (occHadDecodeVal G σraw) =
        Fintype.card {r : Occ G // badSource r} := hsource.symm
    _ ≤ Fintype.card
        {p : hadamardOccurrenceSupportVertex G × (Fin 2 → Fin d) // badPower p} :=
      Fintype.card_le_of_injective f hf_inj
    _ = (power R hreg 2).unsatCount τ := hpower

set_option maxHeartbeats 1500000 in
theorem hadamardOccurrenceReadAssignment_scaled_unsatCount_mul_numEdges_le
    (G : ConstraintGraph V S) {d : ℕ}
    (hreg :
      (hadamardOccurrenceSupportRegularizedCompleteCompose G).IsRegular d)
    (τ : Assignment (hadamardOccurrenceSupportVertex G)
      (BallAlphabet (S := Fin 8) d 2)) :
    G.unsatCount
        (occHadDecodeVal G
          (hadamardOccurrenceSupportExtendAssignment G
            (poweredReadAssignment
              (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg τ))) *
        (power (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg 2).numEdges ≤
      (Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2) *
        (power (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg 2).unsatCount τ *
          G.numEdges := by
  have hcount :=
    hadamardOccurrenceReadAssignment_unsatCount_le_power_unsatCount G hreg τ
  have hcard :
      Fintype.card (hadamardOccurrenceSupportVertex G) ≤
        G.numEdges * Fintype.card (hadamardOccurrenceLocalVarModel S) :=
    hadamardOccurrenceSupportVertex_card_le_occurrenceCount_mul_localModel G
  have hnum :
      (power (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg 2).numEdges ≤
        (Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2) * G.numEdges := by
    rw [numEdges_power]
    calc
      Fintype.card (hadamardOccurrenceSupportVertex G) * d ^ 2 ≤
          (G.numEdges * Fintype.card (hadamardOccurrenceLocalVarModel S)) * d ^ 2 :=
        Nat.mul_le_mul_right _ hcard
      _ = (Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2) * G.numEdges := by
        ring
  calc
    G.unsatCount
        (occHadDecodeVal G
          (hadamardOccurrenceSupportExtendAssignment G
            (poweredReadAssignment
              (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg τ))) *
        (power (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg 2).numEdges ≤
        (power (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg 2).unsatCount τ *
          (power (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg 2).numEdges :=
      Nat.mul_le_mul_right _ hcount
    _ ≤ (power (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg 2).unsatCount τ *
        ((Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2) * G.numEdges) :=
      Nat.mul_le_mul_left _ hnum
    _ = (Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2) *
        (power (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg 2).unsatCount τ *
          G.numEdges := by
      ring

omit [DecidableEq V] [Nonempty S] in
theorem hadamardOccurrenceSupportVertex_nonempty_of_numEdges_pos
    (G : ConstraintGraph V S) (hE : 0 < G.numEdges) :
    Nonempty (hadamardOccurrenceSupportVertex G) := by
  classical
  have hcardOcc : 0 < Fintype.card (Occ G) := by
    rw [card_occ_had G]
    exact hE
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp hcardOcc
  let c₀ : BCoin (sHadE S) :=
    Classical.choice (inferInstance : Nonempty (BCoin (sHadE S)))
  have hc : OccHadGVar.ZT r c₀ ∈
      supportVertices (occHadBalancedGadgetGraph G r) := by
    unfold supportVertices
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    refine ⟨occHadTEdge G r c₀ 0, ?_, ?_⟩
    · unfold occHadBalancedGadgetGraph
      rw [Multiset.mem_add]
      left
      rw [Multiset.mem_add]
      left
      unfold occHadBalancedTEdges replicateMultiset
      rw [Multiset.mem_bind]
      refine ⟨occHadTEdge G r c₀ 0, ?_, ?_⟩
      · unfold occHadTEdges
        rw [Multiset.mem_map]
        exact ⟨(c₀, 0), Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
      · rw [Multiset.mem_replicate]
        exact ⟨ne_of_gt (hadBranchDenP_pos (S := S)), rfl⟩
    · exact Or.inl rfl
  have hglobal : OccHadGVar.ZT r c₀ ∈ hadamardOccurrenceSupport G := by
    unfold hadamardOccurrenceSupport
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨r, hc⟩⟩
  exact ⟨⟨OccHadGVar.ZT r c₀, hglobal⟩⟩

omit [DecidableEq V] [Nonempty S] in
theorem hadamardOccurrenceSupportRegularizedCompleteCompose_degree_pos
    (G : ConstraintGraph V S) {d : ℕ}
    (hreg :
      (hadamardOccurrenceSupportRegularizedCompleteCompose G).IsRegular d)
    (hE : 0 < G.numEdges) :
    0 < d := by
  classical
  obtain ⟨u⟩ :=
    hadamardOccurrenceSupportVertex_nonempty_of_numEdges_pos G hE
  obtain ⟨e, he, hfst, _hsnd⟩ :=
    hadamardOccurrenceSupportRegularizedCompleteCompose_hasSelfLoops G u
  have hfstmem :
      e ∈ (hadamardOccurrenceSupportRegularizedCompleteCompose G).edges.filter
        (fun e => e.fst = u) :=
    Multiset.mem_filter.mpr ⟨he, hfst⟩
  have hcard :
      0 <
        ((hadamardOccurrenceSupportRegularizedCompleteCompose G).edges.filter
          (fun e => e.fst = u)).card := by
    apply Multiset.card_pos.mpr
    intro hz
    rw [hz] at hfstmem
    simp at hfstmem
  have hdeg : 0 <
      (hadamardOccurrenceSupportRegularizedCompleteCompose G).degreeOn u := by
    unfold ConstraintGraph.degreeOn
    omega
  rw [← hreg u]
  exact hdeg

omit [Nonempty S] in
theorem hadamardOccurrenceSupportRegularizedCompleteCompose_degree_le_of_source_regular
    (G : ConstraintGraph V S) {D d : ℕ}
    (hG : G.IsRegular D)
    (hreg :
      (hadamardOccurrenceSupportRegularizedCompleteCompose G).IsRegular d)
    (hE : 0 < G.numEdges) :
    d ≤ 2 *
      (2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) + 1) := by
  obtain ⟨u⟩ := hadamardOccurrenceSupportVertex_nonempty_of_numEdges_pos G hE
  have hcanonical := hadamardOccurrenceSupportRegularizedCompleteCompose_isRegular G u
  have hd_eq :
      d = 2 * (mryMaxDegree (hadamardOccurrenceSupportCompleteCompose G) + 1) := by
    calc
      d = (hadamardOccurrenceSupportRegularizedCompleteCompose G).degreeOn u :=
        (hreg u).symm
      _ = 2 * (mryMaxDegree (hadamardOccurrenceSupportCompleteCompose G) + 1) :=
        hcanonical
  rw [hd_eq]
  apply Nat.mul_le_mul_left
  exact Nat.add_le_add_right
    (hadamardOccurrenceSupportCompleteCompose_mryMaxDegree_le G hG) 1

set_option maxHeartbeats 1500000 in
/-- Rejection fractions: the fraction of edges of `G` rejected by the decoded read-off assignment is
at most `Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2` times the fraction of powered
edges rejected by `τ`. -/
theorem hadamardOccurrenceReadAssignment_unsatFracOn_le_constant_mul_power_unsatFracOn
    (G : ConstraintGraph V S) {d : ℕ}
    (hreg :
      (hadamardOccurrenceSupportRegularizedCompleteCompose G).IsRegular d)
    (τ : Assignment (hadamardOccurrenceSupportVertex G)
      (BallAlphabet (S := Fin 8) d 2))
    (hE : 0 < G.numEdges) :
    G.unsatFracOn
        (occHadDecodeVal G
          (hadamardOccurrenceSupportExtendAssignment G
            (poweredReadAssignment
              (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg τ))) ≤
      (Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2 : ℝ) *
        (power (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg 2).unsatFracOn τ := by
  let R := hadamardOccurrenceSupportRegularizedCompleteCompose G
  let σraw : Assignment (OccHadGVar G) (Fin 8) :=
    hadamardOccurrenceSupportExtendAssignment G
      (poweredReadAssignment R hreg τ)
  let σsource : Assignment V S := occHadDecodeVal G σraw
  have hscaled :=
    hadamardOccurrenceReadAssignment_scaled_unsatCount_mul_numEdges_le G hreg τ
  have hscaledN :
      G.unsatCount σsource * (power R hreg 2).numEdges ≤
        (Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2) *
          (power R hreg 2).unsatCount τ * G.numEdges := by
    simpa [σsource, σraw, R] using hscaled
  have hRpos : Nonempty (hadamardOccurrenceSupportVertex G) :=
    hadamardOccurrenceSupportVertex_nonempty_of_numEdges_pos G hE
  have hdpos : 0 < d :=
    hadamardOccurrenceSupportRegularizedCompleteCompose_degree_pos G hreg hE
  have hcardRpos : 0 < Fintype.card (hadamardOccurrenceSupportVertex G) :=
    Fintype.card_pos_iff.mpr hRpos
  have hNpos : 0 < (power R hreg 2).numEdges := by
    rw [numEdges_power]
    exact Nat.mul_pos hcardRpos (Nat.pow_pos hdpos)
  have hER : (0 : ℝ) < (G.numEdges : ℝ) := by
    exact_mod_cast hE
  have hNR : (0 : ℝ) < ((power R hreg 2).numEdges : ℝ) := by
    exact_mod_cast hNpos
  have hscaledR0 :
      ((G.unsatCount σsource * (power R hreg 2).numEdges : ℕ) : ℝ) ≤
        (((Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2) *
          (power R hreg 2).unsatCount τ * G.numEdges : ℕ) : ℝ) := by
    exact_mod_cast hscaledN
  have hscaledR :
      (G.unsatCount σsource : ℝ) *
          ((power R hreg 2).numEdges : ℝ) ≤
        (Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2 : ℝ) *
          ((power R hreg 2).unsatCount τ : ℝ) *
            (G.numEdges : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using hscaledR0
  unfold ConstraintGraph.unsatFracOn
  apply (div_le_iff₀ hER).2
  have hdiv :
      (G.unsatCount σsource : ℝ) ≤
        ((Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2 : ℝ) *
          ((power R hreg 2).unsatCount τ : ℝ) *
            (G.numEdges : ℝ)) /
          ((power R hreg 2).numEdges : ℝ) := by
    apply (le_div_iff₀ hNR).2
    exact hscaledR
  calc
    (G.unsatCount σsource : ℝ) ≤
        ((Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2 : ℝ) *
          ((power R hreg 2).unsatCount τ : ℝ) *
            (G.numEdges : ℝ)) /
          ((power R hreg 2).numEdges : ℝ) := hdiv
    _ = ((Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2 : ℝ) *
          ((power R hreg 2).unsatCount τ : ℝ) /
            ((power R hreg 2).numEdges : ℝ)) *
          (G.numEdges : ℝ) := by
      field_simp
    _ = ((Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2 : ℝ) *
          (((power R hreg 2).unsatCount τ : ℝ) /
            ((power R hreg 2).numEdges : ℝ))) *
          (G.numEdges : ℝ) := by
      ring

set_option maxHeartbeats 1500000 in
theorem hadamardOccurrenceReadAssignment_unsatFracOn_le_bounded_source_constant_mul_power_unsatFracOn
    (G : ConstraintGraph V S) {D d : ℕ}
    (hG : G.IsRegular D)
    (hreg :
      (hadamardOccurrenceSupportRegularizedCompleteCompose G).IsRegular d)
    (τ : Assignment (hadamardOccurrenceSupportVertex G)
      (BallAlphabet (S := Fin 8) d 2))
    (hE : 0 < G.numEdges) :
    G.unsatFracOn
        (occHadDecodeVal G
          (hadamardOccurrenceSupportExtendAssignment G
            (poweredReadAssignment
              (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg τ))) ≤
      (Fintype.card (hadamardOccurrenceLocalVarModel S) *
        (2 * (2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) + 1)) ^ 2 : ℝ) *
        (power (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg 2).unsatFracOn τ := by
  let K : ℕ := Fintype.card (hadamardOccurrenceLocalVarModel S)
  let B : ℕ := 2 * (2 * K ^ 2 * (D + 1) + 1)
  have hdB : d ≤ B := by
    dsimp [B, K]
    exact hadamardOccurrenceSupportRegularizedCompleteCompose_degree_le_of_source_regular
      G hG hreg hE
  have hfactorN : K * d ^ 2 ≤ K * B ^ 2 := by
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdB 2)
  have hfactor : (K * d ^ 2 : ℝ) ≤ (K * B ^ 2 : ℝ) := by
    exact_mod_cast hfactorN
  have hfrac :=
    hadamardOccurrenceReadAssignment_unsatFracOn_le_constant_mul_power_unsatFracOn G hreg τ hE
  have hpow0 : 0 ≤
      (power (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg 2).unsatFracOn τ :=
    ConstraintGraph.unsatFracOn_nonneg
      (power (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg 2) τ
  have hmono :
      (K * d ^ 2 : ℝ) *
          (power (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg 2).unsatFracOn τ ≤
        (K * B ^ 2 : ℝ) *
          (power (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg 2).unsatFracOn τ :=
    mul_le_mul_of_nonneg_right hfactor hpow0
  calc
    _ ≤ (K * d ^ 2 : ℝ) *
        (power (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg 2).unsatFracOn τ := by
      simpa [K] using hfrac
    _ ≤ (K * B ^ 2 : ℝ) *
        (power (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg 2).unsatFracOn τ := hmono
    _ = (Fintype.card (hadamardOccurrenceLocalVarModel S) *
        (2 * (2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) + 1)) ^ 2 : ℝ) *
        (power (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg 2).unsatFracOn τ := by
      dsimp [B, K]
      norm_num [Nat.cast_mul, Nat.cast_add, Nat.cast_pow]

/-- Soundness of the Hadamard powering example: for a `D`-regular source graph `G` with at least one
edge, `G.UNSAT` is at most a constant depending only on `S` and `D` times the `UNSAT` value of the
two-step power of the regularized completed carrier. -/
theorem hadamardOccurrenceSupportRegularizedCompleteCompose_source_UNSAT_le_constant_mul_power_UNSAT
    (G : ConstraintGraph V S) {D d : ℕ}
    (hG : G.IsRegular D)
    (hreg :
      (hadamardOccurrenceSupportRegularizedCompleteCompose G).IsRegular d)
    (hE : 0 < G.numEdges) :
    G.UNSAT ≤
      (Fintype.card (hadamardOccurrenceLocalVarModel S) *
        (2 * (2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) + 1)) ^ 2 : ℝ) *
        (power (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg 2).UNSAT := by
  obtain ⟨τ, hτ⟩ :=
    (power (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg 2).exists_unsatFracOn_eq_UNSAT
  calc
    G.UNSAT ≤
        G.unsatFracOn
          (occHadDecodeVal G
            (hadamardOccurrenceSupportExtendAssignment G
              (poweredReadAssignment
                (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg τ))) :=
      G.UNSAT_le _
    _ ≤
        (Fintype.card (hadamardOccurrenceLocalVarModel S) *
          (2 * (2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) + 1)) ^ 2 : ℝ) *
          (power (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg 2).unsatFracOn τ :=
      hadamardOccurrenceReadAssignment_unsatFracOn_le_bounded_source_constant_mul_power_unsatFracOn
        G hG hreg τ hE
    _ =
        (Fintype.card (hadamardOccurrenceLocalVarModel S) *
          (2 * (2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) + 1)) ^ 2 : ℝ) *
          (power (hadamardOccurrenceSupportRegularizedCompleteCompose G) hreg 2).UNSAT := by
      rw [hτ]

/-- The regularized completed Hadamard carrier of the constraint graph of an edge game. -/
noncomputable def edgeGameHadamardRegularizedCarrier
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E) :
    ConstraintGraph
      (hadamardOccurrenceSupportVertex (edgeGameConstraintGraph G)) (Fin 8) :=
  hadamardOccurrenceSupportRegularizedCompleteCompose (edgeGameConstraintGraph G)

set_option maxHeartbeats 1500000 in
/-- The soundness bound of
`hadamardOccurrenceSupportRegularizedCompleteCompose_source_UNSAT_le_constant_mul_power_UNSAT`
for a `D`-biregular, uniformly sampled edge game: `1 - G.value` is at most the same constant times
the `UNSAT` value of the two-step power of `edgeGameHadamardRegularizedCarrier G`. -/
theorem edgeGame_hadamardOccurrenceSupport_source_value_le_constant_mul_power_UNSAT
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E] [Nonempty E]
    (G : EdgeGame X Y S S E) {D d : ℕ}
    (hG : G.IsBiregular D)
    (hreg :
      (edgeGameHadamardRegularizedCarrier G).IsRegular d)
    (hq : G.q = FDist.uniform E) :
    1 - G.value ≤
      (Fintype.card (hadamardOccurrenceLocalVarModel S) *
        (2 * (2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) + 1)) ^ 2 : ℝ) *
        (power (edgeGameHadamardRegularizedCarrier G) hreg 2).UNSAT := by
  have hgraphReg : (edgeGameConstraintGraph G).IsRegular D :=
    edgeGameConstraintGraph_isRegular_of_biregular G hG
  have hE : 0 < (edgeGameConstraintGraph G).numEdges := by
    rw [edgeGameConstraintGraph_numEdges]
    exact Fintype.card_pos
  have hreg' :
      (hadamardOccurrenceSupportRegularizedCompleteCompose
        (edgeGameConstraintGraph G)).IsRegular d := by
    simpa [edgeGameHadamardRegularizedCarrier] using hreg
  have hfinal :=
    hadamardOccurrenceSupportRegularizedCompleteCompose_source_UNSAT_le_constant_mul_power_UNSAT
      (edgeGameConstraintGraph G) hgraphReg hreg' hE
  calc
    1 - G.value = (edgeGameConstraintGraph G).UNSAT :=
      (edgeGameConstraintGraph_UNSAT_eq_one_sub_value G hq).symm
    _ ≤
        (Fintype.card (hadamardOccurrenceLocalVarModel S) *
          (2 * (2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) + 1)) ^ 2 : ℝ) *
          (power (edgeGameHadamardRegularizedCarrier G) hreg 2).UNSAT := by
      simpa [edgeGameHadamardRegularizedCarrier] using hfinal
