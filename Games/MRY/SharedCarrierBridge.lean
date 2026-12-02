import Games.MRY.SharedCarrier

/-!
# Edge-game transport for the shared Hadamard carrier

This file transports the graph-level value bounds for the shared Hadamard carrier of
`Games.MRY.SharedCarrier` back to the edge-game presentation, and develops the padded variant of
the carrier, in which each local block is the full local model rather than only the variables used
by the raw gadget. The source graph retains labelled edge occurrences, and the rejection estimates
are stated with explicit source-degree and local-model factors. The main bounds on `1 - G.value`
are `edgeGame_hadamardShared_source_value_le_bounded_constant_mul_power_UNSAT` (with a factor
`D`), its version without that factor when `occAt` is injective
(`edgeGame_hadamardShared_source_value_le_constant_mul_power_UNSAT_of_occAt_injective`), and an
additive version that pays the fraction of parallel edges instead
(`edgeGame_hadamardShared_source_value_le_bounded_power_UNSAT_add_parallelEdgeFraction`).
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

variable {S : Type v}
variable [Fintype S] [DecidableEq S] [Nonempty S]

/-- The shared regularized Hadamard carrier for an edge game. -/
noncomputable def edgeGameHadamardSharedRegularizedCarrier
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E) :
    ConstraintGraph
      (hadamardSharedSupportVertex (edgeGameConstraintGraph G)) (Fin 8) :=
  hadamardSharedRegularizedCompleteCompose (edgeGameConstraintGraph G)

/-! ## Uniform padded local blocks -/

omit [Nonempty S] in
/-- The fixed local model maps injectively into a gadget whose two endpoint
blocks lie in the two sides of a bipartite carrier.  This is the cardinality
fact behind the paper's padding step: the local block is the full model, not
only the variables that happened to occur in the raw gadget edges. -/
theorem hadamardSharedLocalVarMap_injective_of_bipartite
    {X Y : Type u}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : ConstraintEdge (X ⊕ Y) S)
    (hfst : ∃ x : X, e.fst = Sum.inl x)
    (hsnd : ∃ y : Y, e.snd = Sum.inr y) :
    Function.Injective (hadamardSharedLocalVarMap e) := by
  rcases hfst with ⟨x, hx⟩
  rcases hsnd with ⟨y, hy⟩
  classical
  intro a b h
  rcases a with (⟨qa⟩ | ⟨qa⟩) | (f | c | p) <;>
    rcases b with (⟨qb⟩ | ⟨qb⟩) | (f' | c' | p') <;>
      simp [hadamardSharedLocalVarMap, hx, hy] at h ⊢ <;>
      exact h

/-- The padded local vertex block associated to a bipartite source edge. -/
noncomputable def hadamardSharedBipartitePaddedLocalImage
    {X Y : Type u}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : ConstraintEdge (X ⊕ Y) S) : Finset (HadGVar (X ⊕ Y) S) :=
  (Finset.univ : Finset (hadamardOccurrenceLocalVarModel S)).image
    (hadamardSharedLocalVarMap e)

omit [Nonempty S] in
theorem hadamardSharedBipartitePaddedLocalImage_card
    {X Y : Type u}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : ConstraintEdge (X ⊕ Y) S)
    (hfst : ∃ x : X, e.fst = Sum.inl x)
    (hsnd : ∃ y : Y, e.snd = Sum.inr y) :
    (hadamardSharedBipartitePaddedLocalImage e).card =
      Fintype.card (hadamardOccurrenceLocalVarModel S) := by
  unfold hadamardSharedBipartitePaddedLocalImage
  rw [Finset.card_image_of_injective _
    (hadamardSharedLocalVarMap_injective_of_bipartite e hfst hsnd)]
  exact Finset.card_univ

omit [Nonempty S] in
/-- Every vertex used by the raw balanced gadget belongs to its padded local
model image. -/
theorem hadamardSharedBipartiteGadget_support_mem_paddedLocalImage
    {X Y : Type u}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e₀ : ConstraintEdge (X ⊕ Y) S)
    {x : HadGVar (X ⊕ Y) S}
    (hx : x ∈ supportVertices (hadBalancedGadgetGraph e₀)) :
    x ∈ hadamardSharedBipartitePaddedLocalImage e₀ := by
  unfold supportVertices at hx
  obtain ⟨_, ⟨e, he, hxe⟩⟩ := Finset.mem_filter.mp hx
  have hendpoints :
      e.fst ∈ (Finset.univ : Finset (hadamardOccurrenceLocalVarModel S)).image
          (hadamardSharedLocalVarMap e₀) ∧
        e.snd ∈ (Finset.univ : Finset (hadamardOccurrenceLocalVarModel S)).image
          (hadamardSharedLocalVarMap e₀) := by
    simp only [hadBalancedGadgetGraph, Multiset.mem_add] at he
    rcases he with (he | he) | he
    · rw [hadBalancedTEdges] at he
      have hbase : e ∈ hadTEdges e₀ := mem_of_mem_replicateMultiset he
      rw [hadTEdges, Multiset.mem_map] at hbase
      obtain ⟨⟨c, j⟩, _, rfl⟩ := hbase
      fin_cases j
      · constructor
        · refine Finset.mem_image.mpr
            ⟨Sum.inr (Sum.inr (Sum.inl c)), Finset.mem_univ _, ?_⟩
          rfl
        · refine Finset.mem_image.mpr
            ⟨Sum.inr (Sum.inl (rep (hadPsiE e₀.rel) (bLoc c 0))),
              Finset.mem_univ _, ?_⟩
          rfl
      · constructor
        · refine Finset.mem_image.mpr
            ⟨Sum.inr (Sum.inr (Sum.inl c)), Finset.mem_univ _, ?_⟩
          rfl
        · refine Finset.mem_image.mpr
            ⟨Sum.inr (Sum.inl (rep (hadPsiE e₀.rel) (bLoc c 1))),
              Finset.mem_univ _, ?_⟩
          rfl
      · constructor
        · refine Finset.mem_image.mpr
            ⟨Sum.inr (Sum.inr (Sum.inl c)), Finset.mem_univ _, ?_⟩
          rfl
        · refine Finset.mem_image.mpr
            ⟨Sum.inr (Sum.inl (rep (hadPsiE e₀.rel) (bLoc c 2))),
              Finset.mem_univ _, ?_⟩
          rfl
    · rw [hadBalancedPEdges] at he
      have hbase : e ∈ hadPEdges e₀ := mem_of_mem_replicateMultiset he
      rw [hadPEdges, Multiset.mem_map] at hbase
      obtain ⟨⟨⟨i, f⟩, j⟩, _, rfl⟩ := hbase
      fin_cases j
      · constructor
        · refine Finset.mem_image.mpr
            ⟨Sum.inr (Sum.inr (Sum.inr (i, f))), Finset.mem_univ _, ?_⟩
          rfl
        · refine Finset.mem_image.mpr
            ⟨Sum.inr (Sum.inl (rep (hadPsiE e₀.rel) f)),
              Finset.mem_univ _, ?_⟩
          rfl
      · constructor
        · refine Finset.mem_image.mpr
            ⟨Sum.inr (Sum.inr (Sum.inr (i, f))), Finset.mem_univ _, ?_⟩
          rfl
        · refine Finset.mem_image.mpr
            ⟨Sum.inr (Sum.inl
                (rep (hadPsiE e₀.rel) (addBasis i f))),
              Finset.mem_univ _, ?_⟩
          rfl
      · constructor
        · refine Finset.mem_image.mpr
            ⟨Sum.inr (Sum.inr (Sum.inr (i, f))), Finset.mem_univ _, ?_⟩
          rfl
        · rcases h : (hadCoordEquiv S).symm i with q | q
          · refine Finset.mem_image.mpr
              ⟨Sum.inl (Sum.inl q), Finset.mem_univ _, ?_⟩
            simp [hadPEdge, hadXVar, h, hadamardSharedLocalVarMap]
          · refine Finset.mem_image.mpr
              ⟨Sum.inl (Sum.inr q), Finset.mem_univ _, ?_⟩
            simp [hadPEdge, hadXVar, h, hadamardSharedLocalVarMap]
    · rw [hadBalancedWEdges] at he
      have hw : e = hadWEdge e₀ := Multiset.eq_of_mem_replicate he
      subst hw
      constructor <;>
        refine Finset.mem_image.mpr
          ⟨Sum.inl (Sum.inl (Classical.arbitrary (HadCoord S))),
            Finset.mem_univ _, ?_⟩
      · simp [hadWEdge, hadamardSharedLocalVarMap]
      · simp [hadWEdge, hadamardSharedLocalVarMap]
  rcases hxe with hxe | hxe
  · subst x
    exact hendpoints.1
  · subst x
    exact hendpoints.2

/-! ## Completion of a padded local block -/

/-- The paper's modified assignment tester: complete the full padded local
vertex image and use the raw gadget's relation on its existing endpoint pairs;
new pairs receive the trivially satisfied full relation. -/
noncomputable def hadamardSharedBipartitePaddedGadget
    {X Y : Type u}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : ConstraintEdge (X ⊕ Y) S) :
    ConstraintGraph (HadGVar (X ⊕ Y) S) (Fin 8) where
  edges :=
    ((hadamardSharedBipartitePaddedLocalImage e).product
      (hadamardSharedBipartitePaddedLocalImage e)).val.map fun p =>
      { fst := p.1
        snd := p.2
        rel := completeCarrierRel (hadBalancedGadgetGraph e) p.1 p.2 }

omit [Nonempty S] in
theorem hadamardSharedBipartitePaddedGadget_numEdges
    {X Y : Type u}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : ConstraintEdge (X ⊕ Y) S) :
    (hadamardSharedBipartitePaddedGadget e).numEdges =
      (hadamardSharedBipartitePaddedLocalImage e).card ^ 2 := by
  unfold hadamardSharedBipartitePaddedGadget ConstraintGraph.numEdges
  rw [Multiset.card_map]
  simp [pow_two]

omit [Nonempty S] in
theorem hadamardSharedBipartitePaddedGadget_numEdges_of_bipartite
    {X Y : Type u}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : ConstraintEdge (X ⊕ Y) S)
    (hfst : ∃ x : X, e.fst = Sum.inl x)
    (hsnd : ∃ y : Y, e.snd = Sum.inr y) :
    (hadamardSharedBipartitePaddedGadget e).numEdges =
      Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 := by
  rw [hadamardSharedBipartitePaddedGadget_numEdges,
    hadamardSharedBipartitePaddedLocalImage_card e hfst hsnd]

omit [Nonempty S] in
theorem hadamardSharedBipartitePaddedGadget_satisfies_iff
    {X Y : Type u}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : ConstraintEdge (X ⊕ Y) S)
    (σ : Assignment (HadGVar (X ⊕ Y) S) (Fin 8)) :
    (hadBalancedGadgetGraph e).Satisfies σ ↔
      (hadamardSharedBipartitePaddedGadget e).Satisfies σ := by
  constructor
  · intro h f hf
    unfold hadamardSharedBipartitePaddedGadget at hf
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hf
    have hrel :
        (σ p.1, σ p.2) ∈
          completeCarrierRel (hadBalancedGadgetGraph e) p.1 p.2 := by
      unfold completeCarrierRel
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro g hg hfst hsnd
      have hsat := h g hg
      simpa [hfst, hsnd, SatisfiesEdge] using hsat
    simpa [SatisfiesEdge] using hrel
  · intro h f hf
    have hfst : f.fst ∈ hadamardSharedBipartitePaddedLocalImage e :=
      hadamardSharedBipartiteGadget_support_mem_paddedLocalImage e
        (by
          unfold supportVertices
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨f, hf, Or.inl rfl⟩⟩)
    have hsnd : f.snd ∈ hadamardSharedBipartitePaddedLocalImage e :=
      hadamardSharedBipartiteGadget_support_mem_paddedLocalImage e
        (by
          unfold supportVertices
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨f, hf, Or.inr rfl⟩⟩)
    have hp :
        (f.fst, f.snd) ∈
          (hadamardSharedBipartitePaddedLocalImage e).product
            (hadamardSharedBipartitePaddedLocalImage e) :=
      Finset.mem_product.mpr ⟨hfst, hsnd⟩
    have hfcomp :
        ({ fst := f.fst
           snd := f.snd
           rel := completeCarrierRel (hadBalancedGadgetGraph e) f.fst f.snd } :
          ConstraintEdge (HadGVar (X ⊕ Y) S) (Fin 8)) ∈
          (hadamardSharedBipartitePaddedGadget e).edges := by
      unfold hadamardSharedBipartitePaddedGadget
      exact Multiset.mem_map.mpr ⟨(f.fst, f.snd), Finset.mem_val.mpr hp, rfl⟩
    have hsat := h _ hfcomp
    have hpair :
        (σ f.fst, σ f.snd) ∈
          completeCarrierRel (hadBalancedGadgetGraph e) f.fst f.snd := by
      simpa [SatisfiesEdge] using hsat
    have hpair' := Finset.mem_filter.mp hpair
    simpa [SatisfiesEdge] using hpair'.2 f hf rfl rfl

/-! ## Incidence-preserving composition of the padded blocks -/

/-- The paper's padded composition, retaining one local tester block for each
explicit source-edge incidence.  The source graph is a multiset, so parallel
incidences remain separate blocks. -/
noncomputable def edgeGameHadamardBipartitePaddedCompose
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E) :
    ConstraintGraph (HadGVar (X ⊕ Y) S) (Fin 8) :=
  composeWith (fun e => hadamardSharedBipartitePaddedGadget e)
    (edgeGameConstraintGraph G)

omit [Nonempty S] in
theorem edgeGameHadamardBipartitePaddedCompose_numEdges
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E) :
    (edgeGameHadamardBipartitePaddedCompose G).numEdges =
      Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * Fintype.card E := by
  classical
  unfold edgeGameHadamardBipartitePaddedCompose composeWith ConstraintGraph.numEdges
  rw [Multiset.card_bind]
  simp only [edgeGameConstraintGraph, Multiset.map_map]
  change
    ((Finset.univ : Finset E).val.map
      (fun e =>
        (hadamardSharedBipartitePaddedGadget
          (edgeGameConstraintEdge G e)).numEdges)).sum =
      Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * Fintype.card E
  have hblock :
      ∀ e : E,
        (hadamardSharedBipartitePaddedGadget
          (edgeGameConstraintEdge G e)).numEdges =
          Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 := by
    intro e
    apply hadamardSharedBipartitePaddedGadget_numEdges_of_bipartite
    · exact ⟨G.left e, rfl⟩
    · exact ⟨G.right e, rfl⟩
  rw [Multiset.map_congr rfl (fun e _ => hblock e)]
  simp [Nat.mul_comm]

/-! ## Paper support carrier for the padded blocks -/

/-- The paper's padded carrier: only variables occurring in the padded block of some edge-game
incidence are retained.  The endpoint `X` variables are shared across incidences, while the
local variables remain indexed by their source constraint edge. -/
noncomputable def edgeGameHadamardBipartitePaddedSupport
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E) : Finset (HadGVar (X ⊕ Y) S) := by
  classical
  exact Finset.univ.filter
    (fun z => ∃ e : E,
      z ∈ hadamardSharedBipartitePaddedLocalImage (edgeGameConstraintEdge G e))

/-- Vertex type of the padded support carrier. -/
abbrev edgeGameHadamardBipartitePaddedSupportVertex
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E) :=
  {z : HadGVar (X ⊕ Y) S // z ∈ edgeGameHadamardBipartitePaddedSupport G}

omit [Nonempty S] in
theorem edgeGameHadamardBipartitePaddedSupport_mem
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E) (e : E)
    {z : HadGVar (X ⊕ Y) S}
    (hz : z ∈ hadamardSharedBipartitePaddedLocalImage
      (edgeGameConstraintEdge G e)) :
    z ∈ edgeGameHadamardBipartitePaddedSupport G := by
  unfold edgeGameHadamardBipartitePaddedSupport
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e, hz⟩⟩

omit [Nonempty S] in
theorem edgeGameHadamardBipartitePaddedSupport_mem_of_occurrence
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E)
    (r : Occ (edgeGameConstraintGraph G))
    {z : HadGVar (X ⊕ Y) S}
    (hz : z ∈ hadamardSharedBipartitePaddedLocalImage
      (occAt (edgeGameConstraintGraph G) r)) :
    z ∈ edgeGameHadamardBipartitePaddedSupport G := by
  classical
  have hsource : occAt (edgeGameConstraintGraph G) r ∈
      (edgeGameConstraintGraph G).edges :=
    occAt_mem_edges _ _
  unfold edgeGameConstraintGraph at hsource hz
  rw [Multiset.mem_map] at hsource
  obtain ⟨e, he, heq⟩ := hsource
  apply edgeGameHadamardBipartitePaddedSupport_mem G e
  simpa [heq] using hz

/-- The padded local block, with its vertices embedded into the paper support carrier. -/
abbrev edgeGameHadamardBipartitePaddedSupportLocalVertex
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E) (e : E) :=
  {z : edgeGameHadamardBipartitePaddedSupportVertex G //
    z.1 ∈ hadamardSharedBipartitePaddedLocalImage (edgeGameConstraintEdge G e)}

/-- The padded local block of incidence `e`, as a subtype of the support carrier, is in bijection
with the padded local image of the corresponding source constraint edge. -/
noncomputable def edgeGameHadamardBipartitePaddedSupportLocalVertexEquiv
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E) (e : E) :
    edgeGameHadamardBipartitePaddedSupportLocalVertex G e ≃
      {z : HadGVar (X ⊕ Y) S //
        z ∈ hadamardSharedBipartitePaddedLocalImage
          (edgeGameConstraintEdge G e)} where
  toFun z := ⟨z.1.1, z.2⟩
  invFun z :=
    ⟨⟨z.1, edgeGameHadamardBipartitePaddedSupport_mem G e z.2⟩, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Nonempty S] in
theorem edgeGameHadamardBipartitePaddedSupportLocalVertex_card
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E) (e : E) :
    Fintype.card (edgeGameHadamardBipartitePaddedSupportLocalVertex G e) =
      Fintype.card (hadamardOccurrenceLocalVarModel S) := by
  classical
  rw [Fintype.card_congr
    (edgeGameHadamardBipartitePaddedSupportLocalVertexEquiv G e)]
  rw [show Fintype.card
      {z : HadGVar (X ⊕ Y) S //
        z ∈ hadamardSharedBipartitePaddedLocalImage
          (edgeGameConstraintEdge G e)} =
      (hadamardSharedBipartitePaddedLocalImage
        (edgeGameConstraintEdge G e)).card by simp]
  exact hadamardSharedBipartitePaddedLocalImage_card
    (edgeGameConstraintEdge G e)
    ⟨G.left e, rfl⟩ ⟨G.right e, rfl⟩

/-- A complete tester block on the support carrier.  Its relation is the raw gadget relation on
existing pairs and the full relation on the padding pairs. -/
noncomputable def edgeGameHadamardBipartitePaddedSupportGadget
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E) (e : E) :
    ConstraintGraph (edgeGameHadamardBipartitePaddedSupportVertex G) (Fin 8) where
  edges :=
    ((Finset.univ : Finset (edgeGameHadamardBipartitePaddedSupportLocalVertex G e)).product
      (Finset.univ : Finset (edgeGameHadamardBipartitePaddedSupportLocalVertex G e))).val.map
      (fun p =>
        { fst := p.1.1
          snd := p.2.1
          rel := completeCarrierRel (hadBalancedGadgetGraph
            (edgeGameConstraintEdge G e)) p.1.1.1 p.2.1.1 })

/-- Extend an assignment on the padded support carrier to all raw Hadamard variables, by `0` off
the support. -/
def edgeGameHadamardBipartitePaddedSupportExtendAssignment
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E)
    (σ : Assignment (edgeGameHadamardBipartitePaddedSupportVertex G) (Fin 8)) :
    Assignment (HadGVar (X ⊕ Y) S) (Fin 8) :=
  fun z => if h : z ∈ edgeGameHadamardBipartitePaddedSupport G then σ ⟨z, h⟩ else 0

omit [Nonempty S] in
set_option maxHeartbeats 1500000 in
theorem edgeGameHadamardBipartitePaddedSupportGadget_satisfies_iff
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E) (e : E)
    (σ : Assignment (edgeGameHadamardBipartitePaddedSupportVertex G) (Fin 8)) :
    (edgeGameHadamardBipartitePaddedSupportGadget G e).Satisfies σ ↔
      (hadBalancedGadgetGraph (edgeGameConstraintEdge G e)).Satisfies
        (edgeGameHadamardBipartitePaddedSupportExtendAssignment G σ) := by
  classical
  constructor
  · intro h f hf
    have hfstImage :
        f.fst ∈ hadamardSharedBipartitePaddedLocalImage
          (edgeGameConstraintEdge G e) := by
      apply hadamardSharedBipartiteGadget_support_mem_paddedLocalImage
        (edgeGameConstraintEdge G e)
      unfold supportVertices
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨f, hf, Or.inl rfl⟩⟩
    have hsndImage :
        f.snd ∈ hadamardSharedBipartitePaddedLocalImage
          (edgeGameConstraintEdge G e) := by
      apply hadamardSharedBipartiteGadget_support_mem_paddedLocalImage
        (edgeGameConstraintEdge G e)
      unfold supportVertices
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨f, hf, Or.inr rfl⟩⟩
    let a : edgeGameHadamardBipartitePaddedSupportLocalVertex G e :=
      ⟨⟨f.fst, edgeGameHadamardBipartitePaddedSupport_mem G e hfstImage⟩, hfstImage⟩
    let b : edgeGameHadamardBipartitePaddedSupportLocalVertex G e :=
      ⟨⟨f.snd, edgeGameHadamardBipartitePaddedSupport_mem G e hsndImage⟩, hsndImage⟩
    have hab :
        ({ fst := a.1
           snd := b.1
           rel := completeCarrierRel (hadBalancedGadgetGraph
             (edgeGameConstraintEdge G e)) a.1.1 b.1.1 } :
          ConstraintEdge (edgeGameHadamardBipartitePaddedSupportVertex G) (Fin 8)) ∈
          (edgeGameHadamardBipartitePaddedSupportGadget G e).edges := by
      unfold edgeGameHadamardBipartitePaddedSupportGadget
      exact Multiset.mem_map.mpr
        ⟨(a, b),
          Finset.mem_val.mpr
            (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩), rfl⟩
    have hsat := h _ hab
    have hrel :
        ((edgeGameHadamardBipartitePaddedSupportExtendAssignment G σ) f.fst,
          (edgeGameHadamardBipartitePaddedSupportExtendAssignment G σ) f.snd) ∈
          completeCarrierRel (hadBalancedGadgetGraph (edgeGameConstraintEdge G e))
            f.fst f.snd := by
      simpa [a, b, edgeGameHadamardBipartitePaddedSupportExtendAssignment,
        edgeGameHadamardBipartitePaddedSupport_mem G e hfstImage,
        edgeGameHadamardBipartitePaddedSupport_mem G e hsndImage,
        SatisfiesEdge] using hsat
    have hrel' := Finset.mem_filter.mp hrel
    exact hrel'.2 f hf rfl rfl
  · intro h f hf
    unfold edgeGameHadamardBipartitePaddedSupportGadget at hf
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hf
    have hrel :
        ((edgeGameHadamardBipartitePaddedSupportExtendAssignment G σ)
            p.1.1.1,
          (edgeGameHadamardBipartitePaddedSupportExtendAssignment G σ)
            p.2.1.1) ∈
          completeCarrierRel (hadBalancedGadgetGraph (edgeGameConstraintEdge G e))
            p.1.1.1 p.2.1.1 := by
      unfold completeCarrierRel
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro g hg hfst hsnd
      have hsat := h g hg
      simpa [SatisfiesEdge,
        edgeGameHadamardBipartitePaddedSupportExtendAssignment,
        p.1.1.2, p.2.1.2, hfst, hsnd] using hsat
    simpa [SatisfiesEdge,
      edgeGameHadamardBipartitePaddedSupportExtendAssignment,
      p.1.1.2, p.2.1.2] using hrel

omit [Nonempty S] in
theorem edgeGameHadamardBipartitePaddedSupportGadget_numEdges
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E) (e : E) :
    (edgeGameHadamardBipartitePaddedSupportGadget G e).numEdges =
      Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 := by
  unfold edgeGameHadamardBipartitePaddedSupportGadget ConstraintGraph.numEdges
  rw [Multiset.card_map]
  simp [pow_two, edgeGameHadamardBipartitePaddedSupportLocalVertex_card G e]

/-- The support-restricted padded composition, with one complete block per source incidence. -/
noncomputable def edgeGameHadamardBipartitePaddedSupportCompose
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E) :
    ConstraintGraph (edgeGameHadamardBipartitePaddedSupportVertex G) (Fin 8) where
  edges :=
    (Finset.univ : Finset E).val.bind
      (fun e => (edgeGameHadamardBipartitePaddedSupportGadget G e).edges)

omit [Nonempty S] in
theorem edgeGameHadamardBipartitePaddedSupportCompose_numEdges
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E) :
    (edgeGameHadamardBipartitePaddedSupportCompose G).numEdges =
      Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * Fintype.card E := by
  classical
  unfold edgeGameHadamardBipartitePaddedSupportCompose ConstraintGraph.numEdges
  rw [Multiset.card_bind]
  change
    ((Finset.univ : Finset E).val.map
      (fun e =>
        (edgeGameHadamardBipartitePaddedSupportGadget G e).numEdges)).sum =
      Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * Fintype.card E
  rw [Multiset.map_congr rfl (fun e _ =>
    edgeGameHadamardBipartitePaddedSupportGadget_numEdges G e)]
  simp [Nat.mul_comm]

omit [Nonempty S] in
/-- The padded support carrier has at most one fixed local model per source incidence. -/
theorem edgeGameHadamardBipartitePaddedSupportVertex_card_le
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E) :
    Fintype.card (edgeGameHadamardBipartitePaddedSupportVertex G) ≤
      Fintype.card E * Fintype.card (hadamardOccurrenceLocalVarModel S) := by
  classical
  have hsub :
      edgeGameHadamardBipartitePaddedSupport G ⊆
        (Finset.univ : Finset E).biUnion (fun e =>
          hadamardSharedBipartitePaddedLocalImage (edgeGameConstraintEdge G e)) := by
    intro z hz
    unfold edgeGameHadamardBipartitePaddedSupport at hz
    obtain ⟨e, he⟩ := (Finset.mem_filter.mp hz).2
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, he⟩
  calc
    Fintype.card (edgeGameHadamardBipartitePaddedSupportVertex G) =
        (edgeGameHadamardBipartitePaddedSupport G).card := by
      simp [edgeGameHadamardBipartitePaddedSupportVertex]
    _ ≤ ((Finset.univ : Finset E).biUnion (fun e =>
          hadamardSharedBipartitePaddedLocalImage (edgeGameConstraintEdge G e))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ e : E,
        (hadamardSharedBipartitePaddedLocalImage
          (edgeGameConstraintEdge G e)).card := by
      simpa using
        (Finset.card_biUnion_le
          (s := (Finset.univ : Finset E))
          (t := fun e =>
            hadamardSharedBipartitePaddedLocalImage (edgeGameConstraintEdge G e)))
    _ ≤ ∑ _e : E, Fintype.card (hadamardOccurrenceLocalVarModel S) := by
      apply Finset.sum_le_sum
      intro e he
      rw [hadamardSharedBipartitePaddedLocalImage_card
        (edgeGameConstraintEdge G e) ⟨G.left e, rfl⟩ ⟨G.right e, rfl⟩]
    _ = Fintype.card E * Fintype.card (hadamardOccurrenceLocalVarModel S) := by
      simp

omit [Nonempty S] in
set_option maxHeartbeats 1500000 in
/-- A fixed support vertex occurs in at most `D` padded source blocks. -/
theorem edgeGameHadamardBipartitePaddedSupport_localImage_fiber_card_le
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E] [Nonempty E]
    (G : EdgeGame X Y S S E) {D : ℕ}
    (hG : G.IsBiregular D)
    (u : edgeGameHadamardBipartitePaddedSupportVertex G) :
    Fintype.card {e : E //
      u.1 ∈ hadamardSharedBipartitePaddedLocalImage (edgeGameConstraintEdge G e)} ≤ D := by
  classical
  have himage_left (e : E) (x : X) (q : HadCoord S)
      (hz : HadGVar.X (Sum.inl x : X ⊕ Y) q ∈
        hadamardSharedBipartitePaddedLocalImage (edgeGameConstraintEdge G e)) :
      G.left e = x := by
    obtain ⟨m, hm, hxm⟩ := Finset.mem_image.mp hz
    cases m with
    | inl m =>
        cases m with
        | inl q' =>
            simp [hadamardSharedLocalVarMap] at hxm
            simpa [edgeGameConstraintEdge] using hxm.1
        | inr q' =>
            simp [hadamardSharedLocalVarMap, edgeGameConstraintEdge] at hxm
    | inr m =>
        cases m with
        | inl f => simp [hadamardSharedLocalVarMap, edgeGameConstraintEdge] at hxm
        | inr m =>
            cases m with
            | inl c => simp [hadamardSharedLocalVarMap, edgeGameConstraintEdge] at hxm
            | inr p => simp [hadamardSharedLocalVarMap, edgeGameConstraintEdge] at hxm
  have himage_right (e : E) (y : Y) (q : HadCoord S)
      (hz : HadGVar.X (Sum.inr y : X ⊕ Y) q ∈
        hadamardSharedBipartitePaddedLocalImage (edgeGameConstraintEdge G e)) :
      G.right e = y := by
    obtain ⟨m, hm, hxm⟩ := Finset.mem_image.mp hz
    cases m with
    | inl m =>
        cases m with
        | inl q' =>
            simp [hadamardSharedLocalVarMap, edgeGameConstraintEdge] at hxm
        | inr q' =>
            simp [hadamardSharedLocalVarMap] at hxm
            simpa [edgeGameConstraintEdge] using hxm.1
    | inr m =>
        cases m with
        | inl f => simp [hadamardSharedLocalVarMap, edgeGameConstraintEdge] at hxm
        | inr m =>
            cases m with
            | inl c => simp [hadamardSharedLocalVarMap, edgeGameConstraintEdge] at hxm
            | inr p => simp [hadamardSharedLocalVarMap, edgeGameConstraintEdge] at hxm
  have himage_edge {e₀ : ConstraintEdge (X ⊕ Y) S} {x : HadGVar (X ⊕ Y) S}
      (hshape :
        (∃ f, x = HadGVar.L e₀ f) ∨
          (∃ c, x = HadGVar.ZT e₀ c) ∨
          (∃ p, x = HadGVar.ZP e₀ p))
      (e : E)
      (hz : x ∈
        hadamardSharedBipartitePaddedLocalImage (edgeGameConstraintEdge G e)) :
      edgeGameConstraintEdge G e = e₀ := by
    obtain ⟨m, hm, hxm⟩ := Finset.mem_image.mp hz
    rcases hshape with ⟨f, rfl⟩ | ⟨c, rfl⟩ | ⟨p, rfl⟩
    · cases m with
      | inl m => cases m with
        | inl q => simp [hadamardSharedLocalVarMap] at hxm
        | inr q => simp [hadamardSharedLocalVarMap] at hxm
      | inr m =>
          cases m with
          | inl f' =>
              simp [hadamardSharedLocalVarMap] at hxm
              exact hxm.1
          | inr m =>
              cases m with
              | inl c => simp [hadamardSharedLocalVarMap] at hxm
              | inr p => simp [hadamardSharedLocalVarMap] at hxm
    · cases m with
      | inl m => cases m with
        | inl q => simp [hadamardSharedLocalVarMap] at hxm
        | inr q => simp [hadamardSharedLocalVarMap] at hxm
      | inr m =>
          cases m with
          | inl f => simp [hadamardSharedLocalVarMap] at hxm
          | inr m =>
              cases m with
              | inl c' =>
                  simp [hadamardSharedLocalVarMap] at hxm
                  exact hxm.1
              | inr p => simp [hadamardSharedLocalVarMap] at hxm
    · cases m with
      | inl m => cases m with
        | inl q => simp [hadamardSharedLocalVarMap] at hxm
        | inr q => simp [hadamardSharedLocalVarMap] at hxm
      | inr m =>
          cases m with
          | inl f => simp [hadamardSharedLocalVarMap] at hxm
          | inr m =>
              cases m with
              | inl c => simp [hadamardSharedLocalVarMap] at hxm
              | inr p' =>
                  simp [hadamardSharedLocalVarMap] at hxm
                  exact hxm.1
  have hcard_left (A : Finset E) (x : X)
      (hP : ∀ e, e ∈ A → G.left e = x) :
      A.card ≤ D := by
    let j : A → {e : E // G.left e = x} :=
      fun e => ⟨e.1, hP e.1 e.2⟩
    have hj : Function.Injective j := by
      intro a b hab
      apply Subtype.ext
      exact congrArg (fun z : {e : E // G.left e = x} => z.1) hab
    calc
      A.card = Fintype.card A := (Fintype.card_coe A).symm
      _ ≤ Fintype.card {e : E // G.left e = x} := Fintype.card_le_of_injective j hj
      _ = D := by
        rw [Fintype.card_subtype]
        change (Finset.univ.filter (fun e : E => G.left e = x)).card = D
        have hx := hG.1 x
        unfold EdgeGame.leftDegree at hx
        rw [Finset.filter_congr_decidable] at hx
        exact hx
  have hcard_right (A : Finset E) (y : Y)
      (hP : ∀ e, e ∈ A → G.right e = y) :
      A.card ≤ D := by
    let j : A → {e : E // G.right e = y} :=
      fun e => ⟨e.1, hP e.1 e.2⟩
    have hj : Function.Injective j := by
      intro a b hab
      apply Subtype.ext
      exact congrArg (fun z : {e : E // G.right e = y} => z.1) hab
    calc
      A.card = Fintype.card A := (Fintype.card_coe A).symm
      _ ≤ Fintype.card {e : E // G.right e = y} := Fintype.card_le_of_injective j hj
      _ = D := by
        rw [Fintype.card_subtype]
        change (Finset.univ.filter (fun e : E => G.right e = y)).card = D
        have hy := hG.2 y
        unfold EdgeGame.rightDegree at hy
        rw [Finset.filter_congr_decidable] at hy
        exact hy
  rcases u with ⟨z, hz⟩
  have hsource :
      ∃ e₀ : E, z ∈
        hadamardSharedBipartitePaddedLocalImage (edgeGameConstraintEdge G e₀) := by
    unfold edgeGameHadamardBipartitePaddedSupport at hz
    exact (Finset.mem_filter.mp hz).2
  cases z with
  | X w q =>
      cases w with
      | inl x =>
          change Fintype.card {e : E //
            HadGVar.X (Sum.inl x : X ⊕ Y) q ∈
              hadamardSharedBipartitePaddedLocalImage (edgeGameConstraintEdge G e)} ≤ D
          rw [Fintype.card_subtype]
          apply hcard_left (Finset.univ.filter (fun e =>
            HadGVar.X (Sum.inl x : X ⊕ Y) q ∈
              hadamardSharedBipartitePaddedLocalImage (edgeGameConstraintEdge G e))) x
          intro e he
          exact himage_left e x q (Finset.mem_filter.mp he).2
      | inr y =>
          change Fintype.card {e : E //
            HadGVar.X (Sum.inr y : X ⊕ Y) q ∈
              hadamardSharedBipartitePaddedLocalImage (edgeGameConstraintEdge G e)} ≤ D
          rw [Fintype.card_subtype]
          apply hcard_right (Finset.univ.filter (fun e =>
            HadGVar.X (Sum.inr y : X ⊕ Y) q ∈
              hadamardSharedBipartitePaddedLocalImage (edgeGameConstraintEdge G e))) y
          intro e he
          exact himage_right e y q (Finset.mem_filter.mp he).2
  | L e₀ f =>
      obtain ⟨e₁, he₁⟩ := hsource
      change Fintype.card {e : E //
        HadGVar.L e₀ f ∈
          hadamardSharedBipartitePaddedLocalImage (edgeGameConstraintEdge G e)} ≤ D
      rw [Fintype.card_subtype]
      apply hcard_left (Finset.univ.filter (fun e =>
        HadGVar.L e₀ f ∈
          hadamardSharedBipartitePaddedLocalImage (edgeGameConstraintEdge G e)))
        (G.left e₁)
      intro e he
      have heq := himage_edge (e₀ := e₀) (x := HadGVar.L e₀ f)
        (Or.inl ⟨f, rfl⟩) e (Finset.mem_filter.mp he).2
      have heq₁ := himage_edge (e₀ := e₀) (x := HadGVar.L e₀ f)
        (Or.inl ⟨f, rfl⟩) e₁ he₁
      have hfst := congrArg ConstraintEdge.fst (heq.trans heq₁.symm)
      simpa [edgeGameConstraintEdge] using hfst
  | ZT e₀ c =>
      obtain ⟨e₁, he₁⟩ := hsource
      change Fintype.card {e : E //
        HadGVar.ZT e₀ c ∈
          hadamardSharedBipartitePaddedLocalImage (edgeGameConstraintEdge G e)} ≤ D
      rw [Fintype.card_subtype]
      apply hcard_left (Finset.univ.filter (fun e =>
        HadGVar.ZT e₀ c ∈
          hadamardSharedBipartitePaddedLocalImage (edgeGameConstraintEdge G e)))
        (G.left e₁)
      intro e he
      have heq := himage_edge (e₀ := e₀) (x := HadGVar.ZT e₀ c)
        (Or.inr (Or.inl ⟨c, rfl⟩)) e (Finset.mem_filter.mp he).2
      have heq₁ := himage_edge (e₀ := e₀) (x := HadGVar.ZT e₀ c)
        (Or.inr (Or.inl ⟨c, rfl⟩)) e₁ he₁
      have hfst := congrArg ConstraintEdge.fst (heq.trans heq₁.symm)
      simpa [edgeGameConstraintEdge] using hfst
  | ZP e₀ p =>
      obtain ⟨e₁, he₁⟩ := hsource
      change Fintype.card {e : E //
        HadGVar.ZP e₀ p ∈
          hadamardSharedBipartitePaddedLocalImage (edgeGameConstraintEdge G e)} ≤ D
      rw [Fintype.card_subtype]
      apply hcard_left (Finset.univ.filter (fun e =>
        HadGVar.ZP e₀ p ∈
          hadamardSharedBipartitePaddedLocalImage (edgeGameConstraintEdge G e)))
        (G.left e₁)
      intro e he
      have heq := himage_edge (e₀ := e₀) (x := HadGVar.ZP e₀ p)
        (Or.inr (Or.inr ⟨p, rfl⟩)) e (Finset.mem_filter.mp he).2
      have heq₁ := himage_edge (e₀ := e₀) (x := HadGVar.ZP e₀ p)
        (Or.inr (Or.inr ⟨p, rfl⟩)) e₁ he₁
      have hfst := congrArg ConstraintEdge.fst (heq.trans heq₁.symm)
      simpa [edgeGameConstraintEdge] using hfst

omit [Nonempty S] in
set_option maxHeartbeats 1500000 in
/-- The support composition has degree controlled by the source degree and local block size. -/
theorem edgeGameHadamardBipartitePaddedSupportCompose_degreeOn_le
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E] [Nonempty E]
    (G : EdgeGame X Y S S E) {D : ℕ}
    (hG : G.IsBiregular D)
    (u : edgeGameHadamardBipartitePaddedSupportVertex G) :
    (edgeGameHadamardBipartitePaddedSupportCompose G).degreeOn u ≤
      2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * D := by
  classical
  let K : ℕ := Fintype.card (hadamardOccurrenceLocalVarModel S)
  have hsource :=
    edgeGameHadamardBipartitePaddedSupport_localImage_fiber_card_le G hG u
  have hfilter_fst (e : E) :
      ((edgeGameHadamardBipartitePaddedSupportGadget G e).edges.filter
        (fun f => f.fst = u)).card ≤
        if u.1 ∈ hadamardSharedBipartitePaddedLocalImage
            (edgeGameConstraintEdge G e) then K ^ 2 else 0 := by
    by_cases he : u.1 ∈ hadamardSharedBipartitePaddedLocalImage
        (edgeGameConstraintEdge G e)
    · rw [ite_eq_left he]
      calc
        ((edgeGameHadamardBipartitePaddedSupportGadget G e).edges.filter
            (fun f => f.fst = u)).card ≤
            (edgeGameHadamardBipartitePaddedSupportGadget G e).numEdges := by
          exact Multiset.card_le_card (Multiset.filter_le _ _)
        _ = K ^ 2 := by
          rw [edgeGameHadamardBipartitePaddedSupportGadget_numEdges]
    · rw [ite_eq_right he]
      have hnil :
          (edgeGameHadamardBipartitePaddedSupportGadget G e).edges.filter
              (fun f => f.fst = u) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro f hf
        obtain ⟨p, _hp, rfl⟩ := Multiset.mem_map.mp hf
        intro hfst
        have hfst' : (p.1.1 : edgeGameHadamardBipartitePaddedSupportVertex G).1 = u.1 :=
          congrArg (fun z : edgeGameHadamardBipartitePaddedSupportVertex G => z.1) hfst
        exact he (by simpa [hfst'] using p.1.2)
      rw [hnil]
      simp
  have hfilter_snd (e : E) :
      ((edgeGameHadamardBipartitePaddedSupportGadget G e).edges.filter
        (fun f => f.snd = u)).card ≤
        if u.1 ∈ hadamardSharedBipartitePaddedLocalImage
            (edgeGameConstraintEdge G e) then K ^ 2 else 0 := by
    by_cases he : u.1 ∈ hadamardSharedBipartitePaddedLocalImage
        (edgeGameConstraintEdge G e)
    · rw [ite_eq_left he]
      calc
        ((edgeGameHadamardBipartitePaddedSupportGadget G e).edges.filter
            (fun f => f.snd = u)).card ≤
            (edgeGameHadamardBipartitePaddedSupportGadget G e).numEdges := by
          exact Multiset.card_le_card (Multiset.filter_le _ _)
        _ = K ^ 2 := by
          rw [edgeGameHadamardBipartitePaddedSupportGadget_numEdges]
    · rw [ite_eq_right he]
      have hnil :
          (edgeGameHadamardBipartitePaddedSupportGadget G e).edges.filter
              (fun f => f.snd = u) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro f hf
        obtain ⟨p, _hp, rfl⟩ := Multiset.mem_map.mp hf
        intro hsnd
        have hsnd' : (p.2.1 : edgeGameHadamardBipartitePaddedSupportVertex G).1 = u.1 :=
          congrArg (fun z : edgeGameHadamardBipartitePaddedSupportVertex G => z.1) hsnd
        exact he (by simpa [hsnd'] using p.2.2)
      rw [hnil]
      simp
  have hsum :
      (∑ e : E, if u.1 ∈ hadamardSharedBipartitePaddedLocalImage
          (edgeGameConstraintEdge G e) then K ^ 2 else 0) =
        K ^ 2 * Fintype.card {e : E //
          u.1 ∈ hadamardSharedBipartitePaddedLocalImage
            (edgeGameConstraintEdge G e)} := by
    have hsum' :
        K ^ 2 * Fintype.card {e : E //
            u.1 ∈ hadamardSharedBipartitePaddedLocalImage
              (edgeGameConstraintEdge G e)} =
          ∑ e : E, if u.1 ∈ hadamardSharedBipartitePaddedLocalImage
            (edgeGameConstraintEdge G e) then K ^ 2 else 0 := by
      rw [← Finset.sum_filter]
      simp [Fintype.card_subtype]
      ring
    exact hsum'.symm
  unfold edgeGameHadamardBipartitePaddedSupportCompose ConstraintGraph.degreeOn
  rw [Multiset.filter_bind, Multiset.card_bind]
  rw [Multiset.filter_bind, Multiset.card_bind]
  change (∑ e : E,
      ((edgeGameHadamardBipartitePaddedSupportGadget G e).edges.filter
        (fun f => f.fst = u)).card) +
      ∑ e : E,
        ((edgeGameHadamardBipartitePaddedSupportGadget G e).edges.filter
          (fun f => f.snd = u)).card ≤
    2 * K ^ 2 * D
  calc
    _ ≤ (∑ e : E, if u.1 ∈ hadamardSharedBipartitePaddedLocalImage
          (edgeGameConstraintEdge G e) then K ^ 2 else 0) +
          ∑ e : E, if u.1 ∈ hadamardSharedBipartitePaddedLocalImage
            (edgeGameConstraintEdge G e) then K ^ 2 else 0 := by
      exact add_le_add
        (Finset.sum_le_sum (s := Finset.univ) (fun e _ => hfilter_fst e))
        (Finset.sum_le_sum (s := Finset.univ) (fun e _ => hfilter_snd e))
    _ = 2 * K ^ 2 * Fintype.card {e : E //
          u.1 ∈ hadamardSharedBipartitePaddedLocalImage
            (edgeGameConstraintEdge G e)} := by
      rw [hsum]
      ring
    _ ≤ 2 * K ^ 2 * D := by
      exact Nat.mul_le_mul_left _ hsource
    _ = 2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * D := by
      rfl

omit [Nonempty S] in
theorem edgeGameHadamardBipartitePaddedSupportCompose_mryMaxDegree_le
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E] [Nonempty E]
    (G : EdgeGame X Y S S E) {D : ℕ}
    (hG : G.IsBiregular D) :
    mryMaxDegree (edgeGameHadamardBipartitePaddedSupportCompose G) ≤
      2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) := by
  classical
  unfold mryMaxDegree
  apply Finset.sup_le
  intro u hu
  calc
    (edgeGameHadamardBipartitePaddedSupportCompose G).degreeOn u ≤
        2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * D :=
      edgeGameHadamardBipartitePaddedSupportCompose_degreeOn_le G hG u
    _ ≤ 2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) := by
      exact Nat.mul_le_mul_left _ (Nat.le_add_right D 1)

/-- The support-restricted padded composition after canonical loop regularization. -/
noncomputable def edgeGameHadamardBipartitePaddedSupportRegularizedCompose
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E) :
    ConstraintGraph (edgeGameHadamardBipartitePaddedSupportVertex G) (Fin 8) :=
  mryRegularize (edgeGameHadamardBipartitePaddedSupportCompose G)

omit [Nonempty S] in
theorem edgeGameHadamardBipartitePaddedSupportRegularizedCompose_isRegular
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E) :
    (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G).IsRegular
      (2 * (mryMaxDegree (edgeGameHadamardBipartitePaddedSupportCompose G) + 1)) := by
  simpa [edgeGameHadamardBipartitePaddedSupportRegularizedCompose] using
    mryRegularize_isRegular (edgeGameHadamardBipartitePaddedSupportCompose G)

omit [Nonempty S] in
theorem edgeGameHadamardBipartitePaddedSupportRegularizedCompose_numEdges
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E) :
    (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G).numEdges =
      2 * (edgeGameHadamardBipartitePaddedSupportCompose G).numEdges +
        ∑ v : edgeGameHadamardBipartitePaddedSupportVertex G,
          (mryMaxDegree (edgeGameHadamardBipartitePaddedSupportCompose G) -
            (edgeGameHadamardBipartitePaddedSupportCompose G).degreeOn v + 1) := by
  simpa [edgeGameHadamardBipartitePaddedSupportRegularizedCompose] using
    mryRegularize_numEdges (edgeGameHadamardBipartitePaddedSupportCompose G)

omit [Nonempty S] in
theorem edgeGameHadamardBipartitePaddedSupportRegularizedCompose_hasSelfLoops
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E) :
    (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G).HasSelfLoops := by
  simpa [edgeGameHadamardBipartitePaddedSupportRegularizedCompose] using
    mryRegularize_hasSelfLoops (edgeGameHadamardBipartitePaddedSupportCompose G)

omit [Nonempty S] in
theorem edgeGameHadamardBipartitePaddedSupportRegularizedCompose_original_mem
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E)
    {e : ConstraintEdge
      (edgeGameHadamardBipartitePaddedSupportVertex G) (Fin 8)}
    (he : e ∈ (edgeGameHadamardBipartitePaddedSupportCompose G).edges) :
    e ∈ (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G).edges := by
  simpa [edgeGameHadamardBipartitePaddedSupportRegularizedCompose] using
    mryRegularize_original_mem (edgeGameHadamardBipartitePaddedSupportCompose G) he

omit [Nonempty S] in
set_option maxHeartbeats 1500000 in
theorem edgeGameHadamardBipartitePaddedSupportCompose_has_complete_edge_of_occurrence
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E)
    (r : Occ (edgeGameConstraintGraph G))
    {x y : edgeGameHadamardBipartitePaddedSupportVertex G}
    (hx : x.1 ∈ hadamardSharedBipartitePaddedLocalImage
      (occAt (edgeGameConstraintGraph G) r))
    (hy : y.1 ∈ hadamardSharedBipartitePaddedLocalImage
      (occAt (edgeGameConstraintGraph G) r)) :
    ∃ e ∈ (edgeGameHadamardBipartitePaddedSupportCompose G).edges,
      e.fst = x ∧ e.snd = y ∧
        e.rel = completeCarrierRel
          (hadBalancedGadgetGraph (occAt (edgeGameConstraintGraph G) r)) x.1 y.1 := by
  classical
  have hsource : occAt (edgeGameConstraintGraph G) r ∈
      (edgeGameConstraintGraph G).edges :=
    occAt_mem_edges _ _
  unfold edgeGameConstraintGraph at hsource hx hy
  rw [Multiset.mem_map] at hsource
  obtain ⟨e₀, he₀, heq⟩ := hsource
  have hx₀ : x.1 ∈ hadamardSharedBipartitePaddedLocalImage
      (edgeGameConstraintEdge G e₀) := by
    simpa [heq] using hx
  have hy₀ : y.1 ∈ hadamardSharedBipartitePaddedLocalImage
      (edgeGameConstraintEdge G e₀) := by
    simpa [heq] using hy
  let a : edgeGameHadamardBipartitePaddedSupportLocalVertex G e₀ :=
    ⟨x, hx₀⟩
  let b : edgeGameHadamardBipartitePaddedSupportLocalVertex G e₀ :=
    ⟨y, hy₀⟩
  let e' : ConstraintEdge
      (edgeGameHadamardBipartitePaddedSupportVertex G) (Fin 8) :=
    { fst := x
      snd := y
      rel := completeCarrierRel
        (hadBalancedGadgetGraph (edgeGameConstraintEdge G e₀)) x.1 y.1 }
  have he' : e' ∈
      (edgeGameHadamardBipartitePaddedSupportGadget G e₀).edges := by
    unfold e' edgeGameHadamardBipartitePaddedSupportGadget
    apply Multiset.mem_map.mpr
    refine ⟨(a, b), ?_, rfl⟩
    exact Finset.mem_val.mpr
      (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
  refine ⟨e', ?_, rfl, rfl, ?_⟩
  · unfold edgeGameHadamardBipartitePaddedSupportCompose
    rw [Multiset.mem_bind]
    exact ⟨e₀, Finset.mem_val.mpr (Finset.mem_univ _), he'⟩
  · simp [e', edgeGameConstraintGraph, heq]

/-- The Hadamard completeness lift `hadLiftAssign τ` of a source assignment `τ`, restricted to the
padded support carrier. -/
def edgeGameHadamardBipartitePaddedSupportLiftAssignment
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E)
    (τ : Assignment (X ⊕ Y) S) :
    Assignment (edgeGameHadamardBipartitePaddedSupportVertex G) (Fin 8) :=
  fun z => hadLiftAssign τ z.1

/-- Decode an assignment on the padded support carrier to a source assignment, via
`hadDecodeVal` applied to its extension by `0`. -/
def edgeGameHadamardBipartitePaddedSupportDecodeAssignment
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E)
    (σ : Assignment (edgeGameHadamardBipartitePaddedSupportVertex G) (Fin 8)) :
    Assignment (X ⊕ Y) S :=
  hadDecodeVal (edgeGameHadamardBipartitePaddedSupportExtendAssignment G σ)

omit [Nonempty S] in
set_option maxHeartbeats 1500000 in
theorem edgeGameHadamardBipartitePaddedSupportCompose_satisfies_of_source
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E)
    (τ : Assignment (X ⊕ Y) S)
    (hτ : (edgeGameConstraintGraph G).Satisfies τ) :
    (edgeGameHadamardBipartitePaddedSupportCompose G).Satisfies
      (edgeGameHadamardBipartitePaddedSupportLiftAssignment G τ) := by
  intro f hf
  unfold edgeGameHadamardBipartitePaddedSupportCompose at hf
  rw [Multiset.mem_bind] at hf
  obtain ⟨e, he, hf⟩ := hf
  have hsource :
      SatisfiesEdge τ (edgeGameConstraintEdge G e) := by
    apply hτ
    unfold edgeGameConstraintGraph
    rw [Multiset.mem_map]
    exact ⟨e, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
  apply (edgeGameHadamardBipartitePaddedSupportGadget_satisfies_iff G e
    (edgeGameHadamardBipartitePaddedSupportLiftAssignment G τ)).mpr
  have hraw :=
    hadBalancedGadgetGraph_sat_lift τ (edgeGameConstraintEdge G e) hsource
  intro g hg
  have hfstImage :
      g.fst ∈ hadamardSharedBipartitePaddedLocalImage
        (edgeGameConstraintEdge G e) := by
    apply hadamardSharedBipartiteGadget_support_mem_paddedLocalImage
      (edgeGameConstraintEdge G e)
    unfold supportVertices
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨g, hg, Or.inl rfl⟩⟩
  have hsndImage :
      g.snd ∈ hadamardSharedBipartitePaddedLocalImage
        (edgeGameConstraintEdge G e) := by
    apply hadamardSharedBipartiteGadget_support_mem_paddedLocalImage
      (edgeGameConstraintEdge G e)
    unfold supportVertices
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨g, hg, Or.inr rfl⟩⟩
  have hfstSupport :=
    edgeGameHadamardBipartitePaddedSupport_mem G e hfstImage
  have hsndSupport :=
    edgeGameHadamardBipartitePaddedSupport_mem G e hsndImage
  have hfstValue :
      edgeGameHadamardBipartitePaddedSupportExtendAssignment G
          (edgeGameHadamardBipartitePaddedSupportLiftAssignment G τ) g.fst =
        hadLiftAssign τ g.fst := by
    simp [edgeGameHadamardBipartitePaddedSupportExtendAssignment,
      edgeGameHadamardBipartitePaddedSupportLiftAssignment, hfstSupport]
  have hsndValue :
      edgeGameHadamardBipartitePaddedSupportExtendAssignment G
          (edgeGameHadamardBipartitePaddedSupportLiftAssignment G τ) g.snd =
        hadLiftAssign τ g.snd := by
    simp [edgeGameHadamardBipartitePaddedSupportExtendAssignment,
      edgeGameHadamardBipartitePaddedSupportLiftAssignment, hsndSupport]
  change
    (edgeGameHadamardBipartitePaddedSupportExtendAssignment G
        (edgeGameHadamardBipartitePaddedSupportLiftAssignment G τ) g.fst,
      edgeGameHadamardBipartitePaddedSupportExtendAssignment G
        (edgeGameHadamardBipartitePaddedSupportLiftAssignment G τ) g.snd) ∈ g.rel
  rw [hfstValue, hsndValue]
  exact hraw g hg
  simpa using hf

set_option maxHeartbeats 1500000 in
theorem edgeGameHadamardBipartitePaddedSupportCompose_source_satisfies_of_composed
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E)
    (σ : Assignment (edgeGameHadamardBipartitePaddedSupportVertex G) (Fin 8))
    (hσ : (edgeGameHadamardBipartitePaddedSupportCompose G).Satisfies σ) :
    (edgeGameConstraintGraph G).Satisfies
      (edgeGameHadamardBipartitePaddedSupportDecodeAssignment G σ) := by
  intro e he
  unfold edgeGameConstraintGraph at he
  rw [Multiset.mem_map] at he
  obtain ⟨e₀, he₀, rfl⟩ := he
  have hcomp :
      (edgeGameHadamardBipartitePaddedSupportGadget G e₀).Satisfies σ := by
    intro f hf
    apply hσ
    unfold edgeGameHadamardBipartitePaddedSupportCompose
    rw [Multiset.mem_bind]
    exact ⟨e₀, Finset.mem_val.mpr (Finset.mem_univ _), hf⟩
  have hraw :
      (hadBalancedGadgetGraph (edgeGameConstraintEdge G e₀)).Satisfies
        (edgeGameHadamardBipartitePaddedSupportExtendAssignment G σ) :=
    (edgeGameHadamardBipartitePaddedSupportGadget_satisfies_iff G e₀ σ).mp hcomp
  have hmem : edgeGameConstraintEdge G e₀ ∈ occList (edgeGameConstraintGraph G) := by
    unfold occList
    apply Multiset.mem_toList.mpr
    unfold edgeGameConstraintGraph
    rw [Multiset.mem_map]
    exact ⟨e₀, he₀, rfl⟩
  obtain ⟨r, hr⟩ := List.mem_iff_get.mp hmem
  have hoc : occAt (edgeGameConstraintGraph G) r = edgeGameConstraintEdge G e₀ := by
    change (occList (edgeGameConstraintGraph G)).get r = edgeGameConstraintEdge G e₀
    exact hr
  have hdecoded :=
    hadamardSharedGadget_satisfies_implies_decoded_edge_satisfies
      (edgeGameConstraintGraph G) r
      (edgeGameHadamardBipartitePaddedSupportExtendAssignment G σ)
      (by rw [hoc]; exact hraw)
  rw [hoc] at hdecoded
  exact hdecoded

set_option maxHeartbeats 1500000 in
/-- A satisfying powered support carrier decodes to a satisfying source assignment. -/
theorem edgeGameHadamardBipartitePaddedSupportRegularizedCompose_power_satisfiable_implies_source_satisfiable
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E) {d : ℕ}
    (hreg :
      (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G).IsRegular d)
    (hpower :
      (power (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G) hreg 2).Satisfiable) :
    (edgeGameConstraintGraph G).Satisfiable := by
  let R := edgeGameHadamardBipartitePaddedSupportRegularizedCompose G
  have hcover : ∀ u x : edgeGameHadamardBipartitePaddedSupportVertex G,
      x ∈ ballFinset R hreg 2 u →
        ∃ choices : Fin 2 → Fin d,
          walkEnd R hreg 2 u choices = x ∧
          ({fst := u, snd := x, rel := poweredRel R hreg 2 u x} :
            ConstraintEdge (edgeGameHadamardBipartitePaddedSupportVertex G)
              (BallAlphabet (S := Fin 8) d 2)) ∈ powerEdges R hreg 2 := by
    intro u x hx
    exact exists_power_edge_from_to_of_ball_of_has_self_loops R hreg
      (edgeGameHadamardBipartitePaddedSupportRegularizedCompose_hasSelfLoops G) u x hx
  obtain ⟨τ, hτ⟩ := hpower
  obtain ⟨σ, hdecode⟩ :=
    exists_global_decode_of_power_satisfies_of_ball_coverage R hreg hcover τ hτ
  have hRsat : R.Satisfies σ :=
    satisfies_of_power_satisfies_of_global_decode_of_has_self_loops R hreg
      (edgeGameHadamardBipartitePaddedSupportRegularizedCompose_hasSelfLoops G)
      τ σ hdecode hτ
  change (mryRegularize (edgeGameHadamardBipartitePaddedSupportCompose G)).Satisfies σ at hRsat
  have hPsat :
      (edgeGameHadamardBipartitePaddedSupportCompose G).Satisfies σ :=
    (mryRegularize_satisfies_iff
      (edgeGameHadamardBipartitePaddedSupportCompose G) σ).mpr hRsat
  refine ⟨edgeGameHadamardBipartitePaddedSupportDecodeAssignment G σ, ?_⟩
  exact edgeGameHadamardBipartitePaddedSupportCompose_source_satisfies_of_composed
    G σ hPsat

set_option maxHeartbeats 1500000 in
theorem edgeGameHadamardBipartitePaddedSupportRegularizedCompose_accepted_padded_center_yields_source_edge_satisfies
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E)
    (r : Occ (edgeGameConstraintGraph G)) {d : ℕ}
    (hreg :
      (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G).IsRegular d)
    (τ : Assignment (edgeGameHadamardBipartitePaddedSupportVertex G)
      (BallAlphabet (S := Fin 8) d 2))
    (x : {z : edgeGameHadamardBipartitePaddedSupportVertex G //
      z.1 ∈ hadamardSharedBipartitePaddedLocalImage
        (occAt (edgeGameConstraintGraph G) r)})
    (haccept : ∀ y : {z : edgeGameHadamardBipartitePaddedSupportVertex G //
      z.1 ∈ hadamardSharedBipartitePaddedLocalImage
        (occAt (edgeGameConstraintGraph G) r)},
      (τ x.1, τ y.1) ∈
        poweredRel (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G)
          hreg 2 x.1 y.1) :
    SatisfiesEdge
      (edgeGameHadamardBipartitePaddedSupportDecodeAssignment G
        (poweredReadAssignment
          (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G) hreg τ))
      (occAt (edgeGameConstraintGraph G) r) := by
  classical
  let R := edgeGameHadamardBipartitePaddedSupportRegularizedCompose G
  let σ : Assignment (edgeGameHadamardBipartitePaddedSupportVertex G) (Fin 8) :=
    poweredReadAssignment R hreg τ
  let σraw : Assignment (HadGVar (X ⊕ Y) S) (Fin 8) :=
    edgeGameHadamardBipartitePaddedSupportExtendAssignment G σ
  have hraw :
      (hadBalancedGadgetGraph (occAt (edgeGameConstraintGraph G) r)).Satisfies σraw := by
    intro f hf
    have hfstSupport :=
      mem_supportVertices_fst
        (hadBalancedGadgetGraph (occAt (edgeGameConstraintGraph G) r)) f hf
    have hsndSupport :=
      mem_supportVertices_snd
        (hadBalancedGadgetGraph (occAt (edgeGameConstraintGraph G) r)) f hf
    have hfst :
        f.fst ∈ hadamardSharedBipartitePaddedLocalImage
          (occAt (edgeGameConstraintGraph G) r) :=
      hadamardSharedBipartiteGadget_support_mem_paddedLocalImage
        (occAt (edgeGameConstraintGraph G) r) hfstSupport
    have hsnd :
        f.snd ∈ hadamardSharedBipartitePaddedLocalImage
          (occAt (edgeGameConstraintGraph G) r) :=
      hadamardSharedBipartiteGadget_support_mem_paddedLocalImage
        (occAt (edgeGameConstraintGraph G) r) hsndSupport
    have hfstCarrier :=
      edgeGameHadamardBipartitePaddedSupport_mem_of_occurrence G r hfst
    have hsndCarrier :=
      edgeGameHadamardBipartitePaddedSupport_mem_of_occurrence G r hsnd
    let yf : {z : edgeGameHadamardBipartitePaddedSupportVertex G //
        z.1 ∈ hadamardSharedBipartitePaddedLocalImage
          (occAt (edgeGameConstraintGraph G) r)} :=
      ⟨⟨f.fst, hfstCarrier⟩, hfst⟩
    let ys : {z : edgeGameHadamardBipartitePaddedSupportVertex G //
        z.1 ∈ hadamardSharedBipartitePaddedLocalImage
          (occAt (edgeGameConstraintGraph G) r)} :=
      ⟨⟨f.snd, hsndCarrier⟩, hsnd⟩
    obtain ⟨ef, hefC, hefst, hefsnd, _hefrel⟩ :=
      edgeGameHadamardBipartitePaddedSupportCompose_has_complete_edge_of_occurrence
        G r (x := x.1) (y := yf.1) x.2 hfst
    obtain ⟨es, hesC, hesfst, hessnd, _hesrel⟩ :=
      edgeGameHadamardBipartitePaddedSupportCompose_has_complete_edge_of_occurrence
        G r (x := x.1) (y := ys.1) x.2 hsnd
    have hefR : ef ∈ R.edges := by
      simpa [R] using
        edgeGameHadamardBipartitePaddedSupportRegularizedCompose_original_mem G hefC
    have hesR : es ∈ R.edges := by
      simpa [R] using
        edgeGameHadamardBipartitePaddedSupportRegularizedCompose_original_mem G hesC
    have hballf : yf.1 ∈ ballFinset R hreg 2 x.1 := by
      exact mem_ballFinset_of_ordered_edge R hreg
        ⟨ef, hefR, hefst, hefsnd⟩
    have hballs : ys.1 ∈ ballFinset R hreg 2 x.1 := by
      exact mem_ballFinset_of_ordered_edge R hreg
        ⟨es, hesR, hesfst, hessnd⟩
    obtain ⟨ifst, hifst⟩ := seat_surjOn_ball R hreg 2 x.1 hballf
    obtain ⟨isnd, hisnd⟩ := seat_surjOn_ball R hreg 2 x.1 hballs
    have hrelf := haccept yf
    have hreles := haccept ys
    obtain ⟨ω, hωpin, _hωpin', hωlocal⟩ :=
      (mem_poweredRel R hreg 2 x.1 yf.1).mp hrelf
    have hagreef :=
      poweredAssignment_agrees_with_readAssignment R hreg τ ifst hifst hrelf
    have hagrees :=
      poweredAssignment_agrees_with_readAssignment R hreg τ isnd hisnd hreles
    have hωfst : ω yf.1 = σ yf.1 := by
      calc
        ω yf.1 = ω (seat R hreg 2 x.1 ifst) := by rw [hifst]
        _ = τ x.1 ifst := (hωpin ifst).symm
        _ = σ yf.1 := by simpa [σ] using hagreef
    have hωsnd : ω ys.1 = σ ys.1 := by
      calc
        ω ys.1 = ω (seat R hreg 2 x.1 isnd) := by rw [hisnd]
        _ = τ x.1 isnd := (hωpin isnd).symm
        _ = σ ys.1 := by simpa [σ] using hagrees
    obtain ⟨eR, heRC, heRfst, heRsnd, heRrel⟩ :=
      edgeGameHadamardBipartitePaddedSupportCompose_has_complete_edge_of_occurrence
        G r (x := yf.1) (y := ys.1) hfst hsnd
    have heR : eR ∈ R.edges := by
      simpa [R] using
        edgeGameHadamardBipartitePaddedSupportRegularizedCompose_original_mem G heRC
    have hmem : eR ∈ occList R := by
      unfold occList
      exact Multiset.mem_toList.mpr heR
    obtain ⟨q, hq⟩ := List.mem_iff_get.mp hmem
    have hoc : occAt R q = eR := hq
    have hqfst : (occAt R q).fst ∈ ballFinset R hreg 2 x.1 := by
      simpa [hoc, heRfst] using hballf
    have hqsnd : (occAt R q).snd ∈ ballFinset R hreg 2 x.1 := by
      simpa [hoc, heRsnd] using hballs
    have hsatω := hωlocal q
      (Finset.mem_union_left _ hqfst)
      (Finset.mem_union_left _ hqsnd)
    have hsat : SatisfiesEdge σ eR := by
      rw [hoc] at hsatω
      unfold SatisfiesEdge at hsatω ⊢
      have hsatω' := hsatω
      rw [heRfst, heRsnd] at hsatω'
      rw [heRfst, heRsnd]
      rw [hωfst, hωsnd] at hsatω'
      exact hsatω'
    have hpair :
        (σ yf.1, σ ys.1) ∈
          completeCarrierRel
            (hadBalancedGadgetGraph (occAt (edgeGameConstraintGraph G) r))
            yf.1.1 ys.1.1 := by
      simpa [SatisfiesEdge, heRfst, heRsnd, heRrel] using hsat
    have hfstValue : σraw f.fst = σ yf.1 := by
      simp [σraw, edgeGameHadamardBipartitePaddedSupportExtendAssignment,
        yf, hfstCarrier]
    have hsndValue : σraw f.snd = σ ys.1 := by
      simp [σraw, edgeGameHadamardBipartitePaddedSupportExtendAssignment,
        ys, hsndCarrier]
    have hpair' := Finset.mem_filter.mp hpair
    change (σraw f.fst, σraw f.snd) ∈ f.rel
    rw [hfstValue, hsndValue]
    exact hpair'.2 f hf rfl rfl
  simpa [R, σ, σraw, edgeGameHadamardBipartitePaddedSupportDecodeAssignment] using
    hadamardSharedGadget_satisfies_implies_decoded_edge_satisfies
      (edgeGameConstraintGraph G) r σraw hraw

set_option maxHeartbeats 1500000 in
/-- An unsatisfied source occurrence exposes a rejected powered walk from
every padded local center on the support carrier. -/
theorem edgeGameHadamardBipartitePaddedSupportRegularizedCompose_exists_rejected_power_edge_of_unsatisfied_source_occurrence
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E)
    (r : Occ (edgeGameConstraintGraph G)) {d : ℕ}
    (hreg :
      (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G).IsRegular d)
    (τ : Assignment (edgeGameHadamardBipartitePaddedSupportVertex G)
      (BallAlphabet (S := Fin 8) d 2))
    (x : {z : edgeGameHadamardBipartitePaddedSupportVertex G //
      z.1 ∈ hadamardSharedBipartitePaddedLocalImage
        (occAt (edgeGameConstraintGraph G) r)})
    (hfail :
      ¬ SatisfiesEdge
        (edgeGameHadamardBipartitePaddedSupportDecodeAssignment G
          (poweredReadAssignment
            (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G)
            hreg τ))
        (occAt (edgeGameConstraintGraph G) r)) :
    ∃ y : {z : edgeGameHadamardBipartitePaddedSupportVertex G //
        z.1 ∈ hadamardSharedBipartitePaddedLocalImage
          (occAt (edgeGameConstraintGraph G) r)},
      ∃ choices : Fin 2 → Fin d,
        (τ x.1, τ y.1) ∉
            poweredRel (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G)
              hreg 2 x.1 y.1 ∧
          walkEnd (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G)
              hreg 2 x.1 choices = y.1 ∧
          ({fst := x.1, snd := y.1,
              rel := poweredRel
                (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G)
                hreg 2 x.1 y.1} :
            ConstraintEdge (edgeGameHadamardBipartitePaddedSupportVertex G)
              (BallAlphabet (S := Fin 8) d 2)) ∈
            powerEdges
              (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G)
              hreg 2 := by
  classical
  let R := edgeGameHadamardBipartitePaddedSupportRegularizedCompose G
  have hnotall : ¬ ∀ y : {z : edgeGameHadamardBipartitePaddedSupportVertex G //
      z.1 ∈ hadamardSharedBipartitePaddedLocalImage
        (occAt (edgeGameConstraintGraph G) r)},
      (τ x.1, τ y.1) ∈ poweredRel R hreg 2 x.1 y.1 := by
    intro hall
    exact hfail
      (edgeGameHadamardBipartitePaddedSupportRegularizedCompose_accepted_padded_center_yields_source_edge_satisfies
        G r hreg τ x (by simpa [R] using hall))
  obtain ⟨y, hy⟩ := not_forall.mp hnotall
  obtain ⟨eC, heC, hefst, hesnd, _heCrel⟩ :=
    edgeGameHadamardBipartitePaddedSupportCompose_has_complete_edge_of_occurrence
      G r (x := x.1) (y := y.1) x.2 y.2
  have heR : eC ∈ R.edges := by
    simpa [R] using
      edgeGameHadamardBipartitePaddedSupportRegularizedCompose_original_mem G heC
  have hyball : y.1 ∈ ballFinset R hreg 2 x.1 := by
    exact mem_ballFinset_of_ordered_edge R hreg
      ⟨eC, heR, hefst, hesnd⟩
  obtain ⟨choices, hwalk, hepow⟩ :=
    exists_power_edge_from_to_of_ball_of_has_self_loops R hreg
      (edgeGameHadamardBipartitePaddedSupportRegularizedCompose_hasSelfLoops G)
      x.1 y.1 hyball
  refine ⟨y, choices, ?_, hwalk, ?_⟩
  · simpa [R] using hy
  · simpa [R] using hepow

set_option maxHeartbeats 1500000 in
/-- The support-carrier rejection count, with source degree accounting for
parallel source incidences that share the same padded `ZT` center. -/
theorem edgeGameHadamardBipartitePaddedSupportRegularizedCompose_readAssignment_unsatCount_le_degree_mul_power_unsatCount
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E) {D d : ℕ}
    (hH : (edgeGameConstraintGraph G).IsRegular D)
    (hreg :
      (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G).IsRegular d)
    (τ : Assignment (edgeGameHadamardBipartitePaddedSupportVertex G)
      (BallAlphabet (S := Fin 8) d 2)) :
    (edgeGameConstraintGraph G).unsatCount
        (edgeGameHadamardBipartitePaddedSupportDecodeAssignment G
          (poweredReadAssignment
            (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G)
            hreg τ)) ≤
      D *
        (power (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G)
          hreg 2).unsatCount τ := by
  classical
  let R := edgeGameHadamardBipartitePaddedSupportRegularizedCompose G
  let σ : Assignment (edgeGameHadamardBipartitePaddedSupportVertex G) (Fin 8) :=
    poweredReadAssignment R hreg τ
  let c₀ : BCoin (sHadE S) :=
    Classical.choice (inferInstance : Nonempty (BCoin (sHadE S)))
  have hcenter : ∀ r : Occ (edgeGameConstraintGraph G),
      ∃ x : {z : edgeGameHadamardBipartitePaddedSupportVertex G //
        z.1 ∈ hadamardSharedBipartitePaddedLocalImage
          (occAt (edgeGameConstraintGraph G) r)},
        x.1.1 = HadGVar.ZT (occAt (edgeGameConstraintGraph G) r) c₀ := by
    intro r
    have hc : HadGVar.ZT (occAt (edgeGameConstraintGraph G) r) c₀ ∈
        supportVertices (hadBalancedGadgetGraph (occAt (edgeGameConstraintGraph G) r)) := by
      unfold supportVertices
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      refine ⟨hadTEdge (occAt (edgeGameConstraintGraph G) r) c₀ 0, ?_, ?_⟩
      · unfold hadBalancedGadgetGraph
        rw [Multiset.mem_add]
        left
        rw [Multiset.mem_add]
        left
        unfold hadBalancedTEdges replicateMultiset
        rw [Multiset.mem_bind]
        refine ⟨hadTEdge (occAt (edgeGameConstraintGraph G) r) c₀ 0, ?_, ?_⟩
        · unfold hadTEdges
          rw [Multiset.mem_map]
          exact ⟨(c₀, 0), Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
        · rw [Multiset.mem_replicate]
          exact ⟨ne_of_gt (hadBranchDenP_pos (S := S)), rfl⟩
      · exact Or.inl rfl
    have himage :=
      hadamardSharedBipartiteGadget_support_mem_paddedLocalImage
        (occAt (edgeGameConstraintGraph G) r) hc
    exact ⟨⟨⟨HadGVar.ZT (occAt (edgeGameConstraintGraph G) r) c₀,
      edgeGameHadamardBipartitePaddedSupport_mem_of_occurrence G r himage⟩,
      himage⟩, rfl⟩
  let center : (r : Occ (edgeGameConstraintGraph G)) →
      {z : edgeGameHadamardBipartitePaddedSupportVertex G //
        z.1 ∈ hadamardSharedBipartitePaddedLocalImage
          (occAt (edgeGameConstraintGraph G) r)} :=
    fun r => Classical.choose (hcenter r)
  have hcenter_spec (r : Occ (edgeGameConstraintGraph G)) :
      (center r).1.1 = HadGVar.ZT (occAt (edgeGameConstraintGraph G) r) c₀ :=
    Classical.choose_spec (hcenter r)
  let badSource : Occ (edgeGameConstraintGraph G) → Prop :=
    fun r => ¬ SatisfiesEdge
      (edgeGameHadamardBipartitePaddedSupportDecodeAssignment G σ)
      (occAt (edgeGameConstraintGraph G) r)
  let badPower :
      (edgeGameHadamardBipartitePaddedSupportVertex G × (Fin 2 → Fin d)) → Prop :=
    fun p =>
      ¬ SatisfiesEdge τ
        (let v := walkEnd R hreg 2 p.1 p.2
         {fst := p.1, snd := v, rel := poweredRel R hreg 2 p.1 v})
  let witness :
      ∀ r : {r : Occ (edgeGameConstraintGraph G) // badSource r},
        ∃ y : {z : edgeGameHadamardBipartitePaddedSupportVertex G //
          z.1 ∈ hadamardSharedBipartitePaddedLocalImage
            (occAt (edgeGameConstraintGraph G) r.1)},
          ∃ choices : Fin 2 → Fin d,
            (τ (center r.1).1, τ y.1) ∉ poweredRel R hreg 2
                (center r.1).1 y.1 ∧
            walkEnd R hreg 2 (center r.1).1 choices = y.1 ∧
            ({fst := (center r.1).1, snd := y.1,
                rel := poweredRel R hreg 2 (center r.1).1 y.1} :
              ConstraintEdge (edgeGameHadamardBipartitePaddedSupportVertex G)
                (BallAlphabet (S := Fin 8) d 2)) ∈ powerEdges R hreg 2 := by
    intro r
    have hfail :
        ¬ SatisfiesEdge
          (edgeGameHadamardBipartitePaddedSupportDecodeAssignment G
            (poweredReadAssignment R hreg τ))
          (occAt (edgeGameConstraintGraph G) r.1) := by
      simpa [badSource, σ, R] using r.2
    simpa [R] using
      (edgeGameHadamardBipartitePaddedSupportRegularizedCompose_exists_rejected_power_edge_of_unsatisfied_source_occurrence
        G r.1 hreg τ (center r.1) hfail)
  let yOf :
      ∀ r : {r : Occ (edgeGameConstraintGraph G) // badSource r},
        {z : edgeGameHadamardBipartitePaddedSupportVertex G //
          z.1 ∈ hadamardSharedBipartitePaddedLocalImage
            (occAt (edgeGameConstraintGraph G) r.1)} :=
    fun r => Classical.choose (witness r)
  let choicesOf :
      ∀ r : {r : Occ (edgeGameConstraintGraph G) // badSource r}, Fin 2 → Fin d :=
    fun r => Classical.choose (Classical.choose_spec (witness r))
  have witness_spec (r : {r : Occ (edgeGameConstraintGraph G) // badSource r}) :
      (τ (center r.1).1, τ (yOf r).1) ∉ poweredRel R hreg 2
          (center r.1).1 (yOf r).1 ∧
        walkEnd R hreg 2 (center r.1).1 (choicesOf r) = (yOf r).1 ∧
        ({fst := (center r.1).1, snd := (yOf r).1,
            rel := poweredRel R hreg 2 (center r.1).1 (yOf r).1} :
          ConstraintEdge (edgeGameHadamardBipartitePaddedSupportVertex G)
            (BallAlphabet (S := Fin 8) d 2)) ∈ powerEdges R hreg 2 :=
    Classical.choose_spec (Classical.choose_spec (witness r))
  have hbadOf (r : {r : Occ (edgeGameConstraintGraph G) // badSource r}) :
      badPower ((center r.1).1, choicesOf r) := by
    rcases witness_spec r with ⟨hy, hwalk, _hepow⟩
    have hbadedge : ¬ SatisfiesEdge τ
        ({fst := (center r.1).1, snd := (yOf r).1,
          rel := poweredRel R hreg 2 (center r.1).1 (yOf r).1} :
          ConstraintEdge (edgeGameHadamardBipartitePaddedSupportVertex G)
            (BallAlphabet (S := Fin 8) d 2)) := by
      simpa [SatisfiesEdge] using hy
    change ¬ SatisfiesEdge τ
      (let v := walkEnd R hreg 2 (center r.1).1 (choicesOf r)
       {fst := (center r.1).1, snd := v,
        rel := poweredRel R hreg 2 (center r.1).1 v})
    rw [hwalk]
    exact hbadedge
  let f :
      {r : Occ (edgeGameConstraintGraph G) // badSource r} →
        {p : edgeGameHadamardBipartitePaddedSupportVertex G × (Fin 2 → Fin d) //
          badPower p} :=
    fun r => ⟨((center r.1).1, choicesOf r), hbadOf r⟩
  have hsource :
      Fintype.card {r : Occ (edgeGameConstraintGraph G) // badSource r} =
        (edgeGameConstraintGraph G).unsatCount
          (edgeGameHadamardBipartitePaddedSupportDecodeAssignment G σ) := by
    dsimp [badSource]
    change Fintype.card
        {r : Occ (edgeGameConstraintGraph G) // ¬ SatisfiesEdge
          (edgeGameHadamardBipartitePaddedSupportDecodeAssignment G σ)
          (occAt (edgeGameConstraintGraph G) r)} =
      (edgeGameConstraintGraph G).unsatCount
        (edgeGameHadamardBipartitePaddedSupportDecodeAssignment G σ)
    rw [card_occ_subtype (edgeGameConstraintGraph G)
      (fun e : ConstraintEdge (X ⊕ Y) S =>
        ¬ SatisfiesEdge
          (edgeGameHadamardBipartitePaddedSupportDecodeAssignment G σ) e)]
    rfl
  have hpow :
      (power R hreg 2).unsatCount τ =
        ∑ u : edgeGameHadamardBipartitePaddedSupportVertex G,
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
          {p : edgeGameHadamardBipartitePaddedSupportVertex G × (Fin 2 → Fin d) //
            badPower p} =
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
  have hfiber (b :
      {p : edgeGameHadamardBipartitePaddedSupportVertex G × (Fin 2 → Fin d) // badPower p})
      (hb : b ∈ (Finset.univ : Finset
        {r : Occ (edgeGameConstraintGraph G) // badSource r}).image f) :
      ((Finset.univ : Finset
        {r : Occ (edgeGameConstraintGraph G) // badSource r}).filter
        (fun a => f a = b)).card ≤ D := by
    obtain ⟨a₀, _ha₀, ha₀b⟩ := Finset.mem_image.mp hb
    let g :
        {a : {r : Occ (edgeGameConstraintGraph G) // badSource r} // f a = b} →
          {r : Occ (edgeGameConstraintGraph G) //
            occAt (edgeGameConstraintGraph G) r =
              occAt (edgeGameConstraintGraph G) a₀.1} :=
      fun a => ⟨a.1.1, by
        have hfa : f a.1 = f a₀ := a.2.trans ha₀b.symm
        have hcenter_eq :
            (center a.1.1).1 = (center a₀.1).1 := by
          have hp0 := congrArg
            (fun q :
                {p : edgeGameHadamardBipartitePaddedSupportVertex G ×
                  (Fin 2 → Fin d) // badPower p} => q.1.1) hfa
          dsimp [f] at hp0
          exact hp0
        have hvar := congrArg
          (fun z : edgeGameHadamardBipartitePaddedSupportVertex G => z.1)
          hcenter_eq
        rw [hcenter_spec a.1.1, hcenter_spec a₀.1] at hvar
        injection hvar⟩
    have hg : Function.Injective g := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg
        (fun q : {r : Occ (edgeGameConstraintGraph G) //
          occAt (edgeGameConstraintGraph G) r =
            occAt (edgeGameConstraintGraph G) a₀.1} => q.1) hab
    have hcard :
        Fintype.card
            {a : {r : Occ (edgeGameConstraintGraph G) // badSource r} // f a = b} ≤ D := by
      calc
        Fintype.card
            {a : {r : Occ (edgeGameConstraintGraph G) // badSource r} // f a = b} ≤
            Fintype.card {r : Occ (edgeGameConstraintGraph G) //
              occAt (edgeGameConstraintGraph G) r =
                occAt (edgeGameConstraintGraph G) a₀.1} :=
          Fintype.card_le_of_injective g hg
        _ ≤ (edgeGameConstraintGraph G).degreeOn
            (occAt (edgeGameConstraintGraph G) a₀.1).fst :=
          hadamardShared_occAt_fiber_card_le_degreeOn
            (edgeGameConstraintGraph G) (occAt (edgeGameConstraintGraph G) a₀.1)
        _ = D := hH _
    rw [← Fintype.card_subtype]
    exact hcard
  have hcard_bad :
      Fintype.card {r : Occ (edgeGameConstraintGraph G) // badSource r} ≤
        D * Fintype.card
          {p : edgeGameHadamardBipartitePaddedSupportVertex G × (Fin 2 → Fin d) //
            badPower p} := by
    calc
      Fintype.card {r : Occ (edgeGameConstraintGraph G) // badSource r} =
          (Finset.univ : Finset
            {r : Occ (edgeGameConstraintGraph G) // badSource r}).card := by simp
      _ ≤ D * ((Finset.univ : Finset
          {r : Occ (edgeGameConstraintGraph G) // badSource r}).image f).card :=
        Finset.card_le_mul_card_image
          (Finset.univ : Finset
            {r : Occ (edgeGameConstraintGraph G) // badSource r}) D hfiber
      _ ≤ D * Fintype.card
          {p : edgeGameHadamardBipartitePaddedSupportVertex G × (Fin 2 → Fin d) //
            badPower p} := by
        exact Nat.mul_le_mul_left _ (Finset.card_le_card (by
          intro b hb
          simp))
  calc
    (edgeGameConstraintGraph G).unsatCount
          (edgeGameHadamardBipartitePaddedSupportDecodeAssignment G σ) =
        Fintype.card {r : Occ (edgeGameConstraintGraph G) // badSource r} :=
      hsource.symm
    _ ≤ D * Fintype.card
        {p : edgeGameHadamardBipartitePaddedSupportVertex G × (Fin 2 → Fin d) //
          badPower p} :=
      hcard_bad
    _ = D * (power R hreg 2).unsatCount τ := by rw [hpower]

set_option maxHeartbeats 1500000 in
/-- Fraction normalization for the padded support carrier. -/
theorem edgeGameHadamardBipartitePaddedSupportRegularizedCompose_readAssignment_unsatFracOn_le_degree_mul_localConstant_mul_power_unsatFracOn
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E) {D d : ℕ}
    (hG : (edgeGameConstraintGraph G).IsRegular D)
    (hreg :
      (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G).IsRegular d)
    (τ : Assignment (edgeGameHadamardBipartitePaddedSupportVertex G)
      (BallAlphabet (S := Fin 8) d 2))
    (hE : 0 < (edgeGameConstraintGraph G).numEdges) :
    (edgeGameConstraintGraph G).unsatFracOn
        (edgeGameHadamardBipartitePaddedSupportDecodeAssignment G
          (poweredReadAssignment
            (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G)
            hreg τ)) ≤
      (D * (Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2) : ℝ) *
        (power (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G)
          hreg 2).unsatFracOn τ := by
  classical
  let R := edgeGameHadamardBipartitePaddedSupportRegularizedCompose G
  let P := power R hreg 2
  let σsource : Assignment (X ⊕ Y) S :=
    edgeGameHadamardBipartitePaddedSupportDecodeAssignment G
      (poweredReadAssignment R hreg τ)
  let K : ℕ := Fintype.card (hadamardOccurrenceLocalVarModel S)
  have hcount :=
    edgeGameHadamardBipartitePaddedSupportRegularizedCompose_readAssignment_unsatCount_le_degree_mul_power_unsatCount
      G hG hreg τ
  have hcountN :
      (edgeGameConstraintGraph G).unsatCount σsource ≤
        D * P.unsatCount τ := by
    simpa [σsource, P, R] using hcount
  have hcard :
      Fintype.card (edgeGameHadamardBipartitePaddedSupportVertex G) ≤
        (edgeGameConstraintGraph G).numEdges * K := by
    calc
      Fintype.card (edgeGameHadamardBipartitePaddedSupportVertex G) ≤
          Fintype.card E * K := by
        simpa [K] using
          (edgeGameHadamardBipartitePaddedSupportVertex_card_le G)
      _ = (edgeGameConstraintGraph G).numEdges * K := by
        rw [edgeGameConstraintGraph_numEdges]
  have hnum : P.numEdges ≤ (K * d ^ 2) * (edgeGameConstraintGraph G).numEdges := by
    dsimp [P]
    rw [numEdges_power]
    calc
      Fintype.card (edgeGameHadamardBipartitePaddedSupportVertex G) * d ^ 2 ≤
          ((edgeGameConstraintGraph G).numEdges * K) * d ^ 2 :=
        Nat.mul_le_mul_right _ hcard
      _ = (K * d ^ 2) * (edgeGameConstraintGraph G).numEdges := by ring
  have hEcard : 0 < Fintype.card E := by
    rw [← edgeGameConstraintGraph_numEdges G]
    exact hE
  have hRpos : Nonempty (edgeGameHadamardBipartitePaddedSupportVertex G) := by
    obtain ⟨e₀⟩ := Fintype.card_pos_iff.mp hEcard
    have hlocalpos : 0 <
        (hadamardSharedBipartitePaddedLocalImage
          (edgeGameConstraintEdge G e₀)).card := by
      rw [hadamardSharedBipartitePaddedLocalImage_card
        (edgeGameConstraintEdge G e₀) ⟨G.left e₀, rfl⟩ ⟨G.right e₀, rfl⟩]
      exact Fintype.card_pos_iff.mpr inferInstance
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hlocalpos
    exact ⟨⟨z, edgeGameHadamardBipartitePaddedSupport_mem G e₀ hz⟩⟩
  have hdpos : 0 < d := by
    obtain ⟨u⟩ := hRpos
    obtain ⟨e, he, hfst, _hsnd⟩ :=
      edgeGameHadamardBipartitePaddedSupportRegularizedCompose_hasSelfLoops G u
    have hfstmem :
        e ∈ (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G).edges.filter
          (fun e => e.fst = u) :=
      Multiset.mem_filter.mpr ⟨he, hfst⟩
    have hcard :
        0 <
          ((edgeGameHadamardBipartitePaddedSupportRegularizedCompose G).edges.filter
            (fun e => e.fst = u)).card := by
      apply Multiset.card_pos.mpr
      intro hz
      rw [hz] at hfstmem
      simp at hfstmem
    have hdeg :
        0 < (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G).degreeOn u := by
      unfold ConstraintGraph.degreeOn
      omega
    rw [← hreg u]
    exact hdeg
  have hcardRpos :
      0 < Fintype.card (edgeGameHadamardBipartitePaddedSupportVertex G) :=
    Fintype.card_pos_iff.mpr hRpos
  have hPpos : 0 < P.numEdges := by
    dsimp [P]
    rw [numEdges_power]
    exact Nat.mul_pos hcardRpos (Nat.pow_pos hdpos)
  have hER : (0 : ℝ) < ((edgeGameConstraintGraph G).numEdges : ℝ) := by
    exact_mod_cast hE
  have hPR : (0 : ℝ) < (P.numEdges : ℝ) := by
    exact_mod_cast hPpos
  have hscaledN :
      (edgeGameConstraintGraph G).unsatCount σsource * P.numEdges ≤
        (D * (K * d ^ 2)) * P.unsatCount τ *
          (edgeGameConstraintGraph G).numEdges := by
    calc
      (edgeGameConstraintGraph G).unsatCount σsource * P.numEdges ≤
          (D * P.unsatCount τ) * P.numEdges :=
        Nat.mul_le_mul_right _ hcountN
      _ ≤ (D * P.unsatCount τ) *
          ((K * d ^ 2) * (edgeGameConstraintGraph G).numEdges) :=
        Nat.mul_le_mul_left _ hnum
      _ = (D * (K * d ^ 2)) * P.unsatCount τ *
          (edgeGameConstraintGraph G).numEdges := by ring
  have hscaledR0 :
      (((edgeGameConstraintGraph G).unsatCount σsource * P.numEdges : ℕ) : ℝ) ≤
        (((D * (K * d ^ 2)) * P.unsatCount τ *
          (edgeGameConstraintGraph G).numEdges : ℕ) : ℝ) := by
    exact_mod_cast hscaledN
  have hscaledR :
      ((edgeGameConstraintGraph G).unsatCount σsource : ℝ) * (P.numEdges : ℝ) ≤
        (D * (K * d ^ 2) : ℝ) * (P.unsatCount τ : ℝ) *
          ((edgeGameConstraintGraph G).numEdges : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using hscaledR0
  unfold ConstraintGraph.unsatFracOn
  apply (div_le_iff₀ hER).2
  have hdiv :
      ((edgeGameConstraintGraph G).unsatCount σsource : ℝ) ≤
        ((D * (K * d ^ 2) : ℝ) * (P.unsatCount τ : ℝ) *
          ((edgeGameConstraintGraph G).numEdges : ℝ)) /
          (P.numEdges : ℝ) := by
    apply (le_div_iff₀ hPR).2
    exact hscaledR
  calc
    ((edgeGameConstraintGraph G).unsatCount σsource : ℝ) ≤
        ((D * (K * d ^ 2) : ℝ) * (P.unsatCount τ : ℝ) *
          ((edgeGameConstraintGraph G).numEdges : ℝ)) /
          (P.numEdges : ℝ) := hdiv
    _ = ((D * (K * d ^ 2) : ℝ) *
          (P.unsatCount τ : ℝ) / (P.numEdges : ℝ)) *
          ((edgeGameConstraintGraph G).numEdges : ℝ) := by
      field_simp
    _ = ((D * (K * d ^ 2) : ℝ) *
          ((P.unsatCount τ : ℝ) / (P.numEdges : ℝ))) *
          ((edgeGameConstraintGraph G).numEdges : ℝ) := by
      ring

set_option maxHeartbeats 1500000 in
/-- Source value bound obtained from the support-carrier fraction theorem. -/
theorem edgeGame_hadamardBipartitePaddedSupport_source_value_le_power_UNSAT
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E] [Nonempty E]
    (G : EdgeGame X Y S S E) {D d : ℕ}
    (hG : G.IsBiregular D)
    (hreg :
      (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G).IsRegular d)
    (hq : G.q = FDist.uniform E) :
    1 - G.value ≤
      (D * (Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2) : ℝ) *
        (power (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G)
          hreg 2).UNSAT := by
  have hgraphReg : (edgeGameConstraintGraph G).IsRegular D :=
    edgeGameConstraintGraph_isRegular_of_biregular G hG
  have hE : 0 < (edgeGameConstraintGraph G).numEdges := by
    rw [edgeGameConstraintGraph_numEdges]
    exact Fintype.card_pos
  obtain ⟨τ, hτ⟩ :=
    (power (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G)
      hreg 2).exists_unsatFracOn_eq_UNSAT
  have hfrac :=
    edgeGameHadamardBipartitePaddedSupportRegularizedCompose_readAssignment_unsatFracOn_le_degree_mul_localConstant_mul_power_unsatFracOn
      G hgraphReg hreg τ hE
  calc
    1 - G.value = (edgeGameConstraintGraph G).UNSAT :=
      (edgeGameConstraintGraph_UNSAT_eq_one_sub_value G hq).symm
    _ ≤ (edgeGameConstraintGraph G).unsatFracOn
        (edgeGameHadamardBipartitePaddedSupportDecodeAssignment G
          (poweredReadAssignment
            (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G)
            hreg τ)) :=
      (edgeGameConstraintGraph G).UNSAT_le _
    _ ≤
        (D * (Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2) : ℝ) *
          (power (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G)
            hreg 2).unsatFracOn τ := hfrac
    _ =
        (D * (Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2) : ℝ) *
          (power (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G)
            hreg 2).UNSAT := by
      rw [hτ]

set_option maxHeartbeats 1500000 in
/-- Source value bound at the canonical regularization degree of the support carrier. -/
theorem edgeGame_hadamardBipartitePaddedSupport_source_value_le_canonical_power_UNSAT
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E] [Nonempty E]
    (G : EdgeGame X Y S S E) {D : ℕ}
    (hG : G.IsBiregular D)
    (hq : G.q = FDist.uniform E) :
    1 - G.value ≤
      (D * (Fintype.card (hadamardOccurrenceLocalVarModel S) *
        (2 * (mryMaxDegree (edgeGameHadamardBipartitePaddedSupportCompose G) + 1)) ^ 2) : ℝ) *
        (power (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G)
          (edgeGameHadamardBipartitePaddedSupportRegularizedCompose_isRegular G) 2).UNSAT := by
  simpa using
    (edgeGame_hadamardBipartitePaddedSupport_source_value_le_power_UNSAT
      G hG (edgeGameHadamardBipartitePaddedSupportRegularizedCompose_isRegular G) hq)

set_option maxHeartbeats 1500000 in
/-- Source value bound with the support-carrier degree replaced by a source parameter bound. -/
theorem edgeGame_hadamardBipartitePaddedSupport_source_value_le_bounded_power_UNSAT
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E] [Nonempty E]
    (G : EdgeGame X Y S S E) {D : ℕ}
    (hG : G.IsBiregular D)
    (hq : G.q = FDist.uniform E) :
    1 - G.value ≤
      (D * (Fintype.card (hadamardOccurrenceLocalVarModel S) *
        (2 * (2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 *
          (D + 1) + 1)) ^ 2) : ℝ) *
        (power (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G)
          (edgeGameHadamardBipartitePaddedSupportRegularizedCompose_isRegular G) 2).UNSAT := by
  let K : ℕ := Fintype.card (hadamardOccurrenceLocalVarModel S)
  let B : ℕ := 2 * (2 * K ^ 2 * (D + 1) + 1)
  have hmax :
      mryMaxDegree (edgeGameHadamardBipartitePaddedSupportCompose G) ≤
        2 * K ^ 2 * (D + 1) := by
    simpa [K] using
      (edgeGameHadamardBipartitePaddedSupportCompose_mryMaxDegree_le G hG)
  have hdB :
      2 * (mryMaxDegree (edgeGameHadamardBipartitePaddedSupportCompose G) + 1) ≤ B := by
    dsimp [B]
    exact Nat.mul_le_mul_left 2 (Nat.add_le_add_right hmax 1)
  have hfactorN :
      D * (K *
        (2 * (mryMaxDegree (edgeGameHadamardBipartitePaddedSupportCompose G) + 1)) ^ 2) ≤
        D * (K * B ^ 2) := by
    exact Nat.mul_le_mul_left D
      (Nat.mul_le_mul_left K (Nat.pow_le_pow_left hdB 2))
  have hfactor :
      (D * (K *
        (2 * (mryMaxDegree (edgeGameHadamardBipartitePaddedSupportCompose G) + 1)) ^ 2) : ℝ) ≤
        (D * (K * B ^ 2) : ℝ) := by
    exact_mod_cast hfactorN
  have hpow0 :
      0 ≤
        (power (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G)
          (edgeGameHadamardBipartitePaddedSupportRegularizedCompose_isRegular G) 2).UNSAT :=
    ConstraintGraph.UNSAT_nonneg _
  have hmono :
      (D * (K *
        (2 * (mryMaxDegree (edgeGameHadamardBipartitePaddedSupportCompose G) + 1)) ^ 2) : ℝ) *
          (power (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G)
            (edgeGameHadamardBipartitePaddedSupportRegularizedCompose_isRegular G) 2).UNSAT ≤
        (D * (K * B ^ 2) : ℝ) *
          (power (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G)
            (edgeGameHadamardBipartitePaddedSupportRegularizedCompose_isRegular G) 2).UNSAT :=
    mul_le_mul_of_nonneg_right hfactor hpow0
  have hbase :
      1 - G.value ≤
        (D * (K *
          (2 * (mryMaxDegree (edgeGameHadamardBipartitePaddedSupportCompose G) + 1)) ^ 2) : ℝ) *
            (power (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G)
              (edgeGameHadamardBipartitePaddedSupportRegularizedCompose_isRegular G) 2).UNSAT := by
    simpa [K] using
      (edgeGame_hadamardBipartitePaddedSupport_source_value_le_canonical_power_UNSAT
        G hG hq)
  calc
    1 - G.value ≤
        (D * (K *
          (2 * (mryMaxDegree (edgeGameHadamardBipartitePaddedSupportCompose G) + 1)) ^ 2) : ℝ) *
            (power (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G)
              (edgeGameHadamardBipartitePaddedSupportRegularizedCompose_isRegular G) 2).UNSAT := hbase
    _ ≤
        (D * (K * B ^ 2) : ℝ) *
            (power (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G)
              (edgeGameHadamardBipartitePaddedSupportRegularizedCompose_isRegular G) 2).UNSAT := hmono
    _ =
        (D * (Fintype.card (hadamardOccurrenceLocalVarModel S) *
          (2 * (2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 *
            (D + 1) + 1)) ^ 2) : ℝ) *
            (power (edgeGameHadamardBipartitePaddedSupportRegularizedCompose G)
              (edgeGameHadamardBipartitePaddedSupportRegularizedCompose_isRegular G) 2).UNSAT := by
      dsimp [B, K]
      norm_num [Nat.cast_mul, Nat.cast_add, Nat.cast_pow]

omit [Nonempty S] in
theorem edgeGameHadamardBipartitePaddedCompose_satisfies_of_source
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E)
    (τ : Assignment (X ⊕ Y) S)
    (hτ : (edgeGameConstraintGraph G).Satisfies τ) :
    (edgeGameHadamardBipartitePaddedCompose G).Satisfies (hadLiftAssign τ) := by
  intro f hf
  unfold edgeGameHadamardBipartitePaddedCompose composeWith at hf
  rw [Multiset.mem_bind] at hf
  obtain ⟨e, he, hf⟩ := hf
  unfold edgeGameConstraintGraph at he
  rw [Multiset.mem_map] at he
  obtain ⟨e₀, he₀, rfl⟩ := he
  have hsource : SatisfiesEdge τ (edgeGameConstraintEdge G e₀) := by
    apply hτ
    unfold edgeGameConstraintGraph
    rw [Multiset.mem_map]
    exact ⟨e₀, he₀, rfl⟩
  apply (hadamardSharedBipartitePaddedGadget_satisfies_iff
    (edgeGameConstraintEdge G e₀) (hadLiftAssign τ)).mp
  apply hadBalancedGadgetGraph_sat_lift
  exact hsource
  simpa using hf

theorem edgeGameHadamardBipartitePaddedCompose_source_satisfies_of_composed
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E)
    (σ : Assignment (HadGVar (X ⊕ Y) S) (Fin 8))
    (hσ : (edgeGameHadamardBipartitePaddedCompose G).Satisfies σ) :
    (edgeGameConstraintGraph G).Satisfies (hadDecodeVal σ) := by
  intro e he
  have hcomp :
      (hadamardSharedBipartitePaddedGadget e).Satisfies σ := by
    intro f hf
    apply hσ
    unfold edgeGameHadamardBipartitePaddedCompose composeWith
    rw [Multiset.mem_bind]
    exact ⟨e, he, hf⟩
  have hraw : (hadBalancedGadgetGraph e).Satisfies σ :=
    (hadamardSharedBipartitePaddedGadget_satisfies_iff e σ).mpr hcomp
  have hmem : e ∈ occList (edgeGameConstraintGraph G) := by
    unfold occList
    exact Multiset.mem_toList.mpr he
  obtain ⟨r, hr⟩ := List.mem_iff_get.mp hmem
  have hoc : occAt (edgeGameConstraintGraph G) r = e := by
    change (occList (edgeGameConstraintGraph G)).get r = e
    exact hr
  have hdecoded :=
    hadamardSharedGadget_satisfies_implies_decoded_edge_satisfies
      (edgeGameConstraintGraph G) r σ (by rw [hoc]; exact hraw)
  rw [hoc] at hdecoded
  exact hdecoded

/-! ## Canonical regularization of the padded composition -/

/-- The uniformly regularized carrier obtained from the exact padded
incidence-preserving composition. -/
noncomputable def edgeGameHadamardBipartitePaddedRegularizedCompose
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E) :
    ConstraintGraph (HadGVar (X ⊕ Y) S) (Fin 8) :=
  mryRegularize (edgeGameHadamardBipartitePaddedCompose G)

omit [Nonempty S] in
theorem edgeGameHadamardBipartitePaddedRegularizedCompose_isRegular
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E) :
    (edgeGameHadamardBipartitePaddedRegularizedCompose G).IsRegular
      (2 * (mryMaxDegree (edgeGameHadamardBipartitePaddedCompose G) + 1)) := by
  simpa [edgeGameHadamardBipartitePaddedRegularizedCompose] using
    mryRegularize_isRegular (edgeGameHadamardBipartitePaddedCompose G)

omit [Nonempty S] in
theorem edgeGameHadamardBipartitePaddedRegularizedCompose_hasSelfLoops
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E) :
    (edgeGameHadamardBipartitePaddedRegularizedCompose G).HasSelfLoops := by
  simpa [edgeGameHadamardBipartitePaddedRegularizedCompose] using
    mryRegularize_hasSelfLoops (edgeGameHadamardBipartitePaddedCompose G)

omit [Nonempty S] in
theorem edgeGameHadamardBipartitePaddedRegularizedCompose_original_mem
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E)
    {e : ConstraintEdge (HadGVar (X ⊕ Y) S) (Fin 8)}
    (he : e ∈ (edgeGameHadamardBipartitePaddedCompose G).edges) :
    e ∈ (edgeGameHadamardBipartitePaddedRegularizedCompose G).edges := by
  simpa [edgeGameHadamardBipartitePaddedRegularizedCompose] using
    mryRegularize_original_mem (edgeGameHadamardBipartitePaddedCompose G) he

omit [Nonempty S] in
theorem edgeGameHadamardBipartitePaddedRegularizedCompose_satisfies_iff
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E)
    (σ : Assignment (HadGVar (X ⊕ Y) S) (Fin 8)) :
    (edgeGameHadamardBipartitePaddedCompose G).Satisfies σ ↔
      (edgeGameHadamardBipartitePaddedRegularizedCompose G).Satisfies σ := by
  simpa [edgeGameHadamardBipartitePaddedRegularizedCompose] using
    mryRegularize_satisfies_iff (edgeGameHadamardBipartitePaddedCompose G) σ

omit [Nonempty S] in
theorem edgeGameHadamardBipartitePaddedRegularizedCompose_numEdges
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E) :
    (edgeGameHadamardBipartitePaddedRegularizedCompose G).numEdges =
      2 * (edgeGameHadamardBipartitePaddedCompose G).numEdges +
        ∑ v : HadGVar (X ⊕ Y) S,
          (mryMaxDegree (edgeGameHadamardBipartitePaddedCompose G) -
            (edgeGameHadamardBipartitePaddedCompose G).degreeOn v + 1) := by
  simpa [edgeGameHadamardBipartitePaddedRegularizedCompose] using
    mryRegularize_numEdges (edgeGameHadamardBipartitePaddedCompose G)

set_option maxHeartbeats 1500000 in
/-- An accepted center-to-cloud in the padded carrier decodes to a satisfying
source edge.  This is the assignment-level soundness step used by the
quantitative powered rejection count. -/
theorem edgeGameHadamardBipartitePaddedRegularizedCompose_accepted_padded_center_yields_source_edge_satisfies
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E)
    (r : Occ (edgeGameConstraintGraph G)) {d : ℕ}
    (hreg :
      (edgeGameHadamardBipartitePaddedRegularizedCompose G).IsRegular d)
    (τ : Assignment (HadGVar (X ⊕ Y) S)
      (BallAlphabet (S := Fin 8) d 2))
    (x : {z : HadGVar (X ⊕ Y) S //
      z ∈ hadamardSharedBipartitePaddedLocalImage
        (occAt (edgeGameConstraintGraph G) r)})
    (haccept : ∀ y : {z : HadGVar (X ⊕ Y) S //
      z ∈ hadamardSharedBipartitePaddedLocalImage
        (occAt (edgeGameConstraintGraph G) r)},
      (τ x.1, τ y.1) ∈
        poweredRel (edgeGameHadamardBipartitePaddedRegularizedCompose G)
          hreg 2 x.1 y.1) :
    SatisfiesEdge
      (hadDecodeVal
        (poweredReadAssignment
          (edgeGameHadamardBipartitePaddedRegularizedCompose G) hreg τ))
      (occAt (edgeGameConstraintGraph G) r) := by
  let R := edgeGameHadamardBipartitePaddedRegularizedCompose G
  let σ : Assignment (HadGVar (X ⊕ Y) S) (Fin 8) :=
    poweredReadAssignment R hreg τ
  have hraw :
      (hadBalancedGadgetGraph (occAt (edgeGameConstraintGraph G) r)).Satisfies σ := by
    intro f hf
    have hfstSupport :=
      mem_supportVertices_fst
        (hadBalancedGadgetGraph (occAt (edgeGameConstraintGraph G) r)) f hf
    have hsndSupport :=
      mem_supportVertices_snd
        (hadBalancedGadgetGraph (occAt (edgeGameConstraintGraph G) r)) f hf
    have hfst :
        f.fst ∈ hadamardSharedBipartitePaddedLocalImage
          (occAt (edgeGameConstraintGraph G) r) :=
      hadamardSharedBipartiteGadget_support_mem_paddedLocalImage
        (occAt (edgeGameConstraintGraph G) r) hfstSupport
    have hsnd :
        f.snd ∈ hadamardSharedBipartitePaddedLocalImage
          (occAt (edgeGameConstraintGraph G) r) :=
      hadamardSharedBipartiteGadget_support_mem_paddedLocalImage
        (occAt (edgeGameConstraintGraph G) r) hsndSupport
    let yf : {z : HadGVar (X ⊕ Y) S //
        z ∈ hadamardSharedBipartitePaddedLocalImage
          (occAt (edgeGameConstraintGraph G) r)} :=
      ⟨f.fst, hfst⟩
    let ys : {z : HadGVar (X ⊕ Y) S //
        z ∈ hadamardSharedBipartitePaddedLocalImage
          (occAt (edgeGameConstraintGraph G) r)} :=
      ⟨f.snd, hsnd⟩
    let ef : ConstraintEdge (HadGVar (X ⊕ Y) S) (Fin 8) :=
      {fst := x.1, snd := f.fst,
        rel := completeCarrierRel
          (hadBalancedGadgetGraph (occAt (edgeGameConstraintGraph G) r))
          x.1 f.fst}
    let es : ConstraintEdge (HadGVar (X ⊕ Y) S) (Fin 8) :=
      {fst := x.1, snd := f.snd,
        rel := completeCarrierRel
          (hadBalancedGadgetGraph (occAt (edgeGameConstraintGraph G) r))
          x.1 f.snd}
    have hef :
        ef ∈ (hadamardSharedBipartitePaddedGadget
          (occAt (edgeGameConstraintGraph G) r)).edges := by
      unfold ef hadamardSharedBipartitePaddedGadget
      apply Multiset.mem_map.mpr
      refine ⟨(x.1, f.fst), ?_, rfl⟩
      exact Finset.mem_val.mpr (Finset.mem_product.mpr ⟨x.2, hfst⟩)
    have hes :
        es ∈ (hadamardSharedBipartitePaddedGadget
          (occAt (edgeGameConstraintGraph G) r)).edges := by
      unfold es hadamardSharedBipartitePaddedGadget
      apply Multiset.mem_map.mpr
      refine ⟨(x.1, f.snd), ?_, rfl⟩
      exact Finset.mem_val.mpr (Finset.mem_product.mpr ⟨x.2, hsnd⟩)
    have hsource : occAt (edgeGameConstraintGraph G) r ∈
        (edgeGameConstraintGraph G).edges :=
      occAt_mem_edges _ _
    have hefC : ef ∈
        (edgeGameHadamardBipartitePaddedCompose G).edges := by
      unfold edgeGameHadamardBipartitePaddedCompose composeWith
      rw [Multiset.mem_bind]
      exact ⟨occAt (edgeGameConstraintGraph G) r, hsource, hef⟩
    have hesC : es ∈
        (edgeGameHadamardBipartitePaddedCompose G).edges := by
      unfold edgeGameHadamardBipartitePaddedCompose composeWith
      rw [Multiset.mem_bind]
      exact ⟨occAt (edgeGameConstraintGraph G) r, hsource, hes⟩
    have hefR : ef ∈ R.edges := by
      simpa [R] using
        edgeGameHadamardBipartitePaddedRegularizedCompose_original_mem G hefC
    have hesR : es ∈ R.edges := by
      simpa [R] using
        edgeGameHadamardBipartitePaddedRegularizedCompose_original_mem G hesC
    have hballf : f.fst ∈ ballFinset R hreg 2 x.1 := by
      apply mem_ballFinset_of_ordered_edge R hreg
      exact ⟨ef, hefR, rfl, rfl⟩
    have hballs : f.snd ∈ ballFinset R hreg 2 x.1 := by
      apply mem_ballFinset_of_ordered_edge R hreg
      exact ⟨es, hesR, rfl, rfl⟩
    obtain ⟨ifst, hifst⟩ := seat_surjOn_ball R hreg 2 x.1 hballf
    obtain ⟨isnd, hisnd⟩ := seat_surjOn_ball R hreg 2 x.1 hballs
    have hrelf := haccept yf
    have hreles := haccept ys
    obtain ⟨ω, hωpin, _hωpin', hωlocal⟩ :=
      (mem_poweredRel R hreg 2 x.1 f.fst).mp hrelf
    have hagreef :=
      poweredAssignment_agrees_with_readAssignment R hreg τ ifst hifst hrelf
    have hagrees :=
      poweredAssignment_agrees_with_readAssignment R hreg τ isnd hisnd hreles
    have hωfst : ω f.fst = σ f.fst := by
      calc
        ω f.fst = ω (seat R hreg 2 x.1 ifst) := by rw [hifst]
        _ = τ x.1 ifst := (hωpin ifst).symm
        _ = σ f.fst := by simpa [σ] using hagreef
    have hωsnd : ω f.snd = σ f.snd := by
      calc
        ω f.snd = ω (seat R hreg 2 x.1 isnd) := by rw [hisnd]
        _ = τ x.1 isnd := (hωpin isnd).symm
        _ = σ f.snd := by simpa [σ] using hagrees
    let eR : ConstraintEdge (HadGVar (X ⊕ Y) S) (Fin 8) :=
      {fst := f.fst, snd := f.snd,
        rel := completeCarrierRel
          (hadBalancedGadgetGraph (occAt (edgeGameConstraintGraph G) r))
          f.fst f.snd}
    have heR : eR ∈ R.edges := by
      have heC : eR ∈
          (edgeGameHadamardBipartitePaddedCompose G).edges := by
        unfold edgeGameHadamardBipartitePaddedCompose composeWith
        rw [Multiset.mem_bind]
        refine ⟨occAt (edgeGameConstraintGraph G) r, hsource, ?_⟩
        unfold eR hadamardSharedBipartitePaddedGadget
        apply Multiset.mem_map.mpr
        refine ⟨(f.fst, f.snd), ?_, rfl⟩
        exact Finset.mem_val.mpr (Finset.mem_product.mpr ⟨hfst, hsnd⟩)
      simpa [R] using
        edgeGameHadamardBipartitePaddedRegularizedCompose_original_mem G heC
    have hmem : eR ∈ occList R := by
      unfold occList
      exact Multiset.mem_toList.mpr heR
    obtain ⟨q, hq⟩ := List.mem_iff_get.mp hmem
    have hoc : occAt R q = eR := hq
    have hqfst : (occAt R q).fst ∈ ballFinset R hreg 2 x.1 := by
      rw [hoc]
      exact hballf
    have hqsnd : (occAt R q).snd ∈ ballFinset R hreg 2 x.1 := by
      rw [hoc]
      exact hballs
    have hsatω := hωlocal q
      (Finset.mem_union_left _ hqfst)
      (Finset.mem_union_left _ hqsnd)
    have hsat : SatisfiesEdge σ eR := by
      rw [hoc] at hsatω
      unfold SatisfiesEdge at hsatω ⊢
      rw [← hωfst, ← hωsnd]
      exact hsatω
    have hpair := Finset.mem_filter.mp hsat
    simpa [eR, SatisfiesEdge] using hpair.2 f hf rfl rfl
  simpa [σ] using
    hadamardSharedGadget_satisfies_implies_decoded_edge_satisfies
      (edgeGameConstraintGraph G) r σ hraw

set_option maxHeartbeats 1500000 in
/-- An unsatisfied source occurrence exposes a rejected powered walk from
every padded local center. -/
theorem edgeGameHadamardBipartitePaddedRegularizedCompose_exists_rejected_power_edge_of_unsatisfied_source_occurrence
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E)
    (r : Occ (edgeGameConstraintGraph G)) {d : ℕ}
    (hreg :
      (edgeGameHadamardBipartitePaddedRegularizedCompose G).IsRegular d)
    (τ : Assignment (HadGVar (X ⊕ Y) S)
      (BallAlphabet (S := Fin 8) d 2))
    (x : {z : HadGVar (X ⊕ Y) S //
      z ∈ hadamardSharedBipartitePaddedLocalImage
        (occAt (edgeGameConstraintGraph G) r)})
    (hfail :
      ¬ SatisfiesEdge
        (hadDecodeVal
          (poweredReadAssignment
            (edgeGameHadamardBipartitePaddedRegularizedCompose G) hreg τ))
        (occAt (edgeGameConstraintGraph G) r)) :
    ∃ y : {z : HadGVar (X ⊕ Y) S //
        z ∈ hadamardSharedBipartitePaddedLocalImage
          (occAt (edgeGameConstraintGraph G) r)},
      ∃ choices : Fin 2 → Fin d,
        (τ x.1, τ y.1) ∉
            poweredRel (edgeGameHadamardBipartitePaddedRegularizedCompose G)
              hreg 2 x.1 y.1 ∧
          walkEnd (edgeGameHadamardBipartitePaddedRegularizedCompose G)
              hreg 2 x.1 choices = y.1 ∧
          ({fst := x.1, snd := y.1,
              rel := poweredRel (edgeGameHadamardBipartitePaddedRegularizedCompose G)
                hreg 2 x.1 y.1} :
            ConstraintEdge (HadGVar (X ⊕ Y) S)
              (BallAlphabet (S := Fin 8) d 2)) ∈
            powerEdges (edgeGameHadamardBipartitePaddedRegularizedCompose G)
              hreg 2 := by
  classical
  let R := edgeGameHadamardBipartitePaddedRegularizedCompose G
  have hnotall : ¬ ∀ y : {z : HadGVar (X ⊕ Y) S //
      z ∈ hadamardSharedBipartitePaddedLocalImage
        (occAt (edgeGameConstraintGraph G) r)},
      (τ x.1, τ y.1) ∈ poweredRel R hreg 2 x.1 y.1 := by
    intro hall
    exact hfail
      (edgeGameHadamardBipartitePaddedRegularizedCompose_accepted_padded_center_yields_source_edge_satisfies
        G r hreg τ x (by simpa [R] using hall))
  obtain ⟨y, hy⟩ := not_forall.mp hnotall
  let eC : ConstraintEdge (HadGVar (X ⊕ Y) S) (Fin 8) :=
    {fst := x.1, snd := y.1,
      rel := completeCarrierRel
        (hadBalancedGadgetGraph (occAt (edgeGameConstraintGraph G) r))
        x.1 y.1}
  have hsource : occAt (edgeGameConstraintGraph G) r ∈
      (edgeGameConstraintGraph G).edges :=
    occAt_mem_edges _ _
  have heC : eC ∈
      (edgeGameHadamardBipartitePaddedCompose G).edges := by
    unfold edgeGameHadamardBipartitePaddedCompose composeWith
    rw [Multiset.mem_bind]
    refine ⟨occAt (edgeGameConstraintGraph G) r, hsource, ?_⟩
    unfold eC hadamardSharedBipartitePaddedGadget
    apply Multiset.mem_map.mpr
    refine ⟨(x.1, y.1), ?_, rfl⟩
    exact Finset.mem_val.mpr (Finset.mem_product.mpr ⟨x.2, y.2⟩)
  have heR : eC ∈ R.edges := by
    simpa [R] using
      edgeGameHadamardBipartitePaddedRegularizedCompose_original_mem G heC
  have hyball : y.1 ∈ ballFinset R hreg 2 x.1 := by
    apply mem_ballFinset_of_ordered_edge R hreg
    exact ⟨eC, heR, rfl, rfl⟩
  obtain ⟨choices, hwalk, hepow⟩ :=
    exists_power_edge_from_to_of_ball_of_has_self_loops R hreg
      (edgeGameHadamardBipartitePaddedRegularizedCompose_hasSelfLoops G)
      x.1 y.1 hyball
  refine ⟨y, choices, ?_, hwalk, ?_⟩
  · simpa [R] using hy
  · simpa [R] using hepow

set_option maxHeartbeats 1500000 in
/-- The padded-cloud rejection count, with the source degree accounting for
parallel source incidences that share the same `ZT` center. -/
theorem edgeGameHadamardBipartitePaddedRegularizedCompose_readAssignment_unsatCount_le_degree_mul_power_unsatCount
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E) {D d : ℕ}
    (hH : (edgeGameConstraintGraph G).IsRegular D)
    (hreg :
      (edgeGameHadamardBipartitePaddedRegularizedCompose G).IsRegular d)
    (τ : Assignment (HadGVar (X ⊕ Y) S)
      (BallAlphabet (S := Fin 8) d 2)) :
    (edgeGameConstraintGraph G).unsatCount
        (hadDecodeVal
          (poweredReadAssignment
            (edgeGameHadamardBipartitePaddedRegularizedCompose G) hreg τ)) ≤
      D *
        (power (edgeGameHadamardBipartitePaddedRegularizedCompose G)
          hreg 2).unsatCount τ := by
  classical
  let R := edgeGameHadamardBipartitePaddedRegularizedCompose G
  let σ : Assignment (HadGVar (X ⊕ Y) S) (Fin 8) :=
    poweredReadAssignment R hreg τ
  let c₀ : BCoin (sHadE S) :=
    Classical.choice (inferInstance : Nonempty (BCoin (sHadE S)))
  have hcenter : ∀ r : Occ (edgeGameConstraintGraph G),
      ∃ x : {z : HadGVar (X ⊕ Y) S //
        z ∈ hadamardSharedBipartitePaddedLocalImage
          (occAt (edgeGameConstraintGraph G) r)},
        x.1 = HadGVar.ZT (occAt (edgeGameConstraintGraph G) r) c₀ := by
    intro r
    have hc : HadGVar.ZT (occAt (edgeGameConstraintGraph G) r) c₀ ∈
        supportVertices (hadBalancedGadgetGraph (occAt (edgeGameConstraintGraph G) r)) := by
      unfold supportVertices
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      refine ⟨hadTEdge (occAt (edgeGameConstraintGraph G) r) c₀ 0, ?_, ?_⟩
      · unfold hadBalancedGadgetGraph
        rw [Multiset.mem_add]
        left
        rw [Multiset.mem_add]
        left
        unfold hadBalancedTEdges replicateMultiset
        rw [Multiset.mem_bind]
        refine ⟨hadTEdge (occAt (edgeGameConstraintGraph G) r) c₀ 0, ?_, ?_⟩
        · unfold hadTEdges
          rw [Multiset.mem_map]
          exact ⟨(c₀, 0), Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
        · rw [Multiset.mem_replicate]
          exact ⟨ne_of_gt (hadBranchDenP_pos (S := S)), rfl⟩
      · exact Or.inl rfl
    exact ⟨⟨HadGVar.ZT (occAt (edgeGameConstraintGraph G) r) c₀,
      hadamardSharedBipartiteGadget_support_mem_paddedLocalImage
        (occAt (edgeGameConstraintGraph G) r) hc⟩, rfl⟩
  let center : (r : Occ (edgeGameConstraintGraph G)) →
      {z : HadGVar (X ⊕ Y) S //
        z ∈ hadamardSharedBipartitePaddedLocalImage
          (occAt (edgeGameConstraintGraph G) r)} :=
    fun r => Classical.choose (hcenter r)
  have hcenter_spec (r : Occ (edgeGameConstraintGraph G)) :
      (center r).1 = HadGVar.ZT (occAt (edgeGameConstraintGraph G) r) c₀ :=
    Classical.choose_spec (hcenter r)
  let badSource : Occ (edgeGameConstraintGraph G) → Prop :=
    fun r => ¬ SatisfiesEdge (hadDecodeVal σ) (occAt (edgeGameConstraintGraph G) r)
  let badPower :
      (HadGVar (X ⊕ Y) S × (Fin 2 → Fin d)) → Prop :=
    fun p =>
      ¬ SatisfiesEdge τ
        (let v := walkEnd R hreg 2 p.1 p.2
         {fst := p.1, snd := v, rel := poweredRel R hreg 2 p.1 v})
  let witness :
      ∀ r : {r : Occ (edgeGameConstraintGraph G) // badSource r},
        ∃ y : {z : HadGVar (X ⊕ Y) S //
          z ∈ hadamardSharedBipartitePaddedLocalImage
            (occAt (edgeGameConstraintGraph G) r.1)},
          ∃ choices : Fin 2 → Fin d,
            (τ (center r.1).1, τ y.1) ∉ poweredRel R hreg 2
                (center r.1).1 y.1 ∧
            walkEnd R hreg 2 (center r.1).1 choices = y.1 ∧
            ({fst := (center r.1).1, snd := y.1,
                rel := poweredRel R hreg 2 (center r.1).1 y.1} :
              ConstraintEdge (HadGVar (X ⊕ Y) S)
                (BallAlphabet (S := Fin 8) d 2)) ∈ powerEdges R hreg 2 := by
    intro r
    have hfail :
        ¬ SatisfiesEdge
          (hadDecodeVal (poweredReadAssignment R hreg τ))
          (occAt (edgeGameConstraintGraph G) r.1) := by
      simpa [σ] using r.2
    simpa [R] using
      (edgeGameHadamardBipartitePaddedRegularizedCompose_exists_rejected_power_edge_of_unsatisfied_source_occurrence
        G r.1 hreg τ (center r.1) hfail)
  let yOf :
      ∀ r : {r : Occ (edgeGameConstraintGraph G) // badSource r},
        {z : HadGVar (X ⊕ Y) S //
          z ∈ hadamardSharedBipartitePaddedLocalImage
            (occAt (edgeGameConstraintGraph G) r.1)} :=
    fun r => Classical.choose (witness r)
  let choicesOf :
      ∀ r : {r : Occ (edgeGameConstraintGraph G) // badSource r},
        Fin 2 → Fin d :=
    fun r => Classical.choose (Classical.choose_spec (witness r))
  have witness_spec (r : {r : Occ (edgeGameConstraintGraph G) // badSource r}) :
      (τ (center r.1).1, τ (yOf r).1) ∉ poweredRel R hreg 2
          (center r.1).1 (yOf r).1 ∧
        walkEnd R hreg 2 (center r.1).1 (choicesOf r) = (yOf r).1 ∧
        ({fst := (center r.1).1, snd := (yOf r).1,
            rel := poweredRel R hreg 2 (center r.1).1 (yOf r).1} :
          ConstraintEdge (HadGVar (X ⊕ Y) S)
            (BallAlphabet (S := Fin 8) d 2)) ∈ powerEdges R hreg 2 :=
    Classical.choose_spec (Classical.choose_spec (witness r))
  have hbadOf (r : {r : Occ (edgeGameConstraintGraph G) // badSource r}) :
      badPower ((center r.1).1, choicesOf r) := by
    rcases witness_spec r with ⟨hy, hwalk, _hepow⟩
    have hbadedge : ¬ SatisfiesEdge τ
        ({fst := (center r.1).1, snd := (yOf r).1,
          rel := poweredRel R hreg 2 (center r.1).1 (yOf r).1} :
          ConstraintEdge (HadGVar (X ⊕ Y) S)
            (BallAlphabet (S := Fin 8) d 2)) := by
      simpa [SatisfiesEdge] using hy
    change ¬ SatisfiesEdge τ
      (let v := walkEnd R hreg 2 (center r.1).1 (choicesOf r)
       {fst := (center r.1).1, snd := v,
        rel := poweredRel R hreg 2 (center r.1).1 v})
    rw [hwalk]
    exact hbadedge
  let f :
      {r : Occ (edgeGameConstraintGraph G) // badSource r} →
        {p : HadGVar (X ⊕ Y) S × (Fin 2 → Fin d) // badPower p} :=
    fun r => ⟨((center r.1).1, choicesOf r), hbadOf r⟩
  have hsource :
      Fintype.card {r : Occ (edgeGameConstraintGraph G) // badSource r} =
        (edgeGameConstraintGraph G).unsatCount (hadDecodeVal σ) := by
    dsimp [badSource]
    change Fintype.card
        {r : Occ (edgeGameConstraintGraph G) // ¬ SatisfiesEdge
          (hadDecodeVal σ) (occAt (edgeGameConstraintGraph G) r)} =
      (edgeGameConstraintGraph G).unsatCount (hadDecodeVal σ)
    rw [card_occ_subtype (edgeGameConstraintGraph G) (fun e : ConstraintEdge (X ⊕ Y) S =>
      ¬ SatisfiesEdge (hadDecodeVal σ) e)]
    rfl
  have hpow :
      (power R hreg 2).unsatCount τ =
        ∑ u : HadGVar (X ⊕ Y) S,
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
          {p : HadGVar (X ⊕ Y) S × (Fin 2 → Fin d) // badPower p} =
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
  have hfiber (b :
      {p : HadGVar (X ⊕ Y) S × (Fin 2 → Fin d) // badPower p})
      (hb : b ∈ (Finset.univ :
        Finset {r : Occ (edgeGameConstraintGraph G) // badSource r}).image f) :
      ((Finset.univ : Finset
        {r : Occ (edgeGameConstraintGraph G) // badSource r}).filter
        (fun a => f a = b)).card ≤ D := by
    obtain ⟨a₀, _ha₀, ha₀b⟩ := Finset.mem_image.mp hb
    let g :
        {a : {r : Occ (edgeGameConstraintGraph G) // badSource r} // f a = b} →
          {r : Occ (edgeGameConstraintGraph G) //
            occAt (edgeGameConstraintGraph G) r =
              occAt (edgeGameConstraintGraph G) a₀.1} :=
      fun a => ⟨a.1.1, by
        have hfa : f a.1 = f a₀ := a.2.trans ha₀b.symm
        have hcenter_eq :
            (center a.1.1).1 = (center a₀.1).1 := by
          have hp0 := congrArg
            (fun q :
                {p : HadGVar (X ⊕ Y) S × (Fin 2 → Fin d) // badPower p} =>
              q.1.1) hfa
          dsimp [f] at hp0
          exact hp0
        have hzt :
            HadGVar.ZT (occAt (edgeGameConstraintGraph G) a.1.1) c₀ =
              HadGVar.ZT (occAt (edgeGameConstraintGraph G) a₀.1) c₀ := by
          rw [hcenter_spec a.1.1, hcenter_spec a₀.1] at hcenter_eq
          exact hcenter_eq
        injection hzt⟩
    have hg : Function.Injective g := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg
        (fun q : {r : Occ (edgeGameConstraintGraph G) //
          occAt (edgeGameConstraintGraph G) r =
            occAt (edgeGameConstraintGraph G) a₀.1} => q.1) hab
    have hcard :
        Fintype.card
            {a : {r : Occ (edgeGameConstraintGraph G) // badSource r} // f a = b} ≤ D := by
      calc
        Fintype.card
            {a : {r : Occ (edgeGameConstraintGraph G) // badSource r} // f a = b} ≤
            Fintype.card {r : Occ (edgeGameConstraintGraph G) //
              occAt (edgeGameConstraintGraph G) r =
                occAt (edgeGameConstraintGraph G) a₀.1} :=
          Fintype.card_le_of_injective g hg
        _ ≤ (edgeGameConstraintGraph G).degreeOn
            (occAt (edgeGameConstraintGraph G) a₀.1).fst :=
          hadamardShared_occAt_fiber_card_le_degreeOn
            (edgeGameConstraintGraph G) (occAt (edgeGameConstraintGraph G) a₀.1)
        _ = D := hH _
    rw [← Fintype.card_subtype]
    exact hcard
  have hcard_bad :
      Fintype.card {r : Occ (edgeGameConstraintGraph G) // badSource r} ≤
        D * Fintype.card
          {p : HadGVar (X ⊕ Y) S × (Fin 2 → Fin d) // badPower p} := by
    calc
      Fintype.card {r : Occ (edgeGameConstraintGraph G) // badSource r} =
          (Finset.univ : Finset
            {r : Occ (edgeGameConstraintGraph G) // badSource r}).card := by simp
      _ ≤ D * ((Finset.univ : Finset
          {r : Occ (edgeGameConstraintGraph G) // badSource r}).image f).card :=
        Finset.card_le_mul_card_image
          (Finset.univ : Finset
            {r : Occ (edgeGameConstraintGraph G) // badSource r}) D hfiber
      _ ≤ D * Fintype.card
          {p : HadGVar (X ⊕ Y) S × (Fin 2 → Fin d) // badPower p} := by
        exact Nat.mul_le_mul_left _ (Finset.card_le_card (by
          intro b hb
          simp))
  calc
    (edgeGameConstraintGraph G).unsatCount (hadDecodeVal σ) =
        Fintype.card {r : Occ (edgeGameConstraintGraph G) // badSource r} :=
      hsource.symm
    _ ≤ D * Fintype.card
        {p : HadGVar (X ⊕ Y) S × (Fin 2 → Fin d) // badPower p} :=
      hcard_bad
    _ = D * (power R hreg 2).unsatCount τ := by rw [hpower]

set_option maxHeartbeats 1500000 in
/-- The valid-cloud implication for the regularized padded MRY carrier. -/
theorem edgeGameHadamardBipartitePaddedRegularizedCompose_power_satisfiable_implies_source_satisfiable
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E]
    (G : EdgeGame X Y S S E) {d : ℕ}
    (hreg :
      (edgeGameHadamardBipartitePaddedRegularizedCompose G).IsRegular d)
    (hpower :
      (power (edgeGameHadamardBipartitePaddedRegularizedCompose G) hreg 2).Satisfiable) :
    (edgeGameConstraintGraph G).Satisfiable := by
  let R := edgeGameHadamardBipartitePaddedRegularizedCompose G
  have hcover : ∀ u x : HadGVar (X ⊕ Y) S,
      x ∈ ballFinset R hreg 2 u →
        ∃ choices : Fin 2 → Fin d,
          walkEnd R hreg 2 u choices = x ∧
          ({fst := u, snd := x, rel := poweredRel R hreg 2 u x} :
            ConstraintEdge (HadGVar (X ⊕ Y) S)
              (BallAlphabet (S := Fin 8) d 2)) ∈ powerEdges R hreg 2 := by
    intro u x hx
    exact exists_power_edge_from_to_of_ball_of_has_self_loops R hreg
      (edgeGameHadamardBipartitePaddedRegularizedCompose_hasSelfLoops G) u x hx
  obtain ⟨τ, hτ⟩ := hpower
  obtain ⟨σ, hdecode⟩ :=
    exists_global_decode_of_power_satisfies_of_ball_coverage R hreg hcover τ hτ
  have hRsat : R.Satisfies σ :=
    satisfies_of_power_satisfies_of_global_decode_of_has_self_loops R hreg
      (edgeGameHadamardBipartitePaddedRegularizedCompose_hasSelfLoops G)
      τ σ hdecode hτ
  have hPsat :
      (edgeGameHadamardBipartitePaddedCompose G).Satisfies σ :=
    (edgeGameHadamardBipartitePaddedRegularizedCompose_satisfies_iff G σ).mpr hRsat
  refine ⟨hadDecodeVal σ, ?_⟩
  exact edgeGameHadamardBipartitePaddedCompose_source_satisfies_of_composed G σ hPsat

set_option maxHeartbeats 1500000 in
/-- For a uniform `D`-biregular edge game `G` whose constraint graph has no repeated occurrences
(`occAt` injective), `1 - G.value ≤ K · B² · UNSAT(power²)`, where `power²` is the two-step power of
the shared regularized carrier, `K` is the size of the local Hadamard model and
`B = 2 (2 K² (D + 1) + 1)`. -/
theorem edgeGame_hadamardShared_source_value_le_constant_mul_power_UNSAT_of_occAt_injective
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E] [Nonempty E]
    (G : EdgeGame X Y S S E) {D d : ℕ}
    (hG : G.IsBiregular D)
    (hreg :
      (edgeGameHadamardSharedRegularizedCarrier G).IsRegular d)
    (hq : G.q = FDist.uniform E)
    (huniq : Function.Injective (occAt (edgeGameConstraintGraph G))) :
    1 - G.value ≤
      (Fintype.card (hadamardOccurrenceLocalVarModel S) *
        (2 * (2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) + 1)) ^ 2 : ℝ) *
        (power (edgeGameHadamardSharedRegularizedCarrier G) hreg 2).UNSAT := by
  have hgraphReg : (edgeGameConstraintGraph G).IsRegular D :=
    edgeGameConstraintGraph_isRegular_of_biregular G hG
  have hE : 0 < (edgeGameConstraintGraph G).numEdges := by
    rw [edgeGameConstraintGraph_numEdges]
    exact Fintype.card_pos
  have hreg' :
      (hadamardSharedRegularizedCompleteCompose
        (edgeGameConstraintGraph G)).IsRegular d := by
    simpa [edgeGameHadamardSharedRegularizedCarrier] using hreg
  have hfinal :=
    hadamardSharedRegularizedCompleteCompose_source_UNSAT_le_constant_mul_power_UNSAT_of_occAt_injective
      (edgeGameConstraintGraph G) huniq hgraphReg hreg' hE
  calc
    1 - G.value = (edgeGameConstraintGraph G).UNSAT :=
      (edgeGameConstraintGraph_UNSAT_eq_one_sub_value G hq).symm
    _ ≤
        (Fintype.card (hadamardOccurrenceLocalVarModel S) *
          (2 * (2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) + 1)) ^ 2 : ℝ) *
          (power (edgeGameHadamardSharedRegularizedCarrier G) hreg 2).UNSAT := by
      simpa [edgeGameHadamardSharedRegularizedCarrier] using hfinal

set_option maxHeartbeats 1500000 in
/-- For a uniform `D`-biregular edge game `G`, `1 - G.value ≤ D · K · B² · UNSAT(power²)`, with
`K` and `B = 2 (2 K² (D + 1) + 1)` as in
`edgeGame_hadamardShared_source_value_le_constant_mul_power_UNSAT_of_occAt_injective`. -/
theorem edgeGame_hadamardShared_source_value_le_bounded_constant_mul_power_UNSAT
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E] [Nonempty E]
    (G : EdgeGame X Y S S E) {D d : ℕ}
    (hG : G.IsBiregular D)
    (hreg :
      (edgeGameHadamardSharedRegularizedCarrier G).IsRegular d)
    (hq : G.q = FDist.uniform E) :
    1 - G.value ≤
      (D * (Fintype.card (hadamardOccurrenceLocalVarModel S) *
        (2 * (2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) + 1)) ^ 2) : ℝ) *
        (power (edgeGameHadamardSharedRegularizedCarrier G) hreg 2).UNSAT := by
  have hgraphReg : (edgeGameConstraintGraph G).IsRegular D :=
    edgeGameConstraintGraph_isRegular_of_biregular G hG
  have hE : 0 < (edgeGameConstraintGraph G).numEdges := by
    rw [edgeGameConstraintGraph_numEdges]
    exact Fintype.card_pos
  have hreg' :
      (hadamardSharedRegularizedCompleteCompose
        (edgeGameConstraintGraph G)).IsRegular d := by
    simpa [edgeGameHadamardSharedRegularizedCarrier] using hreg
  have hfinal :=
    hadamardSharedRegularizedCompleteCompose_source_UNSAT_le_bounded_source_constant_mul_power_UNSAT
      (edgeGameConstraintGraph G) hgraphReg hreg' hE
  calc
    1 - G.value = (edgeGameConstraintGraph G).UNSAT :=
      (edgeGameConstraintGraph_UNSAT_eq_one_sub_value G hq).symm
    _ ≤
        (D * (Fintype.card (hadamardOccurrenceLocalVarModel S) *
          (2 * (2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) + 1)) ^ 2) : ℝ) *
          (power (edgeGameHadamardSharedRegularizedCarrier G) hreg 2).UNSAT := by
      simpa [edgeGameHadamardSharedRegularizedCarrier] using hfinal

/-- The number of source edge occurrences beyond one representative per endpoint pair. -/
def endpointParallelCount
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : ConstraintGraph V S) : ℕ :=
  G.numEdges -
    (G.edges.toFinset.image (fun e => (e.fst, e.snd))).card

set_option maxHeartbeats 1500000 in
theorem hadamardSharedReadAssignment_unsatCount_le_power_unsatCount_add_endpointParallelCount
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : ConstraintGraph V S) {d : ℕ}
    (hreg :
      (hadamardSharedRegularizedCompleteCompose G).IsRegular d)
    (τ : Assignment (hadamardSharedSupportVertex G)
      (BallAlphabet (S := Fin 8) d 2)) :
    G.unsatCount
        (hadDecodeVal
          (hadamardSharedExtendAssignment G
            (poweredReadAssignment
              (hadamardSharedRegularizedCompleteCompose G) hreg τ))) ≤
        (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).unsatCount τ +
        endpointParallelCount G := by
  classical
  let R := hadamardSharedRegularizedCompleteCompose G
  let σ : Assignment (hadamardSharedSupportVertex G) (Fin 8) :=
    poweredReadAssignment R hreg τ
  let σraw : Assignment (HadGVar V S) (Fin 8) :=
    hadamardSharedExtendAssignment G σ
  let c₀ : BCoin (sHadE S) :=
    Classical.choice (inferInstance : Nonempty (BCoin (sHadE S)))
  have hcenter : ∀ r : Occ G, ∃ x : hadamardSharedLocalVertex G r,
      x.1.1 = HadGVar.ZT (occAt G r) c₀ := by
    intro r
    have hc : HadGVar.ZT (occAt G r) c₀ ∈
        supportVertices (hadBalancedGadgetGraph (occAt G r)) := by
      unfold supportVertices
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      refine ⟨hadTEdge (occAt G r) c₀ 0, ?_, ?_⟩
      · unfold hadBalancedGadgetGraph
        rw [Multiset.mem_add]
        left
        rw [Multiset.mem_add]
        left
        unfold hadBalancedTEdges replicateMultiset
        rw [Multiset.mem_bind]
        refine ⟨hadTEdge (occAt G r) c₀ 0, ?_, ?_⟩
        · unfold hadTEdges
          rw [Multiset.mem_map]
          exact ⟨(c₀, 0), Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
        · rw [Multiset.mem_replicate]
          exact ⟨ne_of_gt (hadBranchDenP_pos (S := S)), rfl⟩
      · exact Or.inl rfl
    have hglobal : HadGVar.ZT (occAt G r) c₀ ∈
        hadamardSharedSupport G := by
      unfold hadamardSharedSupport
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨r, hc⟩⟩
    exact ⟨⟨⟨HadGVar.ZT (occAt G r) c₀, hglobal⟩, hc⟩, rfl⟩
  let center : (r : Occ G) → hadamardSharedLocalVertex G r :=
    fun r => Classical.choose (hcenter r)
  have hcenter_spec (r : Occ G) :
      (center r).1.1 = HadGVar.ZT (occAt G r) c₀ :=
    Classical.choose_spec (hcenter r)
  let badSource : Occ G → Prop :=
    fun r => ¬ SatisfiesEdge (hadDecodeVal σraw) (occAt G r)
  let badPower :
      (hadamardSharedSupportVertex G × (Fin 2 → Fin d)) → Prop :=
    fun p =>
      ¬ SatisfiesEdge τ
        (let v := walkEnd R hreg 2 p.1 p.2
         {fst := p.1, snd := v, rel := poweredRel R hreg 2 p.1 v})
  let witness :
      ∀ r : {r : Occ G // badSource r},
        ∃ y : hadamardSharedLocalVertex G r.1, ∃ choices : Fin 2 → Fin d,
          (τ (center r.1).1, τ y.1) ∉ poweredRel R hreg 2
              (center r.1).1 y.1 ∧
          walkEnd R hreg 2 (center r.1).1 choices = y.1 ∧
          ({fst := (center r.1).1, snd := y.1,
              rel := poweredRel R hreg 2 (center r.1).1 y.1} :
            ConstraintEdge (hadamardSharedSupportVertex G)
              (BallAlphabet (S := Fin 8) d 2)) ∈ powerEdges R hreg 2 := by
    intro r
    have hfail :
        ¬ SatisfiesEdge
          (hadDecodeVal
            (hadamardSharedExtendAssignment G
              (poweredReadAssignment R hreg τ)))
          (occAt G r.1) := by
      simpa [σraw, σ, R] using r.2
    simpa [R] using
      (hadamardShared_exists_rejected_power_edge_of_unsatisfied_source_occurrence
        G r.1 hreg τ (center r.1) hfail)
  let yOf :
      ∀ r : {r : Occ G // badSource r}, hadamardSharedLocalVertex G r.1 :=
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
          ConstraintEdge (hadamardSharedSupportVertex G)
            (BallAlphabet (S := Fin 8) d 2)) ∈ powerEdges R hreg 2 :=
    Classical.choose_spec (Classical.choose_spec (witness r))
  have hbadOf (r : {r : Occ G // badSource r}) :
      badPower ((center r.1).1, choicesOf r) := by
    rcases witness_spec r with ⟨hy, hwalk, _hepow⟩
    have hbadedge : ¬ SatisfiesEdge τ
        ({fst := (center r.1).1, snd := (yOf r).1,
          rel := poweredRel R hreg 2 (center r.1).1 (yOf r).1} :
          ConstraintEdge (hadamardSharedSupportVertex G)
            (BallAlphabet (S := Fin 8) d 2)) := by
      simpa [SatisfiesEdge] using hy
    change ¬ SatisfiesEdge τ
      (let v := walkEnd R hreg 2 (center r.1).1 (choicesOf r)
       {fst := (center r.1).1, snd := v,
        rel := poweredRel R hreg 2 (center r.1).1 v})
    rw [hwalk]
    exact hbadedge
  let endpointSet : Finset (V × V) :=
    G.edges.toFinset.image (fun e => (e.fst, e.snd))
  have hrep_exists (q : {q : V × V // q ∈ endpointSet}) :
      ∃ r : Occ G,
        (occAt G r).fst = q.1.1 ∧ (occAt G r).snd = q.1.2 := by
    rcases Finset.mem_image.mp q.2 with ⟨e, he, heq⟩
    have he' : e ∈ G.edges := Multiset.mem_toFinset.mp he
    have helist : e ∈ occList G := by
      simpa [occList] using he'
    rcases List.mem_iff_get.mp helist with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have hr' : occAt G r = e := by
      simpa [occAt] using hr
    constructor
    · rw [hr']
      exact congrArg Prod.fst heq
    · rw [hr']
      exact congrArg Prod.snd heq
  let repOcc : {q : V × V // q ∈ endpointSet} → Occ G :=
    fun q => Classical.choose (hrep_exists q)
  have repOcc_spec (q : {q : V × V // q ∈ endpointSet}) :
      (occAt G (repOcc q)).fst = q.1.1 ∧
        (occAt G (repOcc q)).snd = q.1.2 :=
    Classical.choose_spec (hrep_exists q)
  have repOcc_inj : Function.Injective repOcc := by
    intro q₁ q₂ hq
    apply Subtype.ext
    have hkey := congrArg
      (fun r : Occ G => ((occAt G r).fst, (occAt G r).snd)) hq
    have hqfst : q₁.1.1 = q₂.1.1 := by
      calc
        q₁.1.1 = (occAt G (repOcc q₁)).fst :=
          (repOcc_spec q₁).1.symm
        _ = (occAt G (repOcc q₂)).fst := congrArg Prod.fst hkey
        _ = q₂.1.1 := (repOcc_spec q₂).1
    have hqsnd : q₁.1.2 = q₂.1.2 := by
      calc
        q₁.1.2 = (occAt G (repOcc q₁)).snd :=
          (repOcc_spec q₁).2.symm
        _ = (occAt G (repOcc q₂)).snd := congrArg Prod.snd hkey
        _ = q₂.1.2 := (repOcc_spec q₂).2
    have hqkey : q₁.1 = q₂.1 := Prod.ext hqfst hqsnd
    exact hqkey
  let good : Finset (Occ G) :=
    (Finset.univ : Finset {q : V × V // q ∈ endpointSet}).image repOcc
  have hgood_card : good.card = endpointSet.card := by
    dsimp [good]
    rw [Finset.card_image_iff.mpr]
    · simp
    · intro q₁ hq₁ q₂ hq₂ hq
      exact repOcc_inj hq
  let bad : Finset (Occ G) :=
    (Finset.univ : Finset (Occ G)).filter badSource
  let goodBad : Finset (Occ G) := bad.filter (fun r => r ∈ good)
  let badRest : Finset (Occ G) := bad \ good

  have hsource_subtype :
      Fintype.card {r : Occ G // badSource r} =
        G.unsatCount (hadDecodeVal σraw) := by
    dsimp [badSource]
    change Fintype.card
        {r : Occ G // ¬ SatisfiesEdge
          (hadDecodeVal σraw) (occAt G r)} =
      G.unsatCount (hadDecodeVal σraw)
    rw [card_occ_subtype G (fun e : ConstraintEdge V S =>
      ¬ SatisfiesEdge (hadDecodeVal σraw) e)]
    rfl
  have hbad_card :
      bad.card = Fintype.card {r : Occ G // badSource r} := by
    dsimp [bad]
    rw [Fintype.card_subtype]
  have hsource : bad.card = G.unsatCount (hadDecodeVal σraw) :=
    hbad_card.trans hsource_subtype
  have hgoodBad_card :
      goodBad.card =
        Fintype.card {r : Occ G // badSource r ∧ r ∈ good} := by
    dsimp [goodBad, bad]
    rw [Fintype.card_subtype]
    simp only [Finset.filter_filter]
  let f :
      {r : Occ G // badSource r ∧ r ∈ good} →
        {p : hadamardSharedSupportVertex G × (Fin 2 → Fin d) // badPower p} :=
    fun r =>
      ⟨((center r.1).1, choicesOf ⟨r.1, r.2.1⟩),
        hbadOf ⟨r.1, r.2.1⟩⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hcenter_eq :
        (center a.1).1 = (center b.1).1 := by
      have hp0 := congrArg
        (fun q :
            {p : hadamardSharedSupportVertex G × (Fin 2 → Fin d) // badPower p} =>
          q.1.1) hab
      dsimp [f] at hp0
      exact hp0
    have hvar :
        (center a.1).1.1 = (center b.1).1.1 :=
      congrArg Subtype.val hcenter_eq
    have hzt :
        HadGVar.ZT (occAt G a.1) c₀ = HadGVar.ZT (occAt G b.1) c₀ := by
      rw [hcenter_spec a.1, hcenter_spec b.1] at hvar
      exact hvar
    have hedge : occAt G a.1 = occAt G b.1 := by
      injection hzt
    obtain ⟨q₁, _hq₁, hq₁⟩ := Finset.mem_image.mp a.2.2
    obtain ⟨q₂, _hq₂, hq₂⟩ := Finset.mem_image.mp b.2.2
    have hkey : q₁.1 = q₂.1 := by
      apply Prod.ext
      · calc
          q₁.1.1 = (occAt G (repOcc q₁)).fst :=
            (repOcc_spec q₁).1.symm
          _ = (occAt G a.1).fst := by rw [hq₁]
          _ = (occAt G b.1).fst := congrArg ConstraintEdge.fst hedge
          _ = (occAt G (repOcc q₂)).fst := by rw [hq₂]
          _ = q₂.1.1 := (repOcc_spec q₂).1
      · calc
          q₁.1.2 = (occAt G (repOcc q₁)).snd :=
            (repOcc_spec q₁).2.symm
          _ = (occAt G a.1).snd := by rw [hq₁]
          _ = (occAt G b.1).snd := congrArg ConstraintEdge.snd hedge
          _ = (occAt G (repOcc q₂)).snd := by rw [hq₂]
          _ = q₂.1.2 := (repOcc_spec q₂).2
    have hqeq : q₁ = q₂ := by
      apply Subtype.ext
      exact hkey
    have habval : a.1 = b.1 := by
      calc
        a.1 = repOcc q₁ := hq₁.symm
        _ = repOcc q₂ := congrArg repOcc hqeq
        _ = b.1 := hq₂
    exact Subtype.ext habval
  have hpow :
      (power R hreg 2).unsatCount τ =
        ∑ u : hadamardSharedSupportVertex G,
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
          {p : hadamardSharedSupportVertex G × (Fin 2 → Fin d) // badPower p} =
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
  have hgoodBad_power :
      goodBad.card ≤ (power R hreg 2).unsatCount τ := by
    calc
      goodBad.card =
          Fintype.card {r : Occ G // badSource r ∧ r ∈ good} := hgoodBad_card
      _ ≤ Fintype.card
          {p : hadamardSharedSupportVertex G × (Fin 2 → Fin d) // badPower p} :=
        Fintype.card_le_of_injective f hf_inj
      _ = (power R hreg 2).unsatCount τ := hpower
  have hbad_union : goodBad ∪ badRest = bad := by
    ext r
    by_cases hr : r ∈ good
    · simp [goodBad, badRest, hr]
    · simp [goodBad, badRest, hr]
  have hbad_split : bad.card ≤ goodBad.card + badRest.card := by
    calc
      bad.card = (goodBad ∪ badRest).card := by rw [hbad_union]
      _ ≤ goodBad.card + badRest.card := Finset.card_union_le _ _
  have hrest_subset :
      badRest ⊆ (Finset.univ : Finset (Occ G)) \ good := by
    intro r hr
    rcases Finset.mem_sdiff.mp hr with ⟨hrbad, hrgood⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrgood⟩
  have hrest_card : badRest.card ≤ endpointParallelCount G := by
    calc
      badRest.card ≤
          ((Finset.univ : Finset (Occ G)) \ good).card :=
        Finset.card_le_card hrest_subset
      _ = Fintype.card (Occ G) - good.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ good)]
        simp
      _ = G.numEdges - endpointSet.card := by
        rw [card_occ_had G, hgood_card]
      _ = endpointParallelCount G := by
        rfl
  have hfinal :
      G.unsatCount (hadDecodeVal σraw) ≤
        (power R hreg 2).unsatCount τ + endpointParallelCount G := by
    calc
      G.unsatCount (hadDecodeVal σraw) = bad.card := hsource.symm
      _ ≤ goodBad.card + badRest.card := hbad_split
      _ ≤ (power R hreg 2).unsatCount τ + endpointParallelCount G :=
        Nat.add_le_add hgoodBad_power hrest_card
  simpa [σraw, σ, R] using hfinal

set_option maxHeartbeats 1500000 in
theorem hadamardSharedReadAssignment_unsatFracOn_le_power_unsatFracOn_add_endpointParallelFraction
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : ConstraintGraph V S) {d : ℕ}
    (hreg :
      (hadamardSharedRegularizedCompleteCompose G).IsRegular d)
    (τ : Assignment (hadamardSharedSupportVertex G)
      (BallAlphabet (S := Fin 8) d 2))
    (hE : 0 < G.numEdges) :
    G.unsatFracOn
        (hadDecodeVal
          (hadamardSharedExtendAssignment G
            (poweredReadAssignment
              (hadamardSharedRegularizedCompleteCompose G) hreg τ))) ≤
      (Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2 : ℝ) *
          (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).unsatFracOn τ +
        (endpointParallelCount G : ℝ) / G.numEdges := by
  classical
  let R := hadamardSharedRegularizedCompleteCompose G
  let P := power R hreg 2
  let σraw : Assignment (HadGVar V S) (Fin 8) :=
    hadamardSharedExtendAssignment G
      (poweredReadAssignment R hreg τ)
  let σsource : Assignment V S := hadDecodeVal σraw
  let K : ℕ := Fintype.card (hadamardOccurrenceLocalVarModel S)
  have hcount :=
    hadamardSharedReadAssignment_unsatCount_le_power_unsatCount_add_endpointParallelCount
      G hreg τ
  have hcountN :
      G.unsatCount σsource ≤ P.unsatCount τ + endpointParallelCount G := by
    simpa [σsource, σraw, P, R] using hcount
  have hcard :
      Fintype.card (hadamardSharedSupportVertex G) ≤ G.numEdges * K := by
    simpa [K] using
      (hadamardSharedSupportVertex_card_le_occurrenceCount_mul_localModel G)
  have hnum : P.numEdges ≤ (K * d ^ 2) * G.numEdges := by
    dsimp [P]
    rw [numEdges_power]
    calc
      Fintype.card (hadamardSharedSupportVertex G) * d ^ 2 ≤
          (G.numEdges * K) * d ^ 2 :=
        Nat.mul_le_mul_right _ hcard
      _ = (K * d ^ 2) * G.numEdges := by ring
  have hRpos : Nonempty (hadamardSharedSupportVertex G) :=
    hadamardSharedSupportVertex_nonempty_of_numEdges_pos G hE
  have hdpos : 0 < d := by
    obtain ⟨u⟩ := hRpos
    obtain ⟨e, he, hfst, _hsnd⟩ :=
      hadamardSharedRegularizedCompleteCompose_hasSelfLoops G u
    have hfstmem :
        e ∈ (hadamardSharedRegularizedCompleteCompose G).edges.filter
          (fun e => e.fst = u) :=
      Multiset.mem_filter.mpr ⟨he, hfst⟩
    have hcard :
        0 <
          ((hadamardSharedRegularizedCompleteCompose G).edges.filter
            (fun e => e.fst = u)).card := by
      apply Multiset.card_pos.mpr
      intro hz
      rw [hz] at hfstmem
      simp at hfstmem
    have hdeg :
        0 < (hadamardSharedRegularizedCompleteCompose G).degreeOn u := by
      unfold ConstraintGraph.degreeOn
      omega
    rw [← hreg u]
    exact hdeg
  have hcardRpos : 0 < Fintype.card (hadamardSharedSupportVertex G) :=
    Fintype.card_pos_iff.mpr hRpos
  have hPpos : 0 < P.numEdges := by
    dsimp [P]
    rw [numEdges_power]
    exact Nat.mul_pos hcardRpos (Nat.pow_pos hdpos)
  have hER : (0 : ℝ) < (G.numEdges : ℝ) := by
    exact_mod_cast hE
  have hPR : (0 : ℝ) < (P.numEdges : ℝ) := by
    exact_mod_cast hPpos
  have hnumR :
      (P.numEdges : ℝ) ≤ (K * d ^ 2 : ℝ) * (G.numEdges : ℝ) := by
    exact_mod_cast hnum
  have hPcount0 : 0 ≤ (P.unsatCount τ : ℝ) :=
    Nat.cast_nonneg _
  have hscaledR :
      (P.unsatCount τ : ℝ) * (P.numEdges : ℝ) ≤
        (K * d ^ 2 : ℝ) * (P.unsatCount τ : ℝ) * (G.numEdges : ℝ) := by
    calc
      (P.unsatCount τ : ℝ) * (P.numEdges : ℝ) ≤
          (P.unsatCount τ : ℝ) *
            ((K * d ^ 2 : ℝ) * (G.numEdges : ℝ)) :=
        mul_le_mul_of_nonneg_left hnumR hPcount0
      _ = (K * d ^ 2 : ℝ) * (P.unsatCount τ : ℝ) *
          (G.numEdges : ℝ) := by ring
  have hPfrac :
      (P.unsatCount τ : ℝ) / (G.numEdges : ℝ) ≤
        (K * d ^ 2 : ℝ) *
          ((P.unsatCount τ : ℝ) / (P.numEdges : ℝ)) := by
    apply (div_le_iff₀ hER).2
    calc
      (P.unsatCount τ : ℝ) ≤
          ((K * d ^ 2 : ℝ) * (P.unsatCount τ : ℝ) *
            (G.numEdges : ℝ)) / (P.numEdges : ℝ) :=
        (le_div_iff₀ hPR).2 hscaledR
      _ = ((K * d ^ 2 : ℝ) *
          ((P.unsatCount τ : ℝ) / (P.numEdges : ℝ))) *
          (G.numEdges : ℝ) := by
        field_simp
  have hcountR :
      (G.unsatCount σsource : ℝ) ≤
        (P.unsatCount τ : ℝ) + (endpointParallelCount G : ℝ) := by
    exact_mod_cast hcountN
  have hsourceFrac :
      (G.unsatCount σsource : ℝ) / (G.numEdges : ℝ) ≤
        (P.unsatCount τ : ℝ) / (G.numEdges : ℝ) +
          (endpointParallelCount G : ℝ) / (G.numEdges : ℝ) := by
    calc
      (G.unsatCount σsource : ℝ) / (G.numEdges : ℝ) ≤
          ((P.unsatCount τ : ℝ) + (endpointParallelCount G : ℝ)) /
            (G.numEdges : ℝ) :=
        div_le_div_of_nonneg_right hcountR (le_of_lt hER)
      _ = (P.unsatCount τ : ℝ) / (G.numEdges : ℝ) +
          (endpointParallelCount G : ℝ) / (G.numEdges : ℝ) := by ring
  have hfinal :
      (P.unsatCount τ : ℝ) / (G.numEdges : ℝ) +
          (endpointParallelCount G : ℝ) / (G.numEdges : ℝ) ≤
        (K * d ^ 2 : ℝ) *
            ((P.unsatCount τ : ℝ) / (P.numEdges : ℝ)) +
          (endpointParallelCount G : ℝ) / (G.numEdges : ℝ) :=
    add_le_add hPfrac (le_refl _)
  have hbound :
      (G.unsatCount σsource : ℝ) / (G.numEdges : ℝ) ≤
        (K * d ^ 2 : ℝ) * ((P.unsatCount τ : ℝ) / (P.numEdges : ℝ)) +
          (endpointParallelCount G : ℝ) / (G.numEdges : ℝ) :=
    hsourceFrac.trans hfinal
  simpa [ConstraintGraph.unsatFracOn, σsource, σraw, P, R, K] using hbound

omit [Nonempty S] in
theorem edgeGameConstraintGraph_endpointImage
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E] [Nonempty E]
    (G : EdgeGame X Y S S E) :
    (edgeGameConstraintGraph G).edges.toFinset.image
        (fun e => (e.fst, e.snd)) =
      G.visiblePairImage.image
        (fun p => (Sum.inl p.1, Sum.inr p.2)) := by
  classical
  ext q
  constructor
  · intro hq
    rcases Finset.mem_image.mp hq with ⟨e, he, rfl⟩
    have he' : e ∈ (edgeGameConstraintGraph G).edges :=
      Multiset.mem_toFinset.mp he
    unfold edgeGameConstraintGraph at he'
    rw [Multiset.mem_map] at he'
    rcases he' with ⟨e₀, he₀, heq⟩
    apply Finset.mem_image.mpr
    refine ⟨(G.left e₀, G.right e₀), ?_, ?_⟩
    · simp only [EdgeGame.visiblePairImage, Finset.mem_image, Finset.mem_univ,
        true_and]
      exact ⟨e₀, rfl⟩
    · simpa [edgeGameConstraintEdge] using
        congrArg (fun e => (e.fst, e.snd)) heq
  · intro hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    simp only [EdgeGame.visiblePairImage, Finset.mem_image, Finset.mem_univ,
      true_and] at hp
    rcases hp with ⟨e, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨ConstraintEdge.mk (V := X ⊕ Y) (S := S)
      (Sum.inl (G.left e)) (Sum.inr (G.right e))
      ((Finset.univ : Finset (S × S)).filter
        (fun p => G.accept e p.1 p.2)), ?_, ?_⟩
    · apply Multiset.mem_toFinset.mpr
      unfold edgeGameConstraintGraph
      rw [Multiset.mem_map]
      exact ⟨e, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    · rfl

omit [Nonempty S] in
theorem edgeGameConstraintGraph_endpointParallelCount
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E] [Nonempty E]
    (G : EdgeGame X Y S S E) :
    endpointParallelCount (edgeGameConstraintGraph G) = G.parallelEdgeCount := by
  classical
  rw [endpointParallelCount, edgeGameConstraintGraph_numEdges]
  rw [edgeGameConstraintGraph_endpointImage]
  unfold EdgeGame.parallelEdgeCount
  have hcard :
      (G.visiblePairImage.image
        (fun p => ((Sum.inl p.1 : X ⊕ Y), (Sum.inr p.2 : X ⊕ Y)))).card =
        G.visiblePairImage.card := by
    apply Finset.card_image_iff.mpr
    intro p hp q hq heq
    apply Prod.ext
    · exact Sum.inl.inj (congrArg Prod.fst heq)
    · exact Sum.inr.inj (congrArg Prod.snd heq)
  rw [hcard]
  rfl

set_option maxHeartbeats 1500000 in
theorem edgeGame_hadamardSharedReadAssignment_unsatCount_le_power_unsatCount_add_parallelEdgeCount
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E] [Nonempty E]
    (G : EdgeGame X Y S S E) {d : ℕ}
    (hreg :
      (edgeGameHadamardSharedRegularizedCarrier G).IsRegular d)
    (τ : Assignment
      (hadamardSharedSupportVertex (edgeGameConstraintGraph G))
      (BallAlphabet (S := Fin 8) d 2)) :
    (edgeGameConstraintGraph G).unsatCount
        (hadDecodeVal
          (hadamardSharedExtendAssignment (edgeGameConstraintGraph G)
            (poweredReadAssignment
              (edgeGameHadamardSharedRegularizedCarrier G) hreg τ))) ≤
        (power (edgeGameHadamardSharedRegularizedCarrier G) hreg 2).unsatCount τ +
        G.parallelEdgeCount := by
  have hcount :=
    hadamardSharedReadAssignment_unsatCount_le_power_unsatCount_add_endpointParallelCount
      (edgeGameConstraintGraph G) hreg τ
  simpa [edgeGameHadamardSharedRegularizedCarrier,
    edgeGameConstraintGraph_endpointParallelCount] using hcount

set_option maxHeartbeats 1500000 in
theorem edgeGame_hadamardSharedReadAssignment_unsatFracOn_le_power_unsatFracOn_add_parallelEdgeFraction
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E] [Nonempty E]
    (G : EdgeGame X Y S S E)
    {d : ℕ}
    (hreg :
      (edgeGameHadamardSharedRegularizedCarrier G).IsRegular d)
    (τ : Assignment
      (hadamardSharedSupportVertex (edgeGameConstraintGraph G))
      (BallAlphabet (S := Fin 8) d 2)) :
    (edgeGameConstraintGraph G).unsatFracOn
        (hadDecodeVal
          (hadamardSharedExtendAssignment (edgeGameConstraintGraph G)
            (poweredReadAssignment
              (edgeGameHadamardSharedRegularizedCarrier G) hreg τ))) ≤
      (Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2 : ℝ) *
          (power (edgeGameHadamardSharedRegularizedCarrier G) hreg 2).unsatFracOn τ +
        (G.parallelEdgeCount : ℝ) / (Fintype.card E : ℝ) := by
  have hE : 0 < (edgeGameConstraintGraph G).numEdges := by
    rw [edgeGameConstraintGraph_numEdges]
    exact Fintype.card_pos
  have hfrac :=
    hadamardSharedReadAssignment_unsatFracOn_le_power_unsatFracOn_add_endpointParallelFraction
      (edgeGameConstraintGraph G) hreg τ hE
  simpa [edgeGameHadamardSharedRegularizedCarrier,
    edgeGameConstraintGraph_numEdges,
    edgeGameConstraintGraph_endpointParallelCount] using hfrac

set_option maxHeartbeats 1500000 in
/-- For a uniform edge game `G` and a `d`-regular shared carrier,
`1 - G.value ≤ K · d² · UNSAT(power²) + (parallel edges) / |E|`, where `K` is the size of the local
Hadamard model. -/
theorem edgeGame_hadamardShared_source_value_le_power_UNSAT_add_parallelEdgeFraction
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E] [Nonempty E]
    (G : EdgeGame X Y S S E)
    {d : ℕ}
    (hreg :
      (edgeGameHadamardSharedRegularizedCarrier G).IsRegular d)
    (hq : G.q = FDist.uniform E) :
    1 - G.value ≤
      (Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2 : ℝ) *
          (power (edgeGameHadamardSharedRegularizedCarrier G) hreg 2).UNSAT +
        (G.parallelEdgeCount : ℝ) / (Fintype.card E : ℝ) := by
  obtain ⟨τ, hτ⟩ :=
    (power (edgeGameHadamardSharedRegularizedCarrier G) hreg 2).exists_unsatFracOn_eq_UNSAT
  have hfrac :=
    edgeGame_hadamardSharedReadAssignment_unsatFracOn_le_power_unsatFracOn_add_parallelEdgeFraction
      G hreg τ
  calc
    1 - G.value = (edgeGameConstraintGraph G).UNSAT :=
      (edgeGameConstraintGraph_UNSAT_eq_one_sub_value G hq).symm
    _ ≤ (edgeGameConstraintGraph G).unsatFracOn
        (hadDecodeVal
          (hadamardSharedExtendAssignment (edgeGameConstraintGraph G)
            (poweredReadAssignment
              (edgeGameHadamardSharedRegularizedCarrier G) hreg τ))) :=
      (edgeGameConstraintGraph G).UNSAT_le _
    _ ≤
        (Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2 : ℝ) *
            (power (edgeGameHadamardSharedRegularizedCarrier G) hreg 2).unsatFracOn τ +
          (G.parallelEdgeCount : ℝ) / (Fintype.card E : ℝ) := hfrac
    _ =
        (Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2 : ℝ) *
            (power (edgeGameHadamardSharedRegularizedCarrier G) hreg 2).UNSAT +
          (G.parallelEdgeCount : ℝ) / (Fintype.card E : ℝ) := by
      rw [hτ]

set_option maxHeartbeats 1500000 in
/-- The parallel-edge bound of
`edgeGame_hadamardShared_source_value_le_power_UNSAT_add_parallelEdgeFraction` for a
`D`-biregular game, with the carrier degree `d` replaced by its bound `B = 2 (2 K² (D + 1) + 1)`. -/
theorem edgeGame_hadamardShared_source_value_le_bounded_power_UNSAT_add_parallelEdgeFraction
    {X Y E : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [DecidableEq E] [Nonempty E]
    (G : EdgeGame X Y S S E) {D d : ℕ}
    (hG : G.IsBiregular D)
    (hreg :
      (edgeGameHadamardSharedRegularizedCarrier G).IsRegular d)
    (hq : G.q = FDist.uniform E) :
    1 - G.value ≤
      (Fintype.card (hadamardOccurrenceLocalVarModel S) *
        (2 * (2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 *
          (D + 1) + 1)) ^ 2 : ℝ) *
          (power (edgeGameHadamardSharedRegularizedCarrier G) hreg 2).UNSAT +
        (G.parallelEdgeCount : ℝ) / (Fintype.card E : ℝ) := by
  let K : ℕ := Fintype.card (hadamardOccurrenceLocalVarModel S)
  let B : ℕ := 2 * (2 * K ^ 2 * (D + 1) + 1)
  have hgraphReg : (edgeGameConstraintGraph G).IsRegular D :=
    edgeGameConstraintGraph_isRegular_of_biregular G hG
  have hE : 0 < (edgeGameConstraintGraph G).numEdges := by
    rw [edgeGameConstraintGraph_numEdges]
    exact Fintype.card_pos
  have hreg' :
      (hadamardSharedRegularizedCompleteCompose
        (edgeGameConstraintGraph G)).IsRegular d := by
    simpa [edgeGameHadamardSharedRegularizedCarrier] using hreg
  have hdB : d ≤ B := by
    dsimp [B, K]
    exact hadamardSharedRegularizedCompleteCompose_degree_le_of_source_regular
      (edgeGameConstraintGraph G) hgraphReg hreg' hE
  have hfactorN : K * d ^ 2 ≤ K * B ^ 2 := by
    exact Nat.mul_le_mul_left K (Nat.pow_le_pow_left hdB 2)
  have hfactor : (K * d ^ 2 : ℝ) ≤ (K * B ^ 2 : ℝ) := by
    exact_mod_cast hfactorN
  have hpow0 :
      0 ≤ (power (edgeGameHadamardSharedRegularizedCarrier G) hreg 2).UNSAT :=
    ConstraintGraph.UNSAT_nonneg _
  have hmono :
      (K * d ^ 2 : ℝ) *
          (power (edgeGameHadamardSharedRegularizedCarrier G) hreg 2).UNSAT ≤
        (K * B ^ 2 : ℝ) *
          (power (edgeGameHadamardSharedRegularizedCarrier G) hreg 2).UNSAT :=
    mul_le_mul_of_nonneg_right hfactor hpow0
  have hbase :=
    edgeGame_hadamardShared_source_value_le_power_UNSAT_add_parallelEdgeFraction
      G hreg hq
  calc
    1 - G.value ≤
        (K * d ^ 2 : ℝ) *
            (power (edgeGameHadamardSharedRegularizedCarrier G) hreg 2).UNSAT +
          (G.parallelEdgeCount : ℝ) / (Fintype.card E : ℝ) := hbase
    _ ≤
        (K * B ^ 2 : ℝ) *
            (power (edgeGameHadamardSharedRegularizedCarrier G) hreg 2).UNSAT +
          (G.parallelEdgeCount : ℝ) / (Fintype.card E : ℝ) :=
      add_le_add hmono (le_refl _)
    _ =
        (Fintype.card (hadamardOccurrenceLocalVarModel S) *
          (2 * (2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 *
            (D + 1) + 1)) ^ 2 : ℝ) *
            (power (edgeGameHadamardSharedRegularizedCarrier G) hreg 2).UNSAT +
          (G.parallelEdgeCount : ℝ) / (Fintype.card E : ℝ) := by
      dsimp [B, K]
      norm_num [Nat.cast_mul, Nat.cast_add, Nat.cast_pow]

end
end Games.MRY
