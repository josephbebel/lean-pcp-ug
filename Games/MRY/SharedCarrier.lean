import Games.MRY.HadamardCarrier

/-!
# The shared Hadamard composition carrier

Appendix C of Moshkovitz–Ramnarayan–Yuen (MRY) composes one assignment-tester gadget for every
source-edge occurrence while identifying the endpoint assignment blocks shared by incident edges.
`Games.MRY.HadamardCarrier` develops the occurrence-local version; this file proves the
corresponding support and completion facts for the shared `HadGVar` construction of the paper.

The results are: support and completion facts for the shared carrier, zero-error extraction (a
satisfiable two-step power of the regularized carrier forces a satisfiable source graph), and
soundness bounds `UNSAT(G) ≤ C · UNSAT(power)` for the decoded powered assignment, where the
constant `C` depends on the source degree `D`. The file does not identify the shared completed
carrier with its powered regularization, and it does not prove a value inequality without the
factor `C`.
-/

namespace Games.MRY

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

/-! ## Shared support and the local model -/

/-- The shared carrier keeps exactly the Hadamard variables used by at least one
source-edge occurrence.  The `X` variables are shared because their type is
`HadGVar V S`, while the `L`, `ZT`, and `ZP` variables retain the labelled source
edge in their index. -/
noncomputable def hadamardSharedSupport (G : ConstraintGraph V S) :
    Finset (HadGVar V S) := by
  classical
  exact Finset.univ.filter
    (fun x => ∃ r : Occ G,
      x ∈ supportVertices (hadBalancedGadgetGraph (occAt G r)))

/-- The supported shared vertex type used by the completed composition. -/
abbrev hadamardSharedSupportVertex (G : ConstraintGraph V S) :=
  {x : HadGVar V S // x ∈ hadamardSharedSupport G}

/-- The supported vertices of one source occurrence, viewed in the shared carrier. -/
abbrev hadamardSharedLocalVertex (G : ConstraintGraph V S) (r : Occ G) :=
  {x : hadamardSharedSupportVertex G //
    x.1 ∈ supportVertices (hadBalancedGadgetGraph (occAt G r))}

/-- Restrict a raw shared-variable assignment to the supported carrier. -/
def hadamardSharedRestrictAssignment
    (G : ConstraintGraph V S)
    (σ : Assignment (HadGVar V S) (Fin 8)) :
    Assignment (hadamardSharedSupportVertex G) (Fin 8) :=
  fun x => σ x.1

/-- Extend a supported shared-carrier assignment to unused raw variables. -/
def hadamardSharedExtendAssignment
    (G : ConstraintGraph V S)
    (τ : Assignment (hadamardSharedSupportVertex G) (Fin 8)) :
    Assignment (HadGVar V S) (Fin 8) :=
  fun x => if h : x ∈ hadamardSharedSupport G then τ ⟨x, h⟩ else 0

/-- Map the fixed local model of one balanced Hadamard gadget into the shared
variables of the composition.  The two leading summands are the endpoint `X`
blocks; the remaining summands are indexed by the source edge label. -/
noncomputable def hadamardSharedLocalVarMap
    (e : ConstraintEdge V S) :
    hadamardOccurrenceLocalVarModel S → HadGVar V S
  | Sum.inl (Sum.inl q) => HadGVar.X e.fst q
  | Sum.inl (Sum.inr q) => HadGVar.X e.snd q
  | Sum.inr (Sum.inl f) => HadGVar.L e f
  | Sum.inr (Sum.inr (Sum.inl c)) => HadGVar.ZT e c
  | Sum.inr (Sum.inr (Sum.inr p)) => HadGVar.ZP e p

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- Every raw balanced gadget edge has both endpoints in the fixed local model
image for the shared composition. -/
theorem hadamardSharedGadget_edge_endpoints_mem_localVarImage
    (G : ConstraintGraph V S) (r : Occ G)
    {e : ConstraintEdge (HadGVar V S) (Fin 8)}
    (he : e ∈ (hadBalancedGadgetGraph (occAt G r)).edges) :
    e.fst ∈ (Finset.univ : Finset (hadamardOccurrenceLocalVarModel S)).image
        (hadamardSharedLocalVarMap (occAt G r)) ∧
      e.snd ∈ (Finset.univ : Finset (hadamardOccurrenceLocalVarModel S)).image
        (hadamardSharedLocalVarMap (occAt G r)) := by
  simp only [hadBalancedGadgetGraph, Multiset.mem_add] at he
  rcases he with (he | he) | he
  · rw [hadBalancedTEdges] at he
    have hbase : e ∈ hadTEdges (occAt G r) := mem_of_mem_replicateMultiset he
    rw [hadTEdges, Multiset.mem_map] at hbase
    obtain ⟨⟨c, j⟩, _, rfl⟩ := hbase
    fin_cases j
    · constructor
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inr (Sum.inl c)), Finset.mem_univ _, ?_⟩
        rfl
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inl
              (rep (hadPsiE (occAt G r).rel) (bLoc c 0))),
            Finset.mem_univ _, ?_⟩
        rfl
    · constructor
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inr (Sum.inl c)), Finset.mem_univ _, ?_⟩
        rfl
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inl
              (rep (hadPsiE (occAt G r).rel) (bLoc c 1))),
            Finset.mem_univ _, ?_⟩
        rfl
    · constructor
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inr (Sum.inl c)), Finset.mem_univ _, ?_⟩
        rfl
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inl
              (rep (hadPsiE (occAt G r).rel) (bLoc c 2))),
            Finset.mem_univ _, ?_⟩
        rfl
  · rw [hadBalancedPEdges] at he
    have hbase : e ∈ hadPEdges (occAt G r) := mem_of_mem_replicateMultiset he
    rw [hadPEdges, Multiset.mem_map] at hbase
    obtain ⟨⟨⟨i, f⟩, j⟩, _, rfl⟩ := hbase
    fin_cases j
    · constructor
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inr (Sum.inr (i, f))), Finset.mem_univ _, ?_⟩
        rfl
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inl (rep (hadPsiE (occAt G r).rel) f)),
            Finset.mem_univ _, ?_⟩
        rfl
    · constructor
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inr (Sum.inr (i, f))), Finset.mem_univ _, ?_⟩
        rfl
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inl
              (rep (hadPsiE (occAt G r).rel) (addBasis i f))),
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
    have hw : e = hadWEdge (occAt G r) := Multiset.eq_of_mem_replicate he
    subst hw
    constructor <;>
      refine Finset.mem_image.mpr
        ⟨Sum.inl (Sum.inl (Classical.arbitrary (HadCoord S))),
          Finset.mem_univ _, ?_⟩
    · simp [hadWEdge, hadamardSharedLocalVarMap]
    · simp [hadWEdge, hadamardSharedLocalVarMap]

omit [DecidableEq V] [Nonempty S] in
/-- Every supported raw shared-gadget vertex is in the fixed local model image. -/
theorem hadamardSharedGadget_support_mem_localVarImage
    (G : ConstraintGraph V S) (r : Occ G) {x : HadGVar V S}
    (hx : x ∈ supportVertices (hadBalancedGadgetGraph (occAt G r))) :
    x ∈ (Finset.univ : Finset (hadamardOccurrenceLocalVarModel S)).image
      (hadamardSharedLocalVarMap (occAt G r)) := by
  unfold supportVertices at hx
  obtain ⟨_, ⟨e, he, hxe⟩⟩ := Finset.mem_filter.mp hx
  rcases hxe with hxe | hxe
  · subst x
    exact (hadamardSharedGadget_edge_endpoints_mem_localVarImage G r he).1
  · subst x
    exact (hadamardSharedGadget_edge_endpoints_mem_localVarImage G r he).2

omit [DecidableEq V] [Nonempty S] in
/-- One shared gadget has alphabet-only support size. -/
theorem hadamardSharedGadget_support_card_le_localVarModel_card
    (G : ConstraintGraph V S) (r : Occ G) :
    (supportVertices (hadBalancedGadgetGraph (occAt G r))).card ≤
      Fintype.card (hadamardOccurrenceLocalVarModel S) := by
  calc
    (supportVertices (hadBalancedGadgetGraph (occAt G r))).card ≤
        ((Finset.univ : Finset (hadamardOccurrenceLocalVarModel S)).image
          (hadamardSharedLocalVarMap (occAt G r))).card := by
      apply Finset.card_le_card
      intro x hx
      exact hadamardSharedGadget_support_mem_localVarImage G r hx
    _ ≤ (Finset.univ : Finset (hadamardOccurrenceLocalVarModel S)).card :=
      Finset.card_image_le
    _ = Fintype.card (hadamardOccurrenceLocalVarModel S) := Finset.card_univ

/-! ## Shared completed local blocks -/

/-- The supported local vertices of occurrence `r`, as a subtype of the shared carrier, are in
bijection with the supported vertices of the raw balanced gadget of `r`. -/
noncomputable def hadamardSharedLocalVertexEquiv
    (G : ConstraintGraph V S) (r : Occ G) :
    hadamardSharedLocalVertex G r ≃
      {x : HadGVar V S //
        x ∈ supportVertices (hadBalancedGadgetGraph (occAt G r))} where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x :=
    ⟨⟨x.1, by
        unfold hadamardSharedSupport
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨r, x.2⟩⟩⟩, x.2⟩
  left_inv x := rfl
  right_inv x := rfl

omit [DecidableEq V] [Nonempty S] in
theorem hadamardSharedLocalVertex_card_le_localVarModel_card
    (G : ConstraintGraph V S) (r : Occ G) :
    (Finset.univ : Finset (hadamardSharedLocalVertex G r)).card ≤
      Fintype.card (hadamardOccurrenceLocalVarModel S) := by
  rw [Finset.card_univ]
  calc
    Fintype.card (hadamardSharedLocalVertex G r) =
        Fintype.card {x : HadGVar V S //
          x ∈ supportVertices (hadBalancedGadgetGraph (occAt G r))} :=
      Fintype.card_congr (hadamardSharedLocalVertexEquiv G r)
    _ = (supportVertices (hadBalancedGadgetGraph (occAt G r))).card := by
      simp
    _ ≤ Fintype.card (hadamardOccurrenceLocalVarModel S) :=
      hadamardSharedGadget_support_card_le_localVarModel_card G r

/-- The completed shared local block contains one edge for every ordered pair of
its supported local vertices. -/
noncomputable def hadamardSharedCompletedGadget
    (G : ConstraintGraph V S) (r : Occ G) :
    ConstraintGraph (hadamardSharedSupportVertex G) (Fin 8) where
  edges :=
    ((Finset.univ : Finset (hadamardSharedLocalVertex G r)).product
      (Finset.univ : Finset (hadamardSharedLocalVertex G r))).val.map
      (fun p =>
        { fst := p.1.1, snd := p.2.1,
          rel := completeCarrierRel (hadBalancedGadgetGraph (occAt G r))
            p.1.1.1 p.2.1.1 })

omit [DecidableEq V] [Nonempty S] in
theorem hadamardSharedCompletedGadget_numEdges
    (G : ConstraintGraph V S) (r : Occ G) :
    (hadamardSharedCompletedGadget G r).numEdges =
      (Finset.univ : Finset (hadamardSharedLocalVertex G r)).card ^ 2 := by
  unfold hadamardSharedCompletedGadget ConstraintGraph.numEdges
  rw [Multiset.card_map]
  simp [pow_two]

omit [DecidableEq V] [Nonempty S] in
/-- The completed shared block has a uniform alphabet-only edge bound. -/
theorem hadamardSharedCompletedGadget_numEdges_le_localModel_sq
    (G : ConstraintGraph V S) (r : Occ G) :
    (hadamardSharedCompletedGadget G r).numEdges ≤
      Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 := by
  rw [hadamardSharedCompletedGadget_numEdges]
  exact Nat.pow_le_pow_left
    (hadamardSharedLocalVertex_card_le_localVarModel_card G r) 2

/-! ## Completion semantics -/

omit [DecidableEq V] [Nonempty S] in
theorem hadamardSharedCompletedGadget_satisfies_of_raw
    (G : ConstraintGraph V S) (r : Occ G)
    (σ : Assignment (HadGVar V S) (Fin 8))
    (hsat : (hadBalancedGadgetGraph (occAt G r)).Satisfies σ) :
    (hadamardSharedCompletedGadget G r).Satisfies
      (hadamardSharedRestrictAssignment G σ) := by
  intro c hc
  unfold hadamardSharedCompletedGadget at hc
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hc
  have hrel :
      (σ p.1.1.1, σ p.2.1.1) ∈
        completeCarrierRel (hadBalancedGadgetGraph (occAt G r))
          p.1.1.1 p.2.1.1 := by
    unfold completeCarrierRel
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro e he hfst hsnd
    have heSat := hsat e he
    simpa [SatisfiesEdge, hfst, hsnd] using heSat
  simpa [SatisfiesEdge, hadamardSharedRestrictAssignment] using hrel

omit [DecidableEq V] [Nonempty S] in
theorem hadamardSharedRaw_satisfies_of_completed
    (G : ConstraintGraph V S) (r : Occ G)
    (τ : Assignment (hadamardSharedSupportVertex G) (Fin 8))
    (hsat : (hadamardSharedCompletedGadget G r).Satisfies τ) :
    (hadBalancedGadgetGraph (occAt G r)).Satisfies
      (hadamardSharedExtendAssignment G τ) := by
  intro e he
  have hfst := mem_supportVertices_fst (hadBalancedGadgetGraph (occAt G r)) e he
  have hsnd := mem_supportVertices_snd (hadBalancedGadgetGraph (occAt G r)) e he
  have hglobalfst : e.fst ∈ hadamardSharedSupport G := by
    unfold hadamardSharedSupport
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, ⟨r, hfst⟩⟩
  have hglobalsnd : e.snd ∈ hadamardSharedSupport G := by
    unfold hadamardSharedSupport
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, ⟨r, hsnd⟩⟩
  let xf : hadamardSharedLocalVertex G r :=
    ⟨⟨e.fst, hglobalfst⟩, hfst⟩
  let xs : hadamardSharedLocalVertex G r :=
    ⟨⟨e.snd, hglobalsnd⟩, hsnd⟩
  have hecomp :
      ({ fst := xf.1, snd := xs.1,
          rel := completeCarrierRel (hadBalancedGadgetGraph (occAt G r))
            e.fst e.snd } :
        ConstraintEdge (hadamardSharedSupportVertex G) (Fin 8)) ∈
      (hadamardSharedCompletedGadget G r).edges := by
    unfold hadamardSharedCompletedGadget
    exact Multiset.mem_map.mpr
      ⟨(xf, xs),
        Finset.mem_val.mpr
          (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩),
        rfl⟩
  have hpair :
      (τ xf.1, τ xs.1) ∈
        completeCarrierRel (hadBalancedGadgetGraph (occAt G r)) e.fst e.snd := by
    simpa [SatisfiesEdge] using hsat _ hecomp
  have hpairFiltered := Finset.mem_filter.mp hpair
  simpa [SatisfiesEdge, hadamardSharedExtendAssignment, hglobalfst,
    hglobalsnd, xf, xs] using hpairFiltered.2 e he rfl rfl

omit [DecidableEq V] [Nonempty S] in
theorem hadamardSharedCompletedGadget_satisfiable_iff
    (G : ConstraintGraph V S) (r : Occ G) :
    (hadBalancedGadgetGraph (occAt G r)).Satisfiable ↔
      (hadamardSharedCompletedGadget G r).Satisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨hadamardSharedRestrictAssignment G σ,
      hadamardSharedCompletedGadget_satisfies_of_raw G r σ hσ⟩
  · rintro ⟨τ, hτ⟩
    exact ⟨hadamardSharedExtendAssignment G τ,
      hadamardSharedRaw_satisfies_of_completed G r τ hτ⟩

omit [Fintype V] [DecidableEq V] in
theorem hadamardSharedGadget_satisfies_implies_decoded_edge_satisfies
    (G : ConstraintGraph V S) (r : Occ G)
    (σ : Assignment (HadGVar V S) (Fin 8))
    (hsat : (hadBalancedGadgetGraph (occAt G r)).Satisfies σ) :
    SatisfiesEdge (hadDecodeVal σ) (occAt G r) := by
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
  have hbound := hadBalancedGadget_reject_lb hsound σ (occAt G r) hfail
  have hzero : (hadBalancedGadgetGraph (occAt G r)).unsatCount σ = 0 :=
    (satisfies_iff_unsatCount_eq_zero _ σ).mp hsat
  rw [hzero] at hbound
  have hpos : 0 <
      hadBalancedBeta c * (hadBalancedGadgetEdgesCount S : ℝ) :=
    mul_pos (hadBalancedBeta_pos hc)
      (by exact_mod_cast hadBalancedGadgetEdgesCount_pos (S := S))
  exact (not_lt_of_ge hbound) (by simpa using hpos)

/-! ## The shared composition union -/

/-- The composed graph of Dinur's Definition 5.1 for the shared carrier: the multiset union of the
completed tester blocks over all source-edge occurrences. The common vertex set is
`hadamardSharedSupportVertex G`, so this union identifies shared `X` variables across all
occurrences. -/
noncomputable def hadamardSharedCompletedCompose
    (G : ConstraintGraph V S) :
    ConstraintGraph (hadamardSharedSupportVertex G) (Fin 8) where
  edges :=
    (Finset.univ : Finset (Occ G)).val.bind
      (fun r => (hadamardSharedCompletedGadget G r).edges)

omit [DecidableEq V] [Nonempty S] in
theorem hadamardSharedCompletedCompose_numEdges
    (G : ConstraintGraph V S) :
    (hadamardSharedCompletedCompose G).numEdges =
      ((Finset.univ : Finset (Occ G)).val.map
        (fun r => (Finset.univ : Finset (hadamardSharedLocalVertex G r)).card ^ 2)).sum := by
  unfold hadamardSharedCompletedCompose ConstraintGraph.numEdges
  rw [Multiset.card_bind]
  have hmap :
      (Finset.univ : Finset (Occ G)).val.map
          (Multiset.card ∘ fun r => (hadamardSharedCompletedGadget G r).edges) =
        (Finset.univ : Finset (Occ G)).val.map
          (fun r => (Finset.univ : Finset (hadamardSharedLocalVertex G r)).card ^ 2) := by
    apply Multiset.map_congr rfl
    intro r _
    exact hadamardSharedCompletedGadget_numEdges G r
  rw [hmap]

omit [DecidableEq V] [Nonempty S] in
theorem hadamardSharedCompletedCompose_numEdges_le_localModel_sq_mul_numEdges
    (G : ConstraintGraph V S) :
    (hadamardSharedCompletedCompose G).numEdges ≤
      Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * G.numEdges := by
  rw [hadamardSharedCompletedCompose_numEdges]
  let K : ℕ := Fintype.card (hadamardOccurrenceLocalVarModel S)
  have hsum :
      ((Finset.univ : Finset (Occ G)).val.map
          (fun r => (Finset.univ : Finset (hadamardSharedLocalVertex G r)).card ^ 2)).sum ≤
        ((Finset.univ : Finset (Occ G)).val.map (fun _r => K ^ 2)).sum := by
    exact Multiset.sum_map_le_sum_map _ _ (fun r _ => by
      dsimp [K]
      exact Nat.pow_le_pow_left
        (hadamardSharedLocalVertex_card_le_localVarModel_card G r) 2)
  calc
    ((Finset.univ : Finset (Occ G)).val.map
        (fun r => (Finset.univ : Finset (hadamardSharedLocalVertex G r)).card ^ 2)).sum ≤
        ((Finset.univ : Finset (Occ G)).val.map (fun _r => K ^ 2)).sum := hsum
    _ = K ^ 2 * G.numEdges := by
      rw [← card_occ_had G]
      simp [K, Nat.mul_comm]

omit [DecidableEq V] [Nonempty S] in
theorem hadamardSharedCompletedCompose_degreeOn_le
    (G : ConstraintGraph V S)
    (u : hadamardSharedSupportVertex G) :
    (hadamardSharedCompletedCompose G).degreeOn u ≤
      2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 *
        Fintype.card {r : Occ G //
          u.1 ∈ supportVertices (hadBalancedGadgetGraph (occAt G r))} := by
  classical
  let K : ℕ := Fintype.card (hadamardOccurrenceLocalVarModel S)
  let P : Occ G → Prop :=
    fun r => u.1 ∈ supportVertices (hadBalancedGadgetGraph (occAt G r))
  have hfilter_fst (r : Occ G) :
      ((hadamardSharedCompletedGadget G r).edges.filter
        (fun e => e.fst = u)).card ≤
        if P r then K ^ 2 else 0 := by
    by_cases hr : P r
    · rw [ite_eq_left hr]
      calc
        ((hadamardSharedCompletedGadget G r).edges.filter
            (fun e => e.fst = u)).card ≤
            (hadamardSharedCompletedGadget G r).numEdges := by
              exact Multiset.card_le_card (Multiset.filter_le _ _)
        _ = (Finset.univ : Finset (hadamardSharedLocalVertex G r)).card ^ 2 :=
          hadamardSharedCompletedGadget_numEdges G r
        _ ≤ K ^ 2 := by
          apply Nat.pow_le_pow_left
          exact hadamardSharedLocalVertex_card_le_localVarModel_card G r
    · rw [ite_eq_right hr]
      have hnil :
          (hadamardSharedCompletedGadget G r).edges.filter
              (fun e => e.fst = u) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro e he
        obtain ⟨p, _hp, rfl⟩ := Multiset.mem_map.mp he
        intro hfst
        have hfst' :
            (p.1.1 : hadamardSharedSupportVertex G) = u.1 :=
          congrArg Subtype.val hfst
        exact hr (by simpa [P, hfst'] using p.1.2)
      rw [hnil]
      simp
  have hfilter_snd (r : Occ G) :
      ((hadamardSharedCompletedGadget G r).edges.filter
        (fun e => e.snd = u)).card ≤
        if P r then K ^ 2 else 0 := by
    by_cases hr : P r
    · rw [ite_eq_left hr]
      calc
        ((hadamardSharedCompletedGadget G r).edges.filter
            (fun e => e.snd = u)).card ≤
            (hadamardSharedCompletedGadget G r).numEdges := by
              exact Multiset.card_le_card (Multiset.filter_le _ _)
        _ = (Finset.univ : Finset (hadamardSharedLocalVertex G r)).card ^ 2 :=
          hadamardSharedCompletedGadget_numEdges G r
        _ ≤ K ^ 2 := by
          apply Nat.pow_le_pow_left
          exact hadamardSharedLocalVertex_card_le_localVarModel_card G r
    · rw [ite_eq_right hr]
      have hnil :
          (hadamardSharedCompletedGadget G r).edges.filter
              (fun e => e.snd = u) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro e he
        obtain ⟨p, _hp, rfl⟩ := Multiset.mem_map.mp he
        intro hsnd
        have hsnd' :
            (p.2.1 : hadamardSharedSupportVertex G) = u.1 :=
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
  unfold hadamardSharedCompletedCompose ConstraintGraph.degreeOn
  rw [Multiset.filter_bind, Multiset.card_bind]
  rw [Multiset.filter_bind, Multiset.card_bind]
  change (∑ r : Occ G,
      ((hadamardSharedCompletedGadget G r).edges.filter
        (fun e => e.fst = u)).card) +
      ∑ r : Occ G,
        ((hadamardSharedCompletedGadget G r).edges.filter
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
          u.1 ∈ supportVertices (hadBalancedGadgetGraph (occAt G r))} := by
      rfl

omit [DecidableEq V] [Nonempty S] in
/-- A supported shared Hadamard coordinate can occur only in source-edge
incidences at its source vertex. -/
theorem hadamardSharedSupport_x_mem_endpoint
    (G : ConstraintGraph V S) (r : Occ G) (w : V) (q : HadCoord S)
    (hx : HadGVar.X w q ∈
      supportVertices (hadBalancedGadgetGraph (occAt G r))) :
    (occAt G r).fst = w ∨ (occAt G r).snd = w := by
  have himage := hadamardSharedGadget_support_mem_localVarImage G r hx
  obtain ⟨m, hm, hxm⟩ := Finset.mem_image.mp himage
  cases m with
  | inl m =>
      cases m with
      | inl q' =>
          simp [hadamardSharedLocalVarMap] at hxm
          exact Or.inl hxm.1
      | inr q' =>
          simp [hadamardSharedLocalVarMap] at hxm
          exact Or.inr hxm.1
  | inr m =>
      cases m with
      | inl f => simp [hadamardSharedLocalVarMap] at hxm
      | inr m =>
          cases m with
          | inl c => simp [hadamardSharedLocalVarMap] at hxm
          | inr p => simp [hadamardSharedLocalVarMap] at hxm

omit [DecidableEq V] [Nonempty S] in
/-- A shared edge-labelled Hadamard variable can be supported only by the
source-edge occurrence carrying that label. -/
theorem hadamardSharedSupport_local_mem_same_edge
    (G : ConstraintGraph V S) {r : Occ G} {e : ConstraintEdge V S}
    {x : HadGVar V S}
    (hx : x ∈ supportVertices (hadBalancedGadgetGraph (occAt G r)))
    (hshape :
      (∃ f, x = HadGVar.L e f) ∨
        (∃ c, x = HadGVar.ZT e c) ∨
        (∃ p, x = HadGVar.ZP e p)) :
    occAt G r = e := by
  obtain ⟨m, hm, hxm⟩ :=
    Finset.mem_image.mp (hadamardSharedGadget_support_mem_localVarImage G r hx)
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

omit [Nonempty S] in
theorem hadamardSharedCompletedCompose_mryMaxDegree_le
    (G : ConstraintGraph V S) {D : ℕ} (hreg : G.IsRegular D) :
    mryMaxDegree (hadamardSharedCompletedCompose G) ≤
      2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) := by
  classical
  have hX (w : V) (q : HadCoord S) :
      Fintype.card {r : Occ G // HadGVar.X w q ∈
          supportVertices (hadBalancedGadgetGraph (occAt G r))} ≤ G.degreeOn w := by
    rw [Fintype.card_subtype]
    calc
      (Finset.univ.filter (fun r : Occ G =>
          HadGVar.X w q ∈ supportVertices (hadBalancedGadgetGraph (occAt G r)))).card ≤
          Fintype.card {r : Occ G //
            (occAt G r).fst = w ∨ (occAt G r).snd = w} := by
        rw [Fintype.card_subtype]
        apply Finset.card_le_card
        intro r hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hadamardSharedSupport_x_mem_endpoint G r w q
            (Finset.mem_filter.mp hr).2⟩
      _ ≤ G.degreeOn w := occurrenceSupport_occurrence_endpoint_count_le G w
  have hLocal {e : ConstraintEdge V S} {x : HadGVar V S}
      (hshape :
        (∃ f, x = HadGVar.L e f) ∨
          (∃ c, x = HadGVar.ZT e c) ∨
          (∃ p, x = HadGVar.ZP e p)) :
      Fintype.card {r' : Occ G // x ∈
          supportVertices (hadBalancedGadgetGraph (occAt G r'))} ≤
        G.degreeOn e.fst := by
    rw [Fintype.card_subtype]
    calc
      (Finset.univ.filter (fun r' : Occ G =>
          x ∈ supportVertices (hadBalancedGadgetGraph (occAt G r')))).card ≤
          (Finset.univ.filter (fun r' : Occ G =>
            (occAt G r').fst = e.fst ∨ (occAt G r').snd = e.fst)).card := by
        apply Finset.card_le_card
        intro r' hr'
        have hx := Finset.mem_filter.mp hr'
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have heq := hadamardSharedSupport_local_mem_same_edge G hx.2 hshape
        exact Or.inl (congrArg (fun z : ConstraintEdge V S => z.fst) heq)
      _ = Fintype.card {r' : Occ G //
          (occAt G r').fst = e.fst ∨ (occAt G r').snd = e.fst} := by
        rw [← Fintype.card_subtype]
      _ ≤ G.degreeOn e.fst := occurrenceSupport_occurrence_endpoint_count_le G e.fst
  unfold mryMaxDegree
  apply Finset.sup_le
  intro u hu
  have hdeg := hadamardSharedCompletedCompose_degreeOn_le G u
  rcases u with ⟨x, hx⟩
  cases x with
  | X w q =>
      calc
        (hadamardSharedCompletedCompose G).degreeOn
            ⟨HadGVar.X w q, hx⟩ ≤
            2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 *
              Fintype.card {r : Occ G // HadGVar.X w q ∈
                supportVertices (hadBalancedGadgetGraph (occAt G r))} := hdeg
        _ ≤ 2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 *
              G.degreeOn w := by
          exact Nat.mul_le_mul_left _ (hX w q)
        _ = 2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * D := by
          rw [hreg w]
        _ ≤ 2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) := by
          exact Nat.mul_le_mul_left _ (Nat.le_add_right D 1)
  | L e f =>
      calc
        (hadamardSharedCompletedCompose G).degreeOn
            ⟨HadGVar.L e f, hx⟩ ≤
            2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 *
              Fintype.card {r' : Occ G // HadGVar.L e f ∈
                supportVertices (hadBalancedGadgetGraph (occAt G r'))} := hdeg
        _ ≤ 2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 *
              G.degreeOn e.fst := by
          exact Nat.mul_le_mul_left _
            (hLocal (e := e) (x := HadGVar.L e f) (Or.inl ⟨f, rfl⟩))
        _ = 2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * D := by
          rw [hreg e.fst]
        _ ≤ 2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) := by
          exact Nat.mul_le_mul_left _ (Nat.le_add_right D 1)
  | ZT e c =>
      calc
        (hadamardSharedCompletedCompose G).degreeOn
            ⟨HadGVar.ZT e c, hx⟩ ≤
            2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 *
              Fintype.card {r' : Occ G // HadGVar.ZT e c ∈
                supportVertices (hadBalancedGadgetGraph (occAt G r'))} := hdeg
        _ ≤ 2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 *
              G.degreeOn e.fst := by
          exact Nat.mul_le_mul_left _
            (hLocal (e := e) (x := HadGVar.ZT e c)
              (Or.inr (Or.inl ⟨c, rfl⟩)))
        _ = 2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * D := by
          rw [hreg e.fst]
        _ ≤ 2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) := by
          exact Nat.mul_le_mul_left _ (Nat.le_add_right D 1)
  | ZP e p =>
      calc
        (hadamardSharedCompletedCompose G).degreeOn
            ⟨HadGVar.ZP e p, hx⟩ ≤
            2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 *
              Fintype.card {r' : Occ G // HadGVar.ZP e p ∈
                supportVertices (hadBalancedGadgetGraph (occAt G r'))} := hdeg
        _ ≤ 2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 *
              G.degreeOn e.fst := by
          exact Nat.mul_le_mul_left _
            (hLocal (e := e) (x := HadGVar.ZP e p)
              (Or.inr (Or.inr ⟨p, rfl⟩)))
        _ = 2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * D := by
          rw [hreg e.fst]
        _ ≤ 2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) := by
          exact Nat.mul_le_mul_left _ (Nat.le_add_right D 1)

/-! ## Regularization for Step 3 of Appendix C (graph powering) -/

/-- The regularized shared carrier used for the two-step graph power. -/
abbrev hadamardSharedRegularizedCompleteCompose
    (G : ConstraintGraph V S) :
    ConstraintGraph (hadamardSharedSupportVertex G) (Fin 8) :=
  mryRegularize (hadamardSharedCompletedCompose G)

omit [DecidableEq V] [Nonempty S] in
theorem hadamardSharedRegularizedCompleteCompose_isRegular
    (G : ConstraintGraph V S) :
    (hadamardSharedRegularizedCompleteCompose G).IsRegular
      (2 * (mryMaxDegree (hadamardSharedCompletedCompose G) + 1)) :=
  mryRegularize_isRegular (hadamardSharedCompletedCompose G)

omit [DecidableEq V] [Nonempty S] in
theorem hadamardSharedRegularizedCompleteCompose_hasSelfLoops
    (G : ConstraintGraph V S) :
    (hadamardSharedRegularizedCompleteCompose G).HasSelfLoops :=
  mryRegularize_hasSelfLoops (hadamardSharedCompletedCompose G)

omit [DecidableEq V] [Nonempty S] in
theorem hadamardSharedRegularizedCompleteCompose_original_mem
    (G : ConstraintGraph V S)
    {e : ConstraintEdge (hadamardSharedSupportVertex G) (Fin 8)}
    (he : e ∈ (hadamardSharedCompletedCompose G).edges) :
    e ∈ (hadamardSharedRegularizedCompleteCompose G).edges :=
  mryRegularize_original_mem (hadamardSharedCompletedCompose G) he

omit [DecidableEq V] [Nonempty S] in
theorem hadamardSharedRegularizedCompleteCompose_satisfiable_iff
    (G : ConstraintGraph V S) :
    (hadamardSharedCompletedCompose G).Satisfiable ↔
      (hadamardSharedRegularizedCompleteCompose G).Satisfiable :=
  mryRegularize_satisfiable_iff (hadamardSharedCompletedCompose G)

omit [DecidableEq V] [Nonempty S] in
theorem hadamardSharedRegularizedCompleteCompose_numEdges
    (G : ConstraintGraph V S) :
    (hadamardSharedRegularizedCompleteCompose G).numEdges =
      2 * (hadamardSharedCompletedCompose G).numEdges +
        ∑ v : hadamardSharedSupportVertex G,
          (mryMaxDegree (hadamardSharedCompletedCompose G) -
            (hadamardSharedCompletedCompose G).degreeOn v + 1) :=
  mryRegularize_numEdges (hadamardSharedCompletedCompose G)

omit [DecidableEq V] [Nonempty S] in
/-- Every ordered pair of shared local vertices occurs in the completed block. -/
theorem hadamardSharedCompletedGadget_has_all_local_edges
    (G : ConstraintGraph V S) (r : Occ G)
    (x y : hadamardSharedLocalVertex G r) :
    ∃ e ∈ (hadamardSharedCompletedGadget G r).edges,
      e.fst = x.1 ∧ e.snd = y.1 := by
  let e : ConstraintEdge (hadamardSharedSupportVertex G) (Fin 8) :=
    { fst := x.1, snd := y.1,
      rel := completeCarrierRel (hadBalancedGadgetGraph (occAt G r))
        x.1.1 y.1.1 }
  refine ⟨e, ?_, rfl, rfl⟩
  unfold hadamardSharedCompletedGadget
  exact Multiset.mem_map.mpr
    ⟨(x, y),
      Finset.mem_val.mpr
        (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩),
      rfl⟩

omit [DecidableEq V] [Nonempty S] in
theorem hadamardSharedRegularizedCompleteCompose_gadget_endpoints_in_ball
    (G : ConstraintGraph V S) (r : Occ G) {d : ℕ}
    (hreg : (hadamardSharedRegularizedCompleteCompose G).IsRegular d)
    (x : hadamardSharedLocalVertex G r)
    {f : ConstraintEdge (hadamardSharedSupportVertex G) (Fin 8)}
    (hf : f ∈ (hadamardSharedCompletedGadget G r).edges) :
    f.fst ∈ ballFinset (hadamardSharedRegularizedCompleteCompose G) hreg 2 x.1 ∧
      f.snd ∈ ballFinset (hadamardSharedRegularizedCompleteCompose G) hreg 2 x.1 := by
  have hsub : ∀ g, g ∈ (hadamardSharedCompletedGadget G r).edges →
      g ∈ (hadamardSharedRegularizedCompleteCompose G).edges := by
    intro g hg
    apply hadamardSharedRegularizedCompleteCompose_original_mem G
    unfold hadamardSharedCompletedCompose
    rw [Multiset.mem_bind]
    exact ⟨r, by simp, hg⟩
  unfold hadamardSharedCompletedGadget at hf
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hf
  constructor
  · obtain ⟨g, hg, hgfst, hgsnd⟩ :=
      hadamardSharedCompletedGadget_has_all_local_edges G r x p.1
    exact mem_ballFinset_of_ordered_edge
      (hadamardSharedRegularizedCompleteCompose G) hreg
      ⟨g, hsub g hg, hgfst, hgsnd⟩
  · obtain ⟨g, hg, hgfst, hgsnd⟩ :=
      hadamardSharedCompletedGadget_has_all_local_edges G r x p.2
    exact mem_ballFinset_of_ordered_edge
      (hadamardSharedRegularizedCompleteCompose G) hreg
      ⟨g, hsub g hg, hgfst, hgsnd⟩

omit [DecidableEq V] in
set_option maxHeartbeats 1500000 in
/-- **Zero-error extraction.**  If the two-step power of the regularized
shared completed carrier is satisfiable, then the original source constraint
graph is satisfiable.  This is the valid-cloud argument of Appendix C, Step 3, for the
paper's carrier with shared endpoint variables. -/
theorem hadamardSharedRegularizedCompleteCompose_power_satisfiable_implies_source_satisfiable
    (G : ConstraintGraph V S) {d : ℕ}
    (hreg : (hadamardSharedRegularizedCompleteCompose G).IsRegular d)
    (hpower :
      (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).Satisfiable) :
    G.Satisfiable := by
  let R := hadamardSharedRegularizedCompleteCompose G
  have hcover : ∀ u x : hadamardSharedSupportVertex G,
      x ∈ ballFinset R hreg 2 u →
        ∃ choices : Fin 2 → Fin d,
          walkEnd R hreg 2 u choices = x ∧
          ({fst := u, snd := x, rel := poweredRel R hreg 2 u x} :
            ConstraintEdge (hadamardSharedSupportVertex G)
              (BallAlphabet (S := Fin 8) d 2)) ∈ powerEdges R hreg 2 := by
    intro u x hx
    exact exists_power_edge_from_to_of_ball_of_has_self_loops R hreg
      (hadamardSharedRegularizedCompleteCompose_hasSelfLoops G) u x hx
  obtain ⟨τ, hτ⟩ := hpower
  obtain ⟨σ, hdecode⟩ :=
    exists_global_decode_of_power_satisfies_of_ball_coverage R hreg hcover τ hτ
  have hRsat : R.Satisfies σ :=
    satisfies_of_power_satisfies_of_global_decode_of_has_self_loops R hreg
      (hadamardSharedRegularizedCompleteCompose_hasSelfLoops G)
      τ σ hdecode hτ
  let σraw : Assignment (HadGVar V S) (Fin 8) :=
    hadamardSharedExtendAssignment G σ
  have hsource : ∀ r : Occ G,
      SatisfiesEdge (hadDecodeVal σraw) (occAt G r) := by
    intro r
    have hcomp :
        (hadamardSharedCompletedGadget G r).Satisfies σ := by
      intro e he
      have heC : e ∈ (hadamardSharedCompletedCompose G).edges := by
        unfold hadamardSharedCompletedCompose
        rw [Multiset.mem_bind]
        exact ⟨r, by simp, he⟩
      have heR : e ∈ R.edges := by
        simpa [R] using hadamardSharedRegularizedCompleteCompose_original_mem G heC
      exact hRsat e heR
    have hraw :
        (hadBalancedGadgetGraph (occAt G r)).Satisfies σraw :=
      hadamardSharedRaw_satisfies_of_completed G r σ hcomp
    exact hadamardSharedGadget_satisfies_implies_decoded_edge_satisfies
      G r σraw hraw
  refine ⟨hadDecodeVal σraw, ?_⟩
  intro e he
  have hmem : e ∈ occList G := by
    unfold occList
    exact Multiset.mem_toList.mpr he
  obtain ⟨r, hr⟩ := List.mem_iff_get.mp hmem
  have hsource_r := hsource r
  have hoc : occAt G r = e := hr
  rw [hoc] at hsource_r
  exact hsource_r

omit [DecidableEq V] [Nonempty S] in
/-- **Valid cloud implies a valid completed block.**  A center-valid powered label
supplies one witness assignment, and the radius-two transport puts every edge of
the completed local gadget inside the center's checked ball. -/
theorem hadamardSharedCenterValid_yields_completedGadget_satisfies
    (G : ConstraintGraph V S) (r : Occ G) {d : ℕ}
    (hreg :
      (hadamardSharedRegularizedCompleteCompose G).IsRegular d)
    (τ : Assignment (hadamardSharedSupportVertex G)
      (BallAlphabet (S := Fin 8) d 2))
    (x : hadamardSharedLocalVertex G r)
    (hvalid :
      poweredCenterValid (hadamardSharedRegularizedCompleteCompose G)
        hreg τ x.1) :
    ∃ ω : Assignment (hadamardSharedSupportVertex G) (Fin 8),
      (∀ i, τ x.1 i = ω (seat
        (hadamardSharedRegularizedCompleteCompose G) hreg 2 x.1 i)) ∧
      (hadamardSharedCompletedGadget G r).Satisfies ω := by
  obtain ⟨ω, hpin, hlocal⟩ := hvalid
  have hcomp :
      (hadamardSharedCompletedGadget G r).Satisfies ω := by
    intro e he
    have heR :
        e ∈ (hadamardSharedRegularizedCompleteCompose G).edges := by
      apply hadamardSharedRegularizedCompleteCompose_original_mem G
      unfold hadamardSharedCompletedCompose
      rw [Multiset.mem_bind]
      exact ⟨r, by simp, he⟩
    have hmem :
        e ∈ occList (hadamardSharedRegularizedCompleteCompose G) := by
      unfold occList
      exact Multiset.mem_toList.mpr heR
    obtain ⟨q, hq⟩ := List.mem_iff_get.mp hmem
    have hoc :
        occAt (hadamardSharedRegularizedCompleteCompose G) q = e := hq
    have hball :=
      hadamardSharedRegularizedCompleteCompose_gadget_endpoints_in_ball
        G r hreg x he
    have hfst :
        (occAt (hadamardSharedRegularizedCompleteCompose G) q).fst ∈
          ballFinset (hadamardSharedRegularizedCompleteCompose G)
            hreg 2 x.1 := by
      rw [hoc]
      exact hball.1
    have hsnd :
        (occAt (hadamardSharedRegularizedCompleteCompose G) q).snd ∈
          ballFinset (hadamardSharedRegularizedCompleteCompose G)
            hreg 2 x.1 := by
      rw [hoc]
      exact hball.2
    have hsat := hlocal q
      (Finset.mem_union_left _ hfst) (Finset.mem_union_left _ hsnd)
    simpa [hoc] using hsat
  exact ⟨ω, hpin, hcomp⟩

omit [DecidableEq V] in
theorem hadamardSharedCenterValid_yields_local_source_witness
    (G : ConstraintGraph V S) (r : Occ G) {d : ℕ}
    (hreg :
      (hadamardSharedRegularizedCompleteCompose G).IsRegular d)
    (τ : Assignment (hadamardSharedSupportVertex G)
      (BallAlphabet (S := Fin 8) d 2))
    (x : hadamardSharedLocalVertex G r)
    (hvalid :
      poweredCenterValid (hadamardSharedRegularizedCompleteCompose G)
        hreg τ x.1) :
    ∃ σ : Assignment (HadGVar V S) (Fin 8),
      (hadBalancedGadgetGraph (occAt G r)).Satisfies σ ∧
        SatisfiesEdge (hadDecodeVal σ) (occAt G r) := by
  obtain ⟨ω, _hpin, hcomp⟩ :=
    hadamardSharedCenterValid_yields_completedGadget_satisfies
      G r hreg τ x hvalid
  have hraw :
      (hadBalancedGadgetGraph (occAt G r)).Satisfies
        (hadamardSharedExtendAssignment G ω) :=
    hadamardSharedRaw_satisfies_of_completed G r ω hcomp
  refine ⟨hadamardSharedExtendAssignment G ω, hraw, ?_⟩
  exact hadamardSharedGadget_satisfies_implies_decoded_edge_satisfies G r
    (hadamardSharedExtendAssignment G ω) hraw

omit [DecidableEq V] in
theorem hadamardSharedAcceptedCenter_yields_source_edge_satisfies
    (G : ConstraintGraph V S) (r : Occ G) {d : ℕ}
    (hreg :
      (hadamardSharedRegularizedCompleteCompose G).IsRegular d)
    (τ : Assignment (hadamardSharedSupportVertex G)
      (BallAlphabet (S := Fin 8) d 2))
    (x : hadamardSharedLocalVertex G r)
    (haccept : ∀ y : hadamardSharedLocalVertex G r,
      (τ x.1, τ y.1) ∈
        poweredRel (hadamardSharedRegularizedCompleteCompose G)
          hreg 2 x.1 y.1) :
    SatisfiesEdge
      (hadDecodeVal
        (hadamardSharedExtendAssignment G
          (poweredReadAssignment
            (hadamardSharedRegularizedCompleteCompose G) hreg τ)))
      (occAt G r) := by
  let R := hadamardSharedRegularizedCompleteCompose G
  let σ : Assignment (hadamardSharedSupportVertex G) (Fin 8) :=
    poweredReadAssignment R hreg τ
  have hcomp :
      (hadamardSharedCompletedGadget G r).Satisfies σ := by
    intro e he
    have heball :=
      hadamardSharedRegularizedCompleteCompose_gadget_endpoints_in_ball
        G r hreg x he
    unfold hadamardSharedCompletedGadget at he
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
    let eR : ConstraintEdge (hadamardSharedSupportVertex G) (Fin 8) :=
      { fst := p.1.1, snd := p.2.1,
        rel := completeCarrierRel (hadBalancedGadgetGraph (occAt G r))
          p.1.1.1 p.2.1.1 }
    have heC : eR ∈
        (hadamardSharedCompletedGadget G r).edges := by
      unfold hadamardSharedCompletedGadget
      exact Multiset.mem_map.mpr ⟨p, hp, rfl⟩
    have heR : eR ∈
        (hadamardSharedRegularizedCompleteCompose G).edges := by
      apply hadamardSharedRegularizedCompleteCompose_original_mem G
      unfold hadamardSharedCompletedCompose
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
      (hadBalancedGadgetGraph (occAt G r)).Satisfies
        (hadamardSharedExtendAssignment G σ) :=
    hadamardSharedRaw_satisfies_of_completed G r σ hcomp
  exact hadamardSharedGadget_satisfies_implies_decoded_edge_satisfies G r
    (hadamardSharedExtendAssignment G σ) hraw

omit [DecidableEq V] in
set_option maxHeartbeats 800000 in
theorem hadamardShared_exists_rejected_power_edge_of_unsatisfied_source_occurrence
    (G : ConstraintGraph V S) (r : Occ G) {d : ℕ}
    (hreg :
      (hadamardSharedRegularizedCompleteCompose G).IsRegular d)
    (τ : Assignment (hadamardSharedSupportVertex G)
      (BallAlphabet (S := Fin 8) d 2))
    (x : hadamardSharedLocalVertex G r)
    (hfail :
      ¬ SatisfiesEdge
        (hadDecodeVal
          (hadamardSharedExtendAssignment G
            (poweredReadAssignment
              (hadamardSharedRegularizedCompleteCompose G) hreg τ)))
        (occAt G r)) :
    ∃ y : hadamardSharedLocalVertex G r, ∃ choices : Fin 2 → Fin d,
      (τ x.1, τ y.1) ∉
        poweredRel (hadamardSharedRegularizedCompleteCompose G) hreg 2
          x.1 y.1 ∧
      walkEnd (hadamardSharedRegularizedCompleteCompose G) hreg 2
          x.1 choices = y.1 ∧
      ({fst := x.1, snd := y.1,
          rel := poweredRel (hadamardSharedRegularizedCompleteCompose G)
            hreg 2 x.1 y.1} :
        ConstraintEdge (hadamardSharedSupportVertex G)
          (BallAlphabet (S := Fin 8) d 2)) ∈
        powerEdges (hadamardSharedRegularizedCompleteCompose G) hreg 2 := by
  let R := hadamardSharedRegularizedCompleteCompose G
  have hnotall : ¬ ∀ y : hadamardSharedLocalVertex G r,
      (τ x.1, τ y.1) ∈ poweredRel R hreg 2 x.1 y.1 := by
    intro hall
    exact hfail (hadamardSharedAcceptedCenter_yields_source_edge_satisfies
      G r hreg τ x (by simpa [R] using hall))
  obtain ⟨y, hy⟩ := not_forall.mp hnotall
  have hyball : y.1 ∈ ballFinset R hreg 2 x.1 := by
    obtain ⟨e, he, _hfst, hsnd⟩ :=
      hadamardSharedCompletedGadget_has_all_local_edges G r x y
    have hball :=
      hadamardSharedRegularizedCompleteCompose_gadget_endpoints_in_ball
        G r hreg x he
    rw [hsnd] at hball
    exact hball.2
  obtain ⟨choices, hwalk, hepow⟩ :=
    exists_power_edge_from_to_of_ball_of_has_self_loops
      R hreg (hadamardSharedRegularizedCompleteCompose_hasSelfLoops G)
      x.1 y.1 hyball
  refine ⟨y, choices, ?_, hwalk, ?_⟩
  · simpa [R] using hy
  · simpa [R] using hepow

omit [Nonempty S] in
theorem hadamardShared_occAt_fiber_card_le_degreeOn
    (G : ConstraintGraph V S) (e : ConstraintEdge V S) :
    Fintype.card {r : Occ G // occAt G r = e} ≤ G.degreeOn e.fst := by
  let j : {r : Occ G // occAt G r = e} →
      {r : Occ G //
        (occAt G r).fst = e.fst ∨ (occAt G r).snd = e.fst} :=
    fun r => ⟨r.1, Or.inl (by rw [r.2])⟩
  have hj : Function.Injective j := by
    intro a b hab
    apply Subtype.ext
    exact congrArg
      (fun q : {r : Occ G //
        (occAt G r).fst = e.fst ∨ (occAt G r).snd = e.fst} => q.1) hab
  calc
    Fintype.card {r : Occ G // occAt G r = e} ≤
        Fintype.card {r : Occ G //
          (occAt G r).fst = e.fst ∨ (occAt G r).snd = e.fst} :=
      Fintype.card_le_of_injective j hj
    _ ≤ G.degreeOn e.fst :=
      occurrenceSupport_occurrence_endpoint_count_le G e.fst

omit [DecidableEq V] in
set_option maxHeartbeats 1500000 in
theorem hadamardSharedReadAssignment_unsatCount_le_power_unsatCount_of_occAt_injective
    (G : ConstraintGraph V S) {d : ℕ}
    (huniq : Function.Injective (occAt G))
    (hreg :
      (hadamardSharedRegularizedCompleteCompose G).IsRegular d)
    (τ : Assignment (hadamardSharedSupportVertex G)
      (BallAlphabet (S := Fin 8) d 2)) :
    G.unsatCount
        (hadDecodeVal
          (hadamardSharedExtendAssignment G
            (poweredReadAssignment
              (hadamardSharedRegularizedCompleteCompose G) hreg τ))) ≤
      (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).unsatCount τ := by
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
  let f :
      {r : Occ G // badSource r} →
        {p : hadamardSharedSupportVertex G × (Fin 2 → Fin d) // badPower p} :=
    fun r => ⟨((center r.1).1, choicesOf r), hbadOf r⟩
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
    have habval : a.1 = b.1 := by
      apply huniq
      injection hzt
    exact Subtype.ext habval
  have hsource :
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
  calc
    G.unsatCount (hadDecodeVal σraw) =
        Fintype.card {r : Occ G // badSource r} := hsource.symm
    _ ≤ Fintype.card
        {p : hadamardSharedSupportVertex G × (Fin 2 → Fin d) // badPower p} :=
      Fintype.card_le_of_injective f hf_inj
    _ = (power R hreg 2).unsatCount τ := hpower

set_option maxHeartbeats 1500000 in
theorem hadamardSharedReadAssignment_unsatCount_le_degree_mul_power_unsatCount
    (G : ConstraintGraph V S) {D d : ℕ}
    (hG : G.IsRegular D)
    (hreg :
      (hadamardSharedRegularizedCompleteCompose G).IsRegular d)
    (τ : Assignment (hadamardSharedSupportVertex G)
      (BallAlphabet (S := Fin 8) d 2)) :
    G.unsatCount
        (hadDecodeVal
          (hadamardSharedExtendAssignment G
            (poweredReadAssignment
              (hadamardSharedRegularizedCompleteCompose G) hreg τ))) ≤
      D * (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).unsatCount τ := by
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
  let f :
      {r : Occ G // badSource r} →
        {p : hadamardSharedSupportVertex G × (Fin 2 → Fin d) // badPower p} :=
    fun r => ⟨((center r.1).1, choicesOf r), hbadOf r⟩
  have hsource :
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
  have hfiber (b :
      {p : hadamardSharedSupportVertex G × (Fin 2 → Fin d) // badPower p})
      (hb : b ∈ (Finset.univ :
        Finset {r : Occ G // badSource r}).image f) :
      ((Finset.univ : Finset {r : Occ G // badSource r}).filter
        (fun a => f a = b)).card ≤ D := by
    obtain ⟨a₀, _ha₀, ha₀b⟩ := Finset.mem_image.mp hb
    let g :
        {a : {r : Occ G // badSource r} // f a = b} →
          {r : Occ G // occAt G r = occAt G a₀.1} :=
      fun a => ⟨a.1.1, by
        have hfa : f a.1 = f a₀ := a.2.trans ha₀b.symm
        have hcenter_eq :
            (center a.1.1).1 = (center a₀.1).1 := by
          have hp0 := congrArg
            (fun q :
                {p : hadamardSharedSupportVertex G × (Fin 2 → Fin d) // badPower p} =>
              q.1.1) hfa
          dsimp [f] at hp0
          exact hp0
        have hvar :
            (center a.1.1).1.1 = (center a₀.1).1.1 :=
          congrArg Subtype.val hcenter_eq
        have hzt :
            HadGVar.ZT (occAt G a.1.1) c₀ =
              HadGVar.ZT (occAt G a₀.1) c₀ := by
          rw [hcenter_spec a.1.1, hcenter_spec a₀.1] at hvar
          exact hvar
        injection hzt⟩
    have hg : Function.Injective g := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg
        (fun q : {r : Occ G // occAt G r = occAt G a₀.1} => q.1) hab
    have hcard :
        Fintype.card {a : {r : Occ G // badSource r} // f a = b} ≤ D := by
      calc
        Fintype.card {a : {r : Occ G // badSource r} // f a = b} ≤
            Fintype.card {r : Occ G // occAt G r = occAt G a₀.1} :=
          Fintype.card_le_of_injective g hg
        _ ≤ G.degreeOn (occAt G a₀.1).fst :=
          hadamardShared_occAt_fiber_card_le_degreeOn G (occAt G a₀.1)
        _ = D := hG _
    rw [← Fintype.card_subtype]
    exact hcard
  have hcard_bad :
      Fintype.card {r : Occ G // badSource r} ≤
        D * Fintype.card
          {p : hadamardSharedSupportVertex G × (Fin 2 → Fin d) // badPower p} := by
    calc
      Fintype.card {r : Occ G // badSource r} =
          (Finset.univ : Finset {r : Occ G // badSource r}).card := by simp
      _ ≤ D * ((Finset.univ : Finset {r : Occ G // badSource r}).image f).card :=
        Finset.card_le_mul_card_image (Finset.univ :
          Finset {r : Occ G // badSource r}) D hfiber
      _ ≤ D * Fintype.card
          {p : hadamardSharedSupportVertex G × (Fin 2 → Fin d) // badPower p} := by
        exact Nat.mul_le_mul_left _ (Finset.card_le_card (by
          intro b hb
          simp))
  calc
    G.unsatCount (hadDecodeVal σraw) =
        Fintype.card {r : Occ G // badSource r} := hsource.symm
    _ ≤ D * Fintype.card
        {p : hadamardSharedSupportVertex G × (Fin 2 → Fin d) // badPower p} :=
      hcard_bad
    _ = D * (power R hreg 2).unsatCount τ := by rw [hpower]

omit [DecidableEq V] [Nonempty S] in
theorem hadamardSharedSupportVertex_nonempty_of_numEdges_pos
    (G : ConstraintGraph V S) (hE : 0 < G.numEdges) :
    Nonempty (hadamardSharedSupportVertex G) := by
  classical
  have hcardOcc : 0 < Fintype.card (Occ G) := by
    rw [card_occ_had G]
    exact hE
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp hcardOcc
  let c₀ : BCoin (sHadE S) :=
    Classical.choice (inferInstance : Nonempty (BCoin (sHadE S)))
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
  exact ⟨⟨HadGVar.ZT (occAt G r) c₀, hglobal⟩⟩

/-! ## The source-union carrier size -/

omit [DecidableEq V] [Nonempty S] in
/-- The shared support carrier is bounded by the number of source occurrences and
the fixed local Hadamard model.  Shared `X` variables can only decrease this
union bound; they are not duplicated in the carrier type. -/
theorem hadamardSharedSupportVertex_card_le_occurrenceCount_mul_localModel
    (G : ConstraintGraph V S) :
    Fintype.card (hadamardSharedSupportVertex G) ≤
      G.numEdges * Fintype.card (hadamardOccurrenceLocalVarModel S) := by
  classical
  have hsub :
      hadamardSharedSupport G ⊆
        (Finset.univ : Finset (Occ G)).biUnion
          (fun r => supportVertices (hadBalancedGadgetGraph (occAt G r))) := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    obtain ⟨r, hr⟩ := hx'
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hr⟩
  calc
    Fintype.card (hadamardSharedSupportVertex G) =
        (hadamardSharedSupport G).card := by
      simp [hadamardSharedSupportVertex]
    _ ≤ ((Finset.univ : Finset (Occ G)).biUnion
          (fun r => supportVertices (hadBalancedGadgetGraph (occAt G r)))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ r : Occ G,
        (supportVertices (hadBalancedGadgetGraph (occAt G r))).card := by
      simpa using
        (Finset.card_biUnion_le
          (s := (Finset.univ : Finset (Occ G)))
          (t := fun r => supportVertices (hadBalancedGadgetGraph (occAt G r))))
    _ ≤ ∑ _r : Occ G,
        Fintype.card (hadamardOccurrenceLocalVarModel S) := by
      apply Finset.sum_le_sum
      intro r hr
      exact hadamardSharedGadget_support_card_le_localVarModel_card G r
    _ = G.numEdges * Fintype.card (hadamardOccurrenceLocalVarModel S) := by
      rw [← card_occ_had G]
      simp

set_option maxHeartbeats 1500000 in
theorem hadamardSharedReadAssignment_unsatFracOn_le_degree_mul_localConstant_mul_power_unsatFracOn
    (G : ConstraintGraph V S) {D d : ℕ}
    (hG : G.IsRegular D)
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
      (D * (Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2) : ℝ) *
        (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).unsatFracOn τ := by
  classical
  let R := hadamardSharedRegularizedCompleteCompose G
  let σraw : Assignment (HadGVar V S) (Fin 8) :=
    hadamardSharedExtendAssignment G
      (poweredReadAssignment R hreg τ)
  let σsource : Assignment V S := hadDecodeVal σraw
  let K : ℕ := Fintype.card (hadamardOccurrenceLocalVarModel S)
  have hcount :=
    hadamardSharedReadAssignment_unsatCount_le_degree_mul_power_unsatCount
      G hG hreg τ
  have hcountN :
      G.unsatCount σsource ≤ D * (power R hreg 2).unsatCount τ := by
    simpa [σsource, σraw, R] using hcount
  have hcard :
      Fintype.card (hadamardSharedSupportVertex G) ≤ G.numEdges * K := by
    simpa [K] using
      (hadamardSharedSupportVertex_card_le_occurrenceCount_mul_localModel G)
  have hnum :
      (power R hreg 2).numEdges ≤ (K * d ^ 2) * G.numEdges := by
    rw [numEdges_power]
    calc
      Fintype.card (hadamardSharedSupportVertex G) * d ^ 2 ≤
          (G.numEdges * K) * d ^ 2 :=
        Nat.mul_le_mul_right _ hcard
      _ = (K * d ^ 2) * G.numEdges := by
        ring
  have hscaledN :
      G.unsatCount σsource * (power R hreg 2).numEdges ≤
        (D * (K * d ^ 2)) * (power R hreg 2).unsatCount τ * G.numEdges := by
    calc
      G.unsatCount σsource * (power R hreg 2).numEdges ≤
          (D * (power R hreg 2).unsatCount τ) *
            (power R hreg 2).numEdges :=
        Nat.mul_le_mul_right _ hcountN
      _ ≤ (D * (power R hreg 2).unsatCount τ) *
          ((K * d ^ 2) * G.numEdges) :=
        Nat.mul_le_mul_left _ hnum
      _ = (D * (K * d ^ 2)) *
          (power R hreg 2).unsatCount τ * G.numEdges := by
        ring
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
  have hNpos : 0 < (power R hreg 2).numEdges := by
    rw [numEdges_power]
    exact Nat.mul_pos hcardRpos (Nat.pow_pos hdpos)
  have hER : (0 : ℝ) < (G.numEdges : ℝ) := by
    exact_mod_cast hE
  have hNR : (0 : ℝ) < ((power R hreg 2).numEdges : ℝ) := by
    exact_mod_cast hNpos
  have hscaledR0 :
      ((G.unsatCount σsource * (power R hreg 2).numEdges : ℕ) : ℝ) ≤
        (((D * (K * d ^ 2)) * (power R hreg 2).unsatCount τ * G.numEdges : ℕ) : ℝ) := by
    exact_mod_cast hscaledN
  have hscaledR :
      (G.unsatCount σsource : ℝ) *
          ((power R hreg 2).numEdges : ℝ) ≤
        (D * (K * d ^ 2) : ℝ) *
          ((power R hreg 2).unsatCount τ : ℝ) *
            (G.numEdges : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using hscaledR0
  unfold ConstraintGraph.unsatFracOn
  apply (div_le_iff₀ hER).2
  have hdiv :
      (G.unsatCount σsource : ℝ) ≤
        ((D * (K * d ^ 2) : ℝ) *
          ((power R hreg 2).unsatCount τ : ℝ) *
            (G.numEdges : ℝ)) /
          ((power R hreg 2).numEdges : ℝ) := by
    apply (le_div_iff₀ hNR).2
    exact hscaledR
  calc
    (G.unsatCount σsource : ℝ) ≤
        ((D * (K * d ^ 2) : ℝ) *
          ((power R hreg 2).unsatCount τ : ℝ) *
            (G.numEdges : ℝ)) /
          ((power R hreg 2).numEdges : ℝ) := hdiv
    _ = ((D * (K * d ^ 2) : ℝ) *
          ((power R hreg 2).unsatCount τ : ℝ) /
            ((power R hreg 2).numEdges : ℝ)) *
          (G.numEdges : ℝ) := by
      field_simp
    _ = ((D * (K * d ^ 2) : ℝ) *
          (((power R hreg 2).unsatCount τ : ℝ) /
            ((power R hreg 2).numEdges : ℝ))) *
          (G.numEdges : ℝ) := by
      ring

omit [DecidableEq V] in
set_option maxHeartbeats 1500000 in
theorem hadamardSharedReadAssignment_scaled_unsatCount_mul_numEdges_le
    (G : ConstraintGraph V S) {d : ℕ}
    (huniq : Function.Injective (occAt G))
    (hreg :
      (hadamardSharedRegularizedCompleteCompose G).IsRegular d)
    (τ : Assignment (hadamardSharedSupportVertex G)
      (BallAlphabet (S := Fin 8) d 2)) :
    G.unsatCount
        (hadDecodeVal
          (hadamardSharedExtendAssignment G
            (poweredReadAssignment
              (hadamardSharedRegularizedCompleteCompose G) hreg τ))) *
        (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).numEdges ≤
      (Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2) *
        (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).unsatCount τ *
          G.numEdges := by
  have hcount :=
    hadamardSharedReadAssignment_unsatCount_le_power_unsatCount_of_occAt_injective
      G huniq hreg τ
  have hcard :
      Fintype.card (hadamardSharedSupportVertex G) ≤
        G.numEdges * Fintype.card (hadamardOccurrenceLocalVarModel S) :=
    hadamardSharedSupportVertex_card_le_occurrenceCount_mul_localModel G
  have hnum :
      (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).numEdges ≤
        (Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2) * G.numEdges := by
    rw [numEdges_power]
    calc
      Fintype.card (hadamardSharedSupportVertex G) * d ^ 2 ≤
          (G.numEdges * Fintype.card (hadamardOccurrenceLocalVarModel S)) * d ^ 2 :=
        Nat.mul_le_mul_right _ hcard
      _ = (Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2) * G.numEdges := by
        ring
  calc
    G.unsatCount
        (hadDecodeVal
          (hadamardSharedExtendAssignment G
            (poweredReadAssignment
              (hadamardSharedRegularizedCompleteCompose G) hreg τ))) *
        (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).numEdges ≤
        (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).unsatCount τ *
          (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).numEdges :=
      Nat.mul_le_mul_right _ hcount
    _ ≤ (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).unsatCount τ *
        ((Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2) * G.numEdges) :=
      Nat.mul_le_mul_left _ hnum
    _ = (Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2) *
        (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).unsatCount τ *
          G.numEdges := by
      ring

omit [DecidableEq V] in
set_option maxHeartbeats 1500000 in
theorem hadamardSharedReadAssignment_unsatFracOn_le_constant_mul_power_unsatFracOn_of_occAt_injective
    (G : ConstraintGraph V S) {d : ℕ}
    (huniq : Function.Injective (occAt G))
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
        (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).unsatFracOn τ := by
  classical
  let R := hadamardSharedRegularizedCompleteCompose G
  let σraw : Assignment (HadGVar V S) (Fin 8) :=
    hadamardSharedExtendAssignment G
      (poweredReadAssignment R hreg τ)
  let σsource : Assignment V S := hadDecodeVal σraw
  have hscaled :=
    hadamardSharedReadAssignment_scaled_unsatCount_mul_numEdges_le G huniq hreg τ
  have hscaledN :
      G.unsatCount σsource * (power R hreg 2).numEdges ≤
        (Fintype.card (hadamardOccurrenceLocalVarModel S) * d ^ 2) *
          (power R hreg 2).unsatCount τ * G.numEdges := by
    simpa [σsource, σraw, R] using hscaled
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

omit [Nonempty S] in
theorem hadamardSharedRegularizedCompleteCompose_degree_le_of_source_regular
    (G : ConstraintGraph V S) {D d : ℕ}
    (hG : G.IsRegular D)
    (hreg :
      (hadamardSharedRegularizedCompleteCompose G).IsRegular d)
    (hE : 0 < G.numEdges) :
    d ≤ 2 *
      (2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) + 1) := by
  obtain ⟨u⟩ := hadamardSharedSupportVertex_nonempty_of_numEdges_pos G hE
  have hcanonical := hadamardSharedRegularizedCompleteCompose_isRegular G u
  have hd_eq :
      d = 2 * (mryMaxDegree (hadamardSharedCompletedCompose G) + 1) := by
    calc
      d = (hadamardSharedRegularizedCompleteCompose G).degreeOn u :=
        (hreg u).symm
      _ = 2 * (mryMaxDegree (hadamardSharedCompletedCompose G) + 1) :=
        hcanonical
  rw [hd_eq]
  apply Nat.mul_le_mul_left
  exact Nat.add_le_add_right
    (hadamardSharedCompletedCompose_mryMaxDegree_le G hG) 1

set_option maxHeartbeats 1500000 in
theorem hadamardSharedReadAssignment_unsatFracOn_le_bounded_source_constant_mul_power_unsatFracOn
    (G : ConstraintGraph V S) {D d : ℕ}
    (hG : G.IsRegular D)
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
      (D * (Fintype.card (hadamardOccurrenceLocalVarModel S) *
        (2 * (2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) + 1)) ^ 2) : ℝ) *
        (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).unsatFracOn τ := by
  let K : ℕ := Fintype.card (hadamardOccurrenceLocalVarModel S)
  let B : ℕ := 2 * (2 * K ^ 2 * (D + 1) + 1)
  have hdB : d ≤ B := by
    dsimp [B, K]
    exact hadamardSharedRegularizedCompleteCompose_degree_le_of_source_regular
      G hG hreg hE
  have hfactorN : D * (K * d ^ 2) ≤ D * (K * B ^ 2) := by
    exact Nat.mul_le_mul_left D
      (Nat.mul_le_mul_left K (Nat.pow_le_pow_left hdB 2))
  have hfactor : (D * (K * d ^ 2) : ℝ) ≤ (D * (K * B ^ 2) : ℝ) := by
    exact_mod_cast hfactorN
  have hfrac :=
    hadamardSharedReadAssignment_unsatFracOn_le_degree_mul_localConstant_mul_power_unsatFracOn
      G hG hreg τ hE
  have hpow0 : 0 ≤
      (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).unsatFracOn τ :=
    ConstraintGraph.unsatFracOn_nonneg
      (power (hadamardSharedRegularizedCompleteCompose G) hreg 2) τ
  have hmono :
      (D * (K * d ^ 2) : ℝ) *
          (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).unsatFracOn τ ≤
        (D * (K * B ^ 2) : ℝ) *
          (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).unsatFracOn τ :=
    mul_le_mul_of_nonneg_right hfactor hpow0
  calc
    _ ≤ (D * (K * d ^ 2) : ℝ) *
        (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).unsatFracOn τ := by
      simpa [K] using hfrac
    _ ≤ (D * (K * B ^ 2) : ℝ) *
        (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).unsatFracOn τ := hmono
    _ = (D * (Fintype.card (hadamardOccurrenceLocalVarModel S) *
        (2 * (2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) + 1)) ^ 2) : ℝ) *
        (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).unsatFracOn τ := by
      dsimp [B, K]
      norm_num [Nat.cast_mul, Nat.cast_add, Nat.cast_pow]

set_option maxHeartbeats 1500000 in
/-- Soundness of the shared carrier for a `D`-regular source graph `G` with at least one edge:
`UNSAT(G) ≤ D · K · B² · UNSAT(power²)`, where `power²` is the two-step power of the regularized
shared carrier, `K` is the size of the local Hadamard model, and `B = 2 (2 K² (D + 1) + 1)` bounds
the regularized degree. -/
theorem hadamardSharedRegularizedCompleteCompose_source_UNSAT_le_bounded_source_constant_mul_power_UNSAT
    (G : ConstraintGraph V S) {D d : ℕ}
    (hG : G.IsRegular D)
    (hreg :
      (hadamardSharedRegularizedCompleteCompose G).IsRegular d)
    (hE : 0 < G.numEdges) :
    G.UNSAT ≤
      (D * (Fintype.card (hadamardOccurrenceLocalVarModel S) *
        (2 * (2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) + 1)) ^ 2) : ℝ) *
        (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).UNSAT := by
  obtain ⟨τ, hτ⟩ :=
    (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).exists_unsatFracOn_eq_UNSAT
  calc
    G.UNSAT ≤
        G.unsatFracOn
          (hadDecodeVal
            (hadamardSharedExtendAssignment G
              (poweredReadAssignment
                (hadamardSharedRegularizedCompleteCompose G) hreg τ))) :=
      G.UNSAT_le _
    _ ≤
        (D * (Fintype.card (hadamardOccurrenceLocalVarModel S) *
          (2 * (2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) + 1)) ^ 2) : ℝ) *
          (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).unsatFracOn τ :=
      hadamardSharedReadAssignment_unsatFracOn_le_bounded_source_constant_mul_power_unsatFracOn
        G hG hreg τ hE
    _ =
        (D * (Fintype.card (hadamardOccurrenceLocalVarModel S) *
          (2 * (2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) + 1)) ^ 2) : ℝ) *
          (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).UNSAT := by
      rw [hτ]

set_option maxHeartbeats 1500000 in
theorem hadamardSharedReadAssignment_unsatFracOn_le_bounded_source_constant_mul_power_unsatFracOn_of_occAt_injective
    (G : ConstraintGraph V S) {D d : ℕ}
    (huniq : Function.Injective (occAt G))
    (hG : G.IsRegular D)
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
      (Fintype.card (hadamardOccurrenceLocalVarModel S) *
        (2 * (2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) + 1)) ^ 2 : ℝ) *
        (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).unsatFracOn τ := by
  let K : ℕ := Fintype.card (hadamardOccurrenceLocalVarModel S)
  let B : ℕ := 2 * (2 * K ^ 2 * (D + 1) + 1)
  have hdB : d ≤ B := by
    dsimp [B, K]
    exact hadamardSharedRegularizedCompleteCompose_degree_le_of_source_regular
      G hG hreg hE
  have hfactorN : K * d ^ 2 ≤ K * B ^ 2 := by
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdB 2)
  have hfactor : (K * d ^ 2 : ℝ) ≤ (K * B ^ 2 : ℝ) := by
    exact_mod_cast hfactorN
  have hfrac :=
    hadamardSharedReadAssignment_unsatFracOn_le_constant_mul_power_unsatFracOn_of_occAt_injective
      G huniq hreg τ hE
  have hpow0 : 0 ≤
      (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).unsatFracOn τ :=
    ConstraintGraph.unsatFracOn_nonneg
      (power (hadamardSharedRegularizedCompleteCompose G) hreg 2) τ
  have hmono :
      (K * d ^ 2 : ℝ) *
          (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).unsatFracOn τ ≤
        (K * B ^ 2 : ℝ) *
          (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).unsatFracOn τ :=
    mul_le_mul_of_nonneg_right hfactor hpow0
  calc
    _ ≤ (K * d ^ 2 : ℝ) *
        (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).unsatFracOn τ := by
      simpa [K] using hfrac
    _ ≤ (K * B ^ 2 : ℝ) *
        (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).unsatFracOn τ := hmono
    _ = (Fintype.card (hadamardOccurrenceLocalVarModel S) *
        (2 * (2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) + 1)) ^ 2 : ℝ) *
        (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).unsatFracOn τ := by
      dsimp [B, K]
      norm_num [Nat.cast_mul, Nat.cast_add, Nat.cast_pow]

set_option maxHeartbeats 1500000 in
/-- Soundness of the shared carrier when `occAt G` is injective (no repeated source edges):
`UNSAT(G) ≤ K · B² · UNSAT(power²)` with `K` and `B = 2 (2 K² (D + 1) + 1)` as in
`hadamardSharedRegularizedCompleteCompose_source_UNSAT_le_bounded_source_constant_mul_power_UNSAT`;
the injectivity removes the factor `D`. -/
theorem hadamardSharedRegularizedCompleteCompose_source_UNSAT_le_constant_mul_power_UNSAT_of_occAt_injective
    (G : ConstraintGraph V S) {D d : ℕ}
    (huniq : Function.Injective (occAt G))
    (hG : G.IsRegular D)
    (hreg :
      (hadamardSharedRegularizedCompleteCompose G).IsRegular d)
    (hE : 0 < G.numEdges) :
    G.UNSAT ≤
      (Fintype.card (hadamardOccurrenceLocalVarModel S) *
        (2 * (2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) + 1)) ^ 2 : ℝ) *
        (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).UNSAT := by
  obtain ⟨τ, hτ⟩ :=
    (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).exists_unsatFracOn_eq_UNSAT
  calc
    G.UNSAT ≤
        G.unsatFracOn
          (hadDecodeVal
            (hadamardSharedExtendAssignment G
              (poweredReadAssignment
                (hadamardSharedRegularizedCompleteCompose G) hreg τ))) :=
      G.UNSAT_le _
    _ ≤
        (Fintype.card (hadamardOccurrenceLocalVarModel S) *
          (2 * (2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) + 1)) ^ 2 : ℝ) *
          (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).unsatFracOn τ :=
      hadamardSharedReadAssignment_unsatFracOn_le_bounded_source_constant_mul_power_unsatFracOn_of_occAt_injective
        G huniq hG hreg τ hE
    _ =
        (Fintype.card (hadamardOccurrenceLocalVarModel S) *
          (2 * (2 * Fintype.card (hadamardOccurrenceLocalVarModel S) ^ 2 * (D + 1) + 1)) ^ 2 : ℝ) *
          (power (hadamardSharedRegularizedCompleteCompose G) hreg 2).UNSAT := by
      rw [hτ]

end
end Games.MRY
