import PCP.BGHSV04.Fanout.GateTable
import PCP.BGHSV04.Structured.CktSAT

/-!
# Routed edge values for the padded four-dimensional instance

The switch table of the reduction does not depend on an assignment.  This file builds the
assignment side of the same reduction: every routed packet edge receives the value of its source
expanded node, unused graph edges receive `false`, and the four coordinates at a wrapped vertex are
the two incoming and two outgoing edge values.  The edge- and switch-consistency parts of the
Structured-CktSAT rule and the layer-zero edge values are proved here; the full legality
predicate is assembled in `exists_paddedFourStructuredCktSat`.
-/

namespace PCP.BGHSV04.TwoIndex
namespace FanoutCircuit

open Classical

open PCP.BGHSV04
open FanoutPadding
open FanoutRoute

noncomputable section

variable {nNodes nVars : ℕ}
variable (C : Circuit nNodes nVars)

/-- The Boolean value carried by a packet of the padded carrier under the input `σ`: the value of
the fan-out circuit at the packet's node, and `false` for padding packets. -/
def paddedPacketValue (σ : Fin nVars → Bool) : FourWordCarrier C → Bool
  | Sum.inl w =>
      match (powerNodeWordEquiv C).symm w with
      | Sum.inl v => (fanoutCircuit C).eval σ v
      | Sum.inr _ => false
  | Sum.inr _ => false

/-- The Boolean value on an edge `e` of the wrapped de Bruijn graph with `20` layers on
`Fin 4 → ZMod 2`: if `e = edge a b s` for some packet `a`, bit `b` and layer `s`, the value of
packet `a`, and `false` if no packet is routed through `e`. -/
noncomputable def paddedRouteEdgeValue
    (σ : Fin nVars → Bool)
    (edge : FourWordCarrier C → Bool → Fin 20 → WrappedDeBruijnEdge 4 20)
    (e : WrappedDeBruijnEdge 4 20) : Bool :=
  if h : ∃ z : ((FourWordCarrier C × Bool) × Fin 20),
      edge z.1.1 z.1.2 z.2 = e then
    paddedPacketValue C σ (Classical.choose h).1.1
  else
    false

lemma paddedRouteEdgeValue_of_edge
    (σ : Fin nVars → Bool)
    (edge : FourWordCarrier C → Bool → Fin 20 → WrappedDeBruijnEdge 4 20)
    (hdisj : Function.Injective (fun z :
        ((FourWordCarrier C × Bool) × Fin 20) => edge z.1.1 z.1.2 z.2))
    (a : FourWordCarrier C) (b : Bool) (s : Fin 20) :
    paddedRouteEdgeValue C σ edge (edge a b s) = paddedPacketValue C σ a := by
  classical
  unfold paddedRouteEdgeValue
  by_cases h : ∃ z : ((FourWordCarrier C × Bool) × Fin 20),
      edge z.1.1 z.1.2 z.2 = edge a b s
  · have harg : (Classical.choose h :
        (FourWordCarrier C × Bool) × Fin 20) = ((a, b), s) := by
      apply hdisj
      exact Classical.choose_spec h
    simp only [dite_eq_left h]
    rw [harg]
  · exact (h ⟨((a, b), s), rfl⟩).elim

lemma paddedFourEdge_zero_source_word
    (hNle : RouteDimension C ≤ 4)
    (route : (Fin 5 → Bool) → (Fin 9 → Bool))
    (pFour qFour : (Fin 4 → Bool) ≃ (Fin 4 → Bool))
    (a : FourWordCarrier C) (b : Bool) :
    (paddedFourEdge C hNle route pFour qFour a b 0).1.2 =
      boolWordToZMod2 (fourWordCarrierEquiv C hNle a) := by
  simp only [paddedFourEdge, lineGraphProjectedWrappedEdge, lineGraphWrappedEdge,
    onePermutationPrefixEdge, onePermutationWrappedEdge,
    onePermutationFirstForwardEdge, channelFirstForwardEdge,
    benesTwoStagePrefix]
  apply deBruijnLayerCoordinate_injective (by decide) 0
  let x : Fin 4 → Bool := fourWordCarrierEquiv C hNle a
  have hcoord :
      deBruijnLayerCoordinate (Nat.succ_pos 4) 0
          (boolWordToZMod2 (Fin.snoc x b)) =
        finToDeBruijnBits (Nat.succ_pos 4)
          (Fin.snoc (boolWordToZMod2 x) (boolToZMod2 b)) := by
    rw [boolWordToZMod2_finSnoc]
    funext q
    simp [deBruijnLayerCoordinate]
  have hsource :
      lineGraphSource (by decide)
          (deBruijnLayerCoordinate (Nat.succ_pos 4) 0
            (boolWordToZMod2 (Fin.snoc x b))) =
        finToDeBruijnBits (by decide) (boolWordToZMod2 x) := by
    rw [hcoord, lineGraphSource_finSnoc]
  calc
    deBruijnLayerCoordinate (by decide) 0
        (lineGraphWrappedState (by decide) 0
          (deBruijnLayerCoordinate (Nat.succ_pos 4) 0
            (boolWordToZMod2 (Fin.snoc x b)))) =
        lineGraphSource (by decide)
          (deBruijnLayerCoordinate (Nat.succ_pos 4) 0
            (boolWordToZMod2 (Fin.snoc x b))) :=
      lineGraphWrappedState_coordinate (by decide) 0 _
    _ = finToDeBruijnBits (by decide) (boolWordToZMod2 x) := hsource
    _ = deBruijnLayerCoordinate (by decide) 0
        (boolWordToZMod2 x) := by
      funext q
      simp [deBruijnLayerCoordinate]

lemma paddedFourRouteEdge_bijective
    (hNle : RouteDimension C ≤ 4)
    (edge : FourWordCarrier C → Bool → Fin 20 → WrappedDeBruijnEdge 4 20)
    (hdisj : Function.Injective (fun z :
        ((FourWordCarrier C × Bool) × Fin 20) => edge z.1.1 z.1.2 z.2)) :
    Function.Bijective (fun z : ((FourWordCarrier C × Bool) × Fin 20) =>
      edge z.1.1 z.1.2 z.2) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · exact hdisj
  · simp [fourWordCarrier_card C hNle]

lemma paddedRouteEdgeValue_switch_eq_incoming
    (σ : Fin nVars → Bool)
    (hNle : RouteDimension C ≤ 4)
    (edge : FourWordCarrier C → Bool → Fin 20 → WrappedDeBruijnEdge 4 20)
    (hdisj : Function.Injective (fun z :
        ((FourWordCarrier C × Bool) × Fin 20) => edge z.1.1 z.1.2 z.2))
    (hsource : ∀ (a : FourWordCarrier C) (b : Bool) (s : Fin 20),
      (edge a b s).1.1 = s)
    (hstep : ∀ (a : FourWordCarrier C) (b : Bool)
        (s : Fin 20) (hs : s.1 + 1 < 20),
      wrappedDeBruijnEdgeTarget (by decide) (by decide) (edge a b s) =
        (edge a b ⟨s.1 + 1, by omega⟩).1)
    (switch : Fin 20 → (Fin 4 → ZMod 2) → Bool → Bool)
    (htransition : ∀ (a : FourWordCarrier C) (b : Bool)
        (i : Fin 20) (hi : 0 < i.1),
      switch i (edge a b i).1.2
          (edge a b ⟨i.1 - 1, by omega⟩).2 =
        (edge a b i).2)
    (i : Fin 20) (hi : 0 < i.1) (v : Fin 4 → ZMod 2) (b : Bool) :
    paddedRouteEdgeValue C σ edge ((i, v), switch i v b) =
      paddedRouteEdgeValue C σ edge
        (wrappedDeBruijnIncomingEdge (by decide) (by decide) i v b) := by
  let prev : Fin 20 := ⟨i.1 - 1, by omega⟩
  let incoming : WrappedDeBruijnEdge 4 20 :=
    wrappedDeBruijnIncomingEdge (by decide) (by decide) i v b
  have hbij := paddedFourRouteEdge_bijective C hNle edge hdisj
  obtain ⟨z, hz⟩ := hbij.2 incoming
  have hi0 : i.1 ≠ 0 := by omega
  have hsourceIncoming : incoming.1.1 = prev := by
    simp [incoming, prev, wrappedDeBruijnIncomingEdge,
      wrappedDeBruijnIncomingVertex, wrappedDeBruijnLayerPredecessor, hi0]
  have hstage : z.2 = prev := by
    calc
      z.2 = (edge z.1.1 z.1.2 z.2).1.1 :=
        (hsource z.1.1 z.1.2 z.2).symm
      _ = incoming.1.1 := congrArg (fun e : WrappedDeBruijnEdge 4 20 => e.1.1) hz
      _ = prev := hsourceIncoming
  have hprev_lt : prev.1 + 1 < 20 := by
    dsimp [prev]
    omega
  have hpacket : edge z.1.1 z.1.2 prev = incoming := by
    rw [← hstage]
    exact hz
  have hnext : (⟨prev.1 + 1, hprev_lt⟩ : Fin 20) = i := by
    apply Fin.ext
    dsimp [prev]
    omega
  have htarget := hstep z.1.1 z.1.2 prev hprev_lt
  rw [hpacket, wrappedDeBruijnIncomingEdge_target, hnext] at htarget
  have hcurrent : (edge z.1.1 z.1.2 i).1 = (i, v) := htarget.symm
  have hbranch : (edge z.1.1 z.1.2 prev).2 = b := by
    rw [hpacket]
    rfl
  have hswitch :
      switch i (edge z.1.1 z.1.2 i).1.2
          (edge z.1.1 z.1.2 prev).2 =
        (edge z.1.1 z.1.2 i).2 := by
    simpa [prev] using htransition z.1.1 z.1.2 i hi
  rw [hbranch, hcurrent] at hswitch
  have hcurrentEdge : edge z.1.1 z.1.2 i = ((i, v), switch i v b) := by
    apply Prod.ext
    · exact hcurrent
    · exact hswitch.symm
  calc
    paddedRouteEdgeValue C σ edge ((i, v), switch i v b) =
        paddedRouteEdgeValue C σ edge (edge z.1.1 z.1.2 i) := by
      rw [hcurrentEdge]
    _ = paddedPacketValue C σ z.1.1 :=
      paddedRouteEdgeValue_of_edge C σ edge hdisj z.1.1 z.1.2 i
    _ = paddedRouteEdgeValue C σ edge (edge z.1.1 z.1.2 prev) :=
      (paddedRouteEdgeValue_of_edge C σ edge hdisj z.1.1 z.1.2 prev).symm
    _ = paddedRouteEdgeValue C σ edge incoming := by rw [hpacket]

set_option maxHeartbeats 500000 in
lemma paddedFourZeroEdgeValue
    (σ : Fin nVars → Bool)
    (hNle : RouteDimension C ≤ 4)
    (edge : FourWordCarrier C → Bool → Fin 20 → WrappedDeBruijnEdge 4 20)
    (hdisj : Function.Injective (fun z :
        ((FourWordCarrier C × Bool) × Fin 20) => edge z.1.1 z.1.2 z.2))
    (hsource : ∀ (a : FourWordCarrier C) (b : Bool) (s : Fin 20),
      (edge a b s).1.1 = s)
    (hzeroSource : ∀ (a : FourWordCarrier C) (b : Bool),
      (edge a b 0).1.2 = boolWordToZMod2 (fourWordCarrierEquiv C hNle a))
    (a : FourWordCarrier C) (b : Bool) :
    paddedRouteEdgeValue C σ edge
        ((0, boolWordToZMod2 (fourWordCarrierEquiv C hNle a)), b) =
      paddedPacketValue C σ a := by
  have hbij := paddedFourRouteEdge_bijective C hNle edge hdisj
  let target : WrappedDeBruijnEdge 4 20 :=
    ((0, boolWordToZMod2 (fourWordCarrierEquiv C hNle a)), b)
  obtain ⟨z, hz⟩ := hbij.2 target
  have hstage : z.2 = 0 := by
    calc
      z.2 = (edge z.1.1 z.1.2 z.2).1.1 :=
        (hsource z.1.1 z.1.2 z.2).symm
      _ = target.1.1 := congrArg (fun e : WrappedDeBruijnEdge 4 20 => e.1.1) hz
      _ = 0 := rfl
  have hz0 : edge z.1.1 z.1.2 0 = target := by
    simpa [hstage] using hz
  have hword : fourWordCarrierEquiv C hNle z.1.1 =
      fourWordCarrierEquiv C hNle a := by
    apply boolWordToZMod2_injective
    calc
      boolWordToZMod2 (fourWordCarrierEquiv C hNle z.1.1) =
          (edge z.1.1 z.1.2 0).1.2 := by
        exact (hzeroSource z.1.1 z.1.2).symm
      _ = target.1.2 := congrArg (fun e : WrappedDeBruijnEdge 4 20 => e.1.2) hz0
      _ = boolWordToZMod2 (fourWordCarrierEquiv C hNle a) := rfl
  have ha : z.1.1 = a := (fourWordCarrierEquiv C hNle).injective hword
  calc
    paddedRouteEdgeValue C σ edge target =
        paddedRouteEdgeValue C σ edge (edge z.1.1 z.1.2 0) := by
      rw [hz0]
    _ = paddedPacketValue C σ z.1.1 :=
      paddedRouteEdgeValue_of_edge C σ edge hdisj z.1.1 z.1.2 0
    _ = paddedPacketValue C σ a := by rw [ha]

lemma paddedFourLayerPredecessor_successor (i : Fin 20) :
    wrappedDeBruijnLayerPredecessor (by decide)
        (wrappedDeBruijnLayerSuccessor (by decide) i) = i := by
  apply Fin.ext
  by_cases hzero : (i.1 + 1) % 20 = 0
  · simp [wrappedDeBruijnLayerPredecessor, wrappedDeBruijnLayerSuccessor, hzero]
    omega
  · simp [wrappedDeBruijnLayerPredecessor, wrappedDeBruijnLayerSuccessor, hzero]
    omega

lemma paddedFourOutgoingEdge_eq_incoming
    (i : Fin 20) (v : Fin 4 → ZMod 2) (b : Bool) :
    ((i, v), b) =
      wrappedDeBruijnIncomingEdge (by decide) (by decide)
        (wrappedDeBruijnLayerSuccessor (by decide) i)
        (wrappedDeBruijnNeighbor (by decide) (by decide) i b v).2 b := by
  let incoming := wrappedDeBruijnIncomingEdge (by decide) (by decide)
    (wrappedDeBruijnLayerSuccessor (by decide) i)
    (wrappedDeBruijnNeighbor (by decide) (by decide) i b v).2 b
  have hlayer : incoming.1.1 = i := by
    change wrappedDeBruijnLayerPredecessor (by decide)
      (wrappedDeBruijnLayerSuccessor (by decide) i) = i
    exact paddedFourLayerPredecessor_successor i
  have htarget :
      wrappedDeBruijnEdgeTarget (by decide) (by decide) ((i, v), b) =
        wrappedDeBruijnEdgeTarget (by decide) (by decide) incoming := by
    rw [wrappedDeBruijnIncomingEdge_target]
    rfl
  have hwordTarget :
      (wrappedDeBruijnNeighbor (by decide) (by decide) i b incoming.1.2).2 =
        (wrappedDeBruijnNeighbor (by decide) (by decide) i b v).2 := by
    have hword := congrArg Prod.snd htarget
    have hbranch : incoming.2 = b := rfl
    simpa [wrappedDeBruijnEdgeTarget, hlayer, hbranch] using hword.symm
  have hneigh :
      wrappedDeBruijnNeighbor (by decide) (by decide) i b incoming.1.2 =
        wrappedDeBruijnNeighbor (by decide) (by decide) i b v := by
    apply Prod.ext
    · rfl
    · exact hwordTarget
  have hword : incoming.1.2 = v :=
    wrappedDeBruijnNeighbor_injective_of_branch (by decide) (by decide) i b hneigh
  change ((i, v), b) = incoming
  apply Prod.ext
  · apply Prod.ext
    · exact hlayer.symm
    · exact hword.symm
  · rfl

/-- The assignment table of the padded four-dimensional instance: at layer `i` and vertex `v`,
coordinates `0` and `1` are the values on the two incoming edges and coordinates `2` and `3` the
values on the two outgoing edges, read in `ZMod 2`. -/
noncomputable def paddedFourAssignmentTable
    (σ : Fin nVars → Bool)
    (edge : FourWordCarrier C → Bool → Fin 20 → WrappedDeBruijnEdge 4 20) :
    Fin 20 → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) :=
  fun i v k =>
    if k = 0 then
      boolToZMod2 (paddedRouteEdgeValue C σ edge
        (wrappedDeBruijnIncomingEdge (by decide) (by decide) i v false))
    else if k = 1 then
      boolToZMod2 (paddedRouteEdgeValue C σ edge
        (wrappedDeBruijnIncomingEdge (by decide) (by decide) i v true))
    else if k = 2 then
      boolToZMod2 (paddedRouteEdgeValue C σ edge ((i, v), false))
    else
      boolToZMod2 (paddedRouteEdgeValue C σ edge ((i, v), true))

lemma paddedFourAssignmentTable_two
    (σ : Fin nVars → Bool)
    (edge : FourWordCarrier C → Bool → Fin 20 → WrappedDeBruijnEdge 4 20)
    (i : Fin 20) (v : Fin 4 → ZMod 2) :
    paddedFourAssignmentTable C σ edge i v 2 =
      boolToZMod2 (paddedRouteEdgeValue C σ edge ((i, v), false)) := by
  simp [paddedFourAssignmentTable]

lemma paddedFourAssignmentTable_zero
    (σ : Fin nVars → Bool)
    (edge : FourWordCarrier C → Bool → Fin 20 → WrappedDeBruijnEdge 4 20)
    (i : Fin 20) (v : Fin 4 → ZMod 2) :
    paddedFourAssignmentTable C σ edge i v 0 =
      boolToZMod2 (paddedRouteEdgeValue C σ edge
        (wrappedDeBruijnIncomingEdge (by decide) (by decide) i v false)) := by
  simp [paddedFourAssignmentTable]

lemma paddedFourAssignmentTable_one
    (σ : Fin nVars → Bool)
    (edge : FourWordCarrier C → Bool → Fin 20 → WrappedDeBruijnEdge 4 20)
    (i : Fin 20) (v : Fin 4 → ZMod 2) :
    paddedFourAssignmentTable C σ edge i v 1 =
      boolToZMod2 (paddedRouteEdgeValue C σ edge
        (wrappedDeBruijnIncomingEdge (by decide) (by decide) i v true)) := by
  simp [paddedFourAssignmentTable]

lemma paddedFourAssignmentTable_three
    (σ : Fin nVars → Bool)
    (edge : FourWordCarrier C → Bool → Fin 20 → WrappedDeBruijnEdge 4 20)
    (i : Fin 20) (v : Fin 4 → ZMod 2) :
    paddedFourAssignmentTable C σ edge i v 3 =
      boolToZMod2 (paddedRouteEdgeValue C σ edge ((i, v), true)) := by
  simp [paddedFourAssignmentTable]

/-- Edge consistency: the outgoing values at `(i, v)` agree with the incoming values at its two
successors in layer `i + 1`. -/
lemma paddedFourAssignmentTable_edge_consistency
    (σ : Fin nVars → Bool)
    (edge : FourWordCarrier C → Bool → Fin 20 → WrappedDeBruijnEdge 4 20)
    (i : Fin 20) (v : Fin 4 → ZMod 2) :
    paddedEdgeConsistency
      (paddedFourAssignmentTable C σ edge i v)
      (paddedFourAssignmentTable C σ edge
        (wrappedDeBruijnLayerSuccessor (by decide) i) v)
      (paddedFourAssignmentTable C σ edge
        (wrappedDeBruijnLayerSuccessor (by decide) i)
        (wrappedDeBruijnNeighborOne (by decide) i.1 v)) := by
  constructor
  · rw [paddedFourAssignmentTable_two, paddedFourAssignmentTable_zero]
    have hroute := paddedFourOutgoingEdge_eq_incoming i v false
    have hvalue := congrArg (paddedRouteEdgeValue C σ edge) hroute
    exact congrArg boolToZMod2 hvalue
  · rw [paddedFourAssignmentTable_three, paddedFourAssignmentTable_one]
    have hroute := paddedFourOutgoingEdge_eq_incoming i v true
    have hvalue := congrArg (paddedRouteEdgeValue C σ edge) hroute
    exact congrArg boolToZMod2 hvalue

lemma paddedFourAssignmentTable_switch_consistency
    (σ : Fin nVars → Bool)
    (hNle : RouteDimension C ≤ 4)
    (edge : FourWordCarrier C → Bool → Fin 20 → WrappedDeBruijnEdge 4 20)
    (hdisj : Function.Injective (fun z :
        ((FourWordCarrier C × Bool) × Fin 20) => edge z.1.1 z.1.2 z.2))
    (hsource : ∀ (a : FourWordCarrier C) (b : Bool) (s : Fin 20),
      (edge a b s).1.1 = s)
    (hstep : ∀ (a : FourWordCarrier C) (b : Bool)
        (s : Fin 20) (hs : s.1 + 1 < 20),
      wrappedDeBruijnEdgeTarget (by decide) (by decide) (edge a b s) =
        (edge a b ⟨s.1 + 1, by omega⟩).1)
    (switch : Fin 20 → (Fin 4 → ZMod 2) → Bool → Bool)
    (htransition : ∀ (a : FourWordCarrier C) (b : Bool)
        (i : Fin 20) (hi : 0 < i.1),
      switch i (edge a b i).1.2
          (edge a b ⟨i.1 - 1, by omega⟩).2 =
        (edge a b i).2)
    (i : Fin 20) (hi : 0 < i.1) (v : Fin 4 → ZMod 2) :
    paddedSwitchConsistency (switch i v)
      (paddedFourAssignmentTable C σ edge i v) := by
  intro b
  have hvalue := congrArg boolToZMod2
    (paddedRouteEdgeValue_switch_eq_incoming C σ hNle edge hdisj hsource hstep
      switch htransition i hi v b)
  cases b with
  | false =>
      cases hs : switch i v false <;>
        simpa [paddedSwitchConsistency, paddedIncomingIndex, paddedOutgoingIndex,
          paddedFourAssignmentTable, hs] using hvalue
  | true =>
      cases hs : switch i v true <;>
        simpa [paddedSwitchConsistency, paddedIncomingIndex, paddedOutgoingIndex,
          paddedFourAssignmentTable, hs] using hvalue

lemma paddedFourGateOfCarrier_eq_node_iff
    (orientation : Fin (Fintype.card (ExpandedNode C)) → Bool)
    (a : FourWordCarrier C)
    (kind : PaddedNodeKind) :
    paddedFourGateOfCarrier C orientation a = PaddedGate.node kind ↔
      ∃ i : Fin (Fintype.card (ExpandedNode C)),
        a = Sum.inl (powerNodeWordEquiv C (Sum.inl i)) ∧
          paddedNodeKind C i (orientation i) = kind := by
  constructor
  · intro h
    cases ha : a with
    | inl w =>
        cases hw : (powerNodeWordEquiv C).symm w with
        | inl i' =>
            refine ⟨i', ?_, ?_⟩
            · rw [← (powerNodeWordEquiv C).apply_symm_apply w]
              simp [hw]
            · simpa [paddedFourGateOfCarrier, ha, hw] using h
        | inr c =>
            simp [paddedFourGateOfCarrier, ha, hw] at h
    | inr c =>
        simp [paddedFourGateOfCarrier, ha] at h
  · intro h
    rcases h with ⟨i, rfl, hkind⟩
    simp [paddedFourGateOfCarrier, hkind]

lemma paddedFourAssignmentTable_zero_outgoing
    (σ : Fin nVars → Bool)
    (hNle : RouteDimension C ≤ 4)
    (edge : FourWordCarrier C → Bool → Fin 20 → WrappedDeBruijnEdge 4 20)
    (hdisj : Function.Injective (fun z :
        ((FourWordCarrier C × Bool) × Fin 20) => edge z.1.1 z.1.2 z.2))
    (hsource : ∀ (a : FourWordCarrier C) (b : Bool) (s : Fin 20),
      (edge a b s).1.1 = s)
    (hzeroSource : ∀ (a : FourWordCarrier C) (b : Bool),
      (edge a b 0).1.2 = boolWordToZMod2 (fourWordCarrierEquiv C hNle a))
    (a : FourWordCarrier C) (b : Bool) :
    paddedFourAssignmentTable C σ edge 0
        (boolWordToZMod2 (fourWordCarrierEquiv C hNle a))
        (if b then 3 else 2) =
      boolToZMod2 (paddedPacketValue C σ a) := by
  cases b with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [paddedFourAssignmentTable_two]
      rw [paddedFourZeroEdgeValue C σ hNle edge hdisj hsource hzeroSource]
  | true =>
      simp
      rw [paddedFourAssignmentTable_three]
      rw [paddedFourZeroEdgeValue C σ hNle edge hdisj hsource hzeroSource]

set_option maxHeartbeats 800000 in
lemma paddedFourZeroIncoming_source
    (σ : Fin nVars → Bool)
    (hNle : RouteDimension C ≤ 4)
    (p q : PowerWord C ≃ PowerWord C)
    (slot : PowerWord C → Fin 2 → PowerIncidence C)
    (hslot : ∀ a j, powerSource C (slot a j) =
      (powerNodeWordEquiv C).symm a)
    (branch : PowerWord C → Fin 2)
    (hpbranch : ∀ a, powerTarget C (slot a (branch a)) =
      (powerNodeWordEquiv C).symm (p a))
    (hqbranch : ∀ a, powerTarget C
      (slot a (routingDemandOtherBranch (branch a))) =
      (powerNodeWordEquiv C).symm (q a))
    (edge : FourWordCarrier C → Bool → Fin 20 → WrappedDeBruijnEdge 4 20)
    (hdisj : Function.Injective (fun z :
        ((FourWordCarrier C × Bool) × Fin 20) => edge z.1.1 z.1.2 z.2))
    (hsource : ∀ (a : FourWordCarrier C) (b : Bool) (s : Fin 20),
      (edge a b s).1.1 = s)
    (hfinalAll : ∀ (a : FourWordCarrier C) (b : Bool),
      wrappedDeBruijnEdgeTarget (by decide) (by decide)
        (edge a b ⟨19, by decide⟩) =
        (⟨0, by decide⟩,
          boolWordToZMod2
            (fourWordCarrierEquiv C hNle
              (fourWordCarrierExtend C (if b then q else p) a))))
    (i : Fin (Fintype.card (ExpandedNode C))) (b : Bool) :
    ∃ c : Bool, ∃ a : PowerWord C, ∃ j : Fin 2,
      ∃ u : Fin (Fintype.card (ExpandedNode C)),
        (if c then q a else p a) = powerNodeWordEquiv C (Sum.inl i) ∧
        j = (if c then routingDemandOtherBranch (branch a) else branch a) ∧
        powerTarget C (slot a j) = Sum.inl i ∧
        powerSource C (slot a j) = Sum.inl u ∧
    edge (Sum.inl a) c ⟨19, by decide⟩ =
      wrappedDeBruijnIncomingEdge (by decide) (by decide) 0
        (boolWordToZMod2 (fourWordCarrierEquiv C hNle
          (Sum.inl (powerNodeWordEquiv C (Sum.inl i))))) b ∧
    paddedRouteEdgeValue C σ edge
            (wrappedDeBruijnIncomingEdge (by decide) (by decide) 0
              (boolWordToZMod2 (fourWordCarrierEquiv C hNle
                (Sum.inl (powerNodeWordEquiv C (Sum.inl i))))) b) =
          (fanoutCircuit C).eval σ u := by
  let v : Fin 4 → ZMod 2 :=
    boolWordToZMod2
      (fourWordCarrierEquiv C hNle (Sum.inl (powerNodeWordEquiv C (Sum.inl i))))
  let incoming : WrappedDeBruijnEdge 4 20 :=
    wrappedDeBruijnIncomingEdge (by decide) (by decide) 0 v b
  have hbij := paddedFourRouteEdge_bijective C hNle edge hdisj
  obtain ⟨z, hz⟩ := hbij.2 incoming
  have hstage : z.2 = (19 : Fin 20) := by
    calc
      z.2 = (edge z.1.1 z.1.2 z.2).1.1 :=
        (hsource z.1.1 z.1.2 z.2).symm
      _ = incoming.1.1 := congrArg (fun e : WrappedDeBruijnEdge 4 20 => e.1.1) hz
      _ = 19 := by
        simp [incoming, wrappedDeBruijnIncomingEdge,
          wrappedDeBruijnIncomingVertex, wrappedDeBruijnLayerPredecessor]
  have hz19 : edge z.1.1 z.1.2 ⟨19, by decide⟩ = incoming := by
    simpa [hstage] using hz
  have hend := hfinalAll z.1.1 z.1.2
  rw [hz19, wrappedDeBruijnIncomingEdge_target] at hend
  have hcarrier :
      fourWordCarrierExtend C (if z.1.2 then q else p) z.1.1 =
        Sum.inl (powerNodeWordEquiv C (Sum.inl i)) := by
    apply (fourWordCarrierEquiv C hNle).injective
    apply boolWordToZMod2_injective
    have hsnd := congrArg Prod.snd hend
    simpa [incoming, v] using hsnd.symm
  have hpacket : ∃ a : PowerWord C, z.1.1 = Sum.inl a := by
    cases hzpacket : z.1.1 with
    | inl a => exact ⟨a, rfl⟩
    | inr c =>
        have hcontra : (Sum.inr c : FourWordCarrier C) =
            Sum.inl (powerNodeWordEquiv C (Sum.inl i)) := by
          simp [fourWordCarrierExtend, hzpacket] at hcarrier
        cases hcontra
  obtain ⟨a, hza⟩ := hpacket
  rw [hza] at hcarrier
  have hz19' : edge (Sum.inl a) z.1.2 19 = incoming := by
    simpa [hza] using hz19
  have hsourceValue : ∀ (j : Fin 2),
      powerTarget C (slot a j) = Sum.inl i →
        ∃ u : Fin (Fintype.card (ExpandedNode C)),
          powerSource C (slot a j) = Sum.inl u ∧
          paddedRouteEdgeValue C σ edge incoming =
            (fanoutCircuit C).eval σ u := by
    intro j hj
    cases hs : slot a j with
    | inl e =>
        refine ⟨paddedSource C e, ?_, ?_⟩
        · simp [powerSource]
        · have hinv : (powerNodeWordEquiv C).symm a =
              Sum.inl (paddedSource C e) := by
            calc
              (powerNodeWordEquiv C).symm a = powerSource C (slot a j) :=
                (hslot a j).symm
              _ = Sum.inl (paddedSource C e) := by simp [powerSource, hs]
          calc
            paddedRouteEdgeValue C σ edge incoming =
                paddedRouteEdgeValue C σ edge
                  (edge (Sum.inl a) z.1.2 19) := by rw [hz19']
            _ = paddedPacketValue C σ (Sum.inl a) :=
              paddedRouteEdgeValue_of_edge C σ edge hdisj
                (Sum.inl a) z.1.2 19
            _ = (fanoutCircuit C).eval σ (paddedSource C e) := by
              simp [paddedPacketValue, hinv]
    | inr c =>
        have hcontra : (Sum.inr c.1 : PowerNode C) = Sum.inl i := by
          simp [powerTarget, hs] at hj
        cases hcontra
  cases hzbranch : z.1.2 with
  | false =>
      have hp : p a = powerNodeWordEquiv C (Sum.inl i) := by
        simpa [hzbranch, fourWordCarrierExtend] using hcarrier
      by_cases hbr : branch a = 0
      · have ht := hpbranch a
        have htu : powerTarget C (slot a 0) = Sum.inl i := by
          simpa [hbr, hp] using ht
        rcases hsourceValue 0 htu with ⟨u, hu, hv⟩
        exact ⟨false, a, 0, u, (by simpa [hzbranch] using hp),
          (by simp [hbr]), htu, hu,
          by simpa [hzbranch] using hz19',
          by simpa [incoming, v] using hv⟩
      · have hbr' : branch a = 1 := by omega
        have ht := hpbranch a
        have htu : powerTarget C (slot a 1) = Sum.inl i := by
          simpa [hbr', hp] using ht
        rcases hsourceValue 1 htu with ⟨u, hu, hv⟩
        exact ⟨false, a, 1, u, (by simpa [hzbranch] using hp),
          (by simp [hbr']), htu, hu,
          by simpa [hzbranch] using hz19',
          by simpa [incoming, v] using hv⟩
  | true =>
      have hq : q a = powerNodeWordEquiv C (Sum.inl i) := by
        simpa [hzbranch, fourWordCarrierExtend] using hcarrier
      by_cases hbr : branch a = 0
      · have hbr' : routingDemandOtherBranch (branch a) = 1 := by
          simp [hbr, routingDemandOtherBranch]
        have ht := hqbranch a
        rw [hbr'] at ht
        have htu : powerTarget C (slot a 1) = Sum.inl i := by
          simpa [hq] using ht
        rcases hsourceValue 1 htu with ⟨u, hu, hv⟩
        exact ⟨true, a, 1, u, (by simpa [hzbranch] using hq),
          (by simp [hbr, routingDemandOtherBranch]), htu, hu,
          by simpa [hzbranch] using hz19',
          by simpa [incoming, v] using hv⟩
      · have hbr' : branch a = 1 := by omega
        have hother : routingDemandOtherBranch (branch a) = 0 := by
          simp [hbr', routingDemandOtherBranch]
        have ht := hqbranch a
        rw [hother] at ht
        have htu : powerTarget C (slot a 0) = Sum.inl i := by
          simpa [hq] using ht
        rcases hsourceValue 0 htu with ⟨u, hu, hv⟩
        exact ⟨true, a, 0, u, (by simpa [hzbranch] using hq),
          (by simp [hbr', routingDemandOtherBranch]), htu, hu,
          by simpa [hzbranch] using hz19',
          by simpa [incoming, v] using hv⟩

end

end FanoutCircuit
end PCP.BGHSV04.TwoIndex
