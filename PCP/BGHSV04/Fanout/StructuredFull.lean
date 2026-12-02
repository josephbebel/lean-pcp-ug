import PCP.BGHSV04.Fanout.Switch
import PCP.BGHSV04.Fanout.GateTable
import PCP.BGHSV04.Fanout.ConstantPadding
import PCP.BGHSV04.Circuit.NormalForm
import PCP.BGHSV04.Structured.CktSAT

/-!
# Structured-CktSAT tables for route dimension at least five

For a circuit `C` with `RouteDimension C ≥ 5`, the fan-out route and switch settings of
`exists_powerTwoFanoutSwitch_full` define a gate table and an assignment table on the wrapped
de Bruijn graph with `5 * RouteDimension C` layers. The route packet values live on the
`PowerWord` carrier itself, so no padding to four dimensions is used.

## Main results

* `exists_fullStructuredCktSat`: a satisfiable circuit yields a legal pair of tables.
* `fullStructuredCktSat_reverse`: a legal assignment table for the routed gate table yields a
  satisfying assignment, read off at layer `0`.
* `exists_fullStructuredCktSat_iff`, `exists_padded_normalized_fullStructuredCktSat_iff`: there is
  a gate table such that `C` is satisfiable if and only if a legal assignment table exists; the
  second version first normalizes `C` and appends `pad ≥ 17` nodes, so that the route dimension
  is large enough.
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

/-- The value carried by the route packet starting at word `a`: the value of the corresponding
node of the fan-out circuit under `σ`, or `false` for a dummy word. -/
def fullPacketValue (σ : Fin nVars → Bool) : PowerWord C → Bool := fun a =>
  match (powerNodeWordEquiv C).symm a with
  | Sum.inl v => (fanoutCircuit C).eval σ v
  | Sum.inr _ => false

/-- The value on an edge `e` of the wrapped de Bruijn graph: the packet value of the route path
that uses `e`, or `false` if no route path uses it. -/
noncomputable def fullRouteEdgeValue
    (σ : Fin nVars → Bool)
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (e : WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C)) : Bool :=
  if h : ∃ z : ((PowerWord C × Bool) × Fin (5 * RouteDimension C)),
      edge z.1.1 z.1.2 z.2 = e then
    fullPacketValue C σ (Classical.choose h).1.1
  else
    false

/-- Consistency of an assignment vector `a` with its two out-neighbors' vectors `a0`, `a1`:
the outgoing values `a 2` and `a 3` equal the incoming values `a0 0` and `a1 1`. -/
def fullEdgeConsistency
    (a a0 a1 : Fin 4 → ZMod 2) : Prop :=
  a 2 = a0 0 ∧ a 3 = a1 1

/-- The identification of the `m = 1` Structured-CktSAT block index `Fin (1 * RouteDimension C)`
with the route-word index `Fin (RouteDimension C)`. It is stated explicitly so that the table
indexed by blocks uses the same wrapped-neighbor operation as `structuredCktSatLegal`. -/
def fullBlockToWord
    (v : Fin (1 * RouteDimension C) → ZMod 2) :
    Fin (RouteDimension C) → ZMod 2 :=
  fun q => v ⟨q.1, by omega⟩

/-- The inverse of `fullBlockToWord`. -/
def fullWordToBlock
    (v : Fin (RouteDimension C) → ZMod 2) :
    Fin (1 * RouteDimension C) → ZMod 2 :=
  fun q => v ⟨q.1, by simpa using q.isLt⟩

lemma fullBlockToWord_fullWordToBlock
    (v : Fin (RouteDimension C) → ZMod 2) :
    fullBlockToWord C (fullWordToBlock C v) = v := by
  funext q
  rfl

lemma fullWordToBlock_fullBlockToWord
    (v : Fin (1 * RouteDimension C) → ZMod 2) :
    fullWordToBlock C (fullBlockToWord C v) = v := by
  funext q
  apply congrArg v
  apply Fin.ext
  rfl

lemma fullBlockToWord_neighborOne
    (hN : 0 < RouteDimension C) (i : ℕ)
    (v : Fin (1 * RouteDimension C) → ZMod 2) :
    fullBlockToWord C
        (wrappedDeBruijnNeighborOne (by omega) i v) =
      wrappedDeBruijnNeighborOne hN i (fullBlockToWord C v) := by
  have hN' : 0 < 1 * RouteDimension C := by simpa using hN
  have hmod : i % (1 * RouteDimension C) = i % RouteDimension C := by
    simp
  funext q
  by_cases hq : q.1 = i % RouteDimension C
  · have hqfin : q = (⟨i % RouteDimension C, Nat.mod_lt _ hN⟩ : Fin (RouteDimension C)) := by
      apply Fin.ext
      exact hq
    have hq' : (⟨q.1, by omega⟩ : Fin (1 * RouteDimension C)) =
        ⟨i % (1 * RouteDimension C), Nat.mod_lt _ hN'⟩ := by
      apply Fin.ext
      simpa [hmod] using hq
    simp [fullBlockToWord, wrappedDeBruijnNeighborOne, Function.update_apply,  hqfin]

  · have hq' : (⟨q.1, by omega⟩ : Fin (1 * RouteDimension C)) ≠
        ⟨i % (1 * RouteDimension C), Nat.mod_lt _ hN'⟩ := by
      intro h
      apply hq
      have := congrArg Fin.val h
      simpa [hmod] using this
    have hqfin : q ≠ (⟨i % RouteDimension C, Nat.mod_lt _ hN⟩ : Fin (RouteDimension C)) := by
      intro h
      apply hq
      exact congrArg Fin.val h
    simp [fullBlockToWord, wrappedDeBruijnNeighborOne,  hq, hqfin]

/-- A `ZMod 2`-valued word read as a Boolean word of `PowerWord C`. -/
def fullZmodWordToBool
    (w : Fin (RouteDimension C) → ZMod 2) : PowerWord C :=
  fun q => zmodTwoToBool (w q)

lemma boolWordToZMod2_fullZmodWordToBool
    (w : Fin (RouteDimension C) → ZMod 2) :
    boolWordToZMod2 (fullZmodWordToBool C w) = w := by
  funext q
  exact boolToZMod2_zmodTwoToBool (w q)

/-- The layer-zero gate at word `a`: the padded node gate of the corresponding expanded node,
with the given input orientation, or the dummy gate for a dummy word. -/
noncomputable def fullGateOfWord
    (orientation : Fin (Fintype.card (ExpandedNode C)) → Bool)
    (a : PowerWord C) : PaddedGateOf C :=
  match (powerNodeWordEquiv C).symm a with
  | Sum.inl v => PaddedGate.node (paddedNodeKind C v (orientation v))
  | Sum.inr _ => PaddedGate.dummy

/-- The gate table: node gates `fullGateOfWord` at layer `0` and switch gates given by `switch`
at every other layer. -/
noncomputable def fullGateTable
    (hNpos : 0 < RouteDimension C)
    (orientation : Fin (Fintype.card (ExpandedNode C)) → Bool)
    (switch : Fin (5 * RouteDimension C) →
      (Fin (RouteDimension C) → ZMod 2) → Bool → Bool) :
    Fin (5 * RouteDimension C) →
      (Fin (RouteDimension C) → ZMod 2) → PaddedGateOf C :=
  fun i w =>
    if hi : i = ⟨0, by omega⟩ then
      fullGateOfWord C orientation (fullZmodWordToBool C w)
    else
      PaddedGate.switch (switch i w)

lemma fullGateTable_zero
    (hNpos : 0 < RouteDimension C)
    (orientation : Fin (Fintype.card (ExpandedNode C)) → Bool)
    (switch : Fin (5 * RouteDimension C) →
      (Fin (RouteDimension C) → ZMod 2) → Bool → Bool)
    (w : Fin (RouteDimension C) → ZMod 2) :
    fullGateTable C hNpos orientation switch ⟨0, by omega⟩ w =
      fullGateOfWord C orientation (fullZmodWordToBool C w) := by
  simp [fullGateTable]

lemma fullGateTable_nonzero
    (hNpos : 0 < RouteDimension C)
    (orientation : Fin (Fintype.card (ExpandedNode C)) → Bool)
    (switch : Fin (5 * RouteDimension C) →
      (Fin (RouteDimension C) → ZMod 2) → Bool → Bool)
    {i : Fin (5 * RouteDimension C)}
    (hi : i ≠ ⟨0, by omega⟩)
    (w : Fin (RouteDimension C) → ZMod 2) :
    fullGateTable C hNpos orientation switch i w = PaddedGate.switch (switch i w) := by
  simp [fullGateTable, hi]

lemma fullEdge_zero_source_word
    (hN : 0 < RouteDimension C) (hN5 : 5 ≤ RouteDimension C)
    (route : (Fin (RouteDimension C + 1) → Bool) →
      (Fin (2 * (RouteDimension C + 1) - 1) → Bool))
    (p q : PowerWord C ≃ PowerWord C)
    (a : PowerWord C) (b : Bool) :
    (powerTwoFanoutFullEdge C hN5 route p q a b ⟨0, by omega⟩).1.2 =
      boolWordToZMod2 a := by
  simp only [powerTwoFanoutFullEdge, lineGraphTwoPermutationFullEdge,
    lineGraphProjectedWrappedEdge, lineGraphWrappedEdge,
    onePermutationPrefixEdge, onePermutationWrappedEdge,
    onePermutationFirstForwardEdge, channelFirstForwardEdge,
    benesTwoStagePrefix]
  apply deBruijnLayerCoordinate_injective hN 0
  let x : Fin (RouteDimension C) → Bool := a
  have hcoord :
      deBruijnLayerCoordinate (Nat.succ_pos (RouteDimension C)) 0
          (boolWordToZMod2 (Fin.snoc x b)) =
        finToDeBruijnBits (Nat.succ_pos (RouteDimension C))
          (Fin.snoc (boolWordToZMod2 x) (boolToZMod2 b)) := by
    rw [boolWordToZMod2_finSnoc]
    funext q'
    simp [deBruijnLayerCoordinate]
  have hsource :
      lineGraphSource hN
          (deBruijnLayerCoordinate (Nat.succ_pos (RouteDimension C)) 0
            (boolWordToZMod2 (Fin.snoc x b))) =
        finToDeBruijnBits hN (boolWordToZMod2 x) := by
    rw [hcoord, lineGraphSource_finSnoc]
  calc
    deBruijnLayerCoordinate hN 0
        (lineGraphWrappedState hN 0
          (deBruijnLayerCoordinate (Nat.succ_pos (RouteDimension C)) 0
            (boolWordToZMod2 (Fin.snoc x b)))) =
        lineGraphSource hN
          (deBruijnLayerCoordinate (Nat.succ_pos (RouteDimension C)) 0
            (boolWordToZMod2 (Fin.snoc x b))) :=
      lineGraphWrappedState_coordinate hN 0 _
    _ = finToDeBruijnBits hN (boolWordToZMod2 x) := hsource
    _ = deBruijnLayerCoordinate hN 0 (boolWordToZMod2 x) := by
      funext q'
      simp [deBruijnLayerCoordinate]

set_option maxHeartbeats 800000 in
lemma fullZeroIncoming_source
    (σ : Fin nVars → Bool)
    (hNpos : 0 < RouteDimension C) (hN : 5 ≤ RouteDimension C)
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
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (hdisj : Function.Injective (fun z :
        ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2))
    (hsource : ∀ (a : PowerWord C) (b : Bool) (s : Fin (5 * RouteDimension C)),
      (edge a b s).1.1 = s)
    (hfinal : ∀ (a : PowerWord C) (b : Bool),
      wrappedDeBruijnEdgeTarget (by omega) (by omega)
        (edge a b ⟨5 * RouteDimension C - 1, by omega⟩) =
        (⟨0, by omega⟩,
          boolWordToZMod2 (if b then q a else p a)))
    (i : Fin (Fintype.card (ExpandedNode C)))
    (hi : i ∈ (fanoutCircuit C).gates) (b : Bool) :
    ∃ c : Bool, ∃ a : PowerWord C, ∃ j : Fin 2,
      ∃ u : Fin (Fintype.card (ExpandedNode C)),
        (if c then q a else p a) = powerNodeWordEquiv C (Sum.inl i) ∧
        j = (if c then routingDemandOtherBranch (branch a) else branch a) ∧
        powerTarget C (slot a j) = Sum.inl i ∧
        powerSource C (slot a j) = Sum.inl u ∧
        edge a c ⟨5 * RouteDimension C - 1, by omega⟩ =
          wrappedDeBruijnIncomingEdge (by omega) (by omega) ⟨0, by omega⟩
            (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl i))) b ∧
        fullRouteEdgeValue C σ edge
            (wrappedDeBruijnIncomingEdge (by omega) (by omega) ⟨0, by omega⟩
              (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl i))) b) =
          (fanoutCircuit C).eval σ u := by
  let v : Fin (RouteDimension C) → ZMod 2 :=
    boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl i))
  let incoming : WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C) :=
    wrappedDeBruijnIncomingEdge (by omega) (by omega) ⟨0, by omega⟩ v b
  have hbij : Function.Bijective (fun z :
      ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
        edge z.1.1 z.1.2 z.2) := by
    apply (Fintype.bijective_iff_injective_and_card _).2
    constructor
    · exact hdisj
    · have hpow : Fintype.card (PowerWord C) = 2 ^ RouteDimension C := by
        change Fintype.card (Fin (RouteDimension C) → Bool) = _
        simp
      simp [hpow]
      ring
  obtain ⟨z, hz⟩ := hbij.2 incoming
  have hstage : z.2 = (⟨5 * RouteDimension C - 1, by omega⟩ :
      Fin (5 * RouteDimension C)) := by
    calc
      z.2 = (edge z.1.1 z.1.2 z.2).1.1 :=
        (hsource z.1.1 z.1.2 z.2).symm
      _ = incoming.1.1 := congrArg
        (fun e : WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C) => e.1.1) hz
      _ = (⟨5 * RouteDimension C - 1, by omega⟩ :
          Fin (5 * RouteDimension C)) := by
        apply Fin.ext
        simp [incoming, wrappedDeBruijnIncomingEdge,
          wrappedDeBruijnIncomingVertex, wrappedDeBruijnLayerPredecessor]
  have hzlast : edge z.1.1 z.1.2
        ⟨5 * RouteDimension C - 1, by omega⟩ = incoming := by
    simpa [hstage] using hz
  have hend := hfinal z.1.1 z.1.2
  rw [hzlast, wrappedDeBruijnIncomingEdge_target] at hend
  have hcarrier :
      (if z.1.2 then q z.1.1 else p z.1.1) =
        powerNodeWordEquiv C (Sum.inl i) := by
    apply boolWordToZMod2_injective
    have hsnd := congrArg Prod.snd hend
    simpa [incoming, v] using hsnd.symm
  have hsourceValue : ∀ (j : Fin 2),
      powerTarget C (slot z.1.1 j) = Sum.inl i →
        ∃ u : Fin (Fintype.card (ExpandedNode C)),
          powerSource C (slot z.1.1 j) = Sum.inl u ∧
          fullRouteEdgeValue C σ edge incoming =
            (fanoutCircuit C).eval σ u := by
    intro j hj
    cases hs : slot z.1.1 j with
    | inl e =>
        cases he : e with
        | inl e' =>
            refine ⟨incidenceSource (fanoutCircuit C) e', ?_, ?_⟩
            · simp [powerSource, paddedSource]
            · have hinv : (powerNodeWordEquiv C).symm z.1.1 =
                  Sum.inl (incidenceSource (fanoutCircuit C) e') := by
                calc
                  (powerNodeWordEquiv C).symm z.1.1 =
                      powerSource C (slot z.1.1 j) := (hslot z.1.1 j).symm
                  _ = Sum.inl (incidenceSource (fanoutCircuit C) e') := by
                    simp [powerSource, paddedSource, hs, he]
              have hvalue_of_edge : ∀ (aa : PowerWord C) (bb : Bool)
                  (ss : Fin (5 * RouteDimension C)),
                  fullRouteEdgeValue C σ edge (edge aa bb ss) =
                    fullPacketValue C σ aa := by
                intro aa bb ss
                classical
                unfold fullRouteEdgeValue
                by_cases hh : ∃ zz :
                    ((PowerWord C × Bool) × Fin (5 * RouteDimension C)),
                    edge zz.1.1 zz.1.2 zz.2 = edge aa bb ss
                · have harg : (Classical.choose hh :
                      (PowerWord C × Bool) × Fin (5 * RouteDimension C)) =
                      ((aa, bb), ss) := by
                    apply hdisj
                    exact Classical.choose_spec hh
                  simp only [dite_eq_left hh]
                  rw [harg]
                · exact (hh ⟨((aa, bb), ss), rfl⟩).elim
              calc
                fullRouteEdgeValue C σ edge incoming =
                    fullRouteEdgeValue C σ edge
                      (edge z.1.1 z.1.2
                        ⟨5 * RouteDimension C - 1, by omega⟩) := by rw [hzlast]
                _ = fullPacketValue C σ z.1.1 :=
                  hvalue_of_edge z.1.1 z.1.2
                    ⟨5 * RouteDimension C - 1, by omega⟩
                _ = (fanoutCircuit C).eval σ
                    (incidenceSource (fanoutCircuit C) e') := by
                  simp [fullPacketValue, hinv]
        | inr d =>
            have hnot : i ∉ (fanoutCircuit C).gates := by
              have hd : d.1.1 = i := by
                simpa [powerTarget, paddedTarget, hs, he] using hj
              simpa [hd] using d.1.2
            exact (hnot hi).elim
    | inr d =>
        have hcontra : (Sum.inr d.1 : PowerNode C) = Sum.inl i := by
          simp [powerTarget, hs] at hj
        cases hcontra
  cases hzbranch : z.1.2 with
  | false =>
      have hp : p z.1.1 = powerNodeWordEquiv C (Sum.inl i) := by
        simpa [hzbranch] using hcarrier
      by_cases hbr : branch z.1.1 = 0
      · have htu : powerTarget C (slot z.1.1 0) = Sum.inl i := by
          simpa [hbr, hp] using hpbranch z.1.1
        rcases hsourceValue 0 htu with ⟨u, hu, hv⟩
        exact ⟨false, z.1.1, 0, u, (by simpa [hzbranch] using hp),
          (by simp [hbr]), htu, hu,
          by simpa [hzbranch] using hzlast,
          by simpa [incoming, v] using hv⟩
      · have hbr' : branch z.1.1 = 1 := by omega
        have htu : powerTarget C (slot z.1.1 1) = Sum.inl i := by
          simpa [hbr', hp] using hpbranch z.1.1
        rcases hsourceValue 1 htu with ⟨u, hu, hv⟩
        exact ⟨false, z.1.1, 1, u, (by simpa [hzbranch] using hp),
          (by simp [hbr']), htu, hu,
          by simpa [hzbranch] using hzlast,
          by simpa [incoming, v] using hv⟩
  | true =>
      have hq : q z.1.1 = powerNodeWordEquiv C (Sum.inl i) := by
        simpa [hzbranch] using hcarrier
      by_cases hbr : branch z.1.1 = 0
      · have hother : routingDemandOtherBranch (branch z.1.1) = 1 := by
          simp [hbr, routingDemandOtherBranch]
        have htu : powerTarget C (slot z.1.1 1) = Sum.inl i := by
          simpa [hother, hq] using hqbranch z.1.1
        rcases hsourceValue 1 htu with ⟨u, hu, hv⟩
        exact ⟨true, z.1.1, 1, u, (by simpa [hzbranch] using hq),
          (by simp [hbr, routingDemandOtherBranch]), htu, hu,
          by simpa [hzbranch] using hzlast,
          by simpa [incoming, v] using hv⟩
      · have hbr' : branch z.1.1 = 1 := by omega
        have hother : routingDemandOtherBranch (branch z.1.1) = 0 := by
          simp [hbr', routingDemandOtherBranch]
        have htu : powerTarget C (slot z.1.1 0) = Sum.inl i := by
          simpa [hother, hq] using hqbranch z.1.1
        rcases hsourceValue 0 htu with ⟨u, hu, hv⟩
        exact ⟨true, z.1.1, 0, u, (by simpa [hzbranch] using hq),
          (by simp [hbr', routingDemandOtherBranch]), htu, hu,
          by simpa [hzbranch] using hzlast,
          by simpa [incoming, v] using hv⟩

lemma fullRouteEdgeValue_of_edge
    (σ : Fin nVars → Bool)
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (hdisj : Function.Injective (fun z :
        ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2))
    (a : PowerWord C) (b : Bool) (s : Fin (5 * RouteDimension C)) :
    fullRouteEdgeValue C σ edge (edge a b s) = fullPacketValue C σ a := by
  classical
  unfold fullRouteEdgeValue
  by_cases h : ∃ z : ((PowerWord C × Bool) × Fin (5 * RouteDimension C)),
      edge z.1.1 z.1.2 z.2 = edge a b s
  · have harg : (Classical.choose h :
        (PowerWord C × Bool) × Fin (5 * RouteDimension C)) = ((a, b), s) := by
      apply hdisj
      exact Classical.choose_spec h
    simp only [dite_eq_left h]
    rw [harg]
  · exact (h ⟨((a, b), s), rfl⟩).elim

lemma fullRouteEdge_bijective
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (hdisj : Function.Injective (fun z :
        ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2)) :
    Function.Bijective (fun z : ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · exact hdisj
  · have hpow : Fintype.card (PowerWord C) = 2 ^ RouteDimension C := by
      change Fintype.card (Fin (RouteDimension C) → Bool) = _
      simp
    simp [hpow]
    ring

lemma fullZeroEdgeValue
    (σ : Fin nVars → Bool)
    (hN : 5 ≤ RouteDimension C)
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (hdisj : Function.Injective (fun z :
        ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2))
    (hsource : ∀ (a : PowerWord C) (b : Bool) (s : Fin (5 * RouteDimension C)),
      (edge a b s).1.1 = s)
    (hzeroSource : ∀ (a : PowerWord C) (b : Bool),
      (edge a b ⟨0, by omega⟩).1.2 = boolWordToZMod2 a)
    (a : PowerWord C) (b : Bool) :
    fullRouteEdgeValue C σ edge
        ((⟨0, by omega⟩, boolWordToZMod2 a), b) =
      fullPacketValue C σ a := by
  let target : WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C) :=
    ((⟨0, by omega⟩, boolWordToZMod2 a), b)
  obtain ⟨z, hz⟩ := (fullRouteEdge_bijective C edge hdisj).2 target
  have hstage : z.2 = (⟨0, by omega⟩ : Fin (5 * RouteDimension C)) := by
    calc
      z.2 = (edge z.1.1 z.1.2 z.2).1.1 :=
        (hsource z.1.1 z.1.2 z.2).symm
      _ = target.1.1 := congrArg
        (fun e : WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C) => e.1.1) hz
      _ = (⟨0, by omega⟩ : Fin (5 * RouteDimension C)) := by
        change (⟨0, by omega⟩ : Fin (5 * RouteDimension C)) = _
        rfl
  have hz0 : edge z.1.1 z.1.2 ⟨0, by omega⟩ = target := by
    simpa [hstage] using hz
  have hword : z.1.1 = a := by
    apply boolWordToZMod2_injective
    calc
      boolWordToZMod2 z.1.1 =
          (edge z.1.1 z.1.2 ⟨0, by omega⟩).1.2 :=
        (hzeroSource z.1.1 z.1.2).symm
      _ = target.1.2 := congrArg
        (fun e : WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C) => e.1.2) hz0
      _ = boolWordToZMod2 a := rfl
  calc
    fullRouteEdgeValue C σ edge target =
        fullRouteEdgeValue C σ edge
          (edge z.1.1 z.1.2 ⟨0, by omega⟩) := by rw [hz0]
    _ = fullPacketValue C σ z.1.1 :=
      fullRouteEdgeValue_of_edge C σ edge hdisj z.1.1 z.1.2
        ⟨0, by omega⟩
    _ = fullPacketValue C σ a := by rw [hword]

/-- The input orientation of expanded node `i`: `true` exactly when the routed edge entering the
word of `i` at layer `0` (with bit `false`) comes from a circuit wire that enters its target as
input `1`. -/
noncomputable def fullNodeOrientation
    (hN : 5 ≤ RouteDimension C)
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (hdisj : Function.Injective (fun z :
        ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2))
    (slot : PowerWord C → Fin 2 → PowerIncidence C)
    (branch : PowerWord C → Fin 2)
    (i : Fin (Fintype.card (ExpandedNode C))) : Bool :=
  let v : Fin (RouteDimension C) → ZMod 2 :=
    boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl i))
  let incoming : WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C) :=
    wrappedDeBruijnIncomingEdge (by omega) (by omega) ⟨0, by omega⟩ v false
  let z : ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) :=
    Classical.choose ((fullRouteEdge_bijective C edge hdisj).2 incoming)
  match slot z.1.1
      (if z.1.2 then routingDemandOtherBranch (branch z.1.1)
        else branch z.1.1) with
  | Sum.inl (Sum.inl e) => decide (e.2 = 1)
  | _ => false

set_option maxHeartbeats 800000 in
lemma fullNodeOrientation_eq_zeroIncoming
    (hNpos : 0 < RouteDimension C) (hN : 5 ≤ RouteDimension C)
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
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (hdisj : Function.Injective (fun z :
        ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2))
    (hsource : ∀ (a : PowerWord C) (b : Bool) (s : Fin (5 * RouteDimension C)),
      (edge a b s).1.1 = s)
    (hfinal : ∀ (a : PowerWord C) (b : Bool),
      wrappedDeBruijnEdgeTarget (by omega) (by omega)
        (edge a b ⟨5 * RouteDimension C - 1, by omega⟩) =
        (⟨0, by omega⟩,
          boolWordToZMod2 (if b then q a else p a)))
    (i : Fin (Fintype.card (ExpandedNode C)))
    (hi : i ∈ (fanoutCircuit C).gates) :
    ∃ e : CircuitInputIncidence (fanoutCircuit C),
      incidenceTarget (fanoutCircuit C) e = i ∧
        fullNodeOrientation C hN edge hdisj slot branch i =
          decide (e.2 = 1) := by
  obtain ⟨c, a, j, u, hcarrier, hj, htarget, hsourceE, hzedge, _hvalue⟩ :=
    fullZeroIncoming_source C (fun _ => false) hNpos hN p q slot hslot branch
      hpbranch hqbranch edge hdisj hsource hfinal i hi false
  have hactual : ∃ e : CircuitInputIncidence (fanoutCircuit C),
      slot a j = Sum.inl (Sum.inl e) ∧
        incidenceTarget (fanoutCircuit C) e = i := by
    cases hs : slot a j with
    | inl e =>
        cases he : e with
        | inl e' =>
            refine ⟨e', ?_, ?_⟩
            · simp
            · simpa [powerTarget, paddedTarget, hs, he] using htarget
        | inr d =>
            have hnot : i ∉ (fanoutCircuit C).gates := by
              have hd : d.1.1 = i := by
                simpa [powerTarget, paddedTarget, hs, he] using htarget
              simpa [hd] using d.1.2
            exact (hnot hi).elim
    | inr d =>
        have hcontra : (Sum.inr d.1 : PowerNode C) = Sum.inl i := by
          simp [powerTarget, hs] at htarget
        cases hcontra
  obtain ⟨e, hslotE, htargetE⟩ := hactual
  let v : Fin (RouteDimension C) → ZMod 2 :=
    boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl i))
  let incoming : WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C) :=
    wrappedDeBruijnIncomingEdge (by omega) (by omega) ⟨0, by omega⟩ v false
  let z : ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) :=
    Classical.choose ((fullRouteEdge_bijective C edge hdisj).2 incoming)
  have hzchoose : edge z.1.1 z.1.2 z.2 = incoming :=
    Classical.choose_spec ((fullRouteEdge_bijective C edge hdisj).2 incoming)
  have hzarg : z = ((a, c), ⟨5 * RouteDimension C - 1, by omega⟩) := by
    apply hdisj
    exact hzchoose.trans hzedge.symm
  refine ⟨e, htargetE, ?_⟩
  simp only [fullNodeOrientation, v, incoming, z, hzarg]
  rw [← hj, hslotE]

lemma fullRouteEdgeValue_switch_eq_incoming
    (σ : Fin nVars → Bool)
    (hN : 5 ≤ RouteDimension C)
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (hdisj : Function.Injective (fun z :
        ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2))
    (hsource : ∀ (a : PowerWord C) (b : Bool) (s : Fin (5 * RouteDimension C)),
      (edge a b s).1.1 = s)
    (hstep : ∀ (a : PowerWord C) (b : Bool)
        (s : Fin (5 * RouteDimension C)) (hs : s.1 + 1 < 5 * RouteDimension C),
      wrappedDeBruijnEdgeTarget (by omega) (by omega) (edge a b s) =
        (edge a b ⟨s.1 + 1, by omega⟩).1)
    (switch : Fin (5 * RouteDimension C) →
      (Fin (RouteDimension C) → ZMod 2) → Bool → Bool)
    (htransition : ∀ (a : PowerWord C) (b : Bool)
        (i : Fin (5 * RouteDimension C)) (hi : 0 < i.1),
      switch i (edge a b i).1.2
          (edge a b ⟨i.1 - 1, by omega⟩).2 =
        (edge a b i).2)
    (i : Fin (5 * RouteDimension C)) (hi : 0 < i.1)
    (v : Fin (RouteDimension C) → ZMod 2) (b : Bool) :
    fullRouteEdgeValue C σ edge ((i, v), switch i v b) =
      fullRouteEdgeValue C σ edge
        (wrappedDeBruijnIncomingEdge (by omega) (by omega) i v b) := by
  let prev : Fin (5 * RouteDimension C) := ⟨i.1 - 1, by omega⟩
  let incoming : WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C) :=
    wrappedDeBruijnIncomingEdge (by omega) (by omega) i v b
  obtain ⟨z, hz⟩ := (fullRouteEdge_bijective C edge hdisj).2 incoming
  have hi0 : i.1 ≠ 0 := by omega
  have hsourceIncoming : incoming.1.1 = prev := by
    simp [incoming, prev, wrappedDeBruijnIncomingEdge,
      wrappedDeBruijnIncomingVertex, wrappedDeBruijnLayerPredecessor, hi0]
  have hstage : z.2 = prev := by
    calc
      z.2 = (edge z.1.1 z.1.2 z.2).1.1 :=
        (hsource z.1.1 z.1.2 z.2).symm
      _ = incoming.1.1 := congrArg
        (fun e : WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C) => e.1.1) hz
      _ = prev := hsourceIncoming
  have hprev_lt : prev.1 + 1 < 5 * RouteDimension C := by
    dsimp [prev]
    omega
  have hnext : (⟨prev.1 + 1, hprev_lt⟩ : Fin (5 * RouteDimension C)) = i := by
    apply Fin.ext
    dsimp [prev]
    omega
  have hpacket : edge z.1.1 z.1.2 prev = incoming := by
    rw [← hstage]
    exact hz
  have htarget := hstep z.1.1 z.1.2 prev hprev_lt
  rw [hpacket, wrappedDeBruijnIncomingEdge_target] at htarget
  have hcurrent : (edge z.1.1 z.1.2 i).1 = (i, v) := by
    simpa [hnext] using htarget.symm
  have hbranch : (edge z.1.1 z.1.2 prev).2 = b := by
    rw [hpacket]
    rfl
  have hswitch := htransition z.1.1 z.1.2 i hi
  rw [hbranch, hcurrent] at hswitch
  have hcurrentEdge : edge z.1.1 z.1.2 i = ((i, v), switch i v b) := by
    apply Prod.ext
    · exact hcurrent
    · exact hswitch.symm
  have hvalueCurrent := fullRouteEdgeValue_of_edge C σ edge hdisj
    z.1.1 z.1.2 i
  have hvaluePrevious := fullRouteEdgeValue_of_edge C σ edge hdisj
    z.1.1 z.1.2 prev
  rw [hcurrentEdge] at hvalueCurrent
  rw [hpacket] at hvaluePrevious
  exact hvalueCurrent.trans hvaluePrevious.symm

lemma fullOutgoingEdge_eq_incoming
    (hN : 5 ≤ RouteDimension C)
    (i : Fin (5 * RouteDimension C)) (v : Fin (RouteDimension C) → ZMod 2)
    (b : Bool) :
    ((i, v), b) =
      wrappedDeBruijnIncomingEdge (by omega) (by omega)
        (wrappedDeBruijnLayerSuccessor (by omega) i)
        (wrappedDeBruijnNeighbor (by omega) (by omega) i b v).2 b := by
  let next : Fin (5 * RouteDimension C) :=
    wrappedDeBruijnLayerSuccessor (by omega) i
  let w : Fin (RouteDimension C) → ZMod 2 :=
    (wrappedDeBruijnNeighbor (by omega) (by omega) i b v).2
  let incoming : WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C) :=
    wrappedDeBruijnIncomingEdge (by omega) (by omega) next
      (wrappedDeBruijnNeighbor (by omega) (by omega) i b v).2 b
  have hnext : wrappedDeBruijnLayerPredecessor (by omega) next = i := by
    apply Fin.ext
    dsimp [next, wrappedDeBruijnLayerPredecessor, wrappedDeBruijnLayerSuccessor]
    by_cases hi0 : i.1 = 0
    · have hl : 1 < 5 * RouteDimension C := by omega
      simp [hi0, Nat.mod_eq_of_lt hl]
    · have hi_pos : 0 < i.1 := by omega
      by_cases hilast : i.1 + 1 = 5 * RouteDimension C
      · have hi_last : i.1 = 5 * RouteDimension C - 1 := by omega
        have hmod :
            (5 * RouteDimension C - 1 + 1) % (5 * RouteDimension C) = 0 := by
          rw [Nat.sub_add_cancel (by omega : 1 ≤ 5 * RouteDimension C)]
          exact Nat.mod_self _
        simp [   hi_last, hmod]
      · have hi_lt : i.1 + 1 < 5 * RouteDimension C := by omega
        simp [hi0,    Nat.mod_eq_of_lt hi_lt]
  have htarget :
      wrappedDeBruijnEdgeTarget (by omega) (by omega) ((i, v), b) =
        wrappedDeBruijnEdgeTarget (by omega) (by omega) incoming := by
    rw [wrappedDeBruijnIncomingEdge_target]
    change wrappedDeBruijnNeighbor (by omega) (by omega) i b v =
      (next, (wrappedDeBruijnNeighbor (by omega) (by omega) i b v).2)
    rfl
  have hwordTarget :
      (wrappedDeBruijnNeighbor (by omega) (by omega) i b incoming.1.2).2 =
        (wrappedDeBruijnNeighbor (by omega) (by omega) i b v).2 := by
    have hword := congrArg Prod.snd htarget
    have hbranch : incoming.2 = b := by
      rfl
    simpa [wrappedDeBruijnEdgeTarget, wrappedDeBruijnIncomingEdge,
      wrappedDeBruijnIncomingVertex, incoming, next, hnext, hbranch] using hword.symm
  have hneigh :
      wrappedDeBruijnNeighbor (by omega) (by omega) i b incoming.1.2 =
        wrappedDeBruijnNeighbor (by omega) (by omega) i b v := by
    apply Prod.ext
    · rfl
    · exact hwordTarget
  have hword : incoming.1.2 = v :=
    wrappedDeBruijnNeighbor_injective_of_branch (by omega) (by omega) i b hneigh
  change ((i, v), b) = incoming
  apply Prod.ext
  · apply Prod.ext
    · exact hnext.symm
    · exact hword.symm
  · rfl

set_option maxHeartbeats 800000 in
lemma fullAssignment_route_step
    (hN : 5 ≤ RouteDimension C)
    (A : Fin (5 * RouteDimension C) →
      (Fin (RouteDimension C) → ZMod 2) → (Fin 4 → ZMod 2))
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (switch : Fin (5 * RouteDimension C) →
      (Fin (RouteDimension C) → ZMod 2) → Bool → Bool)
    (hsource : ∀ (a : PowerWord C) (b : Bool) (s : Fin (5 * RouteDimension C)),
      (edge a b s).1.1 = s)
    (hstep : ∀ (a : PowerWord C) (b : Bool)
        (s : Fin (5 * RouteDimension C)) (hs : s.1 + 1 < 5 * RouteDimension C),
      wrappedDeBruijnEdgeTarget (by omega) (by omega) (edge a b s) =
        (edge a b ⟨s.1 + 1, by omega⟩).1)
    (htransition : ∀ (a : PowerWord C) (b : Bool)
        (i : Fin (5 * RouteDimension C)) (hi : 0 < i.1),
      switch i (edge a b i).1.2
          (edge a b ⟨i.1 - 1, by omega⟩).2 =
        (edge a b i).2)
    (hA : ∀ (i : Fin (5 * RouteDimension C))
        (v : Fin (RouteDimension C) → ZMod 2),
      fullEdgeConsistency (A i v)
        (A (wrappedDeBruijnLayerSuccessor (by omega) i) v)
        (A (wrappedDeBruijnLayerSuccessor (by omega) i)
          (wrappedDeBruijnNeighborOne (by omega) i.1 v)))
    (hSwitch : ∀ (i : Fin (5 * RouteDimension C)), 0 < i.1 → ∀
        (v : Fin (RouteDimension C) → ZMod 2),
      paddedSwitchConsistency (switch i v) (A i v))
    (a : PowerWord C) (b : Bool) (s : Fin (5 * RouteDimension C))
    (hs : s.1 + 1 < 5 * RouteDimension C) :
    A (edge a b s).1.1 (edge a b s).1.2
        (paddedOutgoingIndex (edge a b s).2) =
      A (edge a b ⟨s.1 + 1, by omega⟩).1.1
        (edge a b ⟨s.1 + 1, by omega⟩).1.2
        (paddedOutgoingIndex (edge a b ⟨s.1 + 1, by omega⟩).2) := by
  let e := edge a b s
  let en := edge a b ⟨s.1 + 1, by omega⟩
  change A e.1.1 e.1.2 (paddedOutgoingIndex e.2) =
    A en.1.1 en.1.2 (paddedOutgoingIndex en.2)
  have hnext : wrappedDeBruijnLayerSuccessor (by omega) e.1.1 = en.1.1 := by
    apply Fin.ext
    simp only [wrappedDeBruijnLayerSuccessor]
    rw [hsource a b s, hsource a b ⟨s.1 + 1, by omega⟩]
    exact Nat.mod_eq_of_lt hs
  have hword :
      (wrappedDeBruijnNeighbor (by omega) (by omega)
          e.1.1 e.2 e.1.2).2 = en.1.2 := by
    have ht := congrArg
      (fun z : WrappedDeBruijnVertex (RouteDimension C) (5 * RouteDimension C) =>
        z.2) (hstep a b s hs)
    simpa [e, en, wrappedDeBruijnEdgeTarget] using ht
  have hlt : en.1.1.1 < 5 * RouteDimension C := en.1.1.isLt
  let prev : Fin (5 * RouteDimension C) :=
    ⟨en.1.1.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt⟩
  have hprev : prev = s := by
    apply Fin.ext
    have hne : en.1.1.1 = s.1 + 1 := by
      simpa [en] using congrArg Fin.val (hsource a b ⟨s.1 + 1, by omega⟩)
    dsimp [prev]
    omega
  have hbranchprev : (edge a b prev).2 = e.2 := by
    exact congrArg (fun t : Fin (5 * RouteDimension C) => (edge a b t).2) hprev
  have hen_edge : edge a b en.1.1 = en := by
    apply congrArg (edge a b)
    simpa [en] using hsource a b ⟨s.1 + 1, by omega⟩
  have htrans :
      switch en.1.1 en.1.2 e.2 = en.2 := by
    have ht := htransition a b en.1.1 (by
      have hne : en.1.1.1 = s.1 + 1 := by
        simpa [en] using congrArg Fin.val (hsource a b ⟨s.1 + 1, by omega⟩)
      omega)
    have hprev' :
        (edge a b ⟨en.1.1.1 - 1, by omega⟩).2 = (edge a b prev).2 := by
      congr 2
    rw [hen_edge, hprev', hbranchprev] at ht
    exact ht
  cases he : e.2 with
  | false =>
      have hword0 : e.1.2 = en.1.2 := by
        simpa [wrappedDeBruijnNeighbor, wrappedDeBruijnNeighborZero, he] using hword
      have hcons := (hA e.1.1 e.1.2).1
      have hsw := hSwitch en.1.1 (by
        have hne : en.1.1.1 = s.1 + 1 := by
          simpa [en] using congrArg Fin.val (hsource a b ⟨s.1 + 1, by omega⟩)
        omega) en.1.2 false
      have htrans' : switch en.1.1 en.1.2 false = en.2 := by
        simpa [he] using htrans
      rw [hnext] at hcons
      have hcons' :
          A e.1.1 e.1.2 2 = A en.1.1 en.1.2 0 := by
        calc
          A e.1.1 e.1.2 2 = A en.1.1 e.1.2 0 := hcons
          _ = A en.1.1 en.1.2 0 :=
            congrArg (fun w => A en.1.1 w 0) hword0
      rw [htrans'] at hsw
      simpa [paddedOutgoingIndex, paddedIncomingIndex, he] using hcons'.trans hsw.symm
  | true =>
      have hword1 :
          wrappedDeBruijnNeighborOne (by omega) e.1.1.1 e.1.2 = en.1.2 := by
        simpa [wrappedDeBruijnNeighbor, he] using hword
      have hcons := (hA e.1.1 e.1.2).2
      have hsw := hSwitch en.1.1 (by
        have hne : en.1.1.1 = s.1 + 1 := by
          simpa [en] using congrArg Fin.val (hsource a b ⟨s.1 + 1, by omega⟩)
        omega) en.1.2 true
      have htrans' : switch en.1.1 en.1.2 true = en.2 := by
        simpa [he] using htrans
      rw [hnext] at hcons
      have hcons' :
          A e.1.1 e.1.2 3 = A en.1.1 en.1.2 1 := by
        calc
          A e.1.1 e.1.2 3 =
              A en.1.1
                (wrappedDeBruijnNeighborOne (by omega) e.1.1.1 e.1.2) 1 := hcons
          _ = A en.1.1 en.1.2 1 :=
            congrArg (fun w => A en.1.1 w 1) hword1
      rw [htrans'] at hsw
      simpa [paddedOutgoingIndex, paddedIncomingIndex, he] using hcons'.trans hsw.symm

set_option maxHeartbeats 800000 in
lemma fullAssignment_route_endpoint
    (hN : 5 ≤ RouteDimension C)
    (A : Fin (5 * RouteDimension C) →
      (Fin (RouteDimension C) → ZMod 2) → (Fin 4 → ZMod 2))
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (switch : Fin (5 * RouteDimension C) →
      (Fin (RouteDimension C) → ZMod 2) → Bool → Bool)
    (hsource : ∀ (a : PowerWord C) (b : Bool) (s : Fin (5 * RouteDimension C)),
      (edge a b s).1.1 = s)
    (hzeroSource : ∀ (a : PowerWord C) (b : Bool),
      (edge a b ⟨0, by omega⟩).1.2 = boolWordToZMod2 a)
    (hstep : ∀ (a : PowerWord C) (b : Bool)
        (s : Fin (5 * RouteDimension C)) (hs : s.1 + 1 < 5 * RouteDimension C),
      wrappedDeBruijnEdgeTarget (by omega) (by omega) (edge a b s) =
        (edge a b ⟨s.1 + 1, by omega⟩).1)
    (p q : PowerWord C ≃ PowerWord C)
    (hfinal : ∀ (a : PowerWord C) (b : Bool),
      wrappedDeBruijnEdgeTarget (by omega) (by omega)
          (edge a b ⟨5 * RouteDimension C - 1, by omega⟩) =
        (⟨0, by omega⟩,
          boolWordToZMod2 (if b then q a else p a)))
    (htransition : ∀ (a : PowerWord C) (b : Bool)
        (i : Fin (5 * RouteDimension C)) (hi : 0 < i.1),
      switch i (edge a b i).1.2
          (edge a b ⟨i.1 - 1, by omega⟩).2 =
        (edge a b i).2)
    (hA : ∀ (i : Fin (5 * RouteDimension C))
        (v : Fin (RouteDimension C) → ZMod 2),
      fullEdgeConsistency (A i v)
        (A (wrappedDeBruijnLayerSuccessor (by omega) i) v)
        (A (wrappedDeBruijnLayerSuccessor (by omega) i)
          (wrappedDeBruijnNeighborOne (by omega) i.1 v)))
    (hSwitch : ∀ (i : Fin (5 * RouteDimension C)), 0 < i.1 → ∀
        (v : Fin (RouteDimension C) → ZMod 2),
      paddedSwitchConsistency (switch i v) (A i v))
    (a : PowerWord C) (b : Bool) :
    A ⟨0, by omega⟩ (boolWordToZMod2 a)
        (paddedOutgoingIndex (edge a b ⟨0, by omega⟩).2) =
      A ⟨0, by omega⟩
        (boolWordToZMod2 (if b then q a else p a))
        (paddedIncomingIndex (edge a b ⟨5 * RouteDimension C - 1, by omega⟩).2) := by
  let zero : Fin (5 * RouteDimension C) := ⟨0, by omega⟩
  let last : Fin (5 * RouteDimension C) :=
    ⟨5 * RouteDimension C - 1, by omega⟩
  have hiter : ∀ k : Nat, ∀ hk : k < 5 * RouteDimension C,
      A (edge a b zero).1.1 (edge a b zero).1.2
          (paddedOutgoingIndex (edge a b zero).2) =
        A (edge a b ⟨k, hk⟩).1.1 (edge a b ⟨k, hk⟩).1.2
          (paddedOutgoingIndex (edge a b ⟨k, hk⟩).2) := by
    intro k
    induction k with
    | zero =>
        intro hk
        rfl
    | succ k ih =>
        intro hk
        have hklt : k < 5 * RouteDimension C := by omega
        have hprev := ih hklt
        have hnext := fullAssignment_route_step C hN A edge switch hsource hstep
          htransition hA hSwitch a b ⟨k, hklt⟩ hk
        calc
          A (edge a b zero).1.1 (edge a b zero).1.2
              (paddedOutgoingIndex (edge a b zero).2) =
              A (edge a b ⟨k, hklt⟩).1.1 (edge a b ⟨k, hklt⟩).1.2
                (paddedOutgoingIndex (edge a b ⟨k, hklt⟩).2) := hprev
          _ = A (edge a b ⟨k + 1, hk⟩).1.1
                (edge a b ⟨k + 1, hk⟩).1.2
                (paddedOutgoingIndex (edge a b ⟨k + 1, hk⟩).2) := by
            simpa using hnext
  have hroute := hiter (5 * RouteDimension C - 1) (by omega)
  have hlast_succ :
      wrappedDeBruijnLayerSuccessor (by omega) last = zero := by
    apply Fin.ext
    dsimp [last, zero, wrappedDeBruijnLayerSuccessor]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 5 * RouteDimension C)]
    exact Nat.mod_self _
  have hzero_word : (edge a b zero).1.2 = boolWordToZMod2 a := by
    exact hzeroSource a b
  have hword_final :
      (wrappedDeBruijnNeighbor (by omega) (by omega)
        last (edge a b last).2 (edge a b last).1.2).2 =
        boolWordToZMod2 (if b then q a else p a) := by
    have hsnd := congrArg Prod.snd (hfinal a b)
    simpa [last, wrappedDeBruijnEdgeTarget, hsource] using hsnd
  cases hc : (edge a b last).2 with
  | false =>
      have hword_final_false :
          (edge a b last).1.2 =
            boolWordToZMod2 (if b then q a else p a) := by
        simpa [hc, wrappedDeBruijnNeighbor,
          wrappedDeBruijnNeighborZero] using hword_final
      have hcons := (hA last (edge a b last).1.2).1
      rw [hlast_succ] at hcons
      have hcons' :
          A (edge a b last).1.1 (edge a b last).1.2 2 =
            A zero (boolWordToZMod2 (if b then q a else p a)) 0 := by
        rw [hsource a b last]
        calc
          A last (edge a b last).1.2 2 =
              A zero (edge a b last).1.2 0 := hcons
          _ = A zero (boolWordToZMod2 (if b then q a else p a)) 0 :=
            congrArg (fun w => A zero w 0) hword_final_false
      rw [hzero_word] at hroute
      have hroute_last :
          A (edge a b zero).1.1 (boolWordToZMod2 a)
              (paddedOutgoingIndex (edge a b zero).2) =
            A (edge a b last).1.1 (edge a b last).1.2 2 := by
        simpa [last, hc, paddedOutgoingIndex] using hroute
      simpa [zero, last, hc, paddedOutgoingIndex, paddedIncomingIndex, hsource] using
        hroute_last.trans hcons'
  | true =>
      have hword_final_true :
          wrappedDeBruijnNeighborOne (by omega) last.1 (edge a b last).1.2 =
            boolWordToZMod2 (if b then q a else p a) := by
        simpa [hc, wrappedDeBruijnNeighbor] using hword_final
      have hcons := (hA last (edge a b last).1.2).2
      rw [hlast_succ] at hcons
      have hcons' :
          A (edge a b last).1.1 (edge a b last).1.2 3 =
            A zero (boolWordToZMod2 (if b then q a else p a)) 1 := by
        rw [hsource a b last]
        calc
          A last (edge a b last).1.2 3 =
              A zero
                (wrappedDeBruijnNeighborOne (by omega) last.1
                  (edge a b last).1.2) 1 := hcons
          _ = A zero (boolWordToZMod2 (if b then q a else p a)) 1 :=
            congrArg (fun w => A zero w 1) hword_final_true
      rw [hzero_word] at hroute
      have hroute_last :
          A (edge a b zero).1.1 (boolWordToZMod2 a)
              (paddedOutgoingIndex (edge a b zero).2) =
            A (edge a b last).1.1 (edge a b last).1.2 3 := by
        simpa [last, hc, paddedOutgoingIndex] using hroute
      simpa [zero, last, hc, paddedOutgoingIndex, paddedIncomingIndex, hsource] using
        hroute_last.trans hcons'

/-- The assignment table for the assignment `σ`: at layer `i` and word `v`, entries `0` and `1`
are the values on the two incoming edges and entries `2` and `3` the values on the two outgoing
edges, each computed by `fullRouteEdgeValue`. -/
noncomputable def fullAssignmentTable
    (σ : Fin nVars → Bool)
    (hN : 5 ≤ RouteDimension C)
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C)) :
    Fin (5 * RouteDimension C) →
      (Fin (RouteDimension C) → ZMod 2) → (Fin 4 → ZMod 2) :=
  fun i v k =>
    if k = 0 then
      boolToZMod2 (fullRouteEdgeValue C σ edge
        (wrappedDeBruijnIncomingEdge (by omega) (by omega) i v false))
    else if k = 1 then
      boolToZMod2 (fullRouteEdgeValue C σ edge
        (wrappedDeBruijnIncomingEdge (by omega) (by omega) i v true))
    else if k = 2 then
      boolToZMod2 (fullRouteEdgeValue C σ edge ((i, v), false))
    else
      boolToZMod2 (fullRouteEdgeValue C σ edge ((i, v), true))

set_option maxHeartbeats 800000 in
lemma fullAssignmentTable_edge_consistency
    (σ : Fin nVars → Bool)
    (hN : 5 ≤ RouteDimension C)
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (i : Fin (5 * RouteDimension C)) (v : Fin (RouteDimension C) → ZMod 2) :
    fullEdgeConsistency
      (fullAssignmentTable C σ hN edge i v)
      (fullAssignmentTable C σ hN edge
        (wrappedDeBruijnLayerSuccessor (by omega) i) v)
      (fullAssignmentTable C σ hN edge
        (wrappedDeBruijnLayerSuccessor (by omega) i)
        (wrappedDeBruijnNeighborOne (by omega) i.1 v)) := by
  constructor
  · simpa [fullAssignmentTable, fullEdgeConsistency, wrappedDeBruijnNeighbor,
      wrappedDeBruijnNeighborZero] using
      congrArg boolToZMod2 (congrArg (fullRouteEdgeValue C σ edge)
        (fullOutgoingEdge_eq_incoming C hN i v false))
  · simpa [fullAssignmentTable, fullEdgeConsistency, wrappedDeBruijnNeighbor,
      wrappedDeBruijnNeighborOne] using
      congrArg boolToZMod2 (congrArg (fullRouteEdgeValue C σ edge)
        (fullOutgoingEdge_eq_incoming C hN i v true))

lemma fullAssignmentTable_zero_outgoing
    (σ : Fin nVars → Bool)
    (hN : 5 ≤ RouteDimension C)
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (hdisj : Function.Injective (fun z :
        ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2))
    (hsource : ∀ (a : PowerWord C) (b : Bool) (s : Fin (5 * RouteDimension C)),
      (edge a b s).1.1 = s)
    (hzeroSource : ∀ (a : PowerWord C) (b : Bool),
      (edge a b ⟨0, by omega⟩).1.2 = boolWordToZMod2 a)
    (a : PowerWord C) (b : Bool) :
    fullAssignmentTable C σ hN edge ⟨0, by omega⟩
        (boolWordToZMod2 a) (if b then 3 else 2) =
      boolToZMod2 (fullPacketValue C σ a) := by
  cases b with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      simp [fullAssignmentTable]
      rw [fullZeroEdgeValue C σ hN edge hdisj hsource hzeroSource]
  | true =>
      simp [fullAssignmentTable]
      rw [fullZeroEdgeValue C σ hN edge hdisj hsource hzeroSource]

set_option maxHeartbeats 800000 in
lemma fullZeroGateLegal
    (σ : Fin nVars → Bool)
    (houtput : (fanoutCircuit C).eval σ (fanoutCircuit C).output = true)
    (hNpos : 0 < RouteDimension C) (hN : 5 ≤ RouteDimension C)
    (p q : PowerWord C ≃ PowerWord C)
    (slot : PowerWord C → Fin 2 → PowerIncidence C)
    (hslot : ∀ a j, powerSource C (slot a j) =
      (powerNodeWordEquiv C).symm a)
    (hslot_inj : Function.Injective (fun z : PowerWord C × Fin 2 =>
      slot z.1 z.2))
    (branch : PowerWord C → Fin 2)
    (hpbranch : ∀ a, powerTarget C (slot a (branch a)) =
      (powerNodeWordEquiv C).symm (p a))
    (hqbranch : ∀ a, powerTarget C
      (slot a (routingDemandOtherBranch (branch a))) =
      (powerNodeWordEquiv C).symm (q a))
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (hdisj : Function.Injective (fun z :
        ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2))
    (hsource : ∀ (a : PowerWord C) (b : Bool) (s : Fin (5 * RouteDimension C)),
      (edge a b s).1.1 = s)
    (hzeroSource : ∀ (a : PowerWord C) (b : Bool),
      (edge a b ⟨0, by omega⟩).1.2 = boolWordToZMod2 a)
    (hfinal : ∀ (a : PowerWord C) (b : Bool),
      wrappedDeBruijnEdgeTarget (by omega) (by omega)
        (edge a b ⟨5 * RouteDimension C - 1, by omega⟩) =
        (⟨0, by omega⟩,
          boolWordToZMod2 (if b then q a else p a)))
    (a : PowerWord C) :
    paddedFourGateLegal
      (fullGateOfWord C (fullNodeOrientation C hN edge hdisj slot branch) a)
      (fullAssignmentTable C σ hN edge ⟨0, by omega⟩
        (boolWordToZMod2 a))
      (fullAssignmentTable C σ hN edge
        (wrappedDeBruijnLayerSuccessor (by omega) ⟨0, by omega⟩)
        (boolWordToZMod2 a))
      (fullAssignmentTable C σ hN edge
        (wrappedDeBruijnLayerSuccessor (by omega) ⟨0, by omega⟩)
        (wrappedDeBruijnNeighborOne (by omega) 0 (boolWordToZMod2 a))) := by
  have hedge := fullAssignmentTable_edge_consistency C σ hN edge
    ⟨0, by omega⟩ (boolWordToZMod2 a)
  cases hn : (powerNodeWordEquiv C).symm a with
  | inr d =>
      unfold paddedFourGateLegal
      constructor
      · exact hedge
      simp [ fullGateOfWord, hn]
      constructor
      · simpa [fullPacketValue, boolToZMod2, hn] using
          (fullAssignmentTable_zero_outgoing C σ hN edge hdisj hsource
            hzeroSource a false)
      · simpa [fullPacketValue, boolToZMod2, hn] using
          (fullAssignmentTable_zero_outgoing C σ hN edge hdisj hsource
            hzeroSource a true)
  | inl k =>
      unfold paddedFourGateLegal
      constructor
      · exact hedge
      have ha : a = powerNodeWordEquiv C (Sum.inl k) := by
        rw [← (powerNodeWordEquiv C).apply_symm_apply a, hn]
      rw [ha]
      simp [fullGateOfWord]
      have h2 := fullAssignmentTable_zero_outgoing C σ hN edge hdisj hsource
        hzeroSource (powerNodeWordEquiv C (Sum.inl k)) false
      have h3 := fullAssignmentTable_zero_outgoing C σ hN edge hdisj hsource
        hzeroSource (powerNodeWordEquiv C (Sum.inl k)) true
      norm_num at h2 h3
      cases hkind : expandedNode C k with
      | var x =>
          simp [paddedNodeConsistency, paddedNodeKind, hkind]
          rw [h2, h3]
      | const b =>
          simp [paddedNodeConsistency, paddedNodeKind, hkind]
          rw [h2, h3]
          have hnode : (fanoutCircuit C).node k = NodeKind.const b := by
            simpa [fanoutCircuit] using hkind
          rw [fullPacketValue]
          simp [hnode]
      | gate label l r =>
          have hi_gate : k ∈ (fanoutCircuit C).gates := by
            simp only [fanoutCircuit, expandedGates, Finset.mem_filter,
              Finset.mem_univ, true_and]
            simp [isGate, hkind]
          obtain ⟨c0, a0, j0, u0, hend0, hj0, ht0, hs0, heq0, hv0⟩ :=
            fullZeroIncoming_source C σ hNpos hN p q slot hslot branch
              hpbranch hqbranch edge hdisj hsource hfinal k hi_gate false
          obtain ⟨c1, a1, j1, u1, hend1, hj1, ht1, hs1, heq1, hv1⟩ :=
            fullZeroIncoming_source C σ hNpos hN p q slot hslot branch
              hpbranch hqbranch edge hdisj hsource hfinal k hi_gate true
          have hactual : ∀ (aa : PowerWord C) (jj : Fin 2),
              powerTarget C (slot aa jj) = Sum.inl k →
                ∃ e : CircuitInputIncidence (fanoutCircuit C),
                  slot aa jj = Sum.inl (Sum.inl e) ∧
                    incidenceTarget (fanoutCircuit C) e = k := by
            intro aa jj htarget
            cases hs : slot aa jj with
            | inl e =>
                cases he : e with
                | inl e' =>
                    refine ⟨e', ?_, ?_⟩
                    · simp
                    · simpa [powerTarget, paddedTarget, hs, he] using htarget
                | inr d =>
                    have hnot : k ∉ (fanoutCircuit C).gates := by
                      have hd : d.1.1 = k := by
                        simpa [powerTarget, paddedTarget, hs, he] using htarget
                      simpa [hd] using d.1.2
                    exact (hnot hi_gate).elim
            | inr d =>
                have hcontra : (Sum.inr d.1 : PowerNode C) = Sum.inl k := by
                  simp [powerTarget, hs] at htarget
                cases hcontra
          obtain ⟨e0, hslot0, htarget0⟩ := hactual a0 j0 ht0
          obtain ⟨e1, hslot1, htarget1⟩ := hactual a1 j1 ht1
          have hslot_ne : slot a0 j0 ≠ slot a1 j1 := by
            intro hsame
            have hpair := hslot_inj (show
              (fun z : PowerWord C × Fin 2 => slot z.1 z.2) (a0, j0) =
                (fun z : PowerWord C × Fin 2 => slot z.1 z.2) (a1, j1) from hsame)
            have ha01 : a0 = a1 := congrArg Prod.fst hpair
            have hj01 : j0 = j1 := congrArg Prod.snd hpair
            subst a1
            subst j1
            cases hc0 : c0 <;> cases hc1 : c1
            · have hpacket :
                  wrappedDeBruijnIncomingEdge (by omega) (by omega) ⟨0, by omega⟩
                      (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl k))) false ≠
                wrappedDeBruijnIncomingEdge (by omega) (by omega) ⟨0, by omega⟩
                      (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl k))) true := by
                  intro h
                  have hb : false = true := by
                    simpa [wrappedDeBruijnIncomingEdge] using congrArg Prod.snd h
                  cases hb
              have hsameEdge : edge a0 c0 ⟨5 * RouteDimension C - 1, by omega⟩ =
                  edge a0 c1 ⟨5 * RouteDimension C - 1, by omega⟩ := by
                rw [hc0, hc1]
              have hinEq := heq0.symm.trans (hsameEdge.trans heq1)
              have hb : false = true := by
                simpa [wrappedDeBruijnIncomingEdge] using congrArg Prod.snd hinEq
              cases hb
            · have hjfalse : j0 = branch a0 := by simpa [hc0] using hj0
              have hjtrue : j0 = routingDemandOtherBranch (branch a0) := by
                simpa [hc1] using hj1
              exact (routingDemandOtherBranch_ne _
                (hjfalse.symm.trans hjtrue).symm).elim
            · have hjtrue : j0 = routingDemandOtherBranch (branch a0) := by
                simpa [hc0] using hj0
              have hjfalse : j0 = branch a0 := by simpa [hc1] using hj1
              exact (routingDemandOtherBranch_ne _
                (hjtrue.symm.trans hjfalse)).elim
            · have hpacket :
                  wrappedDeBruijnIncomingEdge (by omega) (by omega) ⟨0, by omega⟩
                      (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl k))) false ≠
                wrappedDeBruijnIncomingEdge (by omega) (by omega) ⟨0, by omega⟩
                      (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl k))) true := by
                  intro h
                  have hb : false = true := by
                    simpa [wrappedDeBruijnIncomingEdge] using congrArg Prod.snd h
                  cases hb
              have hsameEdge : edge a0 c0 ⟨5 * RouteDimension C - 1, by omega⟩ =
                  edge a0 c1 ⟨5 * RouteDimension C - 1, by omega⟩ := by
                rw [hc0, hc1]
              have hinEq := heq0.symm.trans (hsameEdge.trans heq1)
              have hb : false = true := by
                simpa [wrappedDeBruijnIncomingEdge] using congrArg Prod.snd hinEq
              cases hb
          have he_ne : e0 ≠ e1 := by
            intro he
            apply hslot_ne
            rw [hslot0, hslot1, he]
          have hbit_ne : e0.2 ≠ e1.2 := by
            intro hbit
            apply he_ne
            apply Prod.ext
            · apply Subtype.ext
              exact htarget0.trans htarget1.symm
            · exact hbit
          have hsource0 : powerSource C (slot a0 j0) =
              Sum.inl (incidenceSource (fanoutCircuit C) e0) := by
            rw [hslot0]
            simp [powerSource, paddedSource]
          have hsource1 : powerSource C (slot a1 j1) =
              Sum.inl (incidenceSource (fanoutCircuit C) e1) := by
            rw [hslot1]
            simp [powerSource, paddedSource]
          have hu0 : u0 = incidenceSource (fanoutCircuit C) e0 := by
            apply Sum.inl.inj
            exact hs0.symm.trans hsource0
          have hu1 : u1 = incidenceSource (fanoutCircuit C) e1 := by
            apply Sum.inl.inj
            exact hs1.symm.trans hsource1
          simp [paddedNodeConsistency, paddedNodeKind, hkind]
          have hslot0_selected : slot a0
              (if c0 then routingDemandOtherBranch (branch a0) else branch a0) =
              Sum.inl (Sum.inl e0) := by
            simpa [hj0] using hslot0
          have horient0 :
              fullNodeOrientation C hN edge hdisj slot branch k = decide (e0.2 = 1) := by
            let incoming0 : WrappedDeBruijnEdge (RouteDimension C)
                (5 * RouteDimension C) :=
              wrappedDeBruijnIncomingEdge (by omega) (by omega) ⟨0, by omega⟩
                (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl k))) false
            let z0 : ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) :=
              Classical.choose ((fullRouteEdge_bijective C edge hdisj).2 incoming0)
            have hzchoose0 : edge z0.1.1 z0.1.2 z0.2 = incoming0 :=
              Classical.choose_spec ((fullRouteEdge_bijective C edge hdisj).2 incoming0)
            have hzarg0 : z0 = ((a0, c0), ⟨5 * RouteDimension C - 1, by omega⟩) := by
              apply hdisj
              exact hzchoose0.trans (by simpa [incoming0] using heq0.symm)
            simp only [fullNodeOrientation, incoming0, z0, hzarg0]
            rw [← hj0, hslot0]
          have hin0 :
              fullAssignmentTable C σ hN edge ⟨0, by omega⟩
                  (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl k))) 0 =
                boolToZMod2 ((fanoutCircuit C).eval σ u0) := by
            simpa [fullAssignmentTable] using congrArg boolToZMod2 hv0
          have hin1 :
              fullAssignmentTable C σ hN edge ⟨0, by omega⟩
                  (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl k))) 1 =
                boolToZMod2 ((fanoutCircuit C).eval σ u1) := by
            simpa [fullAssignmentTable] using congrArg boolToZMod2 hv1
          have hpval : fullPacketValue C σ
              (powerNodeWordEquiv C (Sum.inl k)) =
                (fanoutCircuit C).eval σ k := by
            simp [fullPacketValue]
          have hnode : (fanoutCircuit C).node k = NodeKind.gate label l r := by
            simpa [fanoutCircuit] using hkind
          have he0bit : e0.2 = 0 ∨ e0.2 = 1 := by omega
          rcases he0bit with he0bit | he0bit
          · have he1bit : e1.2 = 1 := by omega
            have hs0node : incidenceSource (fanoutCircuit C) e0 = l := by
              change e0.1.1 = k at htarget0
              unfold incidenceSource
              rw [htarget0, hnode]
              simp [he0bit]
              rfl
            have hs1node : incidenceSource (fanoutCircuit C) e1 = r := by
              change e1.1.1 = k at htarget1
              unfold incidenceSource
              rw [htarget1, hnode]
              simp [he1bit]
              rfl
            have hin0' := hin0
            have hin1' := hin1
            rw [hu0, hs0node] at hin0'
            rw [hu1, hs1node] at hin1'
            rw [horient0, he0bit]
            constructor
            · rw [h2, hpval, Circuit.eval_gate (C := fanoutCircuit C) (σ := σ) hnode]
              constructor
              · norm_num [hin0', hin1', zmodTwoToBool, boolToZMod2, GateLabel.eval]; rfl
              · rw [h3, hpval, Circuit.eval_gate (C := fanoutCircuit C) (σ := σ) hnode]
                norm_num [hin0', hin1', zmodTwoToBool, boolToZMod2, GateLabel.eval]; rfl
            · intro hk
              constructor
              · rw [h2, hpval, hk]
                simpa [boolToZMod2] using houtput
              · rw [h3, hpval, hk]
                simpa [boolToZMod2] using houtput
          · have he1bit : e1.2 = 0 := by omega
            have hs0node : incidenceSource (fanoutCircuit C) e0 = r := by
              change e0.1.1 = k at htarget0
              unfold incidenceSource
              rw [htarget0, hnode]
              simp [he0bit]
              rfl
            have hs1node : incidenceSource (fanoutCircuit C) e1 = l := by
              change e1.1.1 = k at htarget1
              unfold incidenceSource
              rw [htarget1, hnode]
              simp [he1bit]
              rfl
            have hin0' := hin0
            have hin1' := hin1
            rw [hu0, hs0node] at hin0'
            rw [hu1, hs1node] at hin1'
            rw [horient0, he0bit]
            constructor
            · rw [h2, hpval, Circuit.eval_gate (C := fanoutCircuit C) (σ := σ) hnode]
              constructor
              · norm_num [hin0', hin1', zmodTwoToBool, boolToZMod2, GateLabel.eval]; rfl
              · rw [h3, hpval, Circuit.eval_gate (C := fanoutCircuit C) (σ := σ) hnode]
                norm_num [hin0', hin1', zmodTwoToBool, boolToZMod2, GateLabel.eval]; rfl
            · intro hk
              constructor
              · rw [h2, hpval, hk]
                simpa [boolToZMod2] using houtput
              · rw [h3, hpval, hk]
                simpa [boolToZMod2] using houtput

/-- `fullAssignmentTable` indexed by Structured-CktSAT blocks (`m = 1`). -/
noncomputable def fullAssignmentTableBlock
    (σ : Fin nVars → Bool)
    (hN : 5 ≤ RouteDimension C)
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C)) :
    Fin (5 * RouteDimension C) →
      (Fin (1 * RouteDimension C) → ZMod 2) → (Fin 4 → ZMod 2) :=
  fun i v => fullAssignmentTable C σ hN edge i (fullBlockToWord C v)

lemma fullAssignmentTableBlock_edge_consistency
    (σ : Fin nVars → Bool)
    (hNpos : 0 < RouteDimension C) (hN : 5 ≤ RouteDimension C)
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (i : Fin (5 * RouteDimension C))
    (v : Fin (1 * RouteDimension C) → ZMod 2) :
    fullEdgeConsistency
      (fullAssignmentTableBlock C σ hN edge i v)
      (fullAssignmentTableBlock C σ hN edge
        (wrappedDeBruijnLayerSuccessor (by omega) i) v)
      (fullAssignmentTableBlock C σ hN edge
        (wrappedDeBruijnLayerSuccessor (by omega) i)
        (wrappedDeBruijnNeighborOne (by omega) i.1 v)) := by
  have hword := fullAssignmentTable_edge_consistency C σ hN edge i
    (fullBlockToWord C v)
  simpa [fullAssignmentTableBlock, fullBlockToWord_neighborOne C hNpos i.1 v] using hword

lemma fullAssignmentTable_switch_consistency
    (σ : Fin nVars → Bool)
    (hN : 5 ≤ RouteDimension C)
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (hdisj : Function.Injective (fun z :
        ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2))
    (hsource : ∀ (a : PowerWord C) (b : Bool) (s : Fin (5 * RouteDimension C)),
      (edge a b s).1.1 = s)
    (hstep : ∀ (a : PowerWord C) (b : Bool)
        (s : Fin (5 * RouteDimension C)) (hs : s.1 + 1 < 5 * RouteDimension C),
      wrappedDeBruijnEdgeTarget (by omega) (by omega) (edge a b s) =
        (edge a b ⟨s.1 + 1, by omega⟩).1)
    (switch : Fin (5 * RouteDimension C) →
      (Fin (RouteDimension C) → ZMod 2) → Bool → Bool)
    (htransition : ∀ (a : PowerWord C) (b : Bool)
        (i : Fin (5 * RouteDimension C)) (hi : 0 < i.1),
      switch i (edge a b i).1.2
          (edge a b ⟨i.1 - 1, by omega⟩).2 =
        (edge a b i).2)
    (i : Fin (5 * RouteDimension C)) (hi : 0 < i.1)
    (v : Fin (RouteDimension C) → ZMod 2) :
    paddedSwitchConsistency (switch i v)
      (fullAssignmentTable C σ hN edge i v) := by
  intro b
  have hvalue := congrArg boolToZMod2
    (fullRouteEdgeValue_switch_eq_incoming C σ hN edge hdisj hsource hstep
      switch htransition i hi v b)
  cases b with
  | false =>
      cases hs : switch i v false <;>
        simpa [paddedSwitchConsistency, paddedIncomingIndex, paddedOutgoingIndex,
          fullAssignmentTable, hs] using hvalue
  | true =>
      cases hs : switch i v true <;>
        simpa [paddedSwitchConsistency, paddedIncomingIndex, paddedOutgoingIndex,
          fullAssignmentTable, hs] using hvalue

/-- `fullGateTable` indexed by Structured-CktSAT blocks (`m = 1`). -/
noncomputable def fullGateTableBlock
    (hNpos : 0 < RouteDimension C)
    (orientation : Fin (Fintype.card (ExpandedNode C)) → Bool)
    (switch : Fin (5 * RouteDimension C) →
      (Fin (RouteDimension C) → ZMod 2) → Bool → Bool) :
    Fin (5 * RouteDimension C) →
      (Fin (1 * RouteDimension C) → ZMod 2) → PaddedGateOf C :=
  fun i v => fullGateTable C hNpos orientation switch i (fullBlockToWord C v)

lemma fullGateTableBlock_zero
    (hNpos : 0 < RouteDimension C)
    (orientation : Fin (Fintype.card (ExpandedNode C)) → Bool)
    (switch : Fin (5 * RouteDimension C) →
      (Fin (RouteDimension C) → ZMod 2) → Bool → Bool)
    (v : Fin (1 * RouteDimension C) → ZMod 2) :
    fullGateTableBlock C hNpos orientation switch ⟨0, by omega⟩ v =
      fullGateOfWord C orientation
        (fullZmodWordToBool C (fullBlockToWord C v)) := by
  simp [fullGateTableBlock, fullGateTable_zero]

lemma fullGateTableBlock_nonzero
    (hNpos : 0 < RouteDimension C)
    (orientation : Fin (Fintype.card (ExpandedNode C)) → Bool)
    (switch : Fin (5 * RouteDimension C) →
      (Fin (RouteDimension C) → ZMod 2) → Bool → Bool)
    {i : Fin (5 * RouteDimension C)} (hi : i ≠ ⟨0, by omega⟩)
    (v : Fin (1 * RouteDimension C) → ZMod 2) :
    fullGateTableBlock C hNpos orientation switch i v =
      PaddedGate.switch (switch i (fullBlockToWord C v)) := by
  simp [fullGateTableBlock, fullGateTable_nonzero, hi]

/-- Completeness: if `RouteDimension C ≥ 5` and `C` is satisfiable, there are a gate table and an
assignment table that are legal for Structured-CktSAT with `m = 1`, `h = RouteDimension C`,
`l = 5 * h` and the padded four-variable gate rule over `ZMod 2`. -/
theorem exists_fullStructuredCktSat
    (hN : 5 ≤ RouteDimension C) (hC : C.Satisfiable) :
    ∃ gateTable : Fin (5 * RouteDimension C) →
        (Fin (1 * RouteDimension C) → ZMod 2) → PaddedGateOf C,
      ∃ assignmentTable : Fin (5 * RouteDimension C) →
          (Fin (1 * RouteDimension C) → ZMod 2) → (Fin 4 → ZMod 2),
        structuredCktSatLegal (m := 1) (h := RouteDimension C)
          (l := 5 * RouteDimension C)
          (by omega) (by omega) (by omega)
          (paddedFourGateRule (F := ZMod 2))
          gateTable assignmentTable := by
  rcases hC with ⟨σ, houtputC⟩
  have houtput : (fanoutCircuit C).eval σ (fanoutCircuit C).output = true := by
    rw [fanoutCircuit_preserves_function]
    exact houtputC
  rcases exists_powerTwoFanoutSwitch_full C hN with ⟨p, hdata⟩
  rcases hdata with ⟨q, hdata⟩
  rcases hdata with ⟨slot, hdata⟩
  rcases hdata with ⟨hslot, hdata⟩
  rcases hdata with ⟨hslot_inj, hdata⟩
  rcases hdata with ⟨branch, hdata⟩
  rcases hdata with ⟨hpbranch, hdata⟩
  rcases hdata with ⟨hqbranch, hdata⟩
  rcases hdata with ⟨route, hdata⟩
  rcases hdata with ⟨switch, hdata⟩
  rcases hdata with ⟨hroute, hdata⟩
  rcases hdata with ⟨hdisj, hdata⟩
  rcases hdata with ⟨hstep, hdata⟩
  rcases hdata with ⟨hfinal, hdata⟩
  rcases hdata with ⟨hswitch_bij, htransition⟩
  let edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C) :=
    fun a b s => powerTwoFanoutFullEdge C hN route p q a b s
  have hdisjE : Function.Injective (fun z :
      ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2) := by
    simpa [edge, powerTwoFanoutFullEdge] using hdisj
  have hsourceE : ∀ (a : PowerWord C) (b : Bool)
      (s : Fin (5 * RouteDimension C)), (edge a b s).1.1 = s := by
    intro a b s
    simpa [edge] using powerTwoFanoutFullEdge_source_layer C hN route p q a b s
  have hstepE : ∀ (a : PowerWord C) (b : Bool)
      (s : Fin (5 * RouteDimension C)) (hs : s.1 + 1 < 5 * RouteDimension C),
      wrappedDeBruijnEdgeTarget (by omega) (by omega) (edge a b s) =
        (edge a b ⟨s.1 + 1, by omega⟩).1 := by
    intro a b s hs
    simpa [edge, powerTwoFanoutFullEdge] using hstep a b s hs
  have hzeroSourceE : ∀ (a : PowerWord C) (b : Bool),
      (edge a b ⟨0, by omega⟩).1.2 = boolWordToZMod2 a := by
    intro a b
    simpa [edge] using fullEdge_zero_source_word C (by omega) hN route p q a b
  have hfinalE : ∀ (a : PowerWord C) (b : Bool),
      wrappedDeBruijnEdgeTarget (by omega) (by omega)
          (edge a b ⟨5 * RouteDimension C - 1, by omega⟩) =
        (⟨0, by omega⟩, boolWordToZMod2 (if b then q a else p a)) := by
    intro a b
    simpa [edge, powerTwoFanoutFullEdge] using hfinal a b
  have htransitionE : ∀ (a : PowerWord C) (b : Bool)
      (i : Fin (5 * RouteDimension C)) (hi : 0 < i.1),
      switch i (edge a b i).1.2
          (edge a b ⟨i.1 - 1, by omega⟩).2 = (edge a b i).2 := by
    intro a b i hi
    simpa [edge, powerTwoFanoutFullEdge] using htransition a b i hi
  let orientation : Fin (Fintype.card (ExpandedNode C)) → Bool :=
    fullNodeOrientation C hN edge hdisjE slot branch
  refine ⟨fullGateTableBlock C (by omega) orientation switch,
    fullAssignmentTableBlock C σ hN edge, ?_⟩
  intro i v
  have hedge := fullAssignmentTableBlock_edge_consistency C σ (by omega) hN edge i v
  by_cases hi0 : i = ⟨0, by omega⟩
  · subst i
    rw [fullGateTableBlock_zero C (by omega) orientation switch v]
    rw [paddedFourGateRule_eq_zero_iff]
    constructor
    · exact hedge
    · let w : Fin (RouteDimension C) → ZMod 2 := fullBlockToWord C v
      have hw : boolWordToZMod2 (fullZmodWordToBool C w) = w :=
        boolWordToZMod2_fullZmodWordToBool C w
      have hneighbor :
          fullBlockToWord C
              (wrappedDeBruijnNeighborOne (by omega) 0 v) =
            wrappedDeBruijnNeighborOne (by omega) 0 w := by
        exact fullBlockToWord_neighborOne C (by omega) 0 v
      have hzero := fullZeroGateLegal C σ houtput (by omega) hN p q slot hslot hslot_inj
        branch hpbranch hqbranch edge hdisjE hsourceE hzeroSourceE hfinalE
        (fullZmodWordToBool C w)
      simpa [orientation, fullAssignmentTableBlock, w, hw, hneighbor] using hzero.2
  · have hi_ne : i.1 ≠ 0 := by
      intro hi_val
      apply hi0
      apply Fin.ext
      exact hi_val
    have hi : 0 < i.1 := Nat.pos_of_ne_zero hi_ne
    rw [fullGateTableBlock_nonzero C (by omega) orientation switch hi0]
    rw [paddedFourGateRule_eq_zero_iff]
    exact paddedFourGateLegal_switch (switch i (fullBlockToWord C v)) _ _ _
      hedge
        (fullAssignmentTable_switch_consistency C σ hN edge hdisjE hsourceE hstepE
          switch htransitionE i hi (fullBlockToWord C v))

set_option maxHeartbeats 800000 in
/-- Given route data and switch settings, and an assignment `σ` on which the fan-out circuit
outputs `true`, the tables `fullGateTableBlock` and `fullAssignmentTableBlock` are legal. -/
theorem fullStructuredCktSat_forward
    (hN : 5 ≤ RouteDimension C) (hNpos : 0 < RouteDimension C)
    (p q : PowerWord C ≃ PowerWord C)
    (slot : PowerWord C → Fin 2 → PowerIncidence C)
    (hslot : ∀ a j, powerSource C (slot a j) =
      (powerNodeWordEquiv C).symm a)
    (hslot_inj : Function.Injective (fun z : PowerWord C × Fin 2 =>
      slot z.1 z.2))
    (branch : PowerWord C → Fin 2)
    (hpbranch : ∀ a, powerTarget C (slot a (branch a)) =
      (powerNodeWordEquiv C).symm (p a))
    (hqbranch : ∀ a, powerTarget C
      (slot a (routingDemandOtherBranch (branch a))) =
      (powerNodeWordEquiv C).symm (q a))
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (hdisj : Function.Injective (fun z :
        ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2))
    (hsource : ∀ (a : PowerWord C) (b : Bool)
        (s : Fin (5 * RouteDimension C)), (edge a b s).1.1 = s)
    (hzeroSource : ∀ (a : PowerWord C) (b : Bool),
      (edge a b ⟨0, by omega⟩).1.2 = boolWordToZMod2 a)
    (hstep : ∀ (a : PowerWord C) (b : Bool)
        (s : Fin (5 * RouteDimension C)) (hs : s.1 + 1 < 5 * RouteDimension C),
      wrappedDeBruijnEdgeTarget (by omega) (by omega) (edge a b s) =
        (edge a b ⟨s.1 + 1, by omega⟩).1)
    (hfinal : ∀ (a : PowerWord C) (b : Bool),
      wrappedDeBruijnEdgeTarget (by omega) (by omega)
          (edge a b ⟨5 * RouteDimension C - 1, by omega⟩) =
        (⟨0, by omega⟩,
          boolWordToZMod2 (if b then q a else p a)))
    (switch : Fin (5 * RouteDimension C) →
      (Fin (RouteDimension C) → ZMod 2) → Bool → Bool)
    (htransition : ∀ (a : PowerWord C) (b : Bool)
        (i : Fin (5 * RouteDimension C)) (hi : 0 < i.1),
      switch i (edge a b i).1.2
          (edge a b ⟨i.1 - 1, by omega⟩).2 =
        (edge a b i).2)
    (σ : Fin nVars → Bool)
    (houtput : (fanoutCircuit C).eval σ (fanoutCircuit C).output = true) :
    structuredCktSatLegal (m := 1) (h := RouteDimension C)
      (l := 5 * RouteDimension C)
      (by omega) (by omega) (by omega)
      (paddedFourGateRule (F := ZMod 2))
      (fullGateTableBlock C hNpos
        (fullNodeOrientation C hN edge hdisj slot branch) switch)
      (fullAssignmentTableBlock C σ hN edge) := by
  let orientation : Fin (Fintype.card (ExpandedNode C)) → Bool :=
    fullNodeOrientation C hN edge hdisj slot branch
  intro i v
  have hedge := fullAssignmentTableBlock_edge_consistency C σ hNpos hN edge i v
  by_cases hi0 : i = ⟨0, by omega⟩
  · subst i
    rw [fullGateTableBlock_zero C hNpos orientation switch v]
    rw [paddedFourGateRule_eq_zero_iff]
    constructor
    · exact hedge
    · let w : Fin (RouteDimension C) → ZMod 2 := fullBlockToWord C v
      have hw : boolWordToZMod2 (fullZmodWordToBool C w) = w :=
        boolWordToZMod2_fullZmodWordToBool C w
      have hneighbor :
          fullBlockToWord C
              (wrappedDeBruijnNeighborOne (by omega) 0 v) =
            wrappedDeBruijnNeighborOne (by omega) 0 w := by
        exact fullBlockToWord_neighborOne C hNpos 0 v
      have hzero := fullZeroGateLegal C σ houtput hNpos hN p q slot hslot
        hslot_inj branch hpbranch hqbranch edge hdisj hsource hzeroSource
        hfinal (fullZmodWordToBool C w)
      simpa [orientation, fullAssignmentTableBlock, w, hw, hneighbor] using hzero.2
  · have hi_ne : i.1 ≠ 0 := by
      intro hi_val
      apply hi0
      apply Fin.ext
      exact hi_val
    have hi : 0 < i.1 := Nat.pos_of_ne_zero hi_ne
    rw [fullGateTableBlock_nonzero C hNpos orientation switch hi0]
    rw [paddedFourGateRule_eq_zero_iff]
    exact paddedFourGateLegal_switch (switch i (fullBlockToWord C v)) _ _ _
      hedge
      (fullAssignmentTable_switch_consistency C σ hN edge hdisj hsource hstep
        switch htransition i hi (fullBlockToWord C v))

set_option maxHeartbeats 1200000 in
/-- Soundness: for a circuit with one input node per variable, every assignment table that is
legal for the routed gate table `fullGateTableBlock` yields an assignment `σ` with
`C.eval σ C.output = true`, whose value at variable `i` is entry `2` of the table at layer `0`
and the word of the input node of `i`. -/
theorem fullStructuredCktSat_reverse
    (hNF : OneInputNodePerVar C)
    (hN : 5 ≤ RouteDimension C) (hNpos : 0 < RouteDimension C)
    (p q : PowerWord C ≃ PowerWord C)
    (slot : PowerWord C → Fin 2 → PowerIncidence C)
    (hslot : ∀ a j, powerSource C (slot a j) =
      (powerNodeWordEquiv C).symm a)
    (hslot_inj : Function.Injective (fun z : PowerWord C × Fin 2 =>
      slot z.1 z.2))
    (branch : PowerWord C → Fin 2)
    (hpbranch : ∀ a, powerTarget C (slot a (branch a)) =
      (powerNodeWordEquiv C).symm (p a))
    (hqbranch : ∀ a, powerTarget C
      (slot a (routingDemandOtherBranch (branch a))) =
      (powerNodeWordEquiv C).symm (q a))
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (hdisj : Function.Injective (fun z :
        ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2))
    (hsource : ∀ (a : PowerWord C) (b : Bool) (s : Fin (5 * RouteDimension C)),
      (edge a b s).1.1 = s)
    (hzeroSource : ∀ (a : PowerWord C) (b : Bool),
      (edge a b ⟨0, by omega⟩).1.2 = boolWordToZMod2 a)
    (hstep : ∀ (a : PowerWord C) (b : Bool)
        (s : Fin (5 * RouteDimension C)) (hs : s.1 + 1 < 5 * RouteDimension C),
      wrappedDeBruijnEdgeTarget (by omega) (by omega) (edge a b s) =
        (edge a b ⟨s.1 + 1, by omega⟩).1)
    (hfinal : ∀ (a : PowerWord C) (b : Bool),
      wrappedDeBruijnEdgeTarget (by omega) (by omega)
          (edge a b ⟨5 * RouteDimension C - 1, by omega⟩) =
        (⟨0, by omega⟩,
          boolWordToZMod2 (if b then q a else p a)))
    (switch : Fin (5 * RouteDimension C) →
      (Fin (RouteDimension C) → ZMod 2) → Bool → Bool)
    (htransition : ∀ (a : PowerWord C) (b : Bool)
        (i : Fin (5 * RouteDimension C)) (hi : 0 < i.1),
      switch i (edge a b i).1.2
          (edge a b ⟨i.1 - 1, by omega⟩).2 =
        (edge a b i).2)
    (A : Fin (5 * RouteDimension C) →
      (Fin (1 * RouteDimension C) → ZMod 2) → (Fin 4 → ZMod 2))
    (hlegal : structuredCktSatLegal (m := 1) (h := RouteDimension C)
        (l := 5 * RouteDimension C)
        (by omega) (by omega) (by omega)
        (paddedFourGateRule (F := ZMod 2))
        (fullGateTableBlock C hNpos
          (fullNodeOrientation C hN edge hdisj slot branch) switch)
        A) :
    ∃ σ : Fin nVars → Bool, C.eval σ C.output = true ∧
      ∀ i : Fin nVars,
        σ i = zmodTwoToBool
          (A ⟨0, by omega⟩
            (fullWordToBlock C
              (boolWordToZMod2
                (powerNodeWordEquiv C
                  (Sum.inl (expandedEquiv C
                    (Sum.inl (OneInputNodePerVar.varNode hNF i))))))) 2) := by
  let zero : Fin (5 * RouteDimension C) := ⟨0, by omega⟩
  let Aword : Fin (5 * RouteDimension C) →
      (Fin (RouteDimension C) → ZMod 2) → (Fin 4 → ZMod 2) :=
    fun i w => A i (fullWordToBlock C w)
  have hlegalWord : ∀ (i : Fin (5 * RouteDimension C))
      (w : Fin (RouteDimension C) → ZMod 2),
      paddedFourGateLegal
        (fullGateTableBlock C hNpos
          (fullNodeOrientation C hN edge hdisj slot branch) switch i
          (fullWordToBlock C w))
        (A i (fullWordToBlock C w))
        (A (wrappedDeBruijnLayerSuccessor (by omega) i)
          (fullWordToBlock C w))
        (A (wrappedDeBruijnLayerSuccessor (by omega) i)
          (wrappedDeBruijnNeighborOne (by omega) i.1
            (fullWordToBlock C w))) := by
    intro i w
    have h := hlegal i (fullWordToBlock C w)
    rw [paddedFourGateRule_eq_zero_iff] at h
    simpa [structuredCktSatLegal] using h
  have hneighborBlock : ∀ (i : Fin (5 * RouteDimension C))
      (w : Fin (RouteDimension C) → ZMod 2),
      wrappedDeBruijnNeighborOne (by omega) i.1 (fullWordToBlock C w) =
        fullWordToBlock C
          (wrappedDeBruijnNeighborOne (by omega) i.1 w) := by
    intro i w
    have h := fullBlockToWord_neighborOne C hNpos i.1 (fullWordToBlock C w)
    have h' := congrArg (fullWordToBlock C) h
    simpa [fullBlockToWord_fullWordToBlock,
      fullWordToBlock_fullBlockToWord] using h'
  have hEdge : ∀ (i : Fin (5 * RouteDimension C))
      (w : Fin (RouteDimension C) → ZMod 2),
      fullEdgeConsistency (Aword i w)
        (Aword (wrappedDeBruijnLayerSuccessor (by omega) i) w)
        (Aword (wrappedDeBruijnLayerSuccessor (by omega) i)
          (wrappedDeBruijnNeighborOne (by omega) i.1 w)) := by
    intro i w
    have h := (hlegalWord i w).1
    rw [hneighborBlock i w] at h
    simpa [Aword, fullEdgeConsistency, paddedEdgeConsistency] using h
  have hSwitchA : ∀ (i : Fin (5 * RouteDimension C)), 0 < i.1 → ∀
      (w : Fin (RouteDimension C) → ZMod 2),
      paddedSwitchConsistency (switch i w) (Aword i w) := by
    intro i hi w
    have h := (hlegalWord i w).2
    have hgate := fullGateTableBlock_nonzero C hNpos
      (fullNodeOrientation C hN edge hdisj slot branch) switch
      (by
        intro hzero
        have hzero' : i.1 = 0 := by
          simpa [zero] using congrArg Fin.val hzero
        omega) (fullWordToBlock C w)
    rw [hgate] at h
    simpa [Aword, fullBlockToWord_fullWordToBlock C w] using h
  have hzeroSame : ∀ (z : PowerNode C),
      Aword zero (boolWordToZMod2 (powerNodeWordEquiv C z)) 2 =
        Aword zero (boolWordToZMod2 (powerNodeWordEquiv C z)) 3 := by
    intro z
    change A zero (fullWordToBlock C (boolWordToZMod2 (powerNodeWordEquiv C z))) 2 =
      A zero (fullWordToBlock C (boolWordToZMod2 (powerNodeWordEquiv C z))) 3
    let w : Fin (RouteDimension C) → ZMod 2 :=
      boolWordToZMod2 (powerNodeWordEquiv C z)
    have hw : fullZmodWordToBool C w = powerNodeWordEquiv C z := by
      funext q
      cases hq : (powerNodeWordEquiv C z) q <;>
        simp [w, fullZmodWordToBool, zmodTwoToBool, boolWordToZMod2,
          boolToZMod2, hq]
    have h := (hlegalWord zero w).2
    have hgate := fullGateTableBlock_zero C hNpos
      (fullNodeOrientation C hN edge hdisj slot branch) switch
      (fullWordToBlock C w)
    rw [hgate] at h
    have hblock : fullBlockToWord C (fullWordToBlock C w) = w :=
      fullBlockToWord_fullWordToBlock C w
    cases hz : z with
    | inl k =>
        have hnode : (fullGateOfWord C
            (fullNodeOrientation C hN edge hdisj slot branch)
            (powerNodeWordEquiv C (Sum.inl k))) =
            PaddedGate.node
              (paddedNodeKind C k
                (fullNodeOrientation C hN edge hdisj slot branch k)) := by
          simp [fullGateOfWord]
        rw [hblock, hw, hz, hnode] at h
        cases hkind : expandedNode C k with
        | var x =>
            have hsame : A zero (fullWordToBlock C w) 2 =
                A zero (fullWordToBlock C w) 3 := by
              simpa [paddedNodeConsistency, paddedNodeKind, GateLabel.eval, hkind] using h
            simpa [w, hz] using hsame
        | const b =>
            have hsame : A zero (fullWordToBlock C w) 2 =
                A zero (fullWordToBlock C w) 3 := by
              have hc := (show A zero (fullWordToBlock C w) 2 =
                  boolToZMod2 b ∧ A zero (fullWordToBlock C w) 3 =
                  boolToZMod2 b by
                simpa [paddedNodeConsistency, paddedNodeKind, GateLabel.eval, hkind] using h)
              exact hc.1.trans hc.2.symm
            simpa [w, hz] using hsame
        | gate label l r =>
            have hsame : A zero (fullWordToBlock C w) 2 =
                A zero (fullWordToBlock C w) 3 := by
              have hg := (show
                  (A zero (fullWordToBlock C w) 2 = _ ∧
                    A zero (fullWordToBlock C w) 3 = _) ∧ _ by
                simpa [paddedNodeConsistency, paddedNodeKind, GateLabel.eval, hkind] using h)
              exact hg.1.1.trans hg.1.2.symm
            simpa [w, hz] using hsame
    | inr d =>
        have hnode : (fullGateOfWord C
            (fullNodeOrientation C hN edge hdisj slot branch)
            (powerNodeWordEquiv C (Sum.inr d))) = PaddedGate.dummy := by
          simp [fullGateOfWord]
        rw [hblock, hw, hz, hnode] at h
        have hsame := h.1.trans h.2.symm
        simpa [w, hz] using hsame
  have hzeroOut : ∀ (z : PowerNode C) (b : Bool),
      Aword zero (boolWordToZMod2 (powerNodeWordEquiv C z))
          (paddedOutgoingIndex b) =
        Aword zero (boolWordToZMod2 (powerNodeWordEquiv C z)) 2 := by
    intro z b
    cases b <;> simp [paddedOutgoingIndex, hzeroSame z]
  let last : Fin (5 * RouteDimension C) :=
    ⟨5 * RouteDimension C - 1, by omega⟩
  have hEndpoint : ∀ (a : PowerWord C) (b : Bool),
      Aword zero (boolWordToZMod2 a)
          (paddedOutgoingIndex (edge a b zero).2) =
        Aword zero
          (boolWordToZMod2 (if b then q a else p a))
          (paddedIncomingIndex (edge a b last).2) := by
    intro a b
    have h := fullAssignment_route_endpoint C hN Aword edge switch hsource
      hzeroSource hstep p q hfinal htransition hEdge hSwitchA a b
    simpa [zero, last] using h
  have hIncoming : ∀ (i : Fin (Fintype.card (ExpandedNode C)))
      (hi : i ∈ (fanoutCircuit C).gates) (b : Bool),
      ∃ c : Bool, ∃ a : PowerWord C, ∃ j : Fin 2,
        ∃ e : CircuitInputIncidence (fanoutCircuit C),
          ∃ u : Fin (Fintype.card (ExpandedNode C)),
            slot a j = Sum.inl (Sum.inl e) ∧
              j = (if c then routingDemandOtherBranch (branch a)
                else branch a) ∧
              incidenceTarget (fanoutCircuit C) e = i ∧
              incidenceSource (fanoutCircuit C) e = u ∧
              edge a c ⟨5 * RouteDimension C - 1, by omega⟩ =
                wrappedDeBruijnIncomingEdge (by omega) (by omega) zero
                  (boolWordToZMod2
                    (powerNodeWordEquiv C (Sum.inl i))) b ∧
              zmodTwoToBool
                  (Aword zero
                    (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl i)))
                    (paddedIncomingIndex b)) =
                zmodTwoToBool
                  (Aword zero
                    (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl u))) 2) := by
    intro i hi b
    obtain ⟨c, a, j, u, hcarrier, hj, htarget, hsourceE, hzedge, _hvalue⟩ :=
      fullZeroIncoming_source C (fun _ => false) hNpos hN p q slot hslot branch
        hpbranch hqbranch edge hdisj hsource hfinal i hi b
    have hactual : ∃ e : CircuitInputIncidence (fanoutCircuit C),
        slot a j = Sum.inl (Sum.inl e) ∧
          incidenceTarget (fanoutCircuit C) e = i := by
      cases hs : slot a j with
      | inl e =>
          cases he : e with
          | inl e' =>
              refine ⟨e', ?_, ?_⟩
              · simp
              · simpa [powerTarget, paddedTarget, hs, he] using htarget
          | inr d =>
              have hnot : i ∉ (fanoutCircuit C).gates := by
                have hd : d.1.1 = i := by
                  simpa [powerTarget, paddedTarget, hs, he] using htarget
                simpa [hd] using d.1.2
              exact (hnot hi).elim
      | inr d =>
          have hcontra : (Sum.inr d.1 : PowerNode C) = Sum.inl i := by
            simp [powerTarget, hs] at htarget
          cases hcontra
    obtain ⟨e, hslotE, htargetE⟩ := hactual
    have hsourceU : incidenceSource (fanoutCircuit C) e = u := by
      have hs : (Sum.inl (incidenceSource (fanoutCircuit C) e) : PowerNode C) =
          (Sum.inl u : PowerNode C) := by
        calc
          Sum.inl (incidenceSource (fanoutCircuit C) e) =
              powerSource C (slot a j) := by
                simp [hslotE, powerSource, paddedSource]
          _ = Sum.inl u := hsourceE
      exact Sum.inl.inj hs
    have ha_symm : (powerNodeWordEquiv C).symm a = Sum.inl u := by
      exact (hslot a j).symm.trans hsourceE
    have ha_word : a = powerNodeWordEquiv C (Sum.inl u) := by
      simpa using congrArg (powerNodeWordEquiv C) ha_symm
    have hbranch : (edge a c last).2 = b := by
      have hb := congrArg Prod.snd hzedge
      simpa [last, wrappedDeBruijnIncomingEdge,
        wrappedDeBruijnIncomingVertex] using hb
    have hcarrierWord :
        boolWordToZMod2 (if c then q a else p a) =
          boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl i)) := by
      exact congrArg boolWordToZMod2 hcarrier
    have hend :
        Aword zero (boolWordToZMod2 a)
            (paddedOutgoingIndex (edge a c zero).2) =
          Aword zero
            (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl i)))
            (paddedIncomingIndex b) := by
      calc
        Aword zero (boolWordToZMod2 a)
            (paddedOutgoingIndex (edge a c zero).2) =
            Aword zero
              (boolWordToZMod2 (if c then q a else p a))
              (paddedIncomingIndex (edge a c last).2) := hEndpoint a c
        _ = Aword zero
              (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl i)))
              (paddedIncomingIndex b) := by
          rw [hbranch, hcarrierWord]
    have hsourceValue :
        zmodTwoToBool
            (Aword zero (boolWordToZMod2 a)
              (paddedOutgoingIndex (edge a c zero).2)) =
          zmodTwoToBool
            (Aword zero
              (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl u))) 2) := by
      have hzeroOut' := hzeroOut (Sum.inl u)
        (edge (powerNodeWordEquiv C (Sum.inl u)) c zero).2
      have hwordA := congrArg
        (fun aa : PowerWord C =>
          Aword zero (boolWordToZMod2 aa)
            (paddedOutgoingIndex (edge aa c zero).2)) ha_word
      calc
        zmodTwoToBool
            (Aword zero (boolWordToZMod2 a)
              (paddedOutgoingIndex (edge a c zero).2)) =
            zmodTwoToBool
              (Aword zero
                (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl u)))
                (paddedOutgoingIndex
                  (edge (powerNodeWordEquiv C (Sum.inl u)) c zero).2)) :=
          congrArg zmodTwoToBool hwordA
        _ = zmodTwoToBool
            (Aword zero
              (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl u))) 2) :=
          congrArg zmodTwoToBool hzeroOut'
    refine ⟨c, a, j, e, u, hslotE, hj, htargetE, hsourceU, hzedge, ?_⟩
    calc
      zmodTwoToBool
          (Aword zero
            (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl i)))
            (paddedIncomingIndex b)) =
          zmodTwoToBool
            (Aword zero (boolWordToZMod2 a)
              (paddedOutgoingIndex (edge a c zero).2)) :=
        congrArg zmodTwoToBool hend.symm
      _ = zmodTwoToBool
              (Aword zero
                (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl u))) 2) := hsourceValue
  have hzeroNode : ∀ (i : Fin (Fintype.card (ExpandedNode C))),
      paddedNodeConsistency (paddedNodeKind C i
        (fullNodeOrientation C hN edge hdisj slot branch i))
        (Aword zero
          (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl i)))) := by
    intro i
    have h := (hlegalWord zero
      (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl i)))).2
    have hgate := fullGateTableBlock_zero C hNpos
      (fullNodeOrientation C hN edge hdisj slot branch) switch
      (fullWordToBlock C
        (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl i))))
    rw [hgate] at h
    have hw : fullZmodWordToBool C
        (fullBlockToWord C
          (fullWordToBlock C
            (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl i))))) =
        powerNodeWordEquiv C (Sum.inl i) := by
      funext q
      cases hq : (powerNodeWordEquiv C (Sum.inl i)) q <;>
        simp [fullBlockToWord_fullWordToBlock, fullZmodWordToBool,
          zmodTwoToBool, boolWordToZMod2, boolToZMod2, hq]
    rw [hw] at h
    simpa [Aword, fullGateOfWord] using h
  let zeroEval : Fin (Fintype.card (ExpandedNode C)) → Bool := fun i =>
    zmodTwoToBool
      (Aword zero
        (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl i))) 2)
  let σ : Fin nVars → Bool := fun j =>
    zeroEval
      (expandedEquiv C
        (Sum.inl (@OneInputNodePerVar.varNode nNodes nVars C hNF j)))
  have hGateEval : ∀ (i : Fin (Fintype.card (ExpandedNode C)))
      (hi : i ∈ (fanoutCircuit C).gates)
      (label : GateLabel) (l r : Fin (Fintype.card (ExpandedNode C))),
      (∀ u : Fin (Fintype.card (ExpandedNode C)),
        (fanoutCircuit C).edgeTo u i →
          (fanoutCircuit C).eval σ u = zeroEval u) →
      expandedNode C i = NodeKind.gate label l r →
        (fanoutCircuit C).eval σ i = zeroEval i := by
    intro i hi label l r hih hkind
    obtain ⟨c0, a0, j0, e0, u0, hslot0, hj0, ht0, hs0, hz0, hv0⟩ :=
      hIncoming i hi false
    obtain ⟨c1, a1, j1, e1, u1, hslot1, hj1, ht1, hs1, hz1, hv1⟩ :=
      hIncoming i hi true
    have he_ne : e0 ≠ e1 := by
      intro he
      have hslotEq : slot a0 j0 = slot a1 j1 := by
        rw [hslot0, hslot1, he]
      have hpair := hslot_inj (show
        (fun z : PowerWord C × Fin 2 => slot z.1 z.2) (a0, j0) =
          (fun z : PowerWord C × Fin 2 => slot z.1 z.2) (a1, j1) from hslotEq)
      have ha01 : a0 = a1 := congrArg Prod.fst hpair
      have hj01 : j0 = j1 := congrArg Prod.snd hpair
      subst a1
      subst j1
      cases hc0 : c0 <;> cases hc1 : c1
      · have hb : false = true := by
          have hsame : edge a0 c0
              ⟨5 * RouteDimension C - 1, by omega⟩ =
              edge a0 c1 ⟨5 * RouteDimension C - 1, by omega⟩ := by
            rw [hc0, hc1]
          have heq := hz0.symm.trans (hsame.trans hz1)
          simpa [wrappedDeBruijnIncomingEdge] using congrArg Prod.snd heq
        cases hb
      · have hjfalse : j0 = branch a0 := by simpa [hc0] using hj0
        have hjtrue : j0 = routingDemandOtherBranch (branch a0) := by
          simpa [hc1] using hj1
        exact (routingDemandOtherBranch_ne _
          (hjfalse.symm.trans hjtrue).symm).elim
      · have hjtrue : j0 = routingDemandOtherBranch (branch a0) := by
          simpa [hc0] using hj0
        have hjfalse : j0 = branch a0 := by simpa [hc1] using hj1
        exact (routingDemandOtherBranch_ne _
          (hjtrue.symm.trans hjfalse)).elim
      · have hb : false = true := by
          have hsame : edge a0 c0
              ⟨5 * RouteDimension C - 1, by omega⟩ =
              edge a0 c1 ⟨5 * RouteDimension C - 1, by omega⟩ := by
            rw [hc0, hc1]
          have heq := hz0.symm.trans (hsame.trans hz1)
          simpa [wrappedDeBruijnIncomingEdge] using congrArg Prod.snd heq
        cases hb
    have hbit_ne : e0.2 ≠ e1.2 := by
      intro hbit
      apply he_ne
      apply Prod.ext
      · apply Subtype.ext
        exact ht0.trans ht1.symm
      · exact hbit
    have hedge0 : (fanoutCircuit C).edgeTo u0 i := by
      rw [← hs0, ← ht0]
      exact incidenceSource_edgeTo (fanoutCircuit C) e0
    have hedge1 : (fanoutCircuit C).edgeTo u1 i := by
      rw [← hs1, ← ht1]
      exact incidenceSource_edgeTo (fanoutCircuit C) e1
    have hin0 : zmodTwoToBool
        (Aword zero
          (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl i))) 0) =
        (fanoutCircuit C).eval σ u0 := by
      calc
        zmodTwoToBool
            (Aword zero
              (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl i))) 0) =
            zmodTwoToBool
              (Aword zero
                (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl i)))
                (paddedIncomingIndex false)) := by
                  simp [paddedIncomingIndex]
        _ = zmodTwoToBool
              (Aword zero
                (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl u0))) 2) := hv0
        _ = zeroEval u0 := by rfl
        _ = (fanoutCircuit C).eval σ u0 :=
          (hih u0 hedge0).symm
    have hin1 : zmodTwoToBool
        (Aword zero
          (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl i))) 1) =
        (fanoutCircuit C).eval σ u1 := by
      calc
        zmodTwoToBool
            (Aword zero
              (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl i))) 1) =
            zmodTwoToBool
              (Aword zero
                (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl i)))
                (paddedIncomingIndex true)) := by
                  simp [paddedIncomingIndex]
        _ = zmodTwoToBool
              (Aword zero
                (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl u1))) 2) := hv1
        _ = zeroEval u1 := by rfl
        _ = (fanoutCircuit C).eval σ u1 :=
          (hih u1 hedge1).symm
    have horient0 :
        fullNodeOrientation C hN edge hdisj slot branch i =
          decide (e0.2 = 1) := by
      let incoming0 : WrappedDeBruijnEdge (RouteDimension C)
          (5 * RouteDimension C) :=
        wrappedDeBruijnIncomingEdge (by omega) (by omega) zero
          (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl i))) false
      let z0 : ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) :=
        Classical.choose ((fullRouteEdge_bijective C edge hdisj).2 incoming0)
      have hzchoose0 : edge z0.1.1 z0.1.2 z0.2 = incoming0 :=
        Classical.choose_spec
          ((fullRouteEdge_bijective C edge hdisj).2 incoming0)
      have hzarg0 : z0 = ((a0, c0), ⟨5 * RouteDimension C - 1, by omega⟩) := by
        apply hdisj
        exact hzchoose0.trans (by simpa [incoming0] using hz0.symm)
      simp only [fullNodeOrientation, incoming0, z0, hzarg0]
      rw [← hj0, hslot0]
    have hnode' : (fanoutCircuit C).node i = NodeKind.gate label l r := by
      simpa [fanoutCircuit] using hkind
    have hnodeLegal := hzeroNode i
    simp [paddedNodeConsistency, paddedNodeKind, hkind] at hnodeLegal
    rw [Circuit.eval_gate (C := fanoutCircuit C) (σ := σ) hnode']
    change label.eval ((fanoutCircuit C).eval σ l)
        ((fanoutCircuit C).eval σ r) =
      zmodTwoToBool
        (Aword zero
          (boolWordToZMod2 (powerNodeWordEquiv C (Sum.inl i))) 2)
    have he0bit : e0.2 = 0 ∨ e0.2 = 1 := by omega
    rcases he0bit with he0bit | he0bit
    · have he1bit : e1.2 = 1 := by omega
      have hs0node : incidenceSource (fanoutCircuit C) e0 = l := by
        change e0.1.1 = i at ht0
        unfold incidenceSource
        rw [ht0, hnode']
        simp [he0bit]
        rfl
      have hs1node : incidenceSource (fanoutCircuit C) e1 = r := by
        change e1.1.1 = i at ht1
        unfold incidenceSource
        rw [ht1, hnode']
        simp [he1bit]
        rfl
      have hin0' := hin0
      have hin1' := hin1
      rw [← hs0, hs0node] at hin0'
      rw [← hs1, hs1node] at hin1'
      rw [← hin0', ← hin1', hnodeLegal.1.1]
      simp [GateLabel.eval, horient0, he0bit,
        zmodTwoToBool, boolToZMod2]
    · have he1bit : e1.2 = 0 := by omega
      have hs0node : incidenceSource (fanoutCircuit C) e0 = r := by
        change e0.1.1 = i at ht0
        unfold incidenceSource
        rw [ht0, hnode']
        simp [he0bit]
        rfl
      have hs1node : incidenceSource (fanoutCircuit C) e1 = l := by
        change e1.1.1 = i at ht1
        unfold incidenceSource
        rw [ht1, hnode']
        simp [he1bit]
        rfl
      have hin0' := hin0
      have hin1' := hin1
      rw [← hs0, hs0node] at hin0'
      rw [← hs1, hs1node] at hin1'
      rw [← hin0', ← hin1', hnodeLegal.1.1]
      simp [GateLabel.eval, horient0, he0bit,
        zmodTwoToBool, boolToZMod2]
  have hEval : ∀ i : Fin (Fintype.card (ExpandedNode C)),
      (fanoutCircuit C).eval σ i = zeroEval i := by
    intro i
    induction i using (Circuit.circuit_well_founded
        (C := fanoutCircuit C)).induction with
    | _ i ih =>
        cases hz : (expandedEquiv C).symm i with
        | inl v =>
            have hi : i = expandedEquiv C (Sum.inl v) := by
              rw [← (expandedEquiv C).apply_symm_apply i, hz]
            cases hnode : C.node v with
            | var j =>
                have hnode' : (fanoutCircuit C).node i = NodeKind.var j := by
                  rw [hi]
                  simp [fanoutCircuit, expandedNode, expandedNodeKind,
                    originalNodeKind_var (C := C) hnode]
                rw [Circuit.eval_var_general (C := fanoutCircuit C) hnode']
                have hv : v = @OneInputNodePerVar.varNode nNodes nVars C hNF j :=
                  OneInputNodePerVar.varNode_unique hNF hnode
                simp [σ, zeroEval, hi, hv]
            | const b =>
                have hnode' : (fanoutCircuit C).node i = NodeKind.const b := by
                  rw [hi]
                  simp [fanoutCircuit, expandedNode, expandedNodeKind,
                    originalNodeKind_const (C := C) hnode]
                rw [Circuit.eval_const (C := fanoutCircuit C) hnode']
                have hkind : expandedNode C i = NodeKind.const b := by
                  rw [hi]
                  simp [expandedNode, expandedNodeKind,
                    originalNodeKind_const (C := C) hnode]
                have hnodeLegal := hzeroNode i
                simp only [paddedNodeKind, hkind, paddedNodeConsistency] at hnodeLegal
                simp [zeroEval, hnodeLegal.1, zmodTwoToBool, boolToZMod2]
            | gate label left right =>
                have hv : v ∈ C.gates := C.gates_complete v (by
                  simp [isGate, hnode])
                have hi_gate : i ∈ (fanoutCircuit C).gates := by
                  simpa [fanoutCircuit, hi, originalIndex] using
                    original_mem_expandedGates C hv
                have hkind : expandedNode C i =
                      NodeKind.gate label
                      (copyNodeIndex C
                        (FanoutChain.copyIndex (incidenceSource C)
                          (gateIncidence C v hv 0)))
                      (copyNodeIndex C
                        (FanoutChain.copyIndex (incidenceSource C)
                          (gateIncidence C v hv 1))) := by
                  rw [hi]
                  simp [expandedNode, expandedNodeKind,
                    originalNodeKind_gate (C := C) hnode]
                have ih' : ∀ u : Fin (Fintype.card (ExpandedNode C)),
                    (fanoutCircuit C).edgeTo u i →
                      (fanoutCircuit C).eval σ u = zeroEval u := by
                  intro u hu
                  exact ih u (Relation.TransGen.single hu)
                exact hGateEval i hi_gate label _ _ ih' hkind
        | inr w =>
            cases w with
            | inl z =>
                have hi : i = expandedEquiv C (Sum.inr (Sum.inl z)) := by
                  rw [← (expandedEquiv C).apply_symm_apply i, hz]
                have hi_gate : i ∈ (fanoutCircuit C).gates := by
                  rw [hi]
                  simpa [fanoutCircuit, copyNodeIndex] using
                    copy_mem_expandedGates C z
                have hkind : expandedNode C i =
                    NodeKind.gate projectionLabel
                      (expandedEquiv C (copyParent C z))
                      (unitNodeIndex C z) := by
                  rw [hi]
                  simp [expandedNode, expandedNodeKind]
                have ih' : ∀ u : Fin (Fintype.card (ExpandedNode C)),
                    (fanoutCircuit C).edgeTo u i →
                      (fanoutCircuit C).eval σ u = zeroEval u := by
                  intro u hu
                  exact ih u (Relation.TransGen.single hu)
                exact hGateEval i hi_gate projectionLabel _ _ ih' hkind
            | inr z =>
                have hi : i = expandedEquiv C (Sum.inr (Sum.inr z)) := by
                  rw [← (expandedEquiv C).apply_symm_apply i, hz]
                have hnode' : (fanoutCircuit C).node i = NodeKind.const true := by
                  rw [hi]
                  simp [fanoutCircuit, expandedNode, expandedNodeKind]
                rw [Circuit.eval_const (C := fanoutCircuit C) hnode']
                have hkind : expandedNode C i = NodeKind.const true := by
                  rw [hi]
                  simp [expandedNode, expandedNodeKind]
                have hnodeLegal := hzeroNode i
                simp only [paddedNodeKind, hkind, paddedNodeConsistency] at hnodeLegal
                simp [zeroEval, hnodeLegal.1, zmodTwoToBool, boolToZMod2]
  have houtput_gate : ∃ label : GateLabel,
      ∃ l r : Fin (Fintype.card (ExpandedNode C)),
        expandedNode C (fanoutCircuit C).output = NodeKind.gate label l r := by
    have hgate : isGate (expandedNode C) (fanoutCircuit C).output := by
      simpa [fanoutCircuit] using
        (fanoutCircuit C).gates_are_gates _ (fanoutCircuit C).output_in_gates
    cases hkind : expandedNode C (fanoutCircuit C).output with
    | var j => simp [isGate, hkind] at hgate
    | const b => simp [isGate, hkind] at hgate
    | gate label l r => exact ⟨label, l, r, rfl⟩
  obtain ⟨label, l, r, hkind⟩ := houtput_gate
  have houtputLegal := hzeroNode (fanoutCircuit C).output
  simp [paddedNodeConsistency, paddedNodeKind, hkind] at houtputLegal
  have houtputZero : zeroEval (fanoutCircuit C).output = true := by
    change zmodTwoToBool
        (Aword zero
          (boolWordToZMod2
            (powerNodeWordEquiv C
              (Sum.inl (fanoutCircuit C).output))) 2) = true
    have houtpair :
        Aword zero
            (boolWordToZMod2
              (powerNodeWordEquiv C
                (Sum.inl (fanoutCircuit C).output))) 2 = 1 ∧
          Aword zero
            (boolWordToZMod2
              (powerNodeWordEquiv C
                (Sum.inl (fanoutCircuit C).output))) 3 = 1 := by
      exact houtputLegal.2
    rw [houtpair.1]
    simp [zmodTwoToBool]
  have hfanoutOutput :
      (fanoutCircuit C).eval σ (fanoutCircuit C).output = true := by
    rw [hEval, houtputZero]
  refine ⟨σ, ?_, ?_⟩
  · calc
      C.eval σ C.output =
          (fanoutCircuit C).eval σ (fanoutCircuit C).output :=
        (fanoutCircuit_preserves_function C σ).symm
      _ = true := hfanoutOutput
  · intro i
    rfl

set_option maxHeartbeats 1200000 in
/-- For fixed route data and switch settings, `C` is satisfiable if and only if the routed gate
table `fullGateTableBlock` has a legal assignment table. -/
theorem fullStructuredCktSat_iff
    (hNF : OneInputNodePerVar C)
    (hN : 5 ≤ RouteDimension C) (hNpos : 0 < RouteDimension C)
    (p q : PowerWord C ≃ PowerWord C)
    (slot : PowerWord C → Fin 2 → PowerIncidence C)
    (hslot : ∀ a j, powerSource C (slot a j) =
      (powerNodeWordEquiv C).symm a)
    (hslot_inj : Function.Injective (fun z : PowerWord C × Fin 2 =>
      slot z.1 z.2))
    (branch : PowerWord C → Fin 2)
    (hpbranch : ∀ a, powerTarget C (slot a (branch a)) =
      (powerNodeWordEquiv C).symm (p a))
    (hqbranch : ∀ a, powerTarget C
      (slot a (routingDemandOtherBranch (branch a))) =
      (powerNodeWordEquiv C).symm (q a))
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (hdisj : Function.Injective (fun z :
        ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2))
    (hsource : ∀ (a : PowerWord C) (b : Bool)
        (s : Fin (5 * RouteDimension C)), (edge a b s).1.1 = s)
    (hzeroSource : ∀ (a : PowerWord C) (b : Bool),
      (edge a b ⟨0, by omega⟩).1.2 = boolWordToZMod2 a)
    (hstep : ∀ (a : PowerWord C) (b : Bool)
        (s : Fin (5 * RouteDimension C)) (hs : s.1 + 1 < 5 * RouteDimension C),
      wrappedDeBruijnEdgeTarget (by omega) (by omega) (edge a b s) =
        (edge a b ⟨s.1 + 1, by omega⟩).1)
    (hfinal : ∀ (a : PowerWord C) (b : Bool),
      wrappedDeBruijnEdgeTarget (by omega) (by omega)
          (edge a b ⟨5 * RouteDimension C - 1, by omega⟩) =
        (⟨0, by omega⟩,
          boolWordToZMod2 (if b then q a else p a)))
    (switch : Fin (5 * RouteDimension C) →
      (Fin (RouteDimension C) → ZMod 2) → Bool → Bool)
    (htransition : ∀ (a : PowerWord C) (b : Bool)
        (i : Fin (5 * RouteDimension C)) (hi : 0 < i.1),
      switch i (edge a b i).1.2
          (edge a b ⟨i.1 - 1, by omega⟩).2 =
        (edge a b i).2) :
    C.Satisfiable ↔
      ∃ assignmentTable : Fin (5 * RouteDimension C) →
          (Fin (1 * RouteDimension C) → ZMod 2) → (Fin 4 → ZMod 2),
        structuredCktSatLegal (m := 1) (h := RouteDimension C)
          (l := 5 * RouteDimension C)
          (by omega) (by omega) (by omega)
          (paddedFourGateRule (F := ZMod 2))
          (fullGateTableBlock C hNpos
            (fullNodeOrientation C hN edge hdisj slot branch) switch)
          assignmentTable := by
  constructor
  · rintro ⟨σ, hσ⟩
    have houtput :
        (fanoutCircuit C).eval σ (fanoutCircuit C).output = true := by
      rw [fanoutCircuit_preserves_function]
      exact hσ
    refine ⟨fullAssignmentTableBlock C σ hN edge, ?_⟩
    exact fullStructuredCktSat_forward C hN hNpos p q slot hslot hslot_inj
      branch hpbranch hqbranch edge hdisj hsource hzeroSource hstep hfinal switch
      htransition σ houtput
  · rintro ⟨assignmentTable, hlegal⟩
    rcases fullStructuredCktSat_reverse C hNF hN hNpos p q slot hslot hslot_inj
        branch hpbranch hqbranch edge hdisj hsource hzeroSource hstep hfinal switch
        htransition assignmentTable hlegal with ⟨σ, hσ, _⟩
    exact ⟨σ, hσ⟩

set_option maxHeartbeats 1200000 in
/-- There is a gate table such that every legal assignment table for it yields a satisfying
assignment of `C`, read off from entry `2` at layer `0` as in `fullStructuredCktSat_reverse`. -/
theorem exists_fullStructuredCktSat_reverse_witness
    (hNF : OneInputNodePerVar C)
    (hN : 5 ≤ RouteDimension C) :
    ∃ gateTable : Fin (5 * RouteDimension C) →
        (Fin (1 * RouteDimension C) → ZMod 2) → PaddedGateOf C,
      ∀ assignmentTable : Fin (5 * RouteDimension C) →
          (Fin (1 * RouteDimension C) → ZMod 2) → (Fin 4 → ZMod 2),
        structuredCktSatLegal (m := 1) (h := RouteDimension C)
          (l := 5 * RouteDimension C)
          (by omega) (by omega) (by omega)
          (paddedFourGateRule (F := ZMod 2))
          gateTable assignmentTable →
        ∃ σ : Fin nVars → Bool, C.eval σ C.output = true ∧
          ∀ i : Fin nVars,
            σ i = zmodTwoToBool
              (assignmentTable ⟨0, by omega⟩
                (fullWordToBlock C
                  (boolWordToZMod2
                    (powerNodeWordEquiv C
                      (Sum.inl (expandedEquiv C
                        (Sum.inl (OneInputNodePerVar.varNode hNF i))))))) 2) := by
  rcases exists_powerTwoFanoutSwitch_full C hN with ⟨p, hdata⟩
  rcases hdata with ⟨q, hdata⟩
  rcases hdata with ⟨slot, hdata⟩
  rcases hdata with ⟨hslot, hdata⟩
  rcases hdata with ⟨hslot_inj, hdata⟩
  rcases hdata with ⟨branch, hdata⟩
  rcases hdata with ⟨hpbranch, hdata⟩
  rcases hdata with ⟨hqbranch, hdata⟩
  rcases hdata with ⟨route, hdata⟩
  rcases hdata with ⟨switch, hdata⟩
  rcases hdata with ⟨_hroute, hdata⟩
  rcases hdata with ⟨hdisj, hdata⟩
  rcases hdata with ⟨hstep, hdata⟩
  rcases hdata with ⟨hfinal, hdata⟩
  rcases hdata with ⟨_hswitch_bij, htransition⟩
  let edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C) :=
    fun a b s => powerTwoFanoutFullEdge C hN route p q a b s
  have hdisjE : Function.Injective (fun z :
      ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2) := by
    simpa [edge, powerTwoFanoutFullEdge] using hdisj
  have hsourceE : ∀ (a : PowerWord C) (b : Bool)
      (s : Fin (5 * RouteDimension C)), (edge a b s).1.1 = s := by
    intro a b s
    simpa [edge] using powerTwoFanoutFullEdge_source_layer C hN route p q a b s
  have hzeroSourceE : ∀ (a : PowerWord C) (b : Bool),
      (edge a b ⟨0, by omega⟩).1.2 = boolWordToZMod2 a := by
    intro a b
    simpa [edge] using fullEdge_zero_source_word C (by omega) hN route p q a b
  have hstepE : ∀ (a : PowerWord C) (b : Bool)
      (s : Fin (5 * RouteDimension C)) (hs : s.1 + 1 < 5 * RouteDimension C),
      wrappedDeBruijnEdgeTarget (by omega) (by omega) (edge a b s) =
        (edge a b ⟨s.1 + 1, by omega⟩).1 := by
    intro a b s hs
    simpa [edge, powerTwoFanoutFullEdge] using hstep a b s hs
  have hfinalE : ∀ (a : PowerWord C) (b : Bool),
      wrappedDeBruijnEdgeTarget (by omega) (by omega)
          (edge a b ⟨5 * RouteDimension C - 1, by omega⟩) =
        (⟨0, by omega⟩,
          boolWordToZMod2 (if b then q a else p a)) := by
    intro a b
    simpa [edge] using hfinal a b
  have htransitionE : ∀ (a : PowerWord C) (b : Bool)
      (i : Fin (5 * RouteDimension C)) (hi : 0 < i.1),
      switch i (edge a b i).1.2
          (edge a b ⟨i.1 - 1, by omega⟩).2 = (edge a b i).2 := by
    intro a b i hi
    simpa [edge, powerTwoFanoutFullEdge] using htransition a b i hi
  let orientation : Fin (Fintype.card (ExpandedNode C)) → Bool :=
    fullNodeOrientation C hN edge hdisjE slot branch
  refine ⟨fullGateTableBlock C (by omega) orientation switch, ?_⟩
  intro assignmentTable hlegal
  simpa [orientation] using
    (fullStructuredCktSat_reverse C hNF hN (by omega) p q slot hslot hslot_inj
      branch hpbranch hqbranch edge hdisjE hsourceE hzeroSourceE hstepE hfinalE switch
      htransitionE assignmentTable hlegal)

set_option maxHeartbeats 1200000 in
/-- For a circuit with one input node per variable and `RouteDimension C ≥ 5`, there is a gate
table such that `C` is satisfiable if and only if it has a legal assignment table. -/
theorem exists_fullStructuredCktSat_iff
    (hNF : OneInputNodePerVar C) (hN : 5 ≤ RouteDimension C) :
    ∃ gateTable : Fin (5 * RouteDimension C) →
        (Fin (1 * RouteDimension C) → ZMod 2) → PaddedGateOf C,
      C.Satisfiable ↔
        ∃ assignmentTable : Fin (5 * RouteDimension C) →
            (Fin (1 * RouteDimension C) → ZMod 2) → (Fin 4 → ZMod 2),
          structuredCktSatLegal (m := 1) (h := RouteDimension C)
            (l := 5 * RouteDimension C)
            (by omega) (by omega) (by omega)
            (paddedFourGateRule (F := ZMod 2))
            gateTable assignmentTable := by
  rcases exists_powerTwoFanoutSwitch_full C hN with ⟨p, hdata⟩
  rcases hdata with ⟨q, hdata⟩
  rcases hdata with ⟨slot, hdata⟩
  rcases hdata with ⟨hslot, hdata⟩
  rcases hdata with ⟨hslot_inj, hdata⟩
  rcases hdata with ⟨branch, hdata⟩
  rcases hdata with ⟨hpbranch, hdata⟩
  rcases hdata with ⟨hqbranch, hdata⟩
  rcases hdata with ⟨route, hdata⟩
  rcases hdata with ⟨switch, hdata⟩
  rcases hdata with ⟨_hroute, hdata⟩
  rcases hdata with ⟨hdisj, hdata⟩
  rcases hdata with ⟨hstep, hdata⟩
  rcases hdata with ⟨hfinal, hdata⟩
  rcases hdata with ⟨_hswitch_bij, htransition⟩
  let edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C) :=
    fun a b s => powerTwoFanoutFullEdge C hN route p q a b s
  have hdisjE : Function.Injective (fun z :
      ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2) := by
    simpa [edge, powerTwoFanoutFullEdge] using hdisj
  have hsourceE : ∀ (a : PowerWord C) (b : Bool)
      (s : Fin (5 * RouteDimension C)), (edge a b s).1.1 = s := by
    intro a b s
    simpa [edge] using powerTwoFanoutFullEdge_source_layer C hN route p q a b s
  have hzeroSourceE : ∀ (a : PowerWord C) (b : Bool),
      (edge a b ⟨0, by omega⟩).1.2 = boolWordToZMod2 a := by
    intro a b
    simpa [edge] using fullEdge_zero_source_word C (by omega) hN route p q a b
  have hstepE : ∀ (a : PowerWord C) (b : Bool)
      (s : Fin (5 * RouteDimension C)) (hs : s.1 + 1 < 5 * RouteDimension C),
      wrappedDeBruijnEdgeTarget (by omega) (by omega) (edge a b s) =
        (edge a b ⟨s.1 + 1, by omega⟩).1 := by
    intro a b s hs
    simpa [edge, powerTwoFanoutFullEdge] using hstep a b s hs
  have hfinalE : ∀ (a : PowerWord C) (b : Bool),
      wrappedDeBruijnEdgeTarget (by omega) (by omega)
          (edge a b ⟨5 * RouteDimension C - 1, by omega⟩) =
        (⟨0, by omega⟩,
          boolWordToZMod2 (if b then q a else p a)) := by
    intro a b
    simpa [edge, powerTwoFanoutFullEdge] using hfinal a b
  have htransitionE : ∀ (a : PowerWord C) (b : Bool)
      (i : Fin (5 * RouteDimension C)) (hi : 0 < i.1),
      switch i (edge a b i).1.2
          (edge a b ⟨i.1 - 1, by omega⟩).2 = (edge a b i).2 := by
    intro a b i hi
    simpa [edge, powerTwoFanoutFullEdge] using htransition a b i hi
  let orientation : Fin (Fintype.card (ExpandedNode C)) → Bool :=
    fullNodeOrientation C hN edge hdisjE slot branch
  refine ⟨fullGateTableBlock C (by omega) orientation switch, ?_⟩
  simpa [orientation] using
    (fullStructuredCktSat_iff C hNF hN (by omega) p q slot hslot hslot_inj branch
      hpbranch hqbranch edge hdisjE hsourceE hzeroSourceE hstepE hfinalE switch
      htransitionE)

set_option maxHeartbeats 1200000 in
/-- `exists_fullStructuredCktSat_iff` for the normalized circuit
`CircuitNormalization.normalizeCircuit C`, stated in terms of the satisfiability of `C`. -/
theorem exists_normalized_fullStructuredCktSat_iff
    (hN : 5 ≤ RouteDimension (CircuitNormalization.normalizeCircuit C)) :
    ∃ gateTable : Fin (5 * RouteDimension (CircuitNormalization.normalizeCircuit C)) →
        (Fin (1 * RouteDimension (CircuitNormalization.normalizeCircuit C)) → ZMod 2) →
          PaddedGateOf (CircuitNormalization.normalizeCircuit C),
      C.Satisfiable ↔
        ∃ assignmentTable : Fin (5 * RouteDimension (CircuitNormalization.normalizeCircuit C)) →
            (Fin (1 * RouteDimension (CircuitNormalization.normalizeCircuit C)) → ZMod 2) →
              (Fin 4 → ZMod 2),
          structuredCktSatLegal (m := 1)
            (h := RouteDimension (CircuitNormalization.normalizeCircuit C))
            (l := 5 * RouteDimension (CircuitNormalization.normalizeCircuit C))
            (by omega) (by omega) (by omega)
            (paddedFourGateRule (F := ZMod 2))
            gateTable assignmentTable := by
  have hsat : (CircuitNormalization.normalizeCircuit C).Satisfiable ↔ C.Satisfiable := by
    constructor
    · rintro ⟨σ, hσ⟩
      refine ⟨σ, ?_⟩
      rw [← CircuitNormalization.normalizeCircuit_preserves_function C σ]
      exact hσ
    · rintro ⟨σ, hσ⟩
      refine ⟨σ, ?_⟩
      rw [CircuitNormalization.normalizeCircuit_preserves_function C σ]
      exact hσ
  rcases exists_fullStructuredCktSat_iff
      (C := CircuitNormalization.normalizeCircuit C)
      (CircuitNormalization.normalizeCircuit_oneInputNodePerVar C) hN with
    ⟨gateTable, hgate⟩
  refine ⟨gateTable, ?_⟩
  constructor
  · intro hC
    exact hgate.mp (hsat.mpr hC)
  · intro hA
    exact hsat.mp (hgate.mpr hA)

set_option maxHeartbeats 1200000 in
/-- `exists_fullStructuredCktSat_iff` for the normalized circuit with `pad ≥ 17` nodes appended,
stated in terms of the satisfiability of `C`; the padding guarantees the route dimension
hypothesis. -/
theorem exists_padded_normalized_fullStructuredCktSat_iff (pad : ℕ) (hpad : 17 ≤ pad) :
    ∃ gateTable :
        Fin (5 * RouteDimension
          (CircuitPadding.appendCircuit (CircuitNormalization.normalizeCircuit C) pad)) →
          (Fin (1 * RouteDimension
            (CircuitPadding.appendCircuit
              (CircuitNormalization.normalizeCircuit C) pad)) → ZMod 2) →
            PaddedGateOf
              (CircuitPadding.appendCircuit (CircuitNormalization.normalizeCircuit C) pad),
      C.Satisfiable ↔
        ∃ assignmentTable :
            Fin (5 * RouteDimension
              (CircuitPadding.appendCircuit (CircuitNormalization.normalizeCircuit C) pad)) →
              (Fin (1 * RouteDimension
                (CircuitPadding.appendCircuit
                  (CircuitNormalization.normalizeCircuit C) pad)) → ZMod 2) →
                (Fin 4 → ZMod 2),
          structuredCktSatLegal (m := 1)
            (h := RouteDimension
              (CircuitPadding.appendCircuit (CircuitNormalization.normalizeCircuit C) pad))
            (l := 5 * RouteDimension
              (CircuitPadding.appendCircuit (CircuitNormalization.normalizeCircuit C) pad))
            (by decide)
            (CircuitPadding.appendCircuit_routeDimension_pos
              (CircuitNormalization.normalizeCircuit C) pad hpad)
            (Nat.mul_pos (by decide)
              (CircuitPadding.appendCircuit_routeDimension_pos
                (CircuitNormalization.normalizeCircuit C) pad hpad))
            (paddedFourGateRule (F := ZMod 2))
            gateTable assignmentTable := by
  let normalized : Circuit (nVars + nNodes) nVars :=
    CircuitNormalization.normalizeCircuit C
  let padded : Circuit (nVars + nNodes + pad) nVars :=
    CircuitPadding.appendCircuit normalized pad
  have hnorm : normalized.Satisfiable ↔ C.Satisfiable := by
    constructor
    · rintro ⟨σ, hσ⟩
      exact ⟨σ, (CircuitNormalization.normalizeCircuit_preserves_function C σ).symm ▸ hσ⟩
    · rintro ⟨σ, hσ⟩
      exact ⟨σ, CircuitNormalization.normalizeCircuit_preserves_function C σ ▸ hσ⟩
  have hsat : padded.Satisfiable ↔ C.Satisfiable := by
    exact (CircuitPadding.appendCircuit_satisfiable_iff normalized pad).trans hnorm
  have hNF : OneInputNodePerVar padded := by
    exact CircuitPadding.appendCircuit_oneInputNodePerVar normalized pad
      (CircuitNormalization.normalizeCircuit_oneInputNodePerVar C)
  have hN : 5 ≤ RouteDimension padded := by
    exact CircuitPadding.appendCircuit_routeDimension_ge_five normalized pad hpad
  rcases exists_fullStructuredCktSat_iff (C := padded) hNF hN with
    ⟨gateTable, hgate⟩
  refine ⟨gateTable, ?_⟩
  simpa [normalized, padded] using hsat.symm.trans hgate

end
end FanoutCircuit
end PCP.BGHSV04.TwoIndex
