import PCP.BGHSV04.Fanout.SmallSwitch

/-!
# The finite gate table for the padded four-dimensional circuit

For a circuit whose route dimension is at most `4`, the word carrier is padded to the
four-dimensional wrapped de Bruijn graph with `20 = 5 · 4` layers. The routing theorem
`exists_powerTwoFanoutSwitch_padded_four` supplies Boolean switches, while `structuredCktSatLegal`
(Structured-CktSAT, Definition 6.4 of the paper) needs a single finite gate alphabet. This file
makes that alphabet explicit: in layer `0`, expanded nodes of the fan-out circuit carry their node
kind and padding vertices are dummy gates; every nonzero layer carries a Boolean switch. It also
defines the local rule `ψ` of Definition 6.3 on this alphabet (`paddedFourGateLegal`) and on the
circuit-independent alphabet `ConstantGateType`. The matching assignment table is built in
`PCP.BGHSV04.Fanout.Assignment`.

The four coordinates of an assignment symbol `a : Fin 4 → ZMod 2` are the two incoming edge
values (`a 0`, `a 1`) and the two outgoing edge values (`a 2`, `a 3`) at a vertex.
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

/-- The kind of a layer-zero vertex that is an expanded node of the circuit: an input variable,
a constant, or a binary gate with its label, a flag marking the output gate, and a flag `swap`
that exchanges the order of the two incoming values. -/
inductive PaddedNodeKind where
  | var
  | const (b : Bool)
  | gate (label : Bool → Bool → Bool) (isOutput : Bool) (swap : Bool)
deriving Fintype, DecidableEq

/-- The gate alphabet of the padded four-dimensional instance: an expanded node with its kind, a
dummy (padding) vertex, or a switch `f : Bool → Bool` that sends incoming slot `b` to outgoing
slot `f b`. -/
inductive PaddedGate where
  | node (kind : PaddedNodeKind)
  | dummy
  | switch (f : Bool → Bool)
deriving Fintype, DecidableEq

/-- `PaddedGate`, indexed by the circuit `C` so that gate tables can be typed by the circuit they
come from. -/
abbrev PaddedGateOf (_C : Circuit nNodes nVars) := PaddedGate

/-- The Boolean value of an element of `ZMod 2` (`1 ↦ true`, `0 ↦ false`); a left inverse of
`boolToZMod2` is `boolToZMod2_zmodTwoToBool`. -/
def zmodTwoToBool (x : ZMod 2) : Bool := decide (x = 1)

lemma boolToZMod2_zmodTwoToBool (x : ZMod 2) :
    boolToZMod2 (zmodTwoToBool x) = x := by
  rcases zmodTwo_cases x with rfl | rfl <;>
    simp [zmodTwoToBool, boolToZMod2]

/-- `zmodTwoToBool` applied coordinatewise to a four-bit word. -/
def zmodWordToBool (w : Fin 4 → ZMod 2) : Fin 4 → Bool :=
  fun q => zmodTwoToBool (w q)

lemma boolWordToZMod2_zmodWordToBool (w : Fin 4 → ZMod 2) :
    boolWordToZMod2 (zmodWordToBool w) = w := by
  funext q
  exact boolToZMod2_zmodTwoToBool (w q)

/-- The `PaddedNodeKind` of the expanded node `i` of `C`, with orientation flag `swap`; a gate is
marked as the output gate exactly when `i` is the output of `fanoutCircuit C`. -/
def paddedNodeKind
    (C : Circuit nNodes nVars)
    (i : Fin (Fintype.card (ExpandedNode C)))
    (swap : Bool) : PaddedNodeKind :=
  match expandedNode C i with
  | NodeKind.var _ => PaddedNodeKind.var
  | NodeKind.const b => PaddedNodeKind.const b
  | NodeKind.gate label _ _ =>
      PaddedNodeKind.gate label (decide (i = (fanoutCircuit C).output)) swap

/-- The layer-zero gate at a vertex of the padded four-dimensional carrier: a word naming an
expanded node `v` carries `paddedNodeKind` of `v` with orientation `orientation v`; every other
vertex (a word of the power-of-two complement, or a padding word) is a dummy gate. -/
noncomputable def paddedFourGateOfCarrier
    (orientation : Fin (Fintype.card (ExpandedNode C)) → Bool)
    (a : FourWordCarrier C) : PaddedGateOf C :=
  match a with
  | Sum.inl w =>
      match (powerNodeWordEquiv C).symm w with
      | Sum.inl v => PaddedGate.node
          (paddedNodeKind C v (orientation v))
      | Sum.inr _ => PaddedGate.dummy
  | Sum.inr _ => PaddedGate.dummy

/-- The gate table of the padded four-dimensional instance on `20` layers: layer `0` reads the
vertex through `fourWordCarrierEquiv` and applies `paddedFourGateOfCarrier`; layer `i ≠ 0` at
vertex `w` is the switch `switch i w`. -/
noncomputable def paddedFourGateTable
    (hNle : RouteDimension C ≤ 4)
    (orientation : Fin (Fintype.card (ExpandedNode C)) → Bool)
    (switch : Fin 20 → (Fin 4 → ZMod 2) → Bool → Bool) :
    Fin 20 → (Fin 4 → ZMod 2) → PaddedGateOf C :=
  fun i w =>
    if i = 0 then
      paddedFourGateOfCarrier C
        orientation
        ((fourWordCarrierEquiv C hNle).symm (zmodWordToBool w))
    else
      PaddedGate.switch (switch i w)

lemma paddedFourGateTable_zero
    (hNle : RouteDimension C ≤ 4)
    (orientation : Fin (Fintype.card (ExpandedNode C)) → Bool)
    (switch : Fin 20 → (Fin 4 → ZMod 2) → Bool → Bool)
    (w : Fin 4 → ZMod 2) :
    paddedFourGateTable C hNle orientation switch 0 w =
      paddedFourGateOfCarrier C orientation
        ((fourWordCarrierEquiv C hNle).symm (zmodWordToBool w)) := by
  simp [paddedFourGateTable]

lemma paddedFourGateTable_nonzero
    (hNle : RouteDimension C ≤ 4)
    (orientation : Fin (Fintype.card (ExpandedNode C)) → Bool)
    (switch : Fin 20 → (Fin 4 → ZMod 2) → Bool → Bool)
    {i : Fin 20} (hi : i ≠ 0) (w : Fin 4 → ZMod 2) :
    paddedFourGateTable C hNle orientation switch i w = PaddedGate.switch (switch i w) := by
  simp [paddedFourGateTable, hi]

/-- The coordinate of the incoming value on incoming slot `b`: `0` for `false`, `1` for `true`. -/
def paddedIncomingIndex (b : Bool) : Fin 4 := if b then 1 else 0

/-- The coordinate of the outgoing value on outgoing slot `b`: `2` for `false`, `3` for `true`. -/
def paddedOutgoingIndex (b : Bool) : Fin 4 := if b then 3 else 2

/-- Edge propagation (the first condition of Definition 6.3): the outgoing value `a 2` is the
incoming value `a0 0` of the first successor and the outgoing value `a 3` is the incoming value
`a1 1` of the second successor. -/
def paddedEdgeConsistency
    (a a0 a1 : Fin 4 → ZMod 2) : Prop :=
  a 2 = a0 0 ∧ a 3 = a1 1

/-- The switch condition of Definition 6.3: for each incoming slot `b`, the outgoing value on
slot `f b` equals the incoming value on slot `b`. -/
def paddedSwitchConsistency (f : Bool → Bool)
    (a : Fin 4 → ZMod 2) : Prop :=
  ∀ b, a (paddedOutgoingIndex (f b)) = a (paddedIncomingIndex b)

/-- The layer-zero condition of Definition 6.3 for an expanded node: an input node has equal
outgoing values; a constant node outputs its constant on both outgoing edges; a gate outputs the
value of its label on the (possibly swapped) incoming values on both outgoing edges, and the output
gate must in addition output `1`. (Definition 6.3 has a separate OUTPUT node whose appropriate
incoming value must be `1`; here the output gate itself carries that condition.) -/
def paddedNodeConsistency
    (kind : PaddedNodeKind)
    (a : Fin 4 → ZMod 2) : Prop :=
  match kind with
  | PaddedNodeKind.var => a 2 = a 3
  | PaddedNodeKind.const b =>
      a 2 = boolToZMod2 b ∧ a 3 = boolToZMod2 b
  | PaddedNodeKind.gate label isOutput swap =>
      let value := boolToZMod2
        (label
          (zmodTwoToBool (if swap then a 1 else a 0))
          (zmodTwoToBool (if swap then a 0 else a 1)))
      (a 2 = value ∧ a 3 = value) ∧
        (isOutput = true → a 2 = 1 ∧ a 3 = 1)

/-- The local rule `ψ(t, a, a0, a1) = 0` of Definition 6.3 for the padded gate alphabet: edge
propagation to the successors' assignments `a0`, `a1`, together with the node, dummy (both
outgoing values `0`) or switch condition at the vertex. -/
def paddedFourGateLegal
    (t : PaddedGate)
    (a a0 a1 : Fin 4 → ZMod 2) : Prop :=
  paddedEdgeConsistency a a0 a1 ∧
    match t with
    | PaddedGate.node kind => paddedNodeConsistency kind a
    | PaddedGate.dummy => a 2 = 0 ∧ a 3 = 0
    | PaddedGate.switch f => paddedSwitchConsistency f a

/-- `paddedFourGateLegal` as a field-valued rule: `0` on legal tuples and `1` otherwise, the form
taken by the `rule` argument of `structuredCktSatLegal`. -/
noncomputable def paddedFourGateRule
    {F : Type*} [Field F]
    (t : PaddedGate)
    (a a0 a1 : Fin 4 → ZMod 2) : F :=
  if paddedFourGateLegal t a a0 a1 then 0 else 1

lemma paddedFourGateRule_eq_zero_iff
    {F : Type*} [Field F]
    (t : PaddedGate)
    (a a0 a1 : Fin 4 → ZMod 2) :
    paddedFourGateRule (F := F) t a a0 a1 = 0 ↔
      paddedFourGateLegal t a a0 a1 := by
  classical
  by_cases h : paddedFourGateLegal t a a0 a1 <;>
    simp [paddedFourGateRule, h]

/-- The gate alphabet `𝒞` of Definition 6.3 as a finite type that does not depend on the
circuit, which is the form arithmetized in §6.2. It has the constructors of `PaddedGate` with the
node kinds inlined, and `constantGateLegal_paddedGateToConstantType_iff` shows it carries the same
local rule. -/
inductive ConstantGateType where
  | var
  | const (b : Bool)
  | gate (label : Bool → Bool → Bool) (isOutput swap : Bool)
  | dummy
  | switch (f : Bool → Bool)
deriving Fintype, DecidableEq

/-- The translation of the padded gate alphabet of `C` into `ConstantGateType`. -/
def paddedGateToConstantType
    {nNodes nVars : ℕ} (C : Circuit nNodes nVars) :
    PaddedGateOf C → ConstantGateType
  | PaddedGate.node kind =>
      match kind with
      | PaddedNodeKind.var => ConstantGateType.var
      | PaddedNodeKind.const b => ConstantGateType.const b
      | PaddedNodeKind.gate label isOutput swap =>
          ConstantGateType.gate label isOutput swap
  | PaddedGate.dummy => ConstantGateType.dummy
  | PaddedGate.switch f => ConstantGateType.switch f

/-- The local rule of Definition 6.3 on `ConstantGateType`; it agrees with `paddedFourGateLegal`
by `constantGateLegal_paddedGateToConstantType_iff`. -/
def constantGateLegal
    (t : ConstantGateType)
    (a a0 a1 : Fin 4 → ZMod 2) : Prop :=
  paddedEdgeConsistency a a0 a1 ∧
    match t with
    | ConstantGateType.var => a 2 = a 3
    | ConstantGateType.const b =>
        a 2 = boolToZMod2 b ∧ a 3 = boolToZMod2 b
    | ConstantGateType.gate label isOutput swap =>
        let value := boolToZMod2
          (GateLabel.eval label
            (zmodTwoToBool (if swap then a 1 else a 0))
            (zmodTwoToBool (if swap then a 0 else a 1)))
        (a 2 = value ∧ a 3 = value) ∧
          (isOutput → a 2 = 1 ∧ a 3 = 1)
    | ConstantGateType.dummy => a 2 = 0 ∧ a 3 = 0
    | ConstantGateType.switch f => paddedSwitchConsistency f a

/-- `constantGateLegal` as a field-valued rule: `0` on legal tuples and `1` otherwise. -/
noncomputable def constantGateRule
    {F : Type*} [Field F]
    (t : ConstantGateType)
    (a a0 a1 : Fin 4 → ZMod 2) : F :=
  if constantGateLegal t a a0 a1 then 0 else 1

lemma constantGateRule_eq_zero_iff
    {F : Type*} [Field F]
    (t : ConstantGateType) (a a0 a1 : Fin 4 → ZMod 2) :
    constantGateRule (F := F) t a a0 a1 = 0 ↔
      constantGateLegal t a a0 a1 := by
  classical
  by_cases h : constantGateLegal t a a0 a1 <;>
    simp [constantGateRule, h]

/-- Translating a padded gate into `ConstantGateType` does not change the local rule. -/
theorem constantGateLegal_paddedGateToConstantType_iff
    {nNodes nVars : ℕ} (C : Circuit nNodes nVars)
    (t : PaddedGateOf C) (a a0 a1 : Fin 4 → ZMod 2) :
    constantGateLegal (paddedGateToConstantType C t) a a0 a1 ↔
      paddedFourGateLegal t a a0 a1 := by
  cases t with
  | node kind =>
      cases kind with
      | var =>
          simp [paddedGateToConstantType, constantGateLegal,
            paddedFourGateLegal, paddedNodeConsistency]
      | const b =>
          simp [paddedGateToConstantType, constantGateLegal,
            paddedFourGateLegal, paddedNodeConsistency]
      | gate label isOutput swap =>
          simp [paddedGateToConstantType, constantGateLegal,
            paddedFourGateLegal, paddedNodeConsistency, GateLabel.eval]
  | dummy =>
      rfl
  | switch f =>
      rfl

lemma paddedFourGateLegal_switch
    (f : Bool → Bool)
    (a a0 a1 : Fin 4 → ZMod 2)
    (hedge : paddedEdgeConsistency a a0 a1)
    (hswitch : paddedSwitchConsistency f a) :
    paddedFourGateLegal (PaddedGate.switch f) a a0 a1 := by
  exact ⟨hedge, hswitch⟩

/-- For route dimension at most `4`, there is a gate table on the `20` layers of the padded
four-dimensional graph whose nonzero layers are bijective switches and whose layer `0` is
`paddedFourGateOfCarrier` with every orientation flag `false`. -/
theorem exists_paddedFourGateTable
    (hNle : RouteDimension C ≤ 4) :
    ∃ gateTable : Fin 20 → (Fin 4 → ZMod 2) → PaddedGateOf C,
      ∃ switch : Fin 20 → (Fin 4 → ZMod 2) → Bool → Bool,
        (∀ i v, Function.Bijective (switch i v)) ∧
          (∀ i v, i ≠ 0 →
            gateTable i v = PaddedGate.switch (switch i v)) ∧
          (∀ v, gateTable 0 v =
            paddedFourGateOfCarrier C
              (fun _ => false)
              ((fourWordCarrierEquiv C hNle).symm (zmodWordToBool v))) := by
  obtain ⟨p, q, slot, hslot, _hslot_inj, branch, hpbranch, hqbranch,
      edge, switch, hdisj, hsource, _hzeroSource, hstep, hfinal, _hfinalAll,
      hbij, htransition⟩ :=
    exists_powerTwoFanoutSwitch_padded_four C hNle
  let orientation : Fin (Fintype.card (ExpandedNode C)) → Bool := fun _ => false
  refine ⟨paddedFourGateTable C hNle orientation switch, switch, hbij, ?_, ?_⟩
  · intro i v hi
    exact paddedFourGateTable_nonzero C hNle orientation switch hi v
  · intro v
    exact paddedFourGateTable_zero C hNle orientation switch v

end

end FanoutCircuit
end PCP.BGHSV04.TwoIndex
