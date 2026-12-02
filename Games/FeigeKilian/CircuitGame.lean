import Mathlib
import Codes.Spielman.Circuit
import Games.General.Edge

/-!
# Feige–Kilian: the local circuit gate check

In Section 5.2 of Feige–Kilian, *Impossibility results for recycling random bits in two-prover
proof systems*, a high-degree question about a fed vertex is replaced by constant-size gate
checks on a Boolean circuit. This file defines the local relation used by those checks and the
mixed game combining orientation, gate and output questions. A gate answer consists of the two
input values and the output value of a gate; the other prover is shown one selected component
(a *port*) and must agree with it. Circuits are the finite DAGs `SharedBinaryEncoderCircuit` of
`Codes.Spielman.Circuit`, and the honest strategy is obtained from their evaluation function
`eval` (`circuitGateValues_computes`, `circuitMixedEvalStrategy_accepts`). The last section counts
questions and answers.
-/

namespace Games.FeigeKilian
section
open Probability

noncomputable section

open Classical
open Codes.Spielman

/-- The gates of a shared Boolean circuit `C`: the nodes of `C` that are gates (not inputs,
constants or wires). -/
abbrev CircuitGate {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) :=
  {g : Fin C.nNodes // (C.node g).isGate}

/-- The answer to a gate question: the first input, second input and output value of the gate. -/
abbrev CircuitGateAnswer := Bool × Bool × Bool

/-- A port of a gate: `0` and `1` are the two inputs, `2` is the output. -/
abbrev CircuitGatePort := Fin 3

/-- The values `(first input, second input, output)` at gate `g` in the evaluation of `C` on input
`x`.

For a unary (`not`) gate the second component is `false` as padding, so the answer alphabet does
not depend on the gate the verifier selects. -/
noncomputable def circuitGateValues {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs)
    (x : Fin inputs → Bool) (g : CircuitGate C) : CircuitGateAnswer :=
  match C.node g.1 with
  | SharedNode.not w => (C.eval x w, false, C.eval x g.1)
  | SharedNode.and l r => (C.eval x l, C.eval x r, C.eval x g.1)
  | SharedNode.xor l r => (C.eval x l, C.eval x r, C.eval x g.1)
  | _ => (false, false, false)

/-- The gate answer `a` satisfies the Boolean equation of gate `g`: its output component is the
`not`, `and` or `xor` of its input components. -/
def circuitGateComputes {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs)
    (g : CircuitGate C) (a : CircuitGateAnswer) : Prop :=
  match C.node g.1 with
  | SharedNode.not _ => a.2.2 = (!a.1)
  | SharedNode.and _ _ => a.2.2 = (a.1 && a.2.1)
  | SharedNode.xor _ _ => a.2.2 = (a.1 ^^ a.2.1)
  | _ => False

/-- The component of the gate answer `a` at port `port`; this is the bit shown to prover 2. -/
def circuitGatePortValue (a : CircuitGateAnswer) (port : CircuitGatePort) : Bool :=
  if port = 0 then a.1 else if port = 1 then a.2.1 else a.2.2

/-- Acceptance on a gate-check question of the Section 5.2 game: the gate answer `a` satisfies the
equation of `g`, and its component at `port` equals prover 2's bit `b`. -/
def circuitGateAccept {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs)
    (g : CircuitGate C) (port : CircuitGatePort)
    (a : CircuitGateAnswer) (b : Bool) : Prop :=
  circuitGateComputes C g a ∧ circuitGatePortValue a port = b

theorem circuitGateValues_computes {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs)
    (x : Fin inputs → Bool) (g : CircuitGate C) :
    circuitGateComputes C g (circuitGateValues C x g) := by
  have heval := C.eval_eq x g.1
  cases hnode : C.node g.1 with
  | var i => exact False.elim (by simpa [SharedNode.isGate, hnode] using g.2)
  | const b => exact False.elim (by simpa [SharedNode.isGate, hnode] using g.2)
  | wire w => exact False.elim (by simpa [SharedNode.isGate, hnode] using g.2)
  | not w =>
      simp only [circuitGateComputes, hnode, circuitGateValues]
      simpa [hnode] using heval
  | and l r =>
      simp only [circuitGateComputes, hnode, circuitGateValues]
      simpa [hnode] using heval
  | xor l r =>
      simp only [circuitGateComputes, hnode, circuitGateValues]
      simpa [hnode] using heval

theorem circuitGateAccept_of_eval {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs)
    (x : Fin inputs → Bool) (g : CircuitGate C) (port : CircuitGatePort) :
    circuitGateAccept C g port (circuitGateValues C x g)
      (circuitGatePortValue (circuitGateValues C x g) port) := by
  exact ⟨circuitGateValues_computes C x g, rfl⟩

theorem circuitGateAnswer_card : Fintype.card CircuitGateAnswer = 8 := by
  decide

theorem circuitGatePort_card : Fintype.card CircuitGatePort = 3 := by
  decide

theorem circuitGateSelectedAnswer_card : Fintype.card Bool = 2 := by
  decide

/-- The gate-check game of a circuit `C` (the second kind of query in the low-degree game of
Section 5.2): the verifier picks a uniformly random gate and port, asks prover 1 for the gate's
answer and prover 2 for the bit at that port, and accepts by `circuitGateAccept`. -/
def circuitGateCheckGame {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs)
    [Nonempty (CircuitGate C)] :
    EdgeGame (CircuitGate C) (CircuitGate C × CircuitGatePort)
      CircuitGateAnswer Bool (CircuitGate C × CircuitGatePort) where
  q := FDist.uniform (CircuitGate C × CircuitGatePort)
  left := Prod.fst
  right := id
  accept := fun e a b => circuitGateAccept C e.1 e.2 a b

/-- The honest strategy of the gate-check game on input `x`: prover 1 answers the gate values of
the evaluation of `C` on `x`, and prover 2 the value at the requested port. -/
def circuitGateEvalStrategy {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs)
    [Nonempty (CircuitGate C)] (x : Fin inputs → Bool) :
    Strategy (CircuitGate C) (CircuitGate C × CircuitGatePort)
      CircuitGateAnswer Bool :=
  (fun g => circuitGateValues C x g,
    fun gp => circuitGatePortValue (circuitGateValues C x gp.1) gp.2)

theorem circuitGateCheckGame_eval_strategy_accepts {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs)
    [Nonempty (CircuitGate C)] (x : Fin inputs → Bool)
    (e : CircuitGate C × CircuitGatePort) :
    (circuitGateCheckGame C).accept e
      ((circuitGateEvalStrategy C x).1 e.1)
      ((circuitGateEvalStrategy C x).2 e) := by
  exact circuitGateAccept_of_eval C x e.1 e.2

theorem circuitGateCheckGame_rightQuestion_card {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) :
    Fintype.card (CircuitGate C × CircuitGatePort) =
      Fintype.card (CircuitGate C) * 3 := by
  simp [CircuitGatePort]

/-! ## The three query kinds of Section 5.2 -/

/-- The common answer alphabet of the mixed game: a one-bit answer (`Sum.inl`) or a gate answer
(`Sum.inr`). -/
abbrev CircuitGameAnswer := Bool ⊕ CircuitGateAnswer

/-- The orientation questions: each edge of `H`, as the dart directed from its smaller to its larger
endpoint. -/
abbrev CircuitEdgeQuestion {V : Type*}
    (H : SimpleGraph V) [LinearOrder V] :=
  {e : H.Dart // e.fst < e.snd}

theorem circuitEdgeQuestion_nonempty {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] [LinearOrder V] [Nonempty H.Dart] :
    Nonempty (CircuitEdgeQuestion H) := by
  let e : H.Dart := Classical.choice (inferInstance : Nonempty H.Dart)
  by_cases h : e.fst < e.snd
  · exact ⟨⟨e, h⟩⟩
  · have hrev : e.snd < e.fst := lt_of_le_of_ne (le_of_not_gt h) e.fst_ne_snd.symm
    exact ⟨⟨e.symm, hrev⟩⟩

/-- Prover 1's questions in the mixed game: an edge, a gate of the circuit at a vertex, or a vertex
(the output question, whose answer is not checked). -/
abbrev CircuitLeftQuestion {V : Type*} {inputs : ℕ}
    (H : SimpleGraph V) [LinearOrder V]
    (circuit : V → SharedBinaryEncoderCircuit inputs 1) :=
  CircuitEdgeQuestion H ⊕ (Σ v : V, CircuitGate (circuit v)) ⊕ V

/-- Prover 2's questions in the mixed game: an edge, a gate and port of the circuit at a vertex, or a
vertex (the output question). -/
abbrev CircuitRightQuestion {V : Type*} {inputs : ℕ}
    (H : SimpleGraph V) [LinearOrder V]
    (circuit : V → SharedBinaryEncoderCircuit inputs 1) :=
  CircuitEdgeQuestion H ⊕ (Σ v : V, CircuitGate (circuit v) × CircuitGatePort) ⊕
    V

/-- The hidden edges of the mixed game: an orientation edge, a gate with a port at a vertex, or an
output check at a vertex. -/
abbrev CircuitMixedEdge {V : Type*} {inputs : ℕ}
    (H : SimpleGraph V)
    [LinearOrder V]
    (circuit : V → SharedBinaryEncoderCircuit inputs 1) :=
  CircuitEdgeQuestion H ⊕ (Σ v : V, CircuitGate (circuit v) × CircuitGatePort) ⊕ V

/-- Acceptance in the mixed game for the three kinds of query of Section 5.2: on an edge both
provers give the same bit; on a gate check the gate answer passes `circuitGateAccept` against the
port bit; on an output check prover 2's bit is `true`. Answers of the wrong kind are rejected. -/
def circuitMixedAccept {V : Type*} {inputs : ℕ}
    (H : SimpleGraph V)
    [LinearOrder V]
    (circuit : V → SharedBinaryEncoderCircuit inputs 1)
    (e : CircuitMixedEdge H circuit)
    (a b : CircuitGameAnswer) : Prop :=
  match e with
  | Sum.inl _ =>
      match a, b with
      | Sum.inl a, Sum.inl b => a = b
      | _, _ => False
  | Sum.inr (Sum.inl gp) =>
      match a, b with
      | Sum.inr a, Sum.inl b =>
          circuitGateAccept (circuit gp.1) gp.2.1 gp.2.2 a b
      | _, _ => False
  | Sum.inr (Sum.inr _) =>
      match a, b with
      | Sum.inl _, Sum.inl b => b = true
      | _, _ => False

/-- The mixed game of Section 5.2: the hidden edge is uniform on `CircuitMixedEdge H circuit`, and
the two provers see the corresponding questions in `CircuitLeftQuestion` and
`CircuitRightQuestion` (prover 1 does not see the port of a gate check). -/
def circuitMixedGame {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    [LinearOrder V]
    (circuit : V → SharedBinaryEncoderCircuit inputs 1)
    [Nonempty (CircuitEdgeQuestion H)] :
    EdgeGame (CircuitLeftQuestion H circuit) (CircuitRightQuestion H circuit)
      CircuitGameAnswer CircuitGameAnswer (CircuitMixedEdge H circuit) where
  q := FDist.uniform (CircuitMixedEdge H circuit)
  left := fun e =>
    match e with
    | Sum.inl edge => Sum.inl edge
    | Sum.inr (Sum.inl gp) => Sum.inr (Sum.inl ⟨gp.1, gp.2.1⟩)
    | Sum.inr (Sum.inr v) => Sum.inr (Sum.inr v)
  right := fun e =>
    match e with
    | Sum.inl edge => Sum.inl edge
    | Sum.inr (Sum.inl gp) => Sum.inr (Sum.inl gp)
    | Sum.inr (Sum.inr v) => Sum.inr (Sum.inr v)
  accept := fun e a b => circuitMixedAccept H circuit e a b

/-- The honest strategy for the mixed game, given orientation bits `leftBit`, `rightBit` on edges
and a circuit input `input v` at each vertex: gate questions are answered from the evaluation of
`circuit v` on `input v`, and prover 2 answers the output question at `v` with the circuit's
output. `circuitMixedEvalStrategy_accepts` shows it wins every edge when the orientation bits
agree and every output is `true`. -/
def circuitMixedEvalStrategy {V : Type*} {inputs : ℕ}
    (H : SimpleGraph V) [LinearOrder V]
    (circuit : V → SharedBinaryEncoderCircuit inputs 1)
    (leftBit rightBit : CircuitEdgeQuestion H → Bool)
    (input : V → Fin inputs → Bool) :
    Strategy (CircuitLeftQuestion H circuit) (CircuitRightQuestion H circuit)
      CircuitGameAnswer CircuitGameAnswer :=
  (fun q =>
    match q with
    | Sum.inl v => Sum.inl (leftBit v)
    | Sum.inr (Sum.inl vg) =>
        Sum.inr (circuitGateValues (circuit vg.1) (input vg.1) vg.2)
    | Sum.inr (Sum.inr _) => Sum.inl false,
   fun q =>
    match q with
    | Sum.inl v => Sum.inl (rightBit v)
    | Sum.inr (Sum.inl vgp) =>
        Sum.inl (circuitGatePortValue
          (circuitGateValues (circuit vgp.1) (input vgp.1) vgp.2.1) vgp.2.2)
    | Sum.inr (Sum.inr v) =>
        Sum.inl ((circuit v).eval (input v) ((circuit v).outputs 0)))

theorem circuitMixedEvalStrategy_accepts {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    [LinearOrder V]
    (circuit : V → SharedBinaryEncoderCircuit inputs 1)
    [Nonempty (CircuitEdgeQuestion H)]
    (leftBit rightBit : CircuitEdgeQuestion H → Bool)
    (input : V → Fin inputs → Bool)
    (horient : ∀ e : CircuitEdgeQuestion H, leftBit e = rightBit e)
    (houtput : ∀ v : V,
      (circuit v).eval (input v) ((circuit v).outputs 0) = true)
    (e : CircuitMixedEdge H circuit) :
    (circuitMixedGame H circuit).accept e
      ((circuitMixedEvalStrategy H circuit leftBit rightBit input).1
        ((circuitMixedGame H circuit).left e))
      ((circuitMixedEvalStrategy H circuit leftBit rightBit input).2
        ((circuitMixedGame H circuit).right e)) := by
  cases e with
  | inl edge =>
      simpa [circuitMixedGame, circuitMixedEvalStrategy, circuitMixedAccept] using horient edge
  | inr e =>
      cases e with
      | inl gp =>
          simpa [circuitMixedGame, circuitMixedEvalStrategy, circuitMixedAccept] using
            circuitGateAccept_of_eval (circuit gp.1) (input gp.1) gp.2.1 gp.2.2
      | inr v =>
          simpa [circuitMixedGame, circuitMixedEvalStrategy, circuitMixedAccept] using houtput v

theorem circuitMixedGame_left_orientation_fiber_card {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] [LinearOrder V]
    {inputs : ℕ} (circuit : V → SharedBinaryEncoderCircuit inputs 1)
    [Nonempty (CircuitEdgeQuestion H)] (e : CircuitEdgeQuestion H) :
    Fintype.card
        {z : CircuitMixedEdge H circuit //
          (circuitMixedGame H circuit).left z = Sum.inl e} = 1 := by
  let f :
      {z : CircuitMixedEdge H circuit //
          (circuitMixedGame H circuit).left z = Sum.inl e} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨Sum.inl e, by simp [circuitMixedGame]⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rcases z with ⟨z, hz⟩
        cases z with
        | inl edge =>
            have hedge : edge = e := by
              simp [circuitMixedGame] at hz
              exact hz
            subst edge
            rfl
        | inr rest =>
            cases rest with
            | inl gp =>
                have hfalse : False := by
                  simp [circuitMixedGame] at hz
                exact hfalse.elim
            | inr v =>
                have hfalse : False := by
                  simp [circuitMixedGame] at hz
                exact hfalse.elim
      right_inv := by
        intro u
        cases u
        rfl }
  rw [Fintype.card_congr f]
  rfl

theorem circuitMixedGame_left_gate_fiber_card {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] [LinearOrder V]
    {inputs : ℕ} (circuit : V → SharedBinaryEncoderCircuit inputs 1)
    [Nonempty (CircuitEdgeQuestion H)]
    (q : Σ v : V, CircuitGate (circuit v)) :
    Fintype.card
        {z : CircuitMixedEdge H circuit //
          (circuitMixedGame H circuit).left z = Sum.inr (Sum.inl q)} =
      Fintype.card CircuitGatePort := by
  let f :
      {z : CircuitMixedEdge H circuit //
          (circuitMixedGame H circuit).left z = Sum.inr (Sum.inl q)} ≃ CircuitGatePort :=
    { toFun := fun z =>
        match z.1 with
        | Sum.inl _ => 0
        | Sum.inr rest =>
            match rest with
            | Sum.inl gp => gp.2.2
            | Sum.inr _ => 0
      invFun := fun p =>
        ⟨Sum.inr (Sum.inl ⟨q.1, q.2, p⟩), by simp [circuitMixedGame]⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rcases z with ⟨z, hz⟩
        cases z with
        | inl edge =>
            have hfalse : False := by
              simp [circuitMixedGame] at hz
            exact hfalse.elim
        | inr rest =>
            cases rest with
            | inl gp =>
                have hgate :
                    (⟨gp.1, gp.2.1⟩ : Σ v : V, CircuitGate (circuit v)) = q := by
                  simp [circuitMixedGame] at hz
                  exact hz
                cases hgate
                rfl
            | inr v =>
                have hfalse : False := by
                  simp [circuitMixedGame] at hz
                exact hfalse.elim
      right_inv := by
        intro p
        rfl }
  exact (Fintype.card_congr f).trans (by rfl)

theorem circuitMixedGame_right_orientation_fiber_eq {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] [LinearOrder V]
    {inputs : ℕ} (circuit : V → SharedBinaryEncoderCircuit inputs 1)
    [Nonempty (CircuitEdgeQuestion H)] (e : CircuitEdgeQuestion H)
    (z : CircuitMixedEdge H circuit) :
    (circuitMixedGame H circuit).right z = Sum.inl e ↔ z = Sum.inl e := by
  cases z with
  | inl edge => simp [circuitMixedGame]
  | inr rest =>
      cases rest with
      | inl gp => simp [circuitMixedGame]
      | inr v => simp [circuitMixedGame]

theorem circuitMixedGame_right_gate_fiber_eq {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] [LinearOrder V]
    {inputs : ℕ} (circuit : V → SharedBinaryEncoderCircuit inputs 1)
    [Nonempty (CircuitEdgeQuestion H)]
    (q : Σ v : V, CircuitGate (circuit v) × CircuitGatePort)
    (z : CircuitMixedEdge H circuit) :
    (circuitMixedGame H circuit).right z = Sum.inr (Sum.inl q) ↔
      z = Sum.inr (Sum.inl q) := by
  cases z with
  | inl edge => simp [circuitMixedGame]
  | inr rest =>
      cases rest with
      | inl gp => simp [circuitMixedGame]
      | inr v => simp [circuitMixedGame]

theorem circuitMixedGame_left_output_fiber_eq {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] [LinearOrder V]
    {inputs : ℕ} (circuit : V → SharedBinaryEncoderCircuit inputs 1)
    [Nonempty (CircuitEdgeQuestion H)] (v : V) (z : CircuitMixedEdge H circuit) :
    (circuitMixedGame H circuit).left z = Sum.inr (Sum.inr v) ↔
      z = Sum.inr (Sum.inr v) := by
  cases z with
  | inl edge => simp [circuitMixedGame]
  | inr rest =>
      cases rest with
      | inl gp => simp [circuitMixedGame]
      | inr w => simp [circuitMixedGame]

theorem circuitMixedGame_right_output_fiber_eq {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] [LinearOrder V]
    {inputs : ℕ} (circuit : V → SharedBinaryEncoderCircuit inputs 1)
    [Nonempty (CircuitEdgeQuestion H)] (v : V) (z : CircuitMixedEdge H circuit) :
    (circuitMixedGame H circuit).right z = Sum.inr (Sum.inr v) ↔
      z = Sum.inr (Sum.inr v) := by
  cases z with
  | inl edge => simp [circuitMixedGame]
  | inr rest =>
      cases rest with
      | inl gp => simp [circuitMixedGame]
      | inr w => simp [circuitMixedGame]

/-! ## Finite size accounting -/

theorem circuitGameAnswer_card : Fintype.card CircuitGameAnswer = 10 := by
  simp [CircuitGameAnswer]

theorem circuitGate_card_eq_size {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) :
    Fintype.card (CircuitGate C) = C.size := by
  let e : CircuitGate C ≃ C.gates :=
    { toFun := fun g => ⟨g.1, C.gates_complete g.1 g.2⟩
      invFun := fun g => ⟨g.1, C.gates_are_gates g.1 g.2⟩
      left_inv := by
        intro g
        rfl
      right_inv := by
        intro g
        rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]
  rfl

theorem circuitGate_total_card_le_of_size {V : Type*} [Fintype V] {inputs s : ℕ}
    (circuit : V → SharedBinaryEncoderCircuit inputs 1)
    (hsize : ∀ v : V, (circuit v).size ≤ s) :
    (∑ v : V, Fintype.card (CircuitGate (circuit v))) ≤ Fintype.card V * s := by
  simp_rw [circuitGate_card_eq_size]
  calc
    (∑ v : V, (circuit v).size) ≤ ∑ _v : V, s := by
      exact Finset.sum_le_sum (fun v _ => hsize v)
    _ = Fintype.card V * s := by simp

theorem circuitLeftQuestion_card {V : Type*} [Fintype V] {inputs : ℕ}
    (H : SimpleGraph V) [DecidableRel H.Adj] [LinearOrder V]
    (circuit : V → SharedBinaryEncoderCircuit inputs 1) :
    Fintype.card (CircuitLeftQuestion H circuit) =
      Fintype.card (CircuitEdgeQuestion H) +
        ((∑ v : V, Fintype.card (CircuitGate (circuit v))) +
          Fintype.card V) := by
  simp [CircuitLeftQuestion]

theorem circuitRightQuestion_card {V : Type*} [Fintype V] {inputs : ℕ}
    (H : SimpleGraph V) [DecidableRel H.Adj] [LinearOrder V]
    (circuit : V → SharedBinaryEncoderCircuit inputs 1) :
    Fintype.card (CircuitRightQuestion H circuit) =
      Fintype.card (CircuitEdgeQuestion H) +
        ((∑ v : V,
          Fintype.card (CircuitGate (circuit v)) * Fintype.card CircuitGatePort) +
          Fintype.card V) := by
  simp [CircuitRightQuestion]

theorem circuitMixedEdge_card {V : Type*} [Fintype V] {inputs : ℕ}
    (H : SimpleGraph V) [DecidableRel H.Adj]
    [LinearOrder V]
    (circuit : V → SharedBinaryEncoderCircuit inputs 1) :
    Fintype.card (CircuitMixedEdge H circuit) =
      Fintype.card (CircuitEdgeQuestion H) +
        ((∑ v : V,
          Fintype.card (CircuitGate (circuit v)) * Fintype.card CircuitGatePort) +
          Fintype.card V) := by
  simp [CircuitMixedEdge]

end
end
end Games.FeigeKilian
