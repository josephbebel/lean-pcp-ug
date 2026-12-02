import Mathlib
import Codes.Spielman.Circuit
import Games.FeigeKilian.Orientation

/-!
# Feige–Kilian: a circuit accepting inputs with few `false` bits

The low-degree game of Section 5.2 of Feige–Kilian uses a circuit that recognizes a fed vertex:
one whose incident edges include at most `k` pointing away from it (`orientationFed`). This file
constructs that circuit as a `SharedBinaryEncoderCircuit` over fan-in-two gates. It keeps a one-hot
counter, with `k + 1` wires, for the number of `false` inputs read so far, so its size is linear in
the number of inputs for fixed `k`.

## Main results

* `thresholdAcceptCircuit_eval_true_iff`: `thresholdAcceptCircuit k n` outputs `true` exactly when
  at most `k` of its `n` inputs are `false`.
* `thresholdAcceptCircuit_size_le`: its size is at most `n * ((k + 1) * 11) + (k + 1) * 4`.
* `thresholdNeighborCircuit_eval_true_iff_orientationFed`: on the neighbors of a vertex of a
  `d`-regular graph, the circuit recognizes `orientationFed`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Codes.Spielman
open SharedBinaryEncoderCircuit
open scoped BigOperators

/-- A circuit graph in which every edge goes from a smaller to a larger node index is acyclic. -/
lemma threshold_no_transgen_self_of_edge_lt {inputs nodes : ℕ}
    (node : Fin nodes → SharedNode inputs nodes)
    (hlt : ∀ u v, SharedNode.edgeTo node u v → (u : ℕ) < v) :
    ∀ g, ¬ Relation.TransGen (SharedNode.edgeTo node) g g := by
  intro g hcycle
  have hpath : ∀ (u v : Fin nodes),
      Relation.TransGen (SharedNode.edgeTo node) u v → (u : ℕ) < v := by
    intro u v h
    induction h with
    | single h => exact hlt _ _ h
    | tail h hnext ih => exact Nat.lt_trans ih (hlt _ _ hnext)
  exact (Nat.lt_irrefl _ (hpath g g hcycle))

/-- The circuit with no inputs whose outputs are the constants `b`. -/
def thresholdConstantCircuit {outputs : ℕ} (b : Fin outputs → Bool) :
    SharedBinaryEncoderCircuit 0 outputs where
  nNodes := outputs
  node := fun i => SharedNode.const (b i)
  gates := ∅
  outputs := id
  gates_are_gates := by simp
  gates_complete := by
    intro g hg
    simp [SharedNode.isGate] at hg
  acyclic := by
    apply threshold_no_transgen_self_of_edge_lt
    intro u v hv
    simp [SharedNode.edgeTo] at hv

/-- The one-gate circuit computing the negation of its single input. -/
def thresholdNotGate : SharedBinaryEncoderCircuit 1 1 where
  nNodes := 2
  node := Fin.lastCases (SharedNode.not ⟨0, by omega⟩)
    (fun i => SharedNode.var i)
  gates := {Fin.last 1}
  outputs := fun _ => Fin.last 1
  gates_are_gates := by
    intro g hg
    simp only [Finset.mem_singleton] at hg
    subst g
    norm_num [Fin.lastCases, SharedNode.isGate]
  gates_complete := by
    intro g
    refine Fin.lastCases ?_ ?_ g
    · intro hg
      simp
    · intro i hg
      have hfalse : False := by
        simp [Fin.lastCases_castSucc, SharedNode.isGate] at hg
      exact hfalse.elim
  acyclic := by
    apply threshold_no_transgen_self_of_edge_lt
    intro u v
    refine Fin.lastCases ?_ ?_ v
    · intro hv
      fin_cases u
      · norm_num [Fin.lastCases, SharedNode.edgeTo]
      · norm_num [Fin.lastCases, SharedNode.edgeTo] at hv
    · intro i hv
      have hfalse : False := by
        simp [Fin.lastCases_castSucc, SharedNode.edgeTo] at hv
      exact hfalse.elim

/-- The one-gate circuit computing the conjunction of its two inputs. -/
def thresholdAndGate : SharedBinaryEncoderCircuit 2 1 where
  nNodes := 3
  node := Fin.lastCases (SharedNode.and ⟨0, by omega⟩ ⟨1, by omega⟩)
    (fun i => SharedNode.var i)
  gates := {Fin.last 2}
  outputs := fun _ => Fin.last 2
  gates_are_gates := by
    intro g hg
    simp only [Finset.mem_singleton] at hg
    subst g
    norm_num [Fin.lastCases, SharedNode.isGate]
  gates_complete := by
    intro g
    refine Fin.lastCases ?_ ?_ g
    · intro hg
      simp
    · intro i hg
      have hfalse : False := by
        simp [Fin.lastCases_castSucc, SharedNode.isGate] at hg
      exact hfalse.elim
  acyclic := by
    apply threshold_no_transgen_self_of_edge_lt
    intro u v
    refine Fin.lastCases ?_ ?_ v
    · intro hv
      fin_cases u
      · norm_num [Fin.lastCases, SharedNode.edgeTo]
      · norm_num [Fin.lastCases, SharedNode.edgeTo]
      · norm_num [Fin.lastCases, SharedNode.edgeTo] at hv
    · intro i hv
      have hfalse : False := by
        simp [Fin.lastCases_castSucc, SharedNode.edgeTo] at hv
      exact hfalse.elim

theorem thresholdNotGate_eval (x : Fin 1 → Bool) :
    thresholdNotGate.evalOutputs x = fun _ => !(x 0) := by
  funext j
  have hj : j = 0 := Fin.eq_zero j
  subst j
  simp only [SharedBinaryEncoderCircuit.evalOutputs]
  change thresholdNotGate.eval x (thresholdNotGate.outputs 0) = !(x 0)
  have hout : thresholdNotGate.outputs 0 =
      Fin.cast (by rfl) (Fin.last 1) := by
    rfl
  rw [hout]
  rw [SharedBinaryEncoderCircuit.eval_eq]
  have hnode : thresholdNotGate.node
      (Fin.cast (by rfl) (Fin.last 1)) =
      SharedNode.not
        (Fin.cast (by rfl)
          (Fin.castSucc (⟨0, by omega⟩ : Fin 1))) := by
    dsimp [thresholdNotGate]
    have hlast : (1 : Fin 2) = Fin.last 1 := by
      ext
      rfl
    rw [hlast]
    rw [Fin.lastCases_last]
  rw [hnode]
  have h0 : thresholdNotGate.eval x
      (Fin.cast (by rfl)
        (Fin.castSucc (⟨0, by omega⟩ : Fin 1))) = x 0 := by
    rw [SharedBinaryEncoderCircuit.eval_eq]
    dsimp [thresholdNotGate]
    have hzero : (0 : Fin 2) = Fin.castSucc (0 : Fin 1) := by
      ext
      rfl
    simp only [hzero, Fin.lastCases_castSucc]
  simp only [h0]

theorem thresholdAndGate_eval (x : Fin 2 → Bool) :
    thresholdAndGate.evalOutputs x = fun _ => (x 0 && x 1) := by
  funext j
  have hj : j = 0 := Fin.eq_zero j
  subst j
  simp only [SharedBinaryEncoderCircuit.evalOutputs]
  change thresholdAndGate.eval x (thresholdAndGate.outputs 0) = (x 0 && x 1)
  have hout : thresholdAndGate.outputs 0 =
      Fin.cast (by rfl) (Fin.last 2) := by
    rfl
  rw [hout]
  rw [SharedBinaryEncoderCircuit.eval_eq]
  have hnode : thresholdAndGate.node
      (Fin.cast (by rfl) (Fin.last 2)) =
      SharedNode.and
        (Fin.cast (by rfl)
          (Fin.castSucc (⟨0, by omega⟩ : Fin 2)))
        (Fin.cast (by rfl)
          (Fin.castSucc (⟨1, by omega⟩ : Fin 2))) := by
    dsimp [thresholdAndGate]
    have hlast : (2 : Fin 3) = Fin.last 2 := by
      ext
      rfl
    rw [hlast]
    rw [Fin.lastCases_last]
  rw [hnode]
  have h0 : thresholdAndGate.eval x
      (Fin.cast (by rfl)
        (Fin.castSucc (⟨0, by omega⟩ : Fin 2))) = x 0 := by
    rw [SharedBinaryEncoderCircuit.eval_eq]
    dsimp [thresholdAndGate]
    have hzero : (0 : Fin 3) = Fin.castSucc (0 : Fin 2) := by
      ext
      rfl
    simp only [hzero, Fin.lastCases_castSucc]
  have h1 : thresholdAndGate.eval x
      (Fin.cast (by rfl)
        (Fin.castSucc (⟨1, by omega⟩ : Fin 2))) = x 1 := by
    rw [SharedBinaryEncoderCircuit.eval_eq]
    dsimp [thresholdAndGate]
    have hone : (1 : Fin 3) = Fin.castSucc (1 : Fin 2) := by
      ext
      rfl
    simp only [hone, Fin.lastCases_castSucc]
  simp only [h0, h1]

/-- The wiring that selects input `a` as the single input of a one-input circuit. -/
def thresholdOneWire {n : ℕ} (a : Fin n) : Fin 1 → Fin n := fun _ => a

/-- The wiring that selects inputs `a` and `b`, in that order, as the two inputs of a two-input
circuit. -/
def thresholdTwoWire {n : ℕ} (a b : Fin n) : Fin 2 → Fin n :=
  Fin.lastCases b (fun _ => a)

/-- The one-gate circuit computing `!x a` on `n` inputs. -/
def thresholdNotOn {n : ℕ} (a : Fin n) : SharedBinaryEncoderCircuit n 1 :=
  compose (wireCircuit (thresholdOneWire a)) thresholdNotGate

/-- The one-gate circuit computing `x a && x b` on `n` inputs. -/
def thresholdAndOn {n : ℕ} (a b : Fin n) : SharedBinaryEncoderCircuit n 1 :=
  compose (wireCircuit (thresholdTwoWire a b)) thresholdAndGate

theorem thresholdNotOn_eval {n : ℕ} (a : Fin n) (x : Fin n → Bool) :
    (thresholdNotOn a).evalOutputs x = fun _ => !(x a) := by
  change (compose (wireCircuit (thresholdOneWire a)) thresholdNotGate).evalOutputs x = _
  rw [compose_evalOutputs, thresholdNotGate_eval, wireCircuit_evalOutputs]
  funext j
  have hj : j = 0 := Fin.eq_zero j
  subst j
  rfl

theorem thresholdAndOn_eval {n : ℕ} (a b : Fin n) (x : Fin n → Bool) :
    (thresholdAndOn a b).evalOutputs x = fun _ => (x a && x b) := by
  change (compose (wireCircuit (thresholdTwoWire a b)) thresholdAndGate).evalOutputs x = _
  rw [compose_evalOutputs, thresholdAndGate_eval, wireCircuit_evalOutputs]
  funext j
  have hj : j = 0 := Fin.eq_zero j
  subst j
  rfl

theorem thresholdNotGate_size : thresholdNotGate.size = 1 := by
  rfl

theorem thresholdAndGate_size : thresholdAndGate.size = 1 := by
  rfl

theorem thresholdNotOn_size {n : ℕ} (a : Fin n) :
    (thresholdNotOn a).size = 1 := by
  simp [thresholdNotOn, compose_size, thresholdNotGate_size, wireCircuit_size]

theorem thresholdAndOn_size {n : ℕ} (a b : Fin n) :
    (thresholdAndOn a b).size = 1 := by
  simp [thresholdAndOn, compose_size, thresholdAndGate_size, wireCircuit_size]

/-- The disjunction of two inputs, built by De Morgan as `!(!x 0 && !x 1)` from four gates. -/
def thresholdOrGate : SharedBinaryEncoderCircuit 2 1 :=
  compose
    (compose
      (parallel (thresholdNotOn (0 : Fin 2)) (thresholdNotOn (1 : Fin 2)))
      thresholdAndGate)
    thresholdNotGate

theorem thresholdOrGate_eval (x : Fin 2 → Bool) :
    thresholdOrGate.evalOutputs x = fun _ => (x 0 || x 1) := by
  change (compose
      (compose
        (parallel (thresholdNotOn (0 : Fin 2)) (thresholdNotOn (1 : Fin 2)))
        thresholdAndGate)
      thresholdNotGate).evalOutputs x = _
  rw [compose_evalOutputs, thresholdNotGate_eval]
  funext j
  have hj : j = 0 := Fin.eq_zero j
  subst j
  rw [compose_evalOutputs, thresholdAndGate_eval, parallel_evalOutputs,
    thresholdNotOn_eval, thresholdNotOn_eval]
  cases x 0 <;> cases x 1 <;> rfl

theorem thresholdOrGate_size : thresholdOrGate.size = 4 := by
  simp [thresholdOrGate, compose_size, parallel_size, thresholdNotOn_size,
    thresholdNotGate_size, thresholdAndGate_size]

/-- The circuit with `outputs` outputs whose `j`-th output is the single output of `cs j`, all
reading the same inputs. -/
def thresholdParallel {inputs : ℕ} : {outputs : ℕ} →
    (Fin outputs → SharedBinaryEncoderCircuit inputs 1) →
      SharedBinaryEncoderCircuit inputs outputs
  | 0, _ => wireCircuit (fun i : Fin 0 => Fin.elim0 i)
  | outputs + 1, cs =>
      parallel (thresholdParallel (fun j => cs j.castSucc))
        (cs (Fin.last outputs))

theorem thresholdParallel_eval {inputs outputs : ℕ}
    (cs : Fin outputs → SharedBinaryEncoderCircuit inputs 1)
    (x : Fin inputs → Bool) :
    (thresholdParallel cs).evalOutputs x = fun j => (cs j).evalOutputs x 0 := by
  induction outputs with
  | zero =>
      funext j
      exact Fin.elim0 j
  | succ outputs ih =>
      funext j
      induction j using Fin.addCases with
      | left j =>
          change (parallel (thresholdParallel (fun j => cs j.castSucc))
            (cs (Fin.last outputs))).evalOutputs x (Fin.castAdd 1 j) = _
          rw [parallel_evalOutputs]
          simpa [Fin.append_left, Fin.castAdd, Fin.castSucc] using
            congrFun (ih (fun j => cs j.castSucc)) j
      | right j =>
          have hj : j = 0 := Fin.eq_zero j
          subst j
          change (parallel (thresholdParallel (fun j => cs j.castSucc))
            (cs (Fin.last outputs))).evalOutputs x (Fin.natAdd outputs 0) = _
          rw [parallel_evalOutputs]
          have hlast : Fin.last outputs = Fin.natAdd outputs 0 := by
            ext
            rfl
          rw [hlast]
          simp [Fin.append_right]

theorem thresholdParallel_size_le {inputs outputs s : ℕ}
    (cs : Fin outputs → SharedBinaryEncoderCircuit inputs 1)
    (hcs : ∀ j, (cs j).size ≤ s) :
    (thresholdParallel cs).size ≤ outputs * s := by
  induction outputs with
  | zero => simp [thresholdParallel, wireCircuit_size]
  | succ outputs ih =>
      have htail := ih (fun j => cs j.castSucc) (fun j => hcs j.castSucc)
      have hlast := hcs (Fin.last outputs)
      simp only [thresholdParallel, parallel_size]
      simpa [Nat.succ_mul] using Nat.add_le_add htail hlast

/-- The conjunction of the outputs of two one-output circuits on the same inputs. -/
def thresholdAndOutputs {n : ℕ}
    (A B : SharedBinaryEncoderCircuit n 1) : SharedBinaryEncoderCircuit n 1 :=
  compose (parallel A B) thresholdAndGate

theorem thresholdAndOutputs_eval {n : ℕ}
    (A B : SharedBinaryEncoderCircuit n 1) (x : Fin n → Bool) :
    (thresholdAndOutputs A B).evalOutputs x =
      fun _ => ((A.evalOutputs x) 0 && (B.evalOutputs x) 0) := by
  change (compose (parallel A B) thresholdAndGate).evalOutputs x = _
  rw [compose_evalOutputs, thresholdAndGate_eval, parallel_evalOutputs]
  funext j
  have hj : j = 0 := Fin.eq_zero j
  subst j
  have hzero : (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) := by
    ext
    rfl
  have hone : (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) := by
    ext
    rfl
  simp only [hzero, hone, Fin.append_left, Fin.append_right, evalOutputs_apply]

theorem thresholdAndOutputs_size {n : ℕ}
    (A B : SharedBinaryEncoderCircuit n 1) :
    (thresholdAndOutputs A B).size = A.size + B.size + 1 := by
  simp [thresholdAndOutputs, compose_size, parallel_size, thresholdAndGate_size]

/-- The disjunction of the outputs of two one-output circuits on the same inputs. -/
def thresholdOrOutputs {n : ℕ}
    (A B : SharedBinaryEncoderCircuit n 1) : SharedBinaryEncoderCircuit n 1 :=
  compose (parallel A B) thresholdOrGate

theorem thresholdOrOutputs_eval {n : ℕ}
    (A B : SharedBinaryEncoderCircuit n 1) (x : Fin n → Bool) :
    (thresholdOrOutputs A B).evalOutputs x =
      fun _ => ((A.evalOutputs x) 0 || (B.evalOutputs x) 0) := by
  change (compose (parallel A B) thresholdOrGate).evalOutputs x = _
  rw [compose_evalOutputs, thresholdOrGate_eval, parallel_evalOutputs]
  funext j
  have hj : j = 0 := Fin.eq_zero j
  subst j
  have hzero : (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) := by
    ext
    rfl
  have hone : (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) := by
    ext
    rfl
  simp only [hzero, hone, Fin.append_left, Fin.append_right, evalOutputs_apply]

theorem thresholdOrOutputs_size {n : ℕ}
    (A B : SharedBinaryEncoderCircuit n 1) :
    (thresholdOrOutputs A B).size = A.size + B.size + 4 := by
  simp [thresholdOrOutputs, compose_size, parallel_size, thresholdOrGate_size]

/-- The input wire of the step circuit carrying counter position `j`: the first `k + 1` inputs hold
the one-hot counter. -/
def thresholdStateInput {k : ℕ} (j : Fin (k + 1)) : Fin (k + 2) := j.castSucc

/-- The input wire of the step circuit carrying the new input bit: the last of the `k + 2`
inputs. -/
def thresholdFreshInput (k : ℕ) : Fin (k + 2) := Fin.last (k + 1)

/-- Output `j` of one counter update: given the one-hot counter `s` and a new bit `b`, position
`0` becomes `s 0 && b` and position `i + 1` becomes `(s (i + 1) && b) || (s i && !b)`, so the
counter advances by one exactly when `b` is `false`. -/
def thresholdStepOutput (k : ℕ) (j : Fin (k + 1)) :
    SharedBinaryEncoderCircuit (k + 2) 1 :=
  Fin.cases
    (thresholdAndOn (thresholdStateInput (0 : Fin (k + 1)))
      (thresholdFreshInput k))
    (fun i =>
      thresholdOrOutputs
        (thresholdAndOn (thresholdStateInput i.succ) (thresholdFreshInput k))
        (thresholdAndOutputs
          (wireCircuit (thresholdOneWire (thresholdStateInput i.castSucc)))
          (thresholdNotOn (thresholdFreshInput k))))
    j

theorem thresholdStepOutput_eval {k : ℕ} (s : Fin (k + 1) → Bool) (b : Bool)
    (j : Fin (k + 1)) :
    (thresholdStepOutput k j).evalOutputs (Fin.snoc s b) 0 =
      Fin.cases
        (s 0 && b)
        (fun i => (s i.succ && b) || (s i.castSucc && !b)) j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · change (thresholdAndOn (thresholdStateInput (0 : Fin (k + 1)))
      (thresholdFreshInput k)).evalOutputs (Fin.snoc s b) 0 = _
    rw [thresholdAndOn_eval]
    simp [thresholdStateInput, thresholdFreshInput]
  · change (thresholdOrOutputs
      (thresholdAndOn (thresholdStateInput i.succ) (thresholdFreshInput k))
      (thresholdAndOutputs
        (wireCircuit (thresholdOneWire (thresholdStateInput i.castSucc)))
        (thresholdNotOn (thresholdFreshInput k)))).evalOutputs (Fin.snoc s b) 0 = _
    rw [thresholdOrOutputs_eval, thresholdAndOn_eval, thresholdAndOutputs_eval,
      wireCircuit_evalOutputs, thresholdNotOn_eval]
    simp only [thresholdStateInput, thresholdFreshInput, thresholdOneWire, Fin.cases_succ,
      Fin.snoc_castSucc, Fin.snoc_last]

/-- One update of the one-hot counter of `false` inputs, with the `k + 1` outputs of
`thresholdStepOutput`. A count above `k` leaves all outputs `false`. -/
def thresholdStep (k : ℕ) : SharedBinaryEncoderCircuit (k + 2) (k + 1) :=
  thresholdParallel (thresholdStepOutput k)

theorem thresholdStep_eval {k : ℕ} (s : Fin (k + 1) → Bool) (b : Bool) :
    (thresholdStep k).evalOutputs (Fin.snoc s b) =
      Fin.cases
        (s 0 && b)
        (fun i => (s i.succ && b) || (s i.castSucc && !b)) := by
  change (thresholdParallel (thresholdStepOutput k)).evalOutputs (Fin.snoc s b) = _
  rw [thresholdParallel_eval]
  funext j
  exact thresholdStepOutput_eval s b j

theorem thresholdStepOutput_size_le {k : ℕ} (j : Fin (k + 1)) :
    (thresholdStepOutput k j).size ≤ 11 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [thresholdStepOutput, thresholdAndOn_size]
  · simp [thresholdStepOutput, thresholdOrOutputs_size, thresholdAndOutputs_size,
      thresholdAndOn_size, thresholdNotOn_size, wireCircuit_size]

theorem thresholdStep_size_le (k : ℕ) :
    (thresholdStep k).size ≤ (k + 1) * 11 := by
  exact thresholdParallel_size_le (thresholdStepOutput k)
    (fun j => thresholdStepOutput_size_le j)

/-- The number of `false` entries of a Boolean vector. -/
def thresholdFalseCount {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i = false then 1 else 0

theorem thresholdFalseCount_snoc {n : ℕ} (x : Fin n → Bool) (b : Bool) :
    thresholdFalseCount (Fin.snoc x b) =
      thresholdFalseCount x + if b = false then 1 else 0 := by
  unfold thresholdFalseCount
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem thresholdFalseCount_castSucc_last {n : ℕ} (x : Fin (n + 1) → Bool) :
    thresholdFalseCount x =
      thresholdFalseCount (fun i : Fin n => x i.castSucc) +
        if x (Fin.last n) = false then 1 else 0 := by
  unfold thresholdFalseCount
  rw [Fin.sum_univ_castSucc]

theorem thresholdStep_true_iff {k c : ℕ} (s : Fin (k + 1) → Bool)
    (hs : ∀ j, s j = true ↔ c = (j : ℕ)) (b : Bool) (j : Fin (k + 1)) :
    (Fin.cases
      (s 0 && b)
      (fun i => (s i.succ && b) || (s i.castSucc && !b)) j) = true ↔
      c + (if b = false then 1 else 0) = (j : ℕ) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · cases b <;> simp [hs]
  · cases b <;> simp [hs]

/-- The counter circuit on `n` inputs: its output `j` (for `j ≤ k`) is `true` exactly when exactly
`j` inputs are `false` (`thresholdStateCircuit_eval_true_iff`). It applies `thresholdStep` to the
inputs one at a time, starting from the counter for `0`. -/
def thresholdStateCircuit (k : ℕ) : (n : ℕ) →
    SharedBinaryEncoderCircuit n (k + 1)
  | 0 => thresholdConstantCircuit (fun j => decide ((0 : ℕ) = (j : ℕ)))
  | n + 1 =>
      compose
        (parallel
          (compose (wireCircuit (fun i : Fin n => i.castSucc))
            (thresholdStateCircuit k n))
          (wireCircuit (fun _ : Fin 1 => Fin.last n)))
        (thresholdStep k)

theorem thresholdConstantCircuit_eval {outputs : ℕ} (b : Fin outputs → Bool)
    (x : Fin 0 → Bool) :
    (thresholdConstantCircuit b).evalOutputs x = b := by
  funext j
  rw [evalOutputs_apply, eval_eq]
  rfl

theorem thresholdStateCircuit_eval_true_iff {k n : ℕ}
    (x : Fin n → Bool) (j : Fin (k + 1)) :
    (thresholdStateCircuit k n).evalOutputs x j = true ↔
      thresholdFalseCount x = (j : ℕ) := by
  induction n generalizing j with
  | zero =>
      change (thresholdConstantCircuit (fun j => decide ((0 : ℕ) = (j : ℕ)))).evalOutputs x j = true ↔ _
      rw [thresholdConstantCircuit_eval]
      simp [thresholdFalseCount]
  | succ n ih =>
      let prefixInput : Fin n → Bool := fun i => x i.castSucc
      let b : Bool := x (Fin.last n)
      let previous : SharedBinaryEncoderCircuit (n + 1) (k + 1) :=
        compose (wireCircuit (fun i : Fin n => i.castSucc))
          (thresholdStateCircuit k n)
      let current : SharedBinaryEncoderCircuit (n + 1) 1 :=
        wireCircuit (fun _ : Fin 1 => Fin.last n)
      have hprevious : previous.evalOutputs x =
          (thresholdStateCircuit k n).evalOutputs prefixInput := by
        simp [previous, prefixInput, compose_evalOutputs, wireCircuit_evalOutputs]
      have hcurrent : current.evalOutputs x = fun _ => b := by
        dsimp [current]
        rw [wireCircuit_evalOutputs]
      have hparallel : (parallel previous current).evalOutputs x =
          Fin.snoc ((thresholdStateCircuit k n).evalOutputs prefixInput) b := by
        rw [parallel_evalOutputs, hprevious, hcurrent]
        simpa using
          (Fin.append_right_eq_snoc
            ((thresholdStateCircuit k n).evalOutputs prefixInput)
            (fun _ : Fin 1 => b))
      have hcount : thresholdFalseCount x =
          thresholdFalseCount prefixInput + if b = false then 1 else 0 := by
        simpa [prefixInput, b] using thresholdFalseCount_castSucc_last x
      change (compose (parallel previous current) (thresholdStep k)).evalOutputs x j = true ↔ _
      rw [compose_evalOutputs, hparallel, thresholdStep_eval]
      rw [thresholdStep_true_iff _ (fun i => ih prefixInput i) _ j]
      exact hcount.symm ▸ Iff.rfl

/-- The disjunction of all `n` inputs (constant `false` for `n = 0`). -/
def thresholdAnyCircuit : (n : ℕ) → SharedBinaryEncoderCircuit n 1
  | 0 => thresholdConstantCircuit (fun _ => false)
  | n + 1 =>
      thresholdOrOutputs
        (wireCircuit (fun _ : Fin 1 => 0))
        (compose (wireCircuit (fun i : Fin n => i.succ))
          (thresholdAnyCircuit n))

theorem thresholdAnyCircuit_eval_true_iff {n : ℕ} (x : Fin n → Bool) :
    (thresholdAnyCircuit n).evalOutputs x 0 = true ↔
      ∃ i : Fin n, x i = true := by
  induction n with
  | zero =>
      change (thresholdConstantCircuit (fun _ : Fin 1 => false)).evalOutputs x 0 = true ↔ _
      rw [thresholdConstantCircuit_eval]
      simp
  | succ n ih =>
      change (thresholdOrOutputs
        (wireCircuit (fun _ : Fin 1 => 0))
        (compose (wireCircuit (fun i : Fin n => i.succ))
          (thresholdAnyCircuit n))).evalOutputs x 0 = true ↔ _
      rw [thresholdOrOutputs_eval]
      have hhead : (wireCircuit (fun _ : Fin 1 => 0)).evalOutputs x 0 = x 0 := by
        rw [wireCircuit_evalOutputs]
      have htail :
          (compose (wireCircuit (fun i : Fin n => i.succ))
              (thresholdAnyCircuit n)).evalOutputs x 0 =
            (thresholdAnyCircuit n).evalOutputs (fun i : Fin n => x i.succ) 0 := by
        rw [compose_evalOutputs, wireCircuit_evalOutputs]
      rw [hhead, htail, Bool.or_eq_true_iff, ih]
      constructor
      · intro h
        rcases h with hzero | htail
        · exact ⟨0, hzero⟩
        · obtain ⟨i, hi⟩ := htail
          exact ⟨i.succ, hi⟩
      · rintro ⟨i, hi⟩
        revert hi
        refine Fin.cases ?_ (fun j => ?_) i
        · intro hi
          exact Or.inl hi
        · intro hi
          exact Or.inr ⟨j, hi⟩

/-- The threshold circuit: on `n` inputs it outputs `true` exactly when at most `k` inputs are
`false`. It is the disjunction of the outputs of `thresholdStateCircuit k n`. -/
def thresholdAcceptCircuit (k n : ℕ) :
    SharedBinaryEncoderCircuit n 1 :=
  compose (thresholdStateCircuit k n) (thresholdAnyCircuit (k + 1))

/-- `thresholdAcceptCircuit k n` outputs `true` exactly when at most `k` of its inputs are
`false`. -/
theorem thresholdAcceptCircuit_eval_true_iff {k n : ℕ}
    (x : Fin n → Bool) (j : Fin 1) :
    (thresholdAcceptCircuit k n).evalOutputs x j = true ↔
      thresholdFalseCount x ≤ k := by
  have hj : j = 0 := Fin.eq_zero j
  subst j
  change (compose (thresholdStateCircuit k n) (thresholdAnyCircuit (k + 1))).evalOutputs x 0 = true ↔ _
  rw [compose_evalOutputs]
  rw [thresholdAnyCircuit_eval_true_iff]
  constructor
  · rintro ⟨j, hj⟩
    have hcount := (thresholdStateCircuit_eval_true_iff x j).mp hj
    omega
  · intro hcount
    let j : Fin (k + 1) := ⟨thresholdFalseCount x, by omega⟩
    refine ⟨j, ?_⟩
    exact (thresholdStateCircuit_eval_true_iff x j).mpr rfl

theorem thresholdAnyCircuit_size_le (n : ℕ) :
    (thresholdAnyCircuit n).size ≤ 4 * n := by
  induction n with
  | zero =>
      simp [thresholdAnyCircuit, thresholdConstantCircuit, size]
  | succ n ih =>
      simp only [thresholdAnyCircuit, thresholdOrOutputs_size, compose_size, wireCircuit_size,
        Nat.zero_add]
      calc
        (thresholdAnyCircuit n).size + 4 ≤ 4 * n + 4 :=
          Nat.add_le_add ih (le_refl 4)
        _ = 4 * (n + 1) := by
          simp [Nat.mul_succ, Nat.add_comm]

theorem thresholdStateCircuit_size_le (k n : ℕ) :
    (thresholdStateCircuit k n).size ≤ n * ((k + 1) * 11) := by
  induction n with
  | zero =>
      simp [thresholdStateCircuit, thresholdConstantCircuit, size]
  | succ n ih =>
      simp only [thresholdStateCircuit, compose_size, parallel_size, wireCircuit_size,
        Nat.zero_add, Nat.add_zero]
      calc
        (thresholdStateCircuit k n).size + (thresholdStep k).size ≤
            n * ((k + 1) * 11) + ((k + 1) * 11) :=
          Nat.add_le_add ih (thresholdStep_size_le k)
        _ = (n + 1) * ((k + 1) * 11) := by
          simp [Nat.succ_mul]

/-- The threshold circuit has size at most `n * ((k + 1) * 11) + (k + 1) * 4`, linear in the number
of inputs for fixed `k`. -/
theorem thresholdAcceptCircuit_size_le (k n : ℕ) :
    (thresholdAcceptCircuit k n).size ≤
      n * ((k + 1) * 11) + (k + 1) * 4 := by
  simp only [thresholdAcceptCircuit, compose_size]
  calc
    (thresholdStateCircuit k n).size + (thresholdAnyCircuit (k + 1)).size ≤
        n * ((k + 1) * 11) + (k + 1) * 4 :=
      Nat.add_le_add (thresholdStateCircuit_size_le k n)
        (by simpa [Nat.mul_comm] using thresholdAnyCircuit_size_le (k + 1))

/-! ### The incident-edge specialization

For a `d`-regular graph, the `d` inputs of the threshold circuit are indexed by an arbitrary
enumeration of the neighbors of the queried vertex. `thresholdNeighborEquiv` is this enumeration;
it connects the circuit inputs to the `neighborFinset` used by `orientationFed`.
-/

/-- An enumeration of the neighbors of `v` in a `d`-regular graph by `Fin d`. -/
def thresholdNeighborEquiv {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (d : ℕ) (hreg : H.IsRegularOfDegree d) (v : V) :
    Fin d ≃ {u : V // u ∈ H.neighborFinset v} :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, H.card_neighborFinset_eq_degree, hreg.degree_eq])).symm

/-- The input to the threshold circuit at `v`: the answer `o` read on the neighbors of `v`, in the
order of `thresholdNeighborEquiv`. -/
def thresholdNeighborInput {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (d : ℕ) (hreg : H.IsRegularOfDegree d) (v : V) (o : V → Bool) :
    Fin d → Bool :=
  fun i => o (thresholdNeighborEquiv H d hreg v i).1

theorem thresholdNeighborInput_falseCount {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (d : ℕ) (hreg : H.IsRegularOfDegree d) (v : V) (o : V → Bool) :
    thresholdFalseCount (thresholdNeighborInput H d hreg v o) =
      ((H.neighborFinset v).filter (fun u => o u = false)).card := by
  classical
  unfold thresholdFalseCount
  calc
    (∑ i : Fin d, if o (thresholdNeighborEquiv H d hreg v i).1 = false then 1 else 0) =
        ∑ u : {u : V // u ∈ H.neighborFinset v},
          if o u.1 = false then 1 else 0 := by
      apply Fintype.sum_equiv (thresholdNeighborEquiv H d hreg v)
      intro i
      rfl
    _ = _ := by
      rw [← Finset.sum_subtype (H.neighborFinset v) (fun u => by simp)
        (fun u => if o u = false then 1 else 0)]
      exact Finset.sum_boole (fun u : V => o u = false) (H.neighborFinset v)

/-- On the neighbors of `v` in a `d`-regular graph, `thresholdAcceptCircuit k d` outputs `true`
exactly when `v` is fed by `o`, that is, when at most `k` neighbors `u` have `o u = false`. -/
theorem thresholdNeighborCircuit_eval_true_iff_orientationFed {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (k d : ℕ) (hreg : H.IsRegularOfDegree d) (v : V) (o : V → Bool) :
    (thresholdAcceptCircuit k d).evalOutputs
        (thresholdNeighborInput H d hreg v o) 0 = true ↔
      orientationFed H k v o := by
  rw [thresholdAcceptCircuit_eval_true_iff]
  unfold orientationFed
  rw [thresholdNeighborInput_falseCount]

end
end
end Games.FeigeKilian
