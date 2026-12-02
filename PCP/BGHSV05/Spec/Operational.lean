import PCP.BGHSV05.Spec.QueryCircuitComposition
import PCP.BGHSV05.Coloring.DeBruijnGraph

/-!
# Operational verifier machines (Section 7)

This file gives an operational form of the verifier machines of Proposition 7.2 of Ben-Sasson,
Goldreich, Harsha, Sudan and Vadhan, *Short PCPs Verifiable in Polylogarithmic Time*. The semantic
`MachineVerifierSpecification.run` (in `PCP.BGHSV05.Basic`) is an arbitrary function. Here the
output is instead produced by a deterministic single-tape Turing machine execution
(`OperationalMachineVerifierSpecification`), the structural work of evaluating a circuit-backed
query is counted, and the semantic specification is recovered by `toSemantic`.

The runtime predicate `RuntimeBound` is a statement about the concrete transition count, the
finite output scan and the query and decision work; it is not a runtime bound stored as a field
of `MachineVerifierSpecification`. Instantiating the input word and output record with the paper's
universal-machine encoding is done in `PCP.BGHSV05.Spec.OutputRecord` and
`PCP.BGHSV05.Spec.UniversalTransport`.
-/

namespace PCP.BGHSV05
section

noncomputable section

namespace BoolCircuit

/-! ### Structural cost of Boolean evaluation -/

/-- Unit-cost evaluation work, counted gate-by-gate in the same DAG model as `size`. -/
def evalCost : {n : ℕ} → BoolCircuit n → ℕ
  | _, .var _ => 1
  | _, .const _ => 1
  | _, .not a => evalCost a + 1
  | _, .and a b => evalCost a + evalCost b + 1
  | _, .letIn e b => evalCost e + evalCost b

@[simp] theorem evalCost_eq_size {n : ℕ} (C : BoolCircuit n) :
    C.evalCost = C.size := by
  induction C with
  | var => rfl
  | const => rfl
  | not a ih => simp [evalCost, BoolCircuit.size, ih]
  | and a b iha ihb => simp [evalCost, BoolCircuit.size, iha, ihb]
  | letIn e b ihe ihb => simp [evalCost, BoolCircuit.size, ihe, ihb]

end BoolCircuit

namespace MachineSpecQueryCircuit

/-! ### Cost of evaluating a query circuit -/

/-- Structural description size of all output-bit circuits of a query circuit. -/
def descriptionSize {Alphabet : Type*} {N k : ℕ}
    (C : MachineSpecQueryCircuit Alphabet N k) : ℕ :=
  ∑ b : Fin C.outputBits, (C.bits b).size

/-- Work for evaluating every output bit once at one query index. -/
def evaluationCost {Alphabet : Type*} {N k : ℕ}
    (C : MachineSpecQueryCircuit Alphabet N k) : ℕ :=
  ∑ b : Fin C.outputBits, (C.bits b).evalCost

theorem evaluationCost_eq_descriptionSize {Alphabet : Type*} {N k : ℕ}
    (C : MachineSpecQueryCircuit Alphabet N k) :
    C.evaluationCost = C.descriptionSize := by
  simp only [evaluationCost, descriptionSize, BoolCircuit.evalCost_eq_size]

/-- The total structural work of evaluating every emitted query once. -/
def totalEvaluationCost {Alphabet : Type*} {N k : ℕ}
    (C : MachineSpecQueryCircuit Alphabet N k) : ℕ :=
  ∑ _ : Fin k, C.evaluationCost

theorem totalEvaluationCost_eq_queryCount_mul_descriptionSize
    {Alphabet : Type*} {N k : ℕ} (C : MachineSpecQueryCircuit Alphabet N k) :
    C.totalEvaluationCost = k * C.descriptionSize := by
  simp [totalEvaluationCost, evaluationCost_eq_descriptionSize]

end MachineSpecQueryCircuit

/-! ### A concrete deterministic tape execution -/

/-- A total, unbounded-tape configuration for the deterministic transition function from §4.
Unlike `TMConfig`, this configuration never falls off a finite window; it is the operational
machine used for verifier execution, while `TMConfig` remains the finite-window relation used by
the de Bruijn reduction. -/
structure TapeConfig (Γ Q : Type*) where
  tape : ℕ → Γ
  head : ℕ
  state : Q

namespace TapeConfig

/-! ### Finite input words on the unbounded tape -/

/-- The standard initial configuration for a finite word: the word occupies cells starting at zero,
every later cell is blank, and the head starts at the left edge in the designated start state. The
word is already present as the machine's input; constructing this configuration is therefore not
counted as verifier work. -/
def loadWord (blank : Γ) (qStart : Q) (w : List Γ) : TapeConfig Γ Q :=
  { tape := fun i => w.getD i blank
    head := 0
    state := qStart }

@[simp] theorem loadWord_tape (blank : Γ) (qStart : Q) (w : List Γ) (i : Fin w.length) :
    (loadWord blank qStart w).tape i = w.get i := by
  simp [loadWord, List.getD_eq_getElem?_getD]

@[simp] theorem loadWord_head (blank : Γ) (qStart : Q) (w : List Γ) :
    (loadWord blank qStart w).head = 0 := rfl

@[simp] theorem loadWord_state (blank : Γ) (qStart : Q) (w : List Γ) :
    (loadWord blank qStart w).state = qStart := rfl

/-- Read a finite contiguous tape segment. The segment is total because the operational tape is
unbounded; the caller supplies its starting cell and width as the output-format convention. -/
def readSegment (c : TapeConfig Γ Q) (start width : ℕ) : Fin width → Γ :=
  fun i => c.tape (start + i)

@[simp] theorem readSegment_loadWord_zero (blank : Γ) (qStart : Q) (w : List Γ) :
    readSegment (loadWord blank qStart w) 0 w.length = w.get := by
  funext i
  simp [readSegment]

/-- Move a head position one cell in direction `d`, saturating at the left edge `0`. -/
def move (p : ℕ) : TMDir → ℕ
  | .left => p - 1
  | .stay => p
  | .right => p + 1

theorem move_le_succ (p : ℕ) (d : TMDir) :
    move p d ≤ p + 1 := by
  cases d with
  | left => simp [move]; omega
  | stay => simp [move]
  | right => simp [move]

/-- One deterministic TM transition, with the left edge of the natural-number tape saturating at
zero. -/
def step (M : TuringMachine Γ Q) (c : TapeConfig Γ Q) : TapeConfig Γ Q :=
  let out := M.δ c.state (c.tape c.head)
  { tape := Function.update c.tape c.head out.2.1
    head := move c.head out.2.2
    state := out.1 }

theorem step_head_le_succ (M : TuringMachine Γ Q) (c : TapeConfig Γ Q) :
    (step M c).head ≤ c.head + 1 := by
  simp [step, move_le_succ]

/-- The configuration after exactly `n` deterministic transitions. -/
def run (M : TuringMachine Γ Q) : ℕ → TapeConfig Γ Q → TapeConfig Γ Q
  | 0, c => c
  | n + 1, c => run M n (step M c)

@[simp] theorem run_zero (M : TuringMachine Γ Q) (c : TapeConfig Γ Q) :
    run M 0 c = c := rfl

@[simp] theorem run_succ (M : TuringMachine Γ Q) (n : ℕ) (c : TapeConfig Γ Q) :
    run M (n + 1) c = run M n (step M c) := rfl

theorem run_add (M : TuringMachine Γ Q) (a b : ℕ) (c : TapeConfig Γ Q) :
    run M (a + b) c = run M b (run M a c) := by
  induction a generalizing c with
  | zero => simp [run]
  | succ a ih =>
      simpa [Nat.succ_add, run] using ih (c := step M c)

theorem run_head_le_add (M : TuringMachine Γ Q) (n : ℕ) (c : TapeConfig Γ Q) :
    (run M n c).head ≤ c.head + n := by
  induction n generalizing c with
  | zero => simp [run]
  | succ n ih =>
      calc
        (run M (n + 1) c).head = (run M n (step M c)).head := by rw [run_succ]
        _ ≤ (step M c).head + n := ih (c := step M c)
        _ ≤ (c.head + 1) + n := Nat.add_le_add_right (step_head_le_succ M c) n
        _ = c.head + (n + 1) := by omega

theorem run_loaded_head_le (M : TuringMachine Γ Q) (n : ℕ)
    (blank : Γ) (qStart : Q) (w : List Γ) :
    (run M n (loadWord blank qStart w)).head ≤ n := by
  simpa using run_head_le_add M n (loadWord blank qStart w)

end TapeConfig

/-! ### Operational verifier specifications -/

/-- A verifier specification whose output is decoded from the tape of a deterministic TM.
The input is a finite word already present on the initial tape, as in the standard TM model.  The
output decoder consumes a finite tape segment, so its scan cost is explicit in `runtimeCost`; a
concrete instance supplies the layout and decoding maps. -/
structure OperationalMachineVerifierSpecification
    (Alphabet : Type*) (M M' : MachineSpecMachine Alphabet) (r ℓ : ℕ → ℕ) where
  Γ : Type
  Q : Type
  machine : TuringMachine Γ Q
  /-- The blank symbol used outside the finite encoded input word. -/
  blank : Γ
  /-- The state in which the verifier starts scanning its encoded input. -/
  qStart : Q
  /-- Finite tape encoding of the explicit input, lengths, and random string. -/
  inputWord : ∀ (x : List Alphabet) (T K : ℕ), T ≥ x.length + K →
    Fin (2 ^ r T) → List Γ
  steps : ∀ (x : List Alphabet) (T K : ℕ), T ≥ x.length + K →
    Fin (2 ^ r T) → ℕ
  /-- First tape cell of the finite output record after the machine halts. -/
  outputStart : ∀ (x : List Alphabet) (T K : ℕ), T ≥ x.length + K →
    Fin (2 ^ r T) → ℕ
  /-- Number of tape cells in the finite output record. -/
  outputLength : ∀ (x : List Alphabet) (T K : ℕ), T ≥ x.length + K →
    Fin (2 ^ r T) → ℕ
  decode : ∀ (x : List Alphabet) (T K : ℕ) (hT : T ≥ x.length + K)
    (R : Fin (2 ^ r T)), (Fin (outputLength x T K hT R) → Γ) →
      MachineSpecOutput Alphabet (K + ℓ T)

namespace OperationalMachineVerifierSpecification

variable {Alphabet : Type*} {M M' : MachineSpecMachine Alphabet} {r ℓ : ℕ → ℕ}

/-- The output produced by executing the verifier TM for its prescribed number of steps and
decoding the output segment of the final tape. -/
def run (P : OperationalMachineVerifierSpecification Alphabet M M' r ℓ)
    (x : List Alphabet) (T K : ℕ) (hT : T ≥ x.length + K) (R : Fin (2 ^ r T)) :
    MachineSpecOutput Alphabet (K + ℓ T) :=
  let c := TapeConfig.run P.machine (P.steps x T K hT R)
    (TapeConfig.loadWord P.blank P.qStart (P.inputWord x T K hT R))
  P.decode x T K hT R
    (TapeConfig.readSegment c (P.outputStart x T K hT R) (P.outputLength x T K hT R))

/-- Forgetting the operational implementation yields the semantic Definition 7.1 object. -/
def toSemantic (P : OperationalMachineVerifierSpecification Alphabet M M' r ℓ) :
    MachineVerifierSpecification Alphabet M M' r ℓ where
  run := P.run

/-- The work counted for one verifier invocation and all subsequent query evaluations and
target-machine steps.  The machine's `steps` account for constructing the output record, and the
explicit output-segment term charges reading that record before the query and decision work. -/
def runtimeCost (P : OperationalMachineVerifierSpecification Alphabet M M' r ℓ)
    (x : List Alphabet) (T K : ℕ) (hT : T ≥ x.length + K) (R : Fin (2 ^ r T)) : ℕ :=
  let out := P.run x T K hT R
  P.steps x T K hT R + P.outputLength x T K hT R + out.Q.totalEvaluationCost + out.T'

/-- The running-time bound `τ(T,n)` of Proposition 7.2 for an operational machine: for every
input, length parameters and random string, `runtimeCost` is at most `τ T x.length`. This is a
proposition about the concrete transition count and returned circuit, not a field that can be
asserted while constructing a semantic verifier. -/
def RuntimeBound (P : OperationalMachineVerifierSpecification Alphabet M M' r ℓ)
    (τ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (x : List Alphabet) (T K : ℕ) (hT : T ≥ x.length + K) (R : Fin (2 ^ r T)),
    P.runtimeCost x T K hT R ≤ τ T x.length

theorem runtimeCost_eq_steps_queries_decision
    (P : OperationalMachineVerifierSpecification Alphabet M M' r ℓ)
    (x : List Alphabet) (T K : ℕ) (hT : T ≥ x.length + K) (R : Fin (2 ^ r T)) :
    P.runtimeCost x T K hT R =
      P.steps x T K hT R +
        P.outputLength x T K hT R +
        (P.run x T K hT R).k * (P.run x T K hT R).Q.descriptionSize +
          (P.run x T K hT R).T' := by
  simp [runtimeCost, MachineSpecQueryCircuit.totalEvaluationCost_eq_queryCount_mul_descriptionSize]

/-- The componentwise cost estimate used in Proposition 7.2. The first hypothesis charges the
verifier machine, the second charges the finite output scan, the third charges one circuit
evaluation, the fourth bounds the number of emitted queries, and the fifth charges the final
target-machine simulation. -/
theorem runtimeCost_le_of_component_bounds
    (P : OperationalMachineVerifierSpecification Alphabet M M' r ℓ)
    (τ : ℕ → ℕ → ℕ) (q d : ℕ → ℕ)
    (x : List Alphabet) (T K : ℕ) (hT : T ≥ x.length + K) (R : Fin (2 ^ r T))
    (hsteps : P.steps x T K hT R ≤ τ T x.length)
    (houtput : P.outputLength x T K hT R ≤ τ T x.length)
    (hdescription : (P.run x T K hT R).Q.descriptionSize ≤ τ T x.length)
    (hqueries : (P.run x T K hT R).k ≤ q T)
    (hdecision : (P.run x T K hT R).T' ≤ d T) :
    P.runtimeCost x T K hT R ≤
      τ T x.length + τ T x.length + q T * τ T x.length + d T := by
  have hmul : (P.run x T K hT R).k * (P.run x T K hT R).Q.descriptionSize ≤
      q T * τ T x.length := Nat.mul_le_mul hqueries hdescription
  rw [P.runtimeCost_eq_steps_queries_decision]
  omega

/-- A uniform componentwise hypothesis implies the running-time bound `RuntimeBound` of
Proposition 7.2 for the operational machine, with the circuit-evaluation term made explicit. The
raw structural circuit size is not replaced here by the paper's `~O` circuit-evaluation estimate,
which depends on the encoding. -/
theorem runtimeBound_of_component_bounds
    (P : OperationalMachineVerifierSpecification Alphabet M M' r ℓ)
    (τ : ℕ → ℕ → ℕ) (q d : ℕ → ℕ)
    (hcomponents : ∀ (x : List Alphabet) (T K : ℕ) (hT : T ≥ x.length + K)
      (R : Fin (2 ^ r T)),
      P.steps x T K hT R ≤ τ T x.length ∧
        P.outputLength x T K hT R ≤ τ T x.length ∧
        (P.run x T K hT R).Q.descriptionSize ≤ τ T x.length ∧
        (P.run x T K hT R).k ≤ q T ∧
        (P.run x T K hT R).T' ≤ d T) :
    P.RuntimeBound (fun T n => τ T n + τ T n + q T * τ T n + d T) := by
  intro x T K hT R
  rcases hcomponents x T K hT R with
    ⟨hsteps, houtput, hdescription, hqueries, hdecision⟩
  exact P.runtimeCost_le_of_component_bounds τ q d x T K hT R
    hsteps houtput hdescription hqueries hdecision

theorem runtimeCost_le_of_bound
    (P : OperationalMachineVerifierSpecification Alphabet M M' r ℓ)
    (τ : ℕ → ℕ → ℕ) (hτ : P.RuntimeBound τ)
    (x : List Alphabet) (T K : ℕ) (hT : T ≥ x.length + K) (R : Fin (2 ^ r T)) :
    P.runtimeCost x T K hT R ≤ τ T x.length := by
  exact hτ x T K hT R

end OperationalMachineVerifierSpecification

end
end
end PCP.BGHSV05
