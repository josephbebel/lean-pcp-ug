import PCP.BGHSV05.Machine.Universal.TwoTape
import PCP.BGHSV05.Spec.VerifierTransport

/-!
# Finite verifier output records (Proposition 7.2)

The universal verifier in Proposition 7.2 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan,
*Short PCPs Verifiable in Polylogarithmic Time*, outputs a tuple `(x', T', k, Q)`. This file gives
that tuple, for binary query circuits, a concrete self-delimiting binary representation
(`universalEncodeOutputRecord`) with an exact decoder. The circuit syntax tree is serialized
directly; no semantic function is stored as a runtime field. It then defines verifiers whose
output tape segment is such a record, for a single-tape Turing machine
(`OutputRecordOperationalMachineVerifierSpecification`) and for a two-tape universal machine table
(`UniversalTableOutputRecordVerifierSpecification`), and derives the running-time bound of
Proposition 7.2 from componentwise bounds (`runtimeBound_of_encoded_records`).
-/

namespace PCP.BGHSV05
section

noncomputable section

/-! ### Boolean circuit serialization -/

/-- Self-delimiting binary encoding of a Boolean circuit in prefix order: a unary constructor tag
(`var` 0, `false` 1, `true` 2, `not` 3, `and` 4, `letIn` 5), followed by the unary variable index
for `var` and the encodings of the subcircuits otherwise. -/
def universalEncodeBoolCircuit : {n : ℕ} → BoolCircuit n → List Bool
  | _, .var i => universalUnaryNat 0 ++ universalUnaryNat i.val
  | _, .const false => universalUnaryNat 1
  | _, .const true => universalUnaryNat 2
  | _, .not a => universalUnaryNat 3 ++ universalEncodeBoolCircuit a
  | _, .and a b => universalUnaryNat 4 ++ universalEncodeBoolCircuit a ++
      universalEncodeBoolCircuit b
  | _, .letIn e b => universalUnaryNat 5 ++ universalEncodeBoolCircuit e ++
      universalEncodeBoolCircuit b

theorem universalEncodeBoolCircuit_ne_nil {n : ℕ} (C : BoolCircuit n) :
    universalEncodeBoolCircuit C ≠ [] := by
  cases C with
  | var i => simp [universalEncodeBoolCircuit, universalUnaryNat]
  | const b => cases b <;> simp [universalEncodeBoolCircuit, universalUnaryNat]
  | not a => simp [universalEncodeBoolCircuit, universalUnaryNat]
  | and a b => simp [universalEncodeBoolCircuit, universalUnaryNat]
  | letIn e b => simp [universalEncodeBoolCircuit, universalUnaryNat]

/-- Parser for `universalEncodeBoolCircuit` with `fuel` recursion steps, over `n` variables (a
`letIn` body is parsed over `n + 1`). Returns the circuit and the unread rest. -/
def universalDecodeBoolCircuitAux : ℕ → (n : ℕ) → List Bool →
    Option (BoolCircuit n × List Bool)
  | 0, _, _ => none
  | fuel + 1, n, bits =>
      match universalDecodeUnary bits with
      | none => none
      | some (tag, rest) =>
          match tag with
          | 0 =>
              match universalDecodeUnary rest with
              | none => none
              | some (i, tail) =>
                  if h : i < n then some (.var ⟨i, h⟩, tail) else none
          | 1 => some (.const false, rest)
          | 2 => some (.const true, rest)
          | 3 =>
              match universalDecodeBoolCircuitAux fuel n rest with
              | some (a, tail) => some (.not a, tail)
              | none => none
          | 4 =>
              match universalDecodeBoolCircuitAux fuel n rest with
              | none => none
              | some (a, rest') =>
                  match universalDecodeBoolCircuitAux fuel n rest' with
                  | some (b, tail) => some (.and a b, tail)
                  | none => none
          | 5 =>
              match universalDecodeBoolCircuitAux fuel n rest with
              | none => none
              | some (e, rest') =>
                  match universalDecodeBoolCircuitAux fuel (n + 1) rest' with
                  | some (b, tail) => some (.letIn e b, tail)
                  | none => none
          | _ => none

/-- Parse one circuit over `n` variables from the front of `bits`, with enough fuel. -/
def universalDecodeBoolCircuit (n : ℕ) (bits : List Bool) :
    Option (BoolCircuit n × List Bool) :=
  universalDecodeBoolCircuitAux (bits.length + 1) n bits

theorem universalDecodeBoolCircuitAux_encode :
    ∀ (fuel : ℕ) (n : ℕ) (C : BoolCircuit n) (rest : List Bool),
      (universalEncodeBoolCircuit C ++ rest).length ≤ fuel →
        universalDecodeBoolCircuitAux fuel n
          (universalEncodeBoolCircuit C ++ rest) = some (C, rest) := by
  intro fuel
  induction fuel with
  | zero =>
      intro n C rest h
      cases hC : universalEncodeBoolCircuit C with
      | nil => exact False.elim ((universalEncodeBoolCircuit_ne_nil C) hC)
      | cons a as => simp [hC, List.length_append] at h
  | succ fuel ih =>
      intro n C rest h
      induction C generalizing rest with
      | var i =>
          simp [universalDecodeBoolCircuitAux, universalEncodeBoolCircuit,
            universalDecodeUnary_unaryNat]
      | const b =>
          cases b <;>
            simp [universalDecodeBoolCircuitAux, universalEncodeBoolCircuit,
              universalDecodeUnary_unaryNat]
      | not a ihA =>
          have htail :
              (universalEncodeBoolCircuit a ++ rest).length ≤ fuel := by
            simp only [universalEncodeBoolCircuit, universalUnaryNat,
              List.length_append, List.length_replicate] at h ⊢
            have htag : 0 < (universalUnaryNat 3).length := by
              simp [universalUnaryNat]
            omega
          simp [universalDecodeBoolCircuitAux, universalEncodeBoolCircuit,
            universalDecodeUnary_unaryNat, ih _ a rest htail, List.append_assoc]
      | and a b ihA ihB =>
          have htail :
              (universalEncodeBoolCircuit a ++ universalEncodeBoolCircuit b ++ rest).length ≤ fuel := by
            simp only [universalEncodeBoolCircuit, universalUnaryNat,
              List.length_append, List.length_replicate] at h ⊢
            have htag : 0 < (universalUnaryNat 4).length := by
              simp [universalUnaryNat]
            omega
          have ha :
              (universalEncodeBoolCircuit a ++
                (universalEncodeBoolCircuit b ++ rest)).length ≤ fuel := by
            simpa [List.append_assoc] using htail
          have hb : (universalEncodeBoolCircuit b ++ rest).length ≤ fuel := by
            simp only [
              List.length_append] at ha ⊢
            omega
          simp [universalDecodeBoolCircuitAux, universalEncodeBoolCircuit,
            universalDecodeUnary_unaryNat,
            ih _ a (universalEncodeBoolCircuit b ++ rest) ha,
            ih _ b rest hb, List.append_assoc]
      | letIn e b ihE ihB =>
          have htail :
              (universalEncodeBoolCircuit e ++ universalEncodeBoolCircuit b ++ rest).length ≤ fuel := by
            simp only [universalEncodeBoolCircuit, universalUnaryNat,
              List.length_append, List.length_replicate] at h ⊢
            have htag : 0 < (universalUnaryNat 5).length := by
              simp [universalUnaryNat]
            omega
          have he :
              (universalEncodeBoolCircuit e ++
                (universalEncodeBoolCircuit b ++ rest)).length ≤ fuel := by
            simpa [List.append_assoc] using htail
          have hb : (universalEncodeBoolCircuit b ++ rest).length ≤ fuel := by
            simp only [
              List.length_append] at he ⊢
            omega
          simp [universalDecodeBoolCircuitAux, universalEncodeBoolCircuit,
            universalDecodeUnary_unaryNat,
            ih _ e (universalEncodeBoolCircuit b ++ rest) he,
            ih _ b rest hb, List.append_assoc]

theorem universalDecodeBoolCircuit_encode {n : ℕ} (C : BoolCircuit n) (rest : List Bool) :
    universalDecodeBoolCircuit n (universalEncodeBoolCircuit C ++ rest) = some (C, rest) := by
  unfold universalDecodeBoolCircuit
  apply universalDecodeBoolCircuitAux_encode
  simp [List.length_append]

/-- The concatenation of the encodings of a list of circuits. -/
def universalEncodeBoolCircuits {n : ℕ} : List (BoolCircuit n) → List Bool
  | [] => []
  | C :: Cs => universalEncodeBoolCircuit C ++ universalEncodeBoolCircuits Cs

/-- Parse `count` consecutive encoded circuits over `n` variables. -/
def universalDecodeBoolCircuits (n count : ℕ) (bits : List Bool) :
    Option (List (BoolCircuit n) × List Bool) :=
  match count with
  | 0 => some ([], bits)
  | count + 1 =>
      match universalDecodeBoolCircuit n bits with
      | none => none
      | some (C, rest) =>
          match universalDecodeBoolCircuits n count rest with
          | some (Cs, tail) => some (C :: Cs, tail)
          | none => none

theorem universalDecodeBoolCircuits_encode {n : ℕ} (Cs : List (BoolCircuit n))
    (rest : List Bool) :
    universalDecodeBoolCircuits n Cs.length
        (universalEncodeBoolCircuits Cs ++ rest) = some (Cs, rest) := by
  induction Cs generalizing rest with
  | nil => simp [universalDecodeBoolCircuits, universalEncodeBoolCircuits]
  | cons C Cs ih =>
      simp [universalDecodeBoolCircuits, universalEncodeBoolCircuits,
        universalDecodeBoolCircuit_encode, ih, List.append_assoc]

/-- The exact length of `universalEncodeBoolCircuit C`, used to charge the output scan. It counts
the unary tag and payload of each constructor, including both subcircuits of a `letIn`. -/

def universalEncodeBoolCircuitLength : {n : ℕ} → BoolCircuit n → ℕ
  | _, .var i => i.val + 2
  | _, .const false => 2
  | _, .const true => 3
  | _, .not a => 4 + universalEncodeBoolCircuitLength a
  | _, .and a b =>
      5 + universalEncodeBoolCircuitLength a + universalEncodeBoolCircuitLength b
  | _, .letIn e b =>
      6 + universalEncodeBoolCircuitLength e + universalEncodeBoolCircuitLength b

theorem universalEncodeBoolCircuit_length {n : ℕ} (C : BoolCircuit n) :
    (universalEncodeBoolCircuit C).length = universalEncodeBoolCircuitLength C := by
  induction C with
  | var i => simp [universalEncodeBoolCircuit, universalEncodeBoolCircuitLength,
      universalUnaryNat]
  | const b => cases b <;>
      simp [universalEncodeBoolCircuit, universalEncodeBoolCircuitLength,
        universalUnaryNat]
  | not a ih =>
      simp [universalEncodeBoolCircuit, universalEncodeBoolCircuitLength,
        universalUnaryNat, ih]
      omega
  | and a b iha ihb =>
      simp [universalEncodeBoolCircuit, universalEncodeBoolCircuitLength,
        universalUnaryNat, iha, ihb]
      omega
  | letIn e b ihe ihb =>
      simp [universalEncodeBoolCircuit, universalEncodeBoolCircuitLength,
        universalUnaryNat, ihe, ihb]
      omega

/-- The total encoded length of a list of circuits. -/
def universalEncodeBoolCircuitsLength {n : ℕ} : List (BoolCircuit n) → ℕ
  | [] => 0
  | C :: Cs => universalEncodeBoolCircuitLength C +
      universalEncodeBoolCircuitsLength Cs

theorem universalEncodeBoolCircuits_length {n : ℕ} (Cs : List (BoolCircuit n)) :
    (universalEncodeBoolCircuits Cs).length = universalEncodeBoolCircuitsLength Cs := by
  induction Cs with
  | nil => rfl
  | cons C Cs ih =>
      simp [universalEncodeBoolCircuits, universalEncodeBoolCircuitsLength,
        universalEncodeBoolCircuit_length, ih]

/-! ### The output record -/

/-- The binary output record of a verifier output: the word `x'`, then in unary `T'`, the query
count `k`, the default query index, the output encoding's default index and default symbol bit,
then the encodings of the output-bit circuits of `Q`. -/
def universalEncodeOutputRecord {N w : ℕ}
    (out : BinaryMachineSpecOutput Bool N w) : List Bool :=
  universalEncodeWord out.x' ++
    universalUnaryNat out.T' ++
    universalUnaryNat out.Q.1 ++
    universalUnaryNat out.Q.2.inputDefault.val ++
    universalUnaryNat out.Q.2.outputEncoding.indexDefault.val ++
    universalUnaryNat (if out.Q.2.outputEncoding.alphabetDefault then 1 else 0) ++
    universalEncodeBoolCircuits (List.ofFn out.Q.2.bits)

/-- The exact length of `universalEncodeOutputRecord out`. -/
def universalEncodeOutputRecordLength {N w : ℕ}
    (out : BinaryMachineSpecOutput Bool N w) : ℕ :=
  (2 * out.x'.length + 1) +
    (out.T' + 1) +
    (out.Q.1 + 1) +
    (out.Q.2.inputDefault.val + 1) +
    (out.Q.2.outputEncoding.indexDefault.val + 1) +
    (if out.Q.2.outputEncoding.alphabetDefault then 2 else 1) +
    universalEncodeBoolCircuitsLength (List.ofFn out.Q.2.bits)

theorem universalEncodeOutputRecord_length {N w : ℕ}
    (out : BinaryMachineSpecOutput Bool N w) :
    (universalEncodeOutputRecord out).length = universalEncodeOutputRecordLength out := by
  cases h : out.Q.2.outputEncoding.alphabetDefault <;>
    simp [universalEncodeOutputRecord, universalEncodeOutputRecordLength,
      universalEncodeWord, universalUnaryNat, universalEncodeBoolCircuits_length, h] <;>
    omega

/-- The parser for `universalEncodeOutputRecord`. -/
def universalDecodeOutputRecord (N w : ℕ) (bits : List Bool) :
    Option (BinaryMachineSpecOutput Bool N w) :=
  match universalDecodeWord bits with
  | none => none
  | some (x', rest₁) =>
      match universalDecodeUnary rest₁ with
      | none => none
      | some (T', rest₂) =>
          match universalDecodeUnary rest₂ with
          | none => none
          | some (k, rest₃) =>
              match universalDecodeUnary rest₃ with
              | none => none
              | some (inputDefault, rest₄) =>
                  match universalDecodeUnary rest₄ with
                  | none => none
                  | some (indexDefault, rest₅) =>
                      match universalDecodeUnary rest₅ with
                      | none => none
                      | some (alphabetDefault, rest₆) =>
                          match universalDecodeBoolCircuits w (w + 1) rest₆ with
                          | none => none
                          | some (bits, []) =>
                              if hk : 0 < k then
                                if hi : inputDefault < k then
                                  if hN : 0 < N then
                                    if hindex : indexDefault < N then
                                      if halphabet : alphabetDefault ≤ 1 then
                                        if hbits : k ≤ 2 ^ w then
                                        if hwidth : N ≤ 2 ^ w then
                                          if halphabetFits : 2 ≤ 2 ^ w then
                                            some
                                              { x' := x'
                                                T' := T'
                                                Q := ⟨k, ⟨hbits,
                                                  ⟨inputDefault, hi⟩,
                                                  { indexFits := by simpa using hwidth
                                                    alphabetFits := by simpa using halphabetFits
                                                    indexDefault := ⟨indexDefault, hindex⟩
                                                    alphabetDefault := decide (alphabetDefault = 1) },
                                                  fun i => bits.getD i.val (.const false)⟩⟩ }
                                          else none
                                        else none
                                      else none
                                    else none
                                  else none
                                else none
                              else none
                            else none
                          | some (_, _ :: _) => none

theorem universalDecodeOutputRecord_encode {N w : ℕ}
    (out : BinaryMachineSpecOutput Bool N w) :
    universalDecodeOutputRecord N w (universalEncodeOutputRecord out) = some out := by
  rcases out with ⟨x', T', ⟨k, C⟩⟩
  rcases C with ⟨hbits, inputDefault, E, bits⟩
  have hi : inputDefault.val < k := inputDefault.isLt
  have hindex : E.indexDefault.val < N := E.indexDefault.isLt
  have hk : 0 < k := by omega
  have hN : 0 < N := by omega
  have hwidth : N ≤ 2 ^ w := by simpa using E.indexFits
  have halphabetFits : 2 ≤ 2 ^ w := by simpa using E.alphabetFits
  have hcircuits :
      universalDecodeBoolCircuits w (w + 1)
          (universalEncodeBoolCircuits (List.ofFn bits)) =
        some (List.ofFn bits, []) := by
    simpa using (universalDecodeBoolCircuits_encode (n := w) (List.ofFn bits) [])
  simp only [universalEncodeOutputRecord, universalDecodeOutputRecord,
    List.append_assoc]
  rw [universalDecodeWord_encode]
  simp only [universalDecodeUnary_unaryNat]
  rw [hcircuits]
  simp [hwidth, halphabetFits, hbits, hk, hN, hi, hindex]
  constructor
  · cases E.alphabetDefault <;> decide
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp []

/-! ### Operational verifiers with an output record -/

/-- Decode an output record, returning `defaultOutput` if the record is malformed. -/
def universalDecodeOutputRecordWithDefault {N w : ℕ}
    (defaultOutput : BinaryMachineSpecOutput Bool N w) (bits : List Bool) :
    BinaryMachineSpecOutput Bool N w :=
  (universalDecodeOutputRecord N w bits).getD defaultOutput

theorem universalDecodeOutputRecordWithDefault_encode {N w : ℕ}
    (defaultOutput out : BinaryMachineSpecOutput Bool N w) :
    universalDecodeOutputRecordWithDefault defaultOutput
        (universalEncodeOutputRecord out) = out := by
  simp [universalDecodeOutputRecordWithDefault, universalDecodeOutputRecord_encode]

/-- An operational single-tape verifier whose finite output segment is the self-delimiting binary
record `universalEncodeOutputRecord`. The fallback `defaultOutput` is used only on malformed
records; the correctness theorems below assume the segment is a valid record. -/
structure OutputRecordOperationalMachineVerifierSpecification
    (M M' : MachineSpecMachine Bool) (r ℓ width : ℕ → ℕ) where
  Q : Type
  machine : TuringMachine Bool Q
  blank : Bool
  qStart : Q
  inputWord : ∀ (x : List Bool) (T K : ℕ), T ≥ x.length + K →
    Fin (2 ^ r T) → List Bool
  steps : ∀ (x : List Bool) (T K : ℕ), T ≥ x.length + K →
    Fin (2 ^ r T) → ℕ
  outputStart : ∀ (x : List Bool) (T K : ℕ), T ≥ x.length + K →
    Fin (2 ^ r T) → ℕ
  outputLength : ∀ (x : List Bool) (T K : ℕ), T ≥ x.length + K →
    Fin (2 ^ r T) → ℕ
  defaultOutput : List Bool → ∀ (T K : ℕ),
    BinaryMachineSpecOutput Bool (K + ℓ T) (width T)

namespace OutputRecordOperationalMachineVerifierSpecification

/-- The operational verifier over the alphabet `Bool` that decodes its output segment as an output
record. -/
def toOperational
    {M M' : MachineSpecMachine Bool} {r ℓ width : ℕ → ℕ}
    (P : OutputRecordOperationalMachineVerifierSpecification M M' r ℓ width) :
    OperationalMachineVerifierSpecification Bool M M' r ℓ where
  Γ := Bool
  Q := P.Q
  machine := P.machine
  blank := P.blank
  qStart := P.qStart
  inputWord := P.inputWord
  steps := P.steps
  outputStart := P.outputStart
  outputLength := P.outputLength
  decode := fun x T K _ _ segment =>
    BinaryMachineSpecOutput.toMachine
      (universalDecodeOutputRecordWithDefault (P.defaultOutput x T K)
        (List.ofFn segment))

theorem toOperational_decode_of_encoded
    {M M' : MachineSpecMachine Bool} {r ℓ width : ℕ → ℕ}
    (P : OutputRecordOperationalMachineVerifierSpecification M M' r ℓ width)
    (x : List Bool) (T K : ℕ) (hT : T ≥ x.length + K) (R : Fin (2 ^ r T))
    (segment : Fin (P.outputLength x T K hT R) → Bool)
    (out : BinaryMachineSpecOutput Bool (K + ℓ T) (width T))
    (hsegment : List.ofFn segment = universalEncodeOutputRecord out) :
    (P.toOperational).decode x T K hT R segment = out.toMachine := by
  simp [toOperational, universalDecodeOutputRecordWithDefault, hsegment,
    universalDecodeOutputRecord_encode]

theorem toOperational_run_of_encoded
    {M M' : MachineSpecMachine Bool} {r ℓ width : ℕ → ℕ}
    (P : OutputRecordOperationalMachineVerifierSpecification M M' r ℓ width)
    (x : List Bool) (T K : ℕ) (hT : T ≥ x.length + K) (R : Fin (2 ^ r T))
    (out : BinaryMachineSpecOutput Bool (K + ℓ T) (width T))
    (hsegment :
      List.ofFn (TapeConfig.readSegment
        (TapeConfig.run P.machine (P.steps x T K hT R)
          (TapeConfig.loadWord P.blank P.qStart (P.inputWord x T K hT R)))
        (P.outputStart x T K hT R) (P.outputLength x T K hT R)) =
        universalEncodeOutputRecord out) :
    (P.toOperational).run x T K hT R = out.toMachine := by
  unfold OperationalMachineVerifierSpecification.run
  exact P.toOperational_decode_of_encoded x T K hT R _ out hsegment

theorem outputLength_eq_encodedRecordLength_of_encoded
    {M M' : MachineSpecMachine Bool} {r ℓ width : ℕ → ℕ}
    (P : OutputRecordOperationalMachineVerifierSpecification M M' r ℓ width)
    (x : List Bool) (T K : ℕ) (hT : T ≥ x.length + K) (R : Fin (2 ^ r T))
    (out : BinaryMachineSpecOutput Bool (K + ℓ T) (width T))
    (hsegment :
      List.ofFn (TapeConfig.readSegment
        (TapeConfig.run P.machine (P.steps x T K hT R)
          (TapeConfig.loadWord P.blank P.qStart (P.inputWord x T K hT R)))
        (P.outputStart x T K hT R) (P.outputLength x T K hT R)) =
        universalEncodeOutputRecord out) :
    P.outputLength x T K hT R = (universalEncodeOutputRecord out).length := by
  have hlength := congrArg List.length hsegment
  simpa using hlength

theorem toOperational_runtimeCost_of_encoded
    {M M' : MachineSpecMachine Bool} {r ℓ width : ℕ → ℕ}
    (P : OutputRecordOperationalMachineVerifierSpecification M M' r ℓ width)
    (x : List Bool) (T K : ℕ) (hT : T ≥ x.length + K) (R : Fin (2 ^ r T))
    (out : BinaryMachineSpecOutput Bool (K + ℓ T) (width T))
    (hsegment :
      List.ofFn (TapeConfig.readSegment
        (TapeConfig.run P.machine (P.steps x T K hT R)
          (TapeConfig.loadWord P.blank P.qStart (P.inputWord x T K hT R)))
        (P.outputStart x T K hT R) (P.outputLength x T K hT R)) =
        universalEncodeOutputRecord out) :
    (P.toOperational).runtimeCost x T K hT R =
      P.steps x T K hT R + P.outputLength x T K hT R +
        out.Q.2.toMachine.totalEvaluationCost + out.T' := by
  simp only [OperationalMachineVerifierSpecification.runtimeCost]
  rw [P.toOperational_run_of_encoded x T K hT R out hsegment]
  rfl

/-! ### The running-time estimate of Proposition 7.2 -/

/-- If every run writes a valid output record and the machine steps, record length, circuit size,
query count and decision time obey componentwise bounds, then the operational verifier
`P.toOperational` satisfies the running-time bound `τ + τ + q·τ + d`. -/
theorem runtimeBound_of_encoded_records
    {M M' : MachineSpecMachine Bool} {r ℓ width : ℕ → ℕ}
    (P : OutputRecordOperationalMachineVerifierSpecification M M' r ℓ width)
    (τ : ℕ → ℕ → ℕ) (q d : ℕ → ℕ)
    (hcomponents : ∀ (x : List Bool) (T K : ℕ) (hT : T ≥ x.length + K)
      (R : Fin (2 ^ r T)),
      ∃ out : BinaryMachineSpecOutput Bool (K + ℓ T) (width T),
        List.ofFn (TapeConfig.readSegment
          (TapeConfig.run P.machine (P.steps x T K hT R)
            (TapeConfig.loadWord P.blank P.qStart (P.inputWord x T K hT R)))
          (P.outputStart x T K hT R) (P.outputLength x T K hT R)) =
            universalEncodeOutputRecord out ∧
        P.steps x T K hT R ≤ τ T x.length ∧
        (universalEncodeOutputRecord out).length ≤ τ T x.length ∧
        out.Q.2.toMachine.descriptionSize ≤ τ T x.length ∧
        out.Q.1 ≤ q T ∧
        out.T' ≤ d T) :
    (P.toOperational).RuntimeBound
      (fun T n => τ T n + τ T n + q T * τ T n + d T) := by
  intro x T K hT R
  obtain ⟨out, hsegment, hsteps, houtput, hdescription, hqueries, hdecision⟩ :=
    hcomponents x T K hT R
  have houtput' : P.outputLength x T K hT R ≤ τ T x.length := by
    rw [P.outputLength_eq_encodedRecordLength_of_encoded x T K hT R out hsegment]
    exact houtput
  have hrun := P.toOperational_run_of_encoded x T K hT R out hsegment
  have hdescription' :
      ((P.toOperational).run x T K hT R).Q.descriptionSize ≤ τ T x.length := by
    rw [hrun]
    simpa [BinaryMachineSpecOutput.toMachine] using hdescription
  have hqueries' : (P.toOperational.run x T K hT R).k ≤ q T := by
    rw [hrun]
    exact hqueries
  have hdecision' : (P.toOperational.run x T K hT R).T' ≤ d T := by
    rw [hrun]
    exact hdecision
  exact (P.toOperational).runtimeCost_le_of_component_bounds τ q d x T K hT R
    hsteps houtput' hdescription' hqueries' hdecision'

end OutputRecordOperationalMachineVerifierSpecification

/-! ### Output records of a two-tape universal machine table -/

/-- A verifier run by a two-tape universal machine table `table`, whose output segment, read from
the left tape after `steps` transitions, is a self-delimiting output record. -/
structure UniversalTableOutputRecordVerifierSpecification
    (M M' : MachineSpecMachine Bool) (r ℓ width : ℕ → ℕ) where
  table : UniversalMachineTable
  inputWord : ∀ (x : List Bool) (T K : ℕ), T ≥ x.length + K →
    Fin (2 ^ r T) → List Bool
  steps : ∀ (x : List Bool) (T K : ℕ), T ≥ x.length + K →
    Fin (2 ^ r T) → ℕ
  outputStart : ∀ (x : List Bool) (T K : ℕ), T ≥ x.length + K →
    Fin (2 ^ r T) → ℕ
  outputLength : ∀ (x : List Bool) (T K : ℕ), T ≥ x.length + K →
    Fin (2 ^ r T) → ℕ
  defaultOutput : List Bool → ∀ (T K : ℕ),
    BinaryMachineSpecOutput Bool (K + ℓ T) (width T)

namespace UniversalTableOutputRecordVerifierSpecification

/-- The output of `P`: run the machine table for `steps` transitions and decode the output segment
of the left tape. -/
def binaryRun
    {M M' : MachineSpecMachine Bool} {r ℓ width : ℕ → ℕ}
    (P : UniversalTableOutputRecordVerifierSpecification M M' r ℓ width)
    (x : List Bool) (T K : ℕ) (hT : T ≥ x.length + K) (R : Fin (2 ^ r T)) :
    BinaryMachineSpecOutput Bool (K + ℓ T) (width T) :=
  let c := universalTableRun P.table (P.steps x T K hT R)
    (UniversalTableConfig.load P.table (P.inputWord x T K hT R) [])
  universalDecodeOutputRecordWithDefault (P.defaultOutput x T K)
    (List.ofFn (fun i : Fin (P.outputLength x T K hT R) =>
      c.leftTape (P.outputStart x T K hT R + i.val)))

/-- The same output as `binaryRun`, computed by the universal program `universalTableProgram` of the
machine table (equal to `binaryRun` by `binaryRun_eq_programBinaryRun`). -/
def programBinaryRun
    {M M' : MachineSpecMachine Bool} {r ℓ width : ℕ → ℕ}
    (P : UniversalTableOutputRecordVerifierSpecification M M' r ℓ width)
    (x : List Bool) (T K : ℕ) (hT : T ≥ x.length + K) (R : Fin (2 ^ r T)) :
    BinaryMachineSpecOutput Bool (K + ℓ T) (width T) :=
  let c := universalRun (universalTableProgram P.table) (P.steps x T K hT R)
    (universalLoadConfig (universalTableProgram P.table)
      (P.inputWord x T K hT R) [])
  universalDecodeOutputRecordWithDefault (P.defaultOutput x T K)
    (List.ofFn (fun i : Fin (P.outputLength x T K hT R) =>
      c.leftTape (P.outputStart x T K hT R + i.val)))

theorem binaryRun_eq_programBinaryRun
    {M M' : MachineSpecMachine Bool} {r ℓ width : ℕ → ℕ}
    (P : UniversalTableOutputRecordVerifierSpecification M M' r ℓ width)
    (x : List Bool) (T K : ℕ) (hT : T ≥ x.length + K) (R : Fin (2 ^ r T)) :
    P.binaryRun x T K hT R = P.programBinaryRun x T K hT R := by
  simp only [binaryRun, programBinaryRun]
  have hload :
      universalLoadConfig (universalTableProgram P.table)
          (P.inputWord x T K hT R) [] =
        (UniversalTableConfig.load P.table (P.inputWord x T K hT R) []).embed :=
    (universalTableConfig_load_embed P.table (P.inputWord x T K hT R) []).symm
  rw [hload, universalRun_table_embed]
  rfl

/-- The semantic verifier specification (Definition 7.1) of `P`. -/
def toSemantic
    {M M' : MachineSpecMachine Bool} {r ℓ width : ℕ → ℕ}
    (P : UniversalTableOutputRecordVerifierSpecification M M' r ℓ width) :
    MachineVerifierSpecification Bool M M' r ℓ :=
  { run := fun x T K hT R => (P.binaryRun x T K hT R).toMachine }

theorem binaryRun_of_encoded
    {M M' : MachineSpecMachine Bool} {r ℓ width : ℕ → ℕ}
    (P : UniversalTableOutputRecordVerifierSpecification M M' r ℓ width)
    (x : List Bool) (T K : ℕ) (hT : T ≥ x.length + K) (R : Fin (2 ^ r T))
    (out : BinaryMachineSpecOutput Bool (K + ℓ T) (width T))
    (hsegment :
      List.ofFn (fun i : Fin (P.outputLength x T K hT R) =>
        (universalTableRun P.table (P.steps x T K hT R)
          (UniversalTableConfig.load P.table (P.inputWord x T K hT R) [])).leftTape
          (P.outputStart x T K hT R + i.val)) =
        universalEncodeOutputRecord out) :
    P.binaryRun x T K hT R = out := by
  dsimp only [binaryRun]
  rw [hsegment]
  exact universalDecodeOutputRecordWithDefault_encode
    (P.defaultOutput x T K) out

theorem programBinaryRun_of_encoded
    {M M' : MachineSpecMachine Bool} {r ℓ width : ℕ → ℕ}
    (P : UniversalTableOutputRecordVerifierSpecification M M' r ℓ width)
    (x : List Bool) (T K : ℕ) (hT : T ≥ x.length + K) (R : Fin (2 ^ r T))
    (out : BinaryMachineSpecOutput Bool (K + ℓ T) (width T))
    (hsegment :
      List.ofFn (fun i : Fin (P.outputLength x T K hT R) =>
        (universalRun (universalTableProgram P.table) (P.steps x T K hT R)
          (universalLoadConfig (universalTableProgram P.table)
            (P.inputWord x T K hT R) [])).leftTape
          (P.outputStart x T K hT R + i.val)) =
        universalEncodeOutputRecord out) :
    P.programBinaryRun x T K hT R = out := by
  dsimp only [programBinaryRun]
  rw [hsegment]
  exact universalDecodeOutputRecordWithDefault_encode
    (P.defaultOutput x T K) out

/-- The work charged to one run: machine steps, scan of the output record, evaluation of all
emitted queries, and the decision time `T'`. -/
def runtimeCost
    {M M' : MachineSpecMachine Bool} {r ℓ width : ℕ → ℕ}
    (P : UniversalTableOutputRecordVerifierSpecification M M' r ℓ width)
    (x : List Bool) (T K : ℕ) (hT : T ≥ x.length + K) (R : Fin (2 ^ r T)) : ℕ :=
  let out := P.binaryRun x T K hT R
  P.steps x T K hT R + P.outputLength x T K hT R +
    out.Q.2.toMachine.totalEvaluationCost + out.T'

/-- The running-time bound `τ(T,n)` of Proposition 7.2: `runtimeCost` is at most `τ T x.length`
for every input, length parameters and random string. -/
def RuntimeBound
    {M M' : MachineSpecMachine Bool} {r ℓ width : ℕ → ℕ}
    (P : UniversalTableOutputRecordVerifierSpecification M M' r ℓ width)
    (τ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (x : List Bool) (T K : ℕ) (hT : T ≥ x.length + K) (R : Fin (2 ^ r T)),
    P.runtimeCost x T K hT R ≤ τ T x.length

/-- If every run writes a valid output record and the machine steps, record length, circuit size,
query count and decision time obey componentwise bounds, then `P` satisfies the running-time
bound `τ + τ + q·τ + d`. -/
theorem runtimeBound_of_encoded_records
    {M M' : MachineSpecMachine Bool} {r ℓ width : ℕ → ℕ}
    (P : UniversalTableOutputRecordVerifierSpecification M M' r ℓ width)
    (τ : ℕ → ℕ → ℕ) (q d : ℕ → ℕ)
    (hcomponents : ∀ (x : List Bool) (T K : ℕ) (hT : T ≥ x.length + K)
      (R : Fin (2 ^ r T)),
      ∃ out : BinaryMachineSpecOutput Bool (K + ℓ T) (width T),
        List.ofFn (fun i : Fin (P.outputLength x T K hT R) =>
          (universalTableRun P.table (P.steps x T K hT R)
            (UniversalTableConfig.load P.table (P.inputWord x T K hT R) [])).leftTape
            (P.outputStart x T K hT R + i.val)) =
            universalEncodeOutputRecord out ∧
        P.steps x T K hT R ≤ τ T x.length ∧
        (universalEncodeOutputRecord out).length ≤ τ T x.length ∧
        out.Q.2.toMachine.descriptionSize ≤ τ T x.length ∧
        out.Q.1 ≤ q T ∧
        out.T' ≤ d T) :
    P.RuntimeBound (fun T n => τ T n + τ T n + q T * τ T n + d T) := by
  intro x T K hT R
  obtain ⟨out, hsegment, hsteps, houtput, hdescription, hqueries, hdecision⟩ :=
    hcomponents x T K hT R
  have houtput' : P.outputLength x T K hT R ≤ τ T x.length := by
    have hlength := congrArg List.length hsegment
    calc
      P.outputLength x T K hT R = (universalEncodeOutputRecord out).length := by
        simpa using hlength
      _ ≤ τ T x.length := houtput
  have hrun := P.binaryRun_of_encoded x T K hT R out hsegment
  have hdescription' :
      (P.binaryRun x T K hT R).Q.2.toMachine.descriptionSize ≤ τ T x.length := by
    rw [hrun]
    exact hdescription
  have hqueries' : (P.binaryRun x T K hT R).Q.1 ≤ q T := by
    rw [hrun]
    exact hqueries
  have hdecision' : (P.binaryRun x T K hT R).T' ≤ d T := by
    rw [hrun]
    exact hdecision
  dsimp [runtimeCost]
  rw [hrun]
  have hmul : out.Q.1 * out.Q.2.toMachine.descriptionSize ≤ q T * τ T x.length :=
    Nat.mul_le_mul hqueries hdescription
  rw [MachineSpecQueryCircuit.totalEvaluationCost_eq_queryCount_mul_descriptionSize
    (out.Q.2.toMachine)]
  omega

end UniversalTableOutputRecordVerifierSpecification

end
end
end PCP.BGHSV05
