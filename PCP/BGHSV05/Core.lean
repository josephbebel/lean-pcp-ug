import PCP.BGHSV04.Basic
import PCP.BGHSV05.Arithmetization

/-!
# Pair languages and verifier specifications

Definitions shared by the concrete verifier construction and the theorem statements in
`PCP.BGHSV05.Basic` (Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short PCPs Verifiable in
Polylogarithmic Time*): binary pair languages and the
semantic verifier specifications of Definition 7.1 with their completeness, robust-soundness and
output-shape conditions. The module does not import `PCP.BGHSV05.Basic`, which sits above the
query-circuit implementation in the import graph.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-! ### Binary pair languages in NTIME -/

/-- Decode the binary implicit alphabet used by the `PCP.Short` API. -/
def finTwoToBool (b : Fin 2) : Bool := decide (b = 1)

/-- A pair-language family with explicit Boolean words and an arbitrary implicit length. -/
abbrev BinaryPairLanguageFamily :=
  ∀ K : ℕ, PCP.BGHSV04.PairLanguage (List Bool) K 1

/-! ### Semantic verifier specifications (Definition 7.1) -/

/-- An extensional machine language, as used in the semantic form of Definition 7.1.

The paper's machines are deterministic Turing machines. This abbreviation retains only their
acceptance predicate; it carries no computability or running-time claim. -/
abbrev MachineSpecMachine (Alphabet : Type*) :=
  List Alphabet → ℕ → ∀ K : ℕ, (Fin K → Alphabet) → Prop

/-- One query target in Definition 7.1: an oracle position or an emitted constant symbol.

The finite index convention is zero-based (`Fin N`), matching the rest of this development's
finite-word APIs. -/
abbrev MachineSpecQueryTarget (Alphabet : Type*) (N : ℕ) := Fin N ⊕ Alphabet

/-- A finite bit encoding with a decoder and an explicit round-trip law on encoded values. -/
structure MachineSpecBitEncoding (α : Type*) (bits : ℕ) where
  encode : α → Fin bits → Bool
  decode : (Fin bits → Bool) → α
  decode_encode : ∀ a, decode (encode a) = a

/-- A Boolean-circuit denotation for `Q : [k] → [N] ∪ Alphabet`.

The input index and output target are explicitly bit-encoded. One
`BoolCircuit` computes each output bit from the encoded query index, and the decoder
turns the resulting bit vector into a target. Invalid bit vectors may decode arbitrarily; the
round-trip law is the only property needed to identify valid encoded indices and targets. -/
structure MachineSpecQueryCircuit (Alphabet : Type*) (N k : ℕ) where
  inputBits : ℕ
  outputBits : ℕ
  inputEncoding : MachineSpecBitEncoding (Fin k) inputBits
  outputEncoding : MachineSpecBitEncoding (Fin N ⊕ Alphabet) outputBits
  bits : Fin outputBits → BoolCircuit inputBits

namespace MachineSpecQueryCircuit

/-- Evaluate the circuit-backed query function at one query index. -/
def eval {Alphabet : Type*} {N k : ℕ} (C : MachineSpecQueryCircuit Alphabet N k) (i : Fin k) :
    Fin N ⊕ Alphabet :=
  C.outputEncoding.decode (fun b =>
    (C.bits b).eval (C.inputEncoding.encode i))

end MachineSpecQueryCircuit

/-- The semantic denotation of the quadruple `(x', T', k, Q)` output by a verifier specification. -/
structure MachineSpecOutput (Alphabet : Type*) (N : ℕ) where
  x' : List Alphabet
  T' : ℕ
  k : ℕ
  Q : MachineSpecQueryCircuit Alphabet N k

/-- Evaluate the query denotation on an oracle: positions read the oracle, constants are returned.

This is exactly the paper's `y|_Q` operation, before the proof and implicit input are combined. -/
def machineSpecQueryAnswers {Alphabet : Type*} {N k : ℕ} (oracle : Fin N → Alphabet)
    (Q : MachineSpecQueryCircuit Alphabet N k) : Fin k → Alphabet :=
  fun i => Sum.elim oracle id (Q.eval i)

/-- Concatenate the implicit input and proof oracle used by a verifier specification. -/
def machineSpecAppendOracle {Alphabet : Type*} {K proofLen : ℕ} (y : Fin K → Alphabet)
    (π : Fin proofLen → Alphabet) : Fin (K + proofLen) → Alphabet :=
  Fin.append y π

/-- **Definition 7.1**, semantic verifier-specification data.

For every admissible `(x,T,K)` and random string `R`, `run` returns a quadruple whose query
targets range over the combined input/proof oracle of length `K + ℓ(T)`. The random string is
represented by its `r(T)`-bit value, so its type is `Fin (2 ^ r(T))`. -/
structure MachineVerifierSpecification (Alphabet : Type*) (M M' : MachineSpecMachine Alphabet)
    (r ℓ : ℕ → ℕ) where
  run : ∀ (x : List Alphabet) (T K : ℕ), T ≥ x.length + K →
    Fin (2 ^ r T) → MachineSpecOutput Alphabet (K + ℓ T)

namespace MachineVerifierSpecification

variable {Alphabet : Type*} {M M' : MachineSpecMachine Alphabet} {r ℓ : ℕ → ℕ}

/-- Completeness for the semantic verifier specification: one proof works for every random string.

The target machine is applied to the answers obtained by evaluating the emitted query targets on
the concatenated `(y,π)` oracle. -/
def Complete (V : MachineVerifierSpecification Alphabet M M' r ℓ) : Prop :=
  ∀ (x : List Alphabet) (T K : ℕ) (hT : T ≥ x.length + K) (y : Fin K → Alphabet),
    M x T K y → ∃ π : Fin (ℓ T) → Alphabet, ∀ R,
      let out := V.run x T K hT R
      M' out.x' out.T' out.k
        (machineSpecQueryAnswers (machineSpecAppendOracle y π) out.Q)

/-- Distance from the language accepted by a machine at a fixed `(x,T,K)`. -/
def IsFarFromMachine [Fintype Alphabet] [DecidableEq Alphabet]
    (M : MachineSpecMachine Alphabet) (x : List Alphabet) (T K : ℕ)
    (y : Fin K → Alphabet) (δ : ℝ) : Prop :=
  ∀ y', M x T K y' → δ ≤ RobustLTC.relativeDistance y y'

/-- Distance from the answer language accepted by the target machine on one output quadruple. -/
def IsFarFromAcceptedAnswers [Fintype Alphabet] [DecidableEq Alphabet]
    (M' : MachineSpecMachine Alphabet) (x' : List Alphabet) (T' k : ℕ)
    (w : Fin k → Alphabet) (ρ : ℝ) : Prop :=
  ∀ w', M' x' T' k w' → ρ ≤ RobustLTC.relativeDistance w w'

/-- Robust soundness for Definition 7.1, with the probability over the random string explicit. -/
def RobustSoundness [Fintype Alphabet] [DecidableEq Alphabet]
    (V : MachineVerifierSpecification Alphabet M M' r ℓ)
    (δ s ρ : ℕ → ℝ) : Prop :=
  ∀ (x : List Alphabet) (T K : ℕ) (hT : T ≥ x.length + K) (y : Fin K → Alphabet),
    IsFarFromMachine M x T K y (δ T) → ∀ π : Fin (ℓ T) → Alphabet,
      1 - s T ≤ Probability.eventProb (fun R =>
        let out := V.run x T K hT R
        IsFarFromAcceptedAnswers M' out.x' out.T' out.k
          (machineSpecQueryAnswers (machineSpecAppendOracle y π) out.Q) (ρ T))

/-- The output-shape part of Definition 7.1's `(r,q,ℓ,d,τ)`-restricted condition.

The exact `r(T)` and `ℓ(T)` are fixed by `V`'s type, and the query range
`[K + ℓ(T)]` is fixed by `MachineSpecOutput`'s index type. This predicate records the remaining
semantic bounds `T' ≤ d(T)` and `k ≤ q(T)`. The running-time bound `τ` is not part of it: stating
it would need an operational semantics for running a verifier and evaluating a query circuit,
which this development does not formalize. -/
def OutputShapeRestricted (V : MachineVerifierSpecification Alphabet M M' r ℓ)
    (q d : ℕ → ℕ) : Prop :=
  ∀ (x : List Alphabet) (T K : ℕ) (hT : T ≥ x.length + K) (R : Fin (2 ^ r T)),
    let out := V.run x T K hT R
    out.T' ≤ d T ∧ out.k ≤ q T

end MachineVerifierSpecification

end

end
end PCP.BGHSV05
