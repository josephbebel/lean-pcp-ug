import PCP.BGHSV05.Circuit.SharedBoolean
import PCP.BGHSV04.Binary.ECC

/-!
# Circuits for the Spielman codeword check

This file builds the Boolean circuit for the codeword conjunct `binaryCodeCheck` of
`PCP.BGHSV04.binaryAcceptLocal`. For a proof-query block of `a + eccBlockLength a` bits, the
circuit runs the Spielman encoder circuit `spielmanECCFamily.circuit a` on the first `a` bits,
XORs its outputs with the last `eccBlockLength a` bits, and accepts iff every XOR is `false`. It
uses at most `circuitExpansion · a + 3 · eccBlockLength a + 1` gates.
-/

namespace PCP.BGHSV05
section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit
open PCP.BGHSV04

/-- The circuit whose output `j` is the XOR of inputs `left j` and `right j`, with exactly one
gate per output. -/
def indexedXorSharedCircuit {inputs : ℕ} : {outputs : ℕ} →
    (Fin outputs → Fin inputs) → (Fin outputs → Fin inputs) →
      SharedBinaryEncoderCircuit inputs outputs
  | 0, _, _ => wireCircuit (fun i : Fin 0 => Fin.elim0 i)
  | outputs + 1, left, right =>
      let lastPair : SharedBinaryEncoderCircuit inputs 2 :=
        wireCircuit (Fin.cases (left (Fin.last outputs))
          (fun _ => right (Fin.last outputs)))
      parallel
        (indexedXorSharedCircuit
          (fun j => left j.castSucc) (fun j => right j.castSucc))
        (compose lastPair xorGateSharedCircuit)

theorem indexedXorSharedCircuit_eval {inputs outputs : ℕ}
    (left right : Fin outputs → Fin inputs) (x : Fin inputs → Bool) :
    (indexedXorSharedCircuit left right).evalOutputs x =
      fun j => x (left j) ^^ x (right j) := by
  induction outputs with
  | zero =>
      funext j
      exact Fin.elim0 j
  | succ outputs ih =>
      funext j
      induction j using Fin.addCases with
      | left j =>
          change
            (parallel
              (indexedXorSharedCircuit
                (fun j => left j.castSucc) (fun j => right j.castSucc))
              (compose
                (wireCircuit (Fin.cases (left (Fin.last outputs))
                  (fun _ => right (Fin.last outputs))))
                xorGateSharedCircuit)).evalOutputs x (Fin.castAdd 1 j) = _
          rw [parallel_evalOutputs, Fin.append_left]
          have hj : Fin.castAdd 1 j = j.castSucc := by
            ext
            rfl
          rw [hj]
          exact congrFun
            (ih (fun j => left j.castSucc) (fun j => right j.castSucc)) j
      | right j =>
          have hj : j = 0 := Fin.eq_zero j
          subst j
          have hlast : Fin.natAdd outputs (0 : Fin 1) = Fin.last outputs := by
            ext
            rfl
          rw [hlast]
          change
            (parallel
              (indexedXorSharedCircuit
                (fun j => left j.castSucc) (fun j => right j.castSucc))
              (compose
                (wireCircuit (Fin.cases (left (Fin.last outputs))
                  (fun _ => right (Fin.last outputs))))
                xorGateSharedCircuit)).evalOutputs x (Fin.natAdd outputs 0) =
              (x (left (Fin.last outputs)) ^^ x (right (Fin.last outputs)))
          rw [parallel_evalOutputs, Fin.append_right, compose_evalOutputs,
            xorGateSharedCircuit_eval, wireCircuit_evalOutputs]
          rfl

theorem indexedXorSharedCircuit_size {inputs outputs : ℕ}
    (left right : Fin outputs → Fin inputs) :
    (indexedXorSharedCircuit left right).size = outputs := by
  induction outputs with
  | zero =>
      simp [indexedXorSharedCircuit, wireCircuit_size]
  | succ outputs ih =>
      simp [indexedXorSharedCircuit, parallel_size, compose_size,
        wireCircuit_size, xorGateSharedCircuit_size, ih]

/-- The circuit accepting a block of `a + eccBlockLength a` bits iff its last
`eccBlockLength a` bits are the Spielman encoding of its first `a` bits. -/
noncomputable def spielmanBlockConsistencySharedCircuit (a : ℕ) :
    SharedBinaryEncoderCircuit (a + eccBlockLength a) 1 :=
  let raw : SharedBinaryEncoderCircuit (a + eccBlockLength a) a :=
    wireCircuit (fun i => Fin.castAdd (eccBlockLength a) i)
  let expected := compose raw (spielmanECCFamily.circuit a)
  let observed : SharedBinaryEncoderCircuit (a + eccBlockLength a)
      (eccBlockLength a) :=
    wireCircuit (fun i => Fin.natAdd a i)
  let differences :=
    compose (parallel expected observed)
      (indexedXorSharedCircuit
        (fun i => Fin.castAdd (eccBlockLength a) i)
        (fun i => Fin.natAdd (eccBlockLength a) i))
  compose differences (allFalseMaskSharedCircuit (fun _ => true))

theorem spielmanBlockConsistencySharedCircuit_eval_eq_true_iff
    (a : ℕ) (x : Fin (a + eccBlockLength a) → Bool) :
    (spielmanBlockConsistencySharedCircuit a).evalOutputs x 0 = true ↔
      ∀ bit : Fin (eccBlockLength a),
        x (Fin.natAdd a bit) =
          spielmanECCFamily.encode a
            (fun originalBit => x (Fin.castAdd (eccBlockLength a) originalBit)) bit := by
  rw [spielmanBlockConsistencySharedCircuit, compose_evalOutputs,
    allFalseMaskSharedCircuit_eval]
  change allFalseMaskValue (fun _ : Fin (eccBlockLength a) => true) _ = true ↔ _
  rw [allFalseMaskValue_eq_true_iff]
  rw [compose_evalOutputs, indexedXorSharedCircuit_eval,
    parallel_evalOutputs, compose_evalOutputs, spielmanECCFamily.circuit_eval,
    wireCircuit_evalOutputs]
  constructor
  · intro h bit
    have hb := h bit rfl
    change
      (Fin.append
          (spielmanECCFamily.encode a
            (fun j => x (Fin.castAdd (eccBlockLength a) j)))
          ((wireCircuit (fun i => Fin.natAdd a i)).evalOutputs x)
          (Fin.castAdd (eccBlockLength a) bit) ^^
        Fin.append
          (spielmanECCFamily.encode a
            (fun j => x (Fin.castAdd (eccBlockLength a) j)))
          ((wireCircuit (fun i => Fin.natAdd a i)).evalOutputs x)
          (Fin.natAdd (eccBlockLength a) bit)) = false at hb
    rw [Fin.append_left, Fin.append_right, wireCircuit_evalOutputs] at hb
    cases he : spielmanECCFamily.encode a
        (fun j => x (Fin.castAdd (eccBlockLength a) j)) bit <;>
      cases hx : x (Fin.natAdd a bit) <;> simp_all
  · intro h bit _
    change
      (Fin.append
          (spielmanECCFamily.encode a
            (fun j => x (Fin.castAdd (eccBlockLength a) j)))
          ((wireCircuit (fun i => Fin.natAdd a i)).evalOutputs x)
          (Fin.castAdd (eccBlockLength a) bit) ^^
        Fin.append
          (spielmanECCFamily.encode a
            (fun j => x (Fin.castAdd (eccBlockLength a) j)))
          ((wireCircuit (fun i => Fin.natAdd a i)).evalOutputs x)
          (Fin.natAdd (eccBlockLength a) bit)) = false
    rw [Fin.append_left, Fin.append_right, wireCircuit_evalOutputs]
    change
      (spielmanECCFamily.encode a
          (fun j => x (Fin.castAdd (eccBlockLength a) j)) bit ^^
        x (Fin.natAdd a bit)) = false
    specialize h bit
    rw [h]
    cases spielmanECCFamily.encode a
      (fun j => x (Fin.castAdd (eccBlockLength a) j)) bit <;> rfl

theorem spielmanBlockConsistencySharedCircuit_size_le (a : ℕ) :
    (spielmanBlockConsistencySharedCircuit a).size ≤
      spielmanECCFamily.circuitExpansion * a +
        3 * eccBlockLength a + 1 := by
  simp only [spielmanBlockConsistencySharedCircuit, compose_size, parallel_size,
    wireCircuit_size, indexedXorSharedCircuit_size]
  simp only [Nat.zero_add, eccBlockLength]
  have hc := spielmanECCFamily.circuit_size_le a
  have hall := allFalseMaskSharedCircuit_size_le
    (fun _ : Fin (spielmanECCFamily.blockLength a) => true)
  omega

/-- The circuit for the conjunct `binaryCodeCheck V x R answers j`: constantly true for an input
query `j`, and `spielmanBlockConsistencySharedCircuit` on block `j` for a proof query. -/
noncomputable def binaryCodeCheckSharedCircuit
    {X Rand : Type*} {K proofLen a queryCount : ℕ}
    [Fintype Rand] (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (j : Fin queryCount) :
    SharedBinaryEncoderCircuit (queryCount * (a + eccBlockLength a)) 1 :=
  match V.query x R j with
  | Sum.inl _ => constTrueSharedCircuit _
  | Sum.inr _ =>
      compose
        (wireCircuit (fun s : Fin (a + eccBlockLength a) =>
          finProdFinEquiv (j, s)))
        (spielmanBlockConsistencySharedCircuit a)

theorem binaryCodeCheckSharedCircuit_eval_eq_true_iff
    {X Rand : Type*} {K proofLen a queryCount : ℕ}
    [Fintype Rand] (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand)
    (answers : Fin (binaryQueryCount a queryCount) → Fin 2)
    (j : Fin queryCount) :
    (binaryCodeCheckSharedCircuit V x R j).evalOutputs
        (fun p => eccFinTwoToBool (answers p)) 0 = true ↔
      binaryCodeCheck V x R answers j := by
  unfold binaryQueryCount at answers
  cases hq : V.query x R j with
  | inl k =>
      rw [binaryCodeCheckSharedCircuit, hq, constTrueSharedCircuit_eval]
      simp [binaryCodeCheck, hq]
  | inr i =>
      rw [binaryCodeCheckSharedCircuit, hq, compose_evalOutputs,
        spielmanBlockConsistencySharedCircuit_eval_eq_true_iff]
      simp only [binaryCodeCheck, hq]
      have hwire := wireCircuit_evalOutputs
        (inputs := queryCount * (a + eccBlockLength a))
        (outputs := a + eccBlockLength a)
        (fun s => finProdFinEquiv (j, s))
        (fun p => eccFinTwoToBool (answers p))
      rw [hwire]

theorem binaryCodeCheckSharedCircuit_size_le
    {X Rand : Type*} {K proofLen a queryCount : ℕ}
    [Fintype Rand] (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (j : Fin queryCount) :
    (binaryCodeCheckSharedCircuit V x R j).size ≤
      spielmanECCFamily.circuitExpansion * a +
        3 * eccBlockLength a + 1 := by
  cases hq : V.query x R j with
  | inl k =>
      rw [binaryCodeCheckSharedCircuit, hq, constTrueSharedCircuit_size]
      omega
  | inr i =>
      rw [binaryCodeCheckSharedCircuit, hq, compose_size, wireCircuit_size]
      simpa using spielmanBlockConsistencySharedCircuit_size_le a

end
end PCP.BGHSV05
