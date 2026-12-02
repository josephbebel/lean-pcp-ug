import Mathlib
import Codes.Spielman.Circuit

/-!
# Spielman's recursive encoder layer

This file formalizes the encoding side of Section II, Lemmas 2 and 3, of Spielman, *Linear-time
encodable and decodable error-correcting codes*. The
error-reduction estimate is kept out of the circuit object: a recursive level is represented as in
the paper, with the `A` block computed once and then shared by the lower code and the final
error-reduction layer.

The `ErrorReductionLayer` values used here come from the explicit expander construction. This
file proves the structural recursion and its evaluation and size formulas; the distance induction
is in `Codes.Spielman.RecursiveDistance`.
-/

namespace Codes.Spielman

noncomputable section

open SharedBinaryEncoderCircuit
open scoped BigOperators

/-- The message width at recursion level `k`, with the base message width `n₀`. -/
def messageLength (n₀ k : ℕ) : ℕ := n₀ * 2 ^ k

@[simp] theorem messageLength_zero (n₀ : ℕ) : messageLength n₀ 0 = n₀ := by
  simp [messageLength]

theorem messageLength_succ (n₀ k : ℕ) :
    messageLength n₀ (k + 1) = 2 * messageLength n₀ k := by
  simp [messageLength, pow_succ]
  ring

/-- The output width of the recursive code.  The recursive equation is parenthesized to match the
parallel circuit assembly: message block, lower-code block, final check block. -/
def blockLength (n₀ k : ℕ) : ℕ :=
  match k with
  | 0 => 4 * n₀
  | k + 1 =>
      (messageLength n₀ (k + 1) + blockLength n₀ k) + messageLength n₀ (k + 1)

@[simp] theorem blockLength_zero (n₀ : ℕ) : blockLength n₀ 0 = 4 * n₀ := by
  rfl

@[simp] theorem blockLength_succ (n₀ k : ℕ) :
    blockLength n₀ (k + 1) =
      (messageLength n₀ (k + 1) + blockLength n₀ k) + messageLength n₀ (k + 1) := by
  rfl

/-- A fixed error-reduction layer: its check word is the evaluation of its shared encoder circuit.
This is the circuit form of Spielman's Definition 1; the error-reduction property itself is
proved separately for the concrete layers. -/
structure ErrorReductionLayer (messageLength checkLength : ℕ) where
  circuit : SharedBinaryEncoderCircuit messageLength checkLength

namespace ErrorReductionLayer

variable {messageLength checkLength : ℕ} (R : ErrorReductionLayer messageLength checkLength)

/-- The check word of `x`: the outputs of the layer's circuit on input `x`. -/
def check (x : Fin messageLength → Bool) : Fin checkLength → Bool :=
  R.circuit.evalOutputs x

@[simp] theorem check_eq (x : Fin messageLength → Bool) :
    R.check x = R.circuit.evalOutputs x := rfl

theorem check_apply (x : Fin messageLength → Bool) (j : Fin checkLength) :
    R.check x j = R.circuit.evalOutputs x j := rfl

end ErrorReductionLayer

/-- The exact data used by the recursive encoder.  `reductionA k` computes `Aₖ` from `Mₖ`; the
second layer computes `Cₖ` from the complete lower-code block `Aₖ ∪ Bₖ`.  At the paper dimensions,
`blockLength n₀ k = messageLength n₀ (k + 2)`; keeping the recursive block width in the type makes
the concatenation and circuit assembly definitional, while that arithmetic identity is proved
separately below. -/
structure RecursiveEncoderData (n₀ : ℕ) where
  base : SharedBinaryEncoderCircuit (messageLength n₀ 0) (blockLength n₀ 0)
  reductionA : ∀ k, ErrorReductionLayer
    (messageLength n₀ (k + 1)) (messageLength n₀ k)
  reductionC : ∀ k, ErrorReductionLayer
    (blockLength n₀ k) (messageLength n₀ (k + 1))

theorem blockLength_eq_messageLength_succ_succ (n₀ k : ℕ) :
    blockLength n₀ k = messageLength n₀ (k + 2) := by
  induction k with
  | zero => simp [blockLength, messageLength]; ring
  | succ k ih =>
      simp [blockLength, messageLength, pow_succ,  ih]
      ring

/-! ## One recursive level -/

/-- One level of the recursion as a circuit: on `x : Fin m' → Bool` it computes `a = A x`, the
lower codeword `L a`, and the check word `C (L a)`, and outputs `x ++ L a ++ C (L a)`
(`recursiveStep_evalOutputs`). -/
def recursiveStep {m m' block : ℕ}
    (A : SharedBinaryEncoderCircuit m' m)
    (L : SharedBinaryEncoderCircuit m block)
    (C : SharedBinaryEncoderCircuit block m') :
    SharedBinaryEncoderCircuit m' ((m' + block) + m') := by
  let xA : SharedBinaryEncoderCircuit m' (m' + m) :=
    parallel (wireCircuit (fun i : Fin m' => i)) A
  let lower : SharedBinaryEncoderCircuit (m' + m) block :=
    compose (wireCircuit (Fin.natAdd m')) L
  let xLower : SharedBinaryEncoderCircuit (m' + m) (m' + block) :=
    parallel (wireCircuit (Fin.castAdd m)) lower
  let final : SharedBinaryEncoderCircuit (m' + block) m' :=
    compose (wireCircuit (Fin.natAdd m')) C
  let keep : SharedBinaryEncoderCircuit (m' + block) ((m' + block) + m') :=
    parallel (wireCircuit (fun i : Fin (m' + block) => i)) final
  exact compose xA (compose xLower keep)

theorem recursiveStep_size {m m' block : ℕ}
    (A : SharedBinaryEncoderCircuit m' m)
    (L : SharedBinaryEncoderCircuit m block)
    (C : SharedBinaryEncoderCircuit block m') :
    (recursiveStep A L C).size = A.size + L.size + C.size := by
  simp [recursiveStep, compose_size, parallel_size, wireCircuit_size, Nat.add_assoc,
    Nat.add_left_comm, Nat.add_comm]

theorem recursiveStep_evalOutputs {m m' block : ℕ}
    (A : SharedBinaryEncoderCircuit m' m)
    (L : SharedBinaryEncoderCircuit m block)
    (C : SharedBinaryEncoderCircuit block m')
    (x : Fin m' → Bool) :
    (recursiveStep A L C).evalOutputs x =
      Fin.append (Fin.append x (L.evalOutputs (A.evalOutputs x)))
        (C.evalOutputs (L.evalOutputs (A.evalOutputs x))) := by
  have hA : (fun j => A.eval x (A.outputs j)) = A.evalOutputs x := rfl
  have hL : (fun j => L.eval (A.evalOutputs x) (L.outputs j)) =
      L.evalOutputs (A.evalOutputs x) := rfl
  simp [recursiveStep, compose_evalOutputs, parallel_evalOutputs,
    wireCircuit_evalOutputs, evalOutputs, hA, hL]

/-! ## The recursive family -/

/-- The arithmetic recurrence is not definitionally transparent through a dependent circuit type,
so this is the explicit, proof-irrelevant output-index transport used by the recursive family. -/
def castOutputs {inputs outputs outputs' : ℕ} (h : outputs = outputs')
    (C : SharedBinaryEncoderCircuit inputs outputs) :
    SharedBinaryEncoderCircuit inputs outputs' := h ▸ C

theorem castOutputs_evalOutputs {inputs outputs outputs' : ℕ} (h : outputs = outputs')
    (C : SharedBinaryEncoderCircuit inputs outputs) (x : Fin inputs → Bool) :
    (castOutputs h C).evalOutputs x =
      fun j => C.evalOutputs x (Fin.cast h.symm j) := by
  cases h
  rfl

theorem castOutputs_size {inputs outputs outputs' : ℕ} (h : outputs = outputs')
    (C : SharedBinaryEncoderCircuit inputs outputs) :
    (castOutputs h C).size = C.size := by
  cases h
  rfl

/-- The recursive encoder circuit at level `k`: the base circuit at level `0`, and at level
`k + 1` the `recursiveStep` built from `reductionA k`, the level-`k` circuit and `reductionC k`. -/
def recursiveCircuit (I : RecursiveEncoderData n₀) : ∀ k,
    SharedBinaryEncoderCircuit (messageLength n₀ k) (blockLength n₀ k)
  | 0 => I.base
  | k + 1 =>
      castOutputs (blockLength_succ n₀ k).symm
        (recursiveStep (I.reductionA k).circuit (recursiveCircuit I k)
          (I.reductionC k).circuit)

theorem recursiveCircuit_evalOutputs (I : RecursiveEncoderData n₀) (k : ℕ)
    (x : Fin (messageLength n₀ k) → Bool) :
    (recursiveCircuit I k).evalOutputs x =
      match k with
      | 0 => I.base.evalOutputs x
      | k + 1 =>
          let a := (I.reductionA k).check x
          let lower := (recursiveCircuit I k).evalOutputs a
          fun j =>
            (Fin.append (Fin.append x lower)
              ((I.reductionC k).check lower))
              (Fin.cast (blockLength_succ n₀ k) j) := by
  cases k with
  | zero => rfl
  | succ k =>
      rw [recursiveCircuit, castOutputs_evalOutputs, recursiveStep_evalOutputs]
      rfl

/-- The size of the level-`k` encoder is the base size plus the sizes of the two
error-reduction layers at each level `j < k`. -/
theorem recursiveCircuit_size (I : RecursiveEncoderData n₀) : ∀ k,
    (recursiveCircuit I k).size =
      I.base.size +
        ∑ j ∈ Finset.range k,
          ((I.reductionA j).circuit.size + (I.reductionC j).circuit.size) := by
  intro k
  induction k with
  | zero => simp [recursiveCircuit]
  | succ k ih =>
      rw [recursiveCircuit, castOutputs_size, recursiveStep_size, ih]
      simp only [Finset.sum_range_succ]
      ring

end

end Codes.Spielman
