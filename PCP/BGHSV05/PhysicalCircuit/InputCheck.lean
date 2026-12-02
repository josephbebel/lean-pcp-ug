import PCP.BGHSV05.PhysicalCircuit.CodeCheck

/-!
# Circuits for the binary input-block check

This file builds the Boolean circuit for the input conjunct `binaryInputCheck` of
`PCP.BGHSV04.binaryAcceptLocal`. For an input query, every bit of the answer block of
`a + eccBlockLength a` bits must equal its first bit; a proof query imposes no condition. The
circuit uses at most `3 (a + eccBlockLength a) + 1` gates.
-/

namespace PCP.BGHSV05
section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit
open PCP.BGHSV04

/-- The circuit for the conjunct `binaryInputCheck V hA x R answers j`: for an input query `j`,
it accepts iff every bit of block `j` equals the bit in slot `0`; for a proof query it is constantly
true. -/
noncomputable def binaryInputCheckSharedCircuit
    {X Rand : Type*} {K proofLen a queryCount : ℕ}
    [Fintype Rand] (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (x : X) (R : Rand) (j : Fin queryCount) :
    SharedBinaryEncoderCircuit (queryCount * (a + eccBlockLength a)) 1 :=
  match V.query x R j with
  | Sum.inl _ =>
      compose
        (indexedXorSharedCircuit
          (fun s => finProdFinEquiv (j, s))
          (fun _ => finProdFinEquiv (j, binaryFirstSlot a hA)))
        (allFalseMaskSharedCircuit (fun _ => true))
  | Sum.inr _ => constTrueSharedCircuit _

theorem binaryInputCheckSharedCircuit_eval_eq_true_iff
    {X Rand : Type*} {K proofLen a queryCount : ℕ}
    [Fintype Rand] (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (x : X) (R : Rand)
    (answers : Fin (binaryQueryCount a queryCount) → Fin 2)
    (j : Fin queryCount) :
    (binaryInputCheckSharedCircuit V hA x R j).evalOutputs
        (fun p => eccFinTwoToBool (answers p)) 0 = true ↔
      binaryInputCheck V hA x R answers j := by
  unfold binaryQueryCount at answers
  cases hq : V.query x R j with
  | inl k =>
      rw [binaryInputCheckSharedCircuit, hq, compose_evalOutputs,
        allFalseMaskSharedCircuit_eval, allFalseMaskValue_eq_true_iff,
        indexedXorSharedCircuit_eval]
      simp only [binaryInputCheck, hq]
      constructor
      · intro h s
        have hs := h s trivial
        have hb :
            eccFinTwoToBool (answers (finProdFinEquiv (j, s))) =
              eccFinTwoToBool
                (answers (finProdFinEquiv (j, binaryFirstSlot a hA))) := by
          cases hleft :
              eccFinTwoToBool (answers (finProdFinEquiv (j, s))) <;>
            cases hright :
              eccFinTwoToBool
                (answers (finProdFinEquiv (j, binaryFirstSlot a hA))) <;>
            simp_all
        have hfin := congrArg eccBoolToFinTwo hb
        simpa using hfin
      · intro h s _
        specialize h s
        rw [h]
        cases answers (finProdFinEquiv (j, binaryFirstSlot a hA)) using Fin.cases <;> rfl
  | inr i =>
      rw [binaryInputCheckSharedCircuit, hq, constTrueSharedCircuit_eval]
      simp [binaryInputCheck, hq]

theorem binaryInputCheckSharedCircuit_size_le
    {X Rand : Type*} {K proofLen a queryCount : ℕ}
    [Fintype Rand] (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (x : X) (R : Rand) (j : Fin queryCount) :
    (binaryInputCheckSharedCircuit V hA x R j).size ≤
      3 * (a + eccBlockLength a) + 1 := by
  cases hq : V.query x R j with
  | inl k =>
      rw [binaryInputCheckSharedCircuit, hq, compose_size,
        indexedXorSharedCircuit_size]
      have hall := allFalseMaskSharedCircuit_size_le
        (fun _ : Fin (a + eccBlockLength a) => true)
      omega
  | inr i =>
      rw [binaryInputCheckSharedCircuit, hq, constTrueSharedCircuit_size]
      omega

end
end PCP.BGHSV05
