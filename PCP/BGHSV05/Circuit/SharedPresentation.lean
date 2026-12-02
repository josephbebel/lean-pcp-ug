import PCP.BGHSV05.Circuit.Presentation
import PCP.BGHSV05.Circuit.SharedRawProgram

/-!
# Circuit presentations from shared Boolean circuits

If a pair language is decided, at each explicit input `x`, by a one-output shared Boolean circuit
of size at most `S`, then it has a `CircuitPresentation` with `max K (3 + 7S)` gates
(`exists_circuitPresentation_of_sharedCircuit`). Each shared circuit is translated into an AND/NOT
straight-line program with at most `3 + 7S` gates (`exists_rawProgram_of_sharedCircuit`), and the
programs are padded to the common gate count, which does not change their output.
-/

namespace PCP.BGHSV05
section

open Codes.Spielman

noncomputable section

/-- If, for every explicit input `x`, the language `L` at `x` is decided by the one-output shared
Boolean circuit `C x` with `(C x).size ≤ S`, then `L` has a `CircuitPresentation` with
`max K (3 + 7 · S)` gates. -/
theorem exists_circuitPresentation_of_sharedCircuit
    {X : Type} {K S : ℕ} {L : PCP.BGHSV04.PairLanguage X K 1}
    (hK : 0 < K) (C : X → SharedBinaryEncoderCircuit K 1)
    (hsize : ∀ x, (C x).size ≤ S)
    (hdecides : ∀ (x : X) (y : PCP.BGHSV04.ImplicitInput K 1),
      L x y ↔ (C x).evalOutputs (fun i => decide (y i = 1)) 0 = true) :
    Nonempty (CircuitPresentation X K (max K (3 + 7 * S)) L) := by
  classical
  let N := max K (3 + 7 * S)
  have hex : ∀ x, ∃ p : RawProgram K,
      p.numGates ≤ 3 + 7 * (C x).size ∧
      ∀ inp, p.val inp p.out = (C x).evalOutputs inp 0 :=
    fun x => exists_rawProgram_of_sharedCircuit hK (C x) 0
  let p : X → RawProgram K := fun x => Classical.choose (hex x)
  have hp : ∀ x, (p x).numGates ≤ 3 + 7 * (C x).size ∧
      ∀ inp, (p x).val inp (p x).out = (C x).evalOutputs inp 0 :=
    fun x => Classical.choose_spec (hex x)
  have hpN : ∀ x, (p x).numGates ≤ N := by
    intro x
    exact (hp x).1.trans <| le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 7 (hsize x)) 3)
      (Nat.le_max_right _ _)
  let q : X → RawProgram K := fun x => (p x).pad hK N (hpN x)
  refine ⟨{
    circuit := fun x => (q x).toCircuit
    numVars_eq := ?_
    decides := ?_
  }⟩
  · intro x
    simp [q, RawProgram.toCircuit, RawProgram.pad, N]
  · intro x y
    rw [hdecides, RawProgram.satByInput_toCircuit]
    rw [show (q x).out = (p x).out by
      exact RawProgram.pad_out (p x) hK N (hpN x)]
    rw [RawProgram.pad_val (p x) hK N (hpN x)
      (fun i => decide (y i = 1)) (p x).out (p x).out_lt]
    rw [(hp x).2]

end

end
end PCP.BGHSV05
