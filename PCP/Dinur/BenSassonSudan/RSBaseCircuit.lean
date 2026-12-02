import PCP.BGHSV05.FieldCircuit.RSBaseAccept
import PCP.BGHSV05.FieldCircuit.Arithmetic

/-!
# Polynomial-size circuits for the base case of the Ben-Sasson–Sudan RS verifier

The base case of the recursive Reed–Solomon verifier of Ben-Sasson–Sudan reads all of at most
64 field answers and checks that they form a Reed–Solomon codeword of degree below `d`
(`rsBaseAccept64`). This check is the vanishing of fixed Lagrange syndromes, which are
`ZMod 2`-linear in the answer bits, so it is computed by XOR circuits followed by a test that
every syndrome bit is zero. The resulting circuit has size `O(f²)` in the field bit width `f`,
for any binary basis of `F` (`exists_rsBaseAccept64_polynomialCircuit`).
-/

namespace PCP.Dinur
section
open PCP.BenSassonSudan
open PCP.BGHSV05 Codes.Spielman Codes.Spielman.SharedBinaryEncoderCircuit
noncomputable section

/-- For every evaluation set `S` with `|S| ≤ 64`, degree `d` and basis of `F` over `ZMod 2`,
the base acceptance predicate `rsBaseAccept64 S d` is computed on the bit-encoded answers by a
circuit of size at most `4096 f² + 128 f + 1`. -/
theorem _root_.PCP.BenSassonSudan.exists_rsBaseAccept64_polynomialCircuit
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
    {f : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (S : Finset F) (d : ℕ) (hcard : S.card ≤ 64) :
    ∃ C : SharedBinaryEncoderCircuit (64 * f) 1,
      (∀ answers : Fin 64 → F,
        C.evalOutputs (fun p => fieldBasisBitsEquiv basis
          (answers (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2) 0 = true ↔
        rsBaseAccept64 S d hcard answers) ∧
      C.size ≤ 4096 * f ^ 2 + 128 * f + 1 := by
  classical
  let idx (i : Fin S.card) : Fin 64 := ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩
  let syndrome (bits : Fin (64 * f) → Bool) (j : Fin (S.card - d)) : F :=
    ∑ i : Fin S.card, ∑ b : Fin f,
      if bits (finProdFinEquiv (idx i, b)) then
        basis b * rsBaseSyndromeCoeff S (d + j.val) i else 0
  let output (bits : Fin (64 * f) → Bool) (p : Fin ((S.card - d) * f)) : Bool :=
    fieldBasisBitsEquiv basis (syndrome bits (finProdFinEquiv.symm p).1)
      (finProdFinEquiv.symm p).2
  have hzero : output (fun _ => false) = fun _ => false := by
    funext p
    simp [output, syndrome, fieldBasisBitsEquiv_zero]
  have hxor : ∀ x y, output (fun i => x i ^^ y i) =
      fun p => output x p ^^ output y p := by
    intro x y
    have hsum (j) : syndrome (fun i => x i ^^ y i) j =
        syndrome x j + syndrome y j := by
      simp only [syndrome, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro b hb
      have hite (a b : Bool) (c : F) :
          (if a ^^ b then c else 0) =
            (if a then c else 0) + (if b then c else 0) := by
        cases a <;> cases b <;> simp [CharTwo.add_self_eq_zero]
      exact hite _ _ _
    funext p
    dsimp [output]
    rw [hsum, fieldBasisBitsEquiv_add]
  have hencode (answers : Fin 64 → F) (j : Fin (S.card - d)) :
      syndrome (fun p => fieldBasisBitsEquiv basis
        (answers (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2) j =
      ∑ i : Fin S.card, answers (idx i) * rsBaseSyndromeCoeff S (d + j.val) i := by
    dsimp [syndrome]
    apply Finset.sum_congr rfl
    intro i hi
    rw [field_eq_sum_basis_bits basis (answers (idx i)), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b hb
    simp only [Equiv.symm_apply_apply]
    cases fieldBasisBitsEquiv basis (answers (idx i)) b <;> simp
  let C := compose (xorHomSharedCircuit output)
    (indexedAllFalseDecisionSharedCircuit (id : Fin ((S.card - d) * f) → _))
  refine ⟨C, ?_, ?_⟩
  · intro answers
    rw [show C = _ from rfl, compose_evalOutputs,
      indexedAllFalseDecisionSharedCircuit_eval_eq_true_iff,
      xorHomSharedCircuit_eval output hzero hxor]
    rw [rsBaseAccept64, rsBaseAccept_iff_forall_Ico_syndrome_eq_zero,
      ← forall_fin_sub_iff_forall_mem_Ico]
    constructor
    · intro hall j
      apply (fieldBasisBitsEquiv basis).injective
      funext b
      have h := hall (finProdFinEquiv (j, b))
      simp only [id_eq, output, Equiv.symm_apply_apply, hencode] at h
      rw [fieldBasisBitsEquiv_zero]
      exact h
    · intro hall p
      dsimp [output]
      rw [hencode, hall, fieldBasisBitsEquiv_zero]
  · have hlin := xorHomSharedCircuit_size_le output
    have htest := indexedAllFalseDecisionSharedCircuit_size_le
      (id : Fin ((S.card - d) * f) → _)
    have hn : S.card - d ≤ 64 := (Nat.sub_le _ _).trans hcard
    have hlen : (S.card - d) * f ≤ 64 * f := Nat.mul_le_mul_right f hn
    have hcost : ((S.card - d) * f) * (64 * f) ≤ (64 * f) * (64 * f) :=
      Nat.mul_le_mul_right _ hlen
    dsimp [C]
    rw [compose_size]
    nlinarith
end
end
end PCP.Dinur

