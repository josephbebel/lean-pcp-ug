import PCP.Dinur.BenSassonSudan.RSBaseCircuit
import PCP.BenSassonSudan.Recursive.Family

/-!
# Uniform acceptance circuits for the recursive Ben-Sasson–Sudan RS verifier

This file shows that every acceptance predicate of the recursive Reed–Solomon verifier family
`rsVerifierFamily k L` of Ben-Sasson–Sudan is computed by a circuit of size
`4096 f² + 128 f + 1` in the field bit width `f`, uniformly in the recursion dimension `k`
(`exists_rsVerifierFamily_polynomialCircuit`). At a fixed seed the recursive verifier selects
one smaller row or column and runs the verifier of lower dimension on it, so strong induction
on `k` reduces to the base-case circuit of `PCP.Dinur.BenSassonSudan.RSBaseCircuit`.
-/
namespace PCP.Dinur
section
open PCP.BenSassonSudan
open PCP.BGHSV05 Codes.Spielman
noncomputable section

/-- Transport of a predicate along an equality of parameters: `P b (cast x) ↔ P a x` when
`a = b`. -/
theorem _root_.PCP.BenSassonSudan.bssVerifierParameter_cast_iff {T : Sort*} {A : T → Sort*}
    (P : ∀ t, A t → Prop) {a b : T} (h : a = b)
    (e : A a = A b) (x : A a) :
    P b (Eq.mp e x) ↔ P a x := by
  subst b
  rfl

/-- For every recursion dimension `k`, every seed `r` of `rsVerifierFamily k L` has an
acceptance circuit on the 64 bit-encoded field answers of size at most
`4096 f² + 128 f + 1`. -/
theorem _root_.PCP.BenSassonSudan.exists_rsVerifierFamily_polynomialCircuit
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    [Algebra (ZMod 2) F] {f : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (k : ℕ) (L : AddSubgroup F) [Fintype L] (hcard : Fintype.card L = 2 ^ k) :
    let family := rsVerifierFamily k L hcard
    letI := family.proofFintype
    ∀ r, ∃ C : SharedBinaryEncoderCircuit (64 * f) 1,
      (∀ answers : Fin 64 → F,
        C.evalOutputs (fun p => fieldBasisBitsEquiv basis
          (answers (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2) 0 = true ↔
        family.verifier.accept r answers) ∧
      C.size ≤ 4096 * f ^ 2 + 128 * f + 1 := by
  let circuitBound {R : Type} (accept : R → (Fin 64 → F) → Prop) : Prop :=
    ∀ r, ∃ C : SharedBinaryEncoderCircuit (64 * f) 1,
      (∀ answers : Fin 64 → F, C.evalOutputs (fun p => fieldBasisBitsEquiv basis
        (answers (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2) 0 = true ↔
        accept r answers) ∧ C.size ≤ 4096 * f ^ 2 + 128 * f + 1
  induction k using Nat.strong_induction_on generalizing L with
  | ind k ih =>
    rw [rsVerifierFamily]
    split
    · rename_i hk
      dsimp only
      apply (bssVerifierParameter_cast_iff
        (A := fun m => @PCPPVerifier (parentCoordinates L) PEmpty F
          inferInstance inferInstance inferInstance inferInstance inferInstance
          64 (structuredRecursiveBitTape m) inferInstance
          (reedSolomonCode (parentCoordinates L) (Fintype.card L / 8))
          (rsFamilySoundness k))
        (fun _ V => circuitBound V.accept)
        (rsRandomnessBitsBound_of_le_six k hk).symm _ _).2
      apply (bssVerifierParameter_cast_iff
        (A := fun n => @PCPPVerifier (parentCoordinates L) PEmpty F
          inferInstance inferInstance inferInstance inferInstance inferInstance
          64 (structuredRecursiveBitTape 0) inferInstance
          (reedSolomonCode (parentCoordinates L) (n / 8))
          (rsFamilySoundness k))
        (fun _ V => circuitBound V.accept)
        (parentCoordinates_card L) _ _).2
      intro r
      exact exists_rsBaseAccept64_polynomialCircuit basis
        (parentCoordinates L) ((parentCoordinates L).card / 8) (by
          rw [parentCoordinates_card, hcard]
          calc 2 ^ k ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) hk
               _ = 64 := by norm_num)
    · rename_i hk
      extract_lets
        hk7 geometry L0 L1 L00 u v extra hsup hdisj hcard0 hcard1 hdiv hcard00 hL00 hu hv
        hextra hcard0' hcard1' hcard00' hdiv' hrowCard himageCard hL0le rowFamily columnFamily
        RowIndex ColumnIndex rowFintype columnFintype rowDecidableEq columnDecidableEq rowDepth
        columnDepth commonDepth κ hκ commonChildBits hrowTape hcolumnTape hrowDepth
        hcolumnDepth rowChild Vchild Vnormalized hcolumnCoordCard columnChild childVerifiers e1
        e00 er hrowProofCard hcolumnProofCard hr hc Vstep Vclipped hdegree hcoords family
      let : Fintype L0 := Fintype.ofFinite _
      let : Fintype L1 := Fintype.ofFinite _
      let : Fintype L00 := Fintype.ofFinite _
      let : Fintype ↥(L0 ⊔ L1) := Fintype.ofFinite _
      let : ∀ β : L1, Fintype (RowIndex β) := rowFintype
      let : ∀ α : L00, Fintype (ColumnIndex α) := columnFintype
      dsimp only [family]
      apply (bssVerifierParameter_cast_iff
        (A := fun S : Finset F => @PCPPVerifier S
          (structuredProofIndex L0 L1 L00 extra RowIndex ColumnIndex) F
          inferInstance inferInstance inferInstance inferInstance inferInstance
          64 (structuredRecursiveBitTape (rsRandomnessBitsBound k)) inferInstance
          (reedSolomonCode S (Fintype.card L / 8)) (rsFamilySoundness k))
        (fun _ V => circuitBound V.accept) hcoords _ _).2
      apply (bssVerifierParameter_cast_iff
        (A := fun d => @PCPPVerifier (parentCoordinates (L0 ⊔ L1))
          (structuredProofIndex L0 L1 L00 extra RowIndex ColumnIndex) F
          inferInstance inferInstance inferInstance inferInstance inferInstance
          64 (structuredRecursiveBitTape (rsRandomnessBitsBound k)) inferInstance
          (reedSolomonCode (parentCoordinates (L0 ⊔ L1)) d) (rsFamilySoundness k))
        (fun _ V => circuitBound V.accept) hdegree _ _).2
      dsimp only [Vclipped, pcppVerifier_clipSoundness, Vstep,
        structuredRecursiveBitTapePCPPVerifier, structuredRecursiveAccept_from_bitTape,
        structuredRecursiveAccept, childVerifiers]

      have hrow : ∀ β : L1, circuitBound (rowChild β).accept := by
        intro β
        let : Fintype (structuredRowSpace L00 extra β) := Fintype.ofFinite _
        have hrc : (structuredRowCoordinates L0 L1 L00 extra β).card =
            Fintype.card (structuredRowSpace L00 extra β) := by
          rw [structuredRowCoordinates_eq_parentCoordinates, parentCoordinates_card]
        dsimp only [rowChild]
        apply (bssVerifierParameter_cast_iff
          (A := fun n => @PCPPVerifier (structuredRowCoordinates L0 L1 L00 extra β)
            (RowIndex β) F inferInstance inferInstance (rowFintype β)
            inferInstance inferInstance 64 (structuredRecursiveBitTape commonChildBits)
            inferInstance (reedSolomonCode (structuredRowCoordinates L0 L1 L00 extra β) (n / 8))
            (fun t => t / κ))
          (fun _ V => circuitBound V.accept) hrc.symm _ _).2
        dsimp only [id, structuredRecursiveBitTapeVerifierLift]
        generalize hv : (Eq.mp _ _) = V
        suffices hV : circuitBound V.accept from fun r =>
          hV (structuredRecursiveBitTape_prefix hrowTape r)
        subst V
        apply (bssVerifierParameter_cast_iff
          (A := fun S : Finset F => @PCPPVerifier S (RowIndex β) F
            inferInstance inferInstance (rowFintype β) inferInstance inferInstance
            64 (structuredRecursiveBitTape (rsRandomnessBitsBound (rsRowDimension k)))
            inferInstance (reedSolomonCode S (Fintype.card (structuredRowSpace L00 extra β) / 8))
            (fun t => t / κ))
          (fun _ V => circuitBound V.accept)
          (structuredRowCoordinates_eq_parentCoordinates L0 L1 L00 extra β).symm _ _).2
        exact ih (rsRowDimension k) (rsRowDimension_lt k (by omega))
          (structuredRowSpace L00 extra β) (hrowCard β)
      let : Fintype (additiveVanishingPolynomialImage L0 L1) := Fintype.ofFinite _
      let : Fintype columnFamily.ProofIndex := columnFamily.proofFintype
      have hcolumn : ∀ α : L00, circuitBound (columnChild α).accept := by
        intro α
        dsimp only [columnChild]
        apply (bssVerifierParameter_cast_iff
          (A := fun n => @PCPPVerifier (structuredColumnCoordinates L0 L1)
            (ColumnIndex α) F inferInstance inferInstance (columnFintype α)
            inferInstance inferInstance 64 (structuredRecursiveBitTape commonChildBits)
            inferInstance (reedSolomonCode (structuredColumnCoordinates L0 L1) (n / 8))
            (fun t => t / κ))
          (fun _ V => circuitBound V.accept) hcolumnCoordCard.symm _ _).2
        dsimp only [id, structuredRecursiveBitTapeVerifierLift]
        generalize hv : (Eq.mp _ _) = V
        suffices hV : circuitBound V.accept from fun r =>
          hV (structuredRecursiveBitTape_prefix hcolumnTape r)
        subst V
        apply (bssVerifierParameter_cast_iff
          (A := fun S : Finset F => @PCPPVerifier S (ColumnIndex α) F
            inferInstance inferInstance (columnFintype α) inferInstance inferInstance
            64 (structuredRecursiveBitTape (rsRandomnessBitsBound (rsColumnDimension k)))
            inferInstance (reedSolomonCode S (Fintype.card (additiveVanishingPolynomialImage L0 L1) / 8))
            (fun t => t / κ))
          (fun _ V => circuitBound V.accept)
          (structuredColumnCoordinates_eq_parentCoordinates L0 L1).symm _ _).2
        exact ih (rsColumnDimension k) (rsColumnDimension_lt k (by omega))
          (additiveVanishingPolynomialImage L0 L1) himageCard
      intro r
      let decoded := structuredRecursiveRandom_of_bitTape L1 L00 ((k + 1) / 2) (k / 2 + 2)
        (commonChildBits + 1) (rsRandomnessBitsBound k) e1 e00 er hr hc r
      by_cases hbranch : decoded.1 = true
      · obtain ⟨C, hC, hsize⟩ := hrow decoded.2.1.1 decoded.2.1.2
        refine ⟨C, ?_, hsize⟩
        intro answers
        change _ ↔ if decoded.1 = true then _ else _
        rw [ite_eq_left hbranch]
        exact hC answers
      · obtain ⟨C, hC, hsize⟩ := hcolumn decoded.2.2.1 decoded.2.2.2
        refine ⟨C, ?_, hsize⟩
        intro answers
        change _ ↔ if decoded.1 = true then _ else _
        rw [ite_eq_right hbranch]
        exact hC answers
end
end
end PCP.Dinur
