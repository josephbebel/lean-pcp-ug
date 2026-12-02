import PCP.BGHSV05.Spec.BinaryECC
import PCP.BGHSV05.Theorem25.PositiveInputField

/-!
# The binary verifier at a fixed positive input length

Part of the proof of Theorem 2.5 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short PCPs
Verifiable in Polylogarithmic Time*. `exists_fixedK_tagged_binaryPCPPVerifier` applies the binary
transformation `binaryPCPPVerifier_of_mixed` to the mixed field verifier
`exists_fixedK_tagged_mixedPCPPVerifier` of `PCP.BGHSV05.Theorem25.PositiveInputField`, for the
input-guarded algebraic CSP of a generalized de Bruijn graph coloring at a fixed input length
`0 < K < 2 ^ t`. The proof-index and random-string types of the field construction appear
explicitly in the statement.
-/

namespace PCP.BGHSV05
section

noncomputable section

namespace InputGuarded

open PCP.BenSassonSudan

/-- For a generalized de Bruijn graph coloring `P` and `0 < K < 2 ^ t`, there is a univariate
algebraic CSP `R` with `18` neighbourhood queries whose acceptance on inputs of length `K` agrees
with that of `P`, together with a binary PCPP verifier for `P`'s acceptance predicate with
proximity parameter `δ`, soundness error `1 - lower` (the Section 5 aggregate at slack `η`), and
`binaryQueryCount f (fieldCSPQueryCount 65 66 18)` queries, on the explicit proof-index and
random-string types of the field construction. -/
theorem exists_fixedK_tagged_binaryPCPPVerifier
    (P : GeneralizedDeBruijnGraphColoring) {t K : ℕ}
    (ht : 0 < t) (hK : K < 2 ^ t) (hKpos : 0 < K)
    (δ η : ℝ) :
    ∃ R : UniAlgCSP t 18,
      (∀ y : Fin K → Bool, P.Accepts' t K y ↔ R.Accepts' K hK.le y) ∧
      letI : CharP R.𝔽 2 := R.charP_field_of_pos ht
      letI : DecidableEq R.𝔽 := Classical.decEq R.𝔽
      letI : Fintype (↥R.H.toAddSubgroup) := Fintype.ofFinite _
      let L : AddSubgroup R.𝔽 := ⊤
      letI : Fintype L := Fintype.ofFinite L
      let f := Module.finrank R.𝔹 R.𝔽
      have hLcard : Fintype.card L = 2 ^ f := by
        classical
        let e : L ≃ R.𝔽 :=
          { toFun := fun x => x.1
            invFun := fun x => ⟨x, by simp [L]⟩
            left_inv := by
              intro x
              rfl
            right_inv := by
              intro x
              rfl }
        calc
          Fintype.card L = Fintype.card R.𝔽 := Fintype.card_congr e
          _ = Fintype.card R.𝔹 ^ Module.finrank R.𝔹 R.𝔽 := R.card_field_eq_pow_finrank
          _ = 2 ^ Module.finrank R.𝔹 R.𝔽 := by rw [R.card_base_eq_two_of_pos ht]
      let F := PCP.BenSassonSudan.rsVerifierFamily f L hLcard
      letI : Fintype F.ProofIndex := F.proofFintype
      letI : DecidableEq F.ProofIndex := F.proofDecidableEq
      ∃ (L1 L00 : AddSubgroup R.𝔽) (extra : R.𝔽)
        (RowIndex : L1 → Type)
        (rowFintype : ∀ β : L1, Fintype (RowIndex β))
        (rowDecidableEq : ∀ β : L1, DecidableEq (RowIndex β)),
        letI : Fintype (↥L1) := Fintype.ofFinite _
        letI : Fintype (↥L00) := Fintype.ofFinite _
        letI : Fintype (↥(R.H.toAddSubgroup ⊔ L1)) := Fintype.ofFinite _
        letI : ∀ β : L1, Fintype (RowIndex β) := rowFintype
        letI : ∀ β : L1, DecidableEq (RowIndex β) := rowDecidableEq
        letI : L00 → Fintype Empty := fun _ => inferInstance
        letI : L00 → DecidableEq Empty := fun _ => inferInstance
        let D : ℕ := R.vanishingCarrier.card + R.fieldCarrier.card / 8
        let sA : ℝ → ℝ := fun z =>
          z / (704 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (R.h + 3))
        let sB : ℝ → ℝ := fun z =>
          min (PCP.BenSassonSudan.rsFamilySoundness f (z / 2)) (z / 2)
        let lower : ℝ := min (sA η) (min (sB η)
          (min (((K : ℝ) / (Fintype.card R.fieldCarrier : ℝ)) * δ - η)
            (1 - (((18 + 1 : ℕ) : ℝ) * η +
              (D : ℝ) / (Fintype.card R.𝔽 : ℝ)))))
        Nonempty (PCP.BGHSV04.PCPPVerifier Unit K
          (PCP.BGHSV04.binaryProofLength f
            (Fintype.card (FieldCSP.fieldProofSlot R.fieldCarrier
              (PCP.BenSassonSudan.structuredProofIndex R.H.toAddSubgroup L1 L00 extra RowIndex
                (fun _ : L00 => Empty) ⊕ Unit)
              (R.fieldCarrier ⊕ F.ProofIndex))))
          1
          (PCP.BGHSV04.binaryQueryCount f (FieldCSP.fieldCSPQueryCount 65 66 18))
          (PCP.BenSassonSudan.structuredRecursiveRandom L1 L00
              (PCP.BenSassonSudan.structuredRecursiveBitTape
                (PCP.BenSassonSudan.rsRandomnessBitsBound (R.h + 3)) ×
                PCP.BenSassonSudan.structuredColumnCoordinates R.H.toAddSubgroup L1) ×
            (PCP.BenSassonSudan.structuredRecursiveBitTape (PCP.BenSassonSudan.rsRandomnessBitsBound f) ×
              R.fieldCarrier) × R.fieldCarrier × R.fieldCarrier)
          (fun _ y => P.Accepts' t K (fun i => finTwoToBool (y i))) δ (1 - lower)) := by
  obtain ⟨R, hEquiv, hmixed⟩ :=
    exists_fixedK_tagged_mixedPCPPVerifier P ht hK hKpos δ η
  refine ⟨R, hEquiv, ?_⟩
  let : CharP R.𝔽 2 := R.charP_field_of_pos ht
  let : DecidableEq R.𝔽 := Classical.decEq R.𝔽
  let : Fintype (↥R.H.toAddSubgroup) := Fintype.ofFinite _
  let L : AddSubgroup R.𝔽 := ⊤
  let : Fintype L := Fintype.ofFinite L
  let f := Module.finrank R.𝔹 R.𝔽
  have hLcard : Fintype.card L = 2 ^ f := by
    classical
    let e : L ≃ R.𝔽 :=
      { toFun := fun x => x.1
        invFun := fun x => ⟨x, by simp [L]⟩
        left_inv := by
          intro x
          rfl
        right_inv := by
          intro x
          rfl }
    calc
      Fintype.card L = Fintype.card R.𝔽 := Fintype.card_congr e
      _ = Fintype.card R.𝔹 ^ Module.finrank R.𝔹 R.𝔽 := R.card_field_eq_pow_finrank
      _ = 2 ^ Module.finrank R.𝔹 R.𝔽 := by rw [R.card_base_eq_two_of_pos ht]
  let F := PCP.BenSassonSudan.rsVerifierFamily f L hLcard
  let : Fintype F.ProofIndex := F.proofFintype
  let : DecidableEq F.ProofIndex := F.proofDecidableEq
  dsimp at hmixed ⊢
  rcases hmixed with ⟨L1, L00, extra, RowIndex, rowFintype, rowDecidableEq, hmixed⟩
  let : Fintype (↥L1) := Fintype.ofFinite _
  let : Fintype (↥L00) := Fintype.ofFinite _
  let : Fintype (↥(R.H.toAddSubgroup ⊔ L1)) := Fintype.ofFinite _
  let : ∀ β : L1, Fintype (RowIndex β) := rowFintype
  let : ∀ β : L1, DecidableEq (RowIndex β) := rowDecidableEq
  let : ∀ α : L00, Fintype Empty := fun _ => inferInstance
  let : ∀ α : L00, DecidableEq Empty := fun _ => inferInstance
  refine ⟨L1, L00, extra, RowIndex, rowFintype, rowDecidableEq, ?_⟩
  rcases hmixed with ⟨V⟩
  have hV := binaryPCPPVerifier_of_mixed V (Module.finrank_pos)
  have hdecode : ∀ b : Fin 2, finTwoToBool b = PCP.BGHSV04.eccFinTwoToBool b := by
    intro b
    fin_cases b <;> rfl
  refine ⟨?_⟩
  simpa only [hdecode] using hV

end InputGuarded

end
end
end PCP.BGHSV05
