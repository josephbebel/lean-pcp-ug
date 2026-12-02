import PCP.BGHSV05.FieldCSP.Assembly
import PCP.BGHSV05.CSP.InputGuards

/-!
# The §6.1 field verifier at a fixed positive input length

Part of the proof of Theorem 2.5 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short PCPs
Verifiable in Polylogarithmic Time*. `exists_fixedK_tagged_mixedPCPPVerifier` instantiates the
field-level Section 5 verifier assembly at the input-guarded algebraic CSP of a generalized
de Bruijn graph coloring, for a fixed input length `0 < K < 2 ^ t`. The two Reed–Solomon
sub-verifiers are the 65-query assignment verifier and the 66-query vanishing verifier on
`R.fieldCarrier`. The verifier is assembled for the CSP's acceptance predicate and then restated
for the coloring's acceptance predicate through the equivalence of the two.
-/

namespace PCP.BGHSV05
section

noncomputable section

namespace InputGuarded

open PCP.BenSassonSudan

/-- For a generalized de Bruijn graph coloring `P`, `0 < t` and `0 < K < 2 ^ t`, there is an
algebraic CSP `R : UniAlgCSP t 18` whose acceptance on inputs `y : Fin K → Bool` agrees with
`P.Accepts' t K`, together with a mixed PCPP verifier for `P.Accepts' t K` with proximity
parameter `δ`, `fieldCSPQueryCount 65 66 18` queries over the field `R.𝔽`, and soundness error
`1 - lower`, where `lower` is the minimum of the two Reed–Solomon soundness terms at `η`,
`(K / |fieldCarrier|) δ - η`, and `1 - (19 η + D / |𝔽|)`. The proof length and randomness space
are given explicitly in terms of the structured Reed–Solomon proof index. -/
theorem exists_fixedK_tagged_mixedPCPPVerifier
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
        Nonempty (PCP.BGHSV04.MixedPCPPVerifier Unit K
          (Fintype.card (FieldCSP.fieldProofSlot R.fieldCarrier
            (PCP.BenSassonSudan.structuredProofIndex R.H.toAddSubgroup L1 L00 extra RowIndex
              (fun _ : L00 => Empty) ⊕ Unit)
            (R.fieldCarrier ⊕ F.ProofIndex)))
          f
          (FieldCSP.fieldCSPQueryCount 65 66 18)
          (PCP.BenSassonSudan.structuredRecursiveRandom L1 L00
              (PCP.BenSassonSudan.structuredRecursiveBitTape
                (PCP.BenSassonSudan.rsRandomnessBitsBound (R.h + 3)) ×
                PCP.BenSassonSudan.structuredColumnCoordinates R.H.toAddSubgroup L1) ×
            (PCP.BenSassonSudan.structuredRecursiveBitTape (PCP.BenSassonSudan.rsRandomnessBitsBound f) ×
              R.fieldCarrier) × R.fieldCarrier × R.fieldCarrier)
          (fun _ y => P.Accepts' t K y) δ (1 - lower)) := by
  classical
  obtain ⟨R, hEquiv, hslopes, hslack, hdecode, hdegree⟩ :=
    exists_fixedK_inputGuardedUniAlgCSP P hK
  refine ⟨R, ?_, ?_⟩
  · intro y
    exact hEquiv y
  · let : CharP R.𝔽 2 := R.charP_field_of_pos ht
    let : DecidableEq R.𝔽 := Classical.decEq R.𝔽
    let : Fintype (↥R.H.toAddSubgroup) := Fintype.ofFinite _
    let : Nonempty R.fieldCarrier := ⟨⟨0, by simp [UniAlgCSP.fieldCarrier]⟩⟩
    let L : AddSubgroup R.𝔽 := ⊤
    let : Fintype L := Fintype.ofFinite L
    let f := Module.finrank R.𝔹 R.𝔽
    let H := R.vanishingCarrier
    let d₀ := H.card + Fintype.card L / 8
    have hLcard : Fintype.card L = 2 ^ f := by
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
    let cBits := Fintype.card (coloring P K).Color + 1
    have hslack' : R.h + cBits + 9 ≤ Module.finrank R.𝔹 R.𝔽 := by
      simpa [cBits] using hslack
    have hcard : Fintype.card R.𝔽 ≤ 2 ^ f := by
      rw [R.card_field_eq_pow_finrank, R.card_base_eq_two_of_pos ht]
    obtain ⟨L1, L00, u, v, extra, hsup, hinf, hcardNat, hL1card, hL00card,
        hdiv, hL00, hu, hv, hextra, hchildren⟩ :=
      R.exists_assignment_top_verifier cBits hslack' ht
    let : Fintype (↥L1) := Fintype.ofFinite _
    let : Fintype (↥L00) := Fintype.ofFinite _
    let : Fintype (↥(R.H.toAddSubgroup ⊔ L1)) := Fintype.ofFinite _
    rcases hchildren with ⟨RowIndex, rowFintype, rowDecidableEq, hchildren⟩
    let : ∀ β : L1, Fintype (RowIndex β) := rowFintype
    let : ∀ β : L1, DecidableEq (RowIndex β) := rowDecidableEq
    let : L00 → Fintype Empty := fun _ => inferInstance
    let : L00 → DecidableEq Empty := fun _ => inferInstance
    rcases hchildren with ⟨⟨VA⟩, hrowBound⟩
    obtain ⟨VB0⟩ :=
      R.exists_field_vanishingVerifier_fieldCarrier cBits (by dsimp [cBits]; omega)
        hslack' ht
    have hfieldcard : Fintype.card R.𝔽 = R.fieldCarrier.card :=
      R.fieldCarrier_card.symm
    have hVB :
        @PCP.BenSassonSudan.PCPPVerifier
          R.fieldCarrier (R.fieldCarrier ⊕ F.ProofIndex) R.𝔽
          inferInstance inferInstance inferInstance inferInstance inferInstance
          66
          (PCP.BenSassonSudan.structuredRecursiveBitTape (PCP.BenSassonSudan.rsRandomnessBitsBound f) ×
            R.fieldCarrier)
          inferInstance
          (PCP.BenSassonSudan.vanishingReedSolomonCode R.fieldCarrier H d₀)
          (fun z : ℝ => min (PCP.BenSassonSudan.rsFamilySoundness f (z / 2)) (z / 2)) := by
      simpa [L, f, H, d₀, F] using VB0
    have hVB' :
        @PCP.BenSassonSudan.PCPPVerifier
          R.fieldCarrier (R.fieldCarrier ⊕ F.ProofIndex) R.𝔽
          inferInstance inferInstance inferInstance inferInstance inferInstance
          66
          (PCP.BenSassonSudan.structuredRecursiveBitTape (PCP.BenSassonSudan.rsRandomnessBitsBound f) ×
            R.fieldCarrier)
          inferInstance
          (PCP.BenSassonSudan.vanishingReedSolomonCode R.fieldCarrier R.vanishingCarrier
            (R.vanishingCarrier.card + R.fieldCarrier.card / 8))
          (fun z : ℝ => min (PCP.BenSassonSudan.rsFamilySoundness f (z / 2)) (z / 2)) := by
      simpa [L, f, H, d₀, F, hfieldcard] using hVB
    let : Nonempty (PCP.BenSassonSudan.structuredColumnCoordinates R.H.toAddSubgroup L1) := by
      have hcardD :
          (PCP.BenSassonSudan.structuredColumnCoordinates R.H.toAddSubgroup L1).card =
            Fintype.card L1 :=
        PCP.BenSassonSudan.structuredColumnCoordinates_card_eq_card_L1
          R.H.toAddSubgroup L1 hinf
      have hpos : 0 < Fintype.card L1 := Fintype.card_pos_iff.mpr ⟨0⟩
      have hDpos : 0 < (PCP.BenSassonSudan.structuredColumnCoordinates
          R.H.toAddSubgroup L1).card := by simpa [hcardD] using hpos
      rcases Finset.card_pos.mp hDpos with ⟨z, hz⟩
      exact ⟨⟨z, hz⟩⟩
    let lower : ℝ := min
        ((fun z : ℝ => z / (704 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (R.h + 3))) η)
        (min ((fun z : ℝ => min (PCP.BenSassonSudan.rsFamilySoundness f (z / 2)) (z / 2)) η)
          (min (((K : ℝ) / (Fintype.card R.fieldCarrier : ℝ)) * δ - η)
            (1 - (((18 + 1 : ℕ) : ℝ) * η +
              ((R.vanishingCarrier.card + R.fieldCarrier.card / 8 : ℕ) : ℝ) /
                (Fintype.card R.𝔽 : ℝ)))))
    have hV := FieldCSP.mixedPCPPVerifier_of_children
      (X := Unit) (qA := 65) (qB := 66) (cBits := cBits)
      (answerBits := f) R (by dsimp [cBits]; omega) hslack' ht hK.le hKpos hcard VA hVB'
      δ η hdecode hslopes hdegree
    obtain ⟨V, -⟩ := hV
    refine ⟨L1, L00, extra, RowIndex, rowFintype, rowDecidableEq, ?_⟩
    let Vsource : PCP.BGHSV04.MixedPCPPVerifier Unit K
        (Fintype.card (FieldCSP.fieldProofSlot R.fieldCarrier
          (PCP.BenSassonSudan.structuredProofIndex R.H.toAddSubgroup L1 L00 extra RowIndex
            (fun _ : L00 => Empty) ⊕ Unit)
          (R.fieldCarrier ⊕ F.ProofIndex)))
        f (FieldCSP.fieldCSPQueryCount 65 66 18)
        (PCP.BenSassonSudan.structuredRecursiveRandom L1 L00
            (PCP.BenSassonSudan.structuredRecursiveBitTape
              (PCP.BenSassonSudan.rsRandomnessBitsBound (R.h + 3)) ×
              PCP.BenSassonSudan.structuredColumnCoordinates R.H.toAddSubgroup L1) ×
          (PCP.BenSassonSudan.structuredRecursiveBitTape (PCP.BenSassonSudan.rsRandomnessBitsBound f) ×
            R.fieldCarrier) × R.fieldCarrier × R.fieldCarrier)
        (fun _ y => P.Accepts' t K y) δ (1 - lower) :=
      { toQueryVerifier := V.toQueryVerifier
        completeness := by
          intro x y hy
          obtain ⟨π, hπ⟩ := V.completeness x y ((hEquiv y).mp hy)
          exact ⟨π, hπ⟩
        soundness := by
          intro x y hfar π
          have hbound := V.soundness x y (by
            intro y' hy'
            exact hfar y' ((hEquiv y').mpr hy')) π
          simpa [lower] using hbound
          }
    simpa [Vsource, lower] using (show Nonempty _ from ⟨Vsource⟩)

end InputGuarded

end
end
end PCP.BGHSV05
