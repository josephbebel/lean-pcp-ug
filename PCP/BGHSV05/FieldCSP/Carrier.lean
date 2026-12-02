import PCP.BGHSV05.FieldCSP.Vanishing

/-!
# Transport of the §6.1 vanishing verifier to the field carrier

The verifier for the vanishing Reed–Solomon code of the constraint table
(`field_vanishingVerifier_of_pos`) is constructed on the parent coordinates of the top additive
subgroup `⊤ ≤ 𝔽`. This file transports it along the equality of those coordinates with
`fieldCarrier`, so that it sits beside the assignment verifier on the same carrier.
-/

namespace PCP.BGHSV05
section

noncomputable section

namespace UniAlgCSP

variable {t d : ℕ} (P : UniAlgCSP t d)

/-- **The vanishing-table child on the field carrier.** With enough slack
(`h + cBits + 9 ≤ [𝔽 : 𝔹]`), there is a 66-query proximity verifier on `fieldCarrier` for the
vanishing Reed–Solomon code `vanishingReedSolomonCode fieldCarrier H d₀` with
`d₀ = |H| + |𝔽| / 8`, where `H = P.vanishingCarrier`, with soundness
`min (rsFamilySoundness f (δ / 2)) (δ / 2)` for `f = [𝔽 : 𝔹]`. -/
theorem exists_field_vanishingVerifier_fieldCarrier
    (cBits : ℕ) (hcBits : 0 < cBits)
    (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽)
    (ht : 0 < t) :
    letI : DecidableEq P.𝔽 := Classical.decEq P.𝔽
    letI : CharP P.𝔽 2 := P.charP_field_of_pos ht
    let L : AddSubgroup P.𝔽 := ⊤
    letI : Fintype L := Fintype.ofFinite L
    let f := Module.finrank P.𝔹 P.𝔽
    let H := P.vanishingCarrier
    let d₀ := H.card + Fintype.card L / 8
    have hcard : Fintype.card L = 2 ^ f := by
      classical
      let e : L ≃ P.𝔽 :=
        { toFun := fun x => x.1
          invFun := fun x => ⟨x, by simp [L]⟩
          left_inv := by
            intro x
            rfl
          right_inv := by
            intro x
            rfl }
      calc
        Fintype.card L = Fintype.card P.𝔽 := Fintype.card_congr e
        _ = Fintype.card P.𝔹 ^ Module.finrank P.𝔹 P.𝔽 :=
          P.card_field_eq_pow_finrank
        _ = 2 ^ Module.finrank P.𝔹 P.𝔽 := by
          rw [P.card_base_eq_two_of_pos ht]
    let F := PCP.BenSassonSudan.rsVerifierFamily f L hcard
    letI : Fintype F.ProofIndex := F.proofFintype
    letI : DecidableEq F.ProofIndex := F.proofDecidableEq
    Nonempty
      (@PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier
        (P.fieldCarrier ⊕ F.ProofIndex)
        P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        66
        (PCP.BenSassonSudan.structuredRecursiveBitTape (PCP.BenSassonSudan.rsRandomnessBitsBound f) ×
          P.fieldCarrier)
        inferInstance
        (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier H d₀)
        (fun δ : ℝ =>
          min (PCP.BenSassonSudan.rsFamilySoundness f (δ / 2)) (δ / 2))) := by
  classical
  let : DecidableEq P.𝔽 := Classical.decEq P.𝔽
  let : CharP P.𝔽 2 := P.charP_field_of_pos ht
  dsimp
  let L : AddSubgroup P.𝔽 := ⊤
  let : Fintype L := Fintype.ofFinite L
  let f := Module.finrank P.𝔹 P.𝔽
  let H := P.vanishingCarrier
  let d₀ := H.card + Fintype.card L / 8
  have hcard : Fintype.card L = 2 ^ f := by
    let e : L ≃ P.𝔽 :=
      { toFun := fun x => x.1
        invFun := fun x => ⟨x, by simp [L]⟩
        left_inv := by
          intro x
          rfl
        right_inv := by
          intro x
          rfl }
    calc
      Fintype.card L = Fintype.card P.𝔽 := Fintype.card_congr e
      _ = Fintype.card P.𝔹 ^ Module.finrank P.𝔹 P.𝔽 :=
        P.card_field_eq_pow_finrank
      _ = 2 ^ Module.finrank P.𝔹 P.𝔽 := by
        rw [P.card_base_eq_two_of_pos ht]
  let F := PCP.BenSassonSudan.rsVerifierFamily f L hcard
  let : Fintype F.ProofIndex := F.proofFintype
  let : DecidableEq F.ProofIndex := F.proofDecidableEq
  have hV :
      @PCP.BenSassonSudan.PCPPVerifier
        (PCP.BenSassonSudan.parentCoordinates L)
        (PCP.BenSassonSudan.parentCoordinates L ⊕ F.ProofIndex)
        P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        66
        (PCP.BenSassonSudan.structuredRecursiveBitTape (PCP.BenSassonSudan.rsRandomnessBitsBound f) ×
          PCP.BenSassonSudan.parentCoordinates L)
        inferInstance
        (PCP.BenSassonSudan.vanishingReedSolomonCode (PCP.BenSassonSudan.parentCoordinates L) H d₀)
        (fun δ : ℝ =>
          min (PCP.BenSassonSudan.rsFamilySoundness f (δ / 2)) (δ / 2)) := by
    simpa [L, f, H, d₀, F] using
      P.field_vanishingVerifier_of_pos cBits hcBits hslack ht
  have hcarrier : PCP.BenSassonSudan.parentCoordinates L = P.fieldCarrier := by
    apply Finset.ext
    intro z
    change z ∈ ((PCP.BenSassonSudan.parentCoordinates L : Finset P.𝔽) : Set P.𝔽) ↔
      z ∈ (P.fieldCarrier : Set P.𝔽)
    rw [PCP.BenSassonSudan.parentCoordinates_coe]
    simp [L, fieldCarrier]
  rw [hcarrier] at hV
  exact ⟨hV⟩

end UniAlgCSP

end
end
end PCP.BGHSV05
