import PCP.BGHSV05.FieldCSP.ConstraintTable
import PCP.BenSassonSudan.Recursive.Family
import PCP.BenSassonSudan.SharedSeedChildren

/-!
# The §6.1 vanishing-table verifier

This file instantiates the recursive Reed--Solomon PCPP verifier of Ben-Sasson and Sudan on the
full additive group of the field of a `UniAlgCSP` and composes it with the vanishing test on the
CSP's low-power root set.  The result is the verifier for the field-valued `B`-table of the
constraint polynomial: the evaluation carrier is the whole field, while `H` is used only as the
vanishing set.
-/

namespace PCP.BGHSV05
section

noncomputable section

namespace UniAlgCSP

variable {t d : ℕ} (P : UniAlgCSP t d)

/-- The vanishing-table PCPP verifier of §6.1: the recursive Reed--Solomon verifier
`rsVerifierFamily` on the full field `L = ⊤` (of size `2 ^ f`), composed by
`vanishingPCPPVerifier` with the test that the table vanishes on `vanishingCarrier`.  It tests
proximity to the vanishing Reed--Solomon code of degree `|H| + |L| / 8`, makes 66 queries, and
has soundness `δ ↦ min (rsFamilySoundness f (δ / 2)) (δ / 2)`. -/
noncomputable def field_vanishingVerifier_of_pos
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
    PCP.BenSassonSudan.PCPPVerifier
      (Index := PCP.BenSassonSudan.parentCoordinates L)
      (ProofIndex := PCP.BenSassonSudan.parentCoordinates L ⊕ F.ProofIndex)
      66 (PCP.BenSassonSudan.structuredRecursiveBitTape (PCP.BenSassonSudan.rsRandomnessBitsBound f) ×
        PCP.BenSassonSudan.parentCoordinates L)
      (PCP.BenSassonSudan.vanishingReedSolomonCode (PCP.BenSassonSudan.parentCoordinates L) H d₀)
      (fun δ => min (PCP.BenSassonSudan.rsFamilySoundness f (δ / 2)) (δ / 2)) := by
  classical
  letI : DecidableEq P.𝔽 := Classical.decEq P.𝔽
  let : CharP P.𝔽 2 := P.charP_field_of_pos ht
  dsimp
  let L : AddSubgroup P.𝔽 := ⊤
  letI : Fintype L := Fintype.ofFinite L
  let f := Module.finrank P.𝔹 P.𝔽
  let H := P.vanishingCarrier
  let d₀ := H.card + Fintype.card L / 8
  have hLcard : Fintype.card L = Fintype.card P.𝔽 := by
    let e : L ≃ P.𝔽 :=
      { toFun := fun x => x.1
        invFun := fun x => ⟨x, by simp [L]⟩
        left_inv := by
          intro x
          rfl
        right_inv := by
          intro x
          rfl }
    exact Fintype.card_congr e
  have hcard : Fintype.card L = 2 ^ f := by
    calc
      Fintype.card L = Fintype.card P.𝔽 := hLcard
      _ = Fintype.card P.𝔹 ^ Module.finrank P.𝔹 P.𝔽 :=
        P.card_field_eq_pow_finrank
      _ = 2 ^ Module.finrank P.𝔹 P.𝔽 := by
        rw [P.card_base_eq_two_of_pos ht]
  let F := PCP.BenSassonSudan.rsVerifierFamily f L hcard
  letI : Fintype F.ProofIndex := F.proofFintype
  letI : DecidableEq F.ProofIndex := F.proofDecidableEq
  have hS : (PCP.BenSassonSudan.parentCoordinates L).Nonempty := by
    refine ⟨PCP.BenSassonSudan.parentCoordinateEquiv L (0 : L), ?_⟩
    exact (PCP.BenSassonSudan.parentCoordinateEquiv L (0 : L)).property
  letI : Nonempty (PCP.BenSassonSudan.parentCoordinates L) :=
    ⟨PCP.BenSassonSudan.parentCoordinateEquiv L (0 : L)⟩
  have hLdiv : 0 < Fintype.card L / 8 := by
    have hend := P.fieldVerifier_degree_endpoints_of_pos cBits hcBits hslack ht
    have hfield : P.fieldCarrier.card = Fintype.card L := by
      rw [P.fieldCarrier_card]
      exact hLcard.symm
    have hbound : 2 ^ P.h + 1 ≤ Fintype.card L / 8 := by
      calc
        2 ^ P.h + 1 ≤ P.fieldCarrier.card / 8 := hend.1
        _ = Fintype.card L / 8 := by rw [hfield]
    exact lt_of_lt_of_le (by positivity) hbound
  have hHd : H.card < d₀ := by
    dsimp [d₀]
    omega
  have hV : PCP.BenSassonSudan.PCPPVerifier (Index := PCP.BenSassonSudan.parentCoordinates L)
      (ProofIndex := F.ProofIndex) 64
      (PCP.BenSassonSudan.structuredRecursiveBitTape (PCP.BenSassonSudan.rsRandomnessBitsBound f))
      (PCP.BenSassonSudan.reedSolomonCode (PCP.BenSassonSudan.parentCoordinates L)
        (Fintype.card L / 8))
      (PCP.BenSassonSudan.rsFamilySoundness f) := F.verifier
  have hV' : PCP.BenSassonSudan.PCPPVerifier (Index := PCP.BenSassonSudan.parentCoordinates L)
      (ProofIndex := F.ProofIndex) 64
      (PCP.BenSassonSudan.structuredRecursiveBitTape (PCP.BenSassonSudan.rsRandomnessBitsBound f))
      (PCP.BenSassonSudan.reedSolomonCode (PCP.BenSassonSudan.parentCoordinates L)
        (d₀ - H.card))
      (PCP.BenSassonSudan.rsFamilySoundness f) := by
    simpa [d₀, Nat.add_sub_cancel_left] using hV
  exact PCP.BenSassonSudan.vanishingPCPPVerifier (PCP.BenSassonSudan.parentCoordinates L) H d₀
    hHd hS hV'

/-- The honest constraint table `B = constraintPolynomial A` (for a satisfying `A` of the stated
degrees) lies in the vanishing Reed--Solomon code on the parent-coordinate carrier of the full
field `L = ⊤`, vanishing on `vanishingCarrier`.  The membership is already known on the field
carrier; this theorem transports it to the parent-coordinate carrier. -/
theorem honest_constraintTable_mem_parentVanishingCode_of_pos
    (cBits : ℕ) (hcBits : 0 < cBits)
    (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽)
    (ht : 0 < t) (A : Polynomial P.𝔽)
    (hAdeg : A.natDegree ≤ 2 ^ P.h)
    (hBdeg : (P.constraintPolynomial A).natDegree ≤
      2 ^ (P.h + cBits + 6))
    (hAsat : P.SatisfiesConstraint A)
    (L : AddSubgroup P.𝔽) [Fintype L] [DecidableEq P.𝔽]
    (hL : L = ⊤) :
    PCP.BenSassonSudan.evaluationTable (PCP.BenSassonSudan.parentCoordinates L)
        (P.constraintPolynomial A) ∈
      PCP.BenSassonSudan.vanishingReedSolomonCode (PCP.BenSassonSudan.parentCoordinates L)
        P.vanishingCarrier
        (P.vanishingCarrier.card + Fintype.card L / 8) := by
  classical
  let : CharP P.𝔽 2 := P.charP_field_of_pos ht
  have hcarrier : PCP.BenSassonSudan.parentCoordinates L = P.fieldCarrier := by
    subst L
    apply Finset.ext
    intro z
    change z ∈ ((PCP.BenSassonSudan.parentCoordinates (⊤ : AddSubgroup P.𝔽) :
      Finset P.𝔽) : Set P.𝔽) ↔ z ∈ (P.fieldCarrier : Set P.𝔽)
    rw [PCP.BenSassonSudan.parentCoordinates_coe]
    simp [fieldCarrier]
  have hcard : Fintype.card L = P.fieldCarrier.card := by
    calc
      Fintype.card L = (PCP.BenSassonSudan.parentCoordinates L).card :=
        (PCP.BenSassonSudan.parentCoordinates_card L).symm
      _ = P.fieldCarrier.card := congrArg Finset.card hcarrier
  have hhonest := P.honest_field_tables_mem_fixed_codes_of_pos
    cBits hcBits hslack ht A hAdeg hBdeg hAsat
  have hB := hhonest.2
  rw [hcarrier]
  rw [hcard]
  exact hB

/-- The vanishing-table verifier `field_vanishingVerifier_of_pos` exists (as a `Nonempty`
statement). -/
theorem exists_field_vanishingVerifier_of_pos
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
    Nonempty (PCP.BenSassonSudan.PCPPVerifier
      (Index := PCP.BenSassonSudan.parentCoordinates L)
      (ProofIndex := PCP.BenSassonSudan.parentCoordinates L ⊕ F.ProofIndex)
      66 (PCP.BenSassonSudan.structuredRecursiveBitTape (PCP.BenSassonSudan.rsRandomnessBitsBound f) ×
        PCP.BenSassonSudan.parentCoordinates L)
      (PCP.BenSassonSudan.vanishingReedSolomonCode (PCP.BenSassonSudan.parentCoordinates L) H d₀)
      (fun δ => min (PCP.BenSassonSudan.rsFamilySoundness f (δ / 2)) (δ / 2))) := by
  classical
  let : DecidableEq P.𝔽 := Classical.decEq P.𝔽
  let : CharP P.𝔽 2 := P.charP_field_of_pos ht
  dsimp
  exact ⟨P.field_vanishingVerifier_of_pos cBits hcBits hslack ht⟩

/-! ### The vanishing child on one shared seed

The product carrier `structuredRecursiveBitTape (rsRandomnessBitsBound f) ×
fieldCarrier` of `field_vanishingVerifier_of_pos` costs
`rsRandomnessBitsBound f + 1 + f ≈ 2 * f` random bits.  The soundness proof is
a two-way case split whose cases use one marginal each, so both sources may
be derived from a single canonical seed of
`max (rsRandomnessBitsBound f + 1) f ≈ f` bits. -/

/-- The exponent of the shared seed used by the vanishing child. -/
def vanishingSharedSeedExponent : ℕ :=
  max (PCP.BenSassonSudan.rsRandomnessBitsBound (Module.finrank P.𝔹 P.𝔽) + 1)
    (Module.finrank P.𝔹 P.𝔽)

/-- The shared seed of the vanishing child costs `f + O(log f)` bits. -/
theorem vanishingSharedSeedExponent_le :
    P.vanishingSharedSeedExponent ≤
      Module.finrank P.𝔹 P.𝔽 +
        12 * (Nat.log 2 (Module.finrank P.𝔹 P.𝔽 + 1) + 1) := by
  have h := PCP.BenSassonSudan.rsRandomnessBitsBound_le_add_six_log_of_le
    (Module.finrank P.𝔹 P.𝔽) (Module.finrank P.𝔹 P.𝔽) le_rfl
  simp only [vanishingSharedSeedExponent, max_le_iff]
  omega

/-- The Section 5 vanishing child on the canonical seed `Fin (2 ^ e)` with
`e = f + O(log f)`.  The soundness function is unchanged from
`exists_field_vanishingVerifier_fieldCarrier`; only the random carrier
shrinks. -/
theorem exists_field_vanishingVerifier_sharedSeed
    (cBits : ℕ) (hcBits : 0 < cBits)
    (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽)
    (ht : 0 < t) :
    letI : CharP P.𝔽 2 := P.charP_field_of_pos ht
    letI : DecidableEq P.𝔽 := Classical.decEq P.𝔽
    let f := Module.finrank P.𝔹 P.𝔽
    ∃ (PB : Type) (hPB : Fintype PB) (eB : ℕ),
      eB ≤ f + 12 * (Nat.log 2 (f + 1) + 1) ∧
      Nonempty (@PCP.BenSassonSudan.PCPPVerifier P.fieldCarrier PB P.𝔽
        inferInstance inferInstance hPB inferInstance inferInstance
        66 (Fin (2 ^ eB)) inferInstance
        (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
          (P.vanishingCarrier.card + P.fieldCarrier.card / 8))
        (fun z : ℝ => min (PCP.BenSassonSudan.rsFamilySoundness f (z / 2)) (z / 2))) := by
  classical
  let : CharP P.𝔽 2 := P.charP_field_of_pos ht
  let : DecidableEq P.𝔽 := Classical.decEq P.𝔽
  dsimp only
  let L : AddSubgroup P.𝔽 := ⊤
  let : Fintype L := Fintype.ofFinite L
  let f := Module.finrank P.𝔹 P.𝔽
  let H := P.vanishingCarrier
  have hLcard : Fintype.card L = Fintype.card P.𝔽 := by
    let e : L ≃ P.𝔽 :=
      { toFun := fun x => x.1
        invFun := fun x => ⟨x, by simp [L]⟩
        left_inv := by
          intro x
          rfl
        right_inv := by
          intro x
          rfl }
    exact Fintype.card_congr e
  have hcard : Fintype.card L = 2 ^ f := by
    calc
      Fintype.card L = Fintype.card P.𝔽 := hLcard
      _ = Fintype.card P.𝔹 ^ Module.finrank P.𝔹 P.𝔽 :=
        P.card_field_eq_pow_finrank
      _ = 2 ^ Module.finrank P.𝔹 P.𝔽 := by
        rw [P.card_base_eq_two_of_pos ht]
  let d₀ := H.card + Fintype.card L / 8
  let F := PCP.BenSassonSudan.rsVerifierFamily f L hcard
  let : Fintype F.ProofIndex := F.proofFintype
  let : DecidableEq F.ProofIndex := F.proofDecidableEq
  have hS : (PCP.BenSassonSudan.parentCoordinates L).Nonempty :=
    ⟨PCP.BenSassonSudan.parentCoordinateEquiv L (0 : L),
      (PCP.BenSassonSudan.parentCoordinateEquiv L (0 : L)).property⟩
  let : Nonempty (PCP.BenSassonSudan.parentCoordinates L) :=
    ⟨PCP.BenSassonSudan.parentCoordinateEquiv L (0 : L)⟩
  have hLdiv : 0 < Fintype.card L / 8 := by
    have hend := P.fieldVerifier_degree_endpoints_of_pos cBits hcBits hslack ht
    have hfield : P.fieldCarrier.card = Fintype.card L := by
      rw [P.fieldCarrier_card]
      exact hLcard.symm
    have hbound : 2 ^ P.h + 1 ≤ Fintype.card L / 8 := by
      calc
        2 ^ P.h + 1 ≤ P.fieldCarrier.card / 8 := hend.1
        _ = Fintype.card L / 8 := by rw [hfield]
    exact lt_of_lt_of_le (by positivity) hbound
  have hHd : H.card < d₀ := by
    dsimp [d₀]
    omega
  have hV' : PCP.BenSassonSudan.PCPPVerifier (Index := PCP.BenSassonSudan.parentCoordinates L)
      (ProofIndex := F.ProofIndex) 64
      (PCP.BenSassonSudan.structuredRecursiveBitTape (PCP.BenSassonSudan.rsRandomnessBitsBound f))
      (PCP.BenSassonSudan.reedSolomonCode (PCP.BenSassonSudan.parentCoordinates L) (d₀ - H.card))
      (PCP.BenSassonSudan.rsFamilySoundness f) := by
    have hV : PCP.BenSassonSudan.PCPPVerifier (Index := PCP.BenSassonSudan.parentCoordinates L)
        (ProofIndex := F.ProofIndex) 64
        (PCP.BenSassonSudan.structuredRecursiveBitTape (PCP.BenSassonSudan.rsRandomnessBitsBound f))
        (PCP.BenSassonSudan.reedSolomonCode (PCP.BenSassonSudan.parentCoordinates L)
          (Fintype.card L / 8))
        (PCP.BenSassonSudan.rsFamilySoundness f) := F.verifier
    simpa [d₀, Nat.add_sub_cancel_left] using hV
  set eB : ℕ := P.vanishingSharedSeedExponent with heB
  have : Nonempty (Fin (2 ^ eB)) := ⟨⟨0, Nat.two_pow_pos eB⟩⟩
  have hcardTape :
      Fintype.card (PCP.BenSassonSudan.structuredRecursiveBitTape
        (PCP.BenSassonSudan.rsRandomnessBitsBound f)) =
        2 ^ (PCP.BenSassonSudan.rsRandomnessBitsBound f + 1) :=
    PCP.BenSassonSudan.structuredRecursiveBitTape_card _
  have hcardPts :
      Fintype.card (PCP.BenSassonSudan.parentCoordinates L) = 2 ^ f := by
    rw [Fintype.card_coe, PCP.BenSassonSudan.parentCoordinates_card, hcard]
  obtain ⟨pR, hpR⟩ :=
    PCP.BGHSV05.exists_isBalanced_of_card_pow_two (m := eB) hcardTape
      (by rw [heB]; exact le_max_left _ _)
  obtain ⟨pS, hpS⟩ :=
    PCP.BGHSV05.exists_isBalanced_of_card_pow_two (m := eB) hcardPts
      (by rw [heB]; exact le_max_right _ _)
  have hVseed :
      @PCP.BenSassonSudan.PCPPVerifier
        (PCP.BenSassonSudan.parentCoordinates L)
        (PCP.BenSassonSudan.parentCoordinates L ⊕ F.ProofIndex)
        P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        66 (Fin (2 ^ eB)) inferInstance
        (PCP.BenSassonSudan.vanishingReedSolomonCode (PCP.BenSassonSudan.parentCoordinates L) H d₀)
        (fun δ : ℝ => min (PCP.BenSassonSudan.rsFamilySoundness f (δ / 2)) (δ / 2)) :=
    PCP.BenSassonSudan.vanishingSeedPCPPVerifier (PCP.BenSassonSudan.parentCoordinates L) H d₀ hHd hS
      pR pS hpR hpS hV'
  have hcarrier : PCP.BenSassonSudan.parentCoordinates L = P.fieldCarrier := by
    apply Finset.ext
    intro z
    change z ∈ ((PCP.BenSassonSudan.parentCoordinates L : Finset P.𝔽) : Set P.𝔽) ↔
      z ∈ (P.fieldCarrier : Set P.𝔽)
    rw [PCP.BenSassonSudan.parentCoordinates_coe]
    simp [L, fieldCarrier]
  have hd₀ : d₀ = P.vanishingCarrier.card + P.fieldCarrier.card / 8 := by
    have hfield : P.fieldCarrier.card = Fintype.card L := by
      rw [P.fieldCarrier_card]
      exact hLcard.symm
    rw [hfield]
  rw [hcarrier, hd₀] at hVseed
  exact ⟨P.fieldCarrier ⊕ F.ProofIndex, inferInstance, eB,
    by rw [heB]; exact P.vanishingSharedSeedExponent_le, ⟨hVseed⟩⟩

end UniAlgCSP

end
end
end PCP.BGHSV05
