import PCP.BGHSV05.FieldCSP.AssignmentGeometry
import PCP.BenSassonSudan.Recursive.ConstantVerifier
import PCP.BenSassonSudan.Parameterized.TopCoefficient
import PCP.BenSassonSudan.Recursive.Family
import PCP.BenSassonSudan.SharedSeedChildren

/-!
# The §6.1 degree-preserving assignment verifier

This file instantiates the degree-parameterized recursive Reed–Solomon proximity verifier of
`PCP.BenSassonSudan` at the assignment carrier of the §6.1 field verifier. The row children recurse
on the eightfold row spaces, the column children use the constant-code tester at degree `1`, and
the top coefficient extends the intermediate degree `card L0` code by one. The main result,
`exists_assignment_top_verifier_sharedSeed`, gives the assignment child on a random seed of
`f + O(log f)` bits, where `f = [𝔽 : 𝔹]`.
-/

namespace PCP.BGHSV05
section

noncomputable section

namespace UniAlgCSP

variable {t d : ℕ} (P : UniAlgCSP t d)

/-- **The degree-preserving assignment step.** For subgroups `L0 ≤ L00` and `L1` with `L0 ⊓ L1 = ⊥`,
`L00 = L0 + ⟨u⟩ + ⟨v⟩`, `|L0| = 2 ^ h`, `|L1| ≥ 8` and `extra ∉ L00`, there is a 65-query proximity
verifier for the Reed–Solomon code `reedSolomonCode _ (2 ^ h + 1)` on the parent coordinates of
`L0 ⊔ L1`, with soundness `δ / (704 · 704 ^ depth)`, whose row proofs have size at most
`rsProofSizeBound (h + 3)`. -/
theorem exists_assignment_top_verifier_of_geometry
    (h : ℕ) (L0 L1 L00 : AddSubgroup P.𝔽) (extra u v : P.𝔽)
    [Fintype L0] [Fintype L1] [Fintype L00]
    (hL0 : L0 ≤ L00)
    (hdisj : L0 ⊓ L1 = ⊥)
    (hL00 : L00 = L0 ⊔ AddSubgroup.closure ({u} : Set P.𝔽) ⊔
      AddSubgroup.closure ({v} : Set P.𝔽))
    (hu : u ∉ L0)
    (hv : v ∉ L0 ⊔ AddSubgroup.closure ({u} : Set P.𝔽))
    (hextra : extra ∉ L00)
    (hcard0 : Fintype.card L0 = 2 ^ h)
    (hcol8 : 8 ≤ Fintype.card L1)
    (ht : 0 < t) :
    letI : CharP P.𝔽 2 := P.charP_field_of_pos ht
    letI : DecidableEq P.𝔽 := Classical.decEq P.𝔽
    letI : Fintype (↥(L0 ⊔ L1)) := Fintype.ofFinite (↥(L0 ⊔ L1))
    ∃ (RowIndex : L1 → Type)
      (rowFintype : ∀ β : L1, Fintype (RowIndex β))
      (rowDecidableEq : ∀ β : L1, DecidableEq (RowIndex β)),
      letI : ∀ β : L1, Fintype (RowIndex β) := rowFintype
      letI : ∀ β : L1, DecidableEq (RowIndex β) := rowDecidableEq
      letI : L00 → Fintype Empty := fun _ => inferInstance
      letI : L00 → DecidableEq Empty := fun _ => inferInstance
      (Nonempty
        (@PCP.BenSassonSudan.PCPPVerifier
          (PCP.BenSassonSudan.parentCoordinates (L0 ⊔ L1))
          (PCP.BenSassonSudan.structuredProofIndex L0 L1 L00 extra RowIndex
            (fun _ : L00 => Empty) ⊕ Unit)
          P.𝔽
          inferInstance inferInstance inferInstance inferInstance inferInstance
          65
          (PCP.BenSassonSudan.structuredRecursiveRandom L1 L00
            (PCP.BenSassonSudan.structuredRecursiveBitTape
              (PCP.BenSassonSudan.rsRandomnessBitsBound (h + 3)) ×
              PCP.BenSassonSudan.structuredColumnCoordinates L0 L1))
          inferInstance
          (PCP.BenSassonSudan.reedSolomonCode
            (PCP.BenSassonSudan.parentCoordinates (L0 ⊔ L1)) (2 ^ h + 1))
          (fun δ : ℝ =>
            δ / (704 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (h + 3)))) ∧
      ∀ β : L1,
        Fintype.card (RowIndex β) ≤ PCP.BenSassonSudan.rsProofSizeBound (h + 3)) := by
  let : CharP P.𝔽 2 := P.charP_field_of_pos ht
  let : DecidableEq P.𝔽 := Classical.decEq P.𝔽
  let : Fintype (↥(L0 ⊔ L1)) := Fintype.ofFinite (↥(L0 ⊔ L1))
  have hrowCard : ∀ β : L1,
      Fintype.card (PCP.BenSassonSudan.structuredRowSpace L00 extra β) = 2 ^ (h + 3) := by
    intro β
    calc
      Fintype.card (PCP.BenSassonSudan.structuredRowSpace L00 extra β) =
          8 * Fintype.card L0 :=
        PCP.BenSassonSudan.structuredRowSpace_card_eq_eight_mul_card_L0
          L0 L1 L00 extra β u v hL00 hu hv hextra
      _ = 2 ^ (h + 3) := by
        rw [hcard0]
        ring
  let : ∀ β : L1, Fintype (PCP.BenSassonSudan.structuredRowSpace L00 extra β) :=
    fun β => Fintype.ofFinite _
  let rowFamily : ∀ β : L1,
      PCP.BenSassonSudan.RSVerifierFamily (h + 3)
        (PCP.BenSassonSudan.structuredRowSpace L00 extra β) := fun β =>
    PCP.BenSassonSudan.rsVerifierFamily (h + 3)
      (PCP.BenSassonSudan.structuredRowSpace L00 extra β) (hrowCard β)
  let RowIndex : L1 → Type := fun β => (rowFamily β).ProofIndex
  let rowFintype : ∀ β : L1, Fintype (RowIndex β) := fun β =>
    (rowFamily β).proofFintype
  let rowDecidableEq : ∀ β : L1, DecidableEq (RowIndex β) := fun β =>
    (rowFamily β).proofDecidableEq
  let : ∀ β : L1, Fintype (RowIndex β) := rowFintype
  let : ∀ β : L1, DecidableEq (RowIndex β) := rowDecidableEq
  let ColumnIndex : L00 → Type _ := fun _ => Empty
  let : ∀ α : L00, Fintype (ColumnIndex α) := fun _ => inferInstance
  let : ∀ α : L00, DecidableEq (ColumnIndex α) := fun _ => inferInstance
  have hL0' : L0 ≤ L00 := hL0
  let D := PCP.BenSassonSudan.structuredColumnCoordinates L0 L1
  have hDcard : D.card = Fintype.card L1 := by
    dsimp [D]
    exact PCP.BenSassonSudan.structuredColumnCoordinates_card_eq_card_L1 L0 L1 hdisj
  have hDpos : 0 < D.card := by
    rw [hDcard]
    exact Fintype.card_pos_iff.mpr ⟨0⟩
  have hDne : D.Nonempty := Finset.card_pos.mp hDpos
  rcases hDne with ⟨s0, hs0⟩
  let s0' : D := ⟨s0, hs0⟩
  let : Nonempty D := ⟨s0'⟩
  let rowTape :=
    PCP.BenSassonSudan.structuredRecursiveBitTape (PCP.BenSassonSudan.rsRandomnessBitsBound (h + 3))
  let κ : ℝ := (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (h + 3)
  have hκ : 0 < κ := by positivity
  have hκone : 1 ≤ κ := by
    dsimp [κ]
    exact one_le_pow₀ (by norm_num)
  have hrow : ∀ β : L1,
      @PCP.BenSassonSudan.PCPPVerifier (PCP.BenSassonSudan.structuredRowCoordinates L0 L1 L00 extra β)
        (RowIndex β) P.𝔽
        inferInstance inferInstance (rowFintype β) inferInstance inferInstance
        64 (rowTape × D) inferInstance
        (PCP.BenSassonSudan.reedSolomonCode
          (PCP.BenSassonSudan.structuredRowCoordinates L0 L1 L00 extra β)
          ((PCP.BenSassonSudan.structuredRowCoordinates L0 L1 L00 extra β).card / 8))
        (fun z : ℝ => z / κ) := by
    intro β
    have Vchild := (rowFamily β).verifier
    have Vnormalized := PCP.BenSassonSudan.pcppVerifier_weakenSoundness Vchild (by
      intro δ x hδ
      simpa [κ] using
        PCP.BenSassonSudan.rsFamilySoundness_le_pow_normalization
          (h + 3) (PCP.BenSassonSudan.rsRecursionDepth (h + 3)) le_rfl δ)
    rw [← PCP.BenSassonSudan.structuredRowCoordinates_eq_parentCoordinates
      L0 L1 L00 extra β] at Vnormalized
    have hrowCoordCard :
        (PCP.BenSassonSudan.structuredRowCoordinates L0 L1 L00 extra β).card =
          Fintype.card (PCP.BenSassonSudan.structuredRowSpace L00 extra β) := by
      rw [PCP.BenSassonSudan.structuredRowCoordinates_card_eq_eight_mul_card_L0
        L0 L1 L00 extra β u v hL00 hu hv hextra,
        PCP.BenSassonSudan.structuredRowSpace_card_eq_eight_mul_card_L0
          L0 L1 L00 extra β u v hL00 hu hv hextra]
    rw [hrowCoordCard]
    exact PCP.BenSassonSudan.randomProductPCPPVerifier Vnormalized
  let columnBase := PCP.BenSassonSudan.constantReedSolomonVerifier D s0'
  let columnPadded :
      @PCP.BenSassonSudan.PCPPVerifier D Empty P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        64 D inferInstance (PCP.BenSassonSudan.reedSolomonCode D 1)
        (fun z : ℝ => z) :=
    PCP.BenSassonSudan.pcppVerifier_queryPad (q := 2) (Q := 64)
      (by norm_num) (by norm_num) columnBase
  let columnClipped :
      @PCP.BenSassonSudan.PCPPVerifier D Empty P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        64 D inferInstance (PCP.BenSassonSudan.reedSolomonCode D 1)
        (fun z : ℝ => if 0 < z then z else 0) :=
    PCP.BenSassonSudan.pcppVerifier_clipSoundness columnPadded
      (by
        intro δ hδ
        rw [ite_eq_left hδ])
      (by
        intro δ hδ
        rw [ite_eq_right hδ])
  let columnNormalized :
      @PCP.BenSassonSudan.PCPPVerifier D Empty P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        64 (rowTape × D) inferInstance (PCP.BenSassonSudan.reedSolomonCode D 1)
        (fun z : ℝ => z / κ) :=
    PCP.BenSassonSudan.randomProductPCPPVerifierRight
      (PCP.BenSassonSudan.pcppVerifier_weakenSoundness columnClipped (by
        intro δ x hδ
        by_cases hδpos : 0 < δ
        · rw [ite_eq_left hδpos]
          exact div_le_self (le_of_lt hδpos) hκone
        · rw [ite_eq_right hδpos]
          exact div_nonpos_of_nonpos_of_nonneg
            (le_of_not_gt hδpos) (le_of_lt hκ)))
  have hcolumn : ∀ α : L00,
      @PCP.BenSassonSudan.PCPPVerifier D (ColumnIndex α) P.𝔽
        inferInstance inferInstance (inferInstance : Fintype (ColumnIndex α))
        inferInstance inferInstance
        64 (rowTape × D) inferInstance
        (PCP.BenSassonSudan.reedSolomonCode D 1)
        (fun z : ℝ => z / κ) := by
    intro α
    simpa [ColumnIndex] using columnNormalized
  let children : PCP.BenSassonSudan.StructuredChildVerifiersAtDegree
      L0 L1 L00 extra RowIndex ColumnIndex 64 (rowTape × D) 1
      (fun z : ℝ => z / κ) inferInstance inferInstance :=
    { row := hrow
      column := hcolumn }
  have hdmax : 1 ≤ D.card / 8 := by
    rw [hDcard]
    omega
  let Vtop := PCP.BenSassonSudan.structuredRecursivePCPPVerifier_at_degree_succ
    L0 L1 L00 extra hL0' hdisj u v hL00 hu hv hextra
    RowIndex ColumnIndex 64 (rowTape × D) κ hκ
    1 (by norm_num) hdmax children
  have hVtop :
      @PCP.BenSassonSudan.PCPPVerifier
        (PCP.BenSassonSudan.parentCoordinates (L0 ⊔ L1))
        (PCP.BenSassonSudan.structuredProofIndex L0 L1 L00 extra RowIndex ColumnIndex ⊕ Unit)
        P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        65 (PCP.BenSassonSudan.structuredRecursiveRandom L1 L00 (rowTape × D)) inferInstance
        (PCP.BenSassonSudan.reedSolomonCode (PCP.BenSassonSudan.parentCoordinates (L0 ⊔ L1))
          (2 ^ h + 1))
        (fun z : ℝ => z / (704 * κ)) := by
    simpa [Vtop, hcard0] using Vtop
  have hrowBound : ∀ β : L1,
      Fintype.card (RowIndex β) ≤ PCP.BenSassonSudan.rsProofSizeBound (h + 3) := by
    intro β
    simpa [RowIndex, rowFamily] using (rowFamily β).proofIndexCard
  refine ⟨RowIndex, rowFintype, rowDecidableEq, ?_, hrowBound⟩
  exact ⟨hVtop⟩

/-! ### The assignment step on a branch-local bit tape

`exists_assignment_top_verifier_of_geometry` pads both branches of the one-step
recursion to the common child carrier `rowTape × D`, so its randomness is
`1 + (n1 + n00) + 2 * (rowTapeBits + colBits)`.  The paper's schedule samples,
after the branch coin, only the selected branch's index and the selected
child's own randomness, which costs `1 + max (n1 + rowTapeBits) (n00 + colBits)`
bits.  The version below realises that schedule; its soundness is unchanged. -/

set_option maxHeartbeats 1000000 in
/-- The degree-preserving assignment step of §6.1 on a branch-local bit tape of
`1 + max (n1 + (rsRandomnessBitsBound (h+3) + 1)) (n00 + n1)` bits. -/
theorem exists_assignment_top_verifier_of_geometry_branchTape
    (h : ℕ) (L0 L1 L00 : AddSubgroup P.𝔽) (extra u v : P.𝔽)
    [Fintype L0] [Fintype L1] [Fintype L00]
    (hL0 : L0 ≤ L00)
    (hdisj : L0 ⊓ L1 = ⊥)
    (hL00 : L00 = L0 ⊔ AddSubgroup.closure ({u} : Set P.𝔽) ⊔
      AddSubgroup.closure ({v} : Set P.𝔽))
    (hu : u ∉ L0)
    (hv : v ∉ L0 ⊔ AddSubgroup.closure ({u} : Set P.𝔽))
    (hextra : extra ∉ L00)
    (hcard0 : Fintype.card L0 = 2 ^ h)
    (hcol8 : 8 ≤ Fintype.card L1)
    (n1 n00 : ℕ)
    (hcard1 : Fintype.card L1 = 2 ^ n1)
    (hcard00 : Fintype.card L00 = 2 ^ n00)
    (ht : 0 < t) :
    letI : CharP P.𝔽 2 := P.charP_field_of_pos ht
    letI : DecidableEq P.𝔽 := Classical.decEq P.𝔽
    letI : Fintype (↥(L0 ⊔ L1)) := Fintype.ofFinite (↥(L0 ⊔ L1))
    ∃ (RowIndex : L1 → Type)
      (rowFintype : ∀ β : L1, Fintype (RowIndex β))
      (rowDecidableEq : ∀ β : L1, DecidableEq (RowIndex β)),
      letI : ∀ β : L1, Fintype (RowIndex β) := rowFintype
      letI : ∀ β : L1, DecidableEq (RowIndex β) := rowDecidableEq
      letI : L00 → Fintype Empty := fun _ => inferInstance
      letI : L00 → DecidableEq Empty := fun _ => inferInstance
      (Nonempty
        (@PCP.BenSassonSudan.PCPPVerifier
          (PCP.BenSassonSudan.parentCoordinates (L0 ⊔ L1))
          (PCP.BenSassonSudan.structuredProofIndex L0 L1 L00 extra RowIndex
            (fun _ : L00 => Empty) ⊕ Unit)
          P.𝔽
          inferInstance inferInstance inferInstance inferInstance inferInstance
          65
          (PCP.BenSassonSudan.structuredRecursiveBitTape
            (max (n1 + (PCP.BenSassonSudan.rsRandomnessBitsBound (h + 3) + 1)) (n00 + n1)))
          inferInstance
          (PCP.BenSassonSudan.reedSolomonCode
            (PCP.BenSassonSudan.parentCoordinates (L0 ⊔ L1)) (2 ^ h + 1))
          (fun δ : ℝ =>
            δ / (704 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (h + 3)))) ∧
      ∀ β : L1,
        Fintype.card (RowIndex β) ≤ PCP.BenSassonSudan.rsProofSizeBound (h + 3)) := by
  classical
  let : CharP P.𝔽 2 := P.charP_field_of_pos ht
  let : DecidableEq P.𝔽 := Classical.decEq P.𝔽
  let : Fintype (↥(L0 ⊔ L1)) := Fintype.ofFinite (↥(L0 ⊔ L1))
  have hrowCard : ∀ β : L1,
      Fintype.card (PCP.BenSassonSudan.structuredRowSpace L00 extra β) = 2 ^ (h + 3) := by
    intro β
    calc
      Fintype.card (PCP.BenSassonSudan.structuredRowSpace L00 extra β) =
          8 * Fintype.card L0 :=
        PCP.BenSassonSudan.structuredRowSpace_card_eq_eight_mul_card_L0
          L0 L1 L00 extra β u v hL00 hu hv hextra
      _ = 2 ^ (h + 3) := by
        rw [hcard0]
        ring
  let : ∀ β : L1, Fintype (PCP.BenSassonSudan.structuredRowSpace L00 extra β) :=
    fun β => Fintype.ofFinite _
  let rowFamily : ∀ β : L1,
      PCP.BenSassonSudan.RSVerifierFamily (h + 3)
        (PCP.BenSassonSudan.structuredRowSpace L00 extra β) := fun β =>
    PCP.BenSassonSudan.rsVerifierFamily (h + 3)
      (PCP.BenSassonSudan.structuredRowSpace L00 extra β) (hrowCard β)
  let RowIndex : L1 → Type := fun β => (rowFamily β).ProofIndex
  let rowFintype : ∀ β : L1, Fintype (RowIndex β) := fun β =>
    (rowFamily β).proofFintype
  let rowDecidableEq : ∀ β : L1, DecidableEq (RowIndex β) := fun β =>
    (rowFamily β).proofDecidableEq
  let : ∀ β : L1, Fintype (RowIndex β) := rowFintype
  let : ∀ β : L1, DecidableEq (RowIndex β) := rowDecidableEq
  let ColumnIndex : L00 → Type _ := fun _ => Empty
  let : ∀ α : L00, Fintype (ColumnIndex α) := fun _ => inferInstance
  let : ∀ α : L00, DecidableEq (ColumnIndex α) := fun _ => inferInstance
  let D := PCP.BenSassonSudan.structuredColumnCoordinates L0 L1
  have hDcard : D.card = Fintype.card L1 := by
    dsimp [D]
    exact PCP.BenSassonSudan.structuredColumnCoordinates_card_eq_card_L1 L0 L1 hdisj
  have hDpos : 0 < D.card := by
    rw [hDcard]
    exact Fintype.card_pos_iff.mpr ⟨0⟩
  have hDne : D.Nonempty := Finset.card_pos.mp hDpos
  rcases hDne with ⟨s0, hs0⟩
  let s0' : D := ⟨s0, hs0⟩
  let : Nonempty D := ⟨s0'⟩
  let rowTape :=
    PCP.BenSassonSudan.structuredRecursiveBitTape (PCP.BenSassonSudan.rsRandomnessBitsBound (h + 3))
  let : Nonempty rowTape := ⟨(false, fun _ => 0)⟩
  let t0 : rowTape := (false, fun _ => 0)
  let κ : ℝ := (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (h + 3)
  have hκ : 0 < κ := by positivity
  have hκone : 1 ≤ κ := by
    dsimp [κ]
    exact one_le_pow₀ (by norm_num)
  have hrow : ∀ β : L1,
      @PCP.BenSassonSudan.PCPPVerifier (PCP.BenSassonSudan.structuredRowCoordinates L0 L1 L00 extra β)
        (RowIndex β) P.𝔽
        inferInstance inferInstance (rowFintype β) inferInstance inferInstance
        64 rowTape inferInstance
        (PCP.BenSassonSudan.reedSolomonCode
          (PCP.BenSassonSudan.structuredRowCoordinates L0 L1 L00 extra β)
          ((PCP.BenSassonSudan.structuredRowCoordinates L0 L1 L00 extra β).card / 8))
        (fun z : ℝ => z / κ) := by
    intro β
    have Vchild := (rowFamily β).verifier
    have Vnormalized := PCP.BenSassonSudan.pcppVerifier_weakenSoundness Vchild (by
      intro δ x hδ
      simpa [κ] using
        PCP.BenSassonSudan.rsFamilySoundness_le_pow_normalization
          (h + 3) (PCP.BenSassonSudan.rsRecursionDepth (h + 3)) le_rfl δ)
    rw [← PCP.BenSassonSudan.structuredRowCoordinates_eq_parentCoordinates
      L0 L1 L00 extra β] at Vnormalized
    have hrowCoordCard :
        (PCP.BenSassonSudan.structuredRowCoordinates L0 L1 L00 extra β).card =
          Fintype.card (PCP.BenSassonSudan.structuredRowSpace L00 extra β) := by
      rw [PCP.BenSassonSudan.structuredRowCoordinates_card_eq_eight_mul_card_L0
        L0 L1 L00 extra β u v hL00 hu hv hextra,
        PCP.BenSassonSudan.structuredRowSpace_card_eq_eight_mul_card_L0
          L0 L1 L00 extra β u v hL00 hu hv hextra]
    rw [← hrowCoordCard] at Vnormalized
    exact Vnormalized
  let columnBase := PCP.BenSassonSudan.constantReedSolomonVerifier D s0'
  let columnPadded :
      @PCP.BenSassonSudan.PCPPVerifier D Empty P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        64 D inferInstance (PCP.BenSassonSudan.reedSolomonCode D 1)
        (fun z : ℝ => z) :=
    PCP.BenSassonSudan.pcppVerifier_queryPad (q := 2) (Q := 64)
      (by norm_num) (by norm_num) columnBase
  let columnClipped :
      @PCP.BenSassonSudan.PCPPVerifier D Empty P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        64 D inferInstance (PCP.BenSassonSudan.reedSolomonCode D 1)
        (fun z : ℝ => if 0 < z then z else 0) :=
    PCP.BenSassonSudan.pcppVerifier_clipSoundness columnPadded
      (by
        intro δ hδ
        rw [ite_eq_left hδ])
      (by
        intro δ hδ
        rw [ite_eq_right hδ])
  have hcolumn :
      @PCP.BenSassonSudan.PCPPVerifier D Empty P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        64 D inferInstance (PCP.BenSassonSudan.reedSolomonCode D 1)
        (fun z : ℝ => z / κ) :=
    PCP.BenSassonSudan.pcppVerifier_weakenSoundness columnClipped (by
      intro δ x hδ
      by_cases hδpos : 0 < δ
      · rw [ite_eq_left hδpos]
        exact div_le_self (le_of_lt hδpos) hκone
      · rw [ite_eq_right hδpos]
        exact div_nonpos_of_nonpos_of_nonneg
          (le_of_not_gt hδpos) (le_of_lt hκ))
  let children : PCP.BenSassonSudan.StructuredChildVerifiersAtDegree
      L0 L1 L00 extra RowIndex ColumnIndex 64 (rowTape × D) 1
      (fun z : ℝ => z / κ) inferInstance inferInstance :=
    { row := fun β => PCP.BenSassonSudan.randomProductPCPPVerifier (hrow β)
      column := fun _ => PCP.BenSassonSudan.randomProductPCPPVerifierRight hcolumn }
  have hdmax : 1 ≤ D.card / 8 := by
    rw [hDcard]
    omega
  -- the branch-local randomness carriers and their balanced projections
  let ιrow : rowTape → rowTape × D := fun r => (r, s0')
  let ιcol : D → rowTape × D := fun c => (t0, c)
  have hρrow : PCP.BGHSV05.IsBalanced (Prod.fst : rowTape × D → rowTape) :=
    PCP.BGHSV05.isBalanced_fst
  have hρcol : PCP.BGHSV05.IsBalanced (Prod.snd : rowTape × D → D) :=
    PCP.BGHSV05.isBalanced_snd
  let rrow : ℕ := PCP.BenSassonSudan.rsRandomnessBitsBound (h + 3) + 1
  let m : ℕ := max (n1 + rrow) (n00 + n1)
  have hDcard' : Fintype.card D = 2 ^ n1 := by
    rw [Fintype.card_coe, hDcard, hcard1]
  have hrowTapeCard : Fintype.card rowTape = 2 ^ rrow :=
    PCP.BenSassonSudan.structuredRecursiveBitTape_card _
  let e1 : (Fin n1 → ZMod 2) ≃ L1 := PCP.BenSassonSudan.binaryCoordinateEquiv n1 hcard1
  let e00 : (Fin n00 → ZMod 2) ≃ L00 := PCP.BenSassonSudan.binaryCoordinateEquiv n00 hcard00
  let erow : (Fin rrow → ZMod 2) ≃ rowTape :=
    PCP.BenSassonSudan.binaryCoordinateEquiv rrow hrowTapeCard
  let ecol : (Fin n1 → ZMod 2) ≃ D := PCP.BenSassonSudan.binaryCoordinateEquiv n1 hDcard'
  let Vtop := PCP.BenSassonSudan.structuredBranchTapePCPPVerifier_at_degree_succ
    L0 L1 L00 extra hL0 hdisj u v hL00 hu hv hextra
    RowIndex ColumnIndex 64 (rowTape × D) κ hκ
    1 (by norm_num) hdmax children
    ιrow ιcol Prod.fst Prod.snd hρrow hρcol
    (fun β Rr => rfl) (fun β Rr => rfl) (fun α Rc => rfl) (fun α Rc => rfl)
    n1 n00 rrow n1 m e1 e00 erow ecol (le_max_left _ _) (le_max_right _ _)
  have hVtop :
      @PCP.BenSassonSudan.PCPPVerifier
        (PCP.BenSassonSudan.parentCoordinates (L0 ⊔ L1))
        (PCP.BenSassonSudan.structuredProofIndex L0 L1 L00 extra RowIndex ColumnIndex ⊕ Unit)
        P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        65 (PCP.BenSassonSudan.structuredRecursiveBitTape m) inferInstance
        (PCP.BenSassonSudan.reedSolomonCode (PCP.BenSassonSudan.parentCoordinates (L0 ⊔ L1))
          (2 ^ h + 1))
        (fun z : ℝ => z / (704 * κ)) := by
    simpa [Vtop, hcard0] using Vtop
  have hrowBound : ∀ β : L1,
      Fintype.card (RowIndex β) ≤ PCP.BenSassonSudan.rsProofSizeBound (h + 3) := by
    intro β
    simpa [RowIndex, rowFamily] using (rowFamily β).proofIndexCard
  refine ⟨RowIndex, rowFintype, rowDecidableEq, ?_, hrowBound⟩
  exact ⟨hVtop⟩

/-- **The assignment child on the field carrier.** The geometry of
`exists_assignment_fixed_geometry` is chosen from the subspace `H` of the CSP, and the equality
`assignment_parentCoordinates_eq_fieldCarrier` transports the degree-preserving verifier of
`exists_assignment_top_verifier_of_geometry` to the field carrier on which the assignment table
lives. -/
theorem exists_assignment_top_verifier
    (cBits : ℕ) (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽)
    (ht : 0 < t) :
    letI : CharP P.𝔽 2 := P.charP_field_of_pos ht
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    letI : Algebra (ZMod 2) P.𝔽 := ZMod.algebra (R := P.𝔽) 2
    letI : DecidableEq P.𝔽 := Classical.decEq P.𝔽
    letI : Fintype (↥P.H.toAddSubgroup) :=
      Fintype.ofFinite (↥P.H.toAddSubgroup)
    ∃ (L1 L00 : AddSubgroup P.𝔽) (u v extra : P.𝔽),
      P.H.toAddSubgroup ⊔ L1 = ⊤ ∧
      P.H.toAddSubgroup ⊓ L1 = ⊥ ∧
      Nat.card P.H.toAddSubgroup = 2 ^ P.h ∧
      Nat.card L1 = 2 ^ (Module.finrank P.𝔹 P.𝔽 - P.h) ∧
      Nat.card L00 = 4 * 2 ^ P.h ∧
      8 ∣ Nat.card L1 ∧
      L00 = P.H.toAddSubgroup ⊔ AddSubgroup.closure ({u} : Set P.𝔽) ⊔
        AddSubgroup.closure ({v} : Set P.𝔽) ∧
      u ∉ P.H.toAddSubgroup ∧
      v ∉ P.H.toAddSubgroup ⊔ AddSubgroup.closure ({u} : Set P.𝔽) ∧
      extra ∉ L00 ∧
      letI : Fintype (↥L1) := Fintype.ofFinite (↥L1)
      letI : Fintype (↥L00) := Fintype.ofFinite (↥L00)
      letI : Fintype (↥(P.H.toAddSubgroup ⊔ L1)) :=
        Fintype.ofFinite (↥(P.H.toAddSubgroup ⊔ L1))
      ∃ (RowIndex : L1 → Type)
        (rowFintype : ∀ β : L1, Fintype (RowIndex β))
        (rowDecidableEq : ∀ β : L1, DecidableEq (RowIndex β)),
        letI : ∀ β : L1, Fintype (RowIndex β) := rowFintype
        letI : ∀ β : L1, DecidableEq (RowIndex β) := rowDecidableEq
        letI : L00 → Fintype Empty := fun _ => inferInstance
        letI : L00 → DecidableEq Empty := fun _ => inferInstance
        (Nonempty
          (@PCP.BenSassonSudan.PCPPVerifier
            P.fieldCarrier
            (PCP.BenSassonSudan.structuredProofIndex P.H.toAddSubgroup L1 L00 extra RowIndex
              (fun _ : L00 => Empty) ⊕ Unit)
            P.𝔽
            inferInstance inferInstance inferInstance inferInstance inferInstance
            65
            (PCP.BenSassonSudan.structuredRecursiveRandom L1 L00
              (PCP.BenSassonSudan.structuredRecursiveBitTape
                (PCP.BenSassonSudan.rsRandomnessBitsBound (P.h + 3)) ×
                PCP.BenSassonSudan.structuredColumnCoordinates P.H.toAddSubgroup L1))
            inferInstance
            (PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1))
            (fun δ : ℝ =>
              δ / (704 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (P.h + 3)))) ∧
        ∀ β : L1,
          Fintype.card (RowIndex β) ≤ PCP.BenSassonSudan.rsProofSizeBound (P.h + 3)) := by
  let : CharP P.𝔽 2 := P.charP_field_of_pos ht
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Algebra (ZMod 2) P.𝔽 := ZMod.algebra (R := P.𝔽) 2
  let : DecidableEq P.𝔽 := Classical.decEq P.𝔽
  let : Fintype (↥P.H.toAddSubgroup) := Fintype.ofFinite _
  obtain ⟨L1, L00, u, v, extra, hsup, hinf, hcardNat, hL1card, hL00card, hdiv, hL00, hu, hv,
      hextra⟩ := P.exists_assignment_fixed_geometry cBits hslack ht
  let : Fintype L1 := Fintype.ofFinite _
  let : Fintype L00 := Fintype.ofFinite _
  let : Fintype (↥(P.H.toAddSubgroup ⊔ L1)) := Fintype.ofFinite _
  have hcard0 : Fintype.card P.H.toAddSubgroup = 2 ^ P.h := by
    rw [Fintype.card_eq_nat_card]
    exact hcardNat
  have hdiv' : 8 ∣ Fintype.card L1 := by
    rw [Fintype.card_eq_nat_card]
    exact hdiv
  have hcardPos : 0 < Fintype.card L1 :=
    Fintype.card_pos_iff.mpr ⟨0⟩
  have hcol8 : 8 ≤ Fintype.card L1 := Nat.le_of_dvd hcardPos hdiv'
  have hL0 : P.H.toAddSubgroup ≤ L00 := by
    rw [hL00]
    exact le_sup_left.trans le_sup_left
  have hcarrier :
      PCP.BenSassonSudan.parentCoordinates (P.H.toAddSubgroup ⊔ L1) = P.fieldCarrier := by
    exact P.assignment_parentCoordinates_eq_fieldCarrier L1 ht hsup
  have htop := P.exists_assignment_top_verifier_of_geometry
    P.h P.H.toAddSubgroup L1 L00 extra u v hL0 hinf hL00 hu hv hextra
      hcard0 hcol8 ht
  refine ⟨L1, L00, u, v, extra, hsup, hinf, hcardNat, hL1card, hL00card, hdiv, hL00, hu, hv,
    hextra, ?_⟩
  rw [hcarrier] at htop
  exact htop

/-- The exponent of the shared seed used by the assignment child. -/
def assignmentSharedSeedExponent : ℕ :=
  max ((Module.finrank P.𝔹 P.𝔽 - P.h) +
      (PCP.BenSassonSudan.rsRandomnessBitsBound (P.h + 3) + 1))
    ((P.h + 2) + (Module.finrank P.𝔹 P.𝔽 - P.h)) + 1

/-- The shared seed of the assignment child costs `f + O(log f)` bits. -/
theorem assignmentSharedSeedExponent_le
    (hh : P.h + 3 ≤ Module.finrank P.𝔹 P.𝔽) :
    P.assignmentSharedSeedExponent ≤
      Module.finrank P.𝔹 P.𝔽 +
        12 * (Nat.log 2 (Module.finrank P.𝔹 P.𝔽 + 1) + 1) := by
  have hrs := PCP.BenSassonSudan.rsRandomnessBitsBound_le_add_six_log_of_le
    (P.h + 3) (Module.finrank P.𝔹 P.𝔽) (by omega)
  simp only [assignmentSharedSeedExponent]
  omega

set_option maxHeartbeats 1000000 in
/-- The §6.1 assignment child on the canonical seed `Fin (2 ^ e)` with
`e = f + O(log f)`.  The soundness function is unchanged from
`exists_assignment_top_verifier`; only the random carrier shrinks, from the
padded product schedule to the branch-local bit tape. -/
theorem exists_assignment_top_verifier_sharedSeed
    (cBits : ℕ) (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽)
    (ht : 0 < t) :
    letI : CharP P.𝔽 2 := P.charP_field_of_pos ht
    letI : DecidableEq P.𝔽 := Classical.decEq P.𝔽
    let f := Module.finrank P.𝔹 P.𝔽
    ∃ (PA : Type) (hPA : Fintype PA) (eA : ℕ),
      eA ≤ f + 12 * (Nat.log 2 (f + 1) + 1) ∧
      Nonempty (@PCP.BenSassonSudan.PCPPVerifier P.fieldCarrier PA P.𝔽
        inferInstance inferInstance hPA inferInstance inferInstance
        65 (Fin (2 ^ eA)) inferInstance
        (PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1))
        (fun z : ℝ =>
          z / (704 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (P.h + 3)))) := by
  classical
  let : CharP P.𝔽 2 := P.charP_field_of_pos ht
  let : DecidableEq P.𝔽 := Classical.decEq P.𝔽
  dsimp only
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Algebra (ZMod 2) P.𝔽 := ZMod.algebra (R := P.𝔽) 2
  let : Fintype (↥P.H.toAddSubgroup) := Fintype.ofFinite _
  obtain ⟨L1, L00, u, v, extra, hsup, hinf, hcardNat, hL1card, hL00card, hdiv,
      hL00, hu, hv, hextra⟩ := P.exists_assignment_fixed_geometry cBits hslack ht
  let : Fintype L1 := Fintype.ofFinite _
  let : Fintype L00 := Fintype.ofFinite _
  let : Fintype (↥(P.H.toAddSubgroup ⊔ L1)) := Fintype.ofFinite _
  have hcard0 : Fintype.card P.H.toAddSubgroup = 2 ^ P.h := by
    rw [Fintype.card_eq_nat_card]
    exact hcardNat
  have hdiv' : 8 ∣ Fintype.card L1 := by
    rw [Fintype.card_eq_nat_card]
    exact hdiv
  have hcardPos : 0 < Fintype.card L1 := Fintype.card_pos_iff.mpr ⟨0⟩
  have hcol8 : 8 ≤ Fintype.card L1 := Nat.le_of_dvd hcardPos hdiv'
  have hcard1 : Fintype.card L1 = 2 ^ (Module.finrank P.𝔹 P.𝔽 - P.h) := by
    rw [Fintype.card_eq_nat_card]
    exact hL1card
  have hcard00 : Fintype.card L00 = 2 ^ (P.h + 2) := by
    calc
      Fintype.card L00 = Nat.card L00 := Fintype.card_eq_nat_card
      _ = 4 * 2 ^ P.h := hL00card
      _ = 2 ^ (P.h + 2) := by
        rw [pow_add]
        ring
  have hL0 : P.H.toAddSubgroup ≤ L00 := by
    rw [hL00]
    exact le_sup_left.trans le_sup_left
  have hcarrier :
      PCP.BenSassonSudan.parentCoordinates (P.H.toAddSubgroup ⊔ L1) = P.fieldCarrier :=
    P.assignment_parentCoordinates_eq_fieldCarrier L1 ht hsup
  obtain ⟨RowIndex, rowFintype, rowDecidableEq, hVtop, _hbound⟩ :=
    P.exists_assignment_top_verifier_of_geometry_branchTape
      P.h P.H.toAddSubgroup L1 L00 extra u v hL0 hinf hL00 hu hv hextra
      hcard0 hcol8 (Module.finrank P.𝔹 P.𝔽 - P.h) (P.h + 2) hcard1 hcard00 ht
  let : ∀ β : L1, Fintype (RowIndex β) := rowFintype
  let : ∀ β : L1, DecidableEq (RowIndex β) := rowDecidableEq
  rcases hVtop with ⟨V⟩
  rw [hcarrier] at V
  set eA : ℕ := P.assignmentSharedSeedExponent with heA
  have hcardTape :
      Fintype.card (PCP.BenSassonSudan.structuredRecursiveBitTape
        (max ((Module.finrank P.𝔹 P.𝔽 - P.h) +
            (PCP.BenSassonSudan.rsRandomnessBitsBound (P.h + 3) + 1))
          ((P.h + 2) + (Module.finrank P.𝔹 P.𝔽 - P.h)))) = 2 ^ eA := by
    rw [heA, assignmentSharedSeedExponent]
    exact PCP.BenSassonSudan.structuredRecursiveBitTape_card _
  have : Nonempty (Fin (2 ^ eA)) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
  obtain ⟨p, hp⟩ :=
    PCP.BGHSV05.exists_isBalanced_of_card_pow_two (m := eA) hcardTape le_rfl
  refine ⟨PCP.BenSassonSudan.structuredProofIndex P.H.toAddSubgroup L1 L00 extra RowIndex
      (fun _ : L00 => Empty) ⊕ Unit, inferInstance, eA, ?_,
    ⟨PCP.BenSassonSudan.pcppVerifier_ofBalancedRandom p hp V⟩⟩
  rw [heA]
  exact P.assignmentSharedSeedExponent_le (by omega)

end UniAlgCSP

end
end
end PCP.BGHSV05
