import PCP.BGHSV05.FieldCSP.ConstraintTable
import PCP.BenSassonSudan.Recursive.FixedSubgroupGeometry

/-!
# The §6.1 assignment carrier geometry

The assignment table of the §6.1 verifier is evaluated on the whole extension field `𝔽`, while
the subspace `H` of the CSP supplies the low-degree part of the recursive Reed–Solomon carrier.
This file instantiates the fixed-complement subgroup geometry of
`PCP.BenSassonSudan.exists_fixed_subgroup_geometry` with the `UniAlgCSP` data, and checks that the
resulting carrier `H ⊔ L1` is the whole field carrier.
-/

namespace PCP.BGHSV05
section

noncomputable section

namespace UniAlgCSP

variable {t d : ℕ} (P : UniAlgCSP t d)

/-- **The subgroup geometry of the assignment carrier.** For `0 < t` (so that `𝔽` has
characteristic `2`) and enough slack (`h + cBits + 9 ≤ [𝔽 : 𝔹]`), there are a complement `L1`
of `H` in `𝔽` of size `2 ^ ([𝔽 : 𝔹] - h)` and divisible by `8`, and a subgroup
`L00 = H + ⟨u⟩ + ⟨v⟩` of size `4 · 2 ^ h` (with `u ∉ H`, `v ∉ H + ⟨u⟩`), together with a point
`extra ∉ L00`. -/
theorem exists_assignment_fixed_geometry
    (cBits : ℕ) (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽)
    (ht : 0 < t) :
    letI : CharP P.𝔽 2 := P.charP_field_of_pos ht
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    letI : Algebra (ZMod 2) P.𝔽 := ZMod.algebra (R := P.𝔽) 2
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
      extra ∉ L00 := by
  let : CharP P.𝔽 2 := P.charP_field_of_pos ht
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Algebra (ZMod 2) P.𝔽 := ZMod.algebra (R := P.𝔽) 2
  let : DecidableEq P.𝔽 := Classical.decEq P.𝔽
  let : Fintype P.H := Fintype.ofFinite P.H
  have hcardL0 : Nat.card P.H.toAddSubgroup = 2 ^ P.h := by
    calc
      Nat.card P.H.toAddSubgroup = Nat.card P.H := by rfl
      _ = Fintype.card P.H := Nat.card_eq_fintype_card
      _ = Fintype.card P.𝔹 ^ P.h := by simpa using Module.card_fintype P.basis
      _ = 2 ^ P.h := by rw [P.card_base_eq_two_of_pos ht]
  have hrank :
      Module.finrank (ZMod 2) P.𝔽 = Module.finrank P.𝔹 P.𝔽 := by
    apply Nat.pow_right_injective (a := 2) (by norm_num)
    calc
      2 ^ Module.finrank (ZMod 2) P.𝔽 = Nat.card P.𝔽 := by
        simpa using (Module.natCard_eq_pow_finrank (K := ZMod 2) (V := P.𝔽)).symm
      _ = Fintype.card P.𝔽 := Nat.card_eq_fintype_card
      _ = Fintype.card P.𝔹 ^ Module.finrank P.𝔹 P.𝔽 := P.card_field_eq_pow_finrank
      _ = 2 ^ Module.finrank P.𝔹 P.𝔽 := by rw [P.card_base_eq_two_of_pos ht]
  have hslackZ : P.h + 3 ≤ Module.finrank (ZMod 2) P.𝔽 := by
    rw [hrank]
    omega
  obtain ⟨L1, L00, u, v, extra, hsup, hinf, hL1card, hdiv, hL00, hu, hv, hextra⟩ :=
    PCP.BenSassonSudan.exists_fixed_subgroup_geometry P.H.toAddSubgroup P.h hcardL0 hslackZ
  have hL1card' : Nat.card L1 = 2 ^ (Module.finrank P.𝔹 P.𝔽 - P.h) := by
    rw [← hrank]
    exact hL1card
  have hL00card : Nat.card L00 = 4 * 2 ^ P.h := by
    calc
      Nat.card L00 = 4 * Fintype.card P.H.toAddSubgroup := by
        rw [hL00]
        exact PCP.BenSassonSudan.additiveSupTwoClosure_card_eq_four_mul
          P.H.toAddSubgroup u v hu hv
      _ = 4 * 2 ^ P.h := by
        rw [Fintype.card_eq_nat_card, hcardL0]
  exact ⟨L1, L00, u, v, extra, hsup, hinf, hcardL0, hL1card', hL00card,
    hdiv, hL00, hu, hv, hextra⟩

/-- When `H ⊔ L1` is all of `𝔽`, the parent coordinates of `H ⊔ L1` are the whole field
carrier. -/
theorem assignment_parentCoordinates_eq_fieldCarrier
    (L1 : AddSubgroup P.𝔽) (ht : 0 < t)
    (hsup : P.H.toAddSubgroup ⊔ L1 = ⊤) :
    letI : CharP P.𝔽 2 := P.charP_field_of_pos ht
    letI : DecidableEq P.𝔽 := Classical.decEq P.𝔽
    letI : Fintype (↥(P.H.toAddSubgroup ⊔ L1)) :=
      Fintype.ofFinite (↥(P.H.toAddSubgroup ⊔ L1))
    PCP.BenSassonSudan.parentCoordinates (P.H.toAddSubgroup ⊔ L1) = P.fieldCarrier := by
  let : CharP P.𝔽 2 := P.charP_field_of_pos ht
  let : DecidableEq P.𝔽 := Classical.decEq P.𝔽
  let : Fintype (↥(P.H.toAddSubgroup ⊔ L1)) :=
    Fintype.ofFinite (↥(P.H.toAddSubgroup ⊔ L1))
  apply Finset.ext
  intro z
  change z ∈ ((PCP.BenSassonSudan.parentCoordinates (P.H.toAddSubgroup ⊔ L1) : Finset P.𝔽) : Set P.𝔽) ↔
    z ∈ (P.fieldCarrier : Set P.𝔽)
  rw [PCP.BenSassonSudan.parentCoordinates_coe]
  rw [hsup]
  simp [fieldCarrier]

end UniAlgCSP

end
end
end PCP.BGHSV05
