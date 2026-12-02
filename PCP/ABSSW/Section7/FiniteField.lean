import Mathlib.FieldTheory.Finite.GaloisField
import PCP.ABSSW.LDT.RootOfUnity

/-!
# Finite fields for Section 7

Section 7 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard (A simple algebraic proof of the PCP
theorem, ECCC TR26-134) works over a field of size `2^t` with a grid `H` of prescribed size, a
basis over the prime field, and primitive roots of unity of orders `c + 1` and `3`. This file
constructs these objects in `GaloisField 2 t` from the divisibility and cardinality conditions,
and shows that the paper's choice `t = 2rs` with `c + 1 = 2^r ± 1` satisfies them.
-/

namespace PCP.ABSSW
section

noncomputable section

/-- `GaloisField 2 t` has `2^t` elements for `t ≠ 0`. -/
theorem galoisField_two_natCard (t : ℕ) (ht : t ≠ 0) :
    Nat.card (GaloisField 2 t) = 2 ^ t :=
  GaloisField.card (p := 2) (n := t) ht

/-- `2^r + 1` divides `2^(2r) - 1`. -/
theorem section7_plus_root_dvd_twoPow_sub_one (r : ℕ) :
    2 ^ r + 1 ∣ 2 ^ (2 * r) - 1 := by
  refine ⟨2 ^ r - 1, ?_⟩
  let a : ℕ := 2 ^ r
  have ha : 1 ≤ a := by
    dsimp [a]
    exact Nat.one_le_two_pow
  calc
    2 ^ (2 * r) - 1 = a * a - 1 := by
      dsimp [a]
      rw [show 2 * r = r + r by omega, pow_add]
    _ = (a + 1) * (a - 1) := by
      rw [Nat.add_mul, Nat.mul_sub_left_distrib]
      simp only [one_mul]
      have haa : a ≤ a * a := Nat.le_mul_self a
      omega
    _ = (2 ^ r + 1) * (2 ^ r - 1) := by rfl

/-- If `c + 1 = 2^r - 1` or `c + 1 = 2^r + 1`, then both `3` and `c + 1` divide
`2^(2rs) - 1`. -/
theorem section7_rootOrder_dvd_twoPow_sub_one (c r s : ℕ)
    (hshape : c + 1 = 2 ^ r - 1 ∨ c + 1 = 2 ^ r + 1) :
    3 ∣ 2 ^ (2 * r * s) - 1 ∧ c + 1 ∣ 2 ^ (2 * r * s) - 1 := by
  have hthreeBase : 3 ∣ 2 ^ 2 - 1 := by norm_num
  have hthree : 3 ∣ 2 ^ (2 * r * s) - 1 := by
    apply hthreeBase.trans
    apply Nat.pow_sub_one_dvd_pow_sub_one 2
    exact ⟨r * s, by ring⟩
  constructor
  · exact hthree
  · rcases hshape with hminus | hplus
    · rw [hminus]
      apply Nat.pow_sub_one_dvd_pow_sub_one 2
      exact ⟨2 * s, by ring⟩
    · rw [hplus]
      apply (section7_plus_root_dvd_twoPow_sub_one r).trans
      apply Nat.pow_sub_one_dvd_pow_sub_one 2
      exact ⟨s, by ring⟩

/-- If `t ≠ 0`, `h ≤ 2^t`, and `c + 1` and `3` divide `2^t - 1`, then `GaloisField 2 t` has a
subset `H` with `h` elements, a basis over `ZMod 2`, a primitive `(c + 1)`-th root of unity
`zeta`, and an element `omega ≠ 1` with `omega^3 = 1`. -/
theorem exists_section7FiniteFieldMaterial (c h t : ℕ)
    (ht : t ≠ 0) (hgrid : h ≤ 2 ^ t)
    (hzetaDiv : c + 1 ∣ 2 ^ t - 1) (homegaDiv : 3 ∣ 2 ^ t - 1) :
    ∃ (H : Finset (GaloisField 2 t))
      (_basis : Module.Basis (Fin t) (ZMod 2) (GaloisField 2 t))
      (zeta omega : GaloisField 2 t),
      H.card = h ∧ IsPrimitiveRoot zeta (c + 1) ∧
        omega ^ 3 = 1 ∧ omega ≠ 1 := by
  letI : Fintype (GaloisField 2 t) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField 2 t) := Classical.decEq _
  have hcard : Fintype.card (GaloisField 2 t) = 2 ^ t := by
    calc
      Fintype.card (GaloisField 2 t) = Nat.card (GaloisField 2 t) :=
        Fintype.card_eq_nat_card
      _ = 2 ^ t := galoisField_two_natCard t ht
  have hgrid' : h ≤ Fintype.card (GaloisField 2 t) := by
    simpa only [hcard] using hgrid
  let embedding : Fin h ↪ GaloisField 2 t :=
    (Fin.castLEEmb hgrid').trans (Fintype.equivFin _).symm.toEmbedding
  let H : Finset (GaloisField 2 t) := Finset.univ.map embedding
  have hHcard : H.card = h := by
    simp [H]
  let basis : Module.Basis (Fin t) (ZMod 2) (GaloisField 2 t) :=
    Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 t)
      (GaloisField.finrank (p := 2) (n := t) ht)
  have hzetaDiv' : c + 1 ∣ Fintype.card (GaloisField 2 t) - 1 := by
    simpa only [hcard] using hzetaDiv
  have homegaDiv' : 3 ∣ Fintype.card (GaloisField 2 t) - 1 := by
    simpa only [hcard] using homegaDiv
  obtain ⟨zeta, hzeta⟩ :=
    exists_isPrimitiveRoot_of_dvd_card_sub_one (F := GaloisField 2 t)
      (c + 1) hzetaDiv'
  obtain ⟨omega, homega⟩ :=
    exists_isPrimitiveRoot_of_dvd_card_sub_one (F := GaloisField 2 t) 3 homegaDiv'
  exact ⟨H, basis, zeta, omega, hHcard, hzeta, homega.pow_eq_one,
    homega.ne_one (by omega)⟩

/-- The objects of `exists_section7FiniteFieldMaterial` for the paper's exponent `t = 2rs`,
under `c + 1 = 2^r - 1` or `c + 1 = 2^r + 1`; the divisibility conditions come from
`section7_rootOrder_dvd_twoPow_sub_one`. -/
theorem exists_section7FiniteFieldMaterial_of_reportExponent (c h r s : ℕ)
    (ht : 2 * r * s ≠ 0) (hgrid : h ≤ 2 ^ (2 * r * s))
    (hshape : c + 1 = 2 ^ r - 1 ∨ c + 1 = 2 ^ r + 1) :
    ∃ (H : Finset (GaloisField 2 (2 * r * s)))
      (basis : Module.Basis (Fin (2 * r * s)) (ZMod 2)
        (GaloisField 2 (2 * r * s)))
      (zeta omega : GaloisField 2 (2 * r * s)),
      H.card = h ∧ IsPrimitiveRoot zeta (c + 1) ∧
        omega ^ 3 = 1 ∧ omega ≠ 1 := by
  obtain ⟨hthree, hroot⟩ := section7_rootOrder_dvd_twoPow_sub_one c r s hshape
  exact exists_section7FiniteFieldMaterial c h (2 * r * s) ht hgrid hroot hthree

end

end
end PCP.ABSSW
