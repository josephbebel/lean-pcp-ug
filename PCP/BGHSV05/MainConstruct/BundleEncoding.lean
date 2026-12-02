import PCP.BGHSV04.General.Window.BundleWidth
import ForMathlib.LinearAlgebra.BinaryBasis

/-!
# Basis-coordinate bit encoding of bundle symbols

A bundle is a function `S → F` from a finite slot set to a field `F` of characteristic `2`. The
verifier of `PCP.BGHSV04` encodes a finite symbol as its index under `Fintype.equivFin`
(`PCP.BGHSV04.fieldSymbolEncode`; the `legacy` names below refer to this encoding). That encoding
suffices for the soundness proof but hides the coordinate layout an efficient decision circuit
needs. This file encodes a bundle by the coordinates of its entries in a fixed `ZMod 2`-basis of
`F`, slot index outermost (`bundleBasisSymbolEquiv`), and constructs the permutation
`structuredToLegacyBundleEquiv` from this encoding to the `Fintype.equivFin` one.

The permutation is used only to transport the verifier, whose properties are already proved for
the `Fintype.equivFin` encoding. A decision circuit for the transported predicate reads the basis
bits directly; it never computes the permutation.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-- A field element, represented by its coordinates in the supplied binary basis. -/
noncomputable def fieldBasisBitsEquiv
    {F : Type*} [Field F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) :
    F ≃ (Fin f → Bool) :=
  ForMathlib.binaryBasisBitsEquiv basis

/-- A binary basis identifies the field cardinality with `2 ^ f`. -/
theorem fieldBasisBitsEquiv_card
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) :
    2 ^ f = Fintype.card F := ForMathlib.binaryBasisBitsEquiv_card basis

/-- Basis-bit encoding turns field addition into coordinatewise XOR. -/
theorem fieldBasisBitsEquiv_add
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (x z : F) (j : Fin f) :
    fieldBasisBitsEquiv basis (x + z) j =
      (fieldBasisBitsEquiv basis x j ^^ fieldBasisBitsEquiv basis z j) :=
  ForMathlib.binaryBasisBitsEquiv_add basis x z j

/-- The zero field element is represented by the all-false basis word. -/
theorem fieldBasisBitsEquiv_zero
    {F : Type*} [Field F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (j : Fin f) :
    fieldBasisBitsEquiv basis 0 j = false :=
  ForMathlib.binaryBasisBitsEquiv_zero basis j

/-- The standard little-endian identification between an `a`-bit word and `Fin (2^a)`. -/
def bitsFinPowEquiv (a : ℕ) : (Fin a → Bool) ≃ Fin (2 ^ a) where
  toFun := Fin.ofBits
  invFun := PCP.BGHSV04.symbolBits
  left_inv := PCP.BGHSV04.symbolBits_ofBits
  right_inv := PCP.BGHSV04.ofBits_symbolBits

/-- Flatten all basis coordinates of an `S → F` bundle, with the slot index outermost. -/
noncomputable def bundleBasisBitVectorEquiv
    (S : Type*) [Fintype S]
    {F : Type*} [Field F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) :
    (S → F) ≃ (Fin (Fintype.card S * f) → Bool) :=
  (Equiv.piCongrRight (fun _ : S => fieldBasisBitsEquiv basis)).trans
    (Equiv.curry S (Fin f) Bool).symm |>.trans
    (Equiv.arrowCongr
      ((Fintype.equivFin S).prodCongr (Equiv.refl (Fin f)))
      (Equiv.refl Bool)) |>.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))

/-- The structured symbol encoding of an `S → F` bundle. -/
noncomputable def bundleBasisSymbolEquiv
    (S : Type*) [Fintype S]
    {F : Type*} [Field F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) :
    (S → F) ≃ Fin (2 ^ (Fintype.card S * f)) :=
  (bundleBasisBitVectorEquiv S basis).trans
    (bitsFinPowEquiv (Fintype.card S * f))

theorem bundleBasisBitVectorEquiv_apply
    (S : Type*) [Fintype S]
    {F : Type*} [Field F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (x : S → F) (s : S) (i : Fin f) :
    bundleBasisBitVectorEquiv S basis x
        (finProdFinEquiv (Fintype.equivFin S s, i)) =
      fieldBasisBitsEquiv basis (x s) i := by
  simp [bundleBasisBitVectorEquiv]

theorem bundleBasisSymbolEquiv_symbolBits
    (S : Type*) [Fintype S]
    {F : Type*} [Field F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (x : S → F) (s : S) (i : Fin f) :
    PCP.BGHSV04.symbolBits (bundleBasisSymbolEquiv S basis x)
        (finProdFinEquiv (Fintype.equivFin S s, i)) =
      fieldBasisBitsEquiv basis (x s) i := by
  change (bitsFinPowEquiv _).symm
      (bitsFinPowEquiv _ (bundleBasisBitVectorEquiv S basis x)) _ = _
  rw [Equiv.symm_apply_apply]
  exact bundleBasisBitVectorEquiv_apply S basis x s i

theorem bundleBasisSymbolEquiv_symm_coordinate
    (S : Type*) [Fintype S]
    {F : Type*} [Field F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (z : Fin (2 ^ (Fintype.card S * f))) (s : S) (i : Fin f) :
    fieldBasisBitsEquiv basis ((bundleBasisSymbolEquiv S basis).symm z s) i =
      PCP.BGHSV04.symbolBits z
        (finProdFinEquiv (Fintype.equivFin S s, i)) := by
  rw [← bundleBasisSymbolEquiv_symbolBits S basis
    ((bundleBasisSymbolEquiv S basis).symm z) s i]
  simp

theorem bundleBasisSymbol_card
    (S : Type*) [Fintype S] [DecidableEq S]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) :
    Fintype.card (S → F) = 2 ^ (Fintype.card S * f) := by
  simpa using Fintype.card_congr (bundleBasisSymbolEquiv S basis)

/-- When the alphabet has exactly `2^a` elements, the `Fintype.equivFin` encoder is an
equivalence. -/
noncomputable def legacyExactSymbolEquiv
    (A : Type*) [Fintype A] {a : ℕ}
    (hcard : Fintype.card A = 2 ^ a) :
    A ≃ Fin (2 ^ a) :=
  Equiv.ofBijective (PCP.BGHSV04.fieldSymbolEncode hcard.le) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨PCP.BGHSV04.fieldSymbolEncode_injective hcard.le, by simp [hcard]⟩

/-- Relabel a structured bundle symbol as the `Fintype.equivFin` symbol denoting the same bundle. -/
noncomputable def structuredToLegacyBundleEquiv
    (S : Type*) [Fintype S] [DecidableEq S]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) :
    Fin (2 ^ (Fintype.card S * f)) ≃ Fin (2 ^ (Fintype.card S * f)) :=
  (bundleBasisSymbolEquiv S basis).symm.trans
    (legacyExactSymbolEquiv (S → F) (bundleBasisSymbol_card S basis))

/-- The `Fintype.equivFin` decoder after relabeling is exactly the structured basis decoder. -/
theorem fieldSymbolDecode_structuredToLegacyBundleEquiv
    (S : Type*) [Fintype S] [DecidableEq S]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (z : Fin (2 ^ (Fintype.card S * f))) :
    PCP.BGHSV04.fieldSymbolDecode (structuredToLegacyBundleEquiv S basis z) =
      some ((bundleBasisSymbolEquiv S basis).symm z) := by
  change PCP.BGHSV04.fieldSymbolDecode
      (PCP.BGHSV04.fieldSymbolEncode (bundleBasisSymbol_card S basis).le
        ((bundleBasisSymbolEquiv S basis).symm z)) =
    some ((bundleBasisSymbolEquiv S basis).symm z)
  exact PCP.BGHSV04.fieldSymbolDecode_encode _ _

/-- The bundle width `generalWindowBundleBits f B m` equals the number of basis coordinates of a
bundle over the proof-oracle slot set `proofOracleSlot (5 * B) m`. -/
theorem proofOracleSlot_basisBits_eq_generalWindowBundleBits (f B m : ℕ) :
    Fintype.card (PCP.BGHSV04.proofOracleSlot (5 * B) m) * f =
      PCP.BGHSV04.generalWindowBundleBits f B m := by
  rw [PCP.BGHSV04.proofOracleSlot_card]
  simp only [PCP.BGHSV04.generalWindowBundleBits]
  ring

end

end
end PCP.BGHSV05
