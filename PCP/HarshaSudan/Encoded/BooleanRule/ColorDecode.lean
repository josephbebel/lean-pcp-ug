import PCP.HarshaSudan.AP.Hardness
import PCP.HarshaSudan.Encoded.BooleanRule.ColorTable
import PCP.HarshaSudan.Encoded.BooleanRule.ColorCode
import Mathlib.Tactic

/-! # Numeric enumeration of the Boolean rule colors

The theorem colors of `booleanRuleColorProblem` are numbered by `Fin 2049` and the proof colors by
`Fin 4` (`booleanRuleTheoremCode`, `booleanRuleProofCode`); this file gives the explicit inverse
decoders and the resulting equivalences. The interpolation sum `φ₁` is then rewritten as a sum
over numeric color tuples (`colorConstraintPoly_numeric`), the order used by the arithmetic
circuit for `φ₁`. The order is explicit; no ordering of a finite type is chosen. -/

namespace PCP.HarshaSudan
section

set_option maxRecDepth 8192

theorem proofCode_ofCode (i : Fin 4) :
    booleanRuleProofCode (proofColorOfCode i) = i.val := by
  have hv : ![((boolFunIndex 2).symm i) 0, ((boolFunIndex 2).symm i) 1] =
      (boolFunIndex 2).symm i := by
    funext j
    fin_cases j <;> rfl
  simp [proofColorOfCode, booleanRuleProofCode, hv]

theorem theoremCode_ofCode (i : Fin 2049) :
    booleanRuleTheoremCode (theoremColorOfCode i) = i.val := by
  unfold theoremColorOfCode
  split_ifs with h
  · simp [h, booleanRuleTheoremCode]
  · simp only [booleanRuleTheoremCode]
    have hbits : ![((boolFunIndex 3).symm ⟨(i.val - 1) % 8, Nat.mod_lt _ (by decide)⟩) 0,
        ((boolFunIndex 3).symm ⟨(i.val - 1) % 8, Nat.mod_lt _ (by decide)⟩) 1,
        ((boolFunIndex 3).symm ⟨(i.val - 1) % 8, Nat.mod_lt _ (by decide)⟩) 2] =
        (boolFunIndex 3).symm ⟨(i.val - 1) % 8, Nat.mod_lt _ (by decide)⟩ := by
      funext j
      fin_cases j <;> rfl
    rw [show booleanRuleTagIndex
      (((boolFunIndex 3).symm ⟨(i.val - 1) % 8, Nat.mod_lt _ (by decide)⟩) 0)
      (((boolFunIndex 3).symm ⟨(i.val - 1) % 8, Nat.mod_lt _ (by decide)⟩) 1)
      (((boolFunIndex 3).symm ⟨(i.val - 1) % 8, Nat.mod_lt _ (by decide)⟩) 2) =
      ⟨(i.val - 1) % 8, Nat.mod_lt _ (by decide)⟩ by
        simp [booleanRuleTagIndex, hbits]]
    simp only [Equiv.apply_symm_apply]
    have hi := i.isLt
    omega

/-- The numbering of the theorem colors by `Fin 2049`, with inverse `theoremColorOfCode`. -/
def theoremColorCodeEquiv : BooleanRuleTheoremColor ≃ Fin 2049 where
  toFun t := ⟨booleanRuleTheoremCode t, booleanRuleTheoremCode_lt t⟩
  invFun := theoremColorOfCode
  left_inv t := by
    apply booleanRuleTheoremCode_injective
    exact theoremCode_ofCode _
  right_inv i := Fin.ext (theoremCode_ofCode i)

/-- The numbering of the proof colors by `Fin 4`, with inverse `proofColorOfCode`. -/
def proofColorCodeEquiv : BooleanRuleProofColor ≃ Fin 4 where
  toFun t := ⟨booleanRuleProofCode t, booleanRuleProofCode_lt t⟩
  invFun := proofColorOfCode
  left_inv t := by
    apply booleanRuleProofCode_injective
    exact proofCode_ofCode _
  right_inv i := Fin.ext (proofCode_ofCode i)

/-- The numbering of color tuples (one theorem color, three proof colors) by
`Fin 2049 × Fin 4 × Fin 4 × Fin 4`, coordinatewise. -/
def colorQuadCodeEquiv :
    (BooleanRuleTheoremColor × BooleanRuleProofColor ×
      BooleanRuleProofColor × BooleanRuleProofColor) ≃
    (Fin 2049 × Fin 4 × Fin 4 × Fin 4) :=
  theoremColorCodeEquiv.prodCongr
    (proofColorCodeEquiv.prodCongr
      (proofColorCodeEquiv.prodCongr proofColorCodeEquiv))

/-- The summand of `φ₁` for the color tuple `w`: the indicator that the rule polynomial `φ` does
not vanish on `w`, times the four Lagrange deltas of its colors in the variables `0`–`3`. -/
noncomputable def booleanRuleColorSummand (lower : List Bool)
    [Fact (Irreducible (BinaryPolynomial.modulus lower))]
    (hcap : 2049 ≤ 2 ^ lower.length)
    (w : BooleanRuleTheoremColor × BooleanRuleProofColor ×
      BooleanRuleProofColor × BooleanRuleProofColor) :
    MvPolynomial (Fin 4) (AdjoinRoot (BinaryPolynomial.modulus lower)) :=
  MvPolynomial.C (if booleanRuleColorProblem.varphi
      w.1 w.2.1 w.2.2.1 w.2.2.2 = 0 then 0 else 1) *
    (lagrangeDelta
      (Finset.image (booleanRuleTheoremFieldCode (BinaryPolynomial.modulus lower)
        lower.length hcap) Finset.univ)
      (booleanRuleTheoremFieldCode (BinaryPolynomial.modulus lower)
        lower.length hcap w.1) 0 *
    lagrangeDelta
      (Finset.image (booleanRuleProofFieldCode (BinaryPolynomial.modulus lower)
        lower.length hcap) Finset.univ)
      (booleanRuleProofFieldCode (BinaryPolynomial.modulus lower)
        lower.length hcap w.2.1) 1 *
    lagrangeDelta
      (Finset.image (booleanRuleProofFieldCode (BinaryPolynomial.modulus lower)
        lower.length hcap) Finset.univ)
      (booleanRuleProofFieldCode (BinaryPolynomial.modulus lower)
        lower.length hcap w.2.2.1) 2 *
    lagrangeDelta
      (Finset.image (booleanRuleProofFieldCode (BinaryPolynomial.modulus lower)
        lower.length hcap) Finset.univ)
      (booleanRuleProofFieldCode (BinaryPolynomial.modulus lower)
        lower.length hcap w.2.2.2) 3)

/-- The interpolation sum `φ₁` over all color tuples equals the sum of `booleanRuleColorSummand`
over the `2049 · 4³` numeric color tuples. -/
theorem colorConstraintPoly_numeric (lower : List Bool)
    [Fact (Irreducible (BinaryPolynomial.modulus lower))]
    (hcap : 2049 ≤ 2 ^ lower.length) :
    colorConstraintPoly booleanRuleColorProblem
      (booleanRuleTheoremFieldCode (BinaryPolynomial.modulus lower)
        lower.length hcap)
      (booleanRuleProofFieldCode (BinaryPolynomial.modulus lower)
        lower.length hcap) =
    ∑ w : Fin 2049 × Fin 4 × Fin 4 × Fin 4,
      booleanRuleColorSummand lower hcap (colorQuadCodeEquiv.symm w) := by
  classical
  change (∑ w, booleanRuleColorSummand lower hcap w) = _
  exact (Equiv.sum_comp colorQuadCodeEquiv.symm
    (booleanRuleColorSummand lower hcap)).symm

end
end PCP.HarshaSudan
