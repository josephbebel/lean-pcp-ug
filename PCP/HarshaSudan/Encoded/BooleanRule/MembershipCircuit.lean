import PCP.HarshaSudan.Encoded.BooleanRule.CircuitCode

/-! # Circuits for the color-membership polynomials `φ₃` and `φ₄`

The membership tests `φ₃ = ∏_{c ∈ C₂} (X - c)` (proof colors) and `φ₄ = ∏_{c ∈ C₁} (X - c)`
(theorem colors) of the proof of Proposition 23 of Harsha–Sudan, as product circuits over the
seven variables of the `AP'` rule: `φ₃` in variable `1` and `φ₄` in variable `0`
(`colorMembershipCircuit_proofColor`, `colorMembershipCircuit_theoremColor`). -/

namespace PCP.HarshaSudan
section

open PCP.BGHSV05 BinaryPolynomial UniqueGames.DKKMS

/-- The factor `X_i - c_j`, where `c_j` is the field element emitted for the color of numeric rank
`j` (subtraction is addition in characteristic two). -/
def colorMembershipFactor (lower : List Bool) (j : ℕ) (i : Fin 7) :
    ColorWordCircuit 7 :=
  .add (.var i)
    (.const (encodedColorFieldWord (UniqueGames.DKKMS.wirePair lower (Cslib.BitString.lowBits 12 j))))

theorem colorMembershipFactor_poly (lower : List Bool) (j : ℕ)
    (i : Fin 7) :
    ((colorMembershipFactor lower j i).toField lower).poly =
      MvPolynomial.X i - MvPolynomial.C (numericColorValue lower j) := by
  simp only [colorMembershipFactor, ColorWordCircuit.toField,
    AlgCircuit.poly, AlgCircuit.toPoly, numericColorValue, sub_eq_add_neg]
  rw [← map_neg, neg_quotientWord_eq]

/-- The product circuit `∏_{j < N} (X_i - c_j)` over the first `N` color ranks. -/
def colorMembershipCircuit (lower : List Bool) (N : ℕ)
    (i : Fin 7) : ColorWordCircuit 7 :=
  ColorWordCircuit.listProduct
    ((List.range N).map (fun j => colorMembershipFactor lower j i))

theorem colorMembershipCircuit_poly_range (lower : List Bool)
    (N : ℕ) (i : Fin 7) :
    ((colorMembershipCircuit lower N i).toField lower).poly =
      ∏ j ∈ Finset.range N,
        (MvPolynomial.X i - MvPolynomial.C (numericColorValue lower j)) := by
  rw [colorMembershipCircuit, ColorWordCircuit.listProduct_poly]
  have hlist := List.prod_toFinset
    (fun j => MvPolynomial.X i - MvPolynomial.C (numericColorValue lower j))
    (List.nodup_range (n := N))
  rw [List.toFinset_range] at hlist
  rw [hlist]
  apply congrArg List.prod
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  exact colorMembershipFactor_poly lower j i

/-- With `N = 4` in variable `1`, the circuit computes the proof-color membership polynomial
`φ₃`. -/
theorem colorMembershipCircuit_proofColor (lower : List Bool)
    (he : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length)
    [Fact (Irreducible (modulus lower))] :
    ((colorMembershipCircuit lower 4 1).toField lower).poly =
      MvPolynomial.rename (![1] : Fin 1 → Fin 7)
        (membershipPoly
          (booleanRuleProofFieldCode (modulus lower) lower.length hcap)
          (0 : Fin 1)) := by
  classical
  have hcodeInj := booleanRuleProofCode_injective
  rw [colorMembershipCircuit_poly_range]
  rw [← proofCode_image,
    Finset.prod_image (fun _ _ _ _ h => hcodeInj h)]
  simp only [numericColorValue_proofCode lower he hcap]
  simp [membershipPoly]

/-- With `N = 2049` in variable `0`, the circuit computes the theorem-color membership polynomial
`φ₄`. -/
theorem colorMembershipCircuit_theoremColor (lower : List Bool)
    (he : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length)
    [Fact (Irreducible (modulus lower))] :
    ((colorMembershipCircuit lower 2049 0).toField lower).poly =
      MvPolynomial.rename (![0] : Fin 1 → Fin 7)
        (membershipPoly
          (booleanRuleTheoremFieldCode (modulus lower) lower.length hcap)
          (0 : Fin 1)) := by
  classical
  have hcodeInj := booleanRuleTheoremCode_injective
  rw [colorMembershipCircuit_poly_range]
  rw [← theoremCode_image,
    Finset.prod_image (fun _ _ _ _ h => hcodeInj h)]
  simp only [numericColorValue_theoremCode lower he hcap]
  simp [membershipPoly]

end
end PCP.HarshaSudan
