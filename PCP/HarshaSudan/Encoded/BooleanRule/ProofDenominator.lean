import PCP.HarshaSudan.Encoded.BooleanRule.Denominator

/-! # Lagrange denominator for the four proof colors

`encodedProofColorDenominator` computes, for a proof color `s` given by its 12-bit code, the
Lagrange denominator `∏_{u ≠ s} (e(s) - e(u))` over the field codes `e` of the four proof colors,
by the fixed fold `colorDenomFold` over the ranks `0, …, 3`; the field values themselves are not
an input of the program. `encodedProofColorDenominatorInverse` returns its inverse, the scalar
of each proof-color Lagrange delta in `φ₁` (`encodedProofColorDenominatorInverse_paper`). -/

namespace PCP.HarshaSudan
section

open BinaryPolynomial UniqueGames.DKKMS

/-- The proof-color Lagrange denominator on input `wirePair lower sCode`: the product over the ranks
`i < 4` of `e(sCode) - e(i)`, the factor of the rank equal to `sCode` omitted. -/
def encodedProofColorDenominator (z : List Bool) : List Bool :=
  wirePairSuffix (colorDenomFold (List.range 4) (wirePair z [true]))

theorem encodedProofColorDenominator_prod_range (lower sCode : List Bool) :
    AdjoinRoot.mk (modulus lower)
      (decode (encodedProofColorDenominator (wirePair lower sCode))) =
    ∏ i ∈ Finset.range 4, colorDenomTerm lower sCode i := by
  have h := colorDenomFold_reflect (List.range 4) lower sCode [true]
  have hone : AdjoinRoot.mk (modulus lower) (decode [true]) = 1 := by
    simp [decode, bit]
  rw [hone, one_mul] at h
  have hlist := List.prod_toFinset (colorDenomTerm lower sCode)
    (List.nodup_range (n := 4))
  rw [← hlist] at h
  simpa only [encodedProofColorDenominator, List.toFinset_range] using h

/-- Every rank in `Fin 4` is the code of some proof color. -/
theorem booleanRuleProofCode_surjective :
    ∀ i : Fin 4, ∃ t : BooleanRuleProofColor,
      booleanRuleProofCode t = i.val := by
  let f : BooleanRuleProofColor → Fin 4 :=
    fun t => ⟨booleanRuleProofCode t, booleanRuleProofCode_lt t⟩
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro a b h
      exact booleanRuleProofCode_injective (congrArg Fin.val h)
    · simp
  intro i
  obtain ⟨t, ht⟩ := hf.2 i
  exact ⟨t, congrArg Fin.val ht⟩

theorem proofCode_image :
    Finset.image booleanRuleProofCode Finset.univ = Finset.range 4 := by
  ext i
  constructor
  · intro hi
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (booleanRuleProofCode_lt t)
  · intro hi
    obtain ⟨t, ht⟩ := booleanRuleProofCode_surjective
      ⟨i, Finset.mem_range.mp hi⟩
    exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩

theorem proofColorDenomTerm_selected (lower : List Bool)
    (he : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length)
    (s : BooleanRuleProofColor) (i : ℕ) (hi : i < 4) :
    colorDenomTerm lower (Cslib.BitString.lowBits 12 (booleanRuleProofCode s)) i =
      if i = booleanRuleProofCode s then 1 else
        booleanRuleProofFieldCode (modulus lower) lower.length hcap s -
          numericColorValue lower i := by
  have hs12 : booleanRuleProofCode s < 2 ^ 12 := by
    have h := booleanRuleProofCode_lt s
    have hp : 2 ^ 12 = 4096 := by decide
    omega
  have hi12 : i < 2 ^ 12 := by
    have hp : 2 ^ 12 = 4096 := by decide
    omega
  have hiff := bits12_eq_iff hs12 hi12
  unfold colorDenomTerm
  by_cases h : i = booleanRuleProofCode s
  · simp [h, hiff.mpr h.symm]
  · have hne : ¬Cslib.BitString.lowBits 12 (booleanRuleProofCode s) =
        Cslib.BitString.lowBits 12 i := by
      intro heq
      exact h (hiff.mp heq).symm
    simp only [hne, ↓reduceIte, h]
    have hs := encodedProofFieldWord lower he hcap s
    rw [hs]
    rfl

theorem numericColorValue_proofCode (lower : List Bool)
    (he : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length)
    (t : BooleanRuleProofColor) :
    numericColorValue lower (booleanRuleProofCode t) =
      booleanRuleProofFieldCode (modulus lower) lower.length hcap t := by
  rw [numericColorValue, encodedProofFieldWord lower he hcap t]
  rfl

theorem encodedProofColorDenominator_numeric (lower : List Bool)
    (he : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length)
    (s : BooleanRuleProofColor) :
    AdjoinRoot.mk (modulus lower)
      (decode (encodedProofColorDenominator
        (wirePair lower (Cslib.BitString.lowBits 12 (booleanRuleProofCode s))))) =
    ∏ i ∈ (Finset.range 4).erase (booleanRuleProofCode s),
      (booleanRuleProofFieldCode (modulus lower) lower.length hcap s -
        numericColorValue lower i) := by
  rw [encodedProofColorDenominator_prod_range]
  calc
    (∏ i ∈ Finset.range 4,
      colorDenomTerm lower (Cslib.BitString.lowBits 12 (booleanRuleProofCode s)) i) =
        ∏ i ∈ Finset.range 4,
          (if i = booleanRuleProofCode s then 1 else
            booleanRuleProofFieldCode (modulus lower) lower.length hcap s -
              numericColorValue lower i) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact proofColorDenomTerm_selected lower he hcap s i
        (Finset.mem_range.mp hi)
    _ = ∏ i ∈ (Finset.range 4).erase (booleanRuleProofCode s),
          (booleanRuleProofFieldCode (modulus lower) lower.length hcap s -
            numericColorValue lower i) := by
      rw [Finset.prod_ite]
      simp only [Finset.prod_const_one, one_mul]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
      tauto

/-- For a proof color `s`, the computed denominator is the Lagrange denominator
`∏_{u ∈ C₂, u ≠ e(s)} (e(s) - u)` over the field codes of the proof colors. -/
theorem encodedProofColorDenominator_paper (lower : List Bool)
    (he : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length)
    (hmonic : (modulus lower).Monic)
    (hdegree : (modulus lower).natDegree = lower.length)
    (s : BooleanRuleProofColor) :
    AdjoinRoot.mk (modulus lower)
      (decode (encodedProofColorDenominator
        (wirePair lower (Cslib.BitString.lowBits 12 (booleanRuleProofCode s))))) =
    ∏ u ∈ (Finset.image
      (booleanRuleProofFieldCode (modulus lower) lower.length hcap)
        Finset.univ).erase
      (booleanRuleProofFieldCode (modulus lower) lower.length hcap s),
      (booleanRuleProofFieldCode (modulus lower) lower.length hcap s - u) := by
  classical
  let e := booleanRuleProofFieldCode (modulus lower) lower.length hcap
  have hcodeInj := booleanRuleProofCode_injective
  have heInj := booleanRuleProofFieldCode_injective (modulus lower)
    lower.length hmonic hdegree hcap
  rw [encodedProofColorDenominator_numeric lower he hcap s]
  have hcimg : (Finset.range 4).erase (booleanRuleProofCode s) =
      Finset.image booleanRuleProofCode (Finset.univ.erase s) := by
    rw [Finset.image_erase hcodeInj, proofCode_image]
  rw [hcimg, Finset.prod_image (fun _ _ _ _ h => hcodeInj h)]
  simp only [numericColorValue_proofCode lower he hcap]
  have heimg : (Finset.image e Finset.univ).erase (e s) =
      Finset.image e (Finset.univ.erase s) :=
    (Finset.image_erase heInj Finset.univ s).symm
  rw [heimg, Finset.prod_image (fun _ _ _ _ h => heInj h)]

/-- The inverse of the proof-color Lagrange denominator, computed with `frontierModularInverse`
modulo `modulus lower`. -/
def encodedProofColorDenominatorInverse (z : List Bool) : List Bool :=
  frontierModularInverse (wirePairPrefix z) (encodedProofColorDenominator z)

/-- Over an irreducible modulus, the output is the inverse of the Lagrange denominator of the proof
color `s`, the scalar of its Lagrange delta in the rule polynomial `φ₁`. -/
theorem encodedProofColorDenominatorInverse_paper (lower : List Bool)
    (he : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length)
    (hmonic : (modulus lower).Monic)
    (hdegree : (modulus lower).natDegree = lower.length)
    [Fact (Irreducible (modulus lower))]
    (s : BooleanRuleProofColor) :
    AdjoinRoot.mk (modulus lower)
      (decode (encodedProofColorDenominatorInverse
        (wirePair lower (Cslib.BitString.lowBits 12 (booleanRuleProofCode s))))) =
    (∏ u ∈ (Finset.image
      (booleanRuleProofFieldCode (modulus lower) lower.length hcap)
        Finset.univ).erase
      (booleanRuleProofFieldCode (modulus lower) lower.length hcap s),
      (booleanRuleProofFieldCode (modulus lower) lower.length hcap s - u))⁻¹ := by
  classical
  have hprod := encodedProofColorDenominator_paper lower he hcap hmonic hdegree s
  have hne : AdjoinRoot.mk (modulus lower)
      (decode (encodedProofColorDenominator
        (wirePair lower (Cslib.BitString.lowBits 12 (booleanRuleProofCode s))))) ≠ 0 := by
    rw [hprod]
    apply Finset.prod_ne_zero_iff.mpr
    intro u hu
    exact sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase hu))
  have hinv := frontierModularInverse_reflect lower
    (encodedProofColorDenominator
      (wirePair lower (Cslib.BitString.lowBits 12 (booleanRuleProofCode s))))
    (by omega) hne
  simpa only [encodedProofColorDenominatorInverse, wirePairPrefix_wirePair,
    hprod] using hinv

end
end PCP.HarshaSudan
