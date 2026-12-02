import PCP.HarshaSudan.Encoded.BooleanRule.DeltaFactor
import PCP.HarshaSudan.Encoded.BinaryField.FrontierArithmetic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import CslibFrontier.Foundations.Data.BitString.List.LowBits

/-! # Lagrange denominator for the Boolean rule theorem colors

In Proposition 23 of Harsha–Sudan, *Small PCPs with low query complexity*, the Lagrange delta
`lagrangeDelta S s` for the image `S` of the 2049 theorem colors (`BooleanRuleTheoremColor`) in a
binary field has the scalar factor `(∏_{u ∈ S \ {s}} (s - u))⁻¹`. This file gives polynomial-time
programs computing that product and its inverse in `𝔽₂[X]/(modulus lower)`. The product program
scans the numeric color codes `0, …, 2048` (`booleanRuleTheoremCode`), skips the code of `s`, and
otherwise multiplies in the factor `s - u`.

## Main results

* `encodedTheoremColorDenominator_paper`: the product program outputs `∏_{u ∈ S \ {s}} (s - u)`.
* `encodedTheoremColorDenominatorInverse_paper`: when `modulus lower` is irreducible, the inverse
  program outputs `(∏_{u ∈ S \ {s}} (s - u))⁻¹`.
-/

namespace PCP.HarshaSudan
section

open BinaryPolynomial UniqueGames.DKKMS

set_option maxRecDepth 8192

/-- One step of the denominator scan, at numeric code `i`. The state is
`wirePair (wirePair lower sCode) acc`. If `sCode` is the 12-bit word of `i`, the accumulator is unchanged;
otherwise it is multiplied modulo `modulus lower` by the difference of the field words of `sCode`
and of `i` (`encodedColorDeltaFactor`). -/
def colorDenomStep (i : ℕ) (z : List Bool) : List Bool :=
  let control := wirePairPrefix z
  let lower := wirePairPrefix control
  let sCode := wirePairSuffix control
  let acc := wirePairSuffix z
  let iCode := Cslib.BitString.lowBits 12 i
  let factor := encodedColorDeltaFactor (wirePair lower (wirePair sCode iCode))
  let product := frontierGraphModularMul lower acc factor
  wirePair control (if sCode = iCode then acc else product)

/-- The field factor contributed by code `i`: `1` when `sCode` is the 12-bit word of `i` (the
selected code is skipped, as in `Finset.erase`), and otherwise the difference of the field
elements encoded by `sCode` and by `i`. -/
noncomputable def colorDenomTerm (lower sCode : List Bool) (i : ℕ) :
    AdjoinRoot (modulus lower) :=
  if sCode = Cslib.BitString.lowBits 12 i then 1 else
    AdjoinRoot.mk (modulus lower)
      (decode (encodedColorFieldWord (wirePair lower sCode))) -
    AdjoinRoot.mk (modulus lower)
      (decode (encodedColorFieldWord (wirePair lower (Cslib.BitString.lowBits 12 i))))

theorem colorDenomStep_reflect (lower sCode acc : List Bool) (i : ℕ) :
    AdjoinRoot.mk (modulus lower)
      (decode (wirePairSuffix (colorDenomStep i (wirePair (wirePair lower sCode) acc)))) =
      AdjoinRoot.mk (modulus lower) (decode acc) *
        colorDenomTerm lower sCode i := by
  by_cases heq : sCode = Cslib.BitString.lowBits 12 i
  · simp only [colorDenomStep, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
      ite_eq_left heq, colorDenomTerm, mul_one]
  · simp only [colorDenomStep, wirePairPrefix_wirePair, wirePairSuffix_wirePair, ite_eq_right heq]
    rw [frontierGraphModularMul_reflect, encodedColorDeltaFactor_reflect]
    simp [colorDenomTerm, heq]

/-- The scan of `colorDenomStep` over the codes in `indices`. The control part
`wirePair lower sCode` of the state is left unchanged. -/
def colorDenomFold (indices : List ℕ) (z : List Bool) : List Bool :=
  indices.foldl (fun state i => colorDenomStep i state) z

/-- Decoded in `𝔽₂[X]/(modulus lower)`, the accumulator after the scan equals the initial
accumulator times the product of `colorDenomTerm lower sCode i` over `i ∈ indices`. -/
theorem colorDenomFold_reflect (indices : List ℕ)
    (lower sCode acc : List Bool) :
    AdjoinRoot.mk (modulus lower)
      (decode (wirePairSuffix
        (colorDenomFold indices (wirePair (wirePair lower sCode) acc)))) =
      AdjoinRoot.mk (modulus lower) (decode acc) *
        (indices.map (colorDenomTerm lower sCode)).prod := by
  induction indices generalizing acc with
  | nil =>
    simp [colorDenomFold]
  | cons i is ih =>
    let next := colorDenomStep i (wirePair (wirePair lower sCode) acc)
    have hstep := colorDenomStep_reflect lower sCode acc i
    have hrest := ih (wirePairSuffix next)
    have hstate : wirePair (wirePair lower sCode) (wirePairSuffix next) = next := by
      simp [next, colorDenomStep]
    rw [hstate] at hrest
    simp only [colorDenomFold, List.foldl_cons] at hrest ⊢
    change AdjoinRoot.mk (modulus lower)
      (decode (wirePairSuffix (List.foldl (fun state i => colorDenomStep i state)
        next is))) = _
    rw [hrest, hstep]
    simp only [List.map_cons, List.prod_cons]
    ring

/-- The Lagrange denominator program. On input `wirePair lower sCode`, with `sCode` a 12-bit color code,
it scans the codes `0, …, 2048` starting from the accumulator `1` and returns the accumulator. -/
def encodedTheoremColorDenominator (z : List Bool) : List Bool :=
  wirePairSuffix (colorDenomFold (List.range 2049) (wirePair z [true]))

/-- Decoded, the output of `encodedTheoremColorDenominator` is the product of the factors
`colorDenomTerm lower sCode i` over `i < 2049`. -/
theorem encodedTheoremColorDenominator_reflect (lower sCode : List Bool) :
    AdjoinRoot.mk (modulus lower)
      (decode (encodedTheoremColorDenominator (wirePair lower sCode))) =
    ((List.range 2049).map (colorDenomTerm lower sCode)).prod := by
  have h := colorDenomFold_reflect (List.range 2049) lower sCode [true]
  have hone : AdjoinRoot.mk (modulus lower) (decode [true]) = 1 := by
    simp [decode, bit]
  rw [hone, one_mul] at h
  exact h

theorem encodedTheoremColorDenominator_prod_range (lower sCode : List Bool) :
    AdjoinRoot.mk (modulus lower)
      (decode (encodedTheoremColorDenominator (wirePair lower sCode))) =
    ∏ i ∈ Finset.range 2049, colorDenomTerm lower sCode i := by
  rw [encodedTheoremColorDenominator_reflect]
  have h := List.prod_toFinset (colorDenomTerm lower sCode)
    (List.nodup_range (n := 2049))
  simpa only [List.toFinset_range] using h.symm

/-- Every `i < 2049` is the numeric code `booleanRuleTheoremCode t` of some theorem color `t`. -/
theorem booleanRuleTheoremCode_surjective :
    ∀ i : Fin 2049, ∃ t : BooleanRuleTheoremColor,
      booleanRuleTheoremCode t = i.val := by
  let f : BooleanRuleTheoremColor → Fin 2049 :=
    fun t => ⟨booleanRuleTheoremCode t, booleanRuleTheoremCode_lt t⟩
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro a b h
      exact booleanRuleTheoremCode_injective (congrArg Fin.val h)
    · simp
  intro i
  obtain ⟨t, ht⟩ := hf.2 i
  exact ⟨t, congrArg Fin.val ht⟩

theorem theoremCode_image :
    Finset.image booleanRuleTheoremCode Finset.univ = Finset.range 2049 := by
  ext i
  constructor
  · intro hi
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (booleanRuleTheoremCode_lt t)
  · intro hi
    obtain ⟨t, ht⟩ := booleanRuleTheoremCode_surjective
      ⟨i, Finset.mem_range.mp hi⟩
    exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩

theorem bits12_eq_iff {a b : ℕ} (ha : a < 2 ^ 12) (hb : b < 2 ^ 12) :
    Cslib.BitString.lowBits 12 a = Cslib.BitString.lowBits 12 b ↔ a = b := by
  constructor
  · intro h
    exact Cslib.BitString.lowBits_injective_of_lt ha hb h
  · exact congrArg _

/-- The field element of `𝔽₂[X]/(modulus lower)` encoded by the 12-bit word of the number `i`. -/
noncomputable def numericColorValue (lower : List Bool) (i : ℕ) :
    AdjoinRoot (modulus lower) :=
  AdjoinRoot.mk (modulus lower)
    (decode (encodedColorFieldWord (wirePair lower (Cslib.BitString.lowBits 12 i))))


theorem colorDenomTerm_selected (lower : List Bool)
    (he : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length)
    (s : BooleanRuleTheoremColor) (i : ℕ) (hi : i < 2049) :
    colorDenomTerm lower (Cslib.BitString.lowBits 12 (booleanRuleTheoremCode s)) i =
      if i = booleanRuleTheoremCode s then 1 else
        booleanRuleTheoremFieldCode (modulus lower) lower.length hcap s -
          numericColorValue lower i := by
  have hs12 : booleanRuleTheoremCode s < 2 ^ 12 := by
    have h := booleanRuleTheoremCode_lt s
    have hp : 2 ^ 12 = 4096 := by decide
    omega
  have hi12 : i < 2 ^ 12 := by
    have hp : 2 ^ 12 = 4096 := by decide
    omega
  have hiff := bits12_eq_iff hs12 hi12
  unfold colorDenomTerm
  by_cases h : i = booleanRuleTheoremCode s
  · simp [h, hiff.mpr h.symm]
  · have hne : ¬Cslib.BitString.lowBits 12 (booleanRuleTheoremCode s) =
        Cslib.BitString.lowBits 12 i := by
      intro heq
      exact h (hiff.mp heq).symm
    simp only [hne, ↓reduceIte, h]
    have hs := encodedTheoremFieldWord lower he hcap s
    rw [hs]
    rfl

theorem numericColorValue_theoremCode (lower : List Bool)
    (he : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length)
    (t : BooleanRuleTheoremColor) :
    numericColorValue lower (booleanRuleTheoremCode t) =
      booleanRuleTheoremFieldCode (modulus lower) lower.length hcap t := by
  rw [numericColorValue, encodedTheoremFieldWord lower he hcap t]
  rfl

/-- On the code of a color `s`, the decoded output is the product over
`i ∈ {0, …, 2048} \ {booleanRuleTheoremCode s}` of `s - numericColorValue lower i`, where `s` is
embedded by `booleanRuleTheoremFieldCode`. -/
theorem encodedTheoremColorDenominator_numeric (lower : List Bool)
    (he : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length)
    (s : BooleanRuleTheoremColor) :
    AdjoinRoot.mk (modulus lower)
      (decode (encodedTheoremColorDenominator
        (wirePair lower (Cslib.BitString.lowBits 12 (booleanRuleTheoremCode s))))) =
    ∏ i ∈ (Finset.range 2049).erase (booleanRuleTheoremCode s),
      (booleanRuleTheoremFieldCode (modulus lower) lower.length hcap s -
        numericColorValue lower i) := by
  rw [encodedTheoremColorDenominator_prod_range]
  calc
    (∏ i ∈ Finset.range 2049,
      colorDenomTerm lower (Cslib.BitString.lowBits 12 (booleanRuleTheoremCode s)) i) =
        ∏ i ∈ Finset.range 2049,
          (if i = booleanRuleTheoremCode s then 1 else
            booleanRuleTheoremFieldCode (modulus lower) lower.length hcap s -
              numericColorValue lower i) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact colorDenomTerm_selected lower he hcap s i
        (Finset.mem_range.mp hi)
    _ = ∏ i ∈ (Finset.range 2049).erase (booleanRuleTheoremCode s),
          (booleanRuleTheoremFieldCode (modulus lower) lower.length hcap s -
            numericColorValue lower i) := by
      rw [Finset.prod_ite]
      simp only [Finset.prod_const_one, one_mul]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
      tauto

/-- If `modulus lower` is monic of degree `lower.length ≥ 12` and `2049 ≤ 2 ^ lower.length`, the
decoded output on the code of `s` is the Lagrange denominator `∏_{u ∈ S \ {s}} (s - u)` of
`lagrangeDelta S s`, where `S` is the image of the theorem-color embedding
`booleanRuleTheoremFieldCode`. -/
theorem encodedTheoremColorDenominator_paper (lower : List Bool)
    (he : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length)
    (hmonic : (modulus lower).Monic)
    (hdegree : (modulus lower).natDegree = lower.length)
    (s : BooleanRuleTheoremColor) :
    AdjoinRoot.mk (modulus lower)
      (decode (encodedTheoremColorDenominator
        (wirePair lower (Cslib.BitString.lowBits 12 (booleanRuleTheoremCode s))))) =
    ∏ u ∈ (Finset.image
      (booleanRuleTheoremFieldCode (modulus lower) lower.length hcap)
        Finset.univ).erase
      (booleanRuleTheoremFieldCode (modulus lower) lower.length hcap s),
      (booleanRuleTheoremFieldCode (modulus lower) lower.length hcap s - u) := by
  classical
  let e := booleanRuleTheoremFieldCode (modulus lower) lower.length hcap
  have hcodeInj := booleanRuleTheoremCode_injective
  have heInj := booleanRuleTheoremFieldCode_injective (modulus lower)
    lower.length hmonic hdegree hcap
  rw [encodedTheoremColorDenominator_numeric lower he hcap s]
  have hcimg : (Finset.range 2049).erase (booleanRuleTheoremCode s) =
      Finset.image booleanRuleTheoremCode (Finset.univ.erase s) := by
    rw [Finset.image_erase hcodeInj, theoremCode_image]
  rw [hcimg, Finset.prod_image (fun _ _ _ _ h => hcodeInj h)]
  simp only [numericColorValue_theoremCode lower he hcap]
  have heimg : (Finset.image e Finset.univ).erase (e s) =
      Finset.image e (Finset.univ.erase s) :=
    (Finset.image_erase heInj Finset.univ s).symm
  rw [heimg, Finset.prod_image (fun _ _ _ _ h => heInj h)]

/-- The inverse of the Lagrange denominator: `frontierModularInverse` applied to `lower` and the
output of `encodedTheoremColorDenominator`. -/
def encodedTheoremColorDenominatorInverse (z : List Bool) : List Bool :=
  frontierModularInverse (wirePairPrefix z) (encodedTheoremColorDenominator z)

/-- Under the hypotheses of `encodedTheoremColorDenominator_paper` and irreducibility of
`modulus lower`, the inverse program outputs `(∏_{u ∈ S \ {s}} (s - u))⁻¹`, the scalar of
`lagrangeDelta S s`. The product is nonzero because the color embedding is injective. -/
theorem encodedTheoremColorDenominatorInverse_paper (lower : List Bool)
    (he : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length)
    (hmonic : (modulus lower).Monic)
    (hdegree : (modulus lower).natDegree = lower.length)
    [Fact (Irreducible (modulus lower))]
    (s : BooleanRuleTheoremColor) :
    AdjoinRoot.mk (modulus lower)
      (decode (encodedTheoremColorDenominatorInverse
        (wirePair lower (Cslib.BitString.lowBits 12 (booleanRuleTheoremCode s))))) =
    (∏ u ∈ (Finset.image
      (booleanRuleTheoremFieldCode (modulus lower) lower.length hcap)
        Finset.univ).erase
      (booleanRuleTheoremFieldCode (modulus lower) lower.length hcap s),
      (booleanRuleTheoremFieldCode (modulus lower) lower.length hcap s - u))⁻¹ := by
  classical
  have hprod := encodedTheoremColorDenominator_paper lower he hcap hmonic hdegree s
  have hne : AdjoinRoot.mk (modulus lower)
      (decode (encodedTheoremColorDenominator
        (wirePair lower (Cslib.BitString.lowBits 12 (booleanRuleTheoremCode s))))) ≠ 0 := by
    rw [hprod]
    apply Finset.prod_ne_zero_iff.mpr
    intro u hu
    exact sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase hu))
  have hinv := frontierModularInverse_reflect lower
    (encodedTheoremColorDenominator
      (wirePair lower (Cslib.BitString.lowBits 12 (booleanRuleTheoremCode s))))
    (by omega) hne
  simpa only [encodedTheoremColorDenominatorInverse, wirePairPrefix_wirePair,
    hprod] using hinv

end
end PCP.HarshaSudan
