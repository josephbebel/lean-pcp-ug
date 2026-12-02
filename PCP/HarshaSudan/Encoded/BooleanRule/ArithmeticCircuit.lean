import PCP.HarshaSudan.Encoded.BooleanRule.ColorDecode
import PCP.HarshaSudan.Encoded.BooleanRule.ColorTable
import PCP.HarshaSudan.Encoded.Psi.FrontierCircuit
import PCP.HarshaSudan.Encoded.BooleanRule.ProofDenominator
import PCP.BGHSV05.Arithmetization
import CslibFrontier.Foundations.Data.BitString.List.LowBits

/-! # An arithmetic circuit for the color constraint polynomial `φ₁`

`ColorWordCircuit n` is the syntax of arithmetic circuits in `n` variables whose constants are
coefficient words; `toField lower` interprets it as an `AlgCircuit` over the quotient field
`AdjoinRoot (modulus lower)`. The circuit `colorConstraintWordCircuit lower` writes out the
interpolation polynomial `φ₁ = colorConstraintPoly` of the fixed problem
`booleanRuleColorProblem` as a sum over all `2049 · 4³ = 131136` color tuples of an indicator times
four Lagrange factors. `colorConstraintWordCircuit_poly` shows that it computes `φ₁`, and
`colorConstraintWordCircuit_size_le` bounds its size by a constant. -/

namespace PCP.HarshaSudan
section

open PCP.BGHSV05 BinaryPolynomial UniqueGames.DKKMS

namespace ColorWordCircuit

/-- The number of nodes of a circuit (variables and constants count as one). -/
def size : {n : ℕ} → ColorWordCircuit n → ℕ
  | _, .var _ => 1
  | _, .const _ => 1
  | _, .add a b => size a + size b + 1
  | _, .mul a b => size a + size b + 1

/-- The circuit over the quotient field `AdjoinRoot (modulus lower)` obtained by reading each
constant word `w` as the residue of `decode w`. -/
noncomputable def toField (lower : List Bool) : {n : ℕ} →
    ColorWordCircuit n → AlgCircuit (AdjoinRoot (modulus lower)) n
  | _, .var i => .var i
  | _, .const w => .const (AdjoinRoot.mk (modulus lower) (decode w))
  | _, .add a b => .add (toField lower a) (toField lower b)
  | _, .mul a b => .mul (toField lower a) (toField lower b)

theorem toField_size (lower : List Bool) {n : ℕ}
    (c : ColorWordCircuit n) : (c.toField lower).size = c.size := by
  induction c with
  | var i => simp [toField, size, AlgCircuit.size]
  | const w => simp [toField, size, AlgCircuit.size]
  | add a b iha ihb => simp [toField, size, AlgCircuit.size, iha, ihb]
  | mul a b iha ihb => simp [toField, size, AlgCircuit.size, iha, ihb]

theorem listProduct_size_le {n : ℕ} (cs : List (ColorWordCircuit n))
    (S : ℕ) (h : ∀ c ∈ cs, c.size ≤ S) :
    (listProduct cs).size ≤ 1 + cs.length * (S + 1) := by
  induction cs with
  | nil => simp [listProduct, size]
  | cons c cs ih =>
      have hc := h c (by simp)
      have hcs : ∀ d ∈ cs, d.size ≤ S := by
        intro d hd
        exact h d (by simp [hd])
      have ht := ih hcs
      simp only [listProduct, size, List.length_cons, Nat.succ_mul]
      omega

theorem listProduct_poly (lower : List Bool) {n : ℕ}
    (cs : List (ColorWordCircuit n)) :
    ((listProduct cs).toField lower).poly =
      (cs.map fun c => (c.toField lower).poly).prod := by
  induction cs with
  | nil =>
    simp [listProduct, toField, AlgCircuit.poly, AlgCircuit.toPoly,
      decode, bit]
  | cons c cs ih =>
    dsimp only [AlgCircuit.poly] at ih
    simp only [listProduct, toField, AlgCircuit.poly,
      AlgCircuit.toPoly, List.map_cons, List.prod_cons]
    rw [ih]

/-- The sum of a list of circuits, right-nested, with `0` for the empty list. -/
def listSum {n : ℕ} : List (ColorWordCircuit n) → ColorWordCircuit n
  | [] => .const [false]
  | c :: cs => .add c (listSum cs)

theorem listSum_size_le {n : ℕ} (cs : List (ColorWordCircuit n))
    (S : ℕ) (h : ∀ c ∈ cs, c.size ≤ S) :
    (listSum cs).size ≤ 1 + cs.length * (S + 1) := by
  induction cs with
  | nil => simp [listSum, size]
  | cons c cs ih =>
      have hc := h c (by simp)
      have hcs : ∀ d ∈ cs, d.size ≤ S := by
        intro d hd
        exact h d (by simp [hd])
      have ht := ih hcs
      simp only [listSum, size, List.length_cons, Nat.succ_mul]
      omega

theorem listSum_poly (lower : List Bool) {n : ℕ}
    (cs : List (ColorWordCircuit n)) :
    ((listSum cs).toField lower).poly =
      (cs.map fun c => (c.toField lower).poly).sum := by
  induction cs with
  | nil =>
    simp [listSum, toField, AlgCircuit.poly, AlgCircuit.toPoly,
      decode, bit]
  | cons c cs ih =>
    dsimp only [AlgCircuit.poly] at ih
    simp only [listSum, toField, AlgCircuit.poly,
      AlgCircuit.toPoly, List.map_cons, List.sum_cons]
    rw [ih]

end ColorWordCircuit

theorem neg_quotientWord_eq (lower : List Bool) (p : Polynomial (ZMod 2)) :
    -(AdjoinRoot.mk (modulus lower) p) = AdjoinRoot.mk (modulus lower) p := by
  rw [← map_neg]
  congr 1
  have htwo : (2 : Polynomial (ZMod 2)) = 0 :=
    CharP.cast_eq_zero (Polynomial (ZMod 2)) 2
  have hp : p + p = 0 := by
    rw [← two_mul, htwo, zero_mul]
  exact (eq_neg_iff_add_eq_zero.mpr hp).symm

/-- One numerator factor `X_i - c_j` of a Lagrange delta, where `c_j` is the field element emitted
for the color of numeric rank `j` (subtraction is addition in characteristic two). -/
def colorNumeratorFactor (lower : List Bool) (j : ℕ) (i : Fin 4) :
    ColorWordCircuit 4 :=
  .add (.var i)
    (.const (encodedColorFieldWord (UniqueGames.DKKMS.wirePair lower (Cslib.BitString.lowBits 12 j))))

theorem colorNumeratorFactor_size (lower : List Bool) (j : ℕ) (i : Fin 4) :
    (colorNumeratorFactor lower j i).size = 3 := by
  simp [colorNumeratorFactor, ColorWordCircuit.size]

theorem colorNumeratorFactor_poly (lower : List Bool) (j : ℕ)
    (i : Fin 4) :
    ((colorNumeratorFactor lower j i).toField lower).poly =
      MvPolynomial.X i - MvPolynomial.C (numericColorValue lower j) := by
  simp only [colorNumeratorFactor, ColorWordCircuit.toField, AlgCircuit.poly,
    AlgCircuit.toPoly, numericColorValue, sub_eq_add_neg]
  rw [← map_neg, neg_quotientWord_eq]

/-- The product of the numerator factors `X_i - c_j` over the ranks `j` in `indices` whose
12-bit code differs from `sCode`, in the order of `indices`. The reciprocal denominator is
multiplied in separately. -/
def colorNumeratorProduct (lower : List Bool) (sCode : List Bool)
    (indices : List ℕ) (i : Fin 4) : ColorWordCircuit 4 :=
  ColorWordCircuit.listProduct
    ((indices.filter fun j => sCode != Cslib.BitString.lowBits 12 j).map
      (fun j => colorNumeratorFactor lower j i))

theorem colorNumeratorProduct_size_le (lower sCode : List Bool)
    (indices : List ℕ) (i : Fin 4) :
    (colorNumeratorProduct lower sCode indices i).size ≤
      1 + 4 * indices.length := by
  let js := indices.filter fun j => sCode != Cslib.BitString.lowBits 12 j
  have hleaf : ∀ c ∈ js.map (fun j => colorNumeratorFactor lower j i),
      c.size ≤ 3 := by
    intro c hc
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
    rw [colorNumeratorFactor_size]
  have h := ColorWordCircuit.listProduct_size_le
    (js.map (fun j => colorNumeratorFactor lower j i)) 3 hleaf
  have hj : js.length ≤ indices.length := List.length_filter_le _ _
  simp only [List.length_map] at h
  change (ColorWordCircuit.listProduct
    (js.map (fun j => colorNumeratorFactor lower j i))).size ≤ _
  omega

theorem colorNumeratorProduct_poly (lower sCode : List Bool)
    (indices : List ℕ) (i : Fin 4) :
    ((colorNumeratorProduct lower sCode indices i).toField lower).poly =
      ((indices.filter fun j => sCode != Cslib.BitString.lowBits 12 j).map
        (fun j => MvPolynomial.X i -
          MvPolynomial.C (numericColorValue lower j))).prod := by
  rw [colorNumeratorProduct, ColorWordCircuit.listProduct_poly]
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro j _
  exact colorNumeratorFactor_poly lower j i

theorem colorNumeratorProduct_range (lower : List Bool)
    (N s : ℕ) (hN : N ≤ 2 ^ 12) (hs : s < N)
    (i : Fin 4) :
    ((colorNumeratorProduct lower (Cslib.BitString.lowBits 12 s)
      (List.range N) i).toField lower).poly =
      ∏ j ∈ (Finset.range N).erase s,
        (MvPolynomial.X i -
          MvPolynomial.C (numericColorValue lower j)) := by
  rw [colorNumeratorProduct_poly]
  let f : ℕ → MvPolynomial (Fin 4) (AdjoinRoot (modulus lower)) :=
    fun j => MvPolynomial.X i - MvPolynomial.C (numericColorValue lower j)
  have hfilter : (List.range N).filter
      (fun j => Cslib.BitString.lowBits 12 s != Cslib.BitString.lowBits 12 j) =
      (List.range N).filter (fun j => j != s) := by
    apply List.filter_congr
    intro j hj
    have hjN : j < N := List.mem_range.mp hj
    have hj12 : j < 2 ^ 12 := hjN.trans_le hN
    have hs12 : s < 2 ^ 12 := hs.trans_le hN
    by_cases h : j = s
    · simp [h]
    · have hword : Cslib.BitString.lowBits 12 s ≠ Cslib.BitString.lowBits 12 j := by
        intro heq
        exact h (Cslib.BitString.lowBits_injective_of_lt hs12 hj12 heq).symm
      apply Bool.eq_iff_iff.mpr
      simp only [bne_iff_ne]
      exact iff_of_true hword h
  rw [hfilter]
  have hnodup : ((List.range N).filter fun j => j != s).Nodup :=
    (List.nodup_range.filter _)
  have hprod := List.prod_toFinset f hnodup
  rw [← hprod]
  congr 1
  rw [List.toFinset_filter, List.toFinset_range]
  ext j
  simp [Finset.mem_erase, Finset.mem_filter, and_comm]

theorem colorNumeratorProduct_theoremColor (lower : List Bool)
    (he : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length)
    (hmonic : (modulus lower).Monic)
    (hdegree : (modulus lower).natDegree = lower.length)
    [Fact (Irreducible (modulus lower))]
    (s : BooleanRuleTheoremColor) (i : Fin 4) :
    ((colorNumeratorProduct lower
      (Cslib.BitString.lowBits 12 (booleanRuleTheoremCode s))
      (List.range 2049) i).toField lower).poly =
      ∏ u ∈ (Finset.image
        (booleanRuleTheoremFieldCode (modulus lower) lower.length hcap)
          Finset.univ).erase
        (booleanRuleTheoremFieldCode (modulus lower) lower.length hcap s),
        (MvPolynomial.X i - MvPolynomial.C u) := by
  classical
  let e := booleanRuleTheoremFieldCode (modulus lower) lower.length hcap
  have hcodeInj := booleanRuleTheoremCode_injective
  have heInj := booleanRuleTheoremFieldCode_injective (modulus lower)
    lower.length hmonic hdegree hcap
  rw [colorNumeratorProduct_range lower 2049
    (booleanRuleTheoremCode s) (by decide)
    (booleanRuleTheoremCode_lt s) i]
  have hcimg : (Finset.range 2049).erase (booleanRuleTheoremCode s) =
      Finset.image booleanRuleTheoremCode (Finset.univ.erase s) := by
    rw [Finset.image_erase hcodeInj, theoremCode_image]
  rw [hcimg, Finset.prod_image (fun _ _ _ _ h => hcodeInj h)]
  simp only [numericColorValue_theoremCode lower he hcap]
  have heimg : (Finset.image e Finset.univ).erase (e s) =
      Finset.image e (Finset.univ.erase s) :=
    (Finset.image_erase heInj Finset.univ s).symm
  rw [heimg, Finset.prod_image (fun _ _ _ _ h => heInj h)]

theorem colorNumeratorProduct_proofColor (lower : List Bool)
    (he : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length)
    (hmonic : (modulus lower).Monic)
    (hdegree : (modulus lower).natDegree = lower.length)
    [Fact (Irreducible (modulus lower))]
    (s : BooleanRuleProofColor) (i : Fin 4) :
    ((colorNumeratorProduct lower
      (Cslib.BitString.lowBits 12 (booleanRuleProofCode s))
      (List.range 4) i).toField lower).poly =
      ∏ u ∈ (Finset.image
        (booleanRuleProofFieldCode (modulus lower) lower.length hcap)
          Finset.univ).erase
        (booleanRuleProofFieldCode (modulus lower) lower.length hcap s),
        (MvPolynomial.X i - MvPolynomial.C u) := by
  classical
  let e := booleanRuleProofFieldCode (modulus lower) lower.length hcap
  have hcodeInj := booleanRuleProofCode_injective
  have heInj := booleanRuleProofFieldCode_injective (modulus lower)
    lower.length hmonic hdegree hcap
  rw [colorNumeratorProduct_range lower 4
    (booleanRuleProofCode s) (by decide)
    (booleanRuleProofCode_lt s) i]
  have hcimg : (Finset.range 4).erase (booleanRuleProofCode s) =
      Finset.image booleanRuleProofCode (Finset.univ.erase s) := by
    rw [Finset.image_erase hcodeInj, proofCode_image]
  rw [hcimg, Finset.prod_image (fun _ _ _ _ h => hcodeInj h)]
  simp only [numericColorValue_proofCode lower he hcap]
  have heimg : (Finset.image e Finset.univ).erase (e s) =
      Finset.image e (Finset.univ.erase s) :=
    (Finset.image_erase heInj Finset.univ s).symm
  rw [heimg, Finset.prod_image (fun _ _ _ _ h => heInj h)]

/-- The Lagrange delta of the theorem color `s` in variable `i`: the computed word for the
reciprocal of its denominator times the numerator product over the other 2048 theorem colors. -/
def theoremColorLagrangeCircuit (lower : List Bool) (s : BooleanRuleTheoremColor)
    (i : Fin 4) : ColorWordCircuit 4 :=
  .mul
    (.const (encodedTheoremColorDenominatorInverse
      (wirePair lower (Cslib.BitString.lowBits 12 (booleanRuleTheoremCode s)))))
    (colorNumeratorProduct lower
      (Cslib.BitString.lowBits 12 (booleanRuleTheoremCode s))
      (List.range 2049) i)

theorem theoremColorLagrangeCircuit_size_le (lower : List Bool)
    (s : BooleanRuleTheoremColor) (i : Fin 4) :
    (theoremColorLagrangeCircuit lower s i).size ≤ 8199 := by
  have h := colorNumeratorProduct_size_le lower
    (Cslib.BitString.lowBits 12 (booleanRuleTheoremCode s)) (List.range 2049) i
  simp only [theoremColorLagrangeCircuit, ColorWordCircuit.size,
    List.length_range] at h ⊢
  omega

theorem theoremColorLagrangeCircuit_poly (lower : List Bool)
    (he : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length)
    (hmonic : (modulus lower).Monic)
    (hdegree : (modulus lower).natDegree = lower.length)
    [Fact (Irreducible (modulus lower))]
    (s : BooleanRuleTheoremColor) (i : Fin 4) :
    ((theoremColorLagrangeCircuit lower s i).toField lower).poly =
      lagrangeDelta
        (Finset.image
          (booleanRuleTheoremFieldCode (modulus lower) lower.length hcap)
            Finset.univ)
        (booleanRuleTheoremFieldCode (modulus lower) lower.length hcap s) i := by
  simp only [theoremColorLagrangeCircuit, ColorWordCircuit.toField,
    AlgCircuit.poly, AlgCircuit.toPoly]
  change MvPolynomial.C (AdjoinRoot.mk (modulus lower)
      (decode (encodedTheoremColorDenominatorInverse
        (wirePair lower (Cslib.BitString.lowBits 12 (booleanRuleTheoremCode s)))))) *
      ((colorNumeratorProduct lower
        (Cslib.BitString.lowBits 12 (booleanRuleTheoremCode s))
        (List.range 2049) i).toField lower).poly = _
  rw [encodedTheoremColorDenominatorInverse_paper lower he hcap hmonic hdegree s,
    colorNumeratorProduct_theoremColor lower he hcap hmonic hdegree s i]
  rfl

/-- The Lagrange delta of the proof color `s` in variable `i`: the reciprocal denominator times the
numerator product over the other three proof colors. -/
def proofColorLagrangeCircuit (lower : List Bool) (s : BooleanRuleProofColor)
    (i : Fin 4) : ColorWordCircuit 4 :=
  .mul
    (.const (encodedProofColorDenominatorInverse
      (wirePair lower (Cslib.BitString.lowBits 12 (booleanRuleProofCode s)))))
    (colorNumeratorProduct lower
      (Cslib.BitString.lowBits 12 (booleanRuleProofCode s))
      (List.range 4) i)

theorem proofColorLagrangeCircuit_size_le (lower : List Bool)
    (s : BooleanRuleProofColor) (i : Fin 4) :
    (proofColorLagrangeCircuit lower s i).size ≤ 19 := by
  have h := colorNumeratorProduct_size_le lower
    (Cslib.BitString.lowBits 12 (booleanRuleProofCode s)) (List.range 4) i
  simp only [proofColorLagrangeCircuit, ColorWordCircuit.size,
    List.length_range] at h ⊢
  omega

theorem proofColorLagrangeCircuit_poly (lower : List Bool)
    (he : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length)
    (hmonic : (modulus lower).Monic)
    (hdegree : (modulus lower).natDegree = lower.length)
    [Fact (Irreducible (modulus lower))]
    (s : BooleanRuleProofColor) (i : Fin 4) :
    ((proofColorLagrangeCircuit lower s i).toField lower).poly =
      lagrangeDelta
        (Finset.image
          (booleanRuleProofFieldCode (modulus lower) lower.length hcap)
            Finset.univ)
        (booleanRuleProofFieldCode (modulus lower) lower.length hcap s) i := by
  simp only [proofColorLagrangeCircuit, ColorWordCircuit.toField,
    AlgCircuit.poly, AlgCircuit.toPoly]
  change MvPolynomial.C (AdjoinRoot.mk (modulus lower)
      (decode (encodedProofColorDenominatorInverse
        (wirePair lower (Cslib.BitString.lowBits 12 (booleanRuleProofCode s)))))) *
      ((colorNumeratorProduct lower
        (Cslib.BitString.lowBits 12 (booleanRuleProofCode s))
        (List.range 4) i).toField lower).poly = _
  rw [encodedProofColorDenominatorInverse_paper lower he hcap hmonic hdegree s,
    colorNumeratorProduct_proofColor lower he hcap hmonic hdegree s i]
  rfl

theorem colorRuleIndicatorWord_value (lower : List Bool)
    (w : BooleanRuleTheoremColor × BooleanRuleProofColor ×
      BooleanRuleProofColor × BooleanRuleProofColor) :
    AdjoinRoot.mk (modulus lower) (decode (colorRuleIndicatorWord w)) =
      if booleanRuleColorProblem.varphi w.1 w.2.1 w.2.2.1 w.2.2.2 = 0
      then 0 else 1 := by
  by_cases h : ruleColorAccepted w.1 w.2.1 w.2.2.1 w.2.2.2
  · simp [colorRuleIndicatorWord, booleanRuleColorProblem, h, decode, bit]
  · simp [colorRuleIndicatorWord, booleanRuleColorProblem, h, decode, bit]

/-- The summand of `φ₁` for the color tuple `w`: the rule indicator times the four Lagrange deltas
(the theorem color in variable `0`, the three proof colors in variables `1`, `2`, `3`). -/
def colorRuleSummandCircuit (lower : List Bool)
    (w : BooleanRuleTheoremColor × BooleanRuleProofColor ×
      BooleanRuleProofColor × BooleanRuleProofColor) :
    ColorWordCircuit 4 :=
  .mul (.const (colorRuleIndicatorWord w))
    (.mul
      (.mul
        (.mul (theoremColorLagrangeCircuit lower w.1 0)
          (proofColorLagrangeCircuit lower w.2.1 1))
        (proofColorLagrangeCircuit lower w.2.2.1 2))
      (proofColorLagrangeCircuit lower w.2.2.2 3))

theorem colorRuleSummandCircuit_size_le (lower : List Bool)
    (w : BooleanRuleTheoremColor × BooleanRuleProofColor ×
      BooleanRuleProofColor × BooleanRuleProofColor) :
    (colorRuleSummandCircuit lower w).size ≤ 8261 := by
  have h0 := theoremColorLagrangeCircuit_size_le lower w.1 0
  have h1 := proofColorLagrangeCircuit_size_le lower w.2.1 1
  have h2 := proofColorLagrangeCircuit_size_le lower w.2.2.1 2
  have h3 := proofColorLagrangeCircuit_size_le lower w.2.2.2 3
  simp only [colorRuleSummandCircuit, ColorWordCircuit.size]
  omega

theorem colorRuleSummandCircuit_poly (lower : List Bool)
    (he : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length)
    (hmonic : (modulus lower).Monic)
    (hdegree : (modulus lower).natDegree = lower.length)
    [Fact (Irreducible (modulus lower))]
    (w : BooleanRuleTheoremColor × BooleanRuleProofColor ×
      BooleanRuleProofColor × BooleanRuleProofColor) :
    ((colorRuleSummandCircuit lower w).toField lower).poly =
      booleanRuleColorSummand lower hcap w := by
  have h0 := theoremColorLagrangeCircuit_poly lower he hcap hmonic hdegree w.1 0
  have h1 := proofColorLagrangeCircuit_poly lower he hcap hmonic hdegree w.2.1 1
  have h2 := proofColorLagrangeCircuit_poly lower he hcap hmonic hdegree w.2.2.1 2
  have h3 := proofColorLagrangeCircuit_poly lower he hcap hmonic hdegree w.2.2.2 3
  dsimp only [AlgCircuit.poly] at h0 h1 h2 h3
  simp only [colorRuleSummandCircuit, ColorWordCircuit.toField,
    AlgCircuit.poly, AlgCircuit.toPoly]
  rw [h0, h1, h2, h3, colorRuleIndicatorWord_value lower w]
  rfl

theorem colorQuadCodes_length : colorQuadCodes.length = 131136 := by
  change ((List.finRange 2049) ×ˢ
    ((List.finRange 4) ×ˢ ((List.finRange 4) ×ˢ
      (List.finRange 4)))).length = 131136
  simp [List.length_product]

theorem colorQuadCodes_nodup : colorQuadCodes.Nodup :=
  (List.nodup_finRange 2049).product
    ((List.nodup_finRange 4).product
      ((List.nodup_finRange 4).product (List.nodup_finRange 4)))

theorem colorQuadCodes_toFinset :
    colorQuadCodes.toFinset =
      (Finset.univ : Finset (Fin 2049 × Fin 4 × Fin 4 × Fin 4)) := by
  ext ⟨t, a, b, c⟩
  simp [colorQuadCodes]

/-- The circuit for `φ₁`: the sum of the summand circuits over all `2049 · 4³` color tuples, the
same tuples as in the interpolation sum `colorConstraintPoly`. -/
def colorConstraintWordCircuit (lower : List Bool) : ColorWordCircuit 4 :=
  ColorWordCircuit.listSum
    (colorQuadCodes.map
      (fun w => colorRuleSummandCircuit lower (colorQuadCodeEquiv.symm w)))

/-- The circuit for `φ₁` has at most `1083445633` nodes: `131136` summands of at most `8261`
nodes each, every numerator factor written out. -/
theorem colorConstraintWordCircuit_size_le (lower : List Bool) :
    (colorConstraintWordCircuit lower).size ≤ 1083445633 := by
  have hleaf : ∀ c ∈ colorQuadCodes.map
      (fun w => colorRuleSummandCircuit lower (colorQuadCodeEquiv.symm w)),
      c.size ≤ 8261 := by
    intro c hc
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hc
    exact colorRuleSummandCircuit_size_le lower _
  have h := ColorWordCircuit.listSum_size_le
    (colorQuadCodes.map
      (fun w => colorRuleSummandCircuit lower (colorQuadCodeEquiv.symm w)))
    8261 hleaf
  simp only [List.length_map, colorQuadCodes_length] at h
  change (ColorWordCircuit.listSum
    (colorQuadCodes.map
      (fun w => colorRuleSummandCircuit lower
        (colorQuadCodeEquiv.symm w)))).size ≤ _
  norm_num at h ⊢
  exact h

theorem colorConstraintFieldCircuit_size_le (lower : List Bool) :
    ((colorConstraintWordCircuit lower).toField lower).size ≤
      1083445633 := by
  rw [ColorWordCircuit.toField_size]
  exact colorConstraintWordCircuit_size_le lower

/-- Over an irreducible modulus of degree at least `12`, the circuit `colorConstraintWordCircuit`
computes the interpolation polynomial `φ₁` of `booleanRuleColorProblem` for the field codes of
the theorem and proof colors. -/
theorem colorConstraintWordCircuit_poly (lower : List Bool)
    (he : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length)
    (hmonic : (modulus lower).Monic)
    (hdegree : (modulus lower).natDegree = lower.length)
    [Fact (Irreducible (modulus lower))] :
    ((colorConstraintWordCircuit lower).toField lower).poly =
      colorConstraintPoly booleanRuleColorProblem
        (booleanRuleTheoremFieldCode (modulus lower) lower.length hcap)
        (booleanRuleProofFieldCode (modulus lower) lower.length hcap) := by
  rw [colorConstraintPoly_numeric lower hcap]
  rw [colorConstraintWordCircuit, ColorWordCircuit.listSum_poly]
  rw [List.map_map]
  let f : Fin 2049 × Fin 4 × Fin 4 × Fin 4 →
      MvPolynomial (Fin 4) (AdjoinRoot (modulus lower)) :=
    fun w => booleanRuleColorSummand lower hcap (colorQuadCodeEquiv.symm w)
  have hlist := List.sum_toFinset f colorQuadCodes_nodup
  rw [colorQuadCodes_toFinset] at hlist
  rw [hlist]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  exact colorRuleSummandCircuit_poly lower he hcap hmonic hdegree
    (colorQuadCodeEquiv.symm w)

end
end PCP.HarshaSudan
