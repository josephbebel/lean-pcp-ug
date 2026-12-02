import PCP.HarshaSudan.Encoded.BooleanRule.MembershipCircuit
import PCP.HarshaSudan.Encoded.Psi.FrontierCircuit
import PCP.HarshaSudan.Encoded.BooleanRule.FieldCode

/-!
# The circuit for `ψ`

The polynomial `ψ` of Proposition 23's proof (`apPrimePsi`) is the Lagrange combination
`∑_j δ_j(t)·φ_j` of four terms: the color constraint `φ₁`, the equality `φ₂`, and two membership
polynomials, selected by the tags `X, X², X³, X⁴` of the field `GF(2)[X]/(lower)`. This file builds
an arithmetic circuit `colorPsiWordCircuit lower` over that field with the same four terms, the
selector constants computed by the modular-inverse program, and proves that its polynomial is
`apPrimePsi` for the canonical color arithmetization `colorPsiCanonicalCA`
(`colorPsiWordCircuit_poly`). `evalColorPsiCode_reflect` transfers this to the evaluator of the
encoded circuit.
-/

namespace PCP.HarshaSudan
section

open PCP.BGHSV05 BinaryPolynomial

/-- For the color arithmetization built from injective embeddings `e₁, e₂`, `apPrimePsi` unfolds
(by definition) to the four selector terms: `δ₀·φ₁(X₀,…,X₃) + δ₁·(X₄ - X₅) + δ₂·m₂(X₁) + δ₃·m₁(X₀)`,
where `φ₁ = colorConstraintPoly P e₁ e₂` and `mᵢ = membershipPoly eᵢ 0`. -/
theorem apPrimePsi_constructor_fourTerms
    (P : DeBruijnColorProblem) (H : Type*) [Field H] [DecidableEq H]
    (e₁ : P.C₁ → H) (e₂ : P.C₂ → H)
    (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂)
    (tag : Fin 4 → H) :
    apPrimePsi tag (colorArithmetizationOfEmbeddings P H e₁ e₂ he₁ he₂) =
      apPrimeSelector tag 0 *
          MvPolynomial.rename (![0, 1, 2, 3] : Fin 4 → Fin 7)
            (colorConstraintPoly P e₁ e₂)
      + apPrimeSelector tag 1 *
          MvPolynomial.rename (![4, 5] : Fin 2 → Fin 7)
            (MvPolynomial.X 0 - MvPolynomial.X 1)
      + apPrimeSelector tag 2 *
          MvPolynomial.rename (![1] : Fin 1 → Fin 7)
            (membershipPoly e₂ 0)
      + apPrimeSelector tag 3 *
          MvPolynomial.rename (![0] : Fin 1 → Fin 7)
            (membershipPoly e₁ 0) := by
  rfl

theorem colorEqualityCircuit_poly (lower : List Bool)
    [Fact (Irreducible (modulus lower))] :
    (colorEqualityCircuit.toField lower).poly =
      MvPolynomial.rename (![4, 5] : Fin 2 → Fin 7)
        (MvPolynomial.X 0 - MvPolynomial.X 1) := by
  have hnegOne : (-1 : AdjoinRoot (modulus lower)) = 1 := by
    have h := neg_quotientWord_eq lower (1 : Polynomial (ZMod 2))
    simpa using h
  have hnegOnePoly :
      (-(1 : MvPolynomial (Fin 7) (AdjoinRoot (modulus lower)))) = 1 := by
    have h := congrArg
      (MvPolynomial.C : AdjoinRoot (modulus lower) →+*
        MvPolynomial (Fin 7) (AdjoinRoot (modulus lower))) hnegOne
    simpa using h
  have hneg : -(MvPolynomial.X (5 : Fin 7) :
      MvPolynomial (Fin 7) (AdjoinRoot (modulus lower))) =
      MvPolynomial.X 5 := by
    calc
      -MvPolynomial.X (5 : Fin 7) =
          (-(1 : MvPolynomial (Fin 7) (AdjoinRoot (modulus lower)))) *
            MvPolynomial.X 5 := by ring
      _ = MvPolynomial.X 5 := by rw [hnegOnePoly, one_mul]
  simp [colorEqualityCircuit, ColorWordCircuit.toField,
    PCP.BGHSV05.AlgCircuit.poly, PCP.BGHSV05.AlgCircuit.toPoly,
    sub_eq_add_neg, hneg]

theorem decode_replicate_false (n : ℕ) :
    decode (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Polynomial.C (bit false) + Polynomial.X * decode (List.replicate n false) = 0
    simp [bit, ih]

theorem decode_colorTagWord (j : Fin 4) :
    decode (colorTagWord j) = Polynomial.X ^ (j.val + 1) := by
  simp [colorTagWord, decode_append, decode_replicate_false, decode, bit]

theorem colorTagWord_quotient (lower : List Bool) (j : Fin 4) :
    AdjoinRoot.mk (modulus lower) (decode (colorTagWord j)) =
      (AdjoinRoot.root (modulus lower)) ^ (j.val + 1) := by
  rw [decode_colorTagWord, map_pow, AdjoinRoot.mk_X]

/-- The `j`-th tag selector `δ_j(t)`: the constant inverse of `colorTagDenominatorWord j` modulo
`lower`, computed by `frontierModularInverse`, times `colorTagNumeratorCircuit j`
(`colorTagSelectorCircuit_poly`). -/
def colorTagSelectorCircuit (lower : List Bool) (j : Fin 4) :
    ColorWordCircuit 7 :=
  .mul (.const
      (frontierModularInverse lower (colorTagDenominatorWord j)))
    (colorTagNumeratorCircuit j)

theorem colorTagDenominatorFold_decode (j : Fin 4) (js : List (Fin 4))
    (a : List Bool) :
    decode (js.foldl
      (fun acc u => BinaryPolynomial.mul acc
        (BinaryPolynomial.add (colorTagWord j) (colorTagWord u))) a) =
      decode a * (js.map fun u =>
        decode (colorTagWord j) + decode (colorTagWord u)).prod := by
  induction js generalizing a with
  | nil => simp
  | cons u us ih =>
    rw [List.foldl_cons, ih, decode_mul, decode_add]
    simp only [List.map_cons, List.prod_cons]
    ring

theorem colorTagDenominatorFold_quotient (lower : List Bool)
    (j : Fin 4) (js : List (Fin 4)) (a : List Bool) :
    AdjoinRoot.mk (modulus lower)
      (decode (js.foldl
        (fun acc u => BinaryPolynomial.mul acc
          (BinaryPolynomial.add (colorTagWord j) (colorTagWord u))) a)) =
    AdjoinRoot.mk (modulus lower) (decode a) *
      (js.map fun u =>
        (AdjoinRoot.root (modulus lower)) ^ (j.val + 1) -
        (AdjoinRoot.root (modulus lower)) ^ (u.val + 1)).prod := by
  induction js generalizing a with
  | nil => simp
  | cons u us ih =>
    rw [List.foldl_cons, ih, decode_mul, decode_add, map_mul, map_add]
    simp only [List.map_cons, List.prod_cons]
    rw [colorTagWord_quotient, colorTagWord_quotient]
    have hneg := neg_quotientWord_eq lower (decode (colorTagWord u))
    rw [colorTagWord_quotient] at hneg
    have hsub :
        (AdjoinRoot.root (modulus lower)) ^ (j.val + 1) +
          (AdjoinRoot.root (modulus lower)) ^ (u.val + 1) =
        (AdjoinRoot.root (modulus lower)) ^ (j.val + 1) -
          (AdjoinRoot.root (modulus lower)) ^ (u.val + 1) := by
      rw [sub_eq_add_neg, hneg]
    rw [hsub]
    ring

/-- In `GF(2)[X]/(lower)`, with the four tags `t_i = X^(i+1)` distinct, the denominator word is the
Lagrange denominator `∏_{u ≠ t_j} (t_j - u)` over the tag set. -/
theorem colorTagDenominatorWord_paper (lower : List Bool) (j : Fin 4)
    (htag : Function.Injective (fun i : Fin 4 =>
      (AdjoinRoot.root (modulus lower)) ^ (i.val + 1))) :
    AdjoinRoot.mk (modulus lower) (decode (colorTagDenominatorWord j)) =
      ((Finset.image (fun i : Fin 4 =>
        (AdjoinRoot.root (modulus lower)) ^ (i.val + 1))
        Finset.univ).erase ((AdjoinRoot.root (modulus lower)) ^ (j.val + 1))).prod
        (fun u => (AdjoinRoot.root (modulus lower)) ^ (j.val + 1) - u) := by
  classical
  let tag : Fin 4 → AdjoinRoot (modulus lower) :=
    fun i => (AdjoinRoot.root (modulus lower)) ^ (i.val + 1)
  let js : List (Fin 4) := (List.finRange 4).filter (· != j)
  have hjs : js.toFinset = Finset.univ.erase j := by
    ext u
    simp [js]
  have hnodup : js.Nodup := by
    exact List.Nodup.filter _ (List.nodup_finRange _)
  have hone : AdjoinRoot.mk (modulus lower) (decode [true]) = 1 := by
    simp [decode, bit]
  have h := colorTagDenominatorFold_quotient lower j js [true]
  rw [hone, one_mul] at h
  have hl := List.prod_toFinset
    (fun u : Fin 4 => tag j - tag u) hnodup
  calc
    _ = (js.map fun u => tag j - tag u).prod := by
      simpa only [colorTagDenominatorWord, js, tag] using h
    _ = (Finset.univ.erase j).prod (fun u => tag j - tag u) := by
      rw [← hl, hjs]
    _ = _ := by
      change Function.Injective tag at htag
      rw [← Finset.image_erase htag]
      rw [Finset.prod_image (fun _ _ _ _ hu => htag hu)]

theorem colorTagNumeratorFactor_poly (lower : List Bool) (u : Fin 4) :
    ((ColorWordCircuit.add (.var (6 : Fin 7))
      (.const (colorTagWord u))).toField lower).poly =
      MvPolynomial.X 6 -
        MvPolynomial.C ((AdjoinRoot.root (modulus lower)) ^ (u.val + 1)) := by
  have hneg := neg_quotientWord_eq lower (decode (colorTagWord u))
  rw [colorTagWord_quotient] at hneg
  simp only [ColorWordCircuit.toField, AlgCircuit.poly,
    AlgCircuit.toPoly, colorTagWord_quotient, sub_eq_add_neg]
  rw [← map_neg, hneg]

theorem colorTagNumeratorCircuit_paper (lower : List Bool) (j : Fin 4)
    (htag : Function.Injective (fun i : Fin 4 =>
      (AdjoinRoot.root (modulus lower)) ^ (i.val + 1))) :
    ((colorTagNumeratorCircuit j).toField lower).poly =
      ((Finset.image (fun i : Fin 4 =>
        (AdjoinRoot.root (modulus lower)) ^ (i.val + 1))
        Finset.univ).erase ((AdjoinRoot.root (modulus lower)) ^ (j.val + 1))).prod
        (fun u => MvPolynomial.X 6 - MvPolynomial.C u) := by
  classical
  let tag : Fin 4 → AdjoinRoot (modulus lower) :=
    fun i => (AdjoinRoot.root (modulus lower)) ^ (i.val + 1)
  let js : List (Fin 4) := (List.finRange 4).filter (· != j)
  have hjs : js.toFinset = Finset.univ.erase j := by
    ext u
    simp [js]
  have hnodup : js.Nodup := by
    exact List.Nodup.filter _ (List.nodup_finRange _)
  have hl := List.prod_toFinset
    (fun u : Fin 4 => MvPolynomial.X (6 : Fin 7) - MvPolynomial.C (tag u)) hnodup
  calc
    _ = (js.map fun u => MvPolynomial.X (6 : Fin 7) -
        MvPolynomial.C (tag u)).prod := by
      rw [colorTagNumeratorCircuit, ColorWordCircuit.listProduct_poly]
      rw [List.map_map]
      apply congrArg List.prod
      apply List.map_congr_left
      intro u hu
      exact colorTagNumeratorFactor_poly lower u
    _ = (Finset.univ.erase j).prod
        (fun u => MvPolynomial.X (6 : Fin 7) - MvPolynomial.C (tag u)) := by
      rw [← hl, hjs]
    _ = _ := by
      change Function.Injective tag at htag
      rw [← Finset.image_erase htag]
      rw [Finset.prod_image (fun _ _ _ _ hu => htag hu)]

theorem colorTagSelectorCircuit_poly (lower : List Bool)
    [Fact (Irreducible (modulus lower))] (hdegree : 0 < lower.length)
    (htag : Function.Injective (fun i : Fin 4 =>
      (AdjoinRoot.root (modulus lower)) ^ (i.val + 1)))
    (j : Fin 4) :
    ((colorTagSelectorCircuit lower j).toField lower).poly =
      apPrimeSelector (fun i : Fin 4 =>
        (AdjoinRoot.root (modulus lower)) ^ (i.val + 1)) j := by
  classical
  have hprod := colorTagDenominatorWord_paper lower j htag
  have hne : AdjoinRoot.mk (modulus lower)
      (decode (colorTagDenominatorWord j)) ≠ 0 := by
    rw [hprod]
    apply Finset.prod_ne_zero_iff.mpr
    intro u hu
    exact sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase hu))
  have hinv := frontierModularInverse_reflect lower
    (colorTagDenominatorWord j) hdegree hne
  have hnum := colorTagNumeratorCircuit_paper lower j htag
  dsimp only [AlgCircuit.poly] at hnum
  simp only [colorTagSelectorCircuit, ColorWordCircuit.toField,
    AlgCircuit.poly, AlgCircuit.toPoly, apPrimeSelector, lagrangeDelta]
  rw [hinv, hprod, hnum]

/-- The circuit for `ψ`: the sum of the four tag selectors times the color constraint on
`X₀, …, X₃`, the equality term `colorEqualityCircuit` (`X₄ + X₅`), and the membership circuits on
`X₁` and `X₀`. -/
def colorPsiWordCircuit (lower : List Bool) : ColorWordCircuit 7 :=
  .add
    (.add
      (.add
        (.mul (colorTagSelectorCircuit lower 0)
          (ColorWordCircuit.mapVar (![0, 1, 2, 3] : Fin 4 → Fin 7)
            (colorConstraintWordCircuit lower)))
        (.mul (colorTagSelectorCircuit lower 1) colorEqualityCircuit))
      (.mul (colorTagSelectorCircuit lower 2)
        (colorMembershipCircuit lower 4 1)))
    (.mul (colorTagSelectorCircuit lower 3)
      (colorMembershipCircuit lower 2049 0))

/-- The polynomial of a circuit `s₀·b₀ + s₁·b₁ + s₂·b₂ + s₃·b₃` is the corresponding combination
of the polynomials of the eight subcircuits. -/
theorem colorFourTermCircuit_poly (lower : List Bool)
    (s₀ s₁ s₂ s₃ b₀ b₁ b₂ b₃ : ColorWordCircuit 7) :
    ((ColorWordCircuit.add
      (ColorWordCircuit.add
        (ColorWordCircuit.add
          (ColorWordCircuit.mul s₀ b₀)
          (ColorWordCircuit.mul s₁ b₁))
        (ColorWordCircuit.mul s₂ b₂))
      (ColorWordCircuit.mul s₃ b₃)).toField lower).poly =
    (s₀.toField lower).poly * (b₀.toField lower).poly +
      (s₁.toField lower).poly * (b₁.toField lower).poly +
      (s₂.toField lower).poly * (b₂.toField lower).poly +
      (s₃.toField lower).poly * (b₃.toField lower).poly := by
  simp only [ColorWordCircuit.toField, AlgCircuit.poly, AlgCircuit.toPoly]

/-- The polynomial computed by `colorPsiWordCircuit lower` is `apPrimePsi` with tags `X^(i+1)` and
the arithmetization `colorPsiCanonicalCA`. -/
theorem colorPsiWordCircuit_poly (lower : List Bool)
    [Fact (Irreducible (modulus lower))]
    (he : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length)
    (hmonic : (modulus lower).Monic)
    (hdegree : (modulus lower).natDegree = lower.length)
    (htag : Function.Injective (fun i : Fin 4 =>
      (AdjoinRoot.root (modulus lower)) ^ (i.val + 1))) :
    ((colorPsiWordCircuit lower).toField lower).poly =
      apPrimePsi
        (fun i : Fin 4 => (AdjoinRoot.root (modulus lower)) ^ (i.val + 1))
        (colorPsiCanonicalCA lower hcap hmonic hdegree) := by
  have hdeg : 0 < lower.length := by omega
  have hs0 := colorTagSelectorCircuit_poly lower hdeg htag (0 : Fin 4)
  have hs1 := colorTagSelectorCircuit_poly lower hdeg htag (1 : Fin 4)
  have hs2 := colorTagSelectorCircuit_poly lower hdeg htag (2 : Fin 4)
  have hs3 := colorTagSelectorCircuit_poly lower hdeg htag (3 : Fin 4)
  have hφ₁ := colorConstraintWordCircuit_poly lower he hcap hmonic hdegree
  have hφ₂ := colorEqualityCircuit_poly lower
  have hφ₃ := colorMembershipCircuit_proofColor lower he hcap
  have hφ₄ := colorMembershipCircuit_theoremColor lower he hcap
  have hmap := ColorWordCircuit.mapVar_poly lower
    (![0, 1, 2, 3] : Fin 4 → Fin 7) (colorConstraintWordCircuit lower)
  rw [hφ₁] at hmap
  rw [colorPsiWordCircuit, colorFourTermCircuit_poly]
  rw [hs0, hs1, hs2, hs3, hmap, hφ₂, hφ₃, hφ₄]
  unfold colorPsiCanonicalCA
  exact (apPrimePsi_constructor_fourTerms booleanRuleColorProblem
    (AdjoinRoot (modulus lower))
    (booleanRuleTheoremFieldCode (modulus lower) lower.length hcap)
    (booleanRuleProofFieldCode (modulus lower) lower.length hcap)
    (booleanRuleTheoremFieldCode_injective (modulus lower) lower.length
      hmonic hdegree hcap)
    (booleanRuleProofFieldCode_injective (modulus lower) lower.length
      hmonic hdegree hcap)
    (fun i : Fin 4 => (AdjoinRoot.root (modulus lower)) ^ (i.val + 1))).symm

/-- Parsing the code of `colorPsiWordCircuit lower`, with the code length as the parser's step
bound, returns the circuit. -/
theorem parseColorPsiCode (lower : List Bool) :
    parseColorCircuit 7 (colorCircuitCode (colorPsiWordCircuit lower)).length
      (colorCircuitCode (colorPsiWordCircuit lower)) =
      some (colorPsiWordCircuit lower) :=
  parseColorCircuit_code _ _
    (colorCircuitCode_size_le_length _)

/-- The evaluator of the encoded `ψ` circuit, on seven arbitrary coefficient words, returns the
value of `apPrimePsi` at the corresponding elements of `GF(2)[X]/(lower)`. -/
theorem evalColorPsiCode_reflect (lower : List Bool)
    [Fact (Irreducible (modulus lower))]
    (he : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length)
    (hmonic : (modulus lower).Monic)
    (hdegree : (modulus lower).natDegree = lower.length)
    (htag : Function.Injective (fun i : Fin 4 =>
      (AdjoinRoot.root (modulus lower)) ^ (i.val + 1)))
    (values : Fin 7 → List Bool) :
    AdjoinRoot.mk (modulus lower)
      (decode (evalColorCircuitCode lower values
        (colorCircuitCode (colorPsiWordCircuit lower)))) =
      MvPolynomial.eval
        (fun i => AdjoinRoot.mk (modulus lower) (decode (values i)))
        (apPrimePsi
          (fun i : Fin 4 => (AdjoinRoot.root (modulus lower)) ^ (i.val + 1))
          (colorPsiCanonicalCA lower hcap hmonic hdegree)) := by
  rw [evalColorCircuitCode, parseColorPsiCode,
    evalColorWordCircuit_reflect]
  rw [← AlgCircuit.eval_poly]
  rw [colorPsiWordCircuit_poly lower he hcap hmonic hdegree htag]

end
end PCP.HarshaSudan
