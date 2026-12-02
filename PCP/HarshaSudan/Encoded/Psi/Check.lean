import PCP.HarshaSudan.Encoded.Psi.Lift
import PCP.HarshaSudan.Encoded.Psi.FrontierCheck
import PCP.HarshaSudan.Encoded.BooleanRule.CircuitEval
import PCP.HarshaSudan.Encoded.BinaryField.FrontierZero
import PCP.HarshaSudan.Encoded.FrontierField.RootTest

/-!
# Checking the first evolution rule against `ψ`

`colorPsiEvalProgram` writes the lifted circuit of the polynomial `ψ` of Proposition 23's proof
(`apPrimePsi`) and evaluates it on seven packed values of the field `GF(2)[X]/(outer)`;
`colorPsiResidualProgram` checks that the next answer equals that value, which is the first rule
of the polynomial evolution of an `AP'` instance. The programs are in `FP`, with `_reflect`
correctness lemmas, and `colorPsiCheckProgram_paper` identifies the zero test with the vanishing
of the paper's `ψ`.
-/

namespace PCP.HarshaSudan
section

open BinaryPolynomial UniqueGames.DKKMS

open PCP.BGHSV05 in
theorem frontierLiftedCircuit_mapVar_eval {n m : ℕ} (rename : Fin n → Fin m)
    (outer beta : List Bool) (c : ColorWordCircuit n) (v : Fin m → AdjoinRoot (modulus outer)) :
    (((c.mapVar rename).liftConst outer beta).toField outer).eval v =
      ((c.liftConst outer beta).toField outer).eval (v ∘ rename) := by
  induction c <;> simp [ColorWordCircuit.mapVar, ColorWordCircuit.liftConst,
    ColorWordCircuit.toField, AlgCircuit.eval, *]

open Cslib Cslib.AffineDisperser.Li PCP.BGHSV05 Polynomial in
theorem frontierFourBranch_value (outer : List Bool) (s₀ s₁ s₂ s₃ b₀ b₁ b₂ b₃ : List Bool) :
    let φ := fun w => AdjoinRoot.mk (modulus outer) (decode w)
    let m := frontierGraphModularMul outer
    φ (polyAdd (polyAdd (polyAdd (m s₀ b₀) (m s₁ b₁)) (m s₂ b₂)) (m s₃ b₃)) =
      φ s₀ * φ b₀ + φ s₁ * φ b₁ + φ s₂ * φ b₂ + φ s₃ * φ b₃ := by
  let φ := fun w => AdjoinRoot.mk (modulus outer) (decode w)
  have ha (a b : List Bool) : φ (polyAdd a b) = φ a + φ b := by
    unfold φ
    rw [← frontierPolyOfBits_eq_decode, polyOfBits_polyAdd, frontierPolyOfBits_eq_decode,
      frontierPolyOfBits_eq_decode, map_add]
  have hm (a b : List Bool) : φ (frontierGraphModularMul outer a b) = φ a * φ b := by
    unfold φ frontierGraphModularMul
    rw [frontierRemainder_decode, mk_mod, ← frontierPolyOfBits_eq_decode, polyOfBits_polyMul,
      frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode, map_mul]
  let m := frontierGraphModularMul outer
  change φ (polyAdd (polyAdd (polyAdd (m s₀ b₀) (m s₁ b₁)) (m s₂ b₂)) (m s₃ b₃)) = _
  simp only [ha, m, hm, φ]

open PCP.BGHSV05 in
theorem liftedFourBranch_eval (outer beta : List Bool) {n : ℕ}
    (v : Fin n → AdjoinRoot (modulus outer))
    (s₀ s₁ s₂ s₃ b₀ b₁ b₂ b₃ : ColorWordCircuit n) :
    let e := fun (c : ColorWordCircuit n) => ((c.liftConst outer beta).toField outer).eval v
    e (.add (.add (.add (.mul s₀ b₀) (.mul s₁ b₁)) (.mul s₂ b₂)) (.mul s₃ b₃)) =
      e s₀ * e b₀ + e s₁ * e b₁ + e s₂ * e b₂ + e s₃ * e b₃ := by
  simp only [ColorWordCircuit.liftConst, ColorWordCircuit.toField, AlgCircuit.eval]

open Cslib Cslib.AffineDisperser.Li PCP.BGHSV05 Polynomial in
theorem frontierColorPsi_reflect (inner outer beta : List Bool) (values : List (List Bool))
    [Fact (Irreducible (modulus inner))] [Fact (Irreducible (modulus outer))]
    [CharP (AdjoinRoot (modulus outer)) 2]
    (he : 12 ≤ inner.length) (hcap : 2049 ≤ 2 ^ inner.length) (ho : 0 < outer.length)
    (hroot : aeval (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0) :
    AdjoinRoot.mk (modulus outer) (decode (frontierColorPsi inner outer beta values)) =
      ((colorPsiOuterWordCircuit inner outer beta).toField outer).eval
        (fun i => AdjoinRoot.mk (modulus outer) (decode (values[i.val]?.getD []))) := by
  let φ := fun w => AdjoinRoot.mk (modulus outer) (decode w)
  change φ (frontierColorPsi inner outer beta values) = _
  have hmem1 := frontierColorMembership_reflect inner outer beta values 4 (1 : Fin 7)
  have hmem0 := frontierColorMembership_reflect inner outer beta values 2049 (0 : Fin 7)
  simp only [Fin.val_one, Fin.val_zero] at hmem1 hmem0
  have hi : ∀ j : Fin 4, ((![0, 1, 2, 3] : Fin 4 → Fin 7) j).val = j.val := by decide
  have henv : (fun i : Fin 7 => φ (values[i.val]?.getD [])) ∘
      (![0, 1, 2, 3] : Fin 4 → Fin 7) =
      (fun i : Fin 4 => φ (values[i.val]?.getD [])) := by
    funext i
    simp only [Function.comp_apply, hi]
  have hconstraint :
      φ (frontierColorConstraint inner outer beta values) =
        ((((colorConstraintWordCircuit inner).mapVar (![0, 1, 2, 3] : Fin 4 → Fin 7))
          |>.liftConst outer beta).toField outer).eval
          (fun i => φ (values[i.val]?.getD [])) := by
    rw [frontierLiftedCircuit_mapVar_eval, henv]
    exact frontierColorConstraint_reflect inner outer beta values he hcap ho hroot
  unfold frontierColorPsi frontierColorPsiWithCounts
  dsimp only
  refine (frontierFourBranch_value outer _ _ _ _ _ _ _ _).trans ?_
  have hterm := liftedFourBranch_eval outer beta (fun i : Fin 7 => φ (values[i.val]?.getD []))
    (colorTagSelectorCircuit inner 0) (colorTagSelectorCircuit inner 1)
    (colorTagSelectorCircuit inner 2) (colorTagSelectorCircuit inner 3)
    ((colorConstraintWordCircuit inner).mapVar (![0, 1, 2, 3] : Fin 4 → Fin 7))
    colorEqualityCircuit (colorMembershipCircuit inner 4 1) (colorMembershipCircuit inner 2049 0)
  refine Eq.trans ?_ hterm.symm
  dsimp only
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·)
      (congrArg₂ (· + ·)
        (congrArg₂ (· * ·) (frontierColorTagSelector_reflect inner outer beta values 0 hroot) hconstraint)
        (congrArg₂ (· * ·) (frontierColorTagSelector_reflect inner outer beta values 1 hroot)
          (colorEqualityCircuit.frontierEvalLifted_reflect outer beta values)))
      (congrArg₂ (· * ·) (frontierColorTagSelector_reflect inner outer beta values 2 hroot) hmem1))
    (congrArg₂ (· * ·) (frontierColorTagSelector_reflect inner outer beta values 3 hroot) hmem0)

open Cslib Cslib.AffineDisperser.Li Polynomial in
theorem frontierColorPsiResidual_reflect (inner outer beta : List Bool)
    (values : List (List Bool)) (answer : List Bool)
    [Fact (Irreducible (modulus inner))] [Fact (Irreducible (modulus outer))]
    [CharP (AdjoinRoot (modulus outer)) 2]
    (he : 12 ≤ inner.length) (hcap : 2049 ≤ 2 ^ inner.length) (ho : 0 < outer.length)
    (hroot : aeval (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0) :
    frontierColorPsiResidual inner outer beta values answer = true ↔
      AdjoinRoot.mk (modulus outer) (decode answer) =
        ((colorPsiOuterWordCircuit inner outer beta).toField outer).eval
          (fun i => AdjoinRoot.mk (modulus outer) (decode (values[i.val]?.getD []))) := by
  have hm : polyOfBits (outer ++ [true]) = modulus outer := by
    rw [frontierPolyOfBits_eq_decode, decode_append]
    simp [modulus, decode, bit, add_comm]
  unfold frontierColorPsiResidual
  rw [List.isEmpty_iff, ← polyOfBits_polyMod_dvd_iff, hm, ← AdjoinRoot.mk_eq_zero,
    polyOfBits_polyAdd, frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode,
    map_add, add_eq_zero_iff_eq_neg, CharTwo.neg_eq,
    frontierColorPsi_reflect inner outer beta values he hcap ho hroot]

/-- The value of the lifted `ψ` circuit `colorPsiOuterWordCircuit inner outer beta` on seven packed
values, reduced modulo `outer` (`colorPsiEvalProgram_reflect`). The input is
`wirePair (wirePair outer (wirePair inner beta)) packedSevenValues`. -/
def colorPsiEvalProgram (z : List Bool) : List Bool :=
  let params := wirePairPrefix z
  let outer := wirePairPrefix params
  let inner := wirePairPrefix (wirePairSuffix params)
  let beta := wirePairSuffix (wirePairSuffix params)
  let code := colorCircuitCode (colorPsiOuterWordCircuit inner outer beta)
  Cslib.AffineDisperser.Li.polyMod
    (colorEvalPackedProgram (wirePair outer (wirePair (wirePairSuffix z) code))) (outer ++ [true])

/-- Outputs `[true]` exactly when the value computed by `colorPsiEvalProgram` is zero in
`GF(2)[X]/(outer)` (`colorPsiCheckProgram_reflect`). -/
def colorPsiCheckProgram (z : List Bool) : List Bool :=
  zeroProgram (colorPsiEvalProgram z)

/-- The first evolution rule. On `wirePair params (wirePair packedSevenValues nextAnswer)` it outputs
`[true]` exactly when the next answer equals the value of the lifted `ψ` circuit on the seven
values, in `GF(2)[X]/(outer)` (`colorPsiResidualProgram_reflect`). -/
def colorPsiResidualProgram (z : List Bool) : List Bool :=
  let params := wirePairPrefix z
  let outer := wirePairPrefix params
  let values := wirePairPrefix (wirePairSuffix z)
  let next := wirePairSuffix (wirePairSuffix z)
  zeroProgram (Cslib.AffineDisperser.Li.polyMod
    (Cslib.AffineDisperser.Li.polyAdd next (colorPsiEvalProgram (wirePair params values)))
    (outer ++ [true]))

attribute [local irreducible] colorPsiOuterWordCircuit colorCircuitCode
  colorEvalPackedProgram Cslib.AffineDisperser.Li.polyMod

theorem colorPsiEvalProgram_length (outer inner beta values : List Bool) :
    (colorPsiEvalProgram (wirePair (wirePair outer (wirePair inner beta)) values)).length ≤
      outer.length := by
  simp only [colorPsiEvalProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  exact frontierRemainder_length_le outer _

theorem colorPsiEvalProgram_reflect (inner outer beta : List Bool)
    (values : Fin 7 → List Bool) :
    AdjoinRoot.mk (modulus outer)
      (decode (colorPsiEvalProgram
        (wirePair (wirePair outer (wirePair inner beta)) (colorEvalValues values)))) =
      ((colorPsiOuterWordCircuit inner outer beta).toField outer).eval
        (fun i => AdjoinRoot.mk (modulus outer) (decode (values i))) := by
  simp only [colorPsiEvalProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  simp only [colorEvalPackedProgram_reflect,
    frontierRemainder_decode, mk_mod]
  exact evalColorWordCircuit_reflect outer values _

theorem colorPsiCheckProgram_reflect (inner outer beta : List Bool)
    (values : Fin 7 → List Bool) :
    colorPsiCheckProgram
      (wirePair (wirePair outer (wirePair inner beta)) (colorEvalValues values)) = [true] ↔
      ((colorPsiOuterWordCircuit inner outer beta).toField outer).eval
        (fun i => AdjoinRoot.mk (modulus outer) (decode (values i))) = 0 := by
  simp only [colorPsiCheckProgram, zeroProgram_eq, List.cons.injEq, and_true]
  rw [isZero_eq_true_iff,
    ← mk_decode_eq_zero_iff outer _
      (colorPsiEvalProgram_length outer inner beta (colorEvalValues values)),
    colorPsiEvalProgram_reflect]

theorem colorPsiResidualProgram_reflect (inner outer beta next : List Bool)
    (values : Fin 7 → List Bool) :
    colorPsiResidualProgram (wirePair (wirePair outer (wirePair inner beta))
      (wirePair (colorEvalValues values) next)) = [true] ↔
      AdjoinRoot.mk (modulus outer) (decode next) =
        ((colorPsiOuterWordCircuit inner outer beta).toField outer).eval
          (fun i => AdjoinRoot.mk (modulus outer) (decode (values i))) := by
  simp only [colorPsiResidualProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    zeroProgram_eq, List.cons.injEq, and_true]
  rw [isZero_eq_true_iff,
    ← mk_decode_eq_zero_iff outer _ (frontierRemainder_length_le outer _),
    frontierRemainder_decode, mk_mod, decode_frontierPolyAdd, map_add,
    colorPsiEvalProgram_reflect, add_eq_zero_iff_eq_neg,
    ← colorPsiEvalProgram_reflect inner outer beta values, ← map_neg, CharTwo.neg_eq]

theorem frontierColorPsiResidual_eq_legacy (inner outer beta next : List Bool)
    (values : Fin 7 → List Bool)
    [Fact (Irreducible (modulus inner))] [Fact (Irreducible (modulus outer))]
    [CharP (AdjoinRoot (modulus outer)) 2]
    (he : 12 ≤ inner.length) (hcap : 2049 ≤ 2 ^ inner.length) (ho : 0 < outer.length)
    (hroot : Polynomial.aeval (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0) :
    [frontierColorPsiResidual inner outer beta (List.ofFn values) next] =
      colorPsiResidualProgram (wirePair (wirePair outer (wirePair inner beta)) (wirePair (colorEvalValues values) next)) := by
  have hv : ∀ i : Fin 7, (List.ofFn values)[i.val]?.getD [] = values i := by
    intro i
    rw [List.getElem?_eq_getElem (by simp), Option.getD_some, List.getElem_ofFn]
  have h := frontierColorPsiResidual_reflect inner outer beta (List.ofFn values) next he hcap ho hroot
  rw [colorPsiResidualProgram, zeroProgram_eq]
  apply congrArg (fun b => [b])
  apply Bool.eq_iff_iff.mpr
  simp only [hv] at h
  exact h.trans (by
    simpa only [colorPsiResidualProgram, zeroProgram_eq, List.cons.injEq, and_true] using
      (colorPsiResidualProgram_reflect inner outer beta next values).symm)

theorem colorPsiResidualProgram_congr_decode (inner outer beta next : List Bool)
    (values values' : Fin 7 → List Bool) (h : ∀ i, decode (values i) = decode (values' i)) :
    colorPsiResidualProgram (wirePair (wirePair outer (wirePair inner beta)) (wirePair (colorEvalValues values) next)) =
    colorPsiResidualProgram (wirePair (wirePair outer (wirePair inner beta)) (wirePair (colorEvalValues values') next)) := by
  have he : (colorPsiResidualProgram
        (wirePair (wirePair outer (wirePair inner beta)) (wirePair (colorEvalValues values) next)) = [true]) ↔
      (colorPsiResidualProgram
        (wirePair (wirePair outer (wirePair inner beta)) (wirePair (colorEvalValues values') next)) = [true]) := by
    rw [colorPsiResidualProgram_reflect, colorPsiResidualProgram_reflect]
    simp only [h]
  simp only [colorPsiResidualProgram, zeroProgram_eq, List.cons.injEq, and_true] at he ⊢
  exact Bool.eq_iff_iff.mpr he

/-- For arbitrary answer words, `colorPsiCheckProgram` accepts exactly when the paper's `ψ`
(`apPrimePsi`, for the canonical color arithmetization over `GF(2)[X]/(inner)`), with its
coefficients mapped into `GF(2)[X]/(outer)` by sending the root to `beta`, vanishes at the decoded
values. -/
theorem colorPsiCheckProgram_paper (inner outer beta : List Bool)
    [Fact (Irreducible (modulus inner))]
    (he : 12 ≤ inner.length) (hcap : 2049 ≤ 2 ^ inner.length)
    (hmonic : (modulus inner).Monic)
    (hdegree : (modulus inner).natDegree = inner.length)
    (htag : Function.Injective (fun i : Fin 4 =>
      (AdjoinRoot.root (modulus inner)) ^ (i.val + 1)))
    (hroot : Polynomial.aeval
      (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0)
    (values : Fin 7 → List Bool) :
    colorPsiCheckProgram
      (wirePair (wirePair outer (wirePair inner beta)) (colorEvalValues values)) = [true] ↔
      MvPolynomial.eval
        (fun i => AdjoinRoot.mk (modulus outer) (decode (values i)))
        ((apPrimePsi
          (fun i : Fin 4 => (AdjoinRoot.root (modulus inner)) ^ (i.val + 1))
          (colorPsiCanonicalCA inner hcap hmonic hdegree)).map
          ((AdjoinRoot.liftAlgHom (modulus inner)
            (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
            (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom)) = 0 := by
  rw [colorPsiCheckProgram_reflect, ← PCP.BGHSV05.AlgCircuit.eval_poly,
    colorPsiOuterWordCircuit_poly inner outer beta he hcap hmonic hdegree htag hroot]

end
end PCP.HarshaSudan
