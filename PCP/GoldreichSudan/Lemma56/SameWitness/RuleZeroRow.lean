import PCP.GoldreichSudan.Lemma56.Regular.RuleStep

universe u v

namespace PCP.GoldreichSudan
section

noncomputable section

/-!
# Goldreich–Sudan Lemma 5.6: Rule Zero on the regular tape

Part of the proof of Lemma 5.6 of Goldreich–Sudan (*Locally Testable Codes and PCPs of
Almost-Linear Length*) for the regular Arora–Lund–Motwani–Sudan–Szegedy (ALMSS) verifier.
Rule Zero `(R₀)` is the recurrence linking the level-zero and level-one restrictions of the
merged polynomial: the level-one value equals a combination of three level-zero values weighted
by the constraint-table extension `Lhat`, plus a Booleanity term `x² - x`. The file shows that
acceptance decodes this row to its field equation, bounds the probability that the Rule-Zero
defect polynomial of a low-degree `P` is nonzero at the verifier's common vector, and concludes
(`almssRegularSupportedVerifierData_ruleZero_of_lowRejection`) that a polynomial close to the
decoded point oracle of a low-rejection proof satisfies `RuleZero`.
-/

/-- Acceptance of the ALMSS verifier decodes the Rule-Zero row of the curve check to its field
equation over `K`, including the characteristic-two Booleanity term. -/
theorem almssVerifierData_accepts_ruleZero_field
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssVerifierRandomness K m)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      Sym (ZMod 2) (ellPP h m * k))
    (haccept :
      (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).accepts
          L R X) :
    let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    let value := almssResponseDecode b (V.view L X R)
    (∑ i : Fin 3, alphaCoord m R.batch.common i.castSucc *
        (∑ r : Fin (ellPP h m),
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
            (almssForcedScalar scalar
              (almssRuleZeroBatchNode (Fin.castSucc (Fin.succ i)))) ^ (r : ℕ))) *
          almssConstraintTableLhat H
            (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L)
            (fun i => alphaCoord m R.batch.common i.castSucc)
            (fun i => zBlock m R.batch.common i.castSucc) +
        alphaCoord m R.batch.common 3 * zeroOneCheckₗ K
          (∑ r : Fin (ellPP h m),
            value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
              (almssForcedScalar scalar (almssRuleZeroBatchNode 4)) ^ (r : ℕ)) -
        ∑ r : Fin (ellPP h m),
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
            (almssForcedScalar scalar (almssRuleZeroBatchNode 0)) ^ (r : ℕ) = 0 := by
  dsimp
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  let value := almssResponseDecode b (V.view L X R)
  have hbits : ∀ j : Fin k,
      ∑ z : Fin ((p + 3) * (ellPP h m * k)),
        almssRuleZeroCurveRowBits b (alphaCoord m R.batch.common)
          (almssConstraintTableLhat H
            (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L)
            (fun i => alphaCoord m R.batch.common i.castSucc)
            (fun i => zBlock m R.batch.common i.castSucc))
          (fun q => almssForcedScalar scalar (almssRuleZeroBatchNode q)) j z *
          almssResponseBits b value z = 0 := by
    intro j
    have hrow := almssVerifierData_accepts_batchRow enum levelTag blockTag Eorig Eaux
      hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict
      scalar hcard L R X haccept
      (almssRuleZeroBatchNode (p := p) (h := h) (m := m) (0 : Fin 5)) j
    change ∑ z : Fin ((p + 3) * (ellPP h m * k)),
      almssRuleZeroCurveRowBits b (alphaCoord m R.batch.common)
        (almssConstraintTableLhat H
          (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L)
          (fun i => alphaCoord m R.batch.common i.castSucc)
          (fun i => zBlock m R.batch.common i.castSucc))
        (fun q => almssForcedScalar scalar (almssRuleZeroBatchNode q)) j z *
        almssResponseBits b value z = 0 at hrow
    exact hrow
  exact almssRuleZeroCurveRow_field_eq_zero_of_bits b (alphaCoord m R.batch.common)
    (almssConstraintTableLhat H
      (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L)
      (fun i => alphaCoord m R.batch.common i.castSucc)
      (fun i => zBlock m R.batch.common i.castSucc))
    (fun q => almssForcedScalar scalar (almssRuleZeroBatchNode q)) value hbits

/-- The same Rule-Zero field equation for the regular verifier. It follows from the previous
theorem because the regular view and the bounded-address view are equal. -/
theorem almssRegularSupportedVerifierData_accepts_ruleZero_field
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode.{u} p h m) < Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssRegularVerifierRandomness K p h m scalar)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k))
    (haccept :
      (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).accepts
          L R X) :
    let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    let value := almssResponseDecode b (V.view L X R)
    (∑ i : Fin 3, alphaCoord m R.batch.1.common i.castSucc *
        (∑ r : Fin (ellPP h m),
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
            (almssForcedScalar scalar
              (almssRuleZeroBatchNode (Fin.castSucc (Fin.succ i)))) ^ (r : ℕ))) *
          almssConstraintTableLhat H
            (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L)
            (fun i => alphaCoord m R.batch.1.common i.castSucc)
            (fun i => zBlock m R.batch.1.common i.castSucc) +
        alphaCoord m R.batch.1.common 3 * zeroOneCheckₗ K
          (∑ r : Fin (ellPP h m),
            value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
              (almssForcedScalar scalar (almssRuleZeroBatchNode 4)) ^ (r : ℕ)) -
        ∑ r : Fin (ellPP h m),
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
            (almssForcedScalar scalar (almssRuleZeroBatchNode 0)) ^ (r : ℕ) = 0 := by
  classical
  let Vreg := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b
    hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let Vold := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  let Rold := almssVerifierRandomnessOfRegular R
  let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    scalar X
  have hview := almssRegularSupportedVerifierData_view_lift enum levelTag blockTag Eorig Eaux
    hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    hfresh L R X
  have hold : Vold.accepts L Rold Xold := by
    unfold LinearInnerVerifierData.accepts at haccept ⊢
    have hcond : Vold.cond L Rold = Vreg.cond L R := by rfl
    rw [hcond, hview]
    simpa [Vreg] using haccept
  have hfield := almssVerifierData_accepts_ruleZero_field enum levelTag blockTag Eorig Eaux
    hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    L Rold Xold hold
  dsimp [Rold, Xold] at hfield
  rw [hview] at hfield
  dsimp [Vreg, almssVerifierRandomnessOfRegular]
  exact hfield

/-! ### The common-vector Rule-Zero defect -/

/-- The Rule-Zero defect polynomial in the common-vector variables: the level-one restriction of
`P` minus `(R₀)` applied to the level-zero restriction of `P`. It vanishes identically exactly
when the two restrictions satisfy Rule Zero. -/
def almssRuleZeroDefectPolynomial
    {K : Type*} [Field K] {m : ℕ}
    (levelTag : Fin (mPrime m + 2) → K)
    (Lhat : MvPolynomial (Fin (AlmssConstraintTableDim m)) K)
    (P : MvPolynomial (Fin (mPrime m + 1)) K) :
    MvPolynomial (Fin (mPrime m)) K :=
  almssLevelPolynomial (levelTag (almssLevelIndex 1 (by omega))) P -
    ruleZeroPolynomial Lhat
      (almssLevelPolynomial (levelTag (almssLevelIndex 0 (by omega))) P)

/-- Evaluating the Rule-Zero defect at a batch's common vector gives the five-point Rule-Zero
expression in values of `P`, including the Booleanity term of the fourth value. -/
theorem almssRuleZeroDefectPolynomial_eval_batch
    {K : Type*} [Field K] {m : ℕ}
    (levelTag : Fin (mPrime m + 2) → K)
    (Lhat : MvPolynomial (Fin (AlmssConstraintTableDim m)) K)
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (r : AlmssBatchRandomness K m) :
    MvPolynomial.eval r.common (almssRuleZeroDefectPolynomial levelTag Lhat P) =
      MvPolynomial.eval (almssRuleZeroBatchPoint levelTag r 0) P -
        ((∑ i : Fin 3, alphaCoord m r.common i.castSucc *
            MvPolynomial.eval
              (almssRuleZeroBatchPoint levelTag r (Fin.castSucc (Fin.succ i))) P) *
          MvPolynomial.eval
            (almssConstraintTableAssignment
              (fun i : Fin 3 => alphaCoord m r.common i.castSucc)
              (fun i : Fin 3 => zBlock m r.common i.castSucc)) Lhat +
        alphaCoord m r.common 3 *
          (MvPolynomial.eval (almssRuleZeroBatchPoint levelTag r 4) P ^ 2 -
            MvPolynomial.eval (almssRuleZeroBatchPoint levelTag r 4) P)) := by
  have hfour :
      almssRuleZeroBatchPoint levelTag r (4 : Fin 5) =
        Fin.cons (levelTag (almssLevelIndex 0 (by omega)))
          (padZero m (zBlock m r.common (3 : Fin 4))) := by
    rfl
  rw [hfour]
  simp [almssRuleZeroDefectPolynomial, almssLevelPolynomial_eval,
    ruleZeroPolynomial_eval, almssRuleZeroBatchPoint]

/-- If `P` has total degree at most `dParam h m` and `Lhat` has total degree at most
`AlmssConstraintTableDim m * (|H| - 1)`, the Rule-Zero defect has total degree at most
`1 + 2 * dParam h m`; this is the bound used for Schwartz–Zippel in the common vector. -/
theorem almssRuleZeroDefectPolynomial_totalDegree_le
    {K : Type*} [Field K] {h m : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (hh : 0 < h)
    (levelTag : Fin (mPrime m + 2) → K)
    (Lhat : MvPolynomial (Fin (AlmssConstraintTableDim m)) K)
    (hLhat : Lhat.totalDegree ≤ AlmssConstraintTableDim m * (H.card - 1))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree ≤ dParam h m) :
    (almssRuleZeroDefectPolynomial levelTag Lhat P).totalDegree ≤
      1 + 2 * dParam h m := by
  have hHcard : H.card = h := by
    simpa using (Fintype.card_congr enum).symm
  have hdim : AlmssConstraintTableDim m ≤ mPrime m := by
    simp only [AlmssConstraintTableDim, mPrime]
    omega
  have hcardSub : H.card - 1 ≤ h := by omega
  have hLbudget : Lhat.totalDegree ≤ dParam h m := by
    refine hLhat.trans ?_
    calc
      AlmssConstraintTableDim m * (H.card - 1) ≤ mPrime m * h :=
        Nat.mul_le_mul hdim hcardSub
      _ ≤ 2 * mPrime m * h := by
        simpa [Nat.mul_assoc] using
          (Nat.le_mul_of_pos_left (mPrime m * h) (by norm_num : 0 < (2 : ℕ)))
      _ = dParam h m := by simp [dParam]
  have hPzero :
      (almssLevelPolynomial (levelTag (almssLevelIndex 0 (by omega))) P).totalDegree ≤
        dParam h m :=
    (almssLevelPolynomial_totalDegree_le _ P).trans hP
  have hPone :
      (almssLevelPolynomial (levelTag (almssLevelIndex 1 (by omega))) P).totalDegree ≤
        dParam h m :=
    (almssLevelPolynomial_totalDegree_le _ P).trans hP
  have hrule :
      (ruleZeroPolynomial Lhat
        (almssLevelPolynomial (levelTag (almssLevelIndex 0 (by omega))) P)).totalDegree ≤
          1 + 2 * dParam h m := by
    refine (ruleZeroPolynomial_totalDegree_le Lhat
      (almssLevelPolynomial (levelTag (almssLevelIndex 0 (by omega))) P)).trans ?_
    apply max_le
    · omega
    · omega
  unfold almssRuleZeroDefectPolynomial
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by omega) hrule)

/-- On an accepting regular tape, the decoded curve satisfies the Rule-Zero equation at all five
designated nodes. -/
theorem almssRegularSupportedVerifierData_ruleZero_curve_defect_eq_zero
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode.{u} p h m) < Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssRegularVerifierRandomness K p h m scalar)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k))
    (haccept :
      (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).accepts
          L R X) :
    let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
      scalar X
    let curve := almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
      R.batch.1 scalar R.anchorPoint
    (∑ i : Fin 3, alphaCoord m R.batch.1.common i.castSucc *
        (almssDecodedCurveOracle b Xold curve).eval
          (almssForcedScalar scalar
            (almssRuleZeroBatchNode (Fin.castSucc (Fin.succ i))))) *
        almssConstraintTableLhat H
          (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L)
          (fun i => alphaCoord m R.batch.1.common i.castSucc)
          (fun i => zBlock m R.batch.1.common i.castSucc) +
      alphaCoord m R.batch.1.common 3 * zeroOneCheckₗ K
        ((almssDecodedCurveOracle b Xold curve).eval
          (almssForcedScalar scalar (almssRuleZeroBatchNode 4))) -
      (almssDecodedCurveOracle b Xold curve).eval
        (almssForcedScalar scalar (almssRuleZeroBatchNode 0)) = 0 := by
  classical
  let Vreg := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b
    hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let Rold := almssVerifierRandomnessOfRegular R
  let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    scalar X
  let curve := almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    R.batch.1 scalar R.anchorPoint
  let value := almssResponseDecode b (Vreg.view L X R)
  have hfield := almssRegularSupportedVerifierData_accepts_ruleZero_field enum levelTag blockTag
    Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict
    scalar hcard hfresh L R X haccept
  have hview := almssRegularSupportedVerifierData_view_lift enum levelTag blockTag Eorig Eaux
    hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    hfresh L R X
  have hcoef : ∀ t : Fin (ellPP h m),
      almssAnswerDecode b
          (Xold (Sum.inr (almssProofAddressEquiv (K := K) h m
            (Sum.inr (Sum.inr curve))))) t =
        value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t := by
    intro t
    have ht := almssVerifierData_view_proof_coord enum levelTag blockTag Eorig Eaux
      hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar
      hcard L Rold Xold (⟨2, by decide⟩ : Fin 3) t
    dsimp only at ht
    rw [hview] at ht
    simpa [value, Vreg, Rold, Xold, curve, almssVerifierRandomnessOfRegular,
      almssThreeProofQueries, almssVerifierQueryAddresses, almssBatchQueryAddresses,
      almssVerifierBatchCurve] using ht.symm
  have hcurve : ∀ q : Fin 5,
      (almssDecodedCurveOracle b Xold curve).eval
          (almssForcedScalar scalar (almssRuleZeroBatchNode q)) =
        ∑ t : Fin (ellPP h m),
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t *
            (almssForcedScalar scalar (almssRuleZeroBatchNode q)) ^ (t : ℕ) := by
    intro q
    rw [almssDecodedCurveOracle_eval]
    apply Finset.sum_congr rfl
    intro t ht
    rw [hcoef t]
  dsimp [Vreg, value] at hfield
  change
    (∑ i : Fin 3, alphaCoord m R.batch.1.common i.castSucc *
        (almssDecodedCurveOracle b Xold curve).eval
          (almssForcedScalar scalar
            (almssRuleZeroBatchNode (Fin.castSucc (Fin.succ i))))) *
        almssConstraintTableLhat H
          (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L)
          (fun i => alphaCoord m R.batch.1.common i.castSucc)
          (fun i => zBlock m R.batch.1.common i.castSucc) +
      alphaCoord m R.batch.1.common 3 * zeroOneCheckₗ K
        ((almssDecodedCurveOracle b Xold curve).eval
          (almssForcedScalar scalar (almssRuleZeroBatchNode 4))) -
      (almssDecodedCurveOracle b Xold curve).eval
        (almssForcedScalar scalar (almssRuleZeroBatchNode 0)) = 0
  simp_rw [hcurve]
  exact hfield

set_option maxHeartbeats 800000 in
/-- For `P` of total degree at most `dParam h m`, the probability that the Rule-Zero defect is
nonzero at the regular verifier's common vector is at most
`3r + dist(f, eval P) + dParam / (|K| - 1) + ellPP / |Fresh|`, where `r` is the rejection
probability and `f` the decoded point oracle. -/
theorem almssRegularSupportedVerifierData_ruleZero_eventProb_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode.{u} p h m) < Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree ≤ dParam h m) :
    let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    let Lhat := almssConstraintTablePolynomial H
      (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L)
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      MvPolynomial.eval R.batch.1.common
        (almssRuleZeroDefectPolynomial levelTag Lhat P) ≠ 0) ≤
      3 * V.rejProb L X +
        PCP.ALMSS.dist (almssDecodedPointOracle hh b
          (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
          (fun x => MvPolynomial.eval x P) +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
        (ellPP h m : ℕ) / (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ) := by
  classical
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    scalar X
  let f : (Fin (mPrime m + 1) → K) → K := almssDecodedPointOracle hh b Xold
  let B : ((Fin (mPrime m + 1) → K) × (Fin (mPrime m + 1) → K)) → Polynomial K :=
    almssDecodedLineOracle (hh := hh) b Xold
  let Lhat := almssConstraintTablePolynomial H
    (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L)
  let D := almssRuleZeroDefectPolynomial levelTag Lhat P
  let inputBad : AlmssRegularVerifierRandomness K p h m scalar → Prop := fun R =>
    MvPolynomial.eval R.batch.1.common D ≠ 0
  let acceptBad : AlmssRegularVerifierRandomness K p h m scalar → Prop :=
    fun R => ¬ V.accepts L R X
  let lineBad : AlmssRegularVerifierRandomness K p h m scalar → Prop := fun R =>
    let curve := almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst
      nodesRestrict scalar R
    let point := curveEval curve (R.curveParameter : K)
    (B (point, R.lineDirection)).eval (R.lineParameter : K) ≠
      f (fun j => point j + (R.lineParameter : K) * R.lineDirection j)
  let curveBad : AlmssRegularVerifierRandomness K p h m scalar → Prop := fun R =>
    let A := almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo
      nodesFirst hnodesFirst nodesRestrict scalar R
    (B A.2.2.1).eval 0 ≠
      (almssDecodedCurveOracle b Xold A.2.2.2).eval (R.curveParameter : K)
  let Q : AlmssGenuineBatchRandomness (K := K) m →
      (Fin (mPrime m + 1) → K) → MvPolynomial (Fin 1) K := fun r anchorPoint =>
    Polynomial.toMvPolynomial (0 : Fin 1)
      (almssDecodedCurveOracle b Xold
        (almssAnchoredBatchCurve
          (fun j => (levelTag j : K)) (fun j => (blockTag j : K)) (fun j => (enum j : K))
          nodesTwo nodesFirst nodesRestrict r scalar anchorPoint))
  let correctionGood : AlmssRegularVerifierRandomness K p h m scalar → Prop := fun R =>
    let curve := almssAnchoredBatchCurve
      (fun j => (levelTag j : K)) (fun j => (blockTag j : K)) (fun j => (enum j : K))
      nodesTwo nodesFirst nodesRestrict R.batch.1 scalar R.anchorPoint
    let point := curveEval curve (R.curveParameter : K)
    (B (point, R.lineDirection)).eval (R.lineParameter : K) =
        f (fun j => point j + (R.lineParameter : K) * R.lineDirection j) ∧
      MvPolynomial.eval (fun _ : Fin 1 => (R.curveParameter : K))
          (Q R.batch R.anchorPoint) =
        (B (point, R.lineDirection)).eval 0 ∧
      ∃ n : AlmssBatchNode.{u} p h m,
        MvPolynomial.eval (fun _ : Fin 1 => (scalar (.inl n) : K))
            (Q R.batch R.anchorPoint) ≠
          MvPolynomial.eval
            (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
              (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict R.batch.1 n) P
  have hcover : ∀ R, inputBad R →
      acceptBad R ∨ lineBad R ∨ curveBad R ∨ correctionGood R := by
    intro R hinput
    by_cases haccept : V.accepts L R X
    · let curve := almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst
        nodesRestrict scalar R
      let point := curveEval curve (R.curveParameter : K)
      by_cases hline :
          (B (point, R.lineDirection)).eval (R.lineParameter : K) ≠
            f (fun j => point j + (R.lineParameter : K) * R.lineDirection j)
      · exact Or.inr (Or.inl (by simpa [lineBad] using hline))
      · by_cases hcurve :
            (B (point, R.lineDirection)).eval 0 ≠
              (almssDecodedCurveOracle b Xold curve).eval (R.curveParameter : K)
        · exact Or.inr (Or.inr (Or.inl (by simpa [curveBad, curve, point,
              almssRegularSupportedVerifierQueryAddresses, almssBatchQueryAddresses,
              almssLineThrough, almssRegularVerifierCurve, almssGenuineBatchCurveOf,
              almssRegularVerifierSupportedCurveAddress,
              almssRegularVerifierGenuineCurveAddress] using hcurve)))
        · refine Or.inr (Or.inr (Or.inr ?_))
          refine ⟨not_ne_iff.mp hline, ?_, ?_⟩
          · have hcurve' := not_ne_iff.mp hcurve
            dsimp [Q]
            rw [MvPolynomial.eval_toMvPolynomial]
            exact hcurve'.symm
          · have hsum :
                (∑ i : Fin 3, alphaCoord m R.batch.1.common i.castSucc *
                    MvPolynomial.eval (fun _ : Fin 1 =>
                      (scalar (.inl
                        (almssRuleZeroBatchNode (Fin.castSucc (Fin.succ i)))) : K))
                      (Q R.batch R.anchorPoint)) *
                    almssConstraintTableLhat H
                      (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L)
                      (fun i => alphaCoord m R.batch.1.common i.castSucc)
                      (fun i => zBlock m R.batch.1.common i.castSucc) +
                  alphaCoord m R.batch.1.common 3 * zeroOneCheckₗ K
                    (MvPolynomial.eval (fun _ : Fin 1 =>
                      (scalar (.inl (almssRuleZeroBatchNode 4)) : K))
                      (Q R.batch R.anchorPoint)) -
                  MvPolynomial.eval (fun _ : Fin 1 =>
                    (scalar (.inl (almssRuleZeroBatchNode 0)) : K))
                    (Q R.batch R.anchorPoint) = 0 := by
              have hrow :=
                almssRegularSupportedVerifierData_ruleZero_curve_defect_eq_zero
                  enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst
                  hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh L R X
                  (by simpa [V] using haccept)
              simpa [Q, Xold, almssVerifierBatchCurve, almssRegularVerifierCurve,
                almssGenuineBatchCurveOf, almssForcedScalar_apply,
                MvPolynomial.eval_toMvPolynomial] using hrow
            have hnode : ∃ n : AlmssBatchNode.{u} p h m,
                MvPolynomial.eval (fun _ : Fin 1 => (scalar (.inl n) : K))
                    (Q R.batch R.anchorPoint) ≠
                  MvPolynomial.eval
                    (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                      (fun j => (blockTag j : K)) (fun j => (enum j : K))
                      nodesTwo nodesFirst nodesRestrict R.batch.1 n) P := by
              by_contra hno
              have hall : ∀ n : AlmssBatchNode.{u} p h m,
                  MvPolynomial.eval (fun _ : Fin 1 => (scalar (.inl n) : K))
                      (Q R.batch R.anchorPoint) =
                    MvPolynomial.eval
                      (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                        (fun j => (blockTag j : K)) (fun j => (enum j : K))
                        nodesTwo nodesFirst nodesRestrict R.batch.1 n) P := by
                intro n
                apply not_ne_iff.mp
                intro hn
                exact hno ⟨n, hn⟩
              have hfirst :
                  (∑ i : Fin 3, alphaCoord m R.batch.1.common i.castSucc *
                      MvPolynomial.eval
                        (almssRuleZeroBatchPoint levelTag R.batch.1
                          (Fin.castSucc (Fin.succ i))) P) =
                    ∑ i : Fin 3, alphaCoord m R.batch.1.common i.castSucc *
                      MvPolynomial.eval (fun _ : Fin 1 =>
                        (scalar (.inl
                          (almssRuleZeroBatchNode (Fin.castSucc (Fin.succ i)))) : K))
                        (Q R.batch R.anchorPoint) := by
                apply Finset.sum_congr rfl
                intro i hi
                rw [hall (almssRuleZeroBatchNode (Fin.castSucc (Fin.succ i)))]
                rfl
              have hallFour :
                  MvPolynomial.eval (fun _ : Fin 1 =>
                      (scalar (.inl (almssRuleZeroBatchNode 4)) : K))
                      (Q R.batch R.anchorPoint) =
                    MvPolynomial.eval
                      (almssRuleZeroBatchPoint levelTag R.batch.1 4) P := by
                simpa only [almssBatchPoint, almssRuleZeroBatchNode] using
                  hall (almssRuleZeroBatchNode 4)
              have hallZero :
                  MvPolynomial.eval (fun _ : Fin 1 =>
                      (scalar (.inl (almssRuleZeroBatchNode 0)) : K))
                      (Q R.batch R.anchorPoint) =
                    MvPolynomial.eval
                      (almssRuleZeroBatchPoint levelTag R.batch.1 0) P := by
                simpa only [almssBatchPoint, almssRuleZeroBatchNode] using
                  hall (almssRuleZeroBatchNode 0)
              have hzeroP :
                  (∑ i : Fin 3, alphaCoord m R.batch.1.common i.castSucc *
                      MvPolynomial.eval
                        (almssRuleZeroBatchPoint levelTag R.batch.1
                          (Fin.castSucc (Fin.succ i))) P) *
                      almssConstraintTableLhat H
                        (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L)
                        (fun i => alphaCoord m R.batch.1.common i.castSucc)
                        (fun i => zBlock m R.batch.1.common i.castSucc) +
                    alphaCoord m R.batch.1.common 3 *
                      (MvPolynomial.eval
                          (almssRuleZeroBatchPoint levelTag R.batch.1 4) P ^ 2 -
                        MvPolynomial.eval
                          (almssRuleZeroBatchPoint levelTag R.batch.1 4) P) -
                    MvPolynomial.eval
                      (almssRuleZeroBatchPoint levelTag R.batch.1 0) P = 0 := by
                rw [hfirst]
                rw [← hallFour]
                rw [← hallZero]
                rw [← zeroOneCheckₗ_apply]
                simpa [almssBatchPoint, almssRuleZeroBatchNode] using hsum
              have hDzero : MvPolynomial.eval R.batch.1.common D = 0 := by
                rw [show D = almssRuleZeroDefectPolynomial levelTag Lhat P by rfl]
                rw [almssRuleZeroDefectPolynomial_eval_batch]
                have heq := sub_eq_zero.mp hzeroP
                apply sub_eq_zero.mpr
                simpa [Lhat, almssConstraintTableLhat] using heq.symm
              exact hinput (by simpa [inputBad] using hDzero)
            exact hnode
    · exact Or.inl haccept
  have haccProb : Probability.eventProb acceptBad = V.rejProb L X := by rfl
  have hlineProb : Probability.eventProb lineBad ≤ V.rejProb L X := by
    simpa [lineBad, V, f, B, Xold, almssRegularSupportedVerifierQueryAddresses,
      almssBatchQueryAddresses, almssLineThrough] using
      (almssRegularSupportedVerifierData_decodedLine_rejection_le enum levelTag blockTag Eorig Eaux
        hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
        hfresh L X)
  have hcurveProb : Probability.eventProb curveBad ≤ V.rejProb L X := by
    simpa only [curveBad, V, f, B, Xold, almssRegularVerifierSupportedCurveAddress,
      almssRegularVerifierGenuineCurveAddress, almssRegularVerifierCurve,
      almssGenuineBatchCurveOf] using
      (almssRegularSupportedVerifierData_decodedCurve_rejection_le enum levelTag blockTag Eorig Eaux
        hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
        hfresh L X)
  have hcorrProb : Probability.eventProb correctionGood ≤
      PCP.ALMSS.dist f (fun x => MvPolynomial.eval x P) +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) / (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ) := by
    have hB : ∀ ab, (B ab).natDegree ≤ dParam h m := by
      intro ab
      exact almssDecodedLineOracle_degree (hh := hh) b Xold ab
    have hQ : ∀ r anchorPoint, (Q r anchorPoint).totalDegree ≤ ellPP h m := by
      intro r anchorPoint
      exact almssDecodedCurveOracle_toMvPolynomial_totalDegree_le hh b Xold
        (almssAnchoredBatchCurve
          (fun j => (levelTag j : K)) (fun j => (blockTag j : K)) (fun j => (enum j : K))
          nodesTwo nodesFirst nodesRestrict r scalar anchorPoint)
    have hcorr := almssRegular_supportedCurveCorrection_eventProb_le
      (levelTag := levelTag) (blockTag := blockTag) (enum := enum)
      (nodesTwo := nodesTwo) (nodesFirst := nodesFirst) (hnodesFirst := hnodesFirst)
      (nodesRestrict := nodesRestrict) (scalar := scalar) (hcard := hcard) (hfresh := hfresh)
      (A := f) (B := B) (P := P) (hB := hB) (hP := hP) (Q := Q) (hQ := hQ)
      (hdegree := by
        have hcardAnchored :
            Fintype.card (AlmssAnchoredBatchNode.{u, v} p h m) =
              Fintype.card (AlmssBatchNode.{u} p h m) + 1 := by
          simp [AlmssAnchoredBatchNode]
        rw [hcardAnchored]
        have hmul := Nat.mul_le_mul_left (dParam h m) hcard
        simpa [ellPP, Nat.mul_comm] using hmul)
    simpa [correctionGood, Q, f, B, Xold, almssRegularVerifierCurve,
      almssGenuineBatchCurveOf, MvPolynomial.eval_toMvPolynomial] using hcorr
  have htotal : Probability.eventProb inputBad ≤
      Probability.eventProb acceptBad + Probability.eventProb lineBad +
        (Probability.eventProb curveBad + Probability.eventProb correctionGood) := by
    have hsplit := Probability.eventProb_union3_le
      (Ω := AlmssRegularVerifierRandomness K p h m scalar)
      (Bad := inputBad) (A := acceptBad) (B := lineBad)
      (C := fun R => curveBad R ∨ correctionGood R) hcover
    exact hsplit.trans (add_le_add_right (Probability.eventProb_or_le curveBad correctionGood) _)
  change Probability.eventProb inputBad ≤
    3 * V.rejProb L X + PCP.ALMSS.dist f (fun x => MvPolynomial.eval x P) +
      (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
        (ellPP h m : ℕ) / (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ)
  calc
    Probability.eventProb inputBad ≤
        Probability.eventProb acceptBad + Probability.eventProb lineBad +
          (Probability.eventProb curveBad + Probability.eventProb correctionGood) := htotal
    _ ≤ 3 * V.rejProb L X + PCP.ALMSS.dist f (fun x => MvPolynomial.eval x P) +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) / (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ) := by
      rw [haccProb]
      linarith [hlineProb, hcurveProb, hcorrProb]

set_option maxHeartbeats 1200000 in
/-- **Lemma 5.6, Rule Zero.** If the regular verifier rejects with probability at most `10⁻⁶`, the
field is large, and `P` has total degree at most `dParam h m` and is within distance `1/50000` of
the decoded point oracle, then the level-zero and level-one restrictions of `P` satisfy
`RuleZero`. -/
theorem almssRegularSupportedVerifierData_ruleZero_of_lowRejection
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (hm : mPrime m ≤ h) (hp : p + 1 ≤ h)
    (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode.{u} p h m) < Fintype.card K)
    (hfield : 100000 * (dParam h m + 1) ^ 3 ≤ Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree ≤ dParam h m)
    (hrej :
      (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).rejProb
          L X ≤ 1 / 1000000)
    (hdistance :
      PCP.ALMSS.dist (almssDecodedPointOracle hh b
        (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
        (fun x => MvPolynomial.eval x P) ≤ 1 / 50000) :
    RuleZero m
      (almssConstraintTableLhat H
        (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L))
      (fun u => MvPolynomial.eval
        (Fin.cons (levelTag (almssLevelIndex 0 (by omega))) u) P)
      (fun u => MvPolynomial.eval
        (Fin.cons (levelTag (almssLevelIndex 1 (by omega))) u) P) := by
  classical
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let Lhat := almssConstraintTablePolynomial H
    (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L)
  let D := almssRuleZeroDefectPolynomial levelTag Lhat P
  have hLhat : Lhat.totalDegree ≤ AlmssConstraintTableDim m * (H.card - 1) := by
    exact almssConstraintTablePolynomial_totalDegree_le H
      (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L)
  have hDdegree : D.totalDegree ≤ 1 + 2 * dParam h m := by
    exact almssRuleZeroDefectPolynomial_totalDegree_le enum hh levelTag Lhat hLhat P hP
  have hsmall :
      3 * V.rejProb L X +
          PCP.ALMSS.dist (almssDecodedPointOracle hh b
            (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
              scalar X))
            (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) / (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ) < 1 / 8 := by
    exact almssRegularSupportedVerifierData_lowRejection_error_lt_one_eighth
      scalar hh hm hp hfield (by simpa [V] using hrej) hdistance
  by_contra hrule
  have hDne : D ≠ 0 := by
    intro hDzero
    apply hrule
    intro u
    have hzeroEval : MvPolynomial.eval u D = 0 := by
      rw [hDzero]
      simp
    have hdefect :
        MvPolynomial.eval
            (Fin.cons (levelTag (almssLevelIndex 1 (by omega))) u) P -
          ((∑ i : Fin 3, alphaCoord m u i.castSucc *
              MvPolynomial.eval
                (Fin.cons (levelTag (almssLevelIndex 0 (by omega)))
                  (padZero m (zBlock m u i.castSucc))) P) *
            almssConstraintTableLhat H
              (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L)
              (fun i => alphaCoord m u i.castSucc)
              (fun i => zBlock m u i.castSucc) +
          alphaCoord m u 3 *
            (MvPolynomial.eval
                (Fin.cons (levelTag (almssLevelIndex 0 (by omega)))
                  (padZero m (zBlock m u 3))) P ^ 2 -
              MvPolynomial.eval
                (Fin.cons (levelTag (almssLevelIndex 0 (by omega)))
                  (padZero m (zBlock m u 3))) P)) = 0 := by
      simpa [D, Lhat, almssRuleZeroDefectPolynomial, almssLevelPolynomial_eval,
        ruleZeroPolynomial_eval, almssConstraintTableLhat] using hzeroEval
    exact sub_eq_zero.mp hdefect
  have hzeroProb := PCP.mvPolynomial_zero_eventProb_le_totalDegree_div_card D hDne
  have hdegreeRatio :
      (D.totalDegree : ℝ) / (Fintype.card K : ℝ) ≤
        ((1 + 2 * dParam h m : ℕ) : ℝ) / (Fintype.card K : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hDdegree) (by positivity)
  have hcomp := Probability.eventProb_not_eq_one_sub
    (fun u : Fin (mPrime m) → K => MvPolynomial.eval u D = 0)
  change Probability.eventProb (fun u : Fin (mPrime m) → K => MvPolynomial.eval u D ≠ 0) =
    1 - Probability.eventProb (fun u : Fin (mPrime m) → K => MvPolynomial.eval u D = 0) at hcomp
  have hlowerUniform :
      1 - ((1 + 2 * dParam h m : ℕ) : ℝ) / (Fintype.card K : ℝ) ≤
        Probability.eventProb (fun u : Fin (mPrime m) → K => MvPolynomial.eval u D ≠ 0) := by
    rw [hcomp]
    linarith
  let E : (Fin (mPrime m) → K) → Prop := fun u => MvPolynomial.eval u D ≠ 0
  have hmarg := almssRegularVerifierRandomness_common_eventProb_eq
    nodesFirst hnodesFirst scalar hfresh E
  have hlower :
      1 - ((1 + 2 * dParam h m : ℕ) : ℝ) / (Fintype.card K : ℝ) ≤
        Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
          MvPolynomial.eval R.batch.1.common D ≠ 0) := by
    rw [hmarg]
    exact hlowerUniform
  have hupper := almssRegularSupportedVerifierData_ruleZero_eventProb_le
    enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst hnodesFirst
    nodesRestrict hnodesRestrict scalar hcard hfresh L X P hP
  have hdPlus : dParam h m + 1 ≤ (dParam h m + 1) ^ 3 :=
    Nat.le_pow (by norm_num)
  have htwodeg : 2 * (1 + 2 * dParam h m) ≤ Fintype.card K := by
    calc
      2 * (1 + 2 * dParam h m) ≤ 6 * (dParam h m + 1) := by omega
      _ ≤ 6 * (dParam h m + 1) ^ 3 := Nat.mul_le_mul_left 6 hdPlus
      _ ≤ 100000 * (dParam h m + 1) ^ 3 := by
        exact Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ Fintype.card K := hfield
  have hqpos : (0 : ℝ) < Fintype.card K := by positivity
  have htwodegReal :
      (2 : ℝ) * (1 + 2 * dParam h m : ℕ) ≤ Fintype.card K := by
    exact_mod_cast htwodeg
  have hratio :
      ((1 + 2 * dParam h m : ℕ) : ℝ) / (Fintype.card K : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hqpos]
    linarith
  have hbase :
      (1 / 8 : ℝ) ≤
        1 - ((1 + 2 * dParam h m : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
    linarith
  simpa [V, Lhat, D] using
    (not_lt_of_ge (hbase.trans (hlower.trans hupper)) hsmall)

end

end
end PCP.GoldreichSudan
