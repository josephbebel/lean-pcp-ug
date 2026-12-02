import PCP.GoldreichSudan.Lemma56.SameWitness.RuleZeroRow

universe u v

namespace PCP.GoldreichSudan
section

open DHK

noncomputable section

/-!
# Lemma 5.6: the unused block slices vanish

In the corrected construction of Lemma 5.6 of Goldreich–Sudan (built on the
Arora–Lund–Motwani–Sudan–Szegedy (ALMSS) verifier), the level-zero polynomial interpolates a table
on the complete grid, and the verifier also tests that the slices whose first coordinate is an
element of `H` not used as a block tag are zero (`ERRATA.md` E40). Each such test is a one-term
curve row, so acceptance forces the decoded curve polynomial to vanish at the corresponding batch
parameter. This file proves that the polynomial decoded from a low-rejection proof vanishes on
every unused slice (`almssRegularSupportedVerifierData_headPadding_of_lowRejection`).
-/

/-- If the verifier `almssVerifierData` accepts `X` on `R`, then for every unused tag `c` the
decoded answers satisfy the field equation of the corresponding zero-test row. -/
theorem almssVerifierData_accepts_headPadding_field
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssVerifierRandomness K m)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (haccept :
      (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).accepts L R X)
    (c : Fin h) (_htag : ¬ ∃ i : Fin (p + 1), blockTag i = enum c) :
    let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    let value := almssResponseDecode b (V.view L X R)
    ∑ a : Fin (p + 3), ∑ t : Fin (ellPP h m),
      almssProofRow
        (almssHeadPaddingProofRow blockTag enum (almssForcedScalar scalar) c) a t *
        value a t = 0 := by
  dsimp
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  let value := almssResponseDecode b (V.view L X R)
  have hbits : ∀ j : Fin k,
      ∑ z : Fin ((p + 3) * (ellPP h m * k)),
        almssResponseRowBits b
          (almssProofRow
            (almssHeadPaddingProofRow blockTag enum (almssForcedScalar scalar) c)) j z *
          almssResponseBits b value z = 0 := by
    intro j
    have hrow := almssVerifierData_accepts_batchRow enum levelTag blockTag Eorig Eaux
      hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict
      scalar hcard L R X haccept
      (.inr (.inr (.inr (.inl (ULift.up c.succ))))) j
    change ∑ z : Fin ((p + 3) * (ellPP h m * k)),
      almssResponseRowBits b
        (almssProofRow
          (almssHeadPaddingProofRow blockTag enum (almssForcedScalar scalar) c)) j z *
        almssResponseBits b value z = 0 at hrow
    exact hrow
  exact almssResponseRow_field_eq_zero_of_bits b
    (almssProofRow (almssHeadPaddingProofRow blockTag enum (almssForcedScalar scalar) c))
    value hbits

/-- If `almssVerifierData` accepts `X` on `R`, then for every unused tag `c` the decoded curve
polynomial on the queried curve vanishes at the forced batch parameter of `c`. -/
theorem almssVerifierData_accepts_headPadding_curve_zero
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssVerifierRandomness K m)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) →
      PCP.GoldreichSudan.Sym (ZMod 2) (ellPP h m * k))
    (haccept :
      (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).accepts L R X)
    (c : Fin h) (htag : ¬ ∃ i : Fin (p + 1), blockTag i = enum c) :
    let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
      R scalar
    (almssDecodedCurveOracle b X A.2.2.2).eval
      (almssForcedScalar scalar (almssHeadPaddingBatchNode c)) = 0 := by
  dsimp
  let V := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    R scalar
  let value := almssResponseDecode b (V.view L X R)
  have hrow := almssVerifierData_accepts_headPadding_field enum levelTag blockTag Eorig Eaux
    hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    L R X (by simpa [V] using haccept) c htag
  have hrow' :
      ∑ a : Fin (p + 3), ∑ t : Fin (ellPP h m),
        almssProofRow
          (almssHeadPaddingProofRow blockTag enum (almssForcedScalar scalar) c) a t *
          value a t = 0 := by
    simpa [V, value] using hrow
  rw [show almssHeadPaddingProofRow blockTag enum (almssForcedScalar scalar) c =
      almssCurveCombinationProofRow (fun _ : Fin 1 => 1)
        (fun _ => almssForcedScalar scalar (almssHeadPaddingBatchNode c)) by
        simp [almssHeadPaddingProofRow, htag]] at hrow'
  rw [almssProofRow_sum] at hrow'
  have hcurve :
      ∑ t : Fin (ellPP h m),
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t *
            (almssForcedScalar scalar (almssHeadPaddingBatchNode c)) ^ (t : ℕ) = 0 := by
    simpa [almssCurveCombinationProofRow, Fin.sum_univ_three, mul_comm] using hrow'
  have hcurve' := almssDecodedCurveOracle_eval b X A.2.2.2
    (almssForcedScalar scalar (almssHeadPaddingBatchNode c))
  have hcoef :
      ∀ t : Fin (ellPP h m),
        almssAnswerDecode b
            (X (Sum.inr (almssProofAddressEquiv (K := K) h m
              (Sum.inr (Sum.inr A.2.2.2))))) t =
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t := by
    intro t
    have ht := almssVerifierData_view_proof_coord enum levelTag blockTag Eorig Eaux
      hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar
      hcard L R X (⟨2, by decide⟩ : Fin 3) t
    simpa [value, V, A, almssThreeProofQueries] using ht.symm
  calc
    (almssDecodedCurveOracle b X A.2.2.2).eval
        (almssForcedScalar scalar (almssHeadPaddingBatchNode c)) =
        ∑ t : Fin (ellPP h m),
          almssAnswerDecode b
            (X (Sum.inr (almssProofAddressEquiv (K := K) h m
              (Sum.inr (Sum.inr A.2.2.2))))) t *
            (almssForcedScalar scalar (almssHeadPaddingBatchNode c)) ^ (t : ℕ) := hcurve'
    _ = ∑ t : Fin (ellPP h m),
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t *
            (almssForcedScalar scalar (almssHeadPaddingBatchNode c)) ^ (t : ℕ) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [hcoef t]
    _ = 0 := hcurve

/-- The same as `almssVerifierData_accepts_headPadding_curve_zero` for the regular verifier: if it
accepts `X` on `R`, the decoded curve polynomial on the batch curve of `R` vanishes at the forced
batch parameter of each unused tag `c`. The proof maps `R` to `AlmssVerifierRandomness` and `X` to
the full proof table. -/
theorem almssRegularSupportedVerifierData_accepts_headPadding_curve_zero
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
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
        L R X)
    (c : Fin h) (htag : ¬ ∃ i : Fin (p + 1), blockTag i = enum c) :
    let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
      scalar X
    (almssDecodedCurveOracle b Xold
      (almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
        R.batch.1 scalar R.anchorPoint)).eval
      (almssForcedScalar scalar (almssHeadPaddingBatchNode c)) = 0 := by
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
    rw [hcond]
    rw [hview]
    simpa [Vreg] using haccept
  have hz := almssVerifierData_accepts_headPadding_curve_zero enum levelTag blockTag Eorig Eaux
    hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
    L Rold Xold hold c htag
  let A := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    Rold scalar
  have hA : A.2.2.2 =
      almssVerifierBatchCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
        R.batch.1 scalar R.anchorPoint := by
    dsimp [A, Rold, almssVerifierRandomnessOfRegular, almssVerifierQueryAddresses,
      almssVerifierBatchCurve, almssBatchQueryAddresses]
  change (almssDecodedCurveOracle b Xold A.2.2.2).eval
    (almssForcedScalar scalar (almssHeadPaddingBatchNode c)) = 0 at hz
  rw [hA] at hz
  simpa [Xold] using hz

set_option maxHeartbeats 800000 in
/-- For a polynomial `P` of total degree at most `d` and an unused tag `c`, the probability that
`P` is nonzero at the batch point of the zero test for `c` is at most
`3 · rejProb + dist(decoded point oracle, P) + d/(|K| - 1) + ℓ''/|fresh curve parameters|`. -/
theorem almssRegularSupportedVerifierData_headPadding_eventProb_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode.{u} p h m) < Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree ≤ dParam h m)
    (c : Fin h) (htag : ¬ ∃ i : Fin (p + 1), blockTag i = enum c) :
    let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      MvPolynomial.eval
        (almssHeadPaddingBatchPoint levelTag (fun i => (enum i : K)) R.batch.1 c) P ≠ 0) ≤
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
  let inputBad : AlmssRegularVerifierRandomness K p h m scalar → Prop := fun R =>
    MvPolynomial.eval
      (almssHeadPaddingBatchPoint levelTag (fun i => (enum i : K)) R.batch.1 c) P ≠ 0
  let acceptBad : AlmssRegularVerifierRandomness K p h m scalar → Prop := fun R =>
    ¬ V.accepts L R X
  let lineBad : AlmssRegularVerifierRandomness K p h m scalar → Prop := fun R =>
    let curve := almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
      scalar R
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
          · refine ⟨almssHeadPaddingBatchNode c, ?_⟩
            have hz := almssRegularSupportedVerifierData_accepts_headPadding_curve_zero
              enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst
              hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh L R X
              (by simpa [V] using haccept) c htag
            have hz' :
                MvPolynomial.eval (fun _ : Fin 1 =>
                    (scalar (.inl (almssHeadPaddingBatchNode c)) : K))
                    (Q R.batch R.anchorPoint) = 0 := by
              dsimp [Q]
              rw [MvPolynomial.eval_toMvPolynomial]
              simpa [almssVerifierBatchCurve, almssRegularVerifierCurve,
                almssGenuineBatchCurveOf,
                almssRegularVerifierSupportedCurveAddress,
                almssRegularVerifierGenuineCurveAddress,
                almssForcedScalar_apply] using hz
            have hpoint :
                almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                    (fun i => (blockTag i : K)) (fun i => (enum i : K))
                    nodesTwo nodesFirst nodesRestrict R.batch.1
                    (almssHeadPaddingBatchNode c) =
                  almssHeadPaddingBatchPoint levelTag (fun i => (enum i : K)) R.batch.1 c := by
              rfl
            have hcandidate :
                MvPolynomial.eval
                    (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                      (fun i => (blockTag i : K)) (fun i => (enum i : K))
                      nodesTwo nodesFirst nodesRestrict R.batch.1
                      (almssHeadPaddingBatchNode c)) P ≠ 0 := by
              rw [hpoint]
              exact hinput
            intro heq
            apply hcandidate
            calc
              MvPolynomial.eval
                    (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                      (fun i => (blockTag i : K)) (fun i => (enum i : K))
                      nodesTwo nodesFirst nodesRestrict R.batch.1
                      (almssHeadPaddingBatchNode c)) P =
                  MvPolynomial.eval (fun _ : Fin 1 =>
                    (scalar (.inl (almssHeadPaddingBatchNode c)) : K))
                    (Q R.batch R.anchorPoint) := heq.symm
              _ = 0 := hz'
    · exact Or.inl haccept
  have haccProb : Probability.eventProb acceptBad = V.rejProb L X := by
    rfl
  have hlineProb : Probability.eventProb lineBad ≤ V.rejProb L X := by
    simpa [lineBad, V, f, B, Xold, almssRegularSupportedVerifierQueryAddresses,
      almssBatchQueryAddresses, almssLineThrough] using
      (almssRegularSupportedVerifierData_decodedLine_rejection_le enum levelTag blockTag Eorig
        Eaux hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar
        hcard hfresh L X)
  have hcurveProb : Probability.eventProb curveBad ≤ V.rejProb L X := by
    simpa only [curveBad, V, f, B, Xold, almssRegularVerifierSupportedCurveAddress,
      almssRegularVerifierGenuineCurveAddress, almssRegularVerifierCurve,
      almssGenuineBatchCurveOf] using
      (almssRegularSupportedVerifierData_decodedCurve_rejection_le enum levelTag blockTag Eorig
        Eaux hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar
        hcard hfresh L X)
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

/-- The zero tests on unused slices in the corrected condition (6) of Lemma 5.6 (`ERRATA.md` E40):
if the regular ALMSS verifier rejects `X` with probability at most `10⁻⁶` and `P` has total degree
`< d` and is within relative distance `1/50000` of the decoded point oracle (with `m' ≤ h`,
`p + 1 ≤ h`, `|K| ≥ 10⁵ (d + 1)³`), then for every `c : Fin h` such that `enum c` is not a block
tag, `P` vanishes at every point `(levelTag 0, padZero m (enum c, z))` with `z ∈ K^m`. -/
theorem almssRegularSupportedVerifierData_headPadding_of_lowRejection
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
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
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
    (hP : P.totalDegree < dParam h m)
    (hrej :
      (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).rejProb
          L X ≤ 1 / 1000000)
    (hdistance :
      PCP.ALMSS.dist (almssDecodedPointOracle hh b
        (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
        (fun x => MvPolynomial.eval x P) ≤ 1 / 50000) :
    ∀ (c : Fin h),
      (¬ ∃ i : Fin (p + 1), blockTag i = enum c) →
        ∀ z : Fin m → K,
          MvPolynomial.eval
            (Fin.cons (levelTag (almssLevelIndex 0 (by omega)))
              (padZero m (Fin.cons (enum c : K) z))) P = 0 := by
  classical
  intro c htag
  have hlevel :
      levelTag (almssLevelIndex 0 (by omega)) = levelTag 0 := by
    congr 1
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let Q := almssLevelZeroPolynomial levelTag P
  have hPle : P.totalDegree ≤ dParam h m := Nat.le_of_lt hP
  have hQtot : Q.totalDegree ≤ dParam h m :=
    (almssLevelZeroPolynomial_totalDegree_le levelTag P).trans hPle
  have hQbounds : IsPolyWithBounds
      (fun z : Fin (m + 1) → K => MvPolynomial.eval z Q)
      (dParam h m) (fun _ => dParam h m) := by
    refine ⟨Q, hQtot, ?_, ?_⟩
    · intro j
      exact (MvPolynomial.degreeOf_le_totalDegree Q j).trans hQtot
    · intro z
      rfl
  by_contra hslice
  have hsliceQ : ¬ ∀ z : Fin m → K,
      MvPolynomial.eval (Fin.cons (enum c : K) z) Q = 0 := by
    intro hzeroSlice
    apply hslice
    intro z
    have hz := hzeroSlice z
    simpa [Q, almssLevelZeroPolynomial_eval, hlevel] using hz
  let E : (Fin m → K) → Prop := fun z =>
    MvPolynomial.eval
      (Fin.cons (levelTag (almssLevelIndex 0 (by omega)))
        (padZero m (Fin.cons (enum c : K) z))) P ≠ 0
  have hlowUniform :
      1 - (dParam h m : ℝ) / (Fintype.card K : ℝ) ≤ Probability.eventProb E := by
    have hlow := isPolyWithBounds_fixed_head_eventProb_ge
      (fun z : Fin (m + 1) → K => MvPolynomial.eval z Q)
      hQbounds (enum c : K) hsliceQ
    simpa [E, Q, almssLevelZeroPolynomial_eval, hlevel] using hlow
  have hmarg :
      Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
          E (almssBatchPrefix R.batch.1 (by simp only [mPrime]; omega))) =
        Probability.eventProb E :=
    almssRegularVerifier_inputPrefix_eventProb_eq nodesFirst hnodesFirst scalar hfresh E
  have hlow :
      1 - (dParam h m : ℝ) / (Fintype.card K : ℝ) ≤
        Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
          MvPolynomial.eval
            (almssHeadPaddingBatchPoint levelTag (fun i => (enum i : K)) R.batch.1 c) P ≠ 0) := by
    rw [← hmarg] at hlowUniform
    simpa [E, almssHeadPaddingBatchPoint] using hlowUniform
  have hupper :
      Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
          MvPolynomial.eval
            (almssHeadPaddingBatchPoint levelTag (fun i => (enum i : K)) R.batch.1 c) P ≠ 0) ≤
        3 * V.rejProb L X +
          PCP.ALMSS.dist (almssDecodedPointOracle hh b
            (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
              scalar X))
            (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) /
            (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ) := by
    simpa [V] using
      (almssRegularSupportedVerifierData_headPadding_eventProb_le
        enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst
        hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh L X P hPle c htag)
  have hsmall :
      3 * V.rejProb L X +
          PCP.ALMSS.dist (almssDecodedPointOracle hh b
            (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
              scalar X))
            (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) /
            (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ) < 1 / 8 := by
    exact almssRegularSupportedVerifierData_lowRejection_error_lt_one_eighth
      scalar hh hm hp hfield (by simpa [V] using hrej) hdistance
  let d := dParam h m
  let q := Fintype.card K
  have hfield' : 100000 * (d + 1) ^ 3 ≤ q := by
    simpa [d, q] using hfield
  have hd_cube : d ≤ (d + 1) ^ 3 := by
    calc
      d ≤ d + 1 := by omega
      _ ≤ (d + 1) ^ 3 := Nat.le_pow (by omega)
  have hdq_nat : 2 * d ≤ q := by omega
  have hqpos : 0 < q := Fintype.card_pos
  have hdq_real : (2 : ℝ) * d ≤ q := by
    exact_mod_cast hdq_nat
  have hratio : (d : ℝ) / q ≤ 1 / 2 := by
    rw [div_le_iff₀ (by exact_mod_cast hqpos : (0 : ℝ) < q)]
    norm_num
    linarith
  have hbase : 1 / 8 ≤ 1 - (d : ℝ) / q := by
    linarith
  change False
  dsimp [d, q] at hbase
  linarith

end

end
end PCP.GoldreichSudan
