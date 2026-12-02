import PCP.GoldreichSudan.Lemma56.Conditions.Four

universe u v

namespace PCP.GoldreichSudan
section

open DHK

noncomputable section

/-!
# Lemma 5.6, condition (7): the probability bound

Condition (7) in the proof of Lemma 5.6 of Goldreich–Sudan (GS), *Locally Testable Codes and
PCPs of Almost-Linear Length*, says that `f(ζ_i, ·) = f_i(·)`: the concatenated polynomial agrees
with each input table. This file bounds, for a polynomial `P` of total degree at most `d` and an
input index `i`, the probability over the random tape `AlmssRegularVerifierRandomness` of the
verifier `almssRegularSupportedVerifierData` that `P` at the input point of block `i` differs
from the decoded answer to the input query `i`.
-/
set_option maxHeartbeats 800000 in
/-- For every input index `i` and every polynomial `P` of total degree at most `d`, the
probability over the regular random tape that `P` at the batch point `almssInputBatchNode i`
differs from the first coordinate of the decoded answer to input query `i` is at most
`3 · rejProb + dist(decoded point oracle, P) + d / (|K| - 1) +
ℓ'' / |fresh curve parameters|`. -/
theorem almssRegularSupportedVerifierData_conditionSeven_input_eventProb_le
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
    (i : Fin p)
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree ≤ dParam h m) :
    let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      MvPolynomial.eval
        (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
          (fun j => (blockTag j : K)) (fun j => (enum j : K))
          nodesTwo nodesFirst nodesRestrict R.batch.1 (almssInputBatchNode i)) P ≠
        (almssResponseDecode b (V.view L X R))
          (finSumFinEquiv (Sum.inl i)) ⟨0, ellPP_pos hh⟩) ≤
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
  change Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      MvPolynomial.eval
        (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
          (fun j => (blockTag j : K)) (fun j => (enum j : K))
          nodesTwo nodesFirst nodesRestrict R.batch.1 (almssInputBatchNode i)) P ≠
        (almssResponseDecode b (V.view L X R))
          (finSumFinEquiv (Sum.inl i)) ⟨0, ellPP_pos hh⟩) ≤
    3 * V.rejProb L X +
      PCP.ALMSS.dist (almssDecodedPointOracle hh b Xold)
        (fun x => MvPolynomial.eval x P) +
      (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
      (ellPP h m : ℕ) / (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ)
  let f : (Fin (mPrime m + 1) → K) → K := almssDecodedPointOracle hh b Xold
  let B : ((Fin (mPrime m + 1) → K) × (Fin (mPrime m + 1) → K)) → Polynomial K :=
    almssDecodedLineOracle (hh := hh) b Xold
  let inputBad : AlmssRegularVerifierRandomness K p h m scalar → Prop := fun R =>
    MvPolynomial.eval
      (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
        (fun j => (blockTag j : K)) (fun j => (enum j : K))
        nodesTwo nodesFirst nodesRestrict R.batch.1 (almssInputBatchNode i)) P ≠
      (almssResponseDecode b (V.view L X R))
        (finSumFinEquiv (Sum.inl i)) ⟨0, ellPP_pos hh⟩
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
          · refine ⟨almssInputBatchNode i, ?_⟩
            have hrow := almssRegularSupportedVerifierData_accepts_conditionSeven_field
              enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst
              hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh L R X
              (by simpa [V] using haccept) i
            have hrow' :
                ∑ a : Fin (p + 3), ∑ t : Fin (ellPP h m),
                  almssInputAgreementRow i
                      (almssForcedScalar scalar (almssInputBatchNode i)) a t *
                    (almssResponseDecode b (V.view L X R)) a t = 0 := by
              simpa [V] using hrow
            rw [almssInputAgreementRow_sum (ellPP_pos hh)] at hrow'
            let Rold := almssVerifierRandomnessOfRegular R
            let Aold := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
              nodesRestrict Rold scalar
            let valueOld := almssResponseDecode b
              ((almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
                nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).view
                L Xold Rold)
            let value := almssResponseDecode b (V.view L X R)
            have hcurve' := almssDecodedCurveOracle_eval b Xold Aold.2.2.2
              (almssForcedScalar scalar (almssInputBatchNode i))
            have hcoef :
                ∀ t : Fin (ellPP h m),
                  almssAnswerDecode b
                      (Xold (Sum.inr (almssProofAddressEquiv (K := K) h m
                        (Sum.inr (Sum.inr Aold.2.2.2))))) t =
                    value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t := by
              intro t
              have ht := almssVerifierData_view_proof_coord enum levelTag blockTag Eorig Eaux
                hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict
                scalar hcard L Rold Xold (⟨2, by decide⟩ : Fin 3) t
              dsimp at ht
              rw [almssRegularSupportedVerifierData_view_lift enum levelTag blockTag Eorig Eaux
                hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict
                scalar hcard hfresh L R X] at ht
              simpa [valueOld, value, Aold, almssThreeProofQueries] using ht.symm
            have hcurve'' :
                (almssDecodedCurveOracle b Xold Aold.2.2.2).eval
                    (scalar (.inl (almssInputBatchNode i))) =
                  ∑ t : Fin (ellPP h m),
                    almssAnswerDecode b
                        (Xold (Sum.inr (almssProofAddressEquiv (K := K) h m
                          (Sum.inr (Sum.inr Aold.2.2.2))))) t *
                      (scalar (.inl (almssInputBatchNode i))) ^ (t : ℕ) := by
              simpa [almssForcedScalar_apply] using hcurve'
            have hA : Aold.2.2.2 =
                almssAnchoredBatchCurve
                  (fun j => (levelTag j : K)) (fun j => (blockTag j : K))
                  (fun j => (enum j : K)) nodesTwo nodesFirst nodesRestrict
                  R.batch.1 scalar R.anchorPoint := by
              dsimp [Aold, almssVerifierQueryAddresses, almssVerifierBatchCurve]
              rfl
            have hcurve :
                MvPolynomial.eval (fun _ : Fin 1 =>
                    almssForcedScalar scalar (almssInputBatchNode i))
                    (Q R.batch R.anchorPoint) =
                  ∑ t : Fin (ellPP h m),
                    (almssForcedScalar scalar (almssInputBatchNode i)) ^ (t : ℕ) *
                      value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t := by
              dsimp [Q]
              rw [MvPolynomial.eval_toMvPolynomial]
              rw [← hA, hcurve'']
              apply Finset.sum_congr rfl
              intro t ht
              rw [hcoef t]
              simp [mul_comm]
            have hQinput :
                MvPolynomial.eval (fun _ : Fin 1 =>
                    almssForcedScalar scalar (almssInputBatchNode i))
                    (Q R.batch R.anchorPoint) =
                  value (finSumFinEquiv (Sum.inl i)) ⟨0, ellPP_pos hh⟩ := by
              calc
                MvPolynomial.eval (fun _ : Fin 1 =>
                    almssForcedScalar scalar (almssInputBatchNode i))
                    (Q R.batch R.anchorPoint) =
                    ∑ t : Fin (ellPP h m),
                      (almssForcedScalar scalar (almssInputBatchNode i)) ^ (t : ℕ) *
                        value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t := hcurve
                _ = value (finSumFinEquiv (Sum.inl i)) ⟨0, ellPP_pos hh⟩ :=
                  sub_eq_zero.mp hrow'
            change
              MvPolynomial.eval (fun _ : Fin 1 =>
                  almssForcedScalar scalar (almssInputBatchNode i))
                  (Q R.batch R.anchorPoint) ≠
                MvPolynomial.eval
                  (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                    (fun j => (blockTag j : K)) (fun j => (enum j : K))
                    nodesTwo nodesFirst nodesRestrict R.batch.1
                    (almssInputBatchNode i)) P
            intro heq
            apply hinput
            calc
              MvPolynomial.eval
                  (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                    (fun j => (blockTag j : K)) (fun j => (enum j : K))
                    nodesTwo nodesFirst nodesRestrict R.batch.1
                    (almssInputBatchNode i)) P =
                  MvPolynomial.eval (fun _ : Fin 1 =>
                    almssForcedScalar scalar (almssInputBatchNode i))
                    (Q R.batch R.anchorPoint) := heq.symm
              _ = value (finSumFinEquiv (Sum.inl i)) ⟨0, ellPP_pos hh⟩ := hQinput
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
  calc
    Probability.eventProb inputBad ≤
        Probability.eventProb acceptBad + Probability.eventProb lineBad +
          (Probability.eventProb curveBad + Probability.eventProb correctionGood) := htotal
    _ ≤ 3 * V.rejProb L X + PCP.ALMSS.dist f (fun x => MvPolynomial.eval x P) +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) / (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ) := by
      rw [haccProb]
      linarith [hlineProb, hcurveProb, hcorrProb]

end

end
end PCP.GoldreichSudan
