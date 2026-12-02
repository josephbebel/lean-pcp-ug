import PCP.GoldreichSudan.Lemma56.Conditions.Seven

universe u v

namespace PCP.GoldreichSudan
section

open DHK
open scoped BigOperators

noncomputable section

/-!
# Lemma 5.6, condition (7): input queries against a polynomial

Part of the soundness analysis in the proof of Lemma 5.6 of Goldreich–Sudan (built on the
Arora–Lund–Motwani–Sudan–Szegedy (ALMSS) verifier). For a polynomial `P`, this file bounds the
probability that, for some input block `i`, the value of `P` at the batch point of input `i`
differs from the decoded input answer, by the rejection probability plus the probability that the
decoded curve polynomial differs from the restriction of `P` to the verifier's curve. Pointwise, an
accepted random string satisfies the condition-(7) row, which identifies the decoded input answer
with the decoded curve polynomial at the forced parameter of input `i`; if that curve polynomial is
the restriction of `P`, the two values agree (`almssCurveRestriction_eval`).
-/

set_option maxHeartbeats 1200000 in
/-- Condition (7) of Lemma 5.6 against a polynomial `P`: the probability that `P` at the batch
point of some input block `i` differs from the decoded input answer of `X` for block `i` is at most
`rejProb` plus the probability that the decoded curve polynomial on the verifier's curve differs
from the restriction of `P` to that curve. -/
theorem almssRegularSupportedVerifierData_conditionSeven_inputPolynomial_eventProb_le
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
    (_hP : P.totalDegree < dParam h m) :
    let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    let curveOf := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar R
    let Q := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      almssDecodedCurveOracle b
        (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X)
        (curveOf R)
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      ∃ i : Fin p, MvPolynomial.eval
        (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
          (fun j => (blockTag j : K)) (fun j => (enum j : K))
          nodesTwo nodesFirst nodesRestrict R.batch.1 (almssInputBatchNode i)) P ≠
        (almssResponseDecode b (V.view L X R))
          (finSumFinEquiv (Sum.inl i)) ⟨0, ellPP_pos hh⟩) ≤
      V.rejProb L X +
        Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
          Q R ≠ almssCurveRestriction (curveOf R) P) := by
  classical
  dsimp
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    scalar X
  let curveOf := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar R
  let Q := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    almssDecodedCurveOracle b Xold (curveOf R)
  let inputBad : AlmssRegularVerifierRandomness K p h m scalar → Prop := fun R =>
    ∃ i : Fin p, MvPolynomial.eval
        (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
          (fun j => (blockTag j : K)) (fun j => (enum j : K))
          nodesTwo nodesFirst nodesRestrict R.batch.1 (almssInputBatchNode i)) P ≠
      (almssResponseDecode b (V.view L X R))
        (finSumFinEquiv (Sum.inl i)) ⟨0, ellPP_pos hh⟩
  let curveBad : AlmssRegularVerifierRandomness K p h m scalar → Prop := fun R =>
    Q R ≠ almssCurveRestriction (curveOf R) P
  have hcover : ∀ R, inputBad R → (¬ V.accepts L R X) ∨ curveBad R := by
    intro R hinput
    by_cases haccept : V.accepts L R X
    · obtain ⟨i, hinput⟩ := hinput
      by_cases hcurve : curveBad R
      · exact Or.inr hcurve
      · exfalso
        have hrow := almssRegularSupportedVerifierData_accepts_conditionSeven_field
          enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst
          hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh L R X haccept i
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
        have hcurveOf : curveOf R = Aold.2.2.2 := by
          rw [hA]
          rfl
        have hQinput :
            (Q R).eval (almssForcedScalar scalar (almssInputBatchNode i)) =
              value (finSumFinEquiv (Sum.inl i)) ⟨0, ellPP_pos hh⟩ := by
          calc
            (Q R).eval (almssForcedScalar scalar (almssInputBatchNode i)) =
                ∑ t : Fin (ellPP h m),
                  (almssForcedScalar scalar (almssInputBatchNode i)) ^ (t : ℕ) *
                    value (finSumFinEquiv (Sum.inr (2 : Fin 3))) t := by
              dsimp [Q]
              rw [hcurveOf, hcurve'']
              apply Finset.sum_congr rfl
              intro t ht
              rw [hcoef t]
              simp [mul_comm]
            _ = value (finSumFinEquiv (Sum.inl i)) ⟨0, ellPP_pos hh⟩ :=
              sub_eq_zero.mp hrow'
        have hcurveEq : Q R = almssCurveRestriction (curveOf R) P :=
          not_ne_iff.mp hcurve
        have hnode :
            curveEval (curveOf R) (almssForcedScalar scalar (almssInputBatchNode i)) =
              almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                (fun j => (blockTag j : K)) (fun j => (enum j : K))
                nodesTwo nodesFirst nodesRestrict R.batch.1
                (almssInputBatchNode i) := by
          simpa [curveOf, almssRegularVerifierCurve, almssGenuineBatchCurveOf,
            almssForcedScalar_apply] using
            (almssAnchoredBatchCurve_eval_forcedNode
              (fun j => (levelTag j : K)) (fun j => (blockTag j : K))
              (fun j => (enum j : K)) nodesTwo nodesFirst nodesRestrict R.batch.1 scalar
              R.anchorPoint hcard (almssInputBatchNode i))
        have heval :
            (Q R).eval (almssForcedScalar scalar (almssInputBatchNode i)) =
              MvPolynomial.eval
                (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                  (fun j => (blockTag j : K)) (fun j => (enum j : K))
                  nodesTwo nodesFirst nodesRestrict R.batch.1
                  (almssInputBatchNode i)) P := by
          calc
            (Q R).eval (almssForcedScalar scalar (almssInputBatchNode i)) =
                (almssCurveRestriction (curveOf R) P).eval
                  (almssForcedScalar scalar (almssInputBatchNode i)) := by
              rw [hcurveEq]
            _ = MvPolynomial.eval
                (curveEval (curveOf R)
                  (almssForcedScalar scalar (almssInputBatchNode i))) P :=
              almssCurveRestriction_eval (curveOf R) P
                (almssForcedScalar scalar (almssInputBatchNode i))
            _ = MvPolynomial.eval
                (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                  (fun j => (blockTag j : K)) (fun j => (enum j : K))
                  nodesTwo nodesFirst nodesRestrict R.batch.1
                  (almssInputBatchNode i)) P := by
              rw [hnode]
        apply hinput
        calc
          MvPolynomial.eval
              (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                (fun j => (blockTag j : K)) (fun j => (enum j : K))
                nodesTwo nodesFirst nodesRestrict R.batch.1
                (almssInputBatchNode i)) P =
              (Q R).eval (almssForcedScalar scalar (almssInputBatchNode i)) :=
            heval.symm
          _ = value (finSumFinEquiv (Sum.inl i)) ⟨0, ellPP_pos hh⟩ := hQinput
    · exact Or.inl haccept
  have hmono := Probability.eventProb_mono (fun R hR => hcover R hR)
  have hor := Probability.eventProb_or_le
    (fun R : AlmssRegularVerifierRandomness K p h m scalar => ¬ V.accepts L R X) curveBad
  change Probability.eventProb inputBad ≤
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar => ¬ V.accepts L R X) +
      Probability.eventProb curveBad
  calc
    Probability.eventProb inputBad ≤
        Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
          ¬ V.accepts L R X ∨ curveBad R) := hmono
    _ ≤ Probability.eventProb
          (fun R : AlmssRegularVerifierRandomness K p h m scalar => ¬ V.accepts L R X) +
        Probability.eventProb curveBad := hor
    _ = V.rejProb L X + Probability.eventProb curveBad := by rfl

end

end
end PCP.GoldreichSudan
