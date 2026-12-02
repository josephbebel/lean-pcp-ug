import PCP.GoldreichSudan.Lemma56.Conditions.Five

universe u v

namespace PCP.GoldreichSudan
section

open DHK

noncomputable section

/-!
# Lemma 5.6, condition (6): the probability bound

Condition (6) in the proof of Lemma 5.6 of Goldreich–Sudan (GS), *Locally Testable Codes and
PCPs of Almost-Linear Length*, in the corrected form of `ERRATA.md` E40, says that
`f(x) = g₀(x, 0⋯0)` has degree at most `h − 1` in every variable. The verifier tests it by
interpolation through `h + 1` points that differ only in one of the first `m + 1` coordinates.
This file bounds, for a polynomial `P` of total degree at most `d`, the probability over the
random tape `AlmssRegularVerifierRandomness` of the verifier `almssRegularSupportedVerifierData`
that the weighted barycentric sum of `P` over these `h + 1` points is nonzero.
-/
set_option maxHeartbeats 800000 in
/-- For every coordinate `c` and every polynomial `P` of total degree at most `d`, the probability
over the regular random tape that the weighted barycentric sum of `P` over the `h + 1`
condition-(6) points is nonzero is at most
`3 · rejProb + dist(decoded point oracle, P) + d / (|K| - 1) +
ℓ'' / |fresh curve parameters|`. -/
theorem almssRegularSupportedVerifierData_conditionSix_eventProb_le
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
    (c : Fin (m + 1))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree ≤ dParam h m) :
    let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    let hEq : h - 1 + 2 = h + 1 := by omega
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      (∑ x : Fin (h - 1 + 2),
        PCP.ABSSW.weightedBarycentricCoefficient
          ⟨fun x => almssAffineScalar R.batch.1 nodesRestrict (Fin.cast hEq x),
            (almssAffineScalar_injective R.batch.1 nodesRestrict hnodesRestrict).comp
              (Fin.cast_injective hEq)⟩ x *
          MvPolynomial.eval
            (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
              (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict R.batch.1
                (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))) P) ≠ 0) ≤
      3 * V.rejProb L X +
        PCP.ALMSS.dist (almssDecodedPointOracle hh b
          (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
          (fun x => MvPolynomial.eval x P) +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
        (ellPP h m : ℕ) / (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ) := by
  classical
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let hEq : h - 1 + 2 = h + 1 := by omega
  let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    scalar X
  let f : (Fin (mPrime m + 1) → K) → K := almssDecodedPointOracle hh b Xold
  let B : ((Fin (mPrime m + 1) → K) × (Fin (mPrime m + 1) → K)) → Polynomial K :=
    almssDecodedLineOracle (hh := hh) b Xold
  let inputBad : AlmssRegularVerifierRandomness K p h m scalar → Prop := fun R =>
    (∑ x : Fin (h - 1 + 2),
      PCP.ABSSW.weightedBarycentricCoefficient
        ⟨fun x => almssAffineScalar R.batch.1 nodesRestrict (Fin.cast hEq x),
          (almssAffineScalar_injective R.batch.1 nodesRestrict hnodesRestrict).comp
            (Fin.cast_injective hEq)⟩ x *
        MvPolynomial.eval
          (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
            (fun j => (blockTag j : K)) (fun j => (enum j : K))
            nodesTwo nodesFirst nodesRestrict R.batch.1
              (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))) P) ≠ 0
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
                ∑ x : Fin (h - 1 + 2),
                  PCP.ABSSW.weightedBarycentricCoefficient
                    ⟨fun x => almssAffineScalar R.batch.1 nodesRestrict (Fin.cast hEq x),
                      (almssAffineScalar_injective R.batch.1 nodesRestrict hnodesRestrict).comp
                        (Fin.cast_injective hEq)⟩ x *
                    MvPolynomial.eval
                      (fun _ : Fin 1 => (scalar (.inl
                        (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))) : K))
                      (Q R.batch R.anchorPoint) = 0 := by
              have hrow :=
                almssRegularSupportedVerifierData_conditionSix_curve_sum_eq_zero
                  enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst
                  hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh L R X
                  (by simpa [V] using haccept) c
              simpa [Q, Xold, almssVerifierBatchCurve, almssRegularVerifierCurve,
                almssGenuineBatchCurveOf, almssForcedScalar_apply, hEq] using hrow
            have hnode : ∃ n : AlmssBatchNode.{u} p h m,
                MvPolynomial.eval (fun _ : Fin 1 => (scalar (.inl n) : K))
                    (Q R.batch R.anchorPoint) ≠
                  MvPolynomial.eval
                    (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                      (fun j => (blockTag j : K)) (fun j => (enum j : K))
                      nodesTwo nodesFirst nodesRestrict R.batch.1 n) P := by
              by_contra hno
              have hall : ∀ x : Fin (h - 1 + 2),
                  MvPolynomial.eval
                      (fun _ : Fin 1 => (scalar (.inl
                        (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))) : K))
                      (Q R.batch R.anchorPoint) =
                    MvPolynomial.eval
                      (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                        (fun j => (blockTag j : K)) (fun j => (enum j : K))
                        nodesTwo nodesFirst nodesRestrict R.batch.1
                          (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))) P := by
                intro x
                apply not_ne_iff.mp
                intro hx
                exact hno ⟨almssConditionSixBatchNode (m := m) c (Fin.cast hEq x), hx⟩
              have hsumP :
                  ∑ x : Fin (h - 1 + 2),
                    PCP.ABSSW.weightedBarycentricCoefficient
                      ⟨fun x => almssAffineScalar R.batch.1 nodesRestrict (Fin.cast hEq x),
                        (almssAffineScalar_injective R.batch.1 nodesRestrict hnodesRestrict).comp
                          (Fin.cast_injective hEq)⟩ x *
                      MvPolynomial.eval
                        (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                          (fun j => (blockTag j : K)) (fun j => (enum j : K))
                          nodesTwo nodesFirst nodesRestrict R.batch.1
                            (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))) P = 0 := by
                calc
                  _ = ∑ x : Fin (h - 1 + 2),
                      PCP.ABSSW.weightedBarycentricCoefficient
                        ⟨fun x => almssAffineScalar R.batch.1 nodesRestrict (Fin.cast hEq x),
                          (almssAffineScalar_injective R.batch.1 nodesRestrict hnodesRestrict).comp
                            (Fin.cast_injective hEq)⟩ x *
                        MvPolynomial.eval
                          (fun _ : Fin 1 => (scalar (.inl
                            (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x))) : K))
                          (Q R.batch R.anchorPoint) := by
                    apply Finset.sum_congr rfl
                    intro x hx
                    rw [hall x]
                  _ = 0 := hsum
              exact hinput (by simpa [inputBad, hEq] using hsumP)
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

end

end
end PCP.GoldreichSudan
