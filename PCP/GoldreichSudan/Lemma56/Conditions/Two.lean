import PCP.GoldreichSudan.Lemma56.Regular.Correction

universe u v

namespace PCP.GoldreichSudan
section

open DHK

noncomputable section

/-!
# Lemma 5.6, condition (2): the probability bound

Condition (2) in the proof of Lemma 5.6 of Goldreich–Sudan (GS), *Locally Testable Codes and
PCPs of Almost-Linear Length*, says that `g` has degree at most `m' + 1` in
its first variable; the verifier tests it by interpolation through `m' + 3` points (the paper
says `m' + 2`, one too few; `ERRATA.md` E41). This file
proves two bounds over the random tape `AlmssRegularVerifierRandomness` of the verifier
`almssRegularSupportedVerifierData`:

* `almssRegular_supportedCurveCorrection_eventProb_le`: the probability that the line and curve
  answers are accepted while the curve answer disagrees with `P` at some batch point is at most
  `dist(A, P) + d / (|K| - 1) + ℓ'' / |fresh curve parameters|`; the other condition files use it.
* `almssRegularSupportedVerifierData_conditionTwo_eventProb_le_aggregate`: the condition-(2)
  bound itself.
-/

/-- For a point oracle `A`, line answers `B` of degree at most `d`, curve answers `Q` of degree at
most `ℓ''`, and a polynomial `P` of total degree at most `d`, with
`d · (|anchored nodes| - 1) ≤ ℓ''`, the probability over the regular random tape that the line test and the curve-line consistency
equation both hold while the curve answer differs from `P` at some batch node is at most
`dist(A, P) + d / (|K| - 1) + ℓ'' / |fresh curve parameters|`.

The proof fixes the batch and the anchor, applies the indexed curve-correction bound
(`regularFiniteType_curveCorr_wrongOutput_prob_le_indexed`) on the finite type of fresh curve
parameters, and transfers it back along a product equivalence with the random tape. -/
theorem almssRegular_supportedCurveCorrection_eventProb_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (enum : Fin h ≃ H)
    (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode.{u} p h m) < Fintype.card K)
    (A : (Fin (mPrime m + 1) → K) → K)
    (B : ((Fin (mPrime m + 1) → K) × (Fin (mPrime m + 1) → K)) → Polynomial K)
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hB : ∀ ab, (B ab).natDegree ≤ dParam h m)
    (hP : P.totalDegree ≤ dParam h m)
    (Q : AlmssGenuineBatchRandomness (K := K) m →
      (Fin (mPrime m + 1) → K) → MvPolynomial (Fin 1) K)
    (hQ : ∀ r anchorPoint, (Q r anchorPoint).totalDegree ≤ ellPP h m)
    (hdegree : dParam h m *
      (Fintype.card (AlmssAnchoredBatchNode.{u, v} p h m) - 1) ≤ ellPP h m) :
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      let curve := almssAnchoredBatchCurve
        (fun j => (levelTag j : K)) (fun j => (blockTag j : K)) (fun j => (enum j : K))
        nodesTwo nodesFirst nodesRestrict R.batch.1 scalar R.anchorPoint
      let point := curveEval curve (R.curveParameter : K)
      (B (point, R.lineDirection)).eval (R.lineParameter : K) =
          A (fun j => point j + (R.lineParameter : K) * R.lineDirection j) ∧
        MvPolynomial.eval (fun _ : Fin 1 => (R.curveParameter : K))
            (Q R.batch R.anchorPoint) =
          (B (point, R.lineDirection)).eval 0 ∧
        ∃ n : AlmssBatchNode.{u} p h m,
          MvPolynomial.eval (fun _ : Fin 1 => (scalar (.inl n) : K))
              (Q R.batch R.anchorPoint) ≠
            MvPolynomial.eval
              (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                (fun j => (blockTag j : K)) (fun j => (enum j : K))
                nodesTwo nodesFirst nodesRestrict R.batch.1 n) P) ≤
      PCP.ALMSS.dist A (fun x => MvPolynomial.eval x P) +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) / (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ) := by
  classical
  letI : Nonempty (AlmssFreshCurveParameter scalar) :=
    almssFreshCurveParameter_nonempty scalar hfresh
  letI : Nonempty (AlmssGenuineBatchRandomness (K := K) m) :=
    almssGenuineBatchRandomness_nonempty nodesFirst hnodesFirst
  let Point := Fin (mPrime m + 1) → K
  let Fresh := AlmssFreshCurveParameter scalar
  let Units := Kˣ
  let Corr := (Fin 1 → Fresh) × (Point × Units)
  let Base := AlmssGenuineBatchRandomness (K := K) m × Point
  letI : Nonempty Base := inferInstance
  let inner : (((Point × Units) × Fresh) ≃ Corr) :=
    (Equiv.prodComm (Point × Units) Fresh).trans
      (((Equiv.funUnique (Fin 1) Fresh).symm).prodCongr (Equiv.refl _))
  let e : AlmssRegularVerifierRandomness K p h m scalar ≃ Base × Corr :=
    { toFun := fun R =>
        ((R.batch, R.anchorPoint),
          ((fun _ : Fin 1 => R.curveParameter), (R.lineDirection, R.lineParameter)))
      invFun := fun z =>
        { batch := z.1.1
          anchorPoint := z.1.2
          curveParameter := z.2.1 0
          lineParameter := z.2.2.2
          lineDirection := z.2.2.1 }
      left_inv := by
        intro R
        cases R
        simp
      right_inv := by
        intro z
        rcases z with ⟨⟨r, a⟩, ⟨u, ⟨d, s⟩⟩⟩
        have hu : (fun _ : Fin 1 => u 0) = u := by
          funext i
          simpa [Fin.eq_zero i]
        simp [hu] }
  let Hcorr : (Base × Corr) → Prop := fun z =>
    let r := z.1.1
    let a := z.1.2
    let u := z.2.1
    let d := z.2.2.1
    let s := z.2.2.2
    let curve := almssAnchoredBatchCurve
      (fun j => (levelTag j : K)) (fun j => (blockTag j : K)) (fun j => (enum j : K))
      nodesTwo nodesFirst nodesRestrict r scalar a
    let point := curveEval curve (u 0 : K)
    (B (point, d)).eval (s : K) =
        A (fun j => point j + (s : K) * d j) ∧
      MvPolynomial.eval (fun i => (u i : K)) (Q r a) =
        (B (point, d)).eval 0 ∧
      ∃ n : AlmssBatchNode.{u} p h m,
        MvPolynomial.eval (fun _ : Fin 1 => (scalar (.inl n) : K)) (Q r a) ≠
          MvPolynomial.eval
            (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
              (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict r n) P
  let rhs := PCP.ALMSS.dist A (fun x => MvPolynomial.eval x P) +
    (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
      (ellPP h m : ℕ) / (Fintype.card Fresh : ℝ)
  have hfiber : ∀ z : Base, Probability.eventProb (fun c : Corr => Hcorr (z, c)) ≤ rhs := by
    intro z
    rcases z with ⟨r, anchorPoint⟩
    let nodes : Finset (AlmssAnchoredBatchNode.{u, v} p h m) := Finset.univ
    let point : AlmssAnchoredBatchNode.{u, v} p h m → Point :=
      almssAnchoredBatchPoint (levelTag : Fin (mPrime m + 2) → K)
        (fun j => (blockTag j : K)) (fun j => (enum j : K))
        nodesTwo nodesFirst nodesRestrict r anchorPoint
    let bad : AlmssAnchoredBatchNode.{u, v} p h m → Prop := fun i =>
      ∃ n : AlmssBatchNode.{u} p h m, i = .inl n ∧
        MvPolynomial.eval (fun _ : Fin 1 => (scalar (.inl n) : K)) (Q r anchorPoint) ≠
          MvPolynomial.eval
            (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
              (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict r n) P
    have hcoord : Set.InjOn scalar nodes := by
      intro i _hi j _hj hij
      exact scalar.injective hij
    have hcard' : Fintype.card (AlmssAnchoredBatchNode.{u, v} p h m) ≤ wParam h m + 1 :=
      almssAnchoredBatchNode_card_le hcard
    have hbad : ∀ i ∈ nodes, bad i →
        MvPolynomial.eval (fun _ : Fin 1 => (scalar i : K)) (Q r anchorPoint) ≠
          MvPolynomial.eval (point i) P := by
      intro i _hi hi
      rcases hi with ⟨n, hin, hne⟩
      subst i
      exact hne
    have hindexed := regularFiniteType_curveCorr_wrongOutput_prob_le_indexed
      (sample := fun t : Fresh => (t : K)) Subtype.val_injective
      (A := A) (B := B) (P := P)
      (hB := hB) (hP := hP) (nodes := nodes) (coord := scalar)
      hcoord (points := point) (Q := Q r anchorPoint)
      (hQ r anchorPoint) (by simpa [nodes] using hdegree) bad hbad
    have hcurve : ∀ t : K,
        curveEval
            (almssAnchoredBatchCurve
              (fun j => (levelTag j : K)) (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict r scalar anchorPoint) t =
          PCP.MRAlmostLinear.ppcptoInterpolatingCurve nodes scalar point t := by
      intro t
      change curveEval (almssBatchCurve scalar point) t =
        PCP.MRAlmostLinear.ppcptoInterpolatingCurve nodes scalar point t
      exact almssBatchCurve_eval_eq_ppcptoInterpolatingCurve scalar point hcard' t
    have hevent :
        (fun c : Corr => Hcorr ((r, anchorPoint), c)) =
          (fun rand : (Fin 1 → Fresh) × ((Point) × Kˣ) =>
            let curvePoint := PCP.MRAlmostLinear.ppcptoInterpolatingCurve
              nodes scalar point (rand.1 0 : K)
            (B (curvePoint, rand.2.1)).eval (rand.2.2 : K) =
                A (fun i => curvePoint i + (rand.2.2 : K) * rand.2.1 i) ∧
              MvPolynomial.eval (fun i => (rand.1 i : K)) (Q r anchorPoint) =
                (B (curvePoint, rand.2.1)).eval 0 ∧
              ∃ i : AlmssAnchoredBatchNode.{u, v} p h m, i ∈ nodes ∧ bad i) := by
      funext c
      dsimp [Hcorr]
      rw [hcurve (c.1 0 : K)]
      simp [Hcorr, Corr, Base, Point, Fresh, Units, nodes, bad, point]
    rw [hevent]
    simpa [rhs, Corr, Point, Fresh] using hindexed
  have havg : Probability.eventProb Hcorr ≤ rhs := by
    rw [Probability.eventProb_prod_eq_avg_right Hcorr]
    calc
      Probability.avg (fun z : Base => Probability.eventProb (fun c : Corr => Hcorr (z, c))) ≤
          Probability.avg (fun _z : Base => rhs) := by
        apply Probability.avg_le_avg
        intro z
        exact hfiber z
      _ = rhs := Probability.avg_const _
  have hequiv :
      Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        let curve := almssAnchoredBatchCurve
          (fun j => (levelTag j : K)) (fun j => (blockTag j : K)) (fun j => (enum j : K))
          nodesTwo nodesFirst nodesRestrict R.batch.1 scalar R.anchorPoint
        let point := curveEval curve (R.curveParameter : K)
        (B (point, R.lineDirection)).eval (R.lineParameter : K) =
            A (fun j => point j + (R.lineParameter : K) * R.lineDirection j) ∧
          MvPolynomial.eval (fun _ : Fin 1 => (R.curveParameter : K))
              (Q R.batch R.anchorPoint) =
            (B (point, R.lineDirection)).eval 0 ∧
          ∃ n : AlmssBatchNode.{u} p h m,
            MvPolynomial.eval (fun _ : Fin 1 => (scalar (.inl n) : K))
                (Q R.batch R.anchorPoint) ≠
              MvPolynomial.eval
                (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                  (fun j => (blockTag j : K)) (fun j => (enum j : K))
                  nodesTwo nodesFirst nodesRestrict R.batch.1 n) P) =
        Probability.eventProb Hcorr := by
    apply Probability.eventProb_equiv e
    intro R
    rcases R with ⟨r, a, t, s, d⟩
    dsimp [e, inner]
    simp [Hcorr, Corr, Base, Point, Fresh, Units]
  rw [hequiv]
  exact havg

/-- For every polynomial `P` of total degree at most `d`, the probability over the regular random
tape that the weighted barycentric sum of `P` over the `m' + 3` condition-(2) points is nonzero is
at most `3 · rejProb + dist(decoded point oracle, P) + d / (|K| - 1) +
ℓ'' / |fresh curve parameters|`. -/
theorem almssRegularSupportedVerifierData_conditionTwo_eventProb_le_aggregate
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
    (hP : P.totalDegree ≤ dParam h m) :
    let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      (∑ j : Fin (mPrime m + 3),
        PCP.ABSSW.weightedBarycentricCoefficient
          (almssConditionTwoAffineEmbedding R.batch.1 nodesFirst hnodesFirst) j *
          MvPolynomial.eval
            (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
              (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict R.batch.1 (.inl j)) P) ≠ 0) ≤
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
    (∑ j : Fin (mPrime m + 3),
      PCP.ABSSW.weightedBarycentricCoefficient
        (almssConditionTwoAffineEmbedding R.batch.1 nodesFirst hnodesFirst) j *
        MvPolynomial.eval
          (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
            (fun j => (blockTag j : K)) (fun j => (enum j : K))
            nodesTwo nodesFirst nodesRestrict R.batch.1 (.inl j)) P) ≠ 0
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
    have hdecomp := regularConditionTwo_event_decomposition enum levelTag blockTag Eorig Eaux
      hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
      hfresh L X P R (by simpa [inputBad] using hinput)
    rcases hdecomp with hacc | hline | hcurve | hcorr
    · exact Or.inl hacc
    · exact Or.inr (Or.inl (by simpa [lineBad, f, B, Xold,
          almssRegularSupportedVerifierQueryAddresses, almssBatchQueryAddresses, almssLineThrough,
          almssRegularVerifierCurve, almssGenuineBatchCurveOf] using hline))
    · exact Or.inr (Or.inr (Or.inl (by simpa [curveBad, f, B, Xold,
          almssRegularSupportedVerifierQueryAddresses, almssBatchQueryAddresses, almssLineThrough,
          almssRegularVerifierCurve, almssGenuineBatchCurveOf,
          almssRegularVerifierSupportedCurveAddress,
          almssRegularVerifierGenuineCurveAddress] using hcurve)))
    · refine Or.inr (Or.inr (Or.inr ?_))
      refine ⟨?_, ?_, ?_⟩
      · simpa [correctionGood, Q, f, B, Xold, MvPolynomial.eval_toMvPolynomial] using hcorr.1
      · simpa [correctionGood, Q, f, B, Xold, MvPolynomial.eval_toMvPolynomial] using hcorr.2.1
      · simpa [correctionGood, Q, f, B, Xold, MvPolynomial.eval_toMvPolynomial] using hcorr.2.2
  have haccProb : Probability.eventProb acceptBad = V.rejProb L X := by
    rfl
  have hlineProb : Probability.eventProb lineBad ≤ V.rejProb L X := by
    simpa [lineBad, V, f, B, Xold, almssRegularSupportedVerifierQueryAddresses,
      almssBatchQueryAddresses, almssLineThrough] using
      (almssRegularSupportedVerifierData_decodedLine_rejection_le enum levelTag blockTag Eorig Eaux
        hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
        hfresh L X)
  have hcurveProb : Probability.eventProb curveBad ≤ V.rejProb L X := by
    simpa only [curveBad, V, f, B, Xold,
      almssRegularVerifierSupportedCurveAddress,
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
    let Qbase : AlmssGenuineBatchRandomness (K := K) m →
        (Fin (mPrime m + 1) → K) → MvPolynomial (Fin 1) K := fun r anchorPoint =>
      Polynomial.toMvPolynomial (0 : Fin 1)
        (almssDecodedCurveOracle b Xold
          (almssAnchoredBatchCurve
            (fun j => (levelTag j : K)) (fun j => (blockTag j : K))
            (fun j => (enum j : K)) nodesTwo nodesFirst nodesRestrict r.1 scalar anchorPoint))
    have hQbase : ∀ r anchorPoint, (Qbase r anchorPoint).totalDegree ≤ ellPP h m := by
      intro r anchorPoint
      exact almssDecodedCurveOracle_toMvPolynomial_totalDegree_le hh b Xold
        (almssAnchoredBatchCurve
          (fun j => (levelTag j : K)) (fun j => (blockTag j : K))
          (fun j => (enum j : K)) nodesTwo nodesFirst nodesRestrict r.1 scalar anchorPoint)
    have hcorr := almssRegular_supportedCurveCorrection_eventProb_le
      (levelTag := levelTag) (blockTag := blockTag) (enum := enum)
      (nodesTwo := nodesTwo) (nodesFirst := nodesFirst) (hnodesFirst := hnodesFirst)
      (nodesRestrict := nodesRestrict) (scalar := scalar) (hcard := hcard) (hfresh := hfresh)
      (A := f) (B := B) (P := P) (hB := hB) (hP := hP)
      (Q := Qbase) (hQ := hQbase) (hdegree := by
        have hcardAnchored :
            Fintype.card (AlmssAnchoredBatchNode.{u, v} p h m) =
              Fintype.card (AlmssBatchNode.{u} p h m) + 1 := by
          simp [AlmssAnchoredBatchNode]
        rw [hcardAnchored]
        have hmul := Nat.mul_le_mul_left (dParam h m) hcard
        simpa [ellPP, Nat.mul_comm] using hmul)
    simpa [correctionGood, Q, Qbase, f, B, Xold, almssRegularVerifierCurve,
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
