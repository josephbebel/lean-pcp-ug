import PCP.GoldreichSudan.Lemma56.SameWitness.LineTuple
import PCP.GoldreichSudan.Lemma56.Regular.Correction

/-!
# Lemma 5.6: the decoded curve polynomials of a proof

Part of the soundness analysis in the proof of Lemma 5.6 of Goldreich–Sudan (built on the
Arora–Lund–Motwani–Sudan–Szegedy (ALMSS) verifier). This file proves root-counting bounds for
univariate polynomials sampled over a finite parameter set, and uses them to bound the probability
that the decoded curve polynomial queried by the regular verifier differs from the restriction of
a polynomial `P` to the curve, in terms of the probability of a line mismatch and the rejection
probability (`almssRegularSupportedVerifierData_curvePolynomialMismatch_mul_le`).
-/

namespace PCP.GoldreichSudan
section

open DHK

noncomputable section

set_option maxHeartbeats 1000000 in
/-- Root counting over a finite parameter set `T` embedded in `K` by `ι`: for random
univariate polynomials `p ω`, `q ω` of degree at most `d`, the probability over `ω` and a uniform
`t ∈ T` that `p ω` and `q ω` differ at `ι t` is at least `(1 - d/|T|)` times the probability that
`p ω ≠ q ω`. -/
theorem finiteType_polynomial_agree_eventProb_mul_le
    {K T Ω : Type*} [Field K] [Fintype K] [Fintype T] [Fintype Ω] [Nonempty T]
    (ι : T → K) (hι : Function.Injective ι) (d : ℕ)
    (p q : Ω → MvPolynomial (Fin 1) K)
    (hp : ∀ ω, (p ω).totalDegree ≤ d)
    (hq : ∀ ω, (q ω).totalDegree ≤ d) :
    (1 - (d : ℝ) / Fintype.card T) *
        Probability.eventProb (fun ω => p ω ≠ q ω) ≤
      Probability.eventProb (fun z : Ω × (Fin 1 → T) =>
        MvPolynomial.eval (fun i => ι (z.2 i)) (p z.1) ≠
          MvPolynomial.eval (fun i => ι (z.2 i)) (q z.1)) := by
  classical
  let c : ℝ := 1 - (d : ℝ) / Fintype.card T
  have hfiber : ∀ ω : Ω,
      c * Probability.propIndicator (p ω ≠ q ω) ≤
        Probability.eventProb (fun z : Fin 1 → T =>
          MvPolynomial.eval (fun i => ι (z i)) (p ω) ≠
            MvPolynomial.eval (fun i => ι (z i)) (q ω)) := by
    intro ω
    by_cases hpq : p ω = q ω
    · simp [hpq, Probability.propIndicator]
    · have hroot := finiteType_mvPolynomial_agree_eventProb_le_degree_div_card
        ι hι (p ω) (q ω) hpq (hp ω) (hq ω)
      have hneq := Probability.eventProb_not_eq_one_sub
        (fun z : Fin 1 → T =>
          MvPolynomial.eval (fun i => ι (z i)) (p ω) =
            MvPolynomial.eval (fun i => ι (z i)) (q ω))
      have hdetect :
          1 - (d : ℝ) / Fintype.card T ≤
            Probability.eventProb (fun z : Fin 1 → T =>
              MvPolynomial.eval (fun i => ι (z i)) (p ω) ≠
                MvPolynomial.eval (fun i => ι (z i)) (q ω)) := by
        rw [hneq]
        linarith [hroot]
      simpa [c, hpq, Probability.propIndicator] using hdetect
  calc
    (1 - (d : ℝ) / Fintype.card T) *
        Probability.eventProb (fun ω => p ω ≠ q ω) =
        Probability.avg (fun ω : Ω => c * Probability.propIndicator (p ω ≠ q ω)) := by
      unfold Probability.eventProb
      rw [Probability.avg_mul_left]
      rfl
    _ ≤ Probability.avg (fun ω : Ω =>
        Probability.eventProb (fun z : Fin 1 → T =>
          MvPolynomial.eval (fun i => ι (z i)) (p ω) ≠
            MvPolynomial.eval (fun i => ι (z i)) (q ω))) :=
      Probability.avg_le_avg hfiber
    _ = Probability.eventProb (fun z : Ω × (Fin 1 → T) =>
        MvPolynomial.eval (fun i => ι (z.2 i)) (p z.1) ≠
          MvPolynomial.eval (fun i => ι (z.2 i)) (q z.1)) := by
      rw [Probability.eventProb_prod_eq_avg_right]

set_option maxHeartbeats 1000000 in
/-- Root counting over a finite parameter set `T` embedded in `K` by `ι`: the probability that
`p ω ≠ q ω` but they agree at `ι t` for a uniform `t ∈ T` is at most `d/|T|` times the probability
that `p ω ≠ q ω`. -/
theorem finiteType_polynomial_collision_eventProb_le
    {K T Ω : Type*} [Field K] [Fintype K] [Fintype T] [Fintype Ω] [Nonempty T]
    (ι : T → K) (hι : Function.Injective ι) (d : ℕ)
    (p q : Ω → MvPolynomial (Fin 1) K)
    (hp : ∀ ω, (p ω).totalDegree ≤ d)
    (hq : ∀ ω, (q ω).totalDegree ≤ d) :
    Probability.eventProb (fun z : Ω × (Fin 1 → T) =>
        p z.1 ≠ q z.1 ∧
          MvPolynomial.eval (fun i => ι (z.2 i)) (p z.1) =
            MvPolynomial.eval (fun i => ι (z.2 i)) (q z.1)) ≤
      (d : ℝ) / Fintype.card T * Probability.eventProb (fun ω => p ω ≠ q ω) := by
  classical
  have hfiber : ∀ ω : Ω,
      Probability.eventProb (fun z : Fin 1 → T =>
          p ω ≠ q ω ∧
            MvPolynomial.eval (fun i => ι (z i)) (p ω) =
              MvPolynomial.eval (fun i => ι (z i)) (q ω)) ≤
        (d : ℝ) / Fintype.card T * Probability.propIndicator (p ω ≠ q ω) := by
    intro ω
    by_cases hpq : p ω = q ω
    · simp [hpq, Probability.propIndicator]
    · have hroot := finiteType_mvPolynomial_agree_eventProb_le_degree_div_card
        ι hι (p ω) (q ω) hpq (hp ω) (hq ω)
      simpa [hpq, Probability.propIndicator] using hroot
  calc
    Probability.eventProb (fun z : Ω × (Fin 1 → T) =>
        p z.1 ≠ q z.1 ∧
          MvPolynomial.eval (fun i => ι (z.2 i)) (p z.1) =
            MvPolynomial.eval (fun i => ι (z.2 i)) (q z.1)) =
        Probability.avg (fun ω : Ω => Probability.eventProb (fun z : Fin 1 → T =>
          p ω ≠ q ω ∧
            MvPolynomial.eval (fun i => ι (z i)) (p ω) =
              MvPolynomial.eval (fun i => ι (z i)) (q ω))) := by
      rw [Probability.eventProb_prod_eq_avg_right]
    _ ≤ Probability.avg (fun ω : Ω =>
        (d : ℝ) / Fintype.card T * Probability.propIndicator (p ω ≠ q ω)) :=
      Probability.avg_le_avg hfiber
    _ = (d : ℝ) / Fintype.card T * Probability.eventProb (fun ω => p ω ≠ q ω) := by
      unfold Probability.eventProb
      rw [Probability.avg_mul_left]
      rfl

set_option maxHeartbeats 3000000 in
/-- The curve-query comparison in the soundness analysis of Lemma 5.6. For a polynomial `P` of
total degree `< d`, let `CurveBad` be the event that the decoded curve polynomial on the verifier's
curve differs from the restriction of `P` to that curve, and `LineBad` the event that the decoded
line polynomial on the line through the curve point differs from the restriction of `P`. Then
`(1 - ℓ''/|fresh curve parameters|) · Pr[CurveBad] ≤ Pr[LineBad] + rejProb`.

The proof fixes the curve and line data, counts the fresh parameters at which the two curve
polynomials agree, uses the line-versus-curve check at the other parameters, and then averages over
the regular randomness. -/
theorem almssRegularSupportedVerifierData_curvePolynomialMismatch_mul_le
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
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree < dParam h m) :
    let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
      scalar X
    let curveOf := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar R
    let lineOf := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      almssLineThrough (curveOf R) R.curveParameter R.lineDirection
    let B := almssDecodedLineOracle (hh := hh) b Xold
    let Q := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      almssDecodedCurveOracle b Xold (curveOf R)
    let CurveBad := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      Q R ≠ almssCurveRestriction (curveOf R) P
    let LineBad := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      B (lineOf R) ≠
        restrictToLine (⟨(lineOf R).1, (lineOf R).2⟩ : Line K (mPrime m + 1)) P
    (1 - (ellPP h m : ℝ) /
        (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ)) *
        Probability.eventProb CurveBad ≤
      Probability.eventProb LineBad + V.rejProb L X := by
  classical
  dsimp
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    scalar X
  let curveOf := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar R
  let lineOf := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    almssLineThrough (curveOf R) R.curveParameter R.lineDirection
  let B := almssDecodedLineOracle (hh := hh) b Xold
  let Q := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    almssDecodedCurveOracle b Xold (curveOf R)
  let T := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    almssCurveRestriction (curveOf R) P
  let CurveBad := fun R : AlmssRegularVerifierRandomness K p h m scalar => Q R ≠ T R
  let LineBad := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    B (lineOf R) ≠
      restrictToLine (⟨(lineOf R).1, (lineOf R).2⟩ : Line K (mPrime m + 1)) P
  let Reject := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    (B (lineOf R)).eval 0 ≠ (Q R).eval (R.curveParameter : K)
  let Collision := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    CurveBad R ∧ (Q R).eval (R.curveParameter : K) =
      (T R).eval (R.curveParameter : K)
  have hcover : ∀ R : AlmssRegularVerifierRandomness K p h m scalar,
      CurveBad R → Collision R ∨ LineBad R ∨ Reject R := by
    intro R hbad
    by_cases hcollision : (Q R).eval (R.curveParameter : K) =
        (T R).eval (R.curveParameter : K)
    · exact Or.inl ⟨hbad, hcollision⟩
    · by_cases hline : LineBad R
      · exact Or.inr (Or.inl hline)
      · right
        right
        intro hcheck
        apply hcollision
        have hlineEq : B (lineOf R) =
            restrictToLine
              (⟨(lineOf R).1, (lineOf R).2⟩ : Line K (mPrime m + 1)) P :=
          not_ne_iff.mp hline
        calc
          (Q R).eval (R.curveParameter : K) = (B (lineOf R)).eval 0 := hcheck.symm
          _ = (restrictToLine
              (⟨(lineOf R).1, (lineOf R).2⟩ : Line K (mPrime m + 1)) P).eval 0 := by
                rw [hlineEq]
          _ = MvPolynomial.eval (curveEval (curveOf R) (R.curveParameter : K)) P := by
                simpa [lineOf, almssLineThrough] using
                  (restrictToLine_eval
                    (⟨(lineOf R).1, (lineOf R).2⟩ : Line K (mPrime m + 1)) P 0)
          _ = (T R).eval (R.curveParameter : K) := by
                exact (almssCurveRestriction_eval (curveOf R) P
                  (R.curveParameter : K)).symm
  have hcollision : Probability.eventProb Collision ≤
      (ellPP h m : ℝ) / (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ) *
        Probability.eventProb CurveBad := by
    let Base := AlmssGenuineBatchRandomness (K := K) m × (Fin (mPrime m + 1) → K)
    let Unused := (Fin (mPrime m + 1) → K) × Kˣ
    let Fresh := AlmssFreshCurveParameter scalar
    let : Nonempty Fresh := almssFreshCurveParameter_nonempty scalar hfresh
    let curveBase : Base → AlmssCurve K h m := fun z =>
      almssGenuineBatchCurveOf levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar z
    let Qmv : Base → MvPolynomial (Fin 1) K := fun z =>
      Polynomial.toMvPolynomial 0 (almssDecodedCurveOracle b Xold (curveBase z))
    let Tmv : Base → MvPolynomial (Fin 1) K := fun z =>
      Polynomial.toMvPolynomial 0 (almssCurveRestriction (curveBase z) P)
    have hQdegree : ∀ z : Base, (Qmv z).totalDegree ≤ ellPP h m := by
      intro z
      simpa [Qmv] using
        (almssDecodedCurveOracle_toMvPolynomial_totalDegree_le hh b Xold (curveBase z))
    have hTdegree : ∀ z : Base, (Tmv z).totalDegree ≤ ellPP h m := by
      intro z
      have hnat : (almssCurveRestriction (curveBase z) P).natDegree < ellPP h m :=
        almssCurveRestriction_natDegree_lt_ellPP (curveBase z) P hP hh
      have hpoly : (Tmv z).totalDegree ≤
          (almssCurveRestriction (curveBase z) P).natDegree := by
        dsimp [Tmv]
        conv_lhs =>
          rw [Polynomial.as_sum_range_C_mul_X_pow
            (almssCurveRestriction (curveBase z) P)]
        simp only [map_sum, map_mul, Polynomial.toMvPolynomial_C,
          Polynomial.toMvPolynomial_X, map_pow]
        apply MvPolynomial.totalDegree_finsetSum_le
        intro i hi
        calc
          (MvPolynomial.C ((almssCurveRestriction (curveBase z) P).coeff i) *
              MvPolynomial.X (0 : Fin 1) ^ i).totalDegree ≤
              (MvPolynomial.C ((almssCurveRestriction (curveBase z) P).coeff i)).totalDegree +
                (MvPolynomial.X (0 : Fin 1) ^ i).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
          _ = i := by simp
          _ ≤ (almssCurveRestriction (curveBase z) P).natDegree := by
            exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact hpoly.trans (Nat.le_of_lt hnat)
    have hroot := finiteType_polynomial_collision_eventProb_le
      (T := Fresh) (Ω := Base) (fun t : Fresh => (t : K)) Subtype.val_injective
      (ellPP h m) Qmv Tmv hQdegree hTdegree
    let e : AlmssRegularVerifierRandomness K p h m scalar ≃
        (Base × (Fin 1 → Fresh)) × Unused :=
      (almssRegularVerifierCurveEquiv scalar).trans
        (((Equiv.refl Base).prodCongr (Equiv.prodComm Unused Fresh)).trans
          ((Equiv.prodAssoc Base Fresh Unused).symm.trans
            (((Equiv.refl Base).prodCongr (Equiv.funUnique (Fin 1) Fresh).symm).prodCongr
              (Equiv.refl Unused))))
    let BaseCollision : Base × (Fin 1 → Fresh) → Prop := fun z =>
      Qmv z.1 ≠ Tmv z.1 ∧
        MvPolynomial.eval (fun i => (z.2 i : K)) (Qmv z.1) =
          MvPolynomial.eval (fun i => (z.2 i : K)) (Tmv z.1)
    have hcollisionTransport : Probability.eventProb Collision = Probability.eventProb BaseCollision := by
      calc
        Probability.eventProb Collision =
            Probability.eventProb (fun z : (Base × (Fin 1 → Fresh)) × Unused =>
              BaseCollision z.1) := by
          apply Probability.eventProb_equiv e
          intro R
          change (Q R ≠ T R ∧
              (Q R).eval (R.curveParameter : K) =
                (T R).eval (R.curveParameter : K)) ↔
            (Polynomial.toMvPolynomial (0 : Fin 1) (Q R) ≠
                Polynomial.toMvPolynomial (0 : Fin 1) (T R) ∧
              MvPolynomial.eval (fun _ => (R.curveParameter : K))
                  (Polynomial.toMvPolynomial (0 : Fin 1) (Q R)) =
                MvPolynomial.eval (fun _ => (R.curveParameter : K))
                  (Polynomial.toMvPolynomial (0 : Fin 1) (T R)))
          rw [(Polynomial.toMvPolynomial_injective (0 : Fin 1)).ne_iff]
          simp
        _ = Probability.eventProb BaseCollision :=
          PCP.ALMSS.eventProb_prod_fst BaseCollision
    have hbadTransport : Probability.eventProb CurveBad =
        Probability.eventProb (fun z : Base => Qmv z ≠ Tmv z) := by
      calc
        Probability.eventProb CurveBad =
            Probability.eventProb (fun z : Base × (Unused × Fresh) => Qmv z.1 ≠ Tmv z.1) := by
          apply Probability.eventProb_equiv (almssRegularVerifierCurveEquiv scalar)
          intro R
          change Q R ≠ T R ↔
            Polynomial.toMvPolynomial (0 : Fin 1) (Q R) ≠
              Polynomial.toMvPolynomial (0 : Fin 1) (T R)
          exact (Polynomial.toMvPolynomial_injective (0 : Fin 1)).ne_iff.symm
        _ = Probability.eventProb (fun z : Base => Qmv z ≠ Tmv z) :=
          PCP.ALMSS.eventProb_prod_fst (fun z : Base => Qmv z ≠ Tmv z)
    rw [hcollisionTransport, hbadTransport]
    exact hroot
  have hunion : Probability.eventProb CurveBad ≤
      Probability.eventProb Collision + (Probability.eventProb LineBad + Probability.eventProb Reject) := by
    have hmono := Probability.eventProb_mono (fun R hR => hcover R hR)
    have hor := Probability.eventProb_or_le Collision (fun R => LineBad R ∨ Reject R)
    have hor' := Probability.eventProb_or_le LineBad Reject
    calc
      Probability.eventProb CurveBad ≤
          Probability.eventProb (fun R => Collision R ∨ LineBad R ∨ Reject R) := hmono
      _ ≤ Probability.eventProb Collision + Probability.eventProb (fun R => LineBad R ∨ Reject R) := hor
      _ ≤ Probability.eventProb Collision +
          (Probability.eventProb LineBad + Probability.eventProb Reject) := by linarith
  have hreject : Probability.eventProb Reject ≤ V.rejProb L X := by
    simpa [Reject, B, Q, lineOf, curveOf, V, Xold,
      almssRegularSupportedVerifierQueryAddresses, almssBatchQueryAddresses,
      almssRegularVerifierSupportedCurveAddress, almssRegularVerifierGenuineCurveAddress] using
      (almssRegularSupportedVerifierData_decodedCurve_rejection_le enum levelTag blockTag Eorig
        Eaux hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict
        scalar hcard hfresh L X)
  have hfactor_nonneg : 0 ≤
      (ellPP h m : ℝ) / (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ) := by positivity
  nlinarith

end

end
end PCP.GoldreichSudan
