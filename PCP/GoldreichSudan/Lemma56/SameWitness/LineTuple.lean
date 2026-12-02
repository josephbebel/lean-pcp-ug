import PCP.GoldreichSudan.Lemma56.SameWitness.Oracles

namespace PCP.GoldreichSudan
section

open Probability

noncomputable section

/-!
# Lemma 5.6: the decoded line polynomials of a proof

The point-versus-line part of the soundness analysis in the proof of Lemma 5.6 of Goldreich–Sudan
(built on the Arora–Lund–Motwani–Sudan–Szegedy (ALMSS) verifier). For a polynomial `P` of total
degree `< d`, the probability that the decoded line polynomial on the verifier's line differs from
the restriction of `P` to that line, multiplied by `1 - d/(|K| - 1)`, is at most the rejection
probability plus the relative distance of the decoded point oracle from `P`.

For each mismatching line, the two univariate polynomials agree at fewer than `d` nonzero
parameters. At every other parameter `s`, acceptance and agreement of the point oracle with `P` at
the line point for `s` would force the two polynomials to agree there. Averaging over the regular
randomness gives the bound.
-/

set_option maxHeartbeats 3000000 in
/-- The line-query comparison in the soundness analysis of Lemma 5.6: for `P` of total degree
`< d`, `(1 - d/(|K| - 1)) · Pr[decoded line polynomial ≠ restriction of P to the line]` is at most
`rejProb + dist(decoded point oracle, P)`. -/
theorem almssRegularSupportedVerifierData_linePolynomialMismatch_mul_le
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
    let lineOf := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      almssLineThrough
        (almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar R)
        R.curveParameter R.lineDirection
    let f := almssDecodedPointOracle hh b Xold
    let B := almssDecodedLineOracle (hh := hh) b Xold
    let M : AlmssLine K m → Prop := fun line =>
      B line ≠ restrictToLine (⟨line.1, line.2⟩ : Line K (mPrime m + 1)) P
    (1 - (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ)) *
        Probability.eventProb (fun R => M (lineOf R)) ≤
      V.rejProb L X + PCP.ALMSS.dist f (fun z => MvPolynomial.eval z P) := by
  classical
  dsimp
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    scalar X
  let Point := Fin (mPrime m + 1) → K
  let Unit := Kˣ
  let Sample := (Point × Point) × Unit
  let lineOf := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    almssLineThrough
      (almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar R)
      R.curveParameter R.lineDirection
  let pointOf := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    fun j =>
      curveEval
          (almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
            scalar R) R.curveParameter j +
        R.lineParameter * R.lineDirection j
  let f := almssDecodedPointOracle hh b Xold
  let B := almssDecodedLineOracle (hh := hh) b Xold
  let M : AlmssLine K m → Prop := fun line =>
    B line ≠ restrictToLine (⟨line.1, line.2⟩ : Line K (mPrime m + 1)) P
  let Reject : Sample → Prop := fun sample =>
    (B sample.1).eval (sample.2 : K) ≠ f (lineEval sample.1 sample.2)
  let PointBad : Sample → Prop := fun sample =>
    f (lineEval sample.1 sample.2) ≠ MvPolynomial.eval (lineEval sample.1 sample.2) P
  let Collision : Sample → Prop := fun sample =>
    M sample.1 ∧
      (B sample.1).eval (sample.2 : K) =
        (restrictToLine (⟨sample.1.1, sample.1.2⟩ : Line K (mPrime m + 1)) P).eval
          (sample.2 : K)
  let Msample : Sample → Prop := fun sample => M sample.1
  have hdegreeB : ∀ line : AlmssLine K m, (B line).natDegree ≤ dParam h m := by
    intro line
    exact (almssDecodedLineOracle_degree_pred b Xold line).trans (Nat.sub_le _ _)
  have hdegreeP : ∀ line : AlmssLine K m,
      (restrictToLine (⟨line.1, line.2⟩ : Line K (mPrime m + 1)) P).natDegree ≤ dParam h m := by
    intro line
    exact (restrictToLine_natDegree_le _ _).trans (Nat.le_of_lt hP)
  have hcollision_fiber : ∀ line : AlmssLine K m,
      Probability.eventProb (fun s : Unit => Collision (line, s)) ≤
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) *
          Probability.eventProb (fun _s : Unit => M line) := by
    intro line
    by_cases hM : M line
    · have hpoly : B line -
          restrictToLine (⟨line.1, line.2⟩ : Line K (mPrime m + 1)) P ≠ 0 := by
        exact sub_ne_zero.mpr hM
      have hroot := PCP.ABSSW.polynomial_zero_eventProb_units_le_natDegree_div_card_sub_one
        (B line - restrictToLine (⟨line.1, line.2⟩ : Line K (mPrime m + 1)) P) hpoly
      have hdegree : (B line -
          restrictToLine (⟨line.1, line.2⟩ : Line K (mPrime m + 1)) P).natDegree ≤ dParam h m :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (hdegreeB line) (hdegreeP line))
      have hroot' : Probability.eventProb (fun s : Unit =>
          (B line).eval (s : K) =
            (restrictToLine (⟨line.1, line.2⟩ : Line K (mPrime m + 1)) P).eval (s : K)) ≤
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) := by
        have hevent : (fun s : Unit =>
            (B line).eval (s : K) =
              (restrictToLine (⟨line.1, line.2⟩ : Line K (mPrime m + 1)) P).eval (s : K)) =
            fun s : Unit => (B line -
              restrictToLine (⟨line.1, line.2⟩ : Line K (mPrime m + 1)) P).eval (s : K) = 0 := by
          funext s
          simp only [Polynomial.eval_sub]
          apply propext
          constructor
          · intro hs
            rw [hs]
            ring
          · exact sub_eq_zero.mp
        rw [hevent]
        exact hroot.trans (div_le_div_of_nonneg_right
          (by exact_mod_cast hdegree) (Nat.cast_nonneg _))
      have hevent : (fun s : Unit => Collision (line, s)) = fun s : Unit =>
          (B line).eval (s : K) =
            (restrictToLine (⟨line.1, line.2⟩ : Line K (mPrime m + 1)) P).eval (s : K) := by
        funext s
        simp [Collision, hM]
      rw [hevent, Probability.eventProb_const]
      convert hroot' using 1
      all_goals simp [hM, Probability.propIndicator]
    · have hfalse : ∀ s : Unit, ¬ Collision (line, s) := by
        intro s hs
        exact hM hs.1
      rw [show (fun s : Unit => Collision (line, s)) = fun _s : Unit => False by
        funext s
        apply propext
        constructor
        · exact hfalse s
        · intro hs
          exact False.elim hs]
      simp [hM]
  have hcollision : Probability.eventProb Collision ≤
      (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) *
        Probability.eventProb Msample := by
    rw [Probability.eventProb_prod_eq_avg_right]
    calc
      Probability.avg (fun line : AlmssLine K m =>
          Probability.eventProb (fun s : Unit => Collision (line, s))) ≤
          Probability.avg (fun line : AlmssLine K m =>
            (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) *
              Probability.eventProb (fun _s : Unit => M line)) :=
        Probability.avg_le_avg hcollision_fiber
      _ = (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) *
          Probability.eventProb Msample := by
        rw [Probability.avg_mul_left]
        have hMprod : Probability.eventProb Msample =
            Probability.avg (fun line : AlmssLine K m =>
              Probability.eventProb (fun _s : Unit => M line)) := by
          rw [Probability.eventProb_prod_eq_avg_right]
        rw [hMprod]
  have hcover : ∀ sample : Sample, Msample sample →
      Collision sample ∨ Reject sample ∨ PointBad sample := by
    intro sample hM
    by_cases hcollision' :
        (B sample.1).eval (sample.2 : K) =
          (restrictToLine (⟨sample.1.1, sample.1.2⟩ : Line K (mPrime m + 1)) P).eval
            (sample.2 : K)
    · exact Or.inl ⟨hM, hcollision'⟩
    · by_cases hreject : Reject sample
      · exact Or.inr (Or.inl hreject)
      · right
        right
        have hcheck :
            (B sample.1).eval (sample.2 : K) = f (lineEval sample.1 sample.2) :=
          not_ne_iff.mp hreject
        have htrue :
            (restrictToLine (⟨sample.1.1, sample.1.2⟩ : Line K (mPrime m + 1)) P).eval
                (sample.2 : K) =
              MvPolynomial.eval (lineEval sample.1 sample.2) P := by
          exact restrictToLine_eval _ _ _
        by_contra hnotbad
        exact hcollision' (hcheck.trans (hnotbad.trans htrue.symm))
  have hunion : Probability.eventProb Msample ≤
      Probability.eventProb Collision + (Probability.eventProb Reject + Probability.eventProb PointBad) := by
    have hmono := Probability.eventProb_mono (fun sample hsample => hcover sample hsample)
    have hor := Probability.eventProb_or_le (fun sample => Collision sample)
      (fun sample => Reject sample ∨ PointBad sample)
    have hor' := Probability.eventProb_or_le Reject PointBad
    calc
      Probability.eventProb Msample ≤ Probability.eventProb (fun sample =>
          Collision sample ∨ Reject sample ∨ PointBad sample) := hmono
      _ ≤ Probability.eventProb Collision + Probability.eventProb (fun sample =>
          Reject sample ∨ PointBad sample) := hor
      _ ≤ Probability.eventProb Collision +
          (Probability.eventProb Reject + Probability.eventProb PointBad) := by
        linarith [hor']
  have hunion' : Probability.eventProb Msample ≤
      Probability.eventProb Collision + (Probability.eventProb Reject + Probability.eventProb PointBad) := by
    exact hunion
  let Std := Point × (Point × Unit)
  let RejectStd : Std → Prop := fun sample =>
    (B (sample.1, sample.2.1)).eval (sample.2.2 : K) ≠
      f (lineEval (sample.1, sample.2.1) sample.2.2)
  let PointBadStd : Std → Prop := fun sample =>
    f (lineEval (sample.1, sample.2.1) sample.2.2) ≠
      MvPolynomial.eval (lineEval (sample.1, sample.2.1) sample.2.2) P
  have hassoc_reject : Probability.eventProb Reject = Probability.eventProb RejectStd := by
    symm
    apply Probability.eventProb_equiv (Equiv.prodAssoc Point Point Unit).symm
    intro sample
    rfl
  have hassoc_pointBad : Probability.eventProb PointBad = Probability.eventProb PointBadStd := by
    symm
    apply Probability.eventProb_equiv (Equiv.prodAssoc Point Point Unit).symm
    intro sample
    rfl
  have hsample_reject : Probability.eventProb RejectStd =
      Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        (B (lineOf R)).eval (R.lineParameter : K) ≠
          f (lineEval (lineOf R) (R.lineParameter : K))) := by
    have hsample := almssRegularVerifier_pointLineSample_eventProb_eq levelTag blockTag enum
      nodesTwo nodesFirst hnodesFirst nodesRestrict scalar hcard hfresh RejectStd
    simpa [RejectStd, lineOf, pointOf, lineEval, almssLineThrough] using hsample.symm
  have hsample_pointBad : Probability.eventProb PointBadStd =
      Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        f (lineEval (lineOf R) (R.lineParameter : K)) ≠
          MvPolynomial.eval (lineEval (lineOf R) (R.lineParameter : K)) P) := by
    have hsample := almssRegularVerifier_pointLineSample_eventProb_eq levelTag blockTag enum
      nodesTwo nodesFirst hnodesFirst nodesRestrict scalar hcard hfresh PointBadStd
    simpa [PointBadStd, lineOf, pointOf, lineEval, almssLineThrough] using hsample.symm
  have hpointLaw : Probability.eventProb PointBad =
      PCP.ALMSS.dist f (fun z => MvPolynomial.eval z P) := by
    rw [hassoc_pointBad, hsample_pointBad]
    have hpoint_event :
        (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      f (lineEval (lineOf R) (R.lineParameter : K)) ≠
            MvPolynomial.eval (lineEval (lineOf R) (R.lineParameter : K)) P) =
        (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
          f (fun j =>
              curveEval
                  (almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst
                    nodesRestrict scalar R) R.curveParameter j +
                R.lineParameter * R.lineDirection j) ≠
            MvPolynomial.eval (fun j =>
              curveEval
                  (almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst
                    nodesRestrict scalar R) R.curveParameter j +
                R.lineParameter * R.lineDirection j) P) := by
      funext R
      have hshift :
          lineEval (lineOf R) (R.lineParameter : K) =
            (fun j =>
              curveEval
                  (almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst
                    nodesRestrict scalar R) R.curveParameter j +
                R.lineParameter * R.lineDirection j) := by
        funext j
        rfl
      rw [hshift]
    rw [hpoint_event]
    have hpoint := almssRegularVerifier_point_eventProb_eq levelTag blockTag enum nodesTwo
      nodesFirst hnodesFirst nodesRestrict scalar hcard hfresh
      (fun z : Point => f z ≠ MvPolynomial.eval z P)
    simpa [PCP.ALMSS.dist] using hpoint
  have hrejectLaw : Probability.eventProb Reject ≤ V.rejProb L X := by
    rw [hassoc_reject, hsample_reject]
    change Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      (B (lineOf R)).eval (R.lineParameter : K) ≠
        f (lineEval (lineOf R) (R.lineParameter : K))) ≤
        (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).rejProb L X
    have hrejection_event :
        (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
          (B (lineOf R)).eval (R.lineParameter : K) ≠
            f (lineEval (lineOf R) (R.lineParameter : K))) =
        (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
          (B (lineOf R)).eval (R.lineParameter : K) ≠
            f (fun j =>
              curveEval
                  (almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst
                    nodesRestrict scalar R) R.curveParameter j +
                R.lineParameter * R.lineDirection j)) := by
      funext R
      have hshift :
          lineEval (lineOf R) (R.lineParameter : K) =
            (fun j =>
              curveEval
                  (almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst
                    nodesRestrict scalar R) R.curveParameter j +
                R.lineParameter * R.lineDirection j) := by
        funext j
        rfl
      rw [hshift]
    rw [hrejection_event]
    have hrejection :=
      almssRegularSupportedVerifierData_decodedLine_rejection_le enum levelTag
        blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict
        hnodesRestrict scalar hcard hfresh L X
    simpa [f, B, Xold, lineOf, lineEval, almssLineThrough,
      almssRegularSupportedVerifierQueryAddresses, almssBatchQueryAddresses] using hrejection
  have hsamplerM : Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      M (lineOf R)) = Probability.eventProb Msample := by
    have hline := almssRegularVerifier_pointLineSample_eventProb_eq levelTag blockTag enum
      nodesTwo nodesFirst hnodesFirst nodesRestrict scalar hcard hfresh
      (fun sample : Point × (Point × Unit) => M (sample.1, sample.2.1))
    calc
      Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar => M (lineOf R)) =
          Probability.eventProb (fun R => M (lineOf R)) := rfl
      _ = Probability.eventProb (fun sample : Point × (Point × Unit) => M (sample.1, sample.2.1)) := by
        simpa [lineOf, almssLineThrough] using hline
      _ = Probability.eventProb Msample := by
        apply Probability.eventProb_equiv (Equiv.prodAssoc Point Point Unit).symm
        intro sample
        rfl
  have hsamplerReject : Probability.eventProb Reject ≤ V.rejProb L X := hrejectLaw
  have hsamplerPoint : Probability.eventProb PointBad =
      PCP.ALMSS.dist f (fun z => MvPolynomial.eval z P) := hpointLaw
  have hmaster : (1 - (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ)) *
      Probability.eventProb Msample ≤ Probability.eventProb Reject + Probability.eventProb PointBad := by
    have hcoef : 0 ≤ (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) := by positivity
    have hmnonneg : 0 ≤ Probability.eventProb Msample := eventProb_nonneg _
    nlinarith [hcollision, hunion']
  change (1 - (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ)) *
      Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        M (lineOf R)) ≤
      V.rejProb L X + PCP.ALMSS.dist f (fun z => MvPolynomial.eval z P)
  calc
    (1 - (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ)) *
        Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar => M (lineOf R)) =
        (1 - (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ)) *
          Probability.eventProb Msample := by rw [hsamplerM]
    _ ≤ Probability.eventProb Reject + Probability.eventProb PointBad := hmaster
    _ ≤ V.rejProb L X + PCP.ALMSS.dist f (fun z => MvPolynomial.eval z P) := by
      exact add_le_add hrejectLaw (le_of_eq hpointLaw)

end

end
end PCP.GoldreichSudan
