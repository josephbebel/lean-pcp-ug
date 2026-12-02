import PCP.GoldreichSudan.Lemma56.SameWitness.InputPolynomialTuple
import PCP.GoldreichSudan.Lemma56.SameWitness.ProportionalMismatch
import PCP.GoldreichSudan.Lemma56.SameWitness.LocalAnswer

universe u v

namespace PCP.GoldreichSudan
section

open DHK

noncomputable section

/-!
# Goldreich–Sudan Lemma 5.6: the complete local answer tuple

This file belongs to the proof of Lemma 5.6 of Goldreich–Sudan (*Locally Testable Codes and PCPs
of Almost-Linear Length*) for the regular Arora–Lund–Motwani–Sudan–Szegedy (ALMSS) verifier. On an
accepting tape, the decoded `p+3` answer tuple equals the tuple induced by an ambient polynomial
as soon as its input answers, point answer, line coefficients below the degree bound and curve
coefficients do. Consequently the whole decoded answer tuple differs from the polynomial tuple
with probability at most `49` times the rejection probability.
-/

/-- Decoding one queried block from a complete verifier view gives exactly the decoded oracle
answer at that query address. -/
theorem almssResponseDecode_view_coord
    {K : Type} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    {p ell p' h m k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) K)
    (V : LinearInnerVerifierData (ZMod 2) p ell p' (ellPP h m * k))
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p V.n V.N → Sym (ZMod 2) (ellPP h m * k))
    (R : V.Rand) (s : Fin p') (t : Fin (ellPP h m)) :
    almssResponseDecode b (V.view L X R) s t =
      almssAnswerDecode b (X (V.query L R s)) t := by
  unfold almssResponseDecode almssAnswerDecode LinearInnerVerifierData.view
  apply congrArg b.repr.symm
  apply congrArg Finsupp.equivFunOnFinite.symm
  funext j
  simp

/-- The complete decoded curve polynomial stores the original queried coefficient at every
coordinate of the common answer block. -/
theorem almssDecodedCurveOracle_coeff
    {K : Type} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    {p h m k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) K)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) → Sym (ZMod 2) (ellPP h m * k))
    (curve : AlmssCurve K h m) (r : Fin (ellPP h m)) :
    (almssDecodedCurveOracle b X curve).coeff (r : ℕ) =
      almssAnswerDecode b
        (X (Sum.inr (almssProofAddressEquiv (K := K) h m
          (Sum.inr (Sum.inr curve))))) r := by
  classical
  unfold almssDecodedCurveOracle
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  simpa [Fin.ext_iff] using
    (Finset.sum_ite_eq (Finset.univ : Finset (Fin (ellPP h m))) r
      (fun q => almssAnswerDecode b
        (X (Sum.inr (almssProofAddressEquiv (K := K) h m
          (Sum.inr (Sum.inr curve))))) q))

/-- The decoded line polynomial stores the original queried coefficient at every line
coordinate below the degree bound. -/
theorem almssDecodedLineOracle_coeff
    {K : Type} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    {p h m k : ℕ} {hh : 0 < h}
    (b : Module.Basis (Fin k) (ZMod 2) K)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card (AlmssProofAddress K h m)) → Sym (ZMod 2) (ellPP h m * k))
    (line : AlmssLine K m) (r : Fin (dParam h m)) :
    (almssDecodedLineOracle (hh := hh) b X line).coeff (r : ℕ) =
      almssAnswerDecode b
        (X (Sum.inr (almssProofAddressEquiv (K := K) h m
          (Sum.inr (Sum.inl line)))))
        (Fin.castLE (dParam_le_ellPP hh) r) := by
  classical
  unfold almssDecodedLineOracle
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  simpa [Fin.ext_iff] using
    (Finset.sum_ite_eq (Finset.univ : Finset (Fin (dParam h m))) r
      (fun q => almssAnswerDecode b
        (X (Sum.inr (almssProofAddressEquiv (K := K) h m
          (Sum.inr (Sum.inl line)))))
        (Fin.castLE (dParam_le_ellPP hh) q)))

/-- On an accepting regular tape, if the decoded answers agree with the polynomial oracles of `P`
in the four checked positions (the constant term of each input block, the point answer, the line
coefficients below `dParam h m`, and all curve coefficients), then the complete decoded `p+3`
answer tuple equals the polynomial answer tuple. The remaining coordinates are zero padding,
which acceptance forces by `almssRegularSupportedVerifierData_accepts_padding`. -/
theorem almssRegularSupportedVerifierData_accepted_response_eq_polynomial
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
    (R : AlmssRegularVerifierRandomness K p h m scalar)
    (haccept :
      (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).accepts
        L R X) :
    let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    let A := almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
      hnodesFirst nodesRestrict scalar R
    let O : AlmssOracles K p h m :=
      almssPolynomialOracles levelTag (fun i => (blockTag i : K)) P
    let value := almssResponseDecode b (V.view L X R)
    (∀ i : Fin p,
      value (finSumFinEquiv (Sum.inl i)) ⟨0, ellPP_pos hh⟩ = O.fs i (A.1 i)) →
    value (finSumFinEquiv (Sum.inr (0 : Fin 3))) ⟨0, ellPP_pos hh⟩ = O.g A.2.1 →
    (∀ r : Fin (dParam h m),
      value (finSumFinEquiv (Sum.inr (1 : Fin 3)))
          (Fin.castLE (dParam_le_ellPP hh) r) = O.glines A.2.2.1 r) →
    (∀ r : Fin (ellPP h m),
      value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r = O.gcurves A.2.2.2.1 r) →
    value = almssSupportedQueryAnswers hh A O := by
  classical
  dsimp only
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let A := almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
    hnodesFirst nodesRestrict scalar R
  let O : AlmssOracles K p h m :=
    almssPolynomialOracles levelTag (fun i => (blockTag i : K)) P
  let value := almssResponseDecode b (V.view L X R)
  intro hinput hpoint hline hcurve
  obtain ⟨hinputPad, hlinePad, hpointPad⟩ :=
    almssRegularSupportedVerifierData_accepts_padding enum levelTag blockTag Eorig Eaux
      hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar
      hcard hfresh L R X haccept
  funext s t
  rcases hslot : finSumFinEquiv.symm s with i | j
  · have hs : s = finSumFinEquiv (Sum.inl i) := by
      exact (finSumFinEquiv.apply_symm_apply s).symm.trans (congrArg finSumFinEquiv hslot)
    rw [hs]
    by_cases ht : (t : ℕ) = 0
    · have ht0 : t = ⟨0, ellPP_pos hh⟩ := Fin.ext ht
      subst t
      simpa [value, A, O, almssSupportedQueryAnswers, almssInputAnswer,
        almssPadScalar, hs] using hinput i
    · rw [hinputPad i t ht]
      simp [almssSupportedQueryAnswers, almssInputAnswer, almssPadScalar, ht]
  · fin_cases j
    · have hs : s = finSumFinEquiv (Sum.inr (0 : Fin 3)) := by
        exact (finSumFinEquiv.apply_symm_apply s).symm.trans (congrArg finSumFinEquiv hslot)
      rw [hs]
      by_cases ht : (t : ℕ) = 0
      · have ht0 : t = ⟨0, ellPP_pos hh⟩ := Fin.ext ht
        subst t
        simpa [value, A, O, almssSupportedQueryAnswers, almssSupportedProofAnswer,
          almssSupportedThreeProofQueries, almssPadScalar, hs] using hpoint
      · rw [hpointPad t ht]
        simp [almssSupportedQueryAnswers, almssSupportedProofAnswer,
          almssSupportedThreeProofQueries, almssPadScalar, ht]
    · have hs : s = finSumFinEquiv (Sum.inr (1 : Fin 3)) := by
        exact (finSumFinEquiv.apply_symm_apply s).symm.trans (congrArg finSumFinEquiv hslot)
      rw [hs]
      by_cases ht : (t : ℕ) < dParam h m
      · let r : Fin (dParam h m) := ⟨t, ht⟩
        have hcast : Fin.castLE (dParam_le_ellPP hh) r = t := by
          apply Fin.ext
          rfl
        rw [← hcast, hline r]
        simp [almssSupportedQueryAnswers, almssSupportedProofAnswer,
          almssSupportedThreeProofQueries, almssPadLine_apply]
      · have hdt : dParam h m ≤ (t : ℕ) := by omega
        rw [hlinePad t hdt]
        simp only [almssSupportedQueryAnswers, Equiv.symm_apply_apply,
          almssSupportedThreeProofQueries, almssSupportedProofAnswer]
        change 0 = almssPadLine hh (O.glines A.2.2.1) t
        unfold almssPadLine
        symm
        apply Function.extend_apply'
        rintro ⟨r, hr⟩
        have hval := congrArg Fin.val hr
        apply ht
        rw [← hval]
        exact r.isLt
    · have hs : s = finSumFinEquiv (Sum.inr (2 : Fin 3)) := by
        exact (finSumFinEquiv.apply_symm_apply s).symm.trans (congrArg finSumFinEquiv hslot)
      rw [hs]
      rw [hcurve t]
      simp [almssSupportedQueryAnswers, almssSupportedProofAnswer,
        almssSupportedThreeProofQueries]

set_option maxHeartbeats 3000000 in
/-- Let `P` have total degree below `dParam h m`, let the field be large
(`100000 * (dParam h m + 1)^3 ≤ |K|`), let the rejection probability be at most `10⁻⁶`, and let
the decoded point oracle be within relative distance `1/50000` of `P`. Then the complete decoded
answer tuple of the regular ALMSS verifier differs from the tuple induced by `P` with probability
at most `49` times the rejection probability. -/
theorem almssRegularSupportedVerifierData_localPolynomialTuple_eventProb_le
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
    (hP : P.totalDegree < dParam h m)
    (hrej :
      (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).rejProb
          L X ≤ 1 / 1000000)
    (hdist :
      PCP.ALMSS.dist (almssDecodedPointOracle hh b
        (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar X))
        (fun z => MvPolynomial.eval z P) ≤ 1 / 50000) :
    let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    let O : AlmssOracles K p h m :=
      almssPolynomialOracles levelTag (fun i => (blockTag i : K)) P
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      almssResponseDecode b (V.view L X R) ≠
        almssSupportedQueryAnswers hh
          (almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
            hnodesFirst nodesRestrict scalar R) O) ≤
      49 * V.rejProb L X := by
  classical
  dsimp only
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    scalar X
  let O : AlmssOracles K p h m :=
    almssPolynomialOracles levelTag (fun i => (blockTag i : K)) P
  let curveOf := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar R
  let lineOf := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    almssLineThrough (curveOf R) R.curveParameter R.lineDirection
  let pointOf := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    fun j => curveEval (curveOf R) R.curveParameter j +
      (R.lineParameter : K) * R.lineDirection j
  let f := almssDecodedPointOracle hh b Xold
  let B := almssDecodedLineOracle (hh := hh) b Xold
  let Q := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    almssDecodedCurveOracle b Xold (curveOf R)
  let InputBad := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    ∃ i : Fin p, MvPolynomial.eval
        (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
          (fun j => (blockTag j : K)) (fun j => (enum j : K))
          nodesTwo nodesFirst nodesRestrict R.batch.1 (almssInputBatchNode.{u} i)) P ≠
      (almssResponseDecode b (V.view L X R))
        (finSumFinEquiv (Sum.inl i)) ⟨0, ellPP_pos hh⟩
  let PointBad := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    f (pointOf R) ≠ MvPolynomial.eval (pointOf R) P
  let LineBad := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    B (lineOf R) ≠
      restrictToLine (⟨(lineOf R).1, (lineOf R).2⟩ : Line K (mPrime m + 1)) P
  let CurveBad := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    Q R ≠ almssCurveRestriction (curveOf R) P
  let LocalBad := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    almssResponseDecode b (V.view L X R) ≠
      almssSupportedQueryAnswers hh
        (almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
          hnodesFirst nodesRestrict scalar R) O
  have hcover : ∀ R, LocalBad R →
      (¬ V.accepts L R X) ∨ InputBad R ∨ PointBad R ∨ LineBad R ∨ CurveBad R := by
    intro R hlocal
    by_cases haccept : V.accepts L R X
    · by_cases hinput : InputBad R
      · exact Or.inr (Or.inl hinput)
      · by_cases hpoint : PointBad R
        · exact Or.inr (Or.inr (Or.inl hpoint))
        · by_cases hline : LineBad R
          · exact Or.inr (Or.inr (Or.inr (Or.inl hline)))
          · by_cases hcurve : CurveBad R
            · exact Or.inr (Or.inr (Or.inr (Or.inr hcurve)))
            · exfalso
              let Rold := almssVerifierRandomnessOfRegular R
              let Aold := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
                nodesRestrict Rold scalar
              let A := almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo
                nodesFirst hnodesFirst nodesRestrict scalar R
              let value := almssResponseDecode b (V.view L X R)
              have hAraw : almssSupportedRawQuery A = Aold := by
                have hAeq := almssRegularSupportedVerifierQueryAddresses_eq levelTag blockTag enum
                  nodesTwo nodesFirst hnodesFirst nodesRestrict scalar R
                dsimp [A, Aold, Rold]
                rw [hAeq]
                rfl
              have hview := almssRegularSupportedVerifierData_view_lift enum levelTag blockTag
                Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict
                hnodesRestrict scalar hcard hfresh L R X
              have hcoef : ∀ (j : Fin 3) (t : Fin (ellPP h m)),
                  almssAnswerDecode b
                      (Xold (Sum.inr (almssProofAddressEquiv (K := K) h m
                        (almssThreeProofQueries Aold j)))) t =
                    value (finSumFinEquiv (Sum.inr j)) t := by
                intro j t
                have ht := almssVerifierData_view_proof_coord enum levelTag blockTag Eorig Eaux
                  hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict
                  hnodesRestrict scalar hcard L Rold Xold j t
                dsimp at ht
                rw [hview] at ht
                simpa [value, V, Rold, Aold] using ht.symm
              have hcoefA : ∀ (j : Fin 3) (t : Fin (ellPP h m)),
                  almssAnswerDecode b
                      (Xold (Sum.inr (almssProofAddressEquiv (K := K) h m
                        (almssThreeProofQueries (almssSupportedRawQuery A) j)))) t =
                    value (finSumFinEquiv (Sum.inr j)) t := by
                intro j t
                simpa [hAraw] using hcoef j t
              have hinputEq : ∀ i : Fin p,
                  value (finSumFinEquiv (Sum.inl i)) ⟨0, ellPP_pos hh⟩ = O.fs i (A.1 i) := by
                intro i
                have hi : ¬ MvPolynomial.eval
                    (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                      (fun j => (blockTag j : K)) (fun j => (enum j : K))
                      nodesTwo nodesFirst nodesRestrict R.batch.1 (almssInputBatchNode.{u} i)) P ≠
                    value (finSumFinEquiv (Sum.inl i)) ⟨0, ellPP_pos hh⟩ := by
                  intro hi
                  exact hinput ⟨i, hi⟩
                have hiEq := not_ne_iff.mp hi
                calc
                  value (finSumFinEquiv (Sum.inl i)) ⟨0, ellPP_pos hh⟩ =
                      MvPolynomial.eval
                        (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                          (fun j => (blockTag j : K)) (fun j => (enum j : K))
                          nodesTwo nodesFirst nodesRestrict R.batch.1
                          (almssInputBatchNode.{u} i)) P := hiEq.symm
                  _ = O.fs i (A.1 i) := by
                    simp [O, almssPolynomialOracles, A,
                      almssRegularSupportedVerifierQueryAddresses, almssBatchQueryAddresses,
                      almssInputBatchNode, almssInputBatchPoint, almssLevelIndex,
                      almssBatchPoint]
              have hpointEq :
                  value (finSumFinEquiv (Sum.inr (0 : Fin 3))) ⟨0, ellPP_pos hh⟩ =
                    O.g A.2.1 := by
                have hpEq : f (pointOf R) = MvPolynomial.eval (pointOf R) P :=
                  not_ne_iff.mp hpoint
                calc
                  value (finSumFinEquiv (Sum.inr (0 : Fin 3))) ⟨0, ellPP_pos hh⟩ =
                      f (pointOf R) := by
                    rw [← hcoefA (0 : Fin 3) ⟨0, ellPP_pos hh⟩]
                    rfl
                  _ = MvPolynomial.eval (pointOf R) P := hpEq
                  _ = O.g A.2.1 := by
                    rfl
              have hlineEq : ∀ r : Fin (dParam h m),
                  value (finSumFinEquiv (Sum.inr (1 : Fin 3)))
                      (Fin.castLE (dParam_le_ellPP hh) r) = O.glines A.2.2.1 r := by
                intro r
                have hlEq : B (lineOf R) =
                    restrictToLine
                      (⟨(lineOf R).1, (lineOf R).2⟩ : Line K (mPrime m + 1)) P :=
                  not_ne_iff.mp hline
                calc
                  value (finSumFinEquiv (Sum.inr (1 : Fin 3)))
                      (Fin.castLE (dParam_le_ellPP hh) r) =
                      almssAnswerDecode b
                        (Xold (Sum.inr (almssProofAddressEquiv (K := K) h m
                          (Sum.inr (Sum.inl (lineOf R))))))
                        (Fin.castLE (dParam_le_ellPP hh) r) := by
                    simpa [A, almssRegularSupportedVerifierQueryAddresses,
                      almssBatchQueryAddresses, lineOf, curveOf, almssRegularVerifierCurve,
                      almssSupportedRawQuery, almssThreeProofQueries] using
                        (hcoefA (1 : Fin 3) (Fin.castLE (dParam_le_ellPP hh) r)).symm
                  _ = (B (lineOf R)).coeff (r : ℕ) := by
                    exact (almssDecodedLineOracle_coeff b Xold (lineOf R) r).symm
                  _ = (restrictToLine
                      (⟨(lineOf R).1, (lineOf R).2⟩ : Line K (mPrime m + 1)) P).coeff
                        (r : ℕ) := congrArg (fun q : Polynomial K => q.coeff (r : ℕ)) hlEq
                  _ = O.glines A.2.2.1 r := by
                    rfl
              have hcurveEq : ∀ r : Fin (ellPP h m),
                  value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r = O.gcurves A.2.2.2.1 r := by
                intro r
                have hcEq : Q R = almssCurveRestriction (curveOf R) P :=
                  not_ne_iff.mp hcurve
                calc
                  value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r =
                      almssAnswerDecode b
                        (Xold (Sum.inr (almssProofAddressEquiv (K := K) h m
                          (Sum.inr (Sum.inr (curveOf R)))))) r := by
                    simpa [A, almssRegularSupportedVerifierQueryAddresses,
                      almssRegularVerifierSupportedCurveAddress,
                      almssRegularVerifierGenuineCurveAddress, Equiv.setCongr_apply,
                      curveOf, almssRegularVerifierCurve,
                      almssSupportedRawQuery, almssThreeProofQueries] using
                        (hcoefA (2 : Fin 3) r).symm
                  _ = (Q R).coeff (r : ℕ) := by
                    exact (almssDecodedCurveOracle_coeff b Xold (curveOf R) r).symm
                  _ = (almssCurveRestriction (curveOf R) P).coeff (r : ℕ) :=
                    congrArg (fun q : Polynomial K => q.coeff (r : ℕ)) hcEq
                  _ = O.gcurves A.2.2.2.1 r := by
                    rfl
              apply hlocal
              exact almssRegularSupportedVerifierData_accepted_response_eq_polynomial
                enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst
                hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh L X P R haccept
                hinputEq hpointEq hlineEq hcurveEq
    · exact Or.inl haccept
  have hmono := Probability.eventProb_mono (fun R hR => hcover R hR)
  have hor0 := Probability.eventProb_or_le
    (fun R : AlmssRegularVerifierRandomness K p h m scalar => ¬ V.accepts L R X)
    (fun R => InputBad R ∨ PointBad R ∨ LineBad R ∨ CurveBad R)
  have hor1 := Probability.eventProb_or_le InputBad
    (fun R => PointBad R ∨ LineBad R ∨ CurveBad R)
  have hor2 := Probability.eventProb_or_le PointBad (fun R => LineBad R ∨ CurveBad R)
  have hor3 := Probability.eventProb_or_le LineBad CurveBad
  have hunion : Probability.eventProb LocalBad ≤
      V.rejProb L X + Probability.eventProb InputBad + Probability.eventProb PointBad +
        Probability.eventProb LineBad + Probability.eventProb CurveBad := by
    calc
      Probability.eventProb LocalBad ≤ Probability.eventProb (fun R =>
          (¬ V.accepts L R X) ∨ InputBad R ∨ PointBad R ∨ LineBad R ∨ CurveBad R) := hmono
      _ ≤ Probability.eventProb (fun R => ¬ V.accepts L R X) +
          Probability.eventProb (fun R => InputBad R ∨ PointBad R ∨ LineBad R ∨ CurveBad R) := hor0
      _ ≤ Probability.eventProb (fun R => ¬ V.accepts L R X) +
          (Probability.eventProb InputBad +
            Probability.eventProb (fun R => PointBad R ∨ LineBad R ∨ CurveBad R)) := by linarith
      _ ≤ Probability.eventProb (fun R => ¬ V.accepts L R X) +
          (Probability.eventProb InputBad + Probability.eventProb PointBad +
            Probability.eventProb (fun R => LineBad R ∨ CurveBad R)) := by linarith
      _ ≤ Probability.eventProb (fun R => ¬ V.accepts L R X) +
          Probability.eventProb InputBad + Probability.eventProb PointBad +
            Probability.eventProb LineBad + Probability.eventProb CurveBad := by linarith
      _ = V.rejProb L X + Probability.eventProb InputBad + Probability.eventProb PointBad +
          Probability.eventProb LineBad + Probability.eventProb CurveBad := by rfl
  have hInput : Probability.eventProb InputBad ≤ V.rejProb L X + Probability.eventProb CurveBad := by
    simpa [InputBad, CurveBad, Q, curveOf, Xold, V] using
      (almssRegularSupportedVerifierData_conditionSeven_inputPolynomial_eventProb_le
        enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst hnodesFirst
        nodesRestrict hnodesRestrict scalar hcard hfresh L X P hP)
  have hPoint : Probability.eventProb PointBad =
      PCP.ALMSS.dist f (fun z => MvPolynomial.eval z P) := by
    simpa [PointBad, pointOf, PCP.ALMSS.dist] using
      (almssRegularVerifier_point_eventProb_eq levelTag blockTag enum nodesTwo nodesFirst
        hnodesFirst nodesRestrict scalar hcard hfresh
        (fun z => f z ≠ MvPolynomial.eval z P))
  obtain ⟨hD, hLine, hCurve⟩ :=
    almssRegularSupportedVerifierData_point_line_curve_mismatch_le_rejection
      enum levelTag blockTag Eorig Eaux hzero hone hq b hh hm hp nodesTwo nodesFirst
      hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh hfield L X P hP hrej hdist
  have hr : 0 ≤ V.rejProb L X := Probability.eventProb_nonneg _
  have hfinal : Probability.eventProb LocalBad ≤ 49 * V.rejProb L X := by
    have hD' : PCP.ALMSS.dist f (fun z => MvPolynomial.eval z P) ≤ 3 * V.rejProb L X := by
      simpa [f, Xold, V] using hD
    have hLine' : Probability.eventProb LineBad ≤ 8 * V.rejProb L X := by
      simpa [LineBad, B, lineOf, curveOf, Xold, V] using hLine
    have hCurve' : Probability.eventProb CurveBad ≤ 18 * V.rejProb L X := by
      simpa [CurveBad, Q, curveOf, Xold, V] using hCurve
    rw [hPoint] at hunion
    nlinarith [hunion, hInput, hD', hLine', hCurve']
  simpa [LocalBad, O, V] using hfinal

end

end
end PCP.GoldreichSudan
