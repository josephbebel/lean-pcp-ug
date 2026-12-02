import PCP.GoldreichSudan.Lemma56.SameWitness.LocalTuple
import PCP.GoldreichSudan.Lemma56.SameWitness.CanonicalTuple

/-!
# Lemma 5.6: the queried binary blocks of a low-rejection proof

For the regular verifier of Lemma 5.6 of Goldreich–Sudan (built on the
Arora–Lund–Motwani–Sudan–Szegedy (ALMSS) verifier), let `X` be rejected with probability at most
`10⁻⁶` and let `P` be the decoded polynomial, equal to the honest merged polynomial of a message
`x`. This file proves that the tuple of binary blocks the verifier queries in `X` differs from the
corresponding blocks of the canonical proof of `x` with probability at most `49` times the
rejection probability (`almssRegularSupportedVerifierData_localBinaryTuple_eventProb_le`). Since
each category of positions (input tables, points, lines, curves) is queried uniformly, this also
bounds the relative distance `epsilon` of `X` from the canonical proof of `x`
(`almssRegularSupportedVerifierData_epsilon_le_rejection`); these are the estimates augmented
soundness needs.
-/

universe u v

namespace PCP.GoldreichSudan
section

open DHK

noncomputable section

/-- If each side of a finite disjoint union has average at most `c`, then the complete union has
average at most `c`. -/
theorem avg_sum_le_of_avg_le
    {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (f : A ⊕ B → ℝ) {c : ℝ}
    (hA : Probability.avg (fun a => f (Sum.inl a)) ≤ c)
    (hB : Probability.avg (fun b => f (Sum.inr b)) ≤ c) :
    Probability.avg f ≤ c := by
  have hcardA : (0 : ℝ) < Fintype.card A := by positivity
  have hcardB : (0 : ℝ) < Fintype.card B := by positivity
  unfold Probability.avg at hA hB ⊢
  rw [div_le_iff₀ hcardA] at hA
  rw [div_le_iff₀ hcardB] at hB
  rw [Fintype.sum_sum_type, Fintype.card_sum, Nat.cast_add,
    div_le_iff₀ (add_pos hcardA hcardB)]
  nlinarith

/-- The binary view of the canonical proof of `x` on random string `R` is the tuple of honest
field answers at the queried addresses, expanded in the basis `b`. -/
theorem almssRegularSupportedVerifierData_view_canonical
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
    (x : Fin p → Sym (ZMod 2) ell)
    (R : AlmssRegularVerifierRandomness K p h m scalar) :
    let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b
      hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    let A := almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
      hnodesFirst nodesRestrict scalar R
    let O := almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L
      (flatten x) (almssWidthThreeAuxPositive L (flatten x)) levelTag
    V.view L (V.canonical L x) R =
      almssResponseBits b (almssSupportedQueryAnswers hh A O) := by
  unfold LinearInnerVerifierData.view LinearInnerVerifierData.canonical
  dsimp [almssRegularSupportedVerifierData]
  funext z
  let slot := finProdFinEquiv.symm z
  have hz : z = finProdFinEquiv slot := (finProdFinEquiv.apply_symm_apply z).symm
  rw [hz]
  rcases hslot : finSumFinEquiv.symm slot.1 with i | j
  · simp [almssSupportedFiniteQuery, almssSupportedQueryAnswers, almssResponseBits, hslot,
      almssInputEncoding, almssInputAnswerBits, almssInputAnswer,
      almssHonestOracles, almssPadScalar]
    have hflat : (fun j => flatten x (finProdFinEquiv (i, j))) = x i := by
      funext j
      simp [flatten]
    rw [hflat]
  · fin_cases j <;>
      simp [almssSupportedFiniteQuery, almssSupportedQueryAnswers, almssResponseBits, hslot,
        almssSupportedProofTable, almssSupportedProofAnswerBits, almssSupportedProofAnswer,
        almssSupportedThreeProofQueries, almssHonestOracles, almssPadScalar]

/-- If the decoded field answers of `X` on random string `R` equal the honest answers for `x`,
then `X` agrees with the canonical proof of `x` at every queried block. -/
theorem almssRegularSupportedVerifierData_query_eq_canonical_of_decode_eq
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
    (x : Fin p → Sym (ZMod 2) ell)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k))
    (R : AlmssRegularVerifierRandomness K p h m scalar)
    (hdecode :
      let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b
        hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
      let A := almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
        hnodesFirst nodesRestrict scalar R
      let O := almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L
        (flatten x) (almssWidthThreeAuxPositive L (flatten x)) levelTag
      almssResponseDecode b (V.view L X R) = almssSupportedQueryAnswers hh A O) :
    let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b
      hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    ∀ s : Fin (p + 3), X (V.query L R s) = (V.canonical L x) (V.query L R s) := by
  classical
  dsimp only
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b
    hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let A := almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
    hnodesFirst nodesRestrict scalar R
  let O := almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L
    (flatten x) (almssWidthThreeAuxPositive L (flatten x)) levelTag
  have hviewCanonical : V.view L (V.canonical L x) R =
      almssResponseBits b (almssSupportedQueryAnswers hh A O) := by
    simpa [V, A, O] using
      (almssRegularSupportedVerifierData_view_canonical enum levelTag blockTag Eorig Eaux
        hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar
        hcard hfresh L x R)
  have hviewX : V.view L X R =
      almssResponseBits b (almssSupportedQueryAnswers hh A O) := by
    calc
      V.view L X R = almssResponseBits b (almssResponseDecode b (V.view L X R)) := by
        exact (almssResponseBits_decode b (V.view L X R)).symm
      _ = almssResponseBits b (almssSupportedQueryAnswers hh A O) := by
        exact congrArg (almssResponseBits b) hdecode
  have hviews : V.view L X R = V.view L (V.canonical L x) R :=
    hviewX.trans hviewCanonical.symm
  intro s
  funext z
  have hz := congrFun hviews (finProdFinEquiv (s, z))
  simpa [LinearInnerVerifierData.view] using hz

set_option maxHeartbeats 3000000 in
/-- If the regular ALMSS verifier rejects `X` with probability at most `10⁻⁶` and the decoded
polynomial `P` (of total degree `< d`, within relative distance `1/50000` of the decoded point
oracle) is the honest merged polynomial of `x`, then the queried blocks of `X` differ from those of
the canonical proof of `x` with probability at most `49 · rejProb`. -/
theorem almssRegularSupportedVerifierData_localBinaryTuple_eventProb_le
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
    (x : Fin p → Sym (ZMod 2) ell)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree < dParam h m)
    (hPmerged : P = almssHonestMergedPolynomial H enum blockTag Eorig Eaux hzero hone hq L
      (flatten x) (almssWidthThreeAuxPositive L (flatten x)) levelTag)
    (hrej :
      (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).rejProb
          L X ≤ 1 / 1000000)
    (hdist :
      PCP.ALMSS.dist (almssDecodedPointOracle hh b
        (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar X))
        (fun z => MvPolynomial.eval z P) ≤ 1 / 50000) :
    let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b
      hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      (fun s : Fin (p + 3) => X (V.query L R s)) ≠
        fun s : Fin (p + 3) => (V.canonical L x) (V.query L R s)) ≤
      49 * V.rejProb L X := by
  classical
  dsimp only
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b
    hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let A := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
      hnodesFirst nodesRestrict scalar R
  let Opoly : AlmssOracles K p h m :=
    almssPolynomialOracles levelTag (fun i => (blockTag i : K)) P
  let Ohonest : AlmssOracles K p h m :=
    almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L
      (flatten x) (almssWidthThreeAuxPositive L (flatten x)) levelTag
  let BinaryBad := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    (fun s : Fin (p + 3) => X (V.query L R s)) ≠
      fun s : Fin (p + 3) => (V.canonical L x) (V.query L R s)
  let PolyBad := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    almssResponseDecode b (V.view L X R) ≠
      almssSupportedQueryAnswers hh (A R) Opoly
  have htuple : ∀ R, almssSupportedQueryAnswers hh (A R) Opoly =
      almssSupportedQueryAnswers hh (A R) Ohonest := by
    intro R
    simpa [A, Opoly, Ohonest] using
      (almssSupportedQueryAnswers_polynomial_eq_honest_of_merged enum levelTag blockTag Eorig
        Eaux hzero hone hq L (flatten x) (almssWidthThreeAuxPositive L (flatten x)) hh
        nodesTwo nodesFirst nodesRestrict scalar (A R) P hPmerged)
  have hmono : Probability.eventProb BinaryBad ≤ Probability.eventProb PolyBad := by
    apply Probability.eventProb_mono
    intro R hbinary hpoly
    have hdecode : almssResponseDecode b (V.view L X R) =
        almssSupportedQueryAnswers hh (A R) Ohonest := hpoly.trans (htuple R)
    have hquery :=
      almssRegularSupportedVerifierData_query_eq_canonical_of_decode_eq enum levelTag
        blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict
        hnodesRestrict scalar hcard hfresh L x X R (by simpa [V, A, Ohonest] using hdecode)
    apply hbinary
    funext s
    exact hquery s
  have hpoly :=
    almssRegularSupportedVerifierData_localPolynomialTuple_eventProb_le enum levelTag blockTag
      Eorig Eaux hzero hone hq b hh hm hp nodesTwo nodesFirst hnodesFirst nodesRestrict
      hnodesRestrict scalar hcard hfresh hfield L X P hP hrej hdist
  calc
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        (fun s : Fin (p + 3) => X (V.query L R s)) ≠
          fun s : Fin (p + 3) => (V.canonical L x) (V.query L R s)) ≤
        Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
          almssResponseDecode b (V.view L X R) ≠
            almssSupportedQueryAnswers hh (A R) Opoly) := by
      simpa [BinaryBad, PolyBad] using hmono
    _ ≤ 49 * V.rejProb L X := by
      simpa [V, A, Opoly] using hpoly

set_option maxHeartbeats 3000000 in
/-- Under the hypotheses of `almssRegularSupportedVerifierData_localBinaryTuple_eventProb_le`,
the relative distance of `X` from the canonical proof of `x` satisfies
`V.epsilon L X x ≤ 49 · rejProb`. Each category of positions is queried uniformly, so the average
disagreement over each category is bounded by the probability of a queried disagreement. -/
theorem almssRegularSupportedVerifierData_epsilon_le_rejection
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (hm : mPrime m ≤ h) (hp : p + 1 ≤ h)
    (nodesTwo : Fin 2 → K) (hnodesTwo : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode.{u} p h m) < Fintype.card K)
    (hfield : 100000 * (dParam h m + 1) ^ 3 ≤ Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (x : Fin p → Sym (ZMod 2) ell)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree < dParam h m)
    (hPmerged : P = almssHonestMergedPolynomial H enum blockTag Eorig Eaux hzero hone hq L
      (flatten x) (almssWidthThreeAuxPositive L (flatten x)) levelTag)
    (hrej :
      (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).rejProb
          L X ≤ 1 / 1000000)
    (hdist :
      PCP.ALMSS.dist (almssDecodedPointOracle hh b
        (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar X))
        (fun z => MvPolynomial.eval z P) ≤ 1 / 50000) :
    let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b
      hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    V.epsilon L X x ≤ 49 * V.rejProb L X := by
  classical
  dsimp only
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b
    hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let Y := V.canonical L x
  let A := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
      hnodesFirst nodesRestrict scalar R
  let BinaryBad := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    (fun s : Fin (p + 3) => X (V.query L R s)) ≠
      fun s : Fin (p + 3) => Y (V.query L R s)
  let d := fun q : OracleIdx p V.n V.N => if X q = Y q then (0 : ℝ) else 1
  let e := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    if BinaryBad R then (1 : ℝ) else 0
  have hquery : ∀ R s,
      d (almssSupportedFiniteQuery levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar
        (A R) s) ≤ e R := by
    intro R s
    change d (V.query L R s) ≤ e R
    by_cases hs : X (V.query L R s) = Y (V.query L R s)
    · by_cases hbad : BinaryBad R <;> simp [d, e, hs, hbad]
    · have hbad : BinaryBad R := by
        intro hsame
        exact hs (congrFun hsame s)
      simp [d, e, hs, hbad]
  obtain ⟨hInput, hPoint, hLine, hCurve⟩ :=
    almssRegular_categorywiseCorrection_avg_le levelTag blockTag enum nodesTwo hnodesTwo
      nodesFirst hnodesFirst nodesRestrict scalar hcard hfresh d e hquery
  have hbinary :=
    almssRegularSupportedVerifierData_localBinaryTuple_eventProb_le enum levelTag blockTag
      Eorig Eaux hzero hone hq b hh hm hp nodesTwo nodesFirst hnodesFirst nodesRestrict
      hnodesRestrict scalar hcard hfresh hfield L x X P hP hPmerged hrej hdist
  have he : Probability.avg e ≤ 49 * V.rejProb L X := by
    calc
      Probability.avg e = Probability.eventProb BinaryBad := by
        unfold Probability.eventProb
        apply congrArg Probability.avg
        funext R
        by_cases hbad : BinaryBad R <;> simp [e, hbad]
      _ ≤ 49 * V.rejProb L X := by
        simpa [BinaryBad, Y, V] using hbinary
  obtain ⟨R₀⟩ := almssRegularVerifierRandomness_nonempty nodesFirst hnodesFirst scalar hfresh
  let _ : Nonempty (AlmssRegularVerifierRandomness K p h m scalar) := ⟨R₀⟩
  let _ : Nonempty
      (AlmssVerifierCurveSupport levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar) :=
    ⟨(A R₀).2.2.2⟩
  let proofCost := fun q : AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst
      nodesRestrict scalar =>
    d (Sum.inr (almssSupportedProofAddressEquiv levelTag blockTag enum nodesTwo nodesFirst
      nodesRestrict scalar q))
  have hProofSemantic : Probability.avg proofCost ≤ 49 * V.rejProb L X := by
    apply avg_sum_le_of_avg_le
    · exact hPoint.trans he
    · apply avg_sum_le_of_avg_le
      · exact hLine.trans he
      · exact hCurve.trans he
  have hInputRel : ∀ i : Fin p,
      PCP.RobustLTC.relativeDistance
          (fun j : Fin (Fintype.card (Fin m → K)) => X (Sum.inl (i, j)))
          (fun j : Fin (Fintype.card (Fin m → K)) => Y (Sum.inl (i, j))) ≤
        49 * V.rejProb L X := by
    intro i
    rw [Prop52.relativeDistance_eq_avg_disagreement]
    calc
      Probability.avg (fun j : Fin (Fintype.card (Fin m → K)) =>
          if X (Sum.inl (i, j)) = Y (Sum.inl (i, j)) then 0 else 1) =
          Probability.avg (fun a : Fin m → K =>
            d (Sum.inl (i, almssInputAddressEquiv (K := K) m a))) := by
        have hdInput :
            (fun a : Fin m → K =>
              d (Sum.inl (i, almssInputAddressEquiv (K := K) m a))) =
            (fun a : Fin m → K =>
              if X (Sum.inl (i, almssInputAddressEquiv (K := K) m a)) =
                  Y (Sum.inl (i, almssInputAddressEquiv (K := K) m a))
                then (0 : ℝ) else 1) := by
          funext a
          rfl
        rw [hdInput]
        exact (Probability.avg_equiv (almssInputAddressEquiv (K := K) m)
          (fun j : Fin (Fintype.card (Fin m → K)) =>
            if X (Sum.inl (i, j)) = Y (Sum.inl (i, j)) then (0 : ℝ) else 1)).symm
      _ ≤ Probability.avg e := hInput i
      _ ≤ 49 * V.rejProb L X := he
  have hProofRel :
      PCP.RobustLTC.relativeDistance
          (fun j : Fin (Fintype.card (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo
            nodesFirst nodesRestrict scalar)) => X (Sum.inr j))
          (fun j : Fin (Fintype.card (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo
            nodesFirst nodesRestrict scalar)) => Y (Sum.inr j)) ≤
        49 * V.rejProb L X := by
    rw [Prop52.relativeDistance_eq_avg_disagreement]
    calc
      Probability.avg (fun j : Fin (Fintype.card (AlmssSupportedProofAddress levelTag blockTag enum
          nodesTwo nodesFirst nodesRestrict scalar)) =>
          if X (Sum.inr j) = Y (Sum.inr j) then 0 else 1) = Probability.avg proofCost := by
        have havg := Probability.avg_equiv
          (almssSupportedProofAddressEquiv levelTag blockTag enum nodesTwo nodesFirst
            nodesRestrict scalar)
          (fun j : Fin (Fintype.card (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo
            nodesFirst nodesRestrict scalar)) =>
            if X (Sum.inr j) = Y (Sum.inr j) then (0 : ℝ) else 1)
        have hdProof : proofCost = fun q =>
            if X (Sum.inr (almssSupportedProofAddressEquiv levelTag blockTag enum nodesTwo
                nodesFirst nodesRestrict scalar q)) =
                Y (Sum.inr (almssSupportedProofAddressEquiv levelTag blockTag enum nodesTwo
                  nodesFirst nodesRestrict scalar q))
              then (0 : ℝ) else 1 := by
          funext q
          rfl
        rw [hdProof]
        exact havg.symm
      _ ≤ 49 * V.rejProb L X := hProofSemantic
  unfold LinearInnerVerifierData.epsilon
  apply Finset.sup'_le
  intro i _
  induction i using Fin.lastCases with
  | last =>
      simp only [LinearInnerVerifierData.relDistAt, Fin.snoc_last]
      change @LE.le ℝ Real.instLE
        (PCP.RobustLTC.relativeDistance
          (fun j : Fin (Fintype.card (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo
            nodesFirst nodesRestrict scalar)) => X (Sum.inr j))
          (fun j : Fin (Fintype.card (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo
            nodesFirst nodesRestrict scalar)) => Y (Sum.inr j)))
        (49 * V.rejProb L X)
      exact hProofRel
  | cast i =>
      simp only [LinearInnerVerifierData.relDistAt, Fin.snoc_castSucc]
      change @LE.le ℝ Real.instLE
        (PCP.RobustLTC.relativeDistance
          (fun j : Fin (Fintype.card (Fin m → K)) => X (Sum.inl (i, j)))
          (fun j : Fin (Fintype.card (Fin m → K)) => Y (Sum.inl (i, j))))
        (49 * V.rejProb L X)
      exact hInputRel i

end

end
end PCP.GoldreichSudan
