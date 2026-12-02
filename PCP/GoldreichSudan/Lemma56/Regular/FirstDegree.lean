import PCP.GoldreichSudan.Lemma56.Regular.Arithmetic

/-!
# Lemma 5.6, condition (2): degree in the first coordinate

For the regular verifier of Lemma 5.6 of Goldreich–Sudan (built on the
Arora–Lund–Motwani–Sudan–Szegedy (ALMSS) verifier), this file proves the estimate behind
condition (2): if a polynomial `P` of total degree at most `d` has degree `D > m' + 1` in its first
coordinate, the degree test of condition (2) fails with probability at least `1/4` (when
`|K| ≥ 10⁵ (d + 1)³`), and this probability is bounded by the rejection probability plus
correction terms. Hence a polynomial close to the point oracle of a low-rejection proof has degree
at most `m' + 1` in the first coordinate
(`almssRegularSupportedVerifierData_firstVarDegree_of_lowRejection`).
-/

universe u v

namespace PCP.GoldreichSudan
section

noncomputable section

set_option maxHeartbeats 800000 in
/-- The robust inequality for condition (2) of Lemma 5.6. If `P` has total degree at most `d`,
degree `D > m' + 1` in the first coordinate, and `d < |K|`, then
`(1 - (d - D)/|K|) · (|K| - D)/(|K| - (m' + 2))` is at most
`3 · rejProb + dist(decoded point oracle, P) + d/(|K| - 1) + ℓ''/|fresh curve parameters|`.
Both sides bound the probability that the weighted univariate degree test along the first
coordinate, through the common point of a batch, is nonzero. -/
theorem almssRegularSupportedVerifierData_conditionTwo_violation_le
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
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)) →
      Sym (ZMod 2) (ellPP h m * k))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree ≤ dParam h m)
    (hdegree : mPrime m + 1 < P.degreeOf 0)
    (hfield : dParam h m < Fintype.card K) :
    (1 - ((dParam h m - P.degreeOf 0 : ℕ) : ℝ) / (Fintype.card K : ℝ)) *
        (((Fintype.card K - P.degreeOf 0 : ℕ) : ℝ) /
          ((Fintype.card K - (mPrime m + 2) : ℕ) : ℝ)) ≤
      3 * (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).rejProb
          L X +
        PCP.ALMSS.dist (almssDecodedPointOracle hh b
          (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
          (fun x => MvPolynomial.eval x P) +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
        (ellPP h m : ℕ) /
          (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ) := by
  have hlower := almssRegularConditionTwo_violation_eventProb_ge
    nodesFirst hnodesFirst scalar hfresh P hP hdegree hfield
  have hupper := almssRegularSupportedVerifierData_conditionTwo_eventProb_le_aggregate
    enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst
    hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh L X P hP
  have hvalue : ∀ R : AlmssRegularVerifierRandomness K p h m scalar,
      PCP.ABSSW.weightedUnivariateTestValue
          (almssConditionTwoAffineEmbedding R.batch.1 nodesFirst hnodesFirst)
          (fun x => MvPolynomial.eval (Fin.cons x R.batch.1.common) P) =
        ∑ j : Fin (mPrime m + 3),
          PCP.ABSSW.weightedBarycentricCoefficient
              (almssConditionTwoAffineEmbedding R.batch.1 nodesFirst hnodesFirst) j *
            MvPolynomial.eval
              (Fin.cons
                ((almssConditionTwoAffineEmbedding R.batch.1 nodesFirst hnodesFirst) j)
                R.batch.1.common) P := by
    intro R
    let alpha := almssConditionTwoAffineEmbedding R.batch.1 nodesFirst hnodesFirst
    let f : (Fin 1 → K) → K := fun z =>
      MvPolynomial.eval (Fin.cons (z 0) R.batch.1.common) P
    have hsum := PCP.ABSSW.weightedLowDegreeTestValue_eq_barycentricSum
      alpha f (0 : Fin 1 → K) (1 : Fin 1 → K)
    simpa [PCP.ABSSW.weightedUnivariateTestValue,
      PCP.ABSSW.weightedLowDegreeTestValue, alpha, f] using hsum
  have hevent :
      Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        PCP.ABSSW.weightedUnivariateTestValue
          (almssConditionTwoAffineEmbedding R.batch.1 nodesFirst hnodesFirst)
          (fun x => MvPolynomial.eval (Fin.cons x R.batch.1.common) P) ≠ 0) =
      Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        (∑ j : Fin (mPrime m + 3),
          PCP.ABSSW.weightedBarycentricCoefficient
            (almssConditionTwoAffineEmbedding R.batch.1 nodesFirst hnodesFirst) j *
            MvPolynomial.eval
              (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                (fun j => (blockTag j : K)) (fun j => (enum j : K))
                nodesTwo nodesFirst nodesRestrict R.batch.1
                (Sum.inl j : AlmssBatchNode.{u} p h m)) P) ≠ 0) := by
    apply Probability.eventProb_equiv (Equiv.refl _)
    intro R
    rw [hvalue R]
    rfl
  calc
    (1 - ((dParam h m - P.degreeOf 0 : ℕ) : ℝ) / (Fintype.card K : ℝ)) *
        (((Fintype.card K - P.degreeOf 0 : ℕ) : ℝ) /
          ((Fintype.card K - (mPrime m + 2) : ℕ) : ℝ)) ≤
      Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        PCP.ABSSW.weightedUnivariateTestValue
          (almssConditionTwoAffineEmbedding R.batch.1 nodesFirst hnodesFirst)
          (fun x => MvPolynomial.eval (Fin.cons x R.batch.1.common) P) ≠ 0) := hlower
    _ = Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        (∑ j : Fin (mPrime m + 3),
          PCP.ABSSW.weightedBarycentricCoefficient
            (almssConditionTwoAffineEmbedding R.batch.1 nodesFirst hnodesFirst) j *
            MvPolynomial.eval
              (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                (fun j => (blockTag j : K)) (fun j => (enum j : K))
                nodesTwo nodesFirst nodesRestrict R.batch.1
                (Sum.inl j : AlmssBatchNode.{u} p h m)) P) ≠ 0) := hevent
    _ ≤ 3 * (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).rejProb
          L X +
        PCP.ALMSS.dist (almssDecodedPointOracle hh b
          (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
          (fun x => MvPolynomial.eval x P) +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
        (ellPP h m : ℕ) /
          (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ) := hupper

/-- If `P` has total degree at most `d` and degree greater than `m' + 1` in the first
coordinate, and `|K| ≥ 10⁵ (d + 1)³`, then `1/4` is at most
`3 · rejProb + dist(decoded point oracle, P) + d/(|K| - 1) + ℓ''/|fresh curve parameters|`.
Each of the two factors in `almssRegularSupportedVerifierData_conditionTwo_violation_le` is at
least `1/2`. -/
theorem almssRegularSupportedVerifierData_conditionTwo_one_quarter_le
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
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)) →
      Sym (ZMod 2) (ellPP h m * k))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree ≤ dParam h m)
    (hdegree : mPrime m + 1 < P.degreeOf 0)
    (hfield : 100000 * (dParam h m + 1) ^ 3 ≤ Fintype.card K) :
    (1 / 4 : ℝ) ≤
      3 * (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).rejProb
          L X +
        PCP.ALMSS.dist (almssDecodedPointOracle hh b
          (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
          (fun x => MvPolynomial.eval x P) +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
        (ellPP h m : ℕ) /
          (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ) := by
  let d := dParam h m
  let D := P.degreeOf 0
  let q := Fintype.card K
  let c := mPrime m + 2
  have hD : D ≤ d := by
    dsimp [D, d]
    exact (MvPolynomial.degreeOf_le_totalDegree P 0).trans hP
  have hcD : c ≤ D := by
    dsimp [c, D]
    omega
  have hfield' : 100000 * (d + 1) ^ 3 ≤ q := by
    simpa [d, q] using hfield
  have hdPow : d ≤ (d + 1) ^ 3 := by
    calc
      d ≤ d + 1 := by omega
      _ ≤ (d + 1) ^ 3 := Nat.le_pow (by norm_num)
  have h2powq : 2 * (d + 1) ^ 3 ≤ q := by
    have hmul := Nat.mul_le_mul_right ((d + 1) ^ 3)
      (by norm_num : 2 ≤ 100000)
    exact hmul.trans hfield'
  have h2d : 2 * d ≤ q :=
    (Nat.mul_le_mul_left 2 hdPow).trans h2powq
  have hdpos : 0 < d := by
    simpa [d] using dParam_pos (m := m) hh
  have hdq : d < q := by omega
  have hqposNat : 0 < q := lt_of_le_of_lt (Nat.zero_le d) hdq
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast hqposNat
  have hDq : D ≤ q := hD.trans (Nat.le_of_lt hdq)
  have hcq : c ≤ q := hcD.trans hDq
  have hDltq : D < q := lt_of_le_of_lt hD hdq
  have hcltq : c < q := lt_of_le_of_lt hcD hDltq
  have h2diff : 2 * (d - D) ≤ q :=
    (Nat.mul_le_mul_left 2 (Nat.sub_le d D)).trans h2d
  have h2diffReal : (2 : ℝ) * ((d - D : ℕ) : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast h2diff
  have hsurvival :
      (1 / 2 : ℝ) ≤ 1 - ((d - D : ℕ) : ℝ) / (q : ℝ) := by
    have hratio :
        ((d - D : ℕ) : ℝ) / (q : ℝ) ≤ (1 / 2 : ℝ) := by
      apply (div_le_iff₀ hqpos).2
      nlinarith
    linarith
  have h2D : 2 * D ≤ q :=
    (Nat.mul_le_mul_left 2 hD).trans h2d
  have h2DReal : (2 : ℝ) * (D : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast h2D
  have hden : (0 : ℝ) < ((q - c : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hcltq
  have hdisagreement :
      (1 / 2 : ℝ) ≤
        ((q - D : ℕ) : ℝ) / ((q - c : ℕ) : ℝ) := by
    apply (le_div_iff₀ hden).2
    rw [Nat.cast_sub hDq, Nat.cast_sub hcq]
    nlinarith
  have hsurvival_nonneg :
      (0 : ℝ) ≤ 1 - ((d - D : ℕ) : ℝ) / (q : ℝ) :=
    (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hsurvival
  have hendpoint :
      (1 / 4 : ℝ) ≤
        (1 - ((d - D : ℕ) : ℝ) / (q : ℝ)) *
          (((q - D : ℕ) : ℝ) / ((q - c : ℕ) : ℝ)) := by
    calc
      (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by norm_num
      _ ≤ (1 - ((d - D : ℕ) : ℝ) / (q : ℝ)) * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hsurvival (by norm_num)
      _ ≤ (1 - ((d - D : ℕ) : ℝ) / (q : ℝ)) *
          (((q - D : ℕ) : ℝ) / ((q - c : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hdisagreement hsurvival_nonneg
  have hrobust :=
    almssRegularSupportedVerifierData_conditionTwo_violation_le
      enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst
      hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh L X P hP hdegree hdq
  calc
    (1 / 4 : ℝ) ≤
        (1 - ((d - D : ℕ) : ℝ) / (q : ℝ)) *
          (((q - D : ℕ) : ℝ) / ((q - c : ℕ) : ℝ)) := hendpoint
    _ ≤ 3 * (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).rejProb
          L X +
        PCP.ALMSS.dist (almssDecodedPointOracle hh b
          (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
          (fun x => MvPolynomial.eval x P) +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
        (ellPP h m : ℕ) /
          (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ) := by
      simpa [d, D, q, c] using hrobust

/-- Condition (2) of Lemma 5.6: if the regular ALMSS verifier rejects `X` with probability at most
`10⁻⁶` and `P` has total degree at most `d` and is within relative distance `1/50000` of the
decoded point oracle (with `m' ≤ h`, `p + 1 ≤ h`, `|K| ≥ 10⁵ (d + 1)³`), then `P` has degree at most
`m' + 1` in the first coordinate, the bound required by the field `AlmssChecks.firstVarDegree`. -/
theorem almssRegularSupportedVerifierData_firstVarDegree_of_lowRejection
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
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)) →
      Sym (ZMod 2) (ellPP h m * k))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree ≤ dParam h m)
    (hfield : 100000 * (dParam h m + 1) ^ 3 ≤ Fintype.card K)
    (hrej :
      (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).rejProb
          L X ≤ 1 / 1000000)
    (hdistance :
      PCP.ALMSS.dist (almssDecodedPointOracle hh b
        (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
        (fun x => MvPolynomial.eval x P) ≤ 1 / 50000) :
    IsPolyWithBounds (fun x => MvPolynomial.eval x P) (dParam h m)
      (fun j => if j = 0 then mPrime m + 1 else dParam h m) := by
  have hfirst : P.degreeOf 0 ≤ mPrime m + 1 := by
    by_contra hnot
    have hdegree : mPrime m + 1 < P.degreeOf 0 := Nat.lt_of_not_ge hnot
    have hlower :=
      almssRegularSupportedVerifierData_conditionTwo_one_quarter_le
        enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst
        hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh L X P hP hdegree hfield
    have hupper :=
      almssRegularSupportedVerifierData_lowRejection_error_lt_one_eighth
        scalar hh hm hp hfield hrej hdistance
    linarith
  refine ⟨P, hP, ?_, ?_⟩
  · intro j
    by_cases hj : j = 0
    · subst j
      simpa using hfirst
    · simpa [hj] using (MvPolynomial.degreeOf_le_totalDegree P j).trans hP
  · intro z
    rfl

end

end
end PCP.GoldreichSudan
