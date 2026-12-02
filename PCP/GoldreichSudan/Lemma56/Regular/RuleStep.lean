import PCP.GoldreichSudan.Lemma56.Regular.RestrictDegree

universe u v

namespace PCP.GoldreichSudan
section

open DHK

noncomputable section

/-!
# Lemma 5.6, condition (3): the rule recurrence between levels

For the regular verifier of Lemma 5.6 of Goldreich–Sudan (built on the
Arora–Lund–Motwani–Sudan–Szegedy (ALMSS) verifier), this file proves condition (3): the polynomial
decoded from a low-rejection proof satisfies every rule `(𝓡ᵢ)` (`RuleStep`), i.e. for each
`i < m'` its slice at level tag `i + 2` is obtained from its slice at level tag `i + 1` by the
sum-check step `ruleStepPolynomial`. The difference between the two sides is a single polynomial,
`almssRuleStepDefectPolynomial`, of total degree at most `d + h - 1`; if it were nonzero,
Schwartz–Zippel at the uniformly distributed common point would contradict the low rejection
probability.
-/

/-- The substitution `x₀ ↦ tag`, `xⱼ₊₁ ↦ Xⱼ`, which fixes the first variable to `tag`. -/
def almssLevelPolynomialSubst {K : Type*} [Field K] {n : ℕ} (tag : K) :
    Fin (n + 1) → MvPolynomial (Fin n) K :=
  Fin.cases (MvPolynomial.C tag) fun j => MvPolynomial.X j

/-- The slice `u ↦ P(tag, u)` of an `(n + 1)`-variate polynomial at first coordinate `tag`, as an
`n`-variate polynomial. -/
def almssLevelPolynomial {K : Type*} [Field K] {n : ℕ} (tag : K)
    (P : MvPolynomial (Fin (n + 1)) K) : MvPolynomial (Fin n) K :=
  MvPolynomial.bind₁ (almssLevelPolynomialSubst tag) P

/-- Evaluation after level specialization is evaluation of the ambient polynomial at the fixed
head and the unchanged tail. -/
theorem almssLevelPolynomial_eval {K : Type*} [Field K] {n : ℕ} (tag : K)
    (P : MvPolynomial (Fin (n + 1)) K) (u : Fin n → K) :
    MvPolynomial.eval u (almssLevelPolynomial tag P) =
      MvPolynomial.eval (Fin.cons tag u) P := by
  change MvPolynomial.eval₂Hom (RingHom.id K) u
      (MvPolynomial.bind₁ (almssLevelPolynomialSubst tag) P) = _
  rw [MvPolynomial.eval₂Hom_bind₁]
  have hfun :
      (fun i => MvPolynomial.eval₂Hom (RingHom.id K) u
        (almssLevelPolynomialSubst tag i)) = Fin.cons tag u := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [almssLevelPolynomialSubst]
    · simp [almssLevelPolynomialSubst]
  rw [hfun]
  rfl

/-- Fixing one level tag does not increase total degree. -/
theorem almssLevelPolynomial_totalDegree_le {K : Type*} [Field K] {n : ℕ} (tag : K)
    (P : MvPolynomial (Fin (n + 1)) K) :
    (almssLevelPolynomial tag P).totalDegree ≤ P.totalDegree := by
  have hcoord : ∀ i : Fin (n + 1),
      (almssLevelPolynomialSubst (n := n) tag i).totalDegree ≤ 1 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [almssLevelPolynomialSubst]
    · simp [almssLevelPolynomialSubst]
  have hsub := PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
    (R := K) (σ := Fin (n + 1)) (τ := Fin n)
    (almssLevelPolynomialSubst tag) (D := 1) hcoord P
  rw [MvPolynomial.aeval_eq_bind₁] at hsub
  simpa [almssLevelPolynomial] using hsub

/-- The defect of rule `(𝓡ᵢ)` for `P`: the slice of `P` at the level-`(i + 2)` tag minus
`ruleStepPolynomial` applied to the slice at the level-`(i + 1)` tag. `RuleStep` for these two
slices says that it evaluates to zero at every point. -/
def almssRuleStepDefectPolynomial
    {K : Type*} [Field K] {h m : ℕ}
    (enum : Fin h → K) (levelTag : Fin (mPrime m + 2) → K)
    (P : MvPolynomial (Fin (mPrime m + 1)) K) (i : Fin (mPrime m)) :
    MvPolynomial (Fin (mPrime m)) K :=
  almssLevelPolynomial (levelTag (almssLevelIndex ((i : ℕ) + 2) (by omega))) P -
    ruleStepPolynomial enum i
      (almssLevelPolynomial (levelTag (almssLevelIndex ((i : ℕ) + 1) (by omega))) P)

/-- At the common point of a batch, the defect polynomial evaluates to the verifier's
`(h + 1)`-term condition-(3) sum `∑_q w_q · P(batch point q)`. -/
theorem almssRuleStepDefectPolynomial_eval_batch
    {K : Type*} [Field K] {h m : ℕ}
    (enum : Fin h → K) (levelTag : Fin (mPrime m + 2) → K)
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (i : Fin (mPrime m)) (r : AlmssBatchRandomness K m) :
    MvPolynomial.eval r.common
        (almssRuleStepDefectPolynomial enum levelTag P i) =
      ∑ q : Fin (h + 1), almssRuleStepWeights r.common i q *
        MvPolynomial.eval
          (almssRuleStepBatchPoint levelTag enum r (i, q)) P := by
  rw [Fin.sum_univ_succ]
  simp only [almssRuleStepDefectPolynomial, MvPolynomial.eval_sub,
    ruleStepPolynomial_eval, almssLevelPolynomial_eval,
    almssRuleStepWeights, almssRuleStepBatchPoint]
  simp
  ring

/-- If `P` has total degree at most `d`, the defect polynomial of rule `(𝓡ᵢ)` has total degree
at most `d + h - 1`. -/
theorem almssRuleStepDefectPolynomial_totalDegree_le
    {K : Type*} [Field K] {h m d : ℕ}
    (enum : Fin h → K) (levelTag : Fin (mPrime m + 2) → K)
    (P : MvPolynomial (Fin (mPrime m + 1)) K) (hP : P.totalDegree ≤ d)
    (i : Fin (mPrime m)) :
    (almssRuleStepDefectPolynomial enum levelTag P i).totalDegree ≤ (h - 1) + d := by
  let Psucc := almssLevelPolynomial
    (levelTag (almssLevelIndex ((i : ℕ) + 2) (by omega))) P
  let Ppred := almssLevelPolynomial
    (levelTag (almssLevelIndex ((i : ℕ) + 1) (by omega))) P
  have hsucc : Psucc.totalDegree ≤ d :=
    (almssLevelPolynomial_totalDegree_le _ P).trans hP
  have hpred : Ppred.totalDegree ≤ d :=
    (almssLevelPolynomial_totalDegree_le _ P).trans hP
  have hstep : (ruleStepPolynomial enum i Ppred).totalDegree ≤ (h - 1) + d :=
    (ruleStepPolynomial_totalDegree_le enum i Ppred).trans
      (Nat.add_le_add_left hpred (h - 1))
  have hsucc' : Psucc.totalDegree ≤ (h - 1) + d := by omega
  exact (MvPolynomial.totalDegree_sub Psucc (ruleStepPolynomial enum i Ppred)).trans
    (max_le hsucc' hstep)

set_option maxHeartbeats 1200000 in
/-- Condition (3) of Lemma 5.6: if the regular ALMSS verifier rejects `X` with probability at most
`10⁻⁶` and `P` has total degree at most `d` and is within relative distance `1/50000` of the
decoded point oracle (with `m' ≤ h`, `p + 1 ≤ h`, `|K| ≥ 10⁵ (d + 1)³`), then for every
`i < m'` the slices of `P` at the level tags `i + 1` and `i + 2` satisfy the rule `RuleStep`. -/
theorem almssRegularSupportedVerifierData_ruleStep_of_lowRejection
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
    (hP : P.totalDegree ≤ dParam h m)
    (hrej :
      (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).rejProb
          L X ≤ 1 / 1000000)
    (hdistance :
      PCP.ALMSS.dist (almssDecodedPointOracle hh b
        (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
        (fun x => MvPolynomial.eval x P) ≤ 1 / 50000) :
    ∀ i : Fin (mPrime m),
      RuleStep (fun j => (enum j : K)) i
        (fun u => MvPolynomial.eval
          (Fin.cons (levelTag (almssLevelIndex ((i : ℕ) + 1) (by omega))) u) P)
        (fun u => MvPolynomial.eval
          (Fin.cons (levelTag (almssLevelIndex ((i : ℕ) + 2) (by omega))) u) P) := by
  classical
  intro i
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let D := almssRuleStepDefectPolynomial (fun j => (enum j : K)) levelTag P i
  have hDdegree : D.totalDegree ≤ (h - 1) + dParam h m := by
    exact almssRuleStepDefectPolynomial_totalDegree_le
      (fun j => (enum j : K)) levelTag P hP i
  have hsmall :
      3 * V.rejProb L X +
          PCP.ALMSS.dist (almssDecodedPointOracle hh b
            (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
              scalar X))
            (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) / (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ) < 1 / 8 := by
    exact almssRegularSupportedVerifierData_lowRejection_error_lt_one_eighth
      scalar hh hm hp hfield (by simpa [V] using hrej) hdistance
  by_contra hstep
  have hDne : D ≠ 0 := by
    intro hDzero
    apply hstep
    intro u
    have hzeroEval : MvPolynomial.eval u D = 0 := by rw [hDzero]; simp
    change MvPolynomial.eval
        (Fin.cons (levelTag (almssLevelIndex ((i : ℕ) + 2) (by omega))) u) P = _
    have hdefect :
        MvPolynomial.eval u D =
          MvPolynomial.eval
              (Fin.cons (levelTag (almssLevelIndex ((i : ℕ) + 2) (by omega))) u) P -
            ∑ j : Fin h, (u i) ^ (j : ℕ) *
              MvPolynomial.eval
                (Fin.cons (levelTag (almssLevelIndex ((i : ℕ) + 1) (by omega)))
                  (Function.update u i (enum j : K))) P := by
      simp [D, almssRuleStepDefectPolynomial, ruleStepPolynomial_eval,
        almssLevelPolynomial_eval]
    rw [hdefect] at hzeroEval
    exact sub_eq_zero.mp hzeroEval
  have hzeroProb := PCP.mvPolynomial_zero_eventProb_le_totalDegree_div_card D hDne
  have hdegreeRatio :
      (D.totalDegree : ℝ) / (Fintype.card K : ℝ) ≤
        ((h - 1 + dParam h m : ℕ) : ℝ) / (Fintype.card K : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hDdegree) (by positivity)
  have hcomp := Probability.eventProb_not_eq_one_sub
    (fun u : Fin (mPrime m) → K => MvPolynomial.eval u D = 0)
  change Probability.eventProb (fun u : Fin (mPrime m) → K => MvPolynomial.eval u D ≠ 0) =
    1 - Probability.eventProb (fun u : Fin (mPrime m) → K => MvPolynomial.eval u D = 0) at hcomp
  have hlowerUniform :
      1 - ((h - 1 + dParam h m : ℕ) : ℝ) / (Fintype.card K : ℝ) ≤
        Probability.eventProb (fun u : Fin (mPrime m) → K => MvPolynomial.eval u D ≠ 0) := by
    rw [hcomp]
    linarith
  let E : (Fin (mPrime m) → K) → Prop := fun u => MvPolynomial.eval u D ≠ 0
  have hmarg := almssRegularVerifierRandomness_common_eventProb_eq
    nodesFirst hnodesFirst scalar hfresh E
  have hevent :
      (fun R : AlmssRegularVerifierRandomness K p h m scalar => E R.batch.1.common) =
        (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
          (∑ q : Fin (h + 1), almssRuleStepWeights R.batch.1.common i q *
            MvPolynomial.eval
              (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                (fun j => (blockTag j : K)) (fun j => (enum j : K))
                nodesTwo nodesFirst nodesRestrict R.batch.1
                  (almssRuleStepBatchNode.{u} i q)) P) ≠ 0) := by
    funext R
    apply propext
    simpa [E, D, almssBatchPoint, almssRuleStepBatchNode] using
      congrArg (fun z : K => z ≠ 0)
        (almssRuleStepDefectPolynomial_eval_batch
          (fun j => (enum j : K)) levelTag P i R.batch.1)
  have hlower :
      1 - ((h - 1 + dParam h m : ℕ) : ℝ) / (Fintype.card K : ℝ) ≤
        Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
          (∑ q : Fin (h + 1), almssRuleStepWeights R.batch.1.common i q *
            MvPolynomial.eval
              (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                (fun j => (blockTag j : K)) (fun j => (enum j : K))
                nodesTwo nodesFirst nodesRestrict R.batch.1
                  (almssRuleStepBatchNode.{u} i q)) P) ≠ 0) := by
    rw [← hevent, hmarg]
    exact hlowerUniform
  have hupper := almssRegularSupportedVerifierData_conditionThree_eventProb_le
    enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst hnodesFirst
    nodesRestrict hnodesRestrict scalar hcard hfresh L X i P hP
  have hd : h ≤ dParam h m := by
    unfold dParam mPrime
    nlinarith
  have hdeg : h - 1 + dParam h m ≤ 2 * dParam h m := by omega
  have hdcube : dParam h m ≤ (dParam h m + 1) ^ 3 := by
    calc
      dParam h m ≤ dParam h m + 1 := by omega
      _ ≤ (dParam h m + 1) ^ 3 := Nat.le_pow (by norm_num)
  have htwodeg : 2 * (h - 1 + dParam h m) ≤ Fintype.card K := by
    calc
      2 * (h - 1 + dParam h m) ≤ 4 * dParam h m := by omega
      _ ≤ 4 * (dParam h m + 1) ^ 3 := Nat.mul_le_mul_left 4 hdcube
      _ ≤ 100000 * (dParam h m + 1) ^ 3 := by
        exact Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ Fintype.card K := hfield
  have hqpos : (0 : ℝ) < Fintype.card K := by positivity
  have htwodegReal :
      (2 : ℝ) * (h - 1 + dParam h m : ℕ) ≤ Fintype.card K := by
    exact_mod_cast htwodeg
  have hratio :
      ((h - 1 + dParam h m : ℕ) : ℝ) / (Fintype.card K : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hqpos]
    linarith
  have hbase :
      (1 / 8 : ℝ) ≤
        1 - ((h - 1 + dParam h m : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
    linarith
  simpa [V] using (not_lt_of_ge (hbase.trans (hlower.trans hupper)) hsmall)

end

end
end PCP.GoldreichSudan
