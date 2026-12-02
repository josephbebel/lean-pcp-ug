import PCP.ABSSW.LDT.Weighted
import PCP.GoldreichSudan.Lemma56.Construction

open scoped BigOperators

universe u v

namespace PCP.GoldreichSudan

noncomputable section

variable {K : Type*} [Field K]

theorem test_barycentric_sum_pow {c : ℕ} (alpha : Fin (c + 2) ↪ K)
    (n : ℕ) (hn : n ≤ c) :
    ∑ i : Fin (c + 2), PCP.ABSSW.weightedBarycentricCoefficient alpha i *
      alpha i ^ n = 0 := by
  let P : Polynomial K := Polynomial.X ^ n
  have hdegree : P.degree < (Finset.univ : Finset (Fin (c + 2))).card := by
    rw [show P = Polynomial.X ^ n by rfl, Polynomial.degree_X_pow]
    simp only [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast (show n < c + 2 by omega)
  have hcoeff := Lagrange.coeff_eq_sum alpha.injective.injOn
    (P := P) hdegree
  have hcoeff_zero : P.coeff ((Finset.univ : Finset (Fin (c + 2))).card - 1) = 0 := by
    rw [show P = Polynomial.X ^ n by rfl]
    simp only [Finset.card_univ, Fintype.card_fin, Polynomial.coeff_X_pow]
    have hne : c + 1 ≠ n := by omega
    simp [hne]
  rw [hcoeff_zero] at hcoeff
  simpa [P, PCP.ABSSW.weightedBarycentricCoefficient, div_eq_mul_inv,
    Polynomial.eval_X_pow, mul_comm] using hcoeff.symm

theorem test_axis_barycentric {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial ι K) (i : ι) (d : ℕ)
    (hdeg : P.degreeOf i ≤ d) (alpha : Fin (d + 2) ↪ K) (x : ι → K) :
    ∑ a : Fin (d + 2), PCP.ABSSW.weightedBarycentricCoefficient alpha a *
      MvPolynomial.eval (Function.update x i (alpha a)) P = 0 := by
  simp_rw [MvPolynomial.eval_eq']
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro s hs
  have hsdeg : s i ≤ d :=
    (MvPolynomial.monomial_le_degreeOf i hs).trans hdeg
  let tail : K := ∏ j ∈ (Finset.univ : Finset ι).erase i, x j ^ s j
  have hprod (a : Fin (d + 2)) :
      (∏ j : ι, Function.update x i (alpha a) j ^ s j) =
        alpha a ^ s i * tail := by
    rw [← Finset.prod_erase_mul (Finset.univ : Finset ι)
      (fun j => (Function.update x i (alpha a) j) ^ s j) (Finset.mem_univ i)]
    have htail :
        (∏ j ∈ (Finset.univ : Finset ι).erase i,
          (Function.update x i (alpha a) j) ^ s j) =
          ∏ j ∈ (Finset.univ : Finset ι).erase i, x j ^ s j := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [Function.update, (Finset.ne_of_mem_erase hj)]
    rw [htail]
    simp [Function.update, tail]
    ring
  have hfactor :
      (∑ a : Fin (d + 2), PCP.ABSSW.weightedBarycentricCoefficient alpha a *
        ((P).coeff (s) * ∏ j : ι,
          Function.update x i (alpha a) j ^ s j)) =
        (P).coeff (s) *
          ∑ a : Fin (d + 2), PCP.ABSSW.weightedBarycentricCoefficient alpha a *
            ∏ j : ι, Function.update x i (alpha a) j ^ s j := by
    calc
      (∑ a : Fin (d + 2), PCP.ABSSW.weightedBarycentricCoefficient alpha a *
          ((P).coeff (s) * ∏ j : ι,
            Function.update x i (alpha a) j ^ s j)) =
          ∑ a : Fin (d + 2), (P).coeff (s) *
            (PCP.ABSSW.weightedBarycentricCoefficient alpha a *
              ∏ j : ι, Function.update x i (alpha a) j ^ s j) := by
        apply Finset.sum_congr rfl
        intro a ha
        ring
      _ = (P).coeff (s) *
          ∑ a : Fin (d + 2), PCP.ABSSW.weightedBarycentricCoefficient alpha a *
            ∏ j : ι, Function.update x i (alpha a) j ^ s j := by
        rw [Finset.mul_sum]
  rw [hfactor]
  rw [show (∑ a : Fin (d + 2), PCP.ABSSW.weightedBarycentricCoefficient alpha a *
      ∏ j : ι, Function.update x i (alpha a) j ^ s j) =
        (∑ a : Fin (d + 2), PCP.ABSSW.weightedBarycentricCoefficient alpha a *
          alpha a ^ s i) * tail by
    calc
      (∑ a : Fin (d + 2), PCP.ABSSW.weightedBarycentricCoefficient alpha a *
          ∏ j : ι, Function.update x i (alpha a) j ^ s j) =
          ∑ a : Fin (d + 2),
            (PCP.ABSSW.weightedBarycentricCoefficient alpha a * alpha a ^ s i) * tail := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [hprod]
        ring
      _ = (∑ a : Fin (d + 2), PCP.ABSSW.weightedBarycentricCoefficient alpha a *
          alpha a ^ s i) * tail := by
        rw [Finset.sum_mul]]
  rw [test_barycentric_sum_pow alpha (s i) hsdeg]
  simp

theorem test_condition_two_field {n d : ℕ} (F : (Fin (n + 1) → K) → K)
    (dtot : ℕ) (dind : Fin (n + 1) → ℕ)
    (hF : IsPolyWithBounds F dtot dind) (hd : dind 0 ≤ d)
    (tail : Fin n → K) (nodes : Fin (d + 2) → K)
    (hnodes : Function.Injective nodes) :
    ∑ j : Fin (d + 2), PCP.ABSSW.weightedBarycentricCoefficient
        (⟨nodes, hnodes⟩ : Fin (d + 2) ↪ K) j *
      F (Fin.cons (nodes j) tail) = 0 := by
  have haxis := isPolyWithBounds_axis_barycentric_sum_eq_zero F dtot dind hF
    (0 : Fin (n + 1)) d hd (⟨nodes, hnodes⟩ : Fin (d + 2) ↪ K)
    (Fin.cons (0 : K) tail)
  have hpoint : ∀ j : Fin (d + 2),
      Function.update (Fin.cons (0 : K) tail) (0 : Fin (n + 1)) (nodes j) =
        (Fin.cons (nodes j) tail : Fin (n + 1) → K) := by
    intro j
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [Function.update]
  rw [show (∑ j : Fin (d + 2), PCP.ABSSW.weightedBarycentricCoefficient
      (⟨nodes, hnodes⟩ : Fin (d + 2) ↪ K) j *
        F (Fin.cons (nodes j) tail)) =
      ∑ j : Fin (d + 2), PCP.ABSSW.weightedBarycentricCoefficient
        (⟨nodes, hnodes⟩ : Fin (d + 2) ↪ K) j *
          F (Function.update (Fin.cons (0 : K) tail) (0 : Fin (n + 1)) (nodes j)) by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hpoint]]
  exact haxis

def test_curve_combination_row {n h m : ℕ} (weights parameters : Fin n → K) :
    Fin 3 → Fin (ellPP h m) → K :=
  fun block r => if block = 2 then
    ∑ i : Fin n, weights i * parameters i ^ (r : ℕ) else 0

theorem test_curve_combination_field {p n h m : ℕ} (hh : 0 < h)
    (weights parameters : Fin n → K) (A : AlmssQueryAddresses K p h m)
    (O : AlmssOracles K p h m)
    (hcurve : ∀ t : K, ∑ r : Fin (ellPP h m), O.gcurves A.2.2.2 r * t ^ (r : ℕ) =
      O.g (curveEval A.2.2.2 t)) :
    ∑ a : Fin (p + 3), ∑ r : Fin (ellPP h m),
        almssProofRow (test_curve_combination_row weights parameters) a r *
          almssQueryAnswers hh A O a r =
      ∑ i : Fin n, weights i * O.g (curveEval A.2.2.2 (parameters i)) := by
  rw [almssProofRow_sum]
  simp [test_curve_combination_row, almssQueryAnswers, almssThreeProofQueries,
    almssProofAnswer, Fin.sum_univ_succ]
  have hswap :
      (∑ r : Fin (ellPP h m),
        (∑ i : Fin n, weights i * parameters i ^ (r : ℕ)) * O.gcurves A.2.2.2 r) =
        ∑ i : Fin n, weights i *
          (∑ r : Fin (ellPP h m), O.gcurves A.2.2.2 r * parameters i ^ (r : ℕ)) := by
    calc
      (∑ r : Fin (ellPP h m),
          (∑ i : Fin n, weights i * parameters i ^ (r : ℕ)) * O.gcurves A.2.2.2 r) =
          ∑ r : Fin (ellPP h m), ∑ i : Fin n,
            (weights i * parameters i ^ (r : ℕ)) * O.gcurves A.2.2.2 r := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.sum_mul]
      _ = ∑ i : Fin n, ∑ r : Fin (ellPP h m),
          (weights i * parameters i ^ (r : ℕ)) * O.gcurves A.2.2.2 r := by
        rw [Finset.sum_comm]
      _ = ∑ i : Fin n, weights i *
          (∑ r : Fin (ellPP h m), O.gcurves A.2.2.2 r * parameters i ^ (r : ℕ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r hr
        ring
  rw [hswap]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hcurve]

theorem test_condition_two_curve {p h m : ℕ} (hh : 0 < h)
    (O : AlmssOracles K p h m)
    (hF : IsPolyWithBounds O.g (dParam h m)
      (fun i => if i = 0 then mPrime m + 1 else dParam h m))
    (alpha : Fin (mPrime m + 3) ↪ K) (tail : Fin (mPrime m) → K)
    (A : AlmssQueryAddresses K p h m)
    (parameters : Fin (mPrime m + 3) → K)
    (hpoint : ∀ j : Fin (mPrime m + 3),
      curveEval A.2.2.2 (parameters j) = Fin.cons (alpha j) tail) :
    ∑ j : Fin (mPrime m + 3), PCP.ABSSW.weightedBarycentricCoefficient alpha j *
        O.g (curveEval A.2.2.2 (parameters j)) = 0 := by
  have haxis := test_condition_two_field O.g (dParam h m)
    (fun i => if i = 0 then mPrime m + 1 else dParam h m) hF
    (by simp)
    tail (fun j => alpha j) alpha.injective
  rw [show (∑ j : Fin (mPrime m + 3), PCP.ABSSW.weightedBarycentricCoefficient alpha j *
      O.g (curveEval A.2.2.2 (parameters j))) =
      ∑ j : Fin (mPrime m + 3), PCP.ABSSW.weightedBarycentricCoefficient alpha j *
        O.g (Fin.cons (alpha j) tail) by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hpoint]]
  exact haxis

theorem test_condition_two_binary {p h m k : ℕ} [Algebra (ZMod 2) K] (hh : 0 < h)
    (b : Module.Basis (Fin k) (ZMod 2) K)
    (A : AlmssQueryAddresses K p h m) (O : AlmssOracles K p h m)
    (alpha : Fin (mPrime m + 3) ↪ K)
    (parameters : Fin (mPrime m + 3) → K)
    (hcurve : ∀ t : K, ∑ r : Fin (ellPP h m), O.gcurves A.2.2.2 r * t ^ (r : ℕ) =
      O.g (curveEval A.2.2.2 t))
    (hzero : ∑ i : Fin (mPrime m + 3),
      PCP.ABSSW.weightedBarycentricCoefficient alpha i *
        O.g (curveEval A.2.2.2 (parameters i)) = 0)
    (j : Fin k) :
    bits b (∑ a : Fin (p + 3), ∑ r : Fin (ellPP h m),
      almssProofRow
          (almssCurveCombinationProofRow
            (fun i => PCP.ABSSW.weightedBarycentricCoefficient alpha i) parameters) a r *
        almssQueryAnswers hh A O a r) j = 0 := by
  have hresponse := almssCurveCombinationProofRow_sum hh
    (fun i => PCP.ABSSW.weightedBarycentricCoefficient alpha i) parameters A O hcurve
  calc
    bits b (∑ a : Fin (p + 3), ∑ r : Fin (ellPP h m),
        almssProofRow
            (almssCurveCombinationProofRow
              (fun i => PCP.ABSSW.weightedBarycentricCoefficient alpha i) parameters) a r *
          almssQueryAnswers hh A O a r) j =
        bits b (∑ i : Fin (mPrime m + 3),
          PCP.ABSSW.weightedBarycentricCoefficient alpha i *
            O.g (curveEval A.2.2.2 (parameters i))) j := by
      rw [hresponse]
    _ = 0 := by rw [hzero]; simp [bits]

def test_rule_step_weights {K : Type*} [Field K] {h m : ℕ}
    (u : Fin (mPrime m) → K) (i : Fin (mPrime m)) : Fin (h + 1) → K :=
  fun q => if hq : q = 0 then 1 else -(u i) ^ ((q.pred hq : Fin h) : ℕ)

theorem test_rule_step_field {h m : ℕ} (u : Fin (mPrime m) → K)
    (i : Fin (mPrime m)) (ζ : Fin h → K)
    (gi gsucc : (Fin (mPrime m) → K) → K)
    (hstep : gsucc u = ∑ j : Fin h, (u i) ^ (j : ℕ) * gi (Function.update u i (ζ j))) :
    ∑ q : Fin (h + 1), test_rule_step_weights u i q *
      (if hq : q = 0 then gsucc u else gi (Function.update u i (ζ (q.pred hq)))) = 0 := by
  rw [Fin.sum_univ_succ]
  simp [test_rule_step_weights]
  rw [hstep]
  rw [add_neg_cancel]

def test_rule_step_batch_node {p h m : ℕ} (i : Fin (mPrime m)) (q : Fin (h + 1)) :
    AlmssBatchNode p h m :=
  .inr (.inr (.inl (i, q)))

theorem test_rule_step_point_value {p h m : ℕ} (levelTag : Fin (mPrime m + 2) ↪ K)
    (enum : Fin h → K) (r : AlmssBatchRandomness K m)
    (O : AlmssOracles K p h m) (i : Fin (mPrime m)) (q : Fin (h + 1)) :
    O.g (almssRuleStepBatchPoint levelTag enum r (i, q)) =
      (if hq : q = 0 then
        O.level levelTag ⟨(i : ℕ) + 2, by omega⟩ r.common
      else
        O.level levelTag ⟨(i : ℕ) + 1, by omega⟩
          (Function.update r.common i (enum (q.pred hq)))) := by
  have hi2 : almssLevelIndex ((i : ℕ) + 2) (by omega) =
      (⟨(i : ℕ) + 2, by omega⟩ : Fin (mPrime m + 2)) := by
    apply Fin.ext
    rfl
  have hi1 : almssLevelIndex ((i : ℕ) + 1) (by omega) =
      (⟨(i : ℕ) + 1, by omega⟩ : Fin (mPrime m + 2)) := by
    apply Fin.ext
    rfl
  refine Fin.cases ?_ (fun j => ?_) q
  · simp [almssRuleStepBatchPoint, AlmssOracles.level, hi2, hi1]
  · simp [almssRuleStepBatchPoint, AlmssOracles.level, hi2, hi1]

theorem test_rule_step_curve_sum_honest {p ell h m : ℕ} [DecidableEq K]
    [Algebra (ZMod 2) K] {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O) (hh : 0 < h) (r : AlmssBatchRandomness K m)
    (A : AlmssQueryAddresses K p h m) (i : Fin (mPrime m))
    (parameters : Fin (h + 1) → K)
    (hpoint : ∀ q : Fin (h + 1),
      curveEval A.2.2.2 (parameters q) =
        almssRuleStepBatchPoint levelTag (fun j => (enum j : K)) r (i, q)) :
    ∑ q : Fin (h + 1), almssRuleStepWeights r.common i q *
      O.g (curveEval A.2.2.2 (parameters q)) = 0 := by
  obtain ⟨S, hSζ, _hSLhat, _hSf, hSg⟩ := C.rules
  have hstep := S.rule_step i r.common
  rw [hSζ, hSg ((i : ℕ) + 2) (by omega), hSg ((i : ℕ) + 1) (by omega)] at hstep
  have hcancel := almssRuleStepWeights_sum_eq_zero
    (u := r.common) (i := i) (ζ := fun j => (enum j : K))
    (gi := O.level levelTag ⟨(i : ℕ) + 1, by omega⟩)
    (gsucc := O.level levelTag ⟨(i : ℕ) + 2, by omega⟩) hstep
  calc
    (∑ q : Fin (h + 1), almssRuleStepWeights r.common i q *
        O.g (curveEval A.2.2.2 (parameters q))) =
        ∑ q : Fin (h + 1), almssRuleStepWeights r.common i q *
          O.g (almssRuleStepBatchPoint levelTag (fun j => (enum j : K)) r (i, q)) := by
      apply Finset.sum_congr rfl
      intro q hq'
      rw [hpoint q]
    _ = ∑ q : Fin (h + 1), almssRuleStepWeights r.common i q *
        (if hq' : q = 0 then
          O.level levelTag ⟨(i : ℕ) + 2, by omega⟩ r.common
        else
          O.level levelTag ⟨(i : ℕ) + 1, by omega⟩
            (Function.update r.common i (enum (q.pred hq')))) := by
      apply Finset.sum_congr rfl
      intro q hq'
      rw [test_rule_step_point_value]
    _ = 0 := hcancel

def test_condition_four_batch_node {p h m : ℕ} : AlmssBatchNode p h m :=
  .inr (.inr (.inr (.inl ⟨0⟩)))

theorem test_condition_four_point_value {p h m : ℕ}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) → K)
    (enum : Fin h → K) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (nodesRestrict : Fin (h + 1) → K)
    (r : AlmssBatchRandomness K m) (O : AlmssOracles K p h m) :
    O.g (almssBatchPoint levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r
      test_condition_four_batch_node) =
      O.level levelTag ⟨mPrime m + 1, by omega⟩ r.common := by
  have hi : almssLevelIndex (mPrime m + 1) (by omega) =
      (⟨mPrime m + 1, by omega⟩ : Fin (mPrime m + 2)) := by
    apply Fin.ext
    rfl
  simp [almssBatchPoint, test_condition_four_batch_node, AlmssOracles.level, hi]

def test_condition_four_proof_row {K : Type*} [Field K] {h m : ℕ} (parameter : K) :
    Fin 3 → Fin (ellPP h m) → K :=
  almssCurveCombinationProofRow (fun _ : Fin 1 => 1) (fun _ => parameter)

theorem test_condition_four_proof_row_honest {p ell h m k : ℕ} [DecidableEq K]
    [Algebra (ZMod 2) K] {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O) (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (r : AlmssBatchRandomness K m) (A : AlmssQueryAddresses K p h m)
    (parameter : K)
    (hpoint : curveEval A.2.2.2 parameter =
      almssBatchPoint levelTag (fun i => (blockTag i : K)) (fun i => (enum i : K))
        (fun _ => 0) (fun _ => 0) (fun _ => 0) r test_condition_four_batch_node)
    (j : Fin k) :
    bits b (∑ a : Fin (p + 3), ∑ s : Fin (ellPP h m),
      almssProofRow (test_condition_four_proof_row parameter) a s *
        almssQueryAnswers hh A O a s) j = 0 := by
  have hcurve : O.g (curveEval A.2.2.2 parameter) = 0 := by
    rw [hpoint]
    rw [test_condition_four_point_value]
    exact C.finalZero r.common
  have hresponse := almssCurveCombinationProofRow_sum hh
    (fun _ : Fin 1 => 1) (fun _ => parameter) A O
    (C.curves_restrict A.2.2.2)
  calc
    bits b (∑ a : Fin (p + 3), ∑ s : Fin (ellPP h m),
        almssProofRow (test_condition_four_proof_row parameter) a s *
          almssQueryAnswers hh A O a s) j =
        bits b (∑ q : Fin 1, (1 : K) * O.g (curveEval A.2.2.2 parameter)) j := by
      rw [show test_condition_four_proof_row parameter =
          almssCurveCombinationProofRow (fun _ : Fin 1 => 1) (fun _ => parameter) by rfl]
      rw [hresponse]
    _ = 0 := by simp [hcurve, bits]

theorem test_two_node_degree_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → K) → K) (dtot : ℕ) (dind : ι → ℕ)
    (hF : IsPolyWithBounds F dtot dind) (i : ι) (x : ι → K)
    (alpha : Fin 2 ↪ K) (hd : dind i ≤ 0) :
    F (Function.update x i (alpha 0)) - F (Function.update x i (alpha 1)) = 0 := by
  have haxis := isPolyWithBounds_axis_barycentric_sum_eq_zero F dtot dind hF
    i 0 hd alpha x
  have hw0 : PCP.ABSSW.weightedBarycentricCoefficient alpha (0 : Fin 2) =
      (alpha 0 - alpha 1)⁻¹ := by
    rw [PCP.ABSSW.weightedBarycentricCoefficient]
    rw [show (Finset.univ : Finset (Fin 2)).erase 0 = ({1} : Finset (Fin 2)) by
      ext z
      fin_cases z <;> simp]
    simp
  have hw1 : PCP.ABSSW.weightedBarycentricCoefficient alpha (1 : Fin 2) =
      (alpha 1 - alpha 0)⁻¹ := by
    rw [PCP.ABSSW.weightedBarycentricCoefficient]
    rw [show (Finset.univ : Finset (Fin 2)).erase 1 = ({0} : Finset (Fin 2)) by
      ext z
      fin_cases z <;> simp]
    simp
  have hne : alpha 0 - alpha 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    exact h01 (alpha.injective h)
  rw [Fin.sum_univ_two] at haxis
  rw [hw0, hw1] at haxis
  have hden : alpha 1 - alpha 0 = -(alpha 0 - alpha 1) := by ring
  rw [hden] at haxis
  field_simp [hne] at haxis
  simpa [sub_eq_add_neg] using haxis

theorem test_condition_five_point_value {p h m : ℕ}
    (levelTag : Fin (mPrime m + 2) ↪ K) (nodesTwo : Fin 2 → K)
    (r : AlmssBatchRandomness K m) (O : AlmssOracles K p h m)
    (c : Fin (3 * m + 7)) (q : Fin 2) :
    O.g (almssConditionFiveBatchPoint levelTag nodesTwo r (c, q)) =
      O.level levelTag 0
        (Function.update r.common (almssBatchTailCoord c)
          (almssAffineScalar r nodesTwo q)) := by
  have hi : almssLevelIndex 0 (by omega) =
      (0 : Fin (mPrime m + 2)) := by
    apply Fin.ext
    rfl
  have hlevel : levelTag (almssLevelIndex 0 (by omega)) = levelTag 0 := by
    rw [hi]
  simp only [almssConditionFiveBatchPoint, AlmssOracles.level]
  rw [hlevel]

theorem test_condition_five_curve_sum_honest {p ell h m : ℕ} [DecidableEq K]
    [Algebra (ZMod 2) K] {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O) (r : AlmssBatchRandomness K m)
    (nodesTwo : Fin 2 → K) (hnodes : Function.Injective nodesTwo)
    (A : AlmssQueryAddresses K p h m) (c : Fin (3 * m + 7))
    (parameters : Fin 2 → K)
    (hpoint : ∀ q : Fin 2,
      curveEval A.2.2.2 (parameters q) =
        almssConditionFiveBatchPoint levelTag nodesTwo r (c, q)) :
    ∑ q : Fin 2, (if hq' : q = 0 then 1 else -1) *
      O.g (curveEval A.2.2.2 (parameters q)) = 0 := by
  let alpha : Fin 2 ↪ K :=
    ⟨almssAffineScalar r nodesTwo, almssAffineScalar_injective r nodesTwo hnodes⟩
  have hcoord : m + 1 ≤ (almssBatchTailCoord c : ℕ) := by
    simp [almssBatchTailCoord]
  have hnot : ¬ ((almssBatchTailCoord c : Fin (mPrime m)) : ℕ) < m + 1 := by
    omega
  have hd : (if ((almssBatchTailCoord c : Fin (mPrime m)) : ℕ) < m + 1 then
      dParam h m else 0) ≤ 0 := by
    simp [hnot]
  have haxis := test_two_node_degree_zero
    (F := O.level levelTag 0) (dtot := dParam h m)
    (dind := fun i => if (i : ℕ) < m + 1 then dParam h m else 0)
    C.levelZeroDegree (almssBatchTailCoord c) r.common alpha hd
  have hcurve : ∀ q : Fin 2,
      O.g (curveEval A.2.2.2 (parameters q)) =
        O.level levelTag 0
          (Function.update r.common (almssBatchTailCoord c)
            (almssAffineScalar r nodesTwo q)) := by
    intro q
    rw [hpoint q]
    exact test_condition_five_point_value levelTag nodesTwo r O c q
  rw [show (∑ q : Fin 2, (if hq' : q = 0 then 1 else -1) *
      O.g (curveEval A.2.2.2 (parameters q))) =
      O.g (curveEval A.2.2.2 (parameters 0)) -
        O.g (curveEval A.2.2.2 (parameters 1)) by
    rw [Fin.sum_univ_two]
    simp
    ring]
  rw [hcurve 0, hcurve 1]
  exact haxis

theorem test_succ_axis_barycentric {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : ℕ} (hh : 0 < h) (F : (ι → K) → K) (dtot : ℕ)
    (hF : IsPolyWithBounds F dtot (fun _ : ι => h - 1)) (i : ι)
    (alpha : Fin (h - 1 + 2) ↪ K) (x : ι → K) :
    ∑ a : Fin (h - 1 + 2), PCP.ABSSW.weightedBarycentricCoefficient alpha a *
      F (Function.update x i (alpha a)) = 0 := by
  have haxis := isPolyWithBounds_axis_barycentric_sum_eq_zero F dtot
    (fun _ : ι => h - 1) hF i (h - 1) (by simp) alpha x
  exact haxis

def test_condition_six_batch_node {p h m : ℕ} (c : Fin (m + 1)) (q : Fin (h + 1)) :
    AlmssBatchNode p h m :=
  .inr (.inr (.inr (.inr (.inr (.inl (c, q))))))

theorem test_condition_six_batch_point_value {p h m : ℕ}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) → K)
    (enum : Fin h → K) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (nodesRestrict : Fin (h + 1) → K)
    (r : AlmssBatchRandomness K m) (O : AlmssOracles K p h m)
    (c : Fin (m + 1)) (q : Fin (h + 1)) :
    O.g (almssBatchPoint levelTag blockTag enum nodesTwo nodesFirst nodesRestrict r
      (test_condition_six_batch_node c q)) =
      O.levelZeroRestrict levelTag
        (Function.update (almssBatchPrefix r (by
          simp only [mPrime]
          omega)) c (almssAffineScalar r nodesRestrict q)) := by
  change O.g (almssConditionSixBatchPoint levelTag nodesRestrict r (c, q)) = _
  have hi : almssLevelIndex 0 (by omega) =
      (0 : Fin (mPrime m + 2)) := by
    apply Fin.ext
    rfl
  have hlevel : levelTag (almssLevelIndex 0 (by omega)) = levelTag 0 := by
    rw [hi]
  simp [almssConditionSixBatchPoint, AlmssOracles.levelZeroRestrict,
    AlmssOracles.level, hlevel]

theorem test_condition_six_curve_sum_honest {p ell h m : ℕ} [DecidableEq K]
    [Algebra (ZMod 2) K] {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O) (hh : 0 < h) (r : AlmssBatchRandomness K m)
    (nodesRestrict : Fin (h + 1) → K) (hnodes : Function.Injective nodesRestrict)
    (nodesTwo : Fin 2 → K) (nodesFirst : Fin (mPrime m + 3) → K)
    (A : AlmssQueryAddresses K p h m) (c : Fin (m + 1))
    (parameters : Fin (h - 1 + 2) → K)
    (hpoint : ∀ q : Fin (h - 1 + 2),
      curveEval A.2.2.2 (parameters q) =
        almssBatchPoint levelTag (fun i => (blockTag i : K)) (fun i => (enum i : K))
          nodesTwo nodesFirst nodesRestrict r
          (test_condition_six_batch_node c (Fin.cast (by omega) q))) :
    ∑ q : Fin (h - 1 + 2),
      PCP.ABSSW.weightedBarycentricCoefficient
        (⟨fun q => almssAffineScalar r nodesRestrict (Fin.cast (by omega) q),
          (almssAffineScalar_injective r nodesRestrict hnodes).comp (Fin.cast_injective (by omega))⟩
          : Fin (h - 1 + 2) ↪ K) q *
      O.g (curveEval A.2.2.2 (parameters q)) = 0 := by
  have heq : h - 1 + 2 = h + 1 := by omega
  let alpha : Fin (h - 1 + 2) ↪ K :=
    ⟨fun q => almssAffineScalar r nodesRestrict (Fin.cast heq q),
      (almssAffineScalar_injective r nodesRestrict hnodes).comp (Fin.cast_injective heq)⟩
  have hprefix : m + 1 ≤ mPrime m := by
    simp [mPrime]
    omega
  have haxis := isPolyWithBounds_axis_barycentric_sum_eq_zero
    (F := O.levelZeroRestrict levelTag) (dtot := dParam h m)
    (dind := fun _ : Fin (m + 1) => h - 1) C.restrictDegree c (h - 1)
    (by simp) alpha (almssBatchPrefix r hprefix)
  have hcurve : ∀ q : Fin (h - 1 + 2),
      O.g (curveEval A.2.2.2 (parameters q)) =
        O.levelZeroRestrict levelTag
          (Function.update (almssBatchPrefix r hprefix) c (alpha q)) := by
    intro q
    rw [hpoint q]
    exact test_condition_six_batch_point_value levelTag
      (fun i => (blockTag i : K)) (fun i => (enum i : K)) nodesTwo nodesFirst
      nodesRestrict r O c (Fin.cast heq q)
  rw [show (∑ q : Fin (h - 1 + 2),
      PCP.ABSSW.weightedBarycentricCoefficient alpha q *
        O.g (curveEval A.2.2.2 (parameters q))) =
      ∑ q : Fin (h - 1 + 2),
        PCP.ABSSW.weightedBarycentricCoefficient alpha q *
          O.levelZeroRestrict levelTag
            (Function.update (almssBatchPrefix r hprefix) c (alpha q)) by
    apply Finset.sum_congr rfl
    intro q hq'
    rw [hcurve q]]
  exact haxis

end
end PCP.GoldreichSudan

namespace PCP.GoldreichSudan

noncomputable section

variable {K : Type*} [Field K]

theorem scratch_almssChecks_levelZero_eq_widthThreeLDE [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {p ell h m : ℕ} {H : Finset K} (enum : Fin h ≃ H)
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O) :
    ∃ (x : Fin (p * ell) → ZMod 2)
        (y : Fin (p * ell) → Fin (p * ell) → ZMod 2),
      AlmssWidthThreeSat hq L x y ∧
        ∀ z : Fin (m + 1) → K,
          O.levelZeroRestrict levelTag z =
            almssWidthThreeLDE H blockTag Eorig Eaux x y z := by
  obtain ⟨S, hSζ, hSLhat, hSf, hSg⟩ := C.rules
  let f : (Fin (m + 1) → K) → K := O.levelZeroRestrict levelTag
  let fGrid : (Fin (m + 1) → H) → K := fun z => f (fun j => (z j : K))
  let g₁ : (Fin (mPrime m) → K) → K := O.level levelTag ⟨1, by omega⟩
  have hg0 : S.g 0 = fun u => f (zBlock m u 0) := by
    funext u
    rw [S.g_zero, hSf]
  have hg1 : S.g 1 = g₁ := hSg 1 (by omega)
  have hrule : RuleZero m
      (almssConstraintTableLhat H
        (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L))
      (fun u => f (zBlock m u 0)) g₁ := by
    simpa only [hSLhat, hg0, hg1] using S.rule_zero
  have hlevelOne := AlmssChecks.levelOne_zeroOnGrid enum levelTag blockTag Eorig Eaux
    hzero hone hq L O C
  have hsplit : ∀ (z : Fin 4 → Fin (m + 1) → H) (alpha : Fin 4 → H),
      g₁ (ruleZeroPoint (fun i j => (z i j : K)) (fun i => (alpha i : K))) = 0 :=
    (nodeTailSet_zero_iff_ruleZeroGrid H enum g₁).mp hlevelOne
  have htableBool := (ruleZero_gridZero_iff_tableSat H
    (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L)
    hzero hone f g₁ hrule).mp hsplit
  have htable : ∀ key ∈
      almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L,
      almssConstraintSum fGrid key = 0 := by
    intro key hkey
    simpa only [almssConstraintSum, fGrid] using htableBool.1 key hkey
  have hbool : ∀ z, fGrid z ^ 2 - fGrid z = 0 := by
    intro z
    exact htableBool.2 z
  obtain ⟨x, y, hsat, hx, hy⟩ :=
    exists_almssWidthThreeSat_of_constraintTable blockTag Eorig Eaux
      hzero hone hq L fGrid htable hbool
  have hgrid : ∀ z : Fin (m + 1) → H,
      fGrid z = almssWidthThreePaddedWord blockTag Eorig Eaux x y z := by
    intro z
    have hzcons : Fin.cons (z 0) (fun i => z i.succ) = z := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    rw [← hzcons]
    by_cases htag : ∃ i : Fin (p + 1), blockTag i = z 0
    · rcases htag with ⟨i, hi⟩
      by_cases hilast : i = Fin.last p
      · let tail : Fin m → H := fun j => z j.succ
        subst i
        by_cases htail : tail ∈ Finset.univ.image Eaux
        · obtain ⟨rj, -, hrj⟩ := Finset.mem_image.mp htail
          have hpos :
              almssWidthThreePosition blockTag Eorig Eaux (.inr rj) =
                Fin.cons (blockTag (Fin.last p)) tail := by
            funext k
            refine Fin.cases ?_ (fun j => ?_) k
            · rfl
            · exact congrFun hrj j
          rw [show z 0 = blockTag (Fin.last p) by exact hi.symm]
          change fGrid (Fin.cons (blockTag (Fin.last p)) tail) = _
          rw [← hpos, almssWidthThreePaddedWord_aux]
          exact (hy rj.1 rj.2).symm
        · have hmem : almssWidthThreeZeroKey hzero hone
              (Fin.cons (blockTag (Fin.last p)) tail) ∈
              almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L := by
            simp only [almssWidthThreeConstraintTable, Finset.mem_union]
            right
            unfold almssWidthThreeAuxPaddingTable
            refine Finset.mem_image.mpr ⟨tail, ?_, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htail⟩
          have hzeroValue := htable
            (almssWidthThreeZeroKey hzero hone
              (Fin.cons (blockTag (Fin.last p)) tail)) hmem
          rw [almssConstraintSum_zeroKey] at hzeroValue
          rw [show z 0 = blockTag (Fin.last p) by exact hi.symm]
          change fGrid (Fin.cons (blockTag (Fin.last p)) tail) = _
          rw [hzeroValue]
          exact (almssWidthThreePaddedWord_auxPadding blockTag Eorig Eaux x y tail htail).symm
      · let tail : Fin m → H := fun j => z j.succ
        let b : Fin p := i.castPred hilast
        have hb : b.castSucc = i := by
          apply Fin.ext
          rfl
        have hi' : blockTag b.castSucc = z 0 := by
          rw [hb]
          exact hi
        by_cases htail : tail ∈ Finset.univ.image Eorig
        · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp htail
          let q : Fin (p * ell) := finProdFinEquiv (b, j)
          have hpos :
              almssWidthThreePosition blockTag Eorig Eaux (.inl q) =
                Fin.cons (blockTag b.castSucc) tail := by
            have hpair : (q.divNat, q.modNat) = (b, j) := by
              rw [← finProdFinEquiv_symm_apply]
              exact Equiv.symm_apply_apply finProdFinEquiv (b, j)
            have hdiv : q.divNat = b := congrArg Prod.fst hpair
            have hmod : q.modNat = j := congrArg Prod.snd hpair
            funext k
            refine Fin.cases ?_ (fun j' => ?_) k
            · simp [almssWidthThreePosition, hdiv]
            · simpa [almssWidthThreePosition, hdiv, hmod] using congrFun hj j'
          rw [show z 0 = blockTag b.castSucc by exact hi'.symm]
          change fGrid (Fin.cons (blockTag b.castSucc) tail) = _
          rw [← hpos, almssWidthThreePaddedWord_original]
          exact (hx q).symm
        · have hmem : almssWidthThreeZeroKey hzero hone
              (Fin.cons (blockTag b.castSucc) tail) ∈
              almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L := by
            simp only [almssWidthThreeConstraintTable, Finset.mem_union]
            left
            right
            unfold almssWidthThreeOriginalPaddingTable
            refine Finset.mem_image.mpr ⟨(b, tail), ?_, rfl⟩
            exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, htail⟩⟩
          have hzeroValue := htable
            (almssWidthThreeZeroKey hzero hone
              (Fin.cons (blockTag b.castSucc) tail)) hmem
          rw [almssConstraintSum_zeroKey] at hzeroValue
          rw [show z 0 = blockTag b.castSucc by exact hi'.symm]
          change fGrid (Fin.cons (blockTag b.castSucc) tail) = _
          rw [hzeroValue]
          exact (almssWidthThreePaddedWord_originalPadding blockTag Eorig Eaux x y b tail htail).symm
    · let c : Fin h := enum.symm (z 0)
      have hc : enum c = z 0 := Equiv.apply_symm_apply enum (z 0)
      have hctag : ¬ ∃ i : Fin (p + 1), blockTag i = enum c := by
        intro h
        apply htag
        rcases h with ⟨i, hi⟩
        exact ⟨i, hi.trans hc⟩
      have hfzero := C.headPadding c hctag
        (fun j => (z j.succ : K))
      have hLDEzero := almssWidthThreeLDE_unused_head_slice H enum blockTag Eorig Eaux x y c
        hctag (fun j => (z j.succ : K))
      let zH : Fin (m + 1) → H := Fin.cons (enum c) (fun j => z j.succ)
      let zK : Fin (m + 1) → K := Fin.cons (enum c : K) (fun j => (z j.succ : K))
      have hcoe : (fun i => (zH i : K)) = zK := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      have hpadzero : almssWidthThreePaddedWord blockTag Eorig Eaux x y zH = 0 := by
        rw [← almssWidthThreeLDE_eval_grid H blockTag Eorig Eaux x y zH]
        simpa [zH, zK, hcoe] using hLDEzero
      have htarget :
          fGrid zH = almssWidthThreePaddedWord blockTag Eorig Eaux x y zH := by
        have hcoe :
            (fun i => (zH i : K)) = zK := by simpa [zH, zK]
        change f (fun i => (zH i : K)) = _
        rw [hcoe]
        change f (Fin.cons (enum c : K) (fun j => (z j.succ : K))) = _
        have hfzero' : f (Fin.cons (enum c : K) (fun j => (z j.succ : K))) = 0 := by
          simpa [f] using hfzero
        rw [hfzero', hpadzero]
      simpa [zH, hc] using htarget
  have hh : 0 < h := by
    have hH : 0 < H.card := Finset.card_pos.mpr ⟨0, hzero⟩
    have hcard : H.card = h := by
      simpa using (Fintype.card_congr enum).symm
    omega
  obtain ⟨P, hPtot, hPind, hPeval⟩ := C.restrictDegree
  let Q := almssWidthThreeLDEPolynomial H blockTag Eorig Eaux x y
  have hPdeg : ∀ j : Fin (m + 1), P.degreeOf j < H.card := by
    intro j
    have hj : P.degreeOf j ≤ h - 1 := (hPind j)
    have hlt : h - 1 < h := by omega
    have hcard : H.card = h := by
      simpa using (Fintype.card_congr enum).symm
    exact lt_of_le_of_lt hj (by omega)
  have hQdeg : ∀ j : Fin (m + 1), Q.degreeOf j < H.card := by
    intro j
    have hj := almssWidthThreeLDEPolynomial_degreeOf_le H blockTag Eorig Eaux x y j
    have hcard : H.card = h := by
      simpa using (Fintype.card_congr enum).symm
    have hj' : Q.degreeOf j ≤ h - 1 := by simpa [Q, hcard] using hj
    exact lt_of_le_of_lt hj' (by omega)
  let R : MvPolynomial (Fin (m + 1)) K := P - Q
  have hRdeg : ∀ j : Fin (m + 1), R.degreeOf j < H.card := by
    intro j
    exact (MvPolynomial.degreeOf_sub_le j P Q).trans_lt
      (max_lt (hPdeg j) (hQdeg j))
  have hReval : ∀ z : Fin (m + 1) → K, (∀ i, z i ∈ H) →
      MvPolynomial.eval z R = 0 := by
    intro z hz
    let zH : Fin (m + 1) → H := fun i => ⟨z i, hz i⟩
    have hzco : (fun i => (zH i : K)) = z := by
      funext i
      rfl
    have hgrid' := hgrid zH
    have hcanonical : f z = MvPolynomial.eval z Q := by
      calc
        f z = fGrid zH := by simp [fGrid, zH, hzco]
        _ = almssWidthThreePaddedWord blockTag Eorig Eaux x y zH := hgrid'
        _ = almssWidthThreeLDE H blockTag Eorig Eaux x y
            (fun i => (zH i : K)) :=
          (almssWidthThreeLDE_eval_grid H blockTag Eorig Eaux x y zH).symm
        _ = MvPolynomial.eval z Q := by simp [Q, almssWidthThreeLDE, hzco]
    have hpq : MvPolynomial.eval z P = MvPolynomial.eval z Q := by
      calc
        MvPolynomial.eval z P = f z := by simpa [f] using hPeval z
        _ = MvPolynomial.eval z Q := hcanonical
    simpa [R] using sub_eq_zero.mpr hpq
  have hRzero : R = 0 :=
    MvPolynomial.eq_zero_of_eval_zero_at_prod_finset R (fun _ : Fin (m + 1) => H)
      hRdeg hReval
  refine ⟨x, y, hsat, ?_⟩
  intro z
  have hzzero : MvPolynomial.eval z R = 0 := by
    rw [hRzero]
    simp
  have heq : MvPolynomial.eval z P = MvPolynomial.eval z Q := by
    exact sub_eq_zero.mp (by simpa [R] using hzzero)
  calc
    O.levelZeroRestrict levelTag z = f z := rfl
    _ = MvPolynomial.eval z P := hPeval z |>.symm
    _ = MvPolynomial.eval z Q := heq
    _ = almssWidthThreeLDE H blockTag Eorig Eaux x y z := by
      simp [Q, almssWidthThreeLDE]

end
end PCP.GoldreichSudan

namespace PCP.GoldreichSudan

noncomputable section

theorem test_batch_slot_strict_bound {h m : ℕ} (hh : 0 < h) :
    wParam h m + 1 ≤ ellPP h m - 1 := by
  have hw : 2 ≤ wParam h m := by
    unfold wParam mPrime
    nlinarith
  have hd : 2 ≤ dParam h m := by
    unfold dParam mPrime
    nlinarith
  have hmul : wParam h m + 1 + 1 ≤ ellPP h m := by
    have hwd : wParam h m + wParam h m ≤
        wParam h m * dParam h m := by
      calc
        wParam h m + wParam h m = wParam h m * 2 := by omega
        _ ≤ wParam h m * dParam h m := Nat.mul_le_mul_left _ hd
    unfold ellPP
    omega
  omega

noncomputable def test_batchNodeShiftedSlot {p h m : ℕ} [Fintype (AlmssBatchNode.{u} p h m)]
    (hh : 0 < h) (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m + 1)
    (n : AlmssBatchNode.{u} p h m) : Fin (ellPP h m) :=
  ⟨(Fintype.equivFin (AlmssBatchNode.{u} p h m) n).val + 1, by
    have hn := (Fintype.equivFin (AlmssBatchNode.{u} p h m) n).isLt
    have hb := test_batch_slot_strict_bound (h := h) (m := m) hh
    omega⟩

theorem test_batchNodeShiftedSlot_injective {p h m : ℕ}
    [Fintype (AlmssBatchNode.{u} p h m)] (hh : 0 < h)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m + 1) :
    Function.Injective (test_batchNodeShiftedSlot hh hcard) := by
  intro n₁ n₂ heq
  apply (Fintype.equivFin (AlmssBatchNode.{u} p h m)).injective
  apply Fin.ext
  have hval := congrArg Fin.val heq
  simp only [test_batchNodeShiftedSlot, Fin.val_mk] at hval
  omega

noncomputable def test_combinedEquationEmbedding {p h m : ℕ}
    [Fintype (AlmssBatchNode.{u} p h m)] (hh : 0 < h)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m + 1) :
    (Fin (p + 3) ⊕ AlmssBatchNode.{u} p h m) ↪ Fin ((p + 3) * ellPP h m) :=
  ⟨fun n => match n with
    | Sum.inl i => finProdFinEquiv (i, ⟨0, ellPP_pos hh⟩)
    | Sum.inr n => finProdFinEquiv (⟨0, by omega⟩,
        test_batchNodeShiftedSlot hh hcard n), by
    intro x y hxy
    cases x with
    | inl i =>
        cases y with
        | inl j =>
            have hxy' := finProdFinEquiv.injective hxy
            cases hxy'
            rfl
        | inr n =>
            have hxy' := finProdFinEquiv.injective hxy
            have hz := congrArg Prod.snd hxy'
            have hz' := congrArg Fin.val hz
            simp [test_batchNodeShiftedSlot] at hz'
    | inr n =>
        cases y with
        | inl i =>
            have hxy' := finProdFinEquiv.injective hxy
            have hz := congrArg Prod.snd hxy'
            have hz' := congrArg Fin.val hz
            simp [test_batchNodeShiftedSlot] at hz'
        | inr m' =>
            have hxy' := finProdFinEquiv.injective hxy
            have hs := congrArg Prod.snd hxy'
            have hn : n = m' := test_batchNodeShiftedSlot_injective hh hcard hs
            cases hn
            rfl⟩

end
end PCP.GoldreichSudan

namespace PCP.GoldreichSudan

noncomputable section

theorem test_ruleZeroBatchPoint_value {K : Type*} [Field K]
    {p h m : ℕ} (levelTag : Fin (mPrime m + 2) ↪ K)
    (r : AlmssBatchRandomness K m) (O : AlmssOracles K p h m) (q : Fin 5) :
    O.g (almssRuleZeroBatchPoint levelTag r q) =
      if hq : q = 0 then
        O.level levelTag ⟨1, by omega⟩ r.common
      else
      O.level levelTag ⟨0, by omega⟩
          (padZero m (zBlock m r.common (q.pred hq))) := by
  have hi1 : almssLevelIndex 1 (by omega) = (1 : Fin (mPrime m + 2)) := by
    apply Fin.ext
    rfl
  have hi0 : almssLevelIndex 0 (by omega) = (0 : Fin (mPrime m + 2)) := by
    apply Fin.ext
    rfl
  refine Fin.cases ?_ (fun i => ?_) q
  · simp [almssRuleZeroBatchPoint, AlmssOracles.level, hi1]
  · simp [almssRuleZeroBatchPoint, AlmssOracles.level, hi0]

theorem test_ruleZeroCurveRow_honest {K : Type*} [Field K] [CharP K 2]
    [Algebra (ZMod 2) K] [DecidableEq K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell)) (O : AlmssOracles K p h m)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L O) (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (r : AlmssBatchRandomness K m)
    (scalar : AlmssBatchNode p h m ↪ K)
    (A : AlmssQueryAddresses K p h m)
    (hpoint : ∀ q : Fin 5,
      curveEval A.2.2.2 (scalar (almssRuleZeroBatchNode q)) =
        almssRuleZeroBatchPoint levelTag r q) (j : Fin k) :
    ∑ z : Fin ((p + 3) * (ellPP h m * k)),
        almssRuleZeroCurveRowBits b (alphaCoord m r.common)
          (almssConstraintTableLhat H
            (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L)
            (fun i => alphaCoord m r.common i.castSucc)
            (fun i => zBlock m r.common i.castSucc))
          (fun q => scalar (almssRuleZeroBatchNode q)) j z *
          almssResponseBits b (almssQueryAnswers hh A O) z = 0 := by
  rw [almssRuleZeroCurveRowBits_sum]
  have hcurve (q : Fin 5) :
      ∑ r' : Fin (ellPP h m), O.gcurves A.2.2.2 r' *
          (scalar (almssRuleZeroBatchNode q)) ^ (r' : ℕ) =
        O.g (curveEval A.2.2.2 (scalar (almssRuleZeroBatchNode q))) :=
    C.curves_restrict A.2.2.2 (scalar (almssRuleZeroBatchNode q))
  have hvalue (q : Fin 5) :
      O.g (curveEval A.2.2.2 (scalar (almssRuleZeroBatchNode q))) =
        if hq' : q = 0 then
          O.level levelTag ⟨1, by omega⟩ r.common
        else
          O.level levelTag ⟨0, by omega⟩
            (padZero m (zBlock m r.common (q.pred hq'))) := by
    rw [hpoint q]
    exact test_ruleZeroBatchPoint_value levelTag r O q
  obtain ⟨S, hSζ, hSLhat, hSf, hSg⟩ := C.rules
  have hg0 (z : Fin (m + 1) → K) :
      S.g 0 (padZero m z) = O.levelZeroRestrict levelTag z := by
    rw [S.g_zero, hSf, zBlock_padZero_zero]
  have hrule := S.rule_zero r.common
  have hrule' :
      O.level levelTag ⟨1, by omega⟩ r.common =
        (∑ i : Fin 3, alphaCoord m r.common i.castSucc *
            O.levelZeroRestrict levelTag (zBlock m r.common i.castSucc)) *
            (almssConstraintTableLhat H
              (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L)
              (fun i => alphaCoord m r.common i.castSucc)
              (fun i => zBlock m r.common i.castSucc)) +
          alphaCoord m r.common 3 *
            (O.levelZeroRestrict levelTag (zBlock m r.common 3) ^ 2 -
              O.levelZeroRestrict levelTag (zBlock m r.common 3)) := by
    calc
      O.level levelTag ⟨1, by omega⟩ r.common = S.g 1 r.common := by
        rw [hSg 1 (by omega)]
      _ = (∑ i : Fin 3, alphaCoord m r.common i.castSucc *
            S.g 0 (padZero m (zBlock m r.common i.castSucc))) *
            S.Lhat (fun i => alphaCoord m r.common i.castSucc)
              (fun i => zBlock m r.common i.castSucc) +
          alphaCoord m r.common 3 *
            (S.g 0 (padZero m (zBlock m r.common 3)) ^ 2 -
              S.g 0 (padZero m (zBlock m r.common 3))) := hrule
      _ = _ := by
        rw [hSLhat]
        simp_rw [hg0]

  have hdef :
      (∑ i : Fin 3, alphaCoord m r.common i.castSucc *
          (∑ r' : Fin (ellPP h m),
            O.gcurves A.2.2.2 r' *
              (scalar (almssRuleZeroBatchNode (Fin.castSucc (Fin.succ i)))) ^
                (r' : ℕ))) *
          (almssConstraintTableLhat H
            (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L)
            (fun i => alphaCoord m r.common i.castSucc)
            (fun i => zBlock m r.common i.castSucc)) +
        alphaCoord m r.common 3 * zeroOneCheckₗ K
          (∑ r' : Fin (ellPP h m), O.gcurves A.2.2.2 r' *
            (scalar (almssRuleZeroBatchNode 4)) ^ (r' : ℕ)) -
        ∑ r' : Fin (ellPP h m), O.gcurves A.2.2.2 r' *
          (scalar (almssRuleZeroBatchNode 0)) ^ (r' : ℕ) = 0 := by
    have hfirst :
        (∑ i : Fin 3, alphaCoord m r.common i.castSucc *
            (∑ r' : Fin (ellPP h m), O.gcurves A.2.2.2 r' *
              (scalar (almssRuleZeroBatchNode (Fin.castSucc (Fin.succ i)))) ^
                (r' : ℕ))) =
          ∑ i : Fin 3, alphaCoord m r.common i.castSucc *
            O.g (curveEval A.2.2.2
              (scalar (almssRuleZeroBatchNode (Fin.castSucc (Fin.succ i))))) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hcurve (Fin.castSucc (Fin.succ i))]
    have hfirstValue :
        (∑ i : Fin 3, alphaCoord m r.common i.castSucc *
            O.g (curveEval A.2.2.2
              (scalar (almssRuleZeroBatchNode (Fin.castSucc (Fin.succ i)))))) =
          ∑ i : Fin 3, alphaCoord m r.common i.castSucc *
            O.levelZeroRestrict levelTag
              (zBlock m r.common i.castSucc) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hvalue (Fin.castSucc (Fin.succ i))]
      have hne : (Fin.castSucc (Fin.succ i) : Fin 5) ≠ 0 := by
        intro hz
        have hz' := congrArg Fin.val hz
        simp at hz'
      simp only [dif_neg hne]
      rfl
    have hfour :
        zeroOneCheckₗ K
            (∑ r' : Fin (ellPP h m), O.gcurves A.2.2.2 r' *
              (scalar (almssRuleZeroBatchNode 4)) ^ (r' : ℕ)) =
          zeroOneCheckₗ K
            (O.g (curveEval A.2.2.2
              (scalar (almssRuleZeroBatchNode 4)))) := by
      rw [hcurve 4]
    have h4ne : (4 : Fin 5) ≠ 0 := by omega
    have hvalue4 :
        O.g (curveEval A.2.2.2 (scalar (almssRuleZeroBatchNode 4))) =
          O.levelZeroRestrict levelTag (zBlock m r.common 3) := by
      rw [hvalue 4]
      simp only [dif_neg h4ne]
      rfl
    have hvalue0 :
        O.g (curveEval A.2.2.2 (scalar (almssRuleZeroBatchNode 0))) =
          O.level levelTag ⟨1, by omega⟩ r.common := by
      rw [hvalue 0]
      simp
    rw [hfirst, hfirstValue, hfour, hcurve 0]
    rw [hvalue4, hvalue0]
    simp only [AlmssOracles.levelZeroRestrict]
    rw [zeroOneCheckₗ_apply]
    simp only [AlmssOracles.levelZeroRestrict] at hrule'
    rw [← hrule']
    ring
  have hanswer :
      (almssQueryAnswers hh A O) (finSumFinEquiv (Sum.inr (2 : Fin 3))) =
        O.gcurves A.2.2.2 := by
    funext r'
    simp [almssQueryAnswers, almssThreeProofQueries, almssProofAnswer]
  rw [hanswer]
  rw [hdef]
  simp [bits]

end
end PCP.GoldreichSudan

namespace PCP.GoldreichSudan

noncomputable section

def testBatchNodeRowBits {K : Type*} [Field K] [CharP K 2]
    [Algebra (ZMod 2) K] [DecidableEq K]
    {p ell h m k : ℕ} {H : Finset K}
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (r : AlmssBatchRandomness K m)
    (scalar : AlmssBatchNode p h m ↪ K)
    (nodesTwo : Fin 2 → K) (hnodesTwo : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (hnodesRestrict : Function.Injective nodesRestrict)
    (n : AlmssBatchNode p h m) (j : Fin k) :
    Fin ((p + 3) * (ellPP h m * k)) → ZMod 2 :=
  match n with
  | .inl i =>
      let alpha : Fin (mPrime m + 3) ↪ K :=
        ⟨almssAffineScalar r nodesFirst,
          almssAffineScalar_injective r nodesFirst hnodesFirst⟩
      almssResponseRowBits b
        (almssProofRow (almssConditionTwoProofRow alpha
          (fun q => scalar (.inl q)))) j
  | .inr (.inl q) =>
      almssRuleZeroCurveRowBits b (alphaCoord m r.common)
        (almssConstraintTableLhat H
          (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L)
          (fun i => alphaCoord m r.common i.castSucc)
          (fun i => zBlock m r.common i.castSucc))
        (fun q => scalar (almssRuleZeroBatchNode q)) j
  | .inr (.inr (.inl q)) =>
      almssResponseRowBits b
        (almssProofRow (almssRuleStepProofRow scalar r.common q.1)) j
  | .inr (.inr (.inr (.inl _))) =>
      almssResponseRowBits b
        (almssProofRow (almssConditionFourProofRow
          (scalar almssConditionFourBatchNode))) j
  | .inr (.inr (.inr (.inr (.inl q)))) =>
      almssResponseRowBits b
        (almssProofRow (almssConditionFiveProofRow scalar q.1)) j
  | .inr (.inr (.inr (.inr (.inr (.inl q))))) =>
      let hEq : h - 1 + 2 = h + 1 := by omega
      let alpha : Fin (h - 1 + 2) ↪ K :=
        ⟨fun x => almssAffineScalar r nodesRestrict (Fin.cast hEq x), by
          exact (almssAffineScalar_injective r nodesRestrict hnodesRestrict).comp
            (Fin.cast_injective hEq)⟩
      almssResponseRowBits b
        (almssProofRow (almssConditionSixProofRow alpha
          (fun x => scalar (almssConditionSixBatchNode q.1 (Fin.cast hEq x))))) j
  | .inr (.inr (.inr (.inr (.inr (.inr i))))) =>
      almssResponseRowBits b
        (almssInputAgreementRow i (scalar (almssInputBatchNode i))) j

def testBatchRho {K : Type*} [Field K] [CharP K 2]
    [Algebra (ZMod 2) K] [DecidableEq K]
    {p ell h m k : ℕ} {H : Finset K}
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (b : Module.Basis (Fin k) (ZMod 2) K) (hh : 0 < h)
    (r : AlmssBatchRandomness K m)
    (scalar : AlmssBatchNode p h m ↪ K)
    (nodesTwo : Fin 2 → K) (hnodesTwo : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (hnodesRestrict : Function.Injective nodesRestrict)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m + 1) :
    Fin ((p + 3) * ellPP h m) → Fin k →
      Fin ((p + 3) * (ellPP h m * k)) → ZMod 2 :=
  Function.extend
    (almssBatchNodeEquationEmbedding (p := p) (h := h) (m := m) hh hcard)
    (fun n => testBatchNodeRowBits blockTag Eorig Eaux hzero hone hq L b hh r scalar
      nodesTwo hnodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict n)
    (fun _ => fun _ _ => 0)

end
end PCP.GoldreichSudan

namespace PCP.GoldreichSudan

noncomputable section

def testRuleZeroMap {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    {h m : ℕ} (alpha3 parameter : K) (r : Fin (ellPP h m)) : K →ₗ[ZMod 2] K :=
  (LinearMap.mulLeft (ZMod 2) alpha3).comp
    ((zeroOneCheckₗ K).comp
      (LinearMap.mulRight (ZMod 2) (parameter ^ (r : ℕ))))

theorem testRuleZeroMap_sum {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    {h m : ℕ} (alpha3 parameter : K) (v : Fin (ellPP h m) → K) :
    ∑ r : Fin (ellPP h m), testRuleZeroMap alpha3 parameter r (v r) =
      alpha3 * zeroOneCheckₗ K
        (∑ r : Fin (ellPP h m), v r * parameter ^ (r : ℕ)) := by
  unfold testRuleZeroMap
  calc
    (∑ r : Fin (ellPP h m),
        ((LinearMap.mulLeft (ZMod 2) alpha3).comp
          ((zeroOneCheckₗ K).comp
            (LinearMap.mulRight (ZMod 2) (parameter ^ (r : ℕ))))) (v r)) =
        ∑ r : Fin (ellPP h m), alpha3 *
          zeroOneCheckₗ K (v r * parameter ^ (r : ℕ)) := by
      apply Finset.sum_congr rfl
      intro r _
      simp [LinearMap.comp_apply, LinearMap.mulLeft, LinearMap.mulRight]
    _ = alpha3 * ∑ r : Fin (ellPP h m),
          zeroOneCheckₗ K (v r * parameter ^ (r : ℕ)) := by
      rw [Finset.mul_sum]
    _ = alpha3 * zeroOneCheckₗ K
          (∑ r : Fin (ellPP h m), v r * parameter ^ (r : ℕ)) := by
      rw [map_sum]

def testRuleZeroCurveRowBits {K : Type*} [Field K] [CharP K 2]
    [Algebra (ZMod 2) K] {p h m k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) K) (alpha : Fin 4 → K)
    (lambda : K) (parameter : Fin 5 → K) (j : Fin k) :
    Fin ((p + 3) * (ellPP h m * k)) → ZMod 2 :=
  almssCurveBlockKRowBits b
      (fun r =>
        (∑ i : Fin 3, (alpha i.castSucc * lambda) *
          parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ)) -
          parameter 0 ^ (r : ℕ)) j +
    almssCurveBlockF2MapRowBits b
      (fun r => testRuleZeroMap (alpha 3) (parameter 4) r) j

theorem testRuleZeroCurveRowBits_sum {K : Type*} [Field K] [CharP K 2]
    [Algebra (ZMod 2) K] {p h m k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) K) (alpha : Fin 4 → K)
    (lambda : K) (parameter : Fin 5 → K)
    (value : Fin (p + 3) → Fin (ellPP h m) → K) (j : Fin k) :
    ∑ z : Fin ((p + 3) * (ellPP h m * k)),
        testRuleZeroCurveRowBits b alpha lambda parameter j z *
          almssResponseBits b value z =
      bits b ((∑ i : Fin 3, alpha i.castSucc *
          (∑ r : Fin (ellPP h m),
            value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
              parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ))) * lambda +
        alpha 3 * zeroOneCheckₗ K
          (∑ r : Fin (ellPP h m),
            value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r * parameter 4 ^ (r : ℕ)) -
        ∑ r : Fin (ellPP h m),
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r * parameter 0 ^ (r : ℕ)) j := by
  let krow : Fin (ellPP h m) → K := fun r =>
    (∑ i : Fin 3, (alpha i.castSucc * lambda) *
      parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ)) -
      parameter 0 ^ (r : ℕ)
  let maps : Fin (ellPP h m) → K →ₗ[ZMod 2] K := fun r =>
    testRuleZeroMap (alpha 3) (parameter 4) r
  have hk := almssCurveBlockKRowBits_sum b krow value j
  have hf := almssCurveBlockF2MapRowBits_sum b maps value j
  have hrow :
      (∑ z : Fin ((p + 3) * (ellPP h m * k)),
          (almssCurveBlockKRowBits b krow j z +
            almssCurveBlockF2MapRowBits b maps j z) *
            almssResponseBits b value z) =
        (∑ z : Fin ((p + 3) * (ellPP h m * k)),
          almssCurveBlockKRowBits b krow j z * almssResponseBits b value z) +
          ∑ z : Fin ((p + 3) * (ellPP h m * k)),
            almssCurveBlockF2MapRowBits b maps j z * almssResponseBits b value z := by
    calc
      (∑ z : Fin ((p + 3) * (ellPP h m * k)),
          (almssCurveBlockKRowBits b krow j z +
            almssCurveBlockF2MapRowBits b maps j z) *
            almssResponseBits b value z) =
          ∑ z : Fin ((p + 3) * (ellPP h m * k)),
            (almssCurveBlockKRowBits b krow j z * almssResponseBits b value z +
              almssCurveBlockF2MapRowBits b maps j z * almssResponseBits b value z) := by
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ = (∑ z : Fin ((p + 3) * (ellPP h m * k)),
          almssCurveBlockKRowBits b krow j z * almssResponseBits b value z) +
          ∑ z : Fin ((p + 3) * (ellPP h m * k)),
            almssCurveBlockF2MapRowBits b maps j z * almssResponseBits b value z := by
        rw [Finset.sum_add_distrib]
  have hadd (a c : K) : bits b a j + bits b c j = bits b (a + c) j := by
    change (bitsₗ b a) j + (bitsₗ b c) j = (bitsₗ b (a + c)) j
    rw [← Pi.add_apply, map_add]
  calc
    (∑ z : Fin ((p + 3) * (ellPP h m * k)),
        testRuleZeroCurveRowBits b alpha lambda parameter j z *
          almssResponseBits b value z) =
        (∑ z : Fin ((p + 3) * (ellPP h m * k)),
          (almssCurveBlockKRowBits b krow j z +
            almssCurveBlockF2MapRowBits b maps j z) *
            almssResponseBits b value z) := by
      rfl
    _ = (∑ z : Fin ((p + 3) * (ellPP h m * k)),
          almssCurveBlockKRowBits b krow j z * almssResponseBits b value z) +
          ∑ z : Fin ((p + 3) * (ellPP h m * k)),
            almssCurveBlockF2MapRowBits b maps j z * almssResponseBits b value z := hrow
    _ = bits b (∑ r : Fin (ellPP h m), krow r *
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r) j +
        bits b (∑ r : Fin (ellPP h m), maps r
          (value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r)) j := by
      rw [hk, hf]
    _ = bits b ((∑ r : Fin (ellPP h m), krow r *
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r) +
        ∑ r : Fin (ellPP h m), maps r
          (value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r)) j := hadd _ _
    _ = bits b ((∑ i : Fin 3, alpha i.castSucc *
          (∑ r : Fin (ellPP h m),
            value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
              parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ))) * lambda +
        alpha 3 * zeroOneCheckₗ K
          (∑ r : Fin (ellPP h m),
            value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r * parameter 4 ^ (r : ℕ)) -
        ∑ r : Fin (ellPP h m),
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r * parameter 0 ^ (r : ℕ)) j := by
      congr 2
      dsimp [krow, maps]
      rw [testRuleZeroMap_sum]
      have hmain :
          (∑ r : Fin (ellPP h m),
              ((∑ i : Fin 3, (alpha i.castSucc * lambda) *
                parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ)) -
                parameter 0 ^ (r : ℕ)) *
                value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r) =
            (∑ i : Fin 3, alpha i.castSucc *
              (∑ r : Fin (ellPP h m),
                value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                  parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ))) * lambda -
              ∑ r : Fin (ellPP h m),
                value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                  parameter 0 ^ (r : ℕ) := by
        calc
          (∑ r : Fin (ellPP h m),
              ((∑ i : Fin 3, (alpha i.castSucc * lambda) *
                parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ)) -
                parameter 0 ^ (r : ℕ)) *
                value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r) =
              (∑ r : Fin (ellPP h m),
                (∑ i : Fin 3, (alpha i.castSucc * lambda) *
                  parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ)) *
                  value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r) -
                ∑ r : Fin (ellPP h m),
                  value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                    parameter 0 ^ (r : ℕ) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro r _
            ring
          _ = (∑ r : Fin (ellPP h m), ∑ i : Fin 3,
                ((alpha i.castSucc * lambda) *
                  parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ)) *
                  value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r) -
                ∑ r : Fin (ellPP h m),
                  value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                    parameter 0 ^ (r : ℕ) := by
            congr 1
            apply Finset.sum_congr rfl
            intro r _
            rw [Finset.sum_mul]
          _ = (∑ i : Fin 3, ∑ r : Fin (ellPP h m),
                ((alpha i.castSucc * lambda) *
                  parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ)) *
                  value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r) -
                ∑ r : Fin (ellPP h m),
                  value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                    parameter 0 ^ (r : ℕ) := by
            rw [Finset.sum_comm]
          _ = (∑ i : Fin 3,
                (alpha i.castSucc *
                  (∑ r : Fin (ellPP h m),
                    value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                      parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ))) * lambda) -
                ∑ r : Fin (ellPP h m),
                  value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                    parameter 0 ^ (r : ℕ) := by
            congr 1
            apply Finset.sum_congr rfl
            intro i _
            calc
              (∑ r : Fin (ellPP h m),
                  ((alpha i.castSucc * lambda) *
                    parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ)) *
                    value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r) =
                  ∑ r : Fin (ellPP h m), (alpha i.castSucc * lambda) *
                    (value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                      parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ)) := by
                apply Finset.sum_congr rfl
                intro r _
                ring
              _ = (alpha i.castSucc * lambda) *
                    (∑ r : Fin (ellPP h m),
                      value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                        parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ)) := by
                rw [Finset.mul_sum]
              _ = (alpha i.castSucc *
                    (∑ r : Fin (ellPP h m),
                      value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                        parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ))) * lambda := by
                ring
          _ = (∑ i : Fin 3, alpha i.castSucc *
                (∑ r : Fin (ellPP h m),
                  value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                    parameter (Fin.castSucc (Fin.succ i)) ^ (r : ℕ))) * lambda -
                ∑ r : Fin (ellPP h m),
                  value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                    parameter 0 ^ (r : ℕ) := by
            rw [Finset.sum_mul]
      have hmain' :
          (∑ r : Fin (ellPP h m),
              ((∑ i : Fin 3, (alpha i.castSucc * lambda) *
                parameter (i.castSucc.succ) ^ (r : ℕ)) -
                parameter 0 ^ (r : ℕ)) *
                value (Fin.natAdd p 2) r) =
            (∑ i : Fin 3, alpha i.castSucc *
              (∑ r : Fin (ellPP h m),
                value (Fin.natAdd p 2) r *
                  parameter (i.castSucc.succ) ^ (r : ℕ))) * lambda -
              ∑ r : Fin (ellPP h m),
                value (Fin.natAdd p 2) r * parameter 0 ^ (r : ℕ) := by
        simpa [← Fin.succ_castSucc] using hmain
      rw [hmain']
      rw [zeroOneCheckₗ_apply]
      have hcomm0 :
          (∑ r : Fin (ellPP h m),
            value (Fin.natAdd p 2) r * parameter 0 ^ (r : ℕ)) =
            ∑ r : Fin (ellPP h m),
              parameter 0 ^ (r : ℕ) * value (Fin.natAdd p 2) r := by
        apply Finset.sum_congr rfl
        intro r _
        ring
      have hcomm4 :
          (∑ r : Fin (ellPP h m),
            value (Fin.natAdd p 2) r * parameter 4 ^ (r : ℕ)) =
            ∑ r : Fin (ellPP h m),
              parameter 4 ^ (r : ℕ) * value (Fin.natAdd p 2) r := by
        apply Finset.sum_congr rfl
        intro r _
        ring
      rw [hcomm0, hcomm4]
      ring

end
end PCP.GoldreichSudan

namespace PCP.GoldreichSudan

noncomputable section

def testCurveF2RowBits {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {p h m k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) K)
    (maps : Fin (ellPP h m) → K →ₗ[ZMod 2] K) (j : Fin k) :
    Fin ((p + 3) * (ellPP h m * k)) → ZMod 2 :=
  fun z =>
    let pair := finProdFinEquiv.symm z
    let loc := finProdFinEquiv.symm pair.2
    if pair.1 = finSumFinEquiv (Sum.inr (2 : Fin 3)) then
      bits b (maps loc.1 (b loc.2)) j
    else 0

theorem testCurveF2RowBits_sum {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {p h m k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) K)
    (maps : Fin (ellPP h m) → K →ₗ[ZMod 2] K)
    (value : Fin (p + 3) → Fin (ellPP h m) → K) (j : Fin k) :
    ∑ z : Fin ((p + 3) * (ellPP h m * k)),
        testCurveF2RowBits b maps j z * almssResponseBits b value z =
      bits b (∑ r : Fin (ellPP h m), maps r
        (value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r)) j := by
  rw [← Equiv.sum_comp (finProdFinEquiv (m := p + 3) (n := ellPP h m * k))
    (fun z => testCurveF2RowBits b maps j z * almssResponseBits b value z)]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (finSumFinEquiv (Sum.inr (2 : Fin 3)))]
  · rw [← Equiv.sum_comp (finProdFinEquiv (m := ellPP h m) (n := k))
      (fun z => testCurveF2RowBits b maps j
          (finProdFinEquiv (finSumFinEquiv (Sum.inr (2 : Fin 3)), z)) *
        almssResponseBits b value
          (finProdFinEquiv (finSumFinEquiv (Sum.inr (2 : Fin 3)), z)))]
    rw [Fintype.sum_prod_type]
    simp only [testCurveF2RowBits, almssResponseBits, Equiv.symm_apply_apply]
    calc
      (∑ x, ∑ x_1, (if True then bits b ((maps x) (b x_1)) j else 0) *
          bits b (value (finSumFinEquiv (Sum.inr (2 : Fin 3))) x) x_1) =
          ∑ x : Fin (ellPP h m), bits b
            (maps x (value (finSumFinEquiv (Sum.inr (2 : Fin 3))) x)) j := by
        apply Finset.sum_congr rfl
        intro r hr
        simp only [if_true, one_mul]
        exact almssF2MapRowBits_sum b (maps r)
          (value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r) j
      _ = bits b (∑ r : Fin (ellPP h m), maps r
          (value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r)) j := by
        rw [← bitsₗ_apply, map_sum]
        simp only [Finset.sum_apply, bitsₗ_apply]
  · intro a _ ha
    have hne : a ≠ Fin.natAdd p 2 := by
      intro h
      apply ha
      exact h
    simp [testCurveF2RowBits, hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

end
end PCP.GoldreichSudan

namespace PCP.GoldreichSudan

noncomputable section

def testCurveKRowBits {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {p h m k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) K)
    (row : Fin (ellPP h m) → K) (j : Fin k) :
    Fin ((p + 3) * (ellPP h m * k)) → ZMod 2 :=
  almssResponseRowBits b
    (fun a r =>
      if a = finSumFinEquiv (Sum.inr (2 : Fin 3)) then row r else 0) j

theorem testCurveKRowBits_sum {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {p h m k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) K)
    (row : Fin (ellPP h m) → K) (value : Fin (p + 3) → Fin (ellPP h m) → K)
    (j : Fin k) :
    ∑ z : Fin ((p + 3) * (ellPP h m * k)),
        testCurveKRowBits b row j z * almssResponseBits b value z =
      bits b (∑ r : Fin (ellPP h m),
        row r * value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r) j := by
  unfold testCurveKRowBits
  rw [almssResponseRowBits_sum]
  rw [Finset.sum_eq_single (finSumFinEquiv (Sum.inr (2 : Fin 3)))]
  · simp
  · intro a _ ha
    have hne : a ≠ Fin.natAdd p 2 := by
      intro h
      apply ha
      exact h
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

end
end PCP.GoldreichSudan
