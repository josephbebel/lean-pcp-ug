import PCP.HarshaSudan.AP.FrontierHardness
import PCP.HarshaSudan.AP.PrimeEvolution
import PCP.HarshaSudan.GapPCS.Hardness
import PCP.HarshaSudan.CircuitSubstitution

/-!
# The Gap-PCS constraint circuit for `AP'`

Harsha–Sudan, *Small PCPs with low query complexity*. This file writes the polynomial evolution of
an `AP'` instance (`APPrimeInstance`, Definition 22; the evolution is in
`PCP.HarshaSudan.AP.PrimeEvolution`) as one algebraic circuit per constraint point, and uses it to
reduce `AP'` directly to Gap-PCS: Proposition 30 and Lemma 29 for `AP'`, and Lemma 10 at explicit
parameters (`exists_gapPCS_reduction`). The circuit differs from the `AP` circuit
`gapPCSConstraintCircuit` in one place: the first rule queries five padded assignment values and
feeds the linear tag `ρ(x)`, a constant determined by the constraint point, directly to `psi`.
-/

namespace PCP.HarshaSudan
section

open scoped BigOperators
open PCP.BGHSV05

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The first-rule value of the `AP'` constraint at `x`, as a circuit in the Gap-PCS query
variables: `psiCircuit` applied to `That(x)`, the five queried padded assignment values, and
`rhoLastHat(x)`. The sixth first-rule query slot is not used. -/
def apPrimePsiCircuit (n h : ℕ) (That : MvPolynomial (Fin n) F)
    (psiCircuit : AlgCircuit F 7) (rhoLastHat : MvPolynomial (Fin n) F)
    (x : Fin n → F) : AlgCircuit F (gapPCSQueryCount n h) :=
  algCircuitSubstitute
    (Fin.cons (.const (MvPolynomial.eval x That))
      (Fin.snoc (fun j : Fin 5 => queryVar n h (Sum.inr (Sum.inl j.castSucc)))
        (.const (MvPolynomial.eval x rhoLastHat)))) psiCircuit

omit [Fintype F] [DecidableEq F] in
theorem eval_apPrimePsiCircuit (n h : ℕ) (That : MvPolynomial (Fin n) F)
    (psiCircuit : AlgCircuit F 7) (rhoLastHat : MvPolynomial (Fin n) F)
    (x : Fin n → F) (w : QueryIdx n h → F) :
    (apPrimePsiCircuit n h That psiCircuit rhoLastHat x).eval
        (fun i => w ((queryIdxEquiv n h).symm i)) =
      psiCircuit.eval
        (Fin.cons (MvPolynomial.eval x That)
          (Fin.snoc (fun j : Fin 5 => w (Sum.inr (Sum.inl j.castSucc)))
            (MvPolynomial.eval x rhoLastHat)) : Fin 7 → F) := by
  rw [apPrimePsiCircuit, algCircuitSubstitute_eval]
  let env : Fin 7 → AlgCircuit F (gapPCSQueryCount n h) :=
    Fin.cons (AlgCircuit.const (MvPolynomial.eval x That))
      (Fin.snoc (fun j : Fin 5 => queryVar n h (Sum.inr (Sum.inl j.castSucc)))
        (AlgCircuit.const (MvPolynomial.eval x rhoLastHat)))
  have hfun :
      (fun k : Fin 7 => (env k).eval (fun i => w ((queryIdxEquiv n h).symm i))) =
        (Fin.cons (MvPolynomial.eval x That)
          (Fin.snoc (fun j : Fin 5 => w (Sum.inr (Sum.inl j.castSucc)))
            (MvPolynomial.eval x rhoLastHat)) : Fin 7 → F) := by
    funext k
    refine Fin.cases ?_ ?_ k
    · simp [env, AlgCircuit.eval]
    · intro i
      induction i using Fin.lastCases with
      | last =>
          change (AlgCircuit.const (MvPolynomial.eval x rhoLastHat)).eval
            (fun i => w ((queryIdxEquiv n h).symm i)) = MvPolynomial.eval x rhoLastHat
          rfl
      | cast j => simp [env]
  change psiCircuit.eval (fun k => (env k).eval
    (fun i => w ((queryIdxEquiv n h).symm i))) = _
  rw [hfun]

omit [Fintype F] [DecidableEq F] in
theorem size_apPrimePsiCircuit_le (n h : ℕ) (That : MvPolynomial (Fin n) F)
    (psiCircuit : AlgCircuit F 7) (rhoLastHat : MvPolynomial (Fin n) F)
    (x : Fin n → F) :
    (apPrimePsiCircuit n h That psiCircuit rhoLastHat x).size ≤
      psiCircuit.size := by
  let env : Fin 7 → AlgCircuit F (gapPCSQueryCount n h) :=
    Fin.cons (.const (MvPolynomial.eval x That))
      (Fin.snoc (fun j : Fin 5 => queryVar n h (Sum.inr (Sum.inl j.castSucc)))
        (.const (MvPolynomial.eval x rhoLastHat)))
  have henv : ∀ k, (env k).size ≤ 1 := by
    intro k
    refine Fin.cases ?_ ?_ k
    · simp [env, AlgCircuit.size]
    · intro i
      induction i using Fin.lastCases with
      | last =>
          change (AlgCircuit.const (MvPolynomial.eval x rhoLastHat)).size ≤ 1
          rfl
      | cast j => simp [env]
  have h := algCircuitSubstitute_size_le env psiCircuit 1 (by omega) henv
  simpa only [apPrimePsiCircuit, Nat.mul_one] using h

/-- The `AP'` evolution constraint at `x` on queried values `w`: the last slice value is `0`, the
first rule's output is `psiHat` of the queried arguments, and each later slice value is the
weighted power sum of the queried values in that coordinate. -/
def APPrimeConstraintHolds (n h : ℕ) (That : MvPolynomial (Fin n) F)
    (psiHat : MvPolynomial (Fin 7) F) (rhoLastHat : MvPolynomial (Fin n) F)
    (x : Fin n → F) (w : QueryIdx n h → F) : Prop :=
  w (Sum.inl (Fin.last (n + 1))) = 0 ∧
    ∀ i : Fin (n + 1), w (Sum.inl i.succ) =
      Fin.cases (motive := fun _ : Fin (n + 1) => F)
        (MvPolynomial.eval
          (Fin.cons (MvPolynomial.eval x That)
            (Fin.snoc (fun j : Fin 5 => w (Sum.inr (Sum.inl j.castSucc)))
              (MvPolynomial.eval x rhoLastHat)) : Fin 7 → F) psiHat)
        (fun j : Fin n =>
          ∑ l : Fin h, w (Sum.inr (Sum.inr (Sum.inl (j, l)))) * x j ^ ((l : ℕ) + 1))
        i

/-- The `i`-th evolution residual of the `AP'` constraint at `x`: the queried value of slice
`i + 1` minus the rule's output on the queried values (the `psi` circuit for `i = 0`, the weighted
power sum `ampSumCircuit` otherwise). -/
def apPrimeResidStep (n h : ℕ) (That : MvPolynomial (Fin n) F)
    (psiCircuit : AlgCircuit F 7) (rhoLastHat : MvPolynomial (Fin n) F)
    (x : Fin n → F) (i : Fin (n + 1)) : AlgCircuit F (gapPCSQueryCount n h) :=
  .add (queryVar n h (Sum.inl i.succ))
    (.mul (.const (-1))
      (Fin.cases (motive := fun _ : Fin (n + 1) => AlgCircuit F (gapPCSQueryCount n h))
        (apPrimePsiCircuit n h That psiCircuit rhoLastHat x)
        (fun j : Fin n => ampSumCircuit n h x j (List.finRange h)) i))

/-- The residuals of the `AP'` constraint at `x`: the queried value of the last slice, followed by
the `n + 1` evolution residuals `apPrimeResidStep`. The constraint holds when all of them vanish. -/
def apPrimeConstraintResiduals (n h : ℕ) (That : MvPolynomial (Fin n) F)
    (psiCircuit : AlgCircuit F 7) (rhoLastHat : MvPolynomial (Fin n) F)
    (x : Fin n → F) : List (AlgCircuit F (gapPCSQueryCount n h)) :=
  queryVar n h (Sum.inl (Fin.last (n + 1))) ::
    (List.finRange (n + 1)).map (apPrimeResidStep n h That psiCircuit rhoLastHat x)

/-- The Gap-PCS constraint circuit of an `AP'` instance at `x`: `1 - allZeroCircuit` of the
residuals `apPrimeConstraintResiduals`, which evaluates to `0` exactly when all of them vanish. -/
def apPrimeGapPCSConstraintCircuit (n h : ℕ) (That : MvPolynomial (Fin n) F)
    (psiCircuit : AlgCircuit F 7) (rhoLastHat : MvPolynomial (Fin n) F)
    (x : Fin n → F) : AlgCircuit F (gapPCSQueryCount n h) :=
  .add (.const 1)
    (.mul (.const (-1))
      (allZeroCircuit (gapPCSQueryCount n h) (Fintype.card F)
        (apPrimeConstraintResiduals n h That psiCircuit rhoLastHat x)))

omit [Fintype F] [DecidableEq F] in
theorem eval_apPrimeResidStep (n h : ℕ) (That : MvPolynomial (Fin n) F)
    (psiHat : MvPolynomial (Fin 7) F) (psiCircuit : AlgCircuit F 7)
    (rhoLastHat : MvPolynomial (Fin n) F)
    (hψ : ∀ z, psiCircuit.eval z = MvPolynomial.eval z psiHat)
    (x : Fin n → F) (w : QueryIdx n h → F) (i : Fin (n + 1)) :
    (apPrimeResidStep n h That psiCircuit rhoLastHat x i).eval
        (fun k => w ((queryIdxEquiv n h).symm k)) = 0 ↔
      w (Sum.inl i.succ) =
        Fin.cases (motive := fun _ : Fin (n + 1) => F)
          (MvPolynomial.eval
            (Fin.cons (MvPolynomial.eval x That)
              (Fin.snoc (fun j : Fin 5 => w (Sum.inr (Sum.inl j.castSucc)))
                (MvPolynomial.eval x rhoLastHat)) : Fin 7 → F) psiHat)
          (fun j : Fin n =>
            ∑ l : Fin h, w (Sum.inr (Sum.inr (Sum.inl (j, l)))) * x j ^ ((l : ℕ) + 1))
          i := by
  have key : (apPrimeResidStep n h That psiCircuit rhoLastHat x i).eval
      (fun k => w ((queryIdxEquiv n h).symm k)) =
      w (Sum.inl i.succ) -
        Fin.cases (motive := fun _ : Fin (n + 1) => F)
          (MvPolynomial.eval
            (Fin.cons (MvPolynomial.eval x That)
              (Fin.snoc (fun j : Fin 5 => w (Sum.inr (Sum.inl j.castSucc)))
                (MvPolynomial.eval x rhoLastHat)) : Fin 7 → F) psiHat)
          (fun j : Fin n =>
            ∑ l : Fin h, w (Sum.inr (Sum.inr (Sum.inl (j, l)))) * x j ^ ((l : ℕ) + 1))
          i := by
    refine Fin.cases ?_ ?_ i
    · simp only [apPrimeResidStep, AlgCircuit.eval, Fin.cases_zero, eval_queryVar,
        eval_apPrimePsiCircuit]
      rw [hψ]
      ring
    · intro j
      simp only [apPrimeResidStep, AlgCircuit.eval, Fin.cases_succ, eval_queryVar,
        eval_ampSumCircuit]
      rw [← Fin.sum_univ_def]
      ring
  rw [key, sub_eq_zero]

theorem eval_apPrimeGapPCSConstraintCircuit (n h : ℕ) (That : MvPolynomial (Fin n) F)
    (psiHat : MvPolynomial (Fin 7) F) (psiCircuit : AlgCircuit F 7)
    (rhoLastHat : MvPolynomial (Fin n) F)
    (hψ : ∀ z, psiCircuit.eval z = MvPolynomial.eval z psiHat)
    (x : Fin n → F) (w : QueryIdx n h → F) :
    (apPrimeGapPCSConstraintCircuit n h That psiCircuit rhoLastHat x).eval
        (fun i => w ((queryIdxEquiv n h).symm i)) = 0 ↔
      APPrimeConstraintHolds n h That psiHat rhoLastHat x w := by
  set val : Fin (gapPCSQueryCount n h) → F := fun i => w ((queryIdxEquiv n h).symm i)
  have hall : (∀ c ∈ apPrimeConstraintResiduals n h That psiCircuit rhoLastHat x,
      c.eval val = 0) ↔ APPrimeConstraintHolds n h That psiHat rhoLastHat x w := by
    constructor
    · intro hc
      refine ⟨?_, fun i => ?_⟩
      · have h0 := hc (queryVar n h (Sum.inl (Fin.last (n + 1))))
          (by simp [apPrimeConstraintResiduals])
        simpa [val] using h0
      · exact (eval_apPrimeResidStep n h That psiHat psiCircuit rhoLastHat hψ x w i).1
          (hc _ (by simp [apPrimeConstraintResiduals]))
    · rintro ⟨h0, hstep⟩ c hc
      simp only [apPrimeConstraintResiduals, List.mem_cons, List.mem_map] at hc
      rcases hc with rfl | ⟨i, _, rfl⟩
      · simpa [val] using h0
      · exact (eval_apPrimeResidStep n h That psiHat psiCircuit rhoLastHat hψ x w i).2
          (hstep i)
  rw [apPrimeGapPCSConstraintCircuit, AlgCircuit.eval, AlgCircuit.eval, AlgCircuit.eval,
    AlgCircuit.eval, eval_allZeroCircuit, ← hall]
  by_cases hc : ∀ c ∈ apPrimeConstraintResiduals n h That psiCircuit rhoLastHat x,
      c.eval val = 0
  · rw [ite_eq_left hc]
    simpa using hc
  · rw [ite_eq_right hc]
    simpa using hc

omit [Fintype F] [DecidableEq F] in
theorem size_apPrimeResidStep_le (n h : ℕ) (That : MvPolynomial (Fin n) F)
    (psiCircuit : AlgCircuit F 7) (rhoLastHat : MvPolynomial (Fin n) F)
    (x : Fin n → F) (spsi : ℕ)
    (hpsi : (apPrimePsiCircuit n h That psiCircuit rhoLastHat x).size ≤ spsi)
    (i : Fin (n + 1)) :
    (apPrimeResidStep n h That psiCircuit rhoLastHat x i).size ≤ spsi + 4 * h + 5 := by
  refine Fin.cases ?_ ?_ i
  · simp only [apPrimeResidStep, AlgCircuit.size, size_queryVar, Fin.cases_zero]
    omega
  · intro j
    simp only [apPrimeResidStep, AlgCircuit.size, size_queryVar, Fin.cases_succ,
      size_ampSumCircuit, List.length_finRange]
    omega

omit [DecidableEq F] in
theorem size_apPrimeGapPCSConstraintCircuit_le (n h : ℕ) (That : MvPolynomial (Fin n) F)
    (psiCircuit : AlgCircuit F 7) (rhoLastHat : MvPolynomial (Fin n) F)
    (x : Fin n → F) (spsi : ℕ) (hsource : psiCircuit.size ≤ spsi) :
    (apPrimeGapPCSConstraintCircuit n h That psiCircuit rhoLastHat x).size ≤
      gapPCSCircuitSizeBound n h (Fintype.card F)
        spsi := by
  have hpsi : (apPrimePsiCircuit n h That psiCircuit rhoLastHat x).size ≤ spsi :=
    (size_apPrimePsiCircuit_le n h That psiCircuit rhoLastHat x).trans hsource
  have hres : ∀ c ∈ apPrimeConstraintResiduals n h That psiCircuit rhoLastHat x,
      c.size ≤ spsi + 4 * h + 5 := by
    intro c hc
    simp only [apPrimeConstraintResiduals, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | ⟨i, _, rfl⟩
    · simp only [size_queryVar]; omega
    · exact size_apPrimeResidStep_le n h That psiCircuit rhoLastHat x spsi hpsi i
  have hlen : (apPrimeConstraintResiduals n h That psiCircuit rhoLastHat x).length = n + 2 := by
    simp [apPrimeConstraintResiduals]
  have hall := size_allZeroCircuit_le (F := F) (gapPCSQueryCount n h) (Fintype.card F)
    (apPrimeConstraintResiduals n h That psiCircuit rhoLastHat x) (spsi + 4 * h + 5) hres
  rw [hlen] at hall
  simp only [apPrimeGapPCSConstraintCircuit, AlgCircuit.size, gapPCSCircuitSizeBound]
  have hexp : (n + 2) * (spsi + 4 * h + 5 + 5 * Nat.log 2 (Fintype.card F - 1) + 11)
      = (n + 2) * (spsi + 4 * h + 5 * Nat.log 2 (Fintype.card F - 1) + 16) := by
    ring
  omega

/-! ## The direct constraint on slices of a bundled polynomial -/

section DirectConstraint

variable {H : Type*} [Field H] [Fintype H] {m : ℕ}

/-- The five `AP'` query maps, extended by an unused sixth map (the zero matrix) to the six maps
that the Gap-PCS query-point enumeration expects. -/
def apPrimeQueryRhoHat (ι : H →+* F) (I : APPrimeInstance H m) :
    Fin 6 → Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  Fin.lastCases 0 (apPrimePaddedRhoHat ι I)

omit [Fintype F] [DecidableEq F] in
@[simp] theorem apPrimeQueryRhoHat_castSucc (ι : H →+* F) (I : APPrimeInstance H m)
    (j : Fin 5) :
    apPrimeQueryRhoHat ι I j.castSucc = apPrimePaddedRhoHat ι I j := by
  simp [apPrimeQueryRhoHat]

/-- The `AP'` polynomial-evolution constraint at one point `x` of `F^(m+1)`: the last slice of the
bundled polynomial `p` vanishes at `x`, and each slice is the rule `apPrimeRules` applied to the
previous one. -/
def APPrimePEConstraintAt (ι : H →+* F) (I : APPrimeInstance H m)
    (fs : Fin (m + 3) → F) (p : MvPolynomial (Fin (m + 2)) F)
    (x : Fin (m + 1) → F)
    (enum : Fin (gridOf ι).card ≃ gridOf ι := gridEnum ι) : Prop :=
  MvPolynomial.eval x (peSlice fs p (m + 2)) = 0 ∧
    ∀ i : Fin (m + 2), MvPolynomial.eval x (peSlice fs p ((i : ℕ) + 1)) =
      MvPolynomial.eval x (apPrimeRules ι I enum i (peSlice fs p (i : ℕ)))

omit [Fintype F] in
/-- The `AP'` constraint on queried values holds exactly when the paper's evolution constraint
holds on the slices of the bundled polynomial. -/
theorem apPrimeConstraintHolds_iff (ι : H →+* F) (I : APPrimeInstance H m)
    (fs : Fin (m + 3) → F) (p : MvPolynomial (Fin (m + 2)) F)
    (x : Fin (m + 1) → F) (w : QueryIdx (m + 1) (gridOf ι).card → F)
    (enum : Fin (gridOf ι).card ≃ gridOf ι := gridEnum ι)
    (hw : ∀ a, w a = MvPolynomial.eval
      (queryPoint (m + 1) (gridOf ι).card fs (fun l => (enum l : F))
        (apPrimeQueryRhoHat ι I) x a) p) :
    APPrimeConstraintHolds (m + 1) (gridOf ι).card (apPrimeThat ι I)
        (apPrimePsiHat ι I) (apPrimeRhoLastHat ι I) x w
      ↔ APPrimePEConstraintAt ι I fs p x enum := by
  have hnode : ∀ (i : Fin (m + 3)) (y : Fin (m + 1) → F),
      MvPolynomial.eval (Fin.cons (fs i) y) p =
        MvPolynomial.eval y (peSlice fs p (i : ℕ)) := by
    intro i y
    rw [peSlice, fsNat_coe, eval_sliceCoord]
  have hA : w (Sum.inl (Fin.last (m + 2))) =
      MvPolynomial.eval x (peSlice fs p (m + 2)) := by
    rw [hw]
    exact hnode (Fin.last (m + 2)) x
  have hB : ∀ i : Fin (m + 2), w (Sum.inl i.succ) =
      MvPolynomial.eval x (peSlice fs p ((i : ℕ) + 1)) := by
    intro i
    rw [hw]
    exact hnode i.succ x
  have hC : ∀ i : Fin (m + 2),
      (Fin.cases (motive := fun _ : Fin (m + 2) => F)
        (MvPolynomial.eval
          (Fin.cons (MvPolynomial.eval x (apPrimeThat ι I))
            (Fin.snoc (fun j : Fin 5 => w (Sum.inr (Sum.inl j.castSucc)))
              (MvPolynomial.eval x (apPrimeRhoLastHat ι I))) : Fin 7 → F)
          (apPrimePsiHat ι I))
        (fun j : Fin (m + 1) => ∑ l : Fin (gridOf ι).card,
          w (Sum.inr (Sum.inr (Sum.inl (j, l)))) * x j ^ ((l : ℕ) + 1)) i) =
        MvPolynomial.eval x (apPrimeRules ι I enum i (peSlice fs p (i : ℕ))) := by
    intro i
    refine Fin.cases ?_ ?_ i
    · have hfun :
        (Fin.cons (MvPolynomial.eval x (apPrimeThat ι I))
          (Fin.snoc (fun j : Fin 5 => w (Sum.inr (Sum.inl j.castSucc)))
            (MvPolynomial.eval x (apPrimeRhoLastHat ι I))) : Fin 7 → F) =
        (Fin.cons (MvPolynomial.eval x (apPrimeThat ι I))
          (Fin.snoc (fun j : Fin 5 => MvPolynomial.eval
              ((apPrimePaddedRhoHat ι I j).mulVec x) (peSlice fs p 0))
            (MvPolynomial.eval x (apPrimeRhoLastHat ι I))) : Fin 7 → F) := by
          funext k
          refine Fin.cases ?_ ?_ k
          · simp
          · intro j
            induction j using Fin.lastCases with
            | last => simp only [Fin.cons_succ, Fin.snoc_last]
            | cast j =>
                simp only [Fin.cons_succ, Fin.snoc_castSucc]
                rw [hw]
                simpa [queryPoint] using
                  (hnode 0 ((apPrimePaddedRhoHat ι I j).mulVec x))
      rw [Fin.cases_zero, hfun, show ((0 : Fin (m + 2)) : ℕ) = 0 from rfl,
        apPrimeRules_zero (enum := enum), eval_ruleOnePrime]
    · intro j
      rw [Fin.cases_succ, show ((j.succ : Fin (m + 2)) : ℕ) = (j : ℕ) + 1 from rfl,
        apPrimeRules_succ (enum := enum), eval_zeroAmplifyRule]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hw]
      exact congrArg (fun z : F => z * x j ^ ((l : ℕ) + 1)) (hnode j.castSucc.succ _)
  constructor
  · rintro ⟨h0, hstep⟩
    refine ⟨?_, fun i => ?_⟩
    · rw [← hA]
      exact h0
    · rw [← hB i, ← hC i]
      exact hstep i
  · rintro ⟨h0, hstep⟩
    refine ⟨?_, fun i => ?_⟩
    · rw [hA]
      exact h0
    · rw [hB i, hC i]
      exact hstep i

omit [Fintype F] [DecidableEq F] in
/-- Every exponent in the `AP'` constraint polynomial is bounded by its declared
degree. -/
theorem exponent_apPrimePsiHat_le (ι : H →+* F) (I : APPrimeInstance H m)
    {d : Fin 7 →₀ ℕ} (hd : d ∈ (apPrimePsiHat ι I).support) (i : Fin 7) :
    d i ≤ I.psiDeg :=
  ((MvPolynomial.monomial_le_degreeOf i hd).trans
    (MvPolynomial.degreeOf_le_totalDegree _ i)).trans (totalDegree_apPrimePsiHat_le ι I)

/-- The circuit-size bound of the Gap-PCS instance `apPrimeGapPCSInstance`. -/
def apPrimeGapPCSSize (ι : H →+* F) (I : APPrimeInstance H m) : ℕ :=
  gapPCSCircuitSizeBound (m + 1) (gridOf ι).card (Fintype.card F)
    ((apPrimePsiHat ι I).support.card * (7 * (2 * I.psiDeg + 2) + 4) + 1)

/-- The Gap-PCS instance of an `AP'` instance.  Its polynomial dimension is `m+2`,
and it has one constraint for every point of `F^(m+1)`. -/
def apPrimeGapPCSInstance (ι : H →+* F) (I : APPrimeInstance H m)
    (fs : Fin (m + 3) → F)
    (pointIndex : (Fin (m + 1) → F) ≃ Fin (Fintype.card F ^ (m + 1)))
    (enum : Fin (gridOf ι).card ≃ gridOf ι := gridEnum ι) :
    GapPCSInstance F (m + 2) (gapPCSQueryCount (m + 1) (gridOf ι).card)
      (apPrimeGapPCSSize ι I) (Fintype.card F ^ (m + 1)) where
  A j := apPrimeGapPCSConstraintCircuit (m + 1) (gridOf ι).card
    (apPrimeThat ι I)
    (polyCircuitIn (apPrimePsiHat ι I) (fun k => AlgCircuit.var k))
    (apPrimeRhoLastHat ι I)
    (pointIndex.symm j)
  A_size_le j := size_apPrimeGapPCSConstraintCircuit_le _ _ _ _ _ _
    ((apPrimePsiHat ι I).support.card * (7 * (2 * I.psiDeg + 2) + 4) + 1)
    (size_polyCircuitIn_le (apPrimePsiHat ι I) (fun k => by
      simp [AlgCircuit.size]) I.psiDeg
      (fun d hd i => exponent_apPrimePsiHat_le ι I hd i))
  x j := constraintQueryPoints (m + 1) (gridOf ι).card fs (fun l => (enum l : F))
    (apPrimeQueryRhoHat ι I) (pointIndex.symm j)

theorem apPrimeSatisfiesAt_iff (ι : H →+* F) (I : APPrimeInstance H m)
    (fs : Fin (m + 3) → F)
    (pointIndex : (Fin (m + 1) → F) ≃ Fin (Fintype.card F ^ (m + 1)))
    (enum : Fin (gridOf ι).card ≃ gridOf ι := gridEnum ι)
    (p : MvPolynomial (Fin (m + 2)) F)
    (j : Fin (Fintype.card F ^ (m + 1))) :
    (apPrimeGapPCSInstance ι I fs pointIndex enum).SatisfiesAt p j ↔
      APPrimePEConstraintAt ι I fs p (pointIndex.symm j) enum := by
  refine Iff.trans ?_ (apPrimeConstraintHolds_iff ι I fs p
    (pointIndex.symm j) _ enum (fun a => rfl))
  exact eval_apPrimeGapPCSConstraintCircuit (m + 1) (gridOf ι).card
    (apPrimeThat ι I) (apPrimePsiHat ι I)
    (polyCircuitIn (apPrimePsiHat ι I) (fun k => AlgCircuit.var k))
    (apPrimeRhoLastHat ι I)
    (by intro z; simp [eval_polyCircuitIn, AlgCircuit.eval])
    (pointIndex.symm j)
    (fun a => MvPolynomial.eval
      (queryPoint (m + 1) (gridOf ι).card fs (fun l => (enum l : F))
        (apPrimeQueryRhoHat ι I) (pointIndex.symm j) a) p)

theorem apPrimeSatisfiedFraction_eq (ι : H →+* F) (I : APPrimeInstance H m)
    (fs : Fin (m + 3) → F)
    (pointIndex : (Fin (m + 1) → F) ≃ Fin (Fintype.card F ^ (m + 1)))
    (enum : Fin (gridOf ι).card ≃ gridOf ι := gridEnum ι)
    (p : MvPolynomial (Fin (m + 2)) F) :
    (apPrimeGapPCSInstance ι I fs pointIndex enum).satisfiedFraction p =
      Probability.eventProb (fun x : Fin (m + 1) → F => APPrimePEConstraintAt ι I fs p x enum) := by
  refine (Probability.eventProb_equiv pointIndex
    (fun x => APPrimePEConstraintAt ι I fs p x enum)
    ((apPrimeGapPCSInstance ι I fs pointIndex enum).SatisfiesAt p) fun x => ?_).symm
  rw [apPrimeSatisfiesAt_iff (enum := enum), Equiv.symm_apply_apply]

/-! ## Proposition 30 for `AP'` -/

/-- The degree `(psiDeg + 1)(m + 1)|H| + (m + 2)` of the bundled `AP'` evolution polynomial. -/
def apPrimeBundleDegree (I : APPrimeInstance H m) : ℕ :=
  (I.psiDeg + 1) * (m + 1) * Fintype.card H + (m + 2)

/-- Completeness half of Proposition 30 for `AP'`: if `I` accepts and
`(psiDeg + 1)(m + 1)|H| < |F|`, the Gap-PCS instance is a YES instance at degree
`apPrimeBundleDegree I`. -/
theorem apPrimeProp30_completeness (ι : H →+* F) (I : APPrimeInstance H m)
    (fs : Fin (m + 3) → F)
    (pointIndex : (Fin (m + 1) → F) ≃ Fin (Fintype.card F ^ (m + 1)))
    (hfs : Function.Injective fs)
    (hq : (I.psiDeg + 1) * (m + 1) * Fintype.card H < Fintype.card F)
    (hI : I.Accepts)
    (enum : Fin (gridOf ι).card ≃ gridOf ι := gridEnum ι) :
    (apPrimeGapPCSInstance ι I fs pointIndex enum).IsYes (apPrimeBundleDegree I) := by
  obtain ⟨p₀, hdeg, hall, hzero⟩ := apPrimeProp27_completeness ι I hq hI enum
  set D := (I.psiDeg + 1) * (m + 1) * Fintype.card H with hD
  set pf : Fin (m + 3) → MvPolynomial (Fin (m + 1)) F :=
    fun i => peIterate (apPrimeRules ι I enum) p₀ (i : ℕ) with hpfdef
  have hpf : ∀ i : Fin (m + 3), (pf i).totalDegree ≤ D := by
    intro i
    by_cases hi : (i : ℕ) = 0
    · have h0 : pf i = p₀ := by simp [hpfdef, hi]
      rw [h0]
      refine hdeg.trans ?_
      have hmul := Nat.mul_le_mul_right ((m + 1) * Fintype.card H)
        (show 1 ≤ I.psiDeg + 1 by omega)
      simpa [hD, Nat.mul_assoc] using hmul
    · obtain ⟨k, hk⟩ : ∃ k, (i : ℕ) = k + 1 := ⟨(i : ℕ) - 1, by omega⟩
      have hkmax : k ≤ m + 1 := by omega
      simpa [hpfdef, hk, hD] using hall k hkmax
  refine ⟨bundlePolynomials (m + 1) fs pf,
    totalDegree_bundlePolynomials_le fs pf D hpf, fun j => ?_⟩
  rw [apPrimeSatisfiesAt_iff (enum := enum)]
  have hslice : ∀ i : Fin (m + 3),
      peSlice fs (bundlePolynomials (m + 1) fs pf) (i : ℕ) = pf i :=
    fun i => peSlice_bundlePolynomials fs hfs pf i
  refine ⟨?_, fun i => ?_⟩
  · have h := hslice (Fin.last (m + 2))
    rw [show ((Fin.last (m + 2) : Fin (m + 3)) : ℕ) = m + 2 from rfl] at h
    rw [h]
    have hz : pf (Fin.last (m + 2)) = 0 := by
      simpa [hpfdef,
        show ((Fin.last (m + 2) : Fin (m + 3)) : ℕ) = m + 2 from rfl] using hzero
    rw [hz]
    simp
  · have h1 := hslice i.succ
    have h2 := hslice i.castSucc
    rw [show ((i.succ : Fin (m + 3)) : ℕ) = (i : ℕ) + 1 from rfl] at h1
    rw [show ((i.castSucc : Fin (m + 3)) : ℕ) = (i : ℕ) from rfl] at h2
    rw [h1, h2]
    have hstep : pf i.succ = apPrimeRules ι I enum i (pf i.castSucc) := by
      have := peIterate_succ (apPrimeRules ι I enum) p₀ i.isLt
      simpa [hpfdef, show ((i.succ : Fin (m + 3)) : ℕ) = (i : ℕ) + 1 from rfl,
        show ((i.castSucc : Fin (m + 3)) : ℕ) = (i : ℕ) from rfl] using this
    rw [hstep]

/-- Soundness half of Proposition 30 for `AP'`: if a polynomial of total degree at most `d`, with
`(m + 1)|H| ≤ d`, satisfies more than an `ε` fraction of the Gap-PCS constraints, where
`apPrimeUniformThreshold I d / |F| ≤ ε`, then `I` accepts over `F` (`I.AcceptsOver ι`). -/
theorem apPrimeProp30_soundness (ι : H →+* F) (I : APPrimeInstance H m)
    (fs : Fin (m + 3) → F)
    (pointIndex : (Fin (m + 1) → F) ≃ Fin (Fintype.card F ^ (m + 1)))
    (hHF : Fintype.card H < Fintype.card F)
    (d : ℕ) (hmh : (m + 1) * Fintype.card H ≤ d) (ε : ℝ)
    (hε : ((apPrimeUniformThreshold I d : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (p : MvPolynomial (Fin (m + 2)) F) (hp : p.totalDegree ≤ d)
    (enum : Fin (gridOf ι).card ≃ gridOf ι := gridEnum ι)
    (hsat : ε < (apPrimeGapPCSInstance ι I fs pointIndex enum).satisfiedFraction p) :
    I.AcceptsOver ι := by
  rw [apPrimeSatisfiedFraction_eq (enum := enum)] at hsat
  refine apPrimeProp27_soundness_uniform ι I hHF d hmh (peSlice fs p)
    (fun k _ => (totalDegree_peSlice_le fs p k).trans hp) enum (fun i => ?_) ?_
  · exact lt_of_le_of_lt hε
      (lt_of_lt_of_le hsat (Probability.eventProb_mono fun x hx => hx.2 i))
  · exact lt_of_le_of_lt hε
      (lt_of_lt_of_le hsat (Probability.eventProb_mono fun x hx => hx.1))

/-! ## Lemma 29 for `AP'` -/

/-- Lemma 29 for `AP'`: an `AP'` instance reduces to Gap-PCS with degree, query count and circuit
size at most `b`; acceptance gives a YES instance and non-acceptance over `F` a NO instance with
soundness `ε`. The reduction does not pass through `AP`, since the paper's reduction from `AP'` to
`AP` does not hold; see `PCP.HarshaSudan.AP.Basic`. -/
theorem apPrimeInstance_reduces_to_gapPCS (ι : H →+* F) (I : APPrimeInstance H m)
    (fs : Fin (m + 3) → F)
    (pointIndex : (Fin (m + 1) → F) ≃ Fin (Fintype.card F ^ (m + 1)))
    (hfs : Function.Injective fs)
    (hq : (I.psiDeg + 1) * (m + 1) * Fintype.card H < Fintype.card F)
    (b : ℕ) (ε : ℝ) (hdb : apPrimeBundleDegree I ≤ b)
    (hkb : gapPCSQueryCount (m + 1) (Fintype.card H) ≤ b)
    (hsb : apPrimeGapPCSSize ι I ≤ b)
    (hεq : ((apPrimeUniformThreshold I (apPrimeBundleDegree I) : ℕ) : ℝ) /
      (Fintype.card F : ℝ) ≤ ε)
    (enum : Fin (gridOf ι).card ≃ gridOf ι := gridEnum ι) :
    0 < apPrimeBundleDegree I ∧
      apPrimeBundleDegree I ≤ b ∧
      gapPCSQueryCount (m + 1) (gridOf ι).card ≤ b ∧
      apPrimeGapPCSSize ι I ≤ b ∧
      (I.Accepts →
        (apPrimeGapPCSInstance ι I fs pointIndex enum).IsYes (apPrimeBundleDegree I)) ∧
      (¬ I.AcceptsOver ι →
        (apPrimeGapPCSInstance ι I fs pointIndex enum).IsNo (apPrimeBundleDegree I) ε) := by
  have hHF : Fintype.card H < Fintype.card F := by
    refine lt_of_le_of_lt ?_ hq
    exact Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨?_, hdb, ?_, hsb, ?_, ?_⟩
  · simp [apPrimeBundleDegree]
  · rw [card_gridOf]
    exact hkb
  · exact fun hI => apPrimeProp30_completeness ι I fs pointIndex hfs hq hI enum
  · intro hno p hp
    by_contra hgt
    push Not at hgt
    exact hno (apPrimeProp30_soundness ι I fs pointIndex hHF (apPrimeBundleDegree I) (by
      have hmul := Nat.mul_le_mul_right ((m + 1) * Fintype.card H)
        (show 1 ≤ I.psiDeg + 1 by omega)
      have hbase : (m + 1) * Fintype.card H ≤
          (I.psiDeg + 1) * ((m + 1) * Fintype.card H) := by
        simpa using hmul
      have hfinal : (I.psiDeg + 1) * ((m + 1) * Fintype.card H) ≤
          apPrimeBundleDegree I := by
        rw [apPrimeBundleDegree, Nat.mul_assoc]
        omega
      exact hbase.trans hfinal) ε hεq p hp enum hgt)

/-- Lemma 29 for the color instance `colorAPPrimeInstance` of Proposition 23. Here the soundness
conclusion is acceptance of the instance over `H` itself, not only over `F`: the tag-3 selector
branch forces every extension-valued assignment value to be an embedded color. -/
theorem colorAPPrimeInstance_reduces_to_gapPCS
    {P : DeBruijnColorProblem} {mm : ℕ} [DecidableEq H] (ι : H →+* F)
    (tag : Fin 4 → H) (htag : Function.Injective tag) (CA : ColorArithmetization P H)
    (TH : (Fin (mm + 1) → H) → H) (α : H) (L : ℕ)
    (fs : Fin (mm + 4) → F)
    (pointIndex : (Fin (mm + 2) → F) ≃ Fin (Fintype.card F ^ (mm + 2)))
    (hfs : Function.Injective fs)
    (hq : (CA.deg + 5) * (mm + 2) * Fintype.card H < Fintype.card F)
    (b : ℕ) (ε : ℝ)
    (hdb : apPrimeBundleDegree (colorAPPrimeInstance TH tag CA α L) ≤ b)
    (hkb : gapPCSQueryCount (mm + 2) (Fintype.card H) ≤ b)
    (hsb : apPrimeGapPCSSize ι (colorAPPrimeInstance TH tag CA α L) ≤ b)
    (hεq : ((apPrimeUniformThreshold (colorAPPrimeInstance TH tag CA α L)
        (apPrimeBundleDegree (colorAPPrimeInstance TH tag CA α L)) : ℕ) : ℝ) /
      (Fintype.card F : ℝ) ≤ ε)
    (enum : Fin (gridOf ι).card ≃ gridOf ι := gridEnum ι) :
    let I := colorAPPrimeInstance TH tag CA α L
    0 < apPrimeBundleDegree I ∧
      apPrimeBundleDegree I ≤ b ∧
      gapPCSQueryCount (mm + 2) (gridOf ι).card ≤ b ∧
      apPrimeGapPCSSize ι I ≤ b ∧
      (I.Accepts → (apPrimeGapPCSInstance ι I fs pointIndex enum).IsYes
        (apPrimeBundleDegree I)) ∧
      (¬ I.Accepts → (apPrimeGapPCSInstance ι I fs pointIndex enum).IsNo
        (apPrimeBundleDegree I) ε) := by
  let I := colorAPPrimeInstance TH tag CA α L
  have hqI : (I.psiDeg + 1) * ((mm + 1) + 1) * Fintype.card H < Fintype.card F := by
    simpa [I, colorAPPrimeInstance, Nat.add_assoc] using hq
  obtain ⟨hdpos, hd, hk, hs, hyes, hno⟩ :=
    apPrimeInstance_reduces_to_gapPCS ι I fs pointIndex hfs hqI b ε hdb hkb hsb hεq enum
  refine ⟨hdpos, hd, hk, hs, hyes, ?_⟩
  intro hreject
  apply hno
  intro hover
  exact hreject (colorAPPrimeInstance_accepts_of_acceptsOver ι tag htag CA TH α L hover)

/-! ## Lemma 10 at explicit parameters -/

/-- Lemma 10 with the Frontier 3SAT rule table. -/
theorem exists_frontierGapPCS_reduction :
    ∀ n : ℕ, 2 ≤ n → ∀ phi : PCP.SizedThreeSAT n,
        ∀ (mm k : ℕ) (_ : NeZero mm) (_ : NeZero k) (_ : NeZero (mm * k))
          (hcapacity : 40 * n ≤ 2 ^ (mm * k)),
            ∀ p : Polynomial (ZMod 2), p.Monic → Irreducible p →
              p.natDegree = k → 5 * (mm * k) < orderOf (AdjoinRoot.root p) →
              ∀ (H : Type) [Field H] [Fintype H] [DecidableEq H],
                ∀ iotaRoot : AdjoinRoot p →+* H,
                  ∀ CA : ColorArithmetization booleanRuleColorProblem H,
                  ∀ tag : Fin 4 → H, Function.Injective tag →
                    let T := frontierThreeSATColorTable phi (mm * k) hcapacity
                    let TH := colorAPPrimeSourceTable booleanRuleColorProblem none T p H iotaRoot CA
                    (PCP.sizedThreeSATSatisfiable phi ↔
                          (colorAPPrimeInstance TH tag CA
                            (iotaRoot (AdjoinRoot.root p)) (5 * (mm * k))).Accepts) ∧
                        ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
                          ∀ iota : H →+* F, ∀ fs : Fin (mm + 4) → F,
                            ∀ pointIndex : (Fin (mm + 2) → F) ≃
                              Fin (Fintype.card F ^ (mm + 2)),
                            ∀ enum : Fin (gridOf iota).card ≃ gridOf iota,
                            Function.Injective fs → ∀ (b : ℕ) (epsilon : ℝ),
                              (CA.deg + 5) * (mm + 2) * Fintype.card H < Fintype.card F →
                              apPrimeBundleDegree (colorAPPrimeInstance TH tag CA
                                (iotaRoot (AdjoinRoot.root p)) (5 * (mm * k))) ≤ b →
                              gapPCSQueryCount (mm + 2) (Fintype.card H) ≤ b →
                              apPrimeGapPCSSize iota (colorAPPrimeInstance TH tag CA
                                (iotaRoot (AdjoinRoot.root p)) (5 * (mm * k))) ≤ b →
                              ((apPrimeUniformThreshold (colorAPPrimeInstance TH tag CA
                                  (iotaRoot (AdjoinRoot.root p)) (5 * (mm * k)))
                                (apPrimeBundleDegree (colorAPPrimeInstance TH tag CA
                                  (iotaRoot (AdjoinRoot.root p)) (5 * (mm * k)))) : ℕ) : ℝ) /
                                  (Fintype.card F : ℝ) ≤ epsilon →
                              let I := colorAPPrimeInstance TH tag CA
                                (iotaRoot (AdjoinRoot.root p)) (5 * (mm * k))
                              0 < apPrimeBundleDegree I ∧
                                apPrimeBundleDegree I ≤ b ∧
                                gapPCSQueryCount (mm + 2) (gridOf iota).card ≤ b ∧
                                apPrimeGapPCSSize iota I ≤ b ∧
                                (PCP.sizedThreeSATSatisfiable phi →
                                  (apPrimeGapPCSInstance iota I fs pointIndex enum).IsYes
                                    (apPrimeBundleDegree I)) ∧
                                (¬ PCP.sizedThreeSATSatisfiable phi →
                                  (apPrimeGapPCSInstance iota I fs pointIndex enum).IsNo
                                    (apPrimeBundleDegree I) epsilon) := by
  intro n hn phi mm k hmm hkk hmk hcapacity p hmonic hirr hpdeg hord H _ _ _ iotaRoot CA tag htag
  let : NeZero mm := hmm
  let : NeZero k := hkk
  let : NeZero (mm * k) := hmk
  have hrest := exists_frontierAPPrime_reduction n hn phi mm k hmm hkk hmk hcapacity
    p hmonic hirr hpdeg hord H iotaRoot CA tag htag
  let T := frontierThreeSATColorTable phi (mm * k) hcapacity
  let TH := colorAPPrimeSourceTable booleanRuleColorProblem none T p H iotaRoot CA
  refine ⟨hrest.2, ?_⟩
  intro F _ _ _ iota fs pointIndex enum hfs b epsilon hq hdb hkb hsb hepsilon
  obtain ⟨hdpos, hd, hk, hs, hyes, hno⟩ :=
    colorAPPrimeInstance_reduces_to_gapPCS iota tag htag CA TH
      (iotaRoot (AdjoinRoot.root p)) (5 * (mm * k)) fs pointIndex hfs hq b epsilon
      hdb hkb hsb hepsilon enum
  refine ⟨hdpos, hd, hk, hs, ?_, ?_⟩
  · exact fun hphi => hyes (hrest.2.mp hphi)
  · intro hnphi
    exact hno (fun hI => hnphi (hrest.2.mpr hI))

end DirectConstraint

end

end
end PCP.HarshaSudan
