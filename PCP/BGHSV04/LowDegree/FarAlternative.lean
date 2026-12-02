import PCP.BGHSV04.Robustness.FieldDistance
import PCP.BGHSV04.Common.AllGood.TableSelection

/-!
# The far low-degree alternative in ambient dimension one

Lemma 8.8 uses the code of evaluation tables of bounded-degree multivariate polynomials, here a
finite function code. In the two-index construction the ambient dimension is one, so a
univariate polynomial embeds into that code directly (`finOnePolynomialLift`), with no sampling
or line argument. From this the file derives the averaged distance bounds used by the
dimension-one low-degree robustness theorems: if one assignment or constraint table is
`8ε`-far from the code, then `|F| · 8ε` is at most the carrier size times the average distance
of the low-degree view to its accepting code (`lowDegreeAlternative_fullDistance_avg_ge` and its
variants over the algebraic test randomness).
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC

noncomputable section

attribute [local instance] Classical.decEq

/-- A univariate polynomial `p` viewed as a polynomial in the single variable `X 0`. -/
def finOnePolynomialLift {F : Type*} [Field F] (p : Polynomial F) :
    MvPolynomial (Fin 1) F :=
  Polynomial.eval₂ (MvPolynomial.C : F →+* MvPolynomial (Fin 1) F)
    (MvPolynomial.X 0) p

theorem finOnePolynomialLift_eval
    {F : Type*} [Field F] (p : Polynomial F) (x : Fin 1 → F) :
    MvPolynomial.eval x (finOnePolynomialLift p) = p.eval (x 0) := by
  unfold finOnePolynomialLift
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      change MvPolynomial.eval x
          (Polynomial.eval₂ (MvPolynomial.C : F →+* MvPolynomial (Fin 1) F)
            (MvPolynomial.X 0) (p + q)) = _
      rw [Polynomial.eval₂_add, map_add]
      have hp' : MvPolynomial.eval x
          (Polynomial.eval₂ (MvPolynomial.C : F →+* MvPolynomial (Fin 1) F)
            (MvPolynomial.X 0) p) = Polynomial.eval (x 0) p := by
        simpa [finOnePolynomialLift] using hp
      have hq' : MvPolynomial.eval x
          (Polynomial.eval₂ (MvPolynomial.C : F →+* MvPolynomial (Fin 1) F)
            (MvPolynomial.X 0) q) = Polynomial.eval (x 0) q := by
        simpa [finOnePolynomialLift] using hq
      rw [hp', hq', Polynomial.eval_add]
  | monomial n a =>
      change MvPolynomial.eval x
          (Polynomial.eval₂ (MvPolynomial.C : F →+* MvPolynomial (Fin 1) F)
            (MvPolynomial.X 0) (Polynomial.monomial n a)) = _
      rw [Polynomial.eval₂_monomial, map_mul, map_pow]
      simp [Polynomial.eval]

theorem finOnePolynomialLift_totalDegree_le
    {F : Type*} [Field F] (p : Polynomial F) :
    (finOnePolynomialLift p).totalDegree ≤ p.natDegree := by
  unfold finOnePolynomialLift
  conv_lhs =>
    rw [show p = ∑ n ∈ p.support, Polynomial.C (p.coeff n) * Polynomial.X ^ n by
      exact p.as_sum_support_C_mul_X_pow]
  rw [Polynomial.eval₂_finsetSum]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  refine MvPolynomial.totalDegree_finsetSum_le ?_
  intro n hn
  calc
    (MvPolynomial.C (p.coeff n) * (MvPolynomial.X (0 : Fin 1)) ^ n).totalDegree ≤
        (MvPolynomial.C (p.coeff n)).totalDegree +
          ((MvPolynomial.X (0 : Fin 1)) ^ n).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ = n := by simp [MvPolynomial.totalDegree_X_pow]
    _ ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp n hn

/-- If `g` is `8ε`-far from the evaluation tables of polynomials of total degree at most `d`,
then `g` disagrees with every univariate polynomial of degree at most `d` on at least an
`8ε` fraction of points. -/
theorem boundedMvPolynomialCode_far_implies_univariateFarness
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} {ε : ℝ} (g : (Fin 1 → F) → F)
    (hfar : (8 * ε : ℝ) ≤
      distanceToCode
        {v : (Fin 1 → F) → F |
          ∃ Q : MvPolynomial (Fin 1) F,
            Q.totalDegree ≤ d ∧
              v = fun x => MvPolynomial.eval x Q} g) :
    ∀ p : Polynomial F, p.natDegree ≤ d →
      8 * ε ≤ Probability.eventProb (fun x : Fin 1 → F =>
        g x ≠ p.eval (x 0)) := by
  intro p hp
  let q : MvPolynomial (Fin 1) F := finOnePolynomialLift p
  have hqdeg : q.totalDegree ≤ d := by
    exact (finOnePolynomialLift_totalDegree_le p).trans hp
  have hqeval : ∀ x : Fin 1 → F,
      MvPolynomial.eval x q = p.eval (x 0) := by
    intro x
    exact finOnePolynomialLift_eval p x
  have hcode : (fun x : Fin 1 → F => p.eval (x 0)) ∈
      {v : (Fin 1 → F) → F |
        ∃ Q : MvPolynomial (Fin 1) F,
          Q.totalDegree ≤ d ∧
            v = fun x => MvPolynomial.eval x Q} := by
    refine ⟨q, hqdeg, ?_⟩
    funext x
    exact (hqeval x).symm
  have hdist := distanceToCode_le (r := g) hcode
  have hrel :
      relativeDistance g (fun x : Fin 1 → F => p.eval (x 0)) =
        Probability.eventProb (fun x : Fin 1 → F => g x ≠ p.eval (x 0)) := by
    unfold relativeDistance hammingDistance
    rw [Probability.eventProb_eq_filter_card_div]
    simp
  rw [← hrel]
  exact hfar.trans hdist

set_option maxHeartbeats 2000000 in
theorem lowDegreeDimensionOne_productCode_avg_distance_ge_of_single_univariate_farness
    {F Y I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Fintype I] [DecidableEq I] [Nonempty I] [Nonempty Y]
    {d : ℕ} {ε : ℝ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (oracle : I → (Fin 1 → F) → F)
    (i₀ : I)
    (hfar : ∀ p : Polynomial F, p.natDegree ≤ d →
      8 * ε ≤ Probability.eventProb (fun x : Fin 1 → F =>
        oracle i₀ x ≠ p.eval (x 0))) :
    (8 * ε) / (Fintype.card I : ℝ) ≤
      Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
        distanceToCode
          {view : I × F → F |
            ∀ i : I, lowDegreeLineAccepts d (fun t : F => view (i, t))}
          (fun q : I × F =>
            oracle q.1 (canonicalLinePoint direction pivot line q.2))) := by
  classical
  let : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨0, by simp⟩⟩⟩
  let C : I → Set (F → F) :=
    fun _ => {v | lowDegreeLineAccepts d v}
  let productC : Set (I × F → F) :=
    {view | ∀ i : I, lowDegreeLineAccepts d (fun t : F => view (i, t))}
  let componentDistance : I →
      PCP.BGHSV04.canonicalLineCarrier (F := F) pivot → ℝ :=
    fun i line => distanceToCode (C i)
      (fun t : F => oracle i (canonicalLinePoint direction pivot line t))
  let productDistance : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot → ℝ :=
    fun line => distanceToCode productC
      (fun q : I × F => oracle q.1 (canonicalLinePoint direction pivot line q.2))
  change (8 * ε) / (Fintype.card I : ℝ) ≤ Probability.avg productDistance
  have hC : ∀ i : I, (C i).Nonempty := by
    intro i
    refine ⟨fun _ => 0, ?_⟩
    exact lowDegreeLineAccepts_zero d
  have hfixed : 8 * ε ≤ Probability.avg (componentDistance i₀) := by
    dsimp [componentDistance]
    exact lowDegreeDimensionOne_avg_distance_ge_of_univariate_farness
      direction pivot hdir (oracle i₀) hfar
  have hnonneg : ∀ i : I, 0 ≤ Probability.avg (componentDistance i) := by
    intro i
    exact Probability.avg_nonneg (fun line => distanceToCode_nonneg _ _)
  have hsum : Probability.avg (componentDistance i₀) ≤
      ∑ i : I, Probability.avg (componentDistance i) := by
    exact Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ i₀)
  have hsumlower : 8 * ε ≤ ∑ i : I, Probability.avg (componentDistance i) :=
    hfixed.trans hsum
  have hcomponent :
      (8 * ε) / (Fintype.card I : ℝ) ≤
        Probability.avg (fun i : I => Probability.avg (componentDistance i)) := by
    change (8 * ε) / (Fintype.card I : ℝ) ≤
      (∑ i : I, Probability.avg (componentDistance i)) /
        (Fintype.card I : ℝ)
    exact (div_le_div_iff_of_pos_right
      (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I))).2 hsumlower
  have hcode : productCode C = productC := by
    ext view
    simp [productCode, productC, C]
  have hprod (line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) :
      productDistance line = Probability.avg (fun i : I => componentDistance i line) := by
    dsimp [productDistance]
    rw [← hcode]
    exact distanceToCode_product_eq_avg C hC _
  calc
    (8 * ε) / (Fintype.card I : ℝ) ≤
        Probability.avg (fun i : I => Probability.avg (componentDistance i)) := hcomponent
    _ = Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
        Probability.avg (fun i : I => componentDistance i line)) := by
      exact Probability.avg_avg_comm (fun i line => componentDistance i line)
    _ = Probability.avg productDistance := by
      apply congrArg Probability.avg
      funext line
      exact (hprod line).symm

set_option maxHeartbeats 3000000 in
theorem lowDegreeDimensionOne_assignment_fullDistance_avg_ge_of_single_univariate_farness
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l : ℕ} {assignmentDegree constraintDegree : ℕ} {ε : ℝ}
    (hl : 0 < l)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (i₀ : Fin l)
    (hfar : ∀ p : Polynomial F, p.natDegree ≤ assignmentDegree →
      8 * ε ≤ Probability.eventProb (fun x : Fin 1 → F =>
        assignment i₀ x ≠ p.eval (x 0))) :
    (Fintype.card F : ℝ) * (8 * ε) ≤
      (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) *
        Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
          distanceToCode
            {view : lowDegreeQuerySlot F l 1 → F |
              algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
            (fun q : lowDegreeQuerySlot F l 1 =>
              match q with
              | Sum.inl ⟨i, t⟩ =>
                  assignment i (canonicalLinePoint direction pivot line t)
              | Sum.inr ⟨i, j, b, t⟩ =>
                  constraint i j b (canonicalLinePoint direction pivot line t))) := by
  classical
  let : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  let : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨0, by simp⟩⟩⟩
  let assignmentCode : Set (Fin l × F → F) :=
    {view | ∀ i : Fin l,
      lowDegreeLineAccepts assignmentDegree (fun t : F => view (i, t))}
  let fullCode : Set (lowDegreeQuerySlot F l 1 → F) :=
    {view | algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
  let fullWord : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot →
      lowDegreeQuerySlot F l 1 → F :=
    fun line q => match q with
    | Sum.inl ⟨i, t⟩ => assignment i (canonicalLinePoint direction pivot line t)
    | Sum.inr ⟨i, j, b, t⟩ =>
        constraint i j b (canonicalLinePoint direction pivot line t)
  let assignmentDistance : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot → ℝ :=
    fun line => distanceToCode assignmentCode
      (fun a : Fin l × F => fullWord line (Sum.inl a))
  let fullDistance : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot → ℝ :=
    fun line => distanceToCode fullCode (fullWord line)
  change (Fintype.card F : ℝ) * (8 * ε) ≤
    (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) * Probability.avg fullDistance
  have hassign :
      (8 * ε) / (Fintype.card (Fin l) : ℝ) ≤ Probability.avg assignmentDistance := by
    have h :=
      lowDegreeDimensionOne_productCode_avg_distance_ge_of_single_univariate_farness
        (I := Fin l) (d := assignmentDegree) (ε := ε) direction pivot hdir
        assignment i₀ hfar
    simpa [assignmentDistance, fullWord, assignmentCode] using h
  have hproj : ∀ c ∈ fullCode,
      (fun a : Fin l × F => c (Sum.inl a)) ∈ assignmentCode := by
    intro c hc
    change algebraicLowDegreeAccepts assignmentDegree constraintDegree c at hc
    change ∀ i : Fin l,
      lowDegreeLineAccepts assignmentDegree (fun t : F => c (Sum.inl (i, t)))
    simpa [assignmentCode, algebraicLowDegreeAccepts] using hc.1
  have hfull : fullCode.Nonempty := by
    refine ⟨fun _ => 0, ?_⟩
    change algebraicLowDegreeAccepts assignmentDegree constraintDegree (fun _ => 0)
    constructor
    · intro i
      exact lowDegreeLineAccepts_zero assignmentDegree
    · intro i j b
      exact lowDegreeLineAccepts_zero constraintDegree
  have hpoint : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      (Fintype.card (Fin l × F) : ℝ) * assignmentDistance line ≤
        (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) * fullDistance line := by
    intro line
    have h := distanceToCode_sum_ge_left
      (C := fullCode) (CA := assignmentCode) (w := fullWord line) hproj hfull
    simpa [assignmentDistance, fullDistance, fullWord] using h
  have hupper :
      (Fintype.card (Fin l × F) : ℝ) * Probability.avg assignmentDistance ≤
        (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) * Probability.avg fullDistance := by
    have h := Probability.avg_le_avg hpoint
    rw [Probability.avg_mul_left, Probability.avg_mul_left] at h
    exact h
  have hcardl : (0 : ℝ) < (Fintype.card (Fin l) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin l))
  have hnorm :
      (Fintype.card (Fin l × F) : ℝ) *
          ((8 * ε) / (Fintype.card (Fin l) : ℝ)) =
        (Fintype.card F : ℝ) * (8 * ε) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    field_simp [ne_of_gt hcardl]
  have hweighted :
      (Fintype.card F : ℝ) * (8 * ε) ≤
        (Fintype.card (Fin l × F) : ℝ) * Probability.avg assignmentDistance := by
    calc
      (Fintype.card F : ℝ) * (8 * ε) =
          (Fintype.card (Fin l × F) : ℝ) *
            ((8 * ε) / (Fintype.card (Fin l) : ℝ)) := hnorm.symm
      _ ≤ (Fintype.card (Fin l × F) : ℝ) * Probability.avg assignmentDistance := by
        exact mul_le_mul_of_nonneg_left hassign (Nat.cast_nonneg _)
  exact hweighted.trans hupper

set_option maxHeartbeats 3000000 in
theorem lowDegreeDimensionOne_constraint_fullDistance_avg_ge_of_single_univariate_farness
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l : ℕ} {assignmentDegree constraintDegree : ℕ} {ε : ℝ}
    (hl : 0 < l)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (i₀ : Fin l) (j₀ b₀ : Fin 2)
    (hfar : ∀ p : Polynomial F, p.natDegree ≤ constraintDegree →
      8 * ε ≤ Probability.eventProb (fun x : Fin 1 → F =>
        constraint i₀ j₀ b₀ x ≠ p.eval (x 0))) :
    (Fintype.card F : ℝ) * (8 * ε) ≤
      (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) *
        Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
          distanceToCode
            {view : lowDegreeQuerySlot F l 1 → F |
              algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
            (fun q : lowDegreeQuerySlot F l 1 =>
              match q with
              | Sum.inl ⟨i, t⟩ =>
                  assignment i (canonicalLinePoint direction pivot line t)
              | Sum.inr ⟨i, j, b, t⟩ =>
                  constraint i j b (canonicalLinePoint direction pivot line t))) := by
  classical
  let : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  let : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨0, by simp⟩⟩⟩
  let constraintCode : Set (Fin l × Fin 2 × Fin 2 × F → F) :=
    {view | ∀ i : Fin l, ∀ j b : Fin 2,
      lowDegreeLineAccepts constraintDegree (fun t : F => view (i, j, b, t))}
  let leftConstraintCode : Set ((Fin l × Fin 2 × Fin 2) × F → F) :=
    {view | ∀ i : Fin l × Fin 2 × Fin 2,
      lowDegreeLineAccepts constraintDegree (fun t : F => view (i, t))}
  let branchAssoc : ((Fin l × Fin 2 × Fin 2) × F) ≃
      (Fin l × Fin 2 × Fin 2 × F) :=
    (Equiv.prodAssoc (Fin l) (Fin 2 × Fin 2) F).trans
      (Equiv.prodCongr (Equiv.refl (Fin l))
        (Equiv.prodAssoc (Fin 2) (Fin 2) F))
  let fullCode : Set (lowDegreeQuerySlot F l 1 → F) :=
    {view | algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
  let fullWord : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot →
      lowDegreeQuerySlot F l 1 → F :=
    fun line q => match q with
    | Sum.inl ⟨i, t⟩ => assignment i (canonicalLinePoint direction pivot line t)
    | Sum.inr ⟨i, j, b, t⟩ =>
        constraint i j b (canonicalLinePoint direction pivot line t)
  let constraintDistance : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot → ℝ :=
    fun line => distanceToCode constraintCode
      (fun q : Fin l × Fin 2 × Fin 2 × F => fullWord line (Sum.inr q))
  let fullDistance : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot → ℝ :=
    fun line => distanceToCode fullCode (fullWord line)
  change (Fintype.card F : ℝ) * (8 * ε) ≤
    (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) * Probability.avg fullDistance
  have hconstraint :
      (8 * ε) / (Fintype.card (Fin l × Fin 2 × Fin 2) : ℝ) ≤
        Probability.avg constraintDistance := by
    have h :=
      lowDegreeDimensionOne_productCode_avg_distance_ge_of_single_univariate_farness
        (I := Fin l × Fin 2 × Fin 2) (d := constraintDegree) (ε := ε)
        direction pivot hdir
        (fun q : Fin l × Fin 2 × Fin 2 =>
          fun x => constraint q.1 q.2.1 q.2.2 x)
        (i₀, j₀, b₀) hfar
    have hleft :
        (8 * ε) / (Fintype.card (Fin l × Fin 2 × Fin 2) : ℝ) ≤
          Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
            distanceToCode leftConstraintCode
              (fun q : (Fin l × Fin 2 × Fin 2) × F =>
                constraint q.1.1 q.1.2.1 q.1.2.2
                  (canonicalLinePoint direction pivot line q.2))) := by
      simpa [leftConstraintCode, fullWord] using h
    have hcode : constraintCode.Nonempty := by
      refine ⟨fun _ => 0, ?_⟩
      intro i j b
      exact lowDegreeLineAccepts_zero constraintDegree
    have hdist (line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) :
        distanceToCode leftConstraintCode
            (fun q : (Fin l × Fin 2 × Fin 2) × F =>
              fullWord line (Sum.inr (branchAssoc q))) =
          distanceToCode constraintCode
            (fun q : Fin l × Fin 2 × Fin 2 × F =>
              fullWord line (Sum.inr q)) := by
      have hset : leftConstraintCode =
          {view : ((Fin l × Fin 2 × Fin 2) × F) → F |
            PCP.RobustLTC.MProduct.reindexWord branchAssoc view ∈ constraintCode} := by
        ext view
        simp [leftConstraintCode, constraintCode,
          PCP.RobustLTC.MProduct.reindexWord, branchAssoc, Equiv.prodAssoc]
      rw [hset]
      rw [PCP.RobustLTC.MProduct.distanceToCode_reindex_eq branchAssoc
        constraintCode hcode]
      rfl
    have havgAssoc : Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
        distanceToCode leftConstraintCode
          (fun q : (Fin l × Fin 2 × Fin 2) × F =>
            fullWord line (Sum.inr (branchAssoc q)))) =
        Probability.avg constraintDistance := by
      apply congrArg Probability.avg
      funext line
      simpa [constraintDistance] using hdist line
    rw [← havgAssoc]
    exact hleft
  have hproj : ∀ c ∈ fullCode,
      (fun q : Fin l × Fin 2 × Fin 2 × F => c (Sum.inr q)) ∈ constraintCode := by
    intro c hc
    change algebraicLowDegreeAccepts assignmentDegree constraintDegree c at hc
    change ∀ i : Fin l, ∀ j b : Fin 2,
      lowDegreeLineAccepts constraintDegree
        (fun t : F => c (Sum.inr (i, j, b, t)))
    simpa [constraintCode, algebraicLowDegreeAccepts] using hc.2
  have hfull : fullCode.Nonempty := by
    refine ⟨fun _ => 0, ?_⟩
    change algebraicLowDegreeAccepts assignmentDegree constraintDegree (fun _ => 0)
    constructor
    · intro i
      exact lowDegreeLineAccepts_zero assignmentDegree
    · intro i j b
      exact lowDegreeLineAccepts_zero constraintDegree
  have hpoint : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      (Fintype.card (Fin l × Fin 2 × Fin 2 × F) : ℝ) * constraintDistance line ≤
        (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) * fullDistance line := by
    intro line
    have h := distanceToCode_sum_ge_right
      (C := fullCode) (CB := constraintCode) (w := fullWord line) hproj hfull
    simpa [constraintDistance, fullDistance, fullWord] using h
  have hupper :
      (Fintype.card (Fin l × Fin 2 × Fin 2 × F) : ℝ) * Probability.avg constraintDistance ≤
        (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) * Probability.avg fullDistance := by
    have h := Probability.avg_le_avg hpoint
    rw [Probability.avg_mul_left, Probability.avg_mul_left] at h
    exact h
  have hcardI : (0 : ℝ) < (Fintype.card (Fin l × Fin 2 × Fin 2) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin l × Fin 2 × Fin 2))
  have hnorm :
      (Fintype.card (Fin l × Fin 2 × Fin 2 × F) : ℝ) *
          ((8 * ε) / (Fintype.card (Fin l × Fin 2 × Fin 2) : ℝ)) =
        (Fintype.card F : ℝ) * (8 * ε) := by
    simp only [Fintype.card_prod, Nat.cast_mul]
    field_simp [ne_of_gt hcardI]
  have hweighted :
      (Fintype.card F : ℝ) * (8 * ε) ≤
        (Fintype.card (Fin l × Fin 2 × Fin 2 × F) : ℝ) *
          Probability.avg constraintDistance := by
    calc
      (Fintype.card F : ℝ) * (8 * ε) =
          (Fintype.card (Fin l × Fin 2 × Fin 2 × F) : ℝ) *
            ((8 * ε) / (Fintype.card (Fin l × Fin 2 × Fin 2) : ℝ)) := hnorm.symm
      _ ≤ (Fintype.card (Fin l × Fin 2 × Fin 2 × F) : ℝ) *
          Probability.avg constraintDistance := by
        exact mul_le_mul_of_nonneg_left hconstraint (Nat.cast_nonneg _)
  exact hweighted.trans hupper

set_option maxHeartbeats 5000000 in
/-- **The far alternative, averaged over lines.** If every canonical line has nonzero direction
and some assignment table or constraint table is `8ε`-far from degree-bounded polynomials, then
`|F| · 8ε` is at most `|lowDegreeQuerySlot F l 1|` times the average, over canonical lines, of the
distance of the restricted tables to the low-degree accepting code. -/
theorem lowDegreeAlternative_fullDistance_avg_ge
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l : ℕ} {assignmentDegree constraintDegree : ℕ} {ε : ℝ}
    (hl : 0 < l)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hbranch :
      (∃ i,
        (8 * ε : ℝ) ≤
          distanceToCode
            {v : (Fin 1 → F) → F |
              ∃ Q : MvPolynomial (Fin 1) F,
                Q.totalDegree ≤ assignmentDegree ∧
                  v = fun x => MvPolynomial.eval x Q} (assignment i)) ∨
      (∃ i j b,
        (8 * ε : ℝ) ≤
          distanceToCode
            {v : (Fin 1 → F) → F |
              ∃ Q : MvPolynomial (Fin 1) F,
                Q.totalDegree ≤ constraintDegree ∧
                  v = fun x => MvPolynomial.eval x Q} (constraint i j b))) :
    (Fintype.card F : ℝ) * (8 * ε) ≤
      (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) *
        Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
          distanceToCode
            {view : lowDegreeQuerySlot F l 1 → F |
              algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
            (fun q : lowDegreeQuerySlot F l 1 =>
              match q with
              | Sum.inl ⟨i, t⟩ =>
                  assignment i (canonicalLinePoint direction pivot line t)
              | Sum.inr ⟨i, j, b, t⟩ =>
                  constraint i j b (canonicalLinePoint direction pivot line t))) := by
  rcases hbranch with hA | hP
  · rcases hA with ⟨i, hi⟩
    exact lowDegreeDimensionOne_assignment_fullDistance_avg_ge_of_single_univariate_farness
      hl direction pivot hdir assignment constraint i
      (boundedMvPolynomialCode_far_implies_univariateFarness (assignment i) hi)
  · rcases hP with ⟨i, j, b, hijb⟩
    exact lowDegreeDimensionOne_constraint_fullDistance_avg_ge_of_single_univariate_farness
      hl direction pivot hdir assignment constraint i j b
      (boundedMvPolynomialCode_far_implies_univariateFarness (constraint i j b) hijb)

set_option maxHeartbeats 8000000 in
/-- The far alternative for the full algebraic test: under the hypotheses of
`lowDegreeAlternative_fullDistance_avg_ge`, `|F| · 8ε` is at most `|algebraicQuerySlot F l 0 h|`
times the average, over the algebraic test randomness, of the distance of the whole algebraic
test view to the `algebraicTestFieldAccepts` code. -/
theorem lowDegreeAlternative_algebraicTestFieldDistance_avg_ge
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h : ℕ} {assignmentDegree constraintDegree : ℕ} {ε : ℝ}
    (hl : 0 < l)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hbranch :
      (∃ i,
        (8 * ε : ℝ) ≤
          distanceToCode
            {v : (Fin 1 → F) → F |
              ∃ Q : MvPolynomial (Fin 1) F,
                Q.totalDegree ≤ assignmentDegree ∧
                  v = fun x => MvPolynomial.eval x Q} (assignment i)) ∨
      (∃ i j b,
        (8 * ε : ℝ) ≤
          distanceToCode
            {v : (Fin 1 → F) → F |
              ∃ Q : MvPolynomial (Fin 1) F,
                Q.totalDegree ≤ constraintDegree ∧
                  v = fun x => MvPolynomial.eval x Q} (constraint i j b))) :
    (Fintype.card F : ℝ) * (8 * ε) ≤
      (Fintype.card (algebraicQuerySlot F l 0 h) : ℝ) *
        Probability.avg (fun r' : AlgebraicTestRandom F Y l 0 h pivot =>
          distanceToCode
            {view : algebraicQuerySlot F l 0 h → F |
              algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
                edgeRule₀ edgeRule₁ r' view}
            (algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ r')) := by
  classical
  let : Nonempty (AlgebraicTestRandom F Y l 0 h pivot) := ⟨r⟩
  let : Nonempty (lowDegreeQuerySlot F l 1) := by
    exact ⟨Sum.inl (⟨⟨0, hl⟩, 0⟩)⟩
  let : Nonempty (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
      identityQuerySlot F l) := by
    exact ⟨Sum.inl (⟨⟨0, hl⟩, ⟨0, 0⟩⟩)⟩
  let explicitLowDistance :
      PCP.BGHSV04.canonicalLineCarrier (F := F) pivot → ℝ := fun line =>
    distanceToCode
      {view : lowDegreeQuerySlot F l 1 → F |
        algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
      (fun q : lowDegreeQuerySlot F l 1 =>
        match q with
        | Sum.inl ⟨i, t⟩ =>
            assignment i (canonicalLinePoint direction pivot line t)
        | Sum.inr ⟨i, j, b, t⟩ =>
            constraint i j b (canonicalLinePoint direction pivot line t))
  let fieldLowDistance :
      AlgebraicTestRandom F Y l 0 h pivot → ℝ := fun r' =>
    distanceToCode
      {view : lowDegreeQuerySlot F l 1 → F |
        algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
      (fun q : lowDegreeQuerySlot F l 1 =>
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ r' (Sum.inl q))
  have hlowLine :
      (Fintype.card F : ℝ) * (8 * ε) ≤
        (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) *
          Probability.avg explicitLowDistance := by
    simpa [explicitLowDistance] using
      (lowDegreeAlternative_fullDistance_avg_ge
        hl direction pivot hdir assignment constraint hbranch)
  have hfieldLine (line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) :
      explicitLowDistance line =
        distanceToCode
          {view : lowDegreeQuerySlot F l 1 → F |
            algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
          (fun q : lowDegreeQuerySlot F l 1 =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ {r with lowLine := line} (Sum.inl q)) := by
    unfold explicitLowDistance
    congr 1
    funext q
    exact (algebraicTestFieldView_lowDegree_n0 assignment constraint direction pivot
      nodes nextLayer gamma₀ gamma₁ r line q).symm
  have hreindex : Probability.avg fieldLowDistance =
      Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
        distanceToCode
          {view : lowDegreeQuerySlot F l 1 → F |
            algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
          (fun q : lowDegreeQuerySlot F l 1 =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ {r with lowLine := line} (Sum.inl q))) := by
    simpa [fieldLowDistance] using
      (lowDegreeDimensionOne_algebraicTestFieldView_avg_eq_lowLine
        hl direction pivot nodes nextLayer gamma₀ gamma₁ r assignment constraint
          assignmentDegree constraintDegree)
  have hlowField :
      (Fintype.card F : ℝ) * (8 * ε) ≤
        (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) * Probability.avg fieldLowDistance := by
    calc
      (Fintype.card F : ℝ) * (8 * ε) ≤
          (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) *
            Probability.avg explicitLowDistance := hlowLine
      _ = (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) *
          Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
            distanceToCode
              {view : lowDegreeQuerySlot F l 1 → F |
                algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
              (fun q : lowDegreeQuerySlot F l 1 =>
                algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
                  gamma₀ gamma₁ {r with lowLine := line} (Sum.inl q))) := by
        congr 1
        apply congrArg Probability.avg
        funext line
        exact hfieldLine line
      _ = (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) *
          Probability.avg fieldLowDistance := by
        rw [← hreindex]
  have hsplit := algebraicTestFieldDistance_avg_ge_lowDegree_add_tail
    pivot assignmentDegree constraintDegree nodes edgeRule₀ edgeRule₁
    (fun r' q => algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
      gamma₀ gamma₁ r' q)
    (fun r' => algebraicTestFieldAccepts_nonempty pivot assignmentDegree constraintDegree
      nodes edgeRule₀ edgeRule₁ r')
  have htail : 0 ≤
      (Fintype.card (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
        identityQuerySlot F l) : ℝ) *
        Probability.avg (fun r' : AlgebraicTestRandom F Y l 0 h pivot =>
          distanceToCode
            {view : edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
                identityQuerySlot F l → F |
              algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r' view}
            (fun q => algebraicTestFieldView assignment constraint direction pivot nodes
              nextLayer gamma₀ gamma₁ r' (Sum.inr q))) := by
    exact mul_nonneg (Nat.cast_nonneg _)
      (Probability.avg_nonneg (fun r' => distanceToCode_nonneg _ _))
  have hlow_le_full :
      (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) * Probability.avg fieldLowDistance ≤
        (Fintype.card (algebraicQuerySlot F l 0 h) : ℝ) *
          Probability.avg (fun r' : AlgebraicTestRandom F Y l 0 h pivot =>
            distanceToCode
              {view : algebraicQuerySlot F l 0 h → F |
                algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
                  edgeRule₀ edgeRule₁ r' view}
              (algebraicTestFieldView assignment constraint direction pivot nodes
                nextLayer gamma₀ gamma₁ r')) := by
    dsimp [fieldLowDistance] at hlowField ⊢
    simp only [Nat.zero_add] at hsplit
    have hdec :
        (instDecidableEqSum : DecidableEq (algebraicQuerySlot F l 0 h)) =
          Classical.decEq _ := by
      apply Subsingleton.elim
    rw [← hdec]
    exact (le_add_of_nonneg_right htail).trans hsplit
  exact hlowField.trans hlow_le_full

theorem algebraicTestRandom_avg_comp_lowLine
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {L H : ℕ} (hl : 0 < L) (pivot : Y → Fin 1)
    (f : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot → ℝ) :
    Probability.avg (fun r : AlgebraicTestRandom F Y L 0 H pivot => f r.lowLine) = Probability.avg f := by
  let : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨0, by simp⟩⟩⟩
  let : Nonempty (partitionRandom F 0) := by
    exact ⟨fun x => Fin.elim0 x⟩
  let zeroSample : zeroPropagationRandom F L 1 :=
    ⟨0, ⟨⟨0, hl⟩, ⟨0, ⟨0, by simp⟩⟩⟩⟩
  let : Nonempty (zeroPropagationRandom F L 1) := ⟨zeroSample⟩
  let B := partitionRandom F 0 × zeroPropagationRandom F L 1 × partitionRandom F 0
  let : Nonempty B := by
    let emptyPartition : partitionRandom F 0 := fun x => Fin.elim0 x
    exact ⟨⟨emptyPartition, ⟨zeroSample, emptyPartition⟩⟩⟩
  let hequiv := Probability.avg_equiv
    (algebraicTestRandomEquivProduct
      (F := F) (Y := Y) (l := L) (n := 0) (h := H) (pivot := pivot))
    (fun r : AlgebraicTestRandom F Y L 0 H pivot => f r.lowLine)
  calc
    Probability.avg (fun r : AlgebraicTestRandom F Y L 0 H pivot => f r.lowLine) =
        Probability.avg (fun p : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot × B => f p.1) := by
      simpa [B, algebraicTestRandomEquivProduct] using hequiv.symm
    _ = Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
        Probability.avg (fun _ : B => f line)) := by
      simpa using (Probability.avg_prod_eq_avg_avg
        (fun (line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) (_ : B) => f line))
    _ = Probability.avg f := by
      apply congrArg Probability.avg
      funext line
      rw [Probability.avg_const]

set_option maxHeartbeats 3000000 in
/-- The far alternative for the low-degree part of the view, averaged over a randomness space
that projects to the algebraic test randomness while preserving the low-degree line
(`hproject`). -/
theorem lowDegreeAlternative_projected_lowDegreeFieldDistance_avg_ge
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {L l H h : ℕ} {assignmentDegree constraintDegree : ℕ} {ε : ℝ}
    (hL : 0 < L)
    (hl : 0 < l)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r₀ : AlgebraicTestRandom F Y l 0 h pivot)
    (project : AlgebraicTestRandom F Y L 0 H pivot →
      AlgebraicTestRandom F Y l 0 h pivot)
    (hproject : ∀ R, (project R).lowLine = R.lowLine)
    (hbranch :
      (∃ i,
        (8 * ε : ℝ) ≤
          distanceToCode
            {v : (Fin 1 → F) → F |
              ∃ Q : MvPolynomial (Fin 1) F,
                Q.totalDegree ≤ assignmentDegree ∧
                  v = fun x => MvPolynomial.eval x Q} (assignment i)) ∨
      (∃ i j b,
        (8 * ε : ℝ) ≤
          distanceToCode
            {v : (Fin 1 → F) → F |
              ∃ Q : MvPolynomial (Fin 1) F,
                Q.totalDegree ≤ constraintDegree ∧
                  v = fun x => MvPolynomial.eval x Q} (constraint i j b))) :
    (Fintype.card F : ℝ) * (8 * ε) ≤
      (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) *
        Probability.avg (fun R : AlgebraicTestRandom F Y L 0 H pivot =>
          distanceToCode
            {view : lowDegreeQuerySlot F l 1 → F |
              algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
            (fun q : lowDegreeQuerySlot F l 1 =>
              algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
                gamma₀ gamma₁ (project R) (Sum.inl q))) := by
  let lineDistance : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot → ℝ := fun line =>
    distanceToCode
      {view : lowDegreeQuerySlot F l 1 → F |
        algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
      (fun q : lowDegreeQuerySlot F l 1 =>
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ {r₀ with lowLine := line} (Sum.inl q))
  have hline : (Fintype.card F : ℝ) * (8 * ε) ≤
      (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) * Probability.avg lineDistance := by
    have h := lowDegreeAlternative_fullDistance_avg_ge
      hl direction pivot hdir assignment constraint hbranch
    change (Fintype.card F : ℝ) * (8 * ε) ≤
      (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) *
        Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
          distanceToCode
            {view : lowDegreeQuerySlot F l 1 → F |
              algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
            (fun q : lowDegreeQuerySlot F l 1 =>
              match q with
              | Sum.inl ⟨i, t⟩ => assignment i (canonicalLinePoint direction pivot line t)
              | Sum.inr ⟨i, j, b, t⟩ =>
                  constraint i j b (canonicalLinePoint direction pivot line t))) at h
    rw [show Probability.avg lineDistance =
        Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
          distanceToCode
            {view : lowDegreeQuerySlot F l 1 → F |
              algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
            (fun q : lowDegreeQuerySlot F l 1 =>
              match q with
              | Sum.inl ⟨i, t⟩ => assignment i (canonicalLinePoint direction pivot line t)
              | Sum.inr ⟨i, j, b, t⟩ =>
                  constraint i j b (canonicalLinePoint direction pivot line t))) by
      apply congrArg Probability.avg
      funext line
      unfold lineDistance
      congr 1
      funext q
      exact algebraicTestFieldView_lowDegree_n0 assignment constraint direction pivot
        nodes nextLayer gamma₀ gamma₁ r₀ line q]
    exact h
  have hprojected : ∀ R : AlgebraicTestRandom F Y L 0 H pivot,
      distanceToCode
          {view : lowDegreeQuerySlot F l 1 → F |
            algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
          (fun q : lowDegreeQuerySlot F l 1 =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ (project R) (Sum.inl q)) = lineDistance R.lowLine := by
    intro R
    dsimp [lineDistance]
    apply congrArg (fun w => distanceToCode
      {view : lowDegreeQuerySlot F l 1 → F |
        algebraicLowDegreeAccepts assignmentDegree constraintDegree view} w)
    funext q
    rw [algebraicTestFieldView_lowDegree_n0 assignment constraint direction pivot
      nodes nextLayer gamma₀ gamma₁ (project R) (project R).lowLine q]
    rw [hproject R]
    exact (algebraicTestFieldView_lowDegree_n0 assignment constraint direction pivot
      nodes nextLayer gamma₀ gamma₁ r₀ R.lowLine q).symm
  have haverage : Probability.avg (fun R : AlgebraicTestRandom F Y L 0 H pivot =>
      distanceToCode
        {view : lowDegreeQuerySlot F l 1 → F |
          algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
        (fun q : lowDegreeQuerySlot F l 1 =>
          algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ (project R) (Sum.inl q))) = Probability.avg lineDistance := by
    calc
      Probability.avg (fun R : AlgebraicTestRandom F Y L 0 H pivot =>
          distanceToCode
            {view : lowDegreeQuerySlot F l 1 → F |
              algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
            (fun q : lowDegreeQuerySlot F l 1 =>
              algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
                gamma₀ gamma₁ (project R) (Sum.inl q))) =
          Probability.avg (fun R : AlgebraicTestRandom F Y L 0 H pivot => lineDistance R.lowLine) := by
        apply Probability.avg_eq_of_const
        intro R
        exact hprojected R
      _ = Probability.avg lineDistance :=
        algebraicTestRandom_avg_comp_lowLine hL pivot lineDistance
  rw [haverage]
  exact hline

end

end
end PCP.BGHSV04
