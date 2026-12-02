import PCP.MRTwoQuery.Theorem5.Sampling

/-!
# Theorem 5: the polynomial-size projection tests

`theorem5Polynomial_projectionTests` is the polynomial-size form of Theorem 5 of Moshkovitz–Raz,
*Two Query PCP with Sub-Constant Error*: for every `β > 0` and every error
`ε ≤ 1/(log n)^β`, each 3SAT formula gets a projection test with a common `O(log n)` fair-bit
tape, perfect completeness, error at most `ε`, polynomial size, and alphabets of size
`2^{D·(1/ε)^q}` (left) and `D·(1/ε)^q` (right).  For very small errors or bounded inputs the
test is the full-assignment test `theorem5Polynomial_witnessGraph`, whose left alphabet is the
set of all assignments.
-/

namespace PCP.MRTwoQuery
section

/-- The full-assignment projection graph of a 3SAT formula `φ`: one left vertex labelled by a
Boolean assignment, one right vertex and one edge, whose projection accepts exactly when the
assignment satisfies every clause of `φ`. -/
def theorem5Polynomial_witnessGraph {n : ℕ} (φ : PCP.SizedThreeSAT n) :
    PCP.ProjectionLabelCoverMultigraph PUnit.{1} PUnit.{1} PUnit.{1}
      (Fin φ.1.numVars → Bool) PUnit.{1} where
  left := fun _ => PUnit.unit
  right := fun _ => PUnit.unit
  project := fun _ a =>
    if φ.1.clauses.all (fun c =>
        Games.ThreeSAT.evalLiteral (φ := φ.1) a c.lit1 ||
        Games.ThreeSAT.evalLiteral (φ := φ.1) a c.lit2 ||
        Games.ThreeSAT.evalLiteral (φ := φ.1) a c.lit3) then
      some PUnit.unit
    else none
  edge_nonempty := inferInstance

/-- The full-assignment test as label-cover instance data: one left vertex, one right vertex and
one edge, left alphabet of size at most `2^n`, right alphabet of size `1`, and for any tape length
`R` a sampler (ignoring the tape) with perfect completeness and acceptance probability `0` on
unsatisfiable formulas. It serves the cases of very small error and of bounded input size in
`theorem5Polynomial_projectionTests`. -/
theorem theorem5Polynomial_fullWitness {n : ℕ} (φ : PCP.SizedThreeSAT n) (R : ℕ) :
    ∃ (I : Theorem10LabelCoverInstanceData.{0} φ 0)
      (sample : PCP.HarshaSudan.RandTape R → I.Edge),
      @Fintype.card I.A I.fintypeA + @Fintype.card I.B I.fintypeB +
        @Fintype.card I.Edge I.fintypeEdge = 3 ∧
      @Fintype.card I.SigmaA I.fintypeSigmaA ≤ 2 ^ n ∧
      @Fintype.card I.SigmaB I.fintypeSigmaB = 1 ∧
      (PCP.sizedThreeSATSatisfiable φ →
        ∃ L : (I.A → I.SigmaA) × (I.B → I.SigmaB),
          ∀ tape, I.graph.SatisfiesEdge L (sample tape)) ∧
      (¬ PCP.sizedThreeSATSatisfiable φ →
        ∀ L : (I.A → I.SigmaA) × (I.B → I.SigmaB),
          Probability.eventProb (fun tape => I.graph.SatisfiesEdge L (sample tape)) = 0) := by
  classical
  let G := theorem5Polynomial_witnessGraph φ
  have hcheck (L : (PUnit.{1} → (Fin φ.1.numVars → Bool)) × (PUnit.{1} → PUnit.{1}))
      (e : PUnit.{1}) :
      G.SatisfiesEdge L e ↔ Games.ThreeSAT.satisfies φ.1 (L.1 PUnit.unit) := by
    simp [G, theorem5Polynomial_witnessGraph,
      PCP.ProjectionLabelCoverMultigraph.SatisfiesEdge, List.all_eq_true,
      Games.ThreeSAT.satisfies, Games.ThreeSAT.satisfiesClause, or_assoc]
    apply forall_congr'
    intro c
    apply forall_congr'
    intro _
    cases Games.ThreeSAT.evalLiteral (φ := φ.1) (L.1 PUnit.unit) c.lit1 <;>
      cases Games.ThreeSAT.evalLiteral (φ := φ.1) (L.1 PUnit.unit) c.lit2 <;>
        simp
  have hcomp : PCP.sizedThreeSATSatisfiable φ → G.CompletelySatisfiable := by
    rintro ⟨a, ha⟩
    refine ⟨(fun _ => a, fun _ => PUnit.unit), ?_⟩
    intro e
    exact (hcheck _ e).mpr ha
  have hreject (hno : ¬ PCP.sizedThreeSATSatisfiable φ)
      (L : (PUnit.{1} → (Fin φ.1.numVars → Bool)) × (PUnit.{1} → PUnit.{1}))
      (e : PUnit.{1}) : ¬ G.SatisfiesEdge L e := by
    intro he
    exact hno ⟨L.1 PUnit.unit, (hcheck L e).mp he⟩
  let I : Theorem10LabelCoverInstanceData.{0} φ 0 :=
    { A := PUnit.{1}
      B := PUnit.{1}
      Edge := PUnit.{1}
      SigmaA := Fin φ.1.numVars → Bool
      SigmaB := PUnit.{1}
      fintypeA := inferInstance
      fintypeB := inferInstance
      fintypeEdge := inferInstance
      fintypeSigmaA := inferInstance
      fintypeSigmaB := inferInstance
      decEqA := inferInstance
      decEqB := inferInstance
      decEqSigmaB := inferInstance
      leftDegree := 1
      rightDegree := 1
      leftDegree_pos := by norm_num
      rightDegree_pos := by norm_num
      graph := G
      left_regular := by
        intro a
        apply Fintype.card_eq_one_iff.mpr
        exact ⟨⟨PUnit.unit, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩
      right_regular := by
        intro b
        apply Fintype.card_eq_one_iff.mpr
        exact ⟨⟨PUnit.unit, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩
      completeness := hcomp
      soundness := by
        intro hno L
        simp [PCP.ProjectionLabelCoverMultigraph.satFrac, hreject hno L] }
  refine ⟨I, fun _ => PUnit.unit, by simp [I], ?_, by simp [I], ?_, ?_⟩
  · change Fintype.card (Fin φ.1.numVars → Bool) ≤ 2 ^ n
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    have hsize := φ.2
    simp only [PCP.threeSATSize] at hsize
    gcongr; omega
  · intro hsat
    obtain ⟨L, hL⟩ := hcomp hsat
    exact ⟨L, fun _ => hL PUnit.unit⟩
  · intro hno L
    have hfalse : ¬ I.graph.SatisfiesEdge L PUnit.unit :=
      hreject hno L PUnit.unit
    simp only [hfalse, Probability.eventProb_false]

/-- Theorem 5 of Moshkovitz–Raz in polynomial-size form, for all input sizes and the whole
low-error range. For every `β > 0` there are a tape length `R n ≤ Cr · log n` and constants
`K, p, D, q > 0` such that for every `n`, every `0 < ε ≤ min 1 (1/(log n)^β)` and every 3SAT
formula `φ` of size `n` there is a projection label-cover instance with a sampler on `R n` fair
bits, with at most `K · n^p` vertices and edges, left alphabet of size at most `2^{D·(1/ε)^q}`,
right alphabet of size at most `D·(1/ε)^q`, perfect completeness, and acceptance probability at
most `ε` on unsatisfiable formulas. The statement is about the instances themselves, not about the
time needed to compute them. -/
theorem theorem5Polynomial_projectionTests (β : ℝ) (hβ : 0 < β) :
    ∃ (R : ℕ → ℕ) (Cr K p D q : ℝ),
      0 < Cr ∧ 0 < K ∧ 0 < p ∧ 0 < D ∧ 0 < q ∧
      (∀ n, (R n : ℝ) ≤ Cr * PCP.logInputSize n) ∧
      ∀ (n : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
        ε ≤ 1 / (PCP.logInputSize n) ^ β →
        ∀ φ : PCP.SizedThreeSAT n,
          ∃ (I : Theorem10LabelCoverInstanceData.{0} φ (ε / 2))
            (sample : PCP.HarshaSudan.RandTape (R n) → I.Edge),
            ((@Fintype.card I.A I.fintypeA + @Fintype.card I.B I.fintypeB +
                @Fintype.card I.Edge I.fintypeEdge : ℕ) : ℝ) ≤ K * (n : ℝ) ^ p ∧
            (@Fintype.card I.SigmaA I.fintypeSigmaA : ℝ) ≤
              (2 : ℝ) ^ (D * (1 / ε) ^ q) ∧
            (@Fintype.card I.SigmaB I.fintypeSigmaB : ℝ) ≤ D * (1 / ε) ^ q ∧
            (PCP.sizedThreeSATSatisfiable φ →
              ∃ L : (I.A → I.SigmaA) × (I.B → I.SigmaB),
                ∀ tape, I.graph.SatisfiesEdge L (sample tape)) ∧
            (¬ PCP.sizedThreeSATSatisfiable φ →
              ∀ L : (I.A → I.SigmaA) × (I.B → I.SigmaB),
                Probability.eventProb (fun tape => I.graph.SatisfiesEdge L (sample tape)) ≤ ε) := by
  classical
  obtain ⟨R, n0, Cr, K, p, D, q, hCr, hK, hp, hD, hq, hR, hmiddle⟩ :=
    theorem5Polynomial_middleBand_fairBits β hβ
  let N := max 2 n0
  let R' := fun n => if N ≤ n then R n else 0
  let D' : ℝ := D + N + 1
  let q' : ℝ := max q 1
  have hD' : 0 < D' := by dsimp [D']; positivity
  have hq'1 : 1 ≤ q' := le_max_right _ _
  have hqq' : q ≤ q' := le_max_left _ _
  have hq' : 0 < q' := by linarith
  refine ⟨R', Cr, K + 3, p, D', q', hCr, by positivity, hp, hD', hq', ?_, ?_⟩
  · intro n
    by_cases hn : N ≤ n
    · simp only [R', ite_eq_left hn]
      exact hR n (le_trans (le_max_right _ _) hn)
    · simp only [R', ite_eq_right hn, Nat.cast_zero]
      exact mul_nonneg hCr.le (theorem5lrbp_logInputSize_nonneg n)
  · intro n ε hε hε1 hceiling φ
    have hn2 : 2 ≤ n := by
      obtain ⟨c, _⟩ := List.exists_mem_of_ne_nil φ.1.clauses φ.1.clauses_nonempty
      have hv := c.lit1.var.isLt
      have hm : 0 < φ.1.clauses.length := List.length_pos_iff.mpr φ.1.clauses_nonempty
      have hsize := φ.2
      simp only [PCP.threeSATSize] at hsize
      omega
    have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hn0 : (0 : ℝ) < n := by linarith
    have hnp : 1 ≤ (n : ℝ) ^ p := Real.one_le_rpow (by linarith) hp.le
    have hnp0 : 0 ≤ (n : ℝ) ^ p := by linarith
    let x := 1 / ε
    have hx : 0 < x := by dsimp [x]; positivity
    have hx1 : 1 ≤ x := by
      apply (le_div_iff₀ hε).mpr
      simp only [one_mul]
      exact hε1
    have hxs : x ≤ x ^ q' := by
      calc
        x = x ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ x ^ q' := Real.rpow_le_rpow_of_exponent_le hx1 hq'1
    have hbudget : D * x ^ q ≤ D' * x ^ q' := by
      apply mul_le_mul
      · dsimp [D']
        have := Nat.cast_nonneg (α := ℝ) N
        linarith
      · exact Real.rpow_le_rpow_of_exponent_le hx1 hqq'
      · exact (Real.rpow_pos_of_pos hx q).le
      · exact hD'.le
    by_cases hmain : N ≤ n ∧ 1 / (n : ℝ) ≤ ε
    · obtain ⟨I, sample, hgraph, hleft, hright, hcomp, hsound⟩ :=
        hmiddle n ε (le_trans (le_max_right _ _) hmain.1) hε hε1 hmain.2 hceiling φ
      have hR' : R' n = R n := by simp [R', hmain.1]
      rw [hR']
      refine ⟨I, sample, ?_, ?_, hright.trans hbudget, hcomp, hsound⟩
      · exact hgraph.trans (mul_le_mul_of_nonneg_right (by linarith : K ≤ K + 3) hnp0)
      · exact hleft.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hbudget)
    · have hnx : (n : ℝ) ≤ ((N : ℝ) + 1) * x := by
        by_cases hnN : N ≤ n
        · have hsmall : ε ≤ 1 / (n : ℝ) :=
            (lt_of_not_ge (fun hfloor => hmain ⟨hnN, hfloor⟩)).le
          have hnInv : (n : ℝ) ≤ x := by
            apply (le_div_iff₀ hε).mpr
            have h := (le_div_iff₀ hn0).mp hsmall
            nlinarith only [h]
          have hmul := mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left (Nat.cast_nonneg N) : (1 : ℝ) ≤ (N : ℝ) + 1) hx.le
          calc
            (n : ℝ) ≤ x := hnInv
            _ = 1 * x := (one_mul _).symm
            _ ≤ ((N : ℝ) + 1) * x := hmul
        · have hnN' : (n : ℝ) ≤ N := by exact_mod_cast (by omega : n ≤ N)
          have hmul := mul_le_mul_of_nonneg_left hx1
            (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)
          linarith
      have hnBudget : (n : ℝ) ≤ D' * x ^ q' := by
        refine hnx.trans (mul_le_mul ?_ hxs hx.le hD'.le)
        dsimp [D']
        linarith
      obtain ⟨I, sample, hgraph, hleft, hright, hcomp, hzero⟩ :=
        theorem5Polynomial_fullWitness φ (R' n)
      let : Fintype I.Edge := I.fintypeEdge
      let : DecidableEq I.SigmaB := I.decEqSigmaB
      let I' : Theorem10LabelCoverInstanceData.{0} φ (ε / 2) :=
        { I with soundness := fun hno =>
            valueAtMost_mono (I.soundness hno) (by positivity : (0 : ℝ) ≤ ε / 2) }
      refine ⟨I', sample, ?_, ?_, ?_, hcomp, ?_⟩
      · change ((@Fintype.card I.A I.fintypeA + @Fintype.card I.B I.fintypeB +
            @Fintype.card I.Edge I.fintypeEdge : ℕ) : ℝ) ≤ (K + 3) * (n : ℝ) ^ p
        rw [hgraph]
        calc
          (3 : ℝ) ≤ (K + 3) * 1 := by linarith
          _ ≤ (K + 3) * (n : ℝ) ^ p :=
            mul_le_mul_of_nonneg_left hnp (by positivity)
      · calc
          (@Fintype.card I'.SigmaA I'.fintypeSigmaA : ℝ) ≤ (2 : ℝ) ^ n := by
            exact_mod_cast hleft
          _ = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
          _ ≤ (2 : ℝ) ^ (D' * (1 / ε) ^ q') :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hnBudget
      · change (@Fintype.card I.SigmaB I.fintypeSigmaB : ℝ) ≤ D' * x ^ q'
        rw [hright]
        norm_num only [Nat.cast_one]
        linarith
      · intro hno L
        change Probability.eventProb (fun tape => I.graph.SatisfiesEdge L (sample tape)) ≤ ε
        rw [hzero hno L]
        exact hε.le

end
end PCP.MRTwoQuery
