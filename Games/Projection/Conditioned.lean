import Games.Projection.RawRepetition

/-!
# Conditioned repeated-game probabilities

For a strategy of the `n`-fold repeated projection game and a set `I` of coordinates, this file
defines the real-valued probability `rawWinsOnProb` that the strategy wins every coordinate of
`I` (over the i.i.d. tuple of question pairs) and the probability
`conditionedCoordinateWinProb` that it wins coordinate `j` conditioned on winning `I`.  The main
identity is `Pr[win I ∪ {j}] = Pr[win j | win I] · Pr[win I]`
(`rawWinsOnProb_insert_eq_conditionedCoordinateWinProb_mul`), the step of the
coordinate-selection induction in Rao's parallel repetition proof.
-/

namespace Games

noncomputable section

namespace ProjectionGame
open Probability

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq A]

local instance rawWinsOnDecidable
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) :
    DecidablePred fun q => G.rawWinsOn n σ I q := by
  classical
  exact Classical.decPred _

local instance rawCoordinateWinsDecidable
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (j : Fin n) :
    DecidablePred fun q => G.rawCoordinateWins n σ q j := by
  classical
  exact Classical.decPred _

/-- Real-valued probability that a raw repeated strategy wins all coordinates in `I`. -/
def rawWinsOnProb
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) : ℝ :=
  (G.rawWinsOnProbNNReal n σ I : ℝ)

omit [DecidableEq A] in
theorem rawWinsOnProb_nonneg
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) :
    0 ≤ G.rawWinsOnProb n σ I := by
  unfold rawWinsOnProb
  exact_mod_cast (zero_le (a := G.rawWinsOnProbNNReal n σ I))

omit [DecidableEq A] in
theorem rawWinsOnProb_pos_of_ne_zero
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0) :
    0 < G.rawWinsOnProb n σ I := by
  unfold rawWinsOnProb
  exact_mod_cast (pos_iff_ne_zero.mpr hI)

omit [DecidableEq A] in
theorem rawWinsOnProb_le_one
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) :
    G.rawWinsOnProb n σ I ≤ 1 := by
  classical
  unfold rawWinsOnProb rawWinsOnProbNNReal
  exact_mod_cast ((FDist.iid G.q n).probNNReal_le_one fun q => G.rawWinsOn n σ I q)

omit [DecidableEq A] in
theorem rawWinsOnProb_eq_iid_prob
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) :
    G.rawWinsOnProb n σ I =
      (by
        classical
        exact (FDist.iid G.q n).prob fun q => G.rawWinsOn n σ I q) := by
  classical
  rfl

omit [DecidableEq A] in
@[simp]
theorem rawWinsOnProb_empty
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) :
    G.rawWinsOnProb n σ ∅ = 1 := by
  unfold rawWinsOnProb
  simp

omit [DecidableEq A] in
theorem rawWinsOnProb_mono
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {I J : Finset (Fin n)} (hIJ : I ⊆ J) :
    G.rawWinsOnProb n σ J ≤ G.rawWinsOnProb n σ I := by
  classical
  rw [G.rawWinsOnProb_eq_iid_prob n σ J, G.rawWinsOnProb_eq_iid_prob n σ I]
  exact (FDist.iid G.q n).prob_mono
    (fun q hJ => G.rawWinsOn_of_subset n σ hIJ hJ)

omit [DecidableEq A] in
theorem rawWinsOnProbNNReal_ne_zero_of_subset
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {I J : Finset (Fin n)} (hIJ : I ⊆ J)
    (hJ : G.rawWinsOnProbNNReal n σ J ≠ 0) :
    G.rawWinsOnProbNNReal n σ I ≠ 0 := by
  have hJpos : 0 < G.rawWinsOnProb n σ J :=
    G.rawWinsOnProb_pos_of_ne_zero n σ J hJ
  have hle : G.rawWinsOnProb n σ J ≤ G.rawWinsOnProb n σ I :=
    G.rawWinsOnProb_mono n σ hIJ
  have hIpos : 0 < G.rawWinsOnProb n σ I := lt_of_lt_of_le hJpos hle
  unfold rawWinsOnProb at hIpos
  exact_mod_cast (ne_of_gt hIpos)

omit [DecidableEq A] in
theorem rawWinsOnProbNNReal_prefix_ne_zero_of_univ
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n))
    (hfull : G.rawWinsOnProbNNReal n σ Finset.univ ≠ 0) :
    G.rawWinsOnProbNNReal n σ I ≠ 0 :=
  G.rawWinsOnProbNNReal_ne_zero_of_subset n σ (by intro i _hi; simp) hfull

omit [DecidableEq A] in
theorem rawWinsOnProb_insert_le
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (j : Fin n) :
    G.rawWinsOnProb n σ (insert j I) ≤ G.rawWinsOnProb n σ I := by
  exact G.rawWinsOnProb_mono n σ (Finset.subset_insert j I)

omit [DecidableEq A] in
theorem rawWinsOnProb_univ_eq_rawRepeatWinProb
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) :
    G.rawWinsOnProb n σ Finset.univ = G.rawRepeatWinProb n σ := by
  classical
  calc
    G.rawWinsOnProb n σ Finset.univ
        =
      (FDist.iid G.q n).prob fun q => G.rawWinsOn n σ Finset.univ q :=
        G.rawWinsOnProb_eq_iid_prob n σ Finset.univ
    _ =
      (FDist.iid G.q n).prob fun q => G.rawRepeatWins n σ q :=
        FDist.prob_congr _ (fun q => G.rawWinsOn_univ_iff_rawRepeatWins n σ q)
    _ = G.rawRepeatWinProb n σ := rfl

/-- Probability that the strategy wins `I` and also wins coordinate `j`. -/
def rawWinsOnAndCoordinateProb
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (j : Fin n) : ℝ := by
  classical
  exact
    (FDist.iid G.q n).prob
      fun q => G.rawWinsOn n σ I q ∧ G.rawCoordinateWins n σ q j

/-- Conditional probability that coordinate `j` is won after conditioning on winning `I`. -/
def conditionedCoordinateWinProb
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : ℝ := by
  classical
  exact
    (G.conditionedQuestionsOnWins n σ I hI).prob
      fun q => G.rawCoordinateWins n σ q j

omit [DecidableEq A] in
@[simp]
theorem conditionedQuestions_rawWinsOn_prob_eq_one
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0) :
    (G.conditionedQuestionsOnWins n σ I hI).prob
        (fun q => G.rawWinsOn n σ I q) = 1 := by
  classical
  unfold conditionedQuestionsOnWins
  rw [FDist.cond_prob_self]

omit [DecidableEq A] in
theorem conditionedQuestions_rawWinsOn_subset_prob_eq_one
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {I J : Finset (Fin n)} (hJI : J ⊆ I)
    (hI : G.rawWinsOnProbNNReal n σ I ≠ 0) :
    (G.conditionedQuestionsOnWins n σ I hI).prob
        (fun q => G.rawWinsOn n σ J q) = 1 := by
  classical
  unfold conditionedQuestionsOnWins
  exact FDist.cond_prob_of_imp_eq_one _ _ _ hI
    (fun q hq => G.rawWinsOn_of_subset n σ hJI hq)

omit [DecidableEq A] in
theorem conditionedCoordinateWinProb_eq_one_of_mem
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    {j : Fin n} (hj : j ∈ I) :
    G.conditionedCoordinateWinProb n σ I hI j = 1 := by
  classical
  unfold conditionedCoordinateWinProb conditionedQuestionsOnWins
  exact FDist.cond_prob_of_imp_eq_one _ _ _ hI (fun q hq => hq j hj)

omit [DecidableEq A] in
@[simp]
theorem conditionedQuestionsOnWins_empty
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (h : G.rawWinsOnProbNNReal n σ ∅ ≠ 0) :
    G.conditionedQuestionsOnWins n σ ∅ h = FDist.iid G.q n := by
  classical
  unfold conditionedQuestionsOnWins
  have htrue : (FDist.iid G.q n).probNNReal (fun _ => True) ≠ 0 := by
    simp
  calc
    (FDist.iid G.q n).cond (fun q => G.rawWinsOn n σ ∅ q) h
        = (FDist.iid G.q n).cond (fun _ => True) htrue := by
          exact FDist.cond_congr _ (fun q => by simp) h htrue
    _ = FDist.iid G.q n := by
          simp

omit [DecidableEq A] in
theorem conditionedCoordinateWinProb_nonneg
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    0 ≤ G.conditionedCoordinateWinProb n σ I hI j := by
  classical
  unfold conditionedCoordinateWinProb
  exact (G.conditionedQuestionsOnWins n σ I hI).prob_nonneg _

omit [DecidableEq A] in
theorem conditionedCoordinateWinProb_le_one
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    G.conditionedCoordinateWinProb n σ I hI j ≤ 1 := by
  classical
  unfold conditionedCoordinateWinProb
  exact (G.conditionedQuestionsOnWins n σ I hI).prob_le_one _

omit [DecidableEq A] in
theorem conditionedCoordinateWinProb_eq_ratio
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    G.conditionedCoordinateWinProb n σ I hI j =
      G.rawWinsOnAndCoordinateProb n σ I j / G.rawWinsOnProb n σ I := by
  classical
  unfold conditionedCoordinateWinProb conditionedQuestionsOnWins
  unfold rawWinsOnAndCoordinateProb rawWinsOnProb rawWinsOnProbNNReal
  rw [FDist.cond_prob_eq]
  unfold FDist.prob
  rfl

omit [DecidableEq A] in
theorem conditionedCoordinateWinProb_eq_insert_ratio
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    G.conditionedCoordinateWinProb n σ I hI j =
      G.rawWinsOnProb n σ (insert j I) / G.rawWinsOnProb n σ I := by
  classical
  rw [conditionedCoordinateWinProb_eq_ratio]
  have hprob :
      G.rawWinsOnAndCoordinateProb n σ I j = G.rawWinsOnProb n σ (insert j I) := by
    unfold rawWinsOnAndCoordinateProb
    calc
      (FDist.iid G.q n).prob
          (fun q => G.rawWinsOn n σ I q ∧ G.rawCoordinateWins n σ q j)
          =
        (FDist.iid G.q n).prob fun q => G.rawWinsOn n σ (insert j I) q := by
          refine FDist.prob_congr _ ?_
          intro q
          have hiff := G.rawWinsOn_insert_iff n σ I j q
          constructor
          · intro h
            exact hiff.mpr ⟨h.2, h.1⟩
          · intro h
            exact ⟨(hiff.mp h).2, (hiff.mp h).1⟩
      _ = G.rawWinsOnProb n σ (insert j I) := by
          rw [G.rawWinsOnProb_eq_iid_prob n σ (insert j I)]
  rw [hprob]

omit [DecidableEq A] in
/-- One step of the conditioning chain: if `Pr[win I] ≠ 0` then
`Pr[win insert j I] = Pr[win j | win I] · Pr[win I]`. -/
theorem rawWinsOnProb_insert_eq_conditionedCoordinateWinProb_mul
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    G.rawWinsOnProb n σ (insert j I) =
      G.conditionedCoordinateWinProb n σ I hI j * G.rawWinsOnProb n σ I := by
  have hratio := G.conditionedCoordinateWinProb_eq_insert_ratio n σ I hI j
  have hden : G.rawWinsOnProb n σ I ≠ 0 := by
    unfold rawWinsOnProb
    exact_mod_cast hI
  rw [hratio]
  field_simp [hden]

end ProjectionGame

end

end Games
