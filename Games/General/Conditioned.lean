import Games.General.Basic

/-!
# Conditioned repeated general-game probabilities

For a strategy in the `n`-fold repetition of an arbitrary finite two-prover game, this file
studies the probability `rawWinsOnProb` of winning every coordinate in a set `I` (monotonicity,
the empty and full sets) and the conditional probability `conditionedCoordinateWinProb` of
winning coordinate `j` given that every coordinate in `I` is won.  The main identity is the
one-step chain rule
`Pr[win I ∪ {j}] = Pr[win j | win I] · Pr[win I]`
(`rawWinsOnProb_insert_eq_conditionedCoordinateWinProb_mul`).
-/

namespace Games

noncomputable section

namespace Game
open Probability

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

local instance rawWinsOnDecidable
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) :
    DecidablePred fun q => G.rawWinsOn n σ I q := by
  classical
  exact Classical.decPred _

local instance rawCoordinateWinsDecidable
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (j : Fin n) :
    DecidablePred fun q => G.rawCoordinateWins n σ q j := by
  classical
  exact Classical.decPred _

theorem rawWinsOnProb_pos_of_ne_zero
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0) :
    0 < G.rawWinsOnProb n σ I := by
  unfold rawWinsOnProb
  exact_mod_cast (pos_iff_ne_zero.mpr hI)

@[simp]
theorem rawWinsOnProb_empty
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) :
    G.rawWinsOnProb n σ ∅ = 1 := by
  unfold rawWinsOnProb
  simp

theorem rawWinsOnProb_mono
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {I J : Finset (Fin n)} (hIJ : I ⊆ J) :
    G.rawWinsOnProb n σ J ≤ G.rawWinsOnProb n σ I := by
  classical
  rw [G.rawWinsOnProb_eq_iid_prob n σ J, G.rawWinsOnProb_eq_iid_prob n σ I]
  exact (FDist.iid G.q n).prob_mono
    (fun q hJ => G.rawWinsOn_of_subset n σ hIJ hJ)

theorem rawWinsOnProbNNReal_ne_zero_of_subset
    (G : Game X Y A B) (n : ℕ)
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

theorem rawWinsOnProbNNReal_prefix_ne_zero_of_univ
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n))
    (hfull : G.rawWinsOnProbNNReal n σ Finset.univ ≠ 0) :
    G.rawWinsOnProbNNReal n σ I ≠ 0 :=
  G.rawWinsOnProbNNReal_ne_zero_of_subset n σ (by intro i _hi; simp) hfull

theorem rawWinsOnProb_insert_le
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (j : Fin n) :
    G.rawWinsOnProb n σ (insert j I) ≤ G.rawWinsOnProb n σ I :=
  G.rawWinsOnProb_mono n σ (Finset.subset_insert j I)

theorem rawWinsOnProb_univ_eq_rawRepeatWinProb
    (G : Game X Y A B) (n : ℕ)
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
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (j : Fin n) : ℝ := by
  classical
  exact
    (FDist.iid G.q n).prob
      fun q => G.rawWinsOn n σ I q ∧ G.rawCoordinateWins n σ q j

/-- Conditional probability that coordinate `j` is won after conditioning on winning `I`. -/
def conditionedCoordinateWinProb
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : ℝ := by
  classical
  exact
    (G.conditionedQuestionsOnWins n σ I hI).prob
      fun q => G.rawCoordinateWins n σ q j

@[simp]
theorem conditionedQuestions_rawWinsOn_prob_eq_one
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0) :
    (G.conditionedQuestionsOnWins n σ I hI).prob
        (fun q => G.rawWinsOn n σ I q) = 1 := by
  classical
  unfold conditionedQuestionsOnWins
  rw [FDist.cond_prob_self]

theorem conditionedQuestions_rawWinsOn_subset_prob_eq_one
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {I J : Finset (Fin n)} (hJI : J ⊆ I)
    (hI : G.rawWinsOnProbNNReal n σ I ≠ 0) :
    (G.conditionedQuestionsOnWins n σ I hI).prob
        (fun q => G.rawWinsOn n σ J q) = 1 := by
  classical
  unfold conditionedQuestionsOnWins
  exact FDist.cond_prob_of_imp_eq_one _ _ _ hI
    (fun q hq => G.rawWinsOn_of_subset n σ hJI hq)

theorem conditionedCoordinateWinProb_eq_one_of_mem
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    {j : Fin n} (hj : j ∈ I) :
    G.conditionedCoordinateWinProb n σ I hI j = 1 := by
  classical
  unfold conditionedCoordinateWinProb conditionedQuestionsOnWins
  exact FDist.cond_prob_of_imp_eq_one _ _ _ hI (fun q hq => hq j hj)

@[simp]
theorem conditionedQuestionsOnWins_empty
    (G : Game X Y A B) (n : ℕ)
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

theorem conditionedCoordinateWinProb_nonneg
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    0 ≤ G.conditionedCoordinateWinProb n σ I hI j := by
  classical
  unfold conditionedCoordinateWinProb
  exact (G.conditionedQuestionsOnWins n σ I hI).prob_nonneg _

theorem conditionedCoordinateWinProb_le_one
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    G.conditionedCoordinateWinProb n σ I hI j ≤ 1 := by
  classical
  unfold conditionedCoordinateWinProb
  exact (G.conditionedQuestionsOnWins n σ I hI).prob_le_one _

theorem conditionedCoordinateWinProb_eq_ratio
    (G : Game X Y A B) (n : ℕ)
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

theorem conditionedCoordinateWinProb_eq_insert_ratio
    (G : Game X Y A B) (n : ℕ)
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

/-- The one-step chain rule: if winning `I` has positive probability, then
`Pr[win insert j I] = Pr[win j | win I] · Pr[win I]`. -/
theorem rawWinsOnProb_insert_eq_conditionedCoordinateWinProb_mul
    (G : Game X Y A B) (n : ℕ)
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

end Game

end

end Games
