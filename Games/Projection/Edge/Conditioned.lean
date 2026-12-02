import Games.Projection.Edge.RawRepetition

/-!
# Conditioned repeated edge-sampled game probabilities

The edge-sampled analogue of `Games.Projection.Conditioned`: for a strategy of the `n`-fold
repeated edge-sampled projection game and a set `I` of coordinates, this file defines the
real-valued probability `rawWinsOnProb` that the strategy wins every coordinate of `I` (over the
i.i.d. tuple of hidden edges) and the probability `conditionedCoordinateWinProb` that it wins
coordinate `j` conditioned on winning `I`.  The main identity is
`Pr[win I ∪ {j}] = Pr[win j | win I] · Pr[win I]`
(`rawWinsOnProb_insert_eq_conditionedCoordinateWinProb_mul`), the step of the
coordinate-selection induction in Rao's parallel repetition proof.
-/

namespace Games

noncomputable section

namespace EdgeProjectionGame
open Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq A]

local instance rawWinsOnDecidable
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) :
    DecidablePred fun es => G.rawWinsOn n σ I es := by
  classical
  exact Classical.decPred _

local instance rawCoordinateWinsDecidable
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (j : Fin n) :
    DecidablePred fun es => G.rawCoordinateWins n σ es j := by
  classical
  exact Classical.decPred _

/-- Real-valued probability that a raw repeated strategy wins all coordinates in `I`. -/
def rawWinsOnProb
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) : ℝ :=
  (G.rawWinsOnProbNNReal n σ I : ℝ)

omit [DecidableEq A] in
theorem rawWinsOnProb_nonneg
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) :
    0 ≤ G.rawWinsOnProb n σ I := by
  unfold rawWinsOnProb
  exact_mod_cast (zero_le (a := G.rawWinsOnProbNNReal n σ I))

omit [DecidableEq A] in
theorem rawWinsOnProb_pos_of_ne_zero
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0) :
    0 < G.rawWinsOnProb n σ I := by
  unfold rawWinsOnProb
  exact_mod_cast (pos_iff_ne_zero.mpr hI)

omit [DecidableEq A] in
theorem rawWinsOnProb_le_one
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) :
    G.rawWinsOnProb n σ I ≤ 1 := by
  classical
  unfold rawWinsOnProb rawWinsOnProbNNReal
  exact_mod_cast ((FDist.iid G.q n).probNNReal_le_one fun es => G.rawWinsOn n σ I es)

omit [DecidableEq A] in
theorem rawWinsOnProb_eq_iid_prob
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) :
    G.rawWinsOnProb n σ I =
      (by
        classical
        exact (FDist.iid G.q n).prob fun es => G.rawWinsOn n σ I es) := by
  classical
  rfl

omit [DecidableEq A] in
@[simp]
theorem rawWinsOnProb_empty
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) :
    G.rawWinsOnProb n σ ∅ = 1 := by
  unfold rawWinsOnProb
  simp

omit [DecidableEq A] in
theorem rawWinsOnProb_mono
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {I J : Finset (Fin n)} (hIJ : I ⊆ J) :
    G.rawWinsOnProb n σ J ≤ G.rawWinsOnProb n σ I := by
  classical
  rw [G.rawWinsOnProb_eq_iid_prob n σ J, G.rawWinsOnProb_eq_iid_prob n σ I]
  exact (FDist.iid G.q n).prob_mono
    (fun es hJ => G.rawWinsOn_of_subset n σ hIJ hJ)

omit [DecidableEq A] in
theorem rawWinsOnProbNNReal_ne_zero_of_subset
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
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
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n))
    (hfull : G.rawWinsOnProbNNReal n σ Finset.univ ≠ 0) :
    G.rawWinsOnProbNNReal n σ I ≠ 0 :=
  G.rawWinsOnProbNNReal_ne_zero_of_subset n σ (by intro i _hi; simp) hfull

omit [DecidableEq A] in
theorem rawWinsOnProb_insert_le
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (j : Fin n) :
    G.rawWinsOnProb n σ (insert j I) ≤ G.rawWinsOnProb n σ I := by
  exact G.rawWinsOnProb_mono n σ (Finset.subset_insert j I)

omit [DecidableEq A] in
theorem rawWinsOnProb_univ_eq_rawRepeatWinProb
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) :
    G.rawWinsOnProb n σ Finset.univ = G.rawRepeatWinProb n σ := by
  classical
  calc
    G.rawWinsOnProb n σ Finset.univ
        =
      (FDist.iid G.q n).prob fun es => G.rawWinsOn n σ Finset.univ es :=
        G.rawWinsOnProb_eq_iid_prob n σ Finset.univ
    _ =
      (FDist.iid G.q n).prob fun es => G.rawRepeatWins n σ es :=
        FDist.prob_congr _ (fun es => G.rawWinsOn_univ_iff_rawRepeatWins n σ es)
    _ = G.rawRepeatWinProb n σ := rfl

/-- Probability that the strategy wins `I` and also wins coordinate `j`. -/
def rawWinsOnAndCoordinateProb
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (j : Fin n) : ℝ := by
  classical
  exact
    (FDist.iid G.q n).prob
      fun es => G.rawWinsOn n σ I es ∧ G.rawCoordinateWins n σ es j

/-- Conditional probability that coordinate `j` is won after conditioning on winning `I`. -/
def conditionedCoordinateWinProb
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : ℝ := by
  classical
  exact
    (G.conditionedEdgesOnWins n σ I hI).prob
      fun es => G.rawCoordinateWins n σ es j

omit [DecidableEq A] in
@[simp]
theorem conditionedEdges_rawWinsOn_prob_eq_one
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0) :
    (G.conditionedEdgesOnWins n σ I hI).prob
        (fun es => G.rawWinsOn n σ I es) = 1 := by
  classical
  unfold conditionedEdgesOnWins
  rw [FDist.cond_prob_self]

omit [DecidableEq A] in
theorem conditionedEdges_rawWinsOn_subset_prob_eq_one
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {I J : Finset (Fin n)} (hJI : J ⊆ I)
    (hI : G.rawWinsOnProbNNReal n σ I ≠ 0) :
    (G.conditionedEdgesOnWins n σ I hI).prob
        (fun es => G.rawWinsOn n σ J es) = 1 := by
  classical
  unfold conditionedEdgesOnWins
  exact FDist.cond_prob_of_imp_eq_one _ _ _ hI
    (fun es hes => G.rawWinsOn_of_subset n σ hJI hes)

omit [DecidableEq A] in
theorem conditionedCoordinateWinProb_eq_one_of_mem
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    {j : Fin n} (hj : j ∈ I) :
    G.conditionedCoordinateWinProb n σ I hI j = 1 := by
  classical
  unfold conditionedCoordinateWinProb conditionedEdgesOnWins
  exact FDist.cond_prob_of_imp_eq_one _ _ _ hI (fun es hes => hes j hj)

omit [DecidableEq A] in
@[simp]
theorem conditionedEdgesOnWins_empty
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (h : G.rawWinsOnProbNNReal n σ ∅ ≠ 0) :
    G.conditionedEdgesOnWins n σ ∅ h = FDist.iid G.q n := by
  classical
  unfold conditionedEdgesOnWins
  have htrue : (FDist.iid G.q n).probNNReal (fun _ => True) ≠ 0 := by
    simp
  calc
    (FDist.iid G.q n).cond (fun es => G.rawWinsOn n σ ∅ es) h
        = (FDist.iid G.q n).cond (fun _ => True) htrue := by
          exact FDist.cond_congr _ (fun es => by simp) h htrue
    _ = FDist.iid G.q n := by
          simp

omit [DecidableEq A] in
theorem conditionedCoordinateWinProb_nonneg
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    0 ≤ G.conditionedCoordinateWinProb n σ I hI j := by
  classical
  unfold conditionedCoordinateWinProb
  exact (G.conditionedEdgesOnWins n σ I hI).prob_nonneg _

omit [DecidableEq A] in
theorem conditionedCoordinateWinProb_le_one
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    G.conditionedCoordinateWinProb n σ I hI j ≤ 1 := by
  classical
  unfold conditionedCoordinateWinProb
  exact (G.conditionedEdgesOnWins n σ I hI).prob_le_one _

omit [DecidableEq A] in
theorem conditionedCoordinateWinProb_eq_ratio
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    G.conditionedCoordinateWinProb n σ I hI j =
      G.rawWinsOnAndCoordinateProb n σ I j / G.rawWinsOnProb n σ I := by
  classical
  unfold conditionedCoordinateWinProb conditionedEdgesOnWins
  unfold rawWinsOnAndCoordinateProb rawWinsOnProb rawWinsOnProbNNReal
  rw [FDist.cond_prob_eq]
  unfold FDist.prob
  rfl

omit [DecidableEq A] in
theorem conditionedCoordinateWinProb_eq_insert_ratio
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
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
          (fun es => G.rawWinsOn n σ I es ∧ G.rawCoordinateWins n σ es j)
          =
        (FDist.iid G.q n).prob fun es => G.rawWinsOn n σ (insert j I) es := by
          refine FDist.prob_congr _ ?_
          intro es
          have hiff := G.rawWinsOn_insert_iff n σ I j es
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
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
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

end EdgeProjectionGame

end

end Games
