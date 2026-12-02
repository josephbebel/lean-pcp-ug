import Probability.FDist.Information.RelativeEntropy
import Games.Projection.Conditioned
import Games.Strategy.CorrelatedSampling
import Games.Projection.CoordinateEmbedding
import Games.Projection.ToEdgeEmbedding
import Games.Rao.Averages
import Games.Rao.Edge.MainLemma
import Games.Rao.Edge.Paper.FixedEventProductLaw

/-!
# Rao's main lemma for projection games

This file proves `mainLemma_projection`, Rao's central coordinate-selection estimate for
projection games: after conditioning a repeated strategy on winning a selected set `S`, the
average win probability over the outside coordinates is at most `1 - ε + 100β`.  It contains the
question-movement estimates (the KL cost of conditioning, then Pinsker's inequality), the
reduction from local embeddings of coordinate views to the win estimate, and the
correlated-sampling construction of such embeddings on the repeated-question distributions.  The
embeddings used in the final proof come from the edge-sampled version of the lemma, applied to the
canonical edge presentation `G.toEdge`.
-/

namespace Games.Rao

noncomputable section

section
open Games.ProjectionGame Probability

universe uX uY uA uB

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq A]

/-- The number of coordinates outside the selected set. -/
def _root_.Games.ProjectionGame.outsideCard {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n)) \ S).card

@[simp]
theorem _root_.Games.ProjectionGame.outsideCard_empty {n : ℕ} :
    outsideCard (n := n) (∅ : Finset (Fin n)) = n := by
  simp [outsideCard]

@[simp]
theorem _root_.Games.ProjectionGame.outsideCard_univ {n : ℕ} :
    outsideCard (n := n) (Finset.univ : Finset (Fin n)) = 0 := by
  simp [outsideCard]

/-- `outsideCard` is the usual `n - S.card` because every `S : Finset (Fin n)` is a subset of
all coordinates. -/
theorem _root_.Games.ProjectionGame.outsideCard_eq_sub {n : ℕ} (S : Finset (Fin n)) :
    outsideCard S = n - S.card := by
  unfold outsideCard
  rw [Finset.card_sdiff_of_subset]
  · simp
  · intro i _hi
    simp

theorem _root_.Games.ProjectionGame.outsideCard_pos_of_card_lt {n : ℕ} {S : Finset (Fin n)}
    (hcard : S.card < n) :
    0 < outsideCard S := by
  rw [outsideCard_eq_sub]
  exact Nat.sub_pos_of_lt hcard

/-- If `S` has at most `k` coordinates, then at least `n - k` coordinates are outside it. -/
theorem _root_.Games.ProjectionGame.sub_le_outsideCard_of_card_le {n k : ℕ} {S : Finset (Fin n)}
    (hcard : S.card ≤ k) :
    n - k ≤ outsideCard S := by
  rw [outsideCard_eq_sub]
  exact Nat.sub_le_sub_left hcard n

/-- Strictly selecting fewer than `k` coordinates also leaves at least `n - k` outside. -/
theorem _root_.Games.ProjectionGame.sub_le_outsideCard_of_card_lt {n k : ℕ} {S : Finset (Fin n)}
    (hcard : S.card < k) :
    n - k ≤ outsideCard S :=
  sub_le_outsideCard_of_card_le (Nat.le_of_lt hcard)

/-- Real-valued version of `sub_le_outsideCard_of_card_le`. -/
theorem _root_.Games.ProjectionGame.sub_le_outsideCard_cast_of_card_le {n k : ℕ} {S : Finset (Fin n)}
    (hcard : S.card ≤ k) :
    ((n - k : ℕ) : ℝ) ≤ (outsideCard S : ℝ) := by
  exact_mod_cast sub_le_outsideCard_of_card_le hcard

/-- Real-valued version of `sub_le_outsideCard_of_card_lt`. -/
theorem _root_.Games.ProjectionGame.sub_le_outsideCard_cast_of_card_lt {n k : ℕ} {S : Finset (Fin n)}
    (hcard : S.card < k) :
    ((n - k : ℕ) : ℝ) ≤ (outsideCard S : ℝ) := by
  exact_mod_cast sub_le_outsideCard_of_card_lt hcard

omit [DecidableEq A] in
/-- The KL cost of conditioning the repeated question distribution, restricted to coordinates
outside `S`, is bounded by the logarithmic cost of the conditioning event. -/
theorem _root_.Games.ProjectionGame.sumOutside_conditionedQuestionCoordRelEnt_le_log_inv
    (G : ProjectionGame X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0) :
    (∑ i ∈ (Finset.univ : Finset (Fin n)) \ S,
      FDist.relEnt
        ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
        G.q)
      ≤ log2 ((G.rawWinsOnProb n σ S)⁻¹) := by
  classical
  have htotal :=
    FDist.conditioned_iid_coord_relEnt_sum_bound
      G.q n (fun q => G.rawWinsOn n σ S q) hS
  have hsubset :
      (∑ i ∈ (Finset.univ : Finset (Fin n)) \ S,
        FDist.relEnt
          (((FDist.iid G.q n).cond (fun q => G.rawWinsOn n σ S q) hS).map
            fun q => q i)
          G.q)
        ≤
          ∑ i : Fin n,
            FDist.relEnt
              (((FDist.iid G.q n).cond (fun q => G.rawWinsOn n σ S q) hS).map
                fun q => q i)
              G.q := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro i _hi
      simp
    · intro i _hi _houtside
      exact FDist.relEnt_conditioned_iid_coord_nonneg
        G.q n (fun q => G.rawWinsOn n σ S q) hS i
  change
    (∑ i ∈ (Finset.univ : Finset (Fin n)) \ S,
      FDist.relEnt
        (((FDist.iid G.q n).cond (fun q => G.rawWinsOn n σ S q) hS).map
          fun q => q i)
        G.q)
      ≤ log2 ((G.rawWinsOnProb n σ S)⁻¹)
  exact le_trans hsubset (by
    simpa [rawWinsOnProb, rawWinsOnProbNNReal, FDist.prob, log2_inv] using htotal)

omit [DecidableEq A] in
/-- Average form of `sumOutside_conditionedQuestionCoordRelEnt_le_log_inv`.  When there are no
outside coordinates, both sides reduce to zero by the empty-average convention. -/
theorem _root_.Games.ProjectionGame.avgOutside_conditionedQuestionCoordRelEnt_le_log_inv_div_outsideCard
    (G : ProjectionGame X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0) :
    avgOutside S
      (fun i =>
        FDist.relEnt
          ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
          G.q)
      ≤ log2 ((G.rawWinsOnProb n σ S)⁻¹) / (outsideCard S : ℝ) := by
  classical
  let T : Fin n → ℝ := fun i =>
    FDist.relEnt
      ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
      G.q
  have hsum :
      (∑ i ∈ (Finset.univ : Finset (Fin n)) \ S, T i)
        ≤ log2 ((G.rawWinsOnProb n σ S)⁻¹) := by
    simpa [T] using G.sumOutside_conditionedQuestionCoordRelEnt_le_log_inv n σ S hS
  by_cases hzero : outsideCard S = 0
  · have hcard : ((Finset.univ : Finset (Fin n)) \ S).card = 0 := by
      simpa [outsideCard] using hzero
    simp [avgOutside, avgOnFinset, outsideCard, hcard]
  · have hsout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty := by
      apply Finset.card_ne_zero.mp
      intro hcard
      exact hzero (by simpa [outsideCard] using hcard)
    have hcard_pos_nat : 0 < outsideCard S := Nat.pos_of_ne_zero hzero
    have hcard_pos : 0 < (outsideCard S : ℝ) := by exact_mod_cast hcard_pos_nat
    have havg :
        avgOutside S T =
          (∑ i ∈ (Finset.univ : Finset (Fin n)) \ S, T i) / (outsideCard S : ℝ) := by
      unfold avgOutside outsideCard
      rw [avgOnFinset_eq_div_of_nonempty hsout T]
    rw [show
      avgOutside S
        (fun i =>
          FDist.relEnt
            ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
            G.q) = avgOutside S T by rfl]
    rw [havg]
    exact div_le_div_of_nonneg_right hsum hcard_pos.le

omit [DecidableEq A] in
/-- Pinsker and the conditioned-product KL estimate bound the sum of outside coordinate-question
total-variation movements. -/
theorem _root_.Games.ProjectionGame.sumOutside_conditionedQuestionCoordTv_le_sqrt_log_inv
    (G : ProjectionGame X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0) :
    (∑ i ∈ (Finset.univ : Finset (Fin n)) \ S,
      FDist.tv
        ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
        G.q)
      ≤ Real.sqrt
        ((outsideCard S : ℝ) * log2 ((G.rawWinsOnProb n σ S)⁻¹)) := by
  classical
  let U : Finset (Fin n) := (Finset.univ : Finset (Fin n)) \ S
  let tvErr : Fin n → ℝ := fun i =>
    FDist.tv
      ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
      G.q
  let klErr : Fin n → ℝ := fun i =>
    FDist.relEnt
      ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
      G.q
  have hsq : ∀ i : Fin n, i ∈ U → tvErr i ^ 2 ≤ klErr i := by
    intro i _hi
    have hpin :=
      FDist.pinsker_loose
        (((FDist.iid G.q n).cond (fun q => G.rawWinsOn n σ S q) hS).map
          fun q => q i)
        G.q
        (FDist.conditioned_iid_coord_ac G.q n (fun q => G.rawWinsOn n σ S q) hS i)
    change tvErr i ^ 2 ≤ klErr i
    exact hpin
  have htv :=
    sumOnFinset_le_sqrt_card_mul_sum_of_sq_le U tvErr klErr hsq
  have hkl : (∑ i ∈ U, klErr i) ≤ log2 ((G.rawWinsOnProb n σ S)⁻¹) := by
    simpa [U, klErr] using G.sumOutside_conditionedQuestionCoordRelEnt_le_log_inv n σ S hS
  have hcard : (U.card : ℝ) = (outsideCard S : ℝ) := by
    rfl
  have hprod :
      (U.card : ℝ) * ∑ i ∈ U, klErr i ≤
        (outsideCard S : ℝ) * log2 ((G.rawWinsOnProb n σ S)⁻¹) := by
    rw [hcard]
    exact mul_le_mul_of_nonneg_left hkl (Nat.cast_nonneg (outsideCard S))
  calc
    (∑ i ∈ (Finset.univ : Finset (Fin n)) \ S,
      FDist.tv
        ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
        G.q)
        = ∑ i ∈ U, tvErr i := by rfl
    _ ≤ Real.sqrt ((U.card : ℝ) * ∑ i ∈ U, klErr i) := htv
    _ ≤ Real.sqrt
        ((outsideCard S : ℝ) * log2 ((G.rawWinsOnProb n σ S)⁻¹)) :=
      Real.sqrt_le_sqrt hprod

omit [DecidableEq A] in
/-- The density hypothesis in Rao's main lemma bounds the logarithmic cost of conditioning on
winning `S`. -/
theorem _root_.Games.ProjectionGame.logInv_rawWinsOnProb_le_beta_sq_mul_outsideCard
    (G : ProjectionGame X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    log2 ((G.rawWinsOnProb n σ S)⁻¹) ≤ β ^ 2 * (outsideCard S : ℝ) := by
  have hprob_pos := G.rawWinsOnProb_pos_of_ne_zero n σ S hS
  have hdense' :
      pow2 (-(β ^ 2 * (outsideCard S : ℝ))) ≤ G.rawWinsOnProb n σ S := by
    convert hdense using 1
    ring_nf
  exact log2_inv_le_of_pow2_neg_le hprob_pos hdense'

omit [DecidableEq A] in
/-- Under Rao's density hypothesis, the average outside coordinate-question KL movement is at most
`β²`. -/
theorem _root_.Games.ProjectionGame.avgOutside_conditionedQuestionCoordRelEnt_le_beta_sq
    (G : ProjectionGame X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i =>
        FDist.relEnt
          ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
          G.q)
      ≤ β ^ 2 := by
  have havg :=
    G.avgOutside_conditionedQuestionCoordRelEnt_le_log_inv_div_outsideCard n σ S hS
  by_cases hzero : outsideCard S = 0
  · have hcard : ((Finset.univ : Finset (Fin n)) \ S).card = 0 := by
      simpa [outsideCard] using hzero
    simp [avgOutside, avgOnFinset, hcard, sq_nonneg β]
  · have hcard_pos_nat : 0 < outsideCard S := Nat.pos_of_ne_zero hzero
    have hcard_pos : 0 < (outsideCard S : ℝ) := by exact_mod_cast hcard_pos_nat
    have hlog :=
      G.logInv_rawWinsOnProb_le_beta_sq_mul_outsideCard n σ S hS hdense
    have hdiv :
        log2 ((G.rawWinsOnProb n σ S)⁻¹) / (outsideCard S : ℝ) ≤ β ^ 2 := by
      rw [div_le_iff₀ hcard_pos]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hlog
    exact le_trans havg hdiv

omit [DecidableEq A] in
/-- Under Rao's density hypothesis, the average outside coordinate-question total-variation
movement is at most `β`. -/
theorem _root_.Games.ProjectionGame.avgOutside_conditionedQuestionCoordTv_le_beta
    (G : ProjectionGame X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i =>
        FDist.tv
          ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
          G.q)
      ≤ β := by
  let U : Finset (Fin n) := (Finset.univ : Finset (Fin n)) \ S
  let tvErr : Fin n → ℝ := fun i =>
    FDist.tv
      ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
      G.q
  by_cases hzero : outsideCard S = 0
  · have hcard : U.card = 0 := by
      simpa [U, outsideCard] using hzero
    simp [avgOutside, avgOnFinset, U, hcard, hβ]
  · have hsout : U.Nonempty := by
      apply Finset.card_ne_zero.mp
      intro hcard
      exact hzero (by simpa [U, outsideCard] using hcard)
    have hcard_pos_nat : 0 < outsideCard S := Nat.pos_of_ne_zero hzero
    have hcard_pos : 0 < (outsideCard S : ℝ) := by exact_mod_cast hcard_pos_nat
    have hcard_nonneg : 0 ≤ (outsideCard S : ℝ) := le_of_lt hcard_pos
    have hsumTv :
        (∑ i ∈ U, tvErr i) ≤
          Real.sqrt
            ((outsideCard S : ℝ) * log2 ((G.rawWinsOnProb n σ S)⁻¹)) := by
      simpa [U, tvErr] using G.sumOutside_conditionedQuestionCoordTv_le_sqrt_log_inv n σ S hS
    have hlog :=
      G.logInv_rawWinsOnProb_le_beta_sq_mul_outsideCard n σ S hS hdense
    have hsqrt :
        Real.sqrt ((outsideCard S : ℝ) * log2 ((G.rawWinsOnProb n σ S)⁻¹)) ≤
          β * (outsideCard S : ℝ) := by
      calc
        Real.sqrt ((outsideCard S : ℝ) * log2 ((G.rawWinsOnProb n σ S)⁻¹))
            ≤ Real.sqrt ((β * (outsideCard S : ℝ)) ^ 2) := by
              apply Real.sqrt_le_sqrt
              calc
                (outsideCard S : ℝ) * log2 ((G.rawWinsOnProb n σ S)⁻¹)
                    ≤ (outsideCard S : ℝ) * (β ^ 2 * (outsideCard S : ℝ)) := by
                      exact mul_le_mul_of_nonneg_left hlog hcard_nonneg
                _ = (β * (outsideCard S : ℝ)) ^ 2 := by
                      ring
        _ = β * (outsideCard S : ℝ) := by
              exact Real.sqrt_sq (mul_nonneg hβ hcard_nonneg)
    have havg :
        avgOutside S tvErr =
          (∑ i ∈ U, tvErr i) / (outsideCard S : ℝ) := by
      unfold avgOutside outsideCard U
      rw [avgOnFinset_eq_div_of_nonempty hsout tvErr]
    rw [show
      avgOutside S
        (fun i =>
          FDist.tv
            ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
            G.q) = avgOutside S tvErr by rfl]
    rw [havg]
    calc
      (∑ i ∈ U, tvErr i) / (outsideCard S : ℝ)
          ≤ (β * (outsideCard S : ℝ)) / (outsideCard S : ℝ) := by
            exact div_le_div_of_nonneg_right (le_trans hsumTv hsqrt) hcard_pos.le
      _ = β := by
            field_simp [ne_of_gt hcard_pos]

omit [DecidableEq A] in
/-- Under Rao's density hypothesis, the per-coordinate error `20 · TV + 80β`, where `TV` is the
total-variation distance between the conditioned question marginal at coordinate `i` and `G.q`,
averages over the outside coordinates to at most `100β`.  This is the error the local
embeddings of coordinate views achieve. -/
theorem _root_.Games.ProjectionGame.avgOutside_linearConditionedQuestionCoordTvError_le
    (G : ProjectionGame X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i =>
        20 *
            FDist.tv
              ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
              G.q +
          80 * β)
      ≤ 100 * β := by
  let tvErr : Fin n → ℝ := fun i =>
    FDist.tv
      ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
      G.q
  have htv : avgOutside S tvErr ≤ β := by
    simpa [tvErr] using
      G.avgOutside_conditionedQuestionCoordTv_le_beta n σ S hβ hS hdense
  have hconst : 0 ≤ 80 * β := by nlinarith
  have havg :
      avgOutside S (fun i => 20 * tvErr i + 80 * β)
        ≤ 80 * β + avgOutside S (fun i => 20 * tvErr i) := by
    exact avgOutside_le_const_add_avgOutside_of_forall_le S
      (fun i => 20 * tvErr i + 80 * β)
      (fun i => 20 * tvErr i)
      hconst
      (by
        intro i _hi
        ring_nf
        exact le_rfl)
  have hscaled : avgOutside S (fun i => 20 * tvErr i) ≤ 20 * β := by
    rw [avgOutside_const_mul]
    nlinarith
  change avgOutside S (fun i => 20 * tvErr i + 80 * β) ≤ 100 * β
  linarith

omit [DecidableEq A] in
/-- Existence form of the average outside coordinate-question KL bound. -/
theorem _root_.Games.ProjectionGame.exists_outside_conditionedQuestionCoordRelEnt_le_beta_sq
    (G : ProjectionGame X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    ∃ i : Fin n,
      i ∉ S ∧
        FDist.relEnt
          ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
          G.q ≤ β ^ 2 := by
  let f : Fin n → ℝ := fun i =>
      FDist.relEnt
        ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
        G.q
  have havg : avgOutside S f ≤ β ^ 2 :=
    G.avgOutside_conditionedQuestionCoordRelEnt_le_beta_sq n σ S hS hdense
  rcases exists_outside_le_of_avgOutside_le (S := S) f hout havg with ⟨i, hi, hle⟩
  dsimp [f] at hle
  exact ⟨i, hi, hle⟩

omit [DecidableEq A] in
/-- Existence form of the average outside coordinate-question total-variation bound. -/
theorem _root_.Games.ProjectionGame.exists_outside_conditionedQuestionCoordTv_le_beta
    (G : ProjectionGame X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 ≤ β)
    (hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    ∃ i : Fin n,
      i ∉ S ∧
        FDist.tv
          ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
          G.q ≤ β := by
  let f : Fin n → ℝ := fun i =>
      FDist.tv
        ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
        G.q
  have havg : avgOutside S f ≤ β :=
    G.avgOutside_conditionedQuestionCoordTv_le_beta n σ S hβ hS hdense
  rcases exists_outside_le_of_avgOutside_le (S := S) f hout havg with ⟨i, hi, hle⟩
  dsimp [f] at hle
  exact ⟨i, hi, hle⟩

omit [DecidableEq A] in
/-- If every outside coordinate transcript has a local embedding with error `errors i`, then the
average outside conditional win probability is at most the base game value plus the average
embedding error. -/
theorem _root_.Games.ProjectionGame.avgOutside_conditionedCoordinateWinProb_le_value_add_avgError
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (errors : Fin n → ℝ)
    (hemb :
      ∀ i : Fin n, i ∉ S →
        Embedding G.q (G.conditionedCoordinateTranscript n σ S hS i) (errors i)) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ G.value + avgOutside S errors := by
  exact avgOutside_le_const_add_avgOutside_of_forall_le S
    (fun i => G.conditionedCoordinateWinProb n σ S hS i)
    errors
    (G.value_nonneg)
    (by
      intro i hi
      exact G.conditionedCoordinateWinProb_le_value_add_error n σ S hS i (hemb i hi))

omit [DecidableEq A] in
/-- Rao's main average estimate follows from embeddings whose average error is at most `100β`.
The embeddings are supplied in `viewEmbeddings_of_rao_conditions_avg`. -/
theorem _root_.Games.ProjectionGame.avgOutside_conditionedCoordinateWinProb_le_of_avgEmbeddingError
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (errors : Fin n → ℝ)
    (havg : avgOutside S errors ≤ 100 * β)
    (hemb :
      ∀ i : Fin n, i ∉ S →
        Embedding G.q (G.conditionedCoordinateTranscript n σ S hS i) (errors i)) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 100 * β := by
  have hbridge :=
    G.avgOutside_conditionedCoordinateWinProb_le_value_add_avgError n σ S hS errors hemb
  linarith

omit [DecidableEq A] in
/-- Version of `avgOutside_conditionedCoordinateWinProb_le_of_avgEmbeddingError` where the
available embeddings target the richer coordinate-view distribution.  The repeated strategy
postprocesses those views into the answer transcript. -/
theorem _root_.Games.ProjectionGame.avgOutside_conditionedCoordinateWinProb_le_of_avgViewEmbeddingError
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (errors : Fin n → ℝ)
    (havg : avgOutside S errors ≤ 100 * β)
    (hemb :
      ∀ i : Fin n, i ∉ S →
        Embedding G.q (G.conditionedCoordinateViews n σ S hS i) (errors i)) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 100 * β :=
  G.avgOutside_conditionedCoordinateWinProb_le_of_avgEmbeddingError n σ S hval hS errors havg
    (fun i hi =>
      G.conditionedCoordinateTranscript_embedding_of_view_embedding n σ S hS i (hemb i hi))

omit [DecidableEq A] in
/-- Rao's average win estimate follows once each outside coordinate-view distribution embeds with
error `20` times its conditioned question-marginal TV distance plus `80β`. -/
theorem _root_.Games.ProjectionGame.avgOutside_conditionedCoordinateWinProb_le_of_linearViewEmbeddings
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (hemb :
      ∀ i : Fin n, i ∉ S →
        Embedding G.q (G.conditionedCoordinateViews n σ S hS i)
          (20 *
              FDist.tv
                ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
                G.q +
            80 * β)) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 100 * β := by
  let errors : Fin n → ℝ := fun i =>
    20 *
        FDist.tv
          ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
          G.q +
      80 * β
  have havg : avgOutside S errors ≤ 100 * β := by
    simpa [errors] using
      G.avgOutside_linearConditionedQuestionCoordTvError_le n σ S hβ hS hdense
  exact G.avgOutside_conditionedCoordinateWinProb_le_of_avgViewEmbeddingError
    n σ S hval hS errors havg (by
      intro i hi
      exact hemb i hi)

omit [DecidableEq A] in
/-- The finite family of repeated-question distributions conditioned on winning `I` and on
Alice's question `x` (resp. Bob's question `y`) at coordinate `j`, for all `x` and `y`.  These
are the distributions the correlated-sampling protocol samples from. -/
def _root_.Games.ProjectionGame.referenceDistributions
    (G : ProjectionGame X Y A B)
    [DecidableEq X] [DecidableEq Y]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : Finset (FDist (Fin n → X × Y)) := by
  classical
  exact
    (Finset.univ.image fun x : X => G.conditionedRawQuestionsGivenAliceCoord n σ I hI j x) ∪
      (Finset.univ.image fun y : Y => G.conditionedRawQuestionsGivenBobCoord n σ I hI j y)

omit [DecidableEq A] in
/-- Alice's coordinate-indexed repeated-question distribution as a member of
`referenceDistributions`. -/
def _root_.Games.ProjectionGame.referenceDA
    (G : ProjectionGame X Y A B)
    [DecidableEq X] [DecidableEq Y]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (x : X) :
    {D : FDist (Fin n → X × Y) // D ∈ G.referenceDistributions n σ I hI j} := by
  classical
  refine ⟨G.conditionedRawQuestionsGivenAliceCoord n σ I hI j x, ?_⟩
  simp [referenceDistributions]

omit [DecidableEq A] in
/-- Bob's coordinate-indexed repeated-question distribution as a member of
`referenceDistributions`. -/
def _root_.Games.ProjectionGame.referenceDB
    (G : ProjectionGame X Y A B)
    [DecidableEq X] [DecidableEq Y]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (y : Y) :
    {D : FDist (Fin n → X × Y) // D ∈ G.referenceDistributions n σ I hI j} := by
  classical
  refine ⟨G.conditionedRawQuestionsGivenBobCoord n σ I hI j y, ?_⟩
  simp [referenceDistributions]

omit [DecidableEq A] in
/-- Alice's local postprocessing of a shared repeated-question vector: reveal the Alice view. -/
def _root_.Games.ProjectionGame.referencePhi
    (_G : ProjectionGame X Y A B) (n : ℕ)
    (_x : X) (q : Fin n → X × Y) : Fin n → X :=
  qx q

omit [DecidableEq A] in
/-- Bob's local postprocessing of a shared repeated-question vector: reveal the Bob view. -/
def _root_.Games.ProjectionGame.referencePsi
    (_G : ProjectionGame X Y A B) (n : ℕ)
    (_y : Y) (q : Fin n → X × Y) : Fin n → Y :=
  qy q

omit [DecidableEq A] in
theorem _root_.Games.ProjectionGame.sameSampleKernel_reference_eq_alice
    (G : ProjectionGame X Y A B)
    [DecidableEq X] [DecidableEq Y]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (xy : X × Y) :
    LocalKernel.sameSampleKernel
        (G.referenceDA n σ I hI j)
        (G.referencePhi n)
        (G.referencePsi n) xy =
      G.conditionedAliceReferenceSameSampleKernel n σ I hI j xy := by
  rfl

omit [DecidableEq A] in
theorem _root_.Games.ProjectionGame.sameSampleKernelRight_reference_eq_bob
    (G : ProjectionGame X Y A B)
    [DecidableEq X] [DecidableEq Y]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (xy : X × Y) :
    LocalKernel.sameSampleKernelRight
        (G.referenceDB n σ I hI j)
        (G.referencePhi n)
        (G.referencePsi n) xy =
      G.conditionedBobReferenceSameSampleKernel n σ I hI j xy := by
  rfl

omit [DecidableEq A] in
theorem _root_.Games.ProjectionGame.sameSampleOutput_reference_eq_alice
    (G : ProjectionGame X Y A B)
    [DecidableEq X] [DecidableEq Y]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).bind
        (LocalKernel.sameSampleKernel
          (G.referenceDA n σ I hI j)
          (G.referencePhi n)
          (G.referencePsi n)) =
      G.conditionedAliceReferenceSameSampleOutput n σ I hI j := by
  classical
  unfold conditionedAliceReferenceSameSampleOutput
  congr

omit [DecidableEq A] in
theorem _root_.Games.ProjectionGame.sameSampleOutput_reference_eq_bob
    (G : ProjectionGame X Y A B)
    [DecidableEq X] [DecidableEq Y]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).bind
        (LocalKernel.sameSampleKernelRight
          (G.referenceDB n σ I hI j)
          (G.referencePhi n)
          (G.referencePsi n)) =
      G.conditionedBobReferenceSameSampleOutput n σ I hI j := by
  classical
  unfold conditionedBobReferenceSameSampleOutput
  congr

omit [DecidableEq A] in
/-- Alice-reference correlated-local embedding data at coordinate `j`, built from a
correlated-sampling protocol on `referenceDistributions` with error `η`, a bound `δ` on the
expected mismatch cost, and a bound `ideal` on the distance between the same-sample output and
the conditioned coordinate-view kernel output, with `δ + ideal ≤ ε`. -/
def _root_.Games.ProjectionGame.correlatedLocalEmbeddingData_of_referenceProtocol
    (G : ProjectionGame X Y A B)
    [DecidableEq X] [DecidableEq Y]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n)
    {η δ ideal ε : ℝ}
    (P :
      FDist.CorrProtocolApprox.{_, _} (Fin n → X × Y)
        (G.referenceDistributions n σ I hI j) η)
    (hmismatch :
      (∑ xy, (((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).p xy : ℝ) *
        (2 *
            FDist.tv
              (G.referenceDA n σ I hI j xy.1).val
              (G.referenceDB n σ I hI j xy.2).val +
          η)) ≤ δ)
    (hideal :
      FDist.tv
        (G.conditionedAliceReferenceSameSampleOutput n σ I hI j)
        (G.conditionedCoordinateViewKernelOutput n σ I hI j) ≤ ideal)
    (htotal : δ + ideal ≤ ε) :
    LocalKernel.CorrLocalEmbeddingData.{max uX uY, max uX uY}
      X Y (Fin n → X) (Fin n → Y)
      ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j)
      (G.conditionedCoordinateViewKernelOutput n σ I hI j) ε where
  Ω := Fin n → X × Y
  Ds := G.referenceDistributions n σ I hI j
  η := η
  P := P
  DA := G.referenceDA n σ I hI j
  DB := G.referenceDB n σ I hI j
  φ := G.referencePhi n
  ψ := G.referencePsi n
  delta := δ
  ideal := ideal
  mismatch_le := hmismatch
  ideal_le := by
    rw [G.sameSampleOutput_reference_eq_alice n σ I hI j]
    exact hideal
  total_le := htotal

omit [DecidableEq A] in
/-- Bob-reference version of `correlatedLocalEmbeddingData_of_referenceProtocol`. -/
def _root_.Games.ProjectionGame.correlatedLocalEmbeddingDataRight_of_referenceProtocol
    (G : ProjectionGame X Y A B)
    [DecidableEq X] [DecidableEq Y]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n)
    {η δ ideal ε : ℝ}
    (P :
      FDist.CorrProtocolApprox.{_, _} (Fin n → X × Y)
        (G.referenceDistributions n σ I hI j) η)
    (hmismatch :
      (∑ xy, (((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).p xy : ℝ) *
        (2 *
            FDist.tv
              (G.referenceDA n σ I hI j xy.1).val
              (G.referenceDB n σ I hI j xy.2).val +
          η)) ≤ δ)
    (hideal :
      FDist.tv
        (G.conditionedBobReferenceSameSampleOutput n σ I hI j)
        (G.conditionedCoordinateViewKernelOutput n σ I hI j) ≤ ideal)
    (htotal : δ + ideal ≤ ε) :
    LocalKernel.CorrLocalEmbeddingDataRight.{max uX uY, max uX uY}
      X Y (Fin n → X) (Fin n → Y)
      ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j)
      (G.conditionedCoordinateViewKernelOutput n σ I hI j) ε where
  Ω := Fin n → X × Y
  Ds := G.referenceDistributions n σ I hI j
  η := η
  P := P
  DA := G.referenceDA n σ I hI j
  DB := G.referenceDB n σ I hI j
  φ := G.referencePhi n
  ψ := G.referencePsi n
  delta := δ
  ideal := ideal
  mismatch_le := hmismatch
  ideal_le := by
    rw [G.sameSampleOutput_reference_eq_bob n σ I hI j]
    exact hideal
  total_le := htotal

omit [DecidableEq A] in
/-- Alice-reference correlated-local data gives local kernels approximating the conditioned
coordinate-view kernel output. -/
def _root_.Games.ProjectionGame.localKernelApprox_of_corrLocalEmbeddingData
    (G : ProjectionGame X Y A B)
    [DecidableEq X] [DecidableEq Y]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdata :
      ∀ i : Fin n, i ∉ S →
        LocalKernel.CorrLocalEmbeddingData.{max uX uY, max uX uY}
          X Y (Fin n → X) (Fin n → Y)
          ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
          (G.conditionedCoordinateViewKernelOutput n σ S hS i)
          (19 *
              FDist.tv
                ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
                G.q +
            80 * β)) :
    ∀ i : Fin n, i ∉ S →
      { K : LocalKernel X Y (Fin n → X) (Fin n → Y) //
        FDist.tv
          (LocalKernel.output
            ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i) K)
          (G.conditionedCoordinateViewKernelOutput n σ S hS i)
          ≤
            19 *
                FDist.tv
                  ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
                  G.q +
              80 * β } := by
  intro i hi
  exact (hdata i hi).toKernel

omit [DecidableEq A] in
/-- Bob-reference correlated-local data gives local kernels approximating the conditioned
coordinate-view kernel output. -/
def _root_.Games.ProjectionGame.localKernelApprox_of_rightCorrLocalEmbeddingData
    (G : ProjectionGame X Y A B)
    [DecidableEq X] [DecidableEq Y]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdata :
      ∀ i : Fin n, i ∉ S →
        LocalKernel.CorrLocalEmbeddingDataRight.{max uX uY, max uX uY}
          X Y (Fin n → X) (Fin n → Y)
          ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
          (G.conditionedCoordinateViewKernelOutput n σ S hS i)
          (19 *
              FDist.tv
                ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
                G.q +
            80 * β)) :
    ∀ i : Fin n, i ∉ S →
      { K : LocalKernel X Y (Fin n → X) (Fin n → Y) //
        FDist.tv
          (LocalKernel.output
            ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i) K)
          (G.conditionedCoordinateViewKernelOutput n σ S hS i)
          ≤
            19 *
                FDist.tv
                  ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
                  G.q +
              80 * β } := by
  intro i hi
  exact (hdata i hi).toKernel

omit [DecidableEq A] in
/-- Alice-reference correlated-local data gives conditioned-marginal coordinate-view
embeddings. -/
def _root_.Games.ProjectionGame.conditionedMarginalViewEmbeddings_of_corrLocalEmbeddingData
    (G : ProjectionGame X Y A B)
    [DecidableEq X] [DecidableEq Y]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdata :
      ∀ i : Fin n, i ∉ S →
        LocalKernel.CorrLocalEmbeddingData.{max uX uY, max uX uY}
          X Y (Fin n → X) (Fin n → Y)
          ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
          (G.conditionedCoordinateViewKernelOutput n σ S hS i)
          (19 *
              FDist.tv
                ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
                G.q +
            80 * β)) :
    ∀ i : Fin n, i ∉ S →
      Embedding
        ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
        (G.conditionedCoordinateViews n σ S hS i)
        (19 *
            FDist.tv
              ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
              G.q +
          80 * β) := by
  intro i hi
  let K := G.localKernelApprox_of_corrLocalEmbeddingData n σ S hS hdata i hi
  exact G.conditionedCoordinateViews_embedding_of_kernelOutput_close_linear n σ S hS i
    K.val K.property

omit [DecidableEq A] in
/-- Bob-reference correlated-local data gives conditioned-marginal coordinate-view embeddings. -/
def _root_.Games.ProjectionGame.conditionedMarginalViewEmbeddings_of_rightCorrLocalEmbeddingData
    (G : ProjectionGame X Y A B)
    [DecidableEq X] [DecidableEq Y]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdata :
      ∀ i : Fin n, i ∉ S →
        LocalKernel.CorrLocalEmbeddingDataRight.{max uX uY, max uX uY}
          X Y (Fin n → X) (Fin n → Y)
          ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
          (G.conditionedCoordinateViewKernelOutput n σ S hS i)
          (19 *
              FDist.tv
                ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
                G.q +
            80 * β)) :
    ∀ i : Fin n, i ∉ S →
      Embedding
        ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
        (G.conditionedCoordinateViews n σ S hS i)
        (19 *
            FDist.tv
              ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
              G.q +
          80 * β) := by
  intro i hi
  let K := G.localKernelApprox_of_rightCorrLocalEmbeddingData n σ S hS hdata i hi
  exact G.conditionedCoordinateViews_embedding_of_kernelOutput_close_linear n σ S hS i
    K.val K.property

omit [DecidableEq A] in
/-- Rao's average conditional-win estimate `≤ 1 - ε + 100β` from Alice-reference correlated-local
embedding data with error `19 · TV + 80β` at every outside coordinate (the embeddings are
transferred to source `G.q` at the cost of one more `TV`). -/
theorem _root_.Games.ProjectionGame.avgOutside_conditionedCoordinateWinProb_le_of_corrLocalEmbeddingData
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (hdata :
      ∀ i : Fin n, i ∉ S →
        LocalKernel.CorrLocalEmbeddingData.{max uX uY, max uX uY}
          X Y (Fin n → X) (Fin n → Y)
          ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
          (G.conditionedCoordinateViewKernelOutput n σ S hS i)
          (19 *
              FDist.tv
                ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
                G.q +
            80 * β)) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 100 * β := by
  exact G.avgOutside_conditionedCoordinateWinProb_le_of_linearViewEmbeddings
    n σ S hval hβ hS hdense
    (fun i hi =>
      G.conditionedCoordinateViews_embedding_changeSource_linear n σ S hS i
        ((G.conditionedMarginalViewEmbeddings_of_corrLocalEmbeddingData n σ S hS hdata)
          i hi))

omit [DecidableEq A] in
/-- Bob-reference version of
`avgOutside_conditionedCoordinateWinProb_le_of_corrLocalEmbeddingData`. -/
theorem _root_.Games.ProjectionGame.avgOutside_conditionedCoordinateWinProb_le_of_rightCorrLocalEmbeddingData
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (hdata :
      ∀ i : Fin n, i ∉ S →
        LocalKernel.CorrLocalEmbeddingDataRight.{max uX uY, max uX uY}
          X Y (Fin n → X) (Fin n → Y)
          ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
          (G.conditionedCoordinateViewKernelOutput n σ S hS i)
          (19 *
              FDist.tv
                ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
                G.q +
            80 * β)) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 100 * β := by
  exact G.avgOutside_conditionedCoordinateWinProb_le_of_linearViewEmbeddings
    n σ S hval hβ hS hdense
    (fun i hi =>
      G.conditionedCoordinateViews_embedding_changeSource_linear n σ S hS i
        ((G.conditionedMarginalViewEmbeddings_of_rightCorrLocalEmbeddingData n σ S hS hdata)
          i hi))

omit [DecidableEq A] in
/-- The statement, as a `Prop`, that under the density and outside-size hypotheses every outside
coordinate admits correlated-local embedding data with error `19 · TV + 80β`: local distributions
over an auxiliary sample space, a finite correlated-sampling protocol for those distributions, and
an ideal same-sample kernel close to the global conditional kernel.  It is not asserted here. -/
def _root_.Games.ProjectionGame.correlatedLocalEmbeddingData_of_rao_conditions
    (G : ProjectionGame X Y A B)
    [DecidableEq X] [DecidableEq Y]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (_hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (_hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (_hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) : Prop :=
    ∀ i : Fin n, i ∉ S →
      Nonempty
        (LocalKernel.CorrLocalEmbeddingData.{max uX uY, max uX uY}
        X Y (Fin n → X) (Fin n → Y)
        ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
        (G.conditionedCoordinateViewKernelOutput n σ S hS i)
        (19 *
            FDist.tv
              ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
              G.q +
          80 * β))

omit [DecidableEq A] in
/-- The pointwise statement, as a `Prop`, that every outside coordinate admits a local kernel
approximating the conditioned coordinate-view output with error `19 · TV + 80β`.

This is stronger than what `mainLemma_projection` needs; that theorem uses the averaged
embeddings of `viewEmbeddings_of_rao_conditions_avg`. -/
def _root_.Games.ProjectionGame.localKernelApprox_of_rao_conditions
    (G : ProjectionGame X Y A B)
    [DecidableEq X] [DecidableEq Y]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (_hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (_hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (_hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) : Prop :=
    ∀ i : Fin n, i ∉ S →
      Nonempty
      ({ K : LocalKernel X Y (Fin n → X) (Fin n → Y) //
        FDist.tv
          (LocalKernel.output
            ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i) K)
          (G.conditionedCoordinateViewKernelOutput n σ S hS i)
          ≤
            19 *
                FDist.tv
                  ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
                  G.q +
              80 * β })

omit [DecidableEq A] in
/-- The pointwise statement, as a `Prop`, that every outside coordinate admits a
conditioned-marginal coordinate-view embedding with error `19 · TV + 80β`. -/
def _root_.Games.ProjectionGame.conditionedMarginalViewEmbeddings_of_rao_conditions
    (G : ProjectionGame X Y A B)
    [DecidableEq X] [DecidableEq Y]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (_hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (_hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (_hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) : Prop :=
    ∀ i : Fin n, i ∉ S →
      Nonempty
        (Embedding
        ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
        (G.conditionedCoordinateViews n σ S hS i)
        (19 *
            FDist.tv
              ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
              G.q +
          80 * β))

omit [DecidableEq A] in
/-- The pointwise statement, as a `Prop`, that every outside coordinate-view distribution embeds
from `G.q` with error `20 · TV + 80β`.

`mainLemma_projection` uses only the averaged form `viewEmbeddings_of_rao_conditions_avg`. -/
def _root_.Games.ProjectionGame.linearViewEmbeddings_of_rao_conditions
    (G : ProjectionGame X Y A B)
    [DecidableEq X] [DecidableEq Y]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (_hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (_hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (_hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) : Prop :=
    ∀ i : Fin n, i ∉ S →
      Nonempty
        (Embedding G.q (G.conditionedCoordinateViews n σ S hS i)
        (20 *
            FDist.tv
              ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
              G.q +
          80 * β))

omit [DecidableEq A] in
/-- Embeddings of the conditioned coordinate views at every outside coordinate, from `G.q`, with
errors `errors i` whose outside-coordinate average is at most `100β`. -/
structure _root_.Games.ProjectionGame.AvgViewEmbeddingData
    (G : ProjectionGame X Y A B)
    [DecidableEq X] [DecidableEq Y]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (β : ℝ) where
  errors : Fin n → ℝ
  avg_le : avgOutside S errors ≤ 100 * β
  embedding :
    ∀ i : Fin n, i ∉ S →
      Embedding G.q
        (G.conditionedCoordinateViews n σ S hS i)
        (errors i)

/-- Under the size and density hypotheses of Rao's main lemma, the conditioned coordinate views
admit embeddings with average error at most `100β`.  They are obtained from
`EdgeProjectionGame.edgeViewEmbeddings_of_rao_arMinus_conditions_avg` applied to the canonical
edge presentation `G.toEdge`, converting each edge transcript back to a question-answer
transcript. -/
def _root_.Games.ProjectionGame.viewEmbeddings_of_rao_conditions_avg
    (G : ProjectionGame X Y A B)
    [DecidableEq X] [DecidableEq Y] [DecidableEq B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    AvgViewEmbeddingData G n σ S hS β := by
  have hsizeEdge :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        (EdgeProjectionGame.outsideCard (n := n) S : ℝ) := by
    simpa [outsideCard, EdgeProjectionGame.outsideCard] using hsize
  have hdenseEdge :
      pow2 (-(β ^ 2) * (EdgeProjectionGame.outsideCard (n := n) S : ℝ)) ≤
        G.toEdge.rawWinsOnProb n σ S := by
    simpa [outsideCard, EdgeProjectionGame.outsideCard] using hdense
  rcases G.toEdge.edgeViewEmbeddings_of_rao_arMinus_conditions_avg
      n σ S hβ hS hsizeEdge hdenseEdge with
    ⟨errors, havg, hemb⟩
  refine ⟨errors, havg, ?_⟩
  intro i hi
  exact G.conditionedCoordinateViews_embedding_of_toEdgeViewEmbedding n σ S hS i (hemb i hi)

/-- Rao's main lemma for projection games.  Let `G` have value at most `1 - ε`, let `β > 0`, and
let `S` be a set of coordinates with `log₂(1/(5β²)) / (2β²) ≤ n - |S|` such that the repeated
strategy wins all of `S` with probability at least `2^(-β² (n - |S|))`.  Then, conditioned on
winning `S`, the average win probability over the coordinates outside `S` is at most
`1 - ε + 100β`.  The slack `100β` is looser than the `75β` of the paper. -/
theorem _root_.Games.ProjectionGame.mainLemma_projection
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 100 * β := by
  classical
  rcases G.viewEmbeddings_of_rao_conditions_avg n σ S hβ hS hsize hdense with
    ⟨errors, havg, hemb⟩
  exact G.avgOutside_conditionedCoordinateWinProb_le_of_avgViewEmbeddingError
    n σ S hval hS errors havg hemb

end

end

end Games.Rao
