import Probability.FDist.Information.RelativeEntropy
import Games.General.Conditioned
import Games.Rao.Averages

/-!
# Claim 29: conditioning on `W_S` moves the coordinate question laws little

This file proves Claim 29 of Anup Rao, *Parallel Repetition in Projection Games and a
Concentration Bound*, for arbitrary games (no projection property is used). Conditioning the
question vector on the event `W_S` of winning on `S` changes the coordinate laws outside `S` by a
total KL divergence of at most `log₂(1/Pr[W_S])` (Lemma 25, due to Raz;
`FDist.conditioned_iid_coord_relEnt_sum_bound`). Pinsker's inequality and
Cauchy–Schwarz turn this into a bound on the sum of the coordinate TV distances, and under the
density hypothesis `2^{-β²(n - |S|)} ≤ Pr[W_S]` the average over `i ∉ S` of
`TV((X_i, Y_i) | W_S, XY)` is at most `β`. This bound is used to change the question law of a
coordinate-view embedding from `(X_i, Y_i) | W_S` to the base law `XY`.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Games.Game Probability

universe uX uY uA uB

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- The number of coordinates outside the selected set. -/
def _root_.Games.Game.outsideCard {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n)) \ S).card

@[simp]
theorem _root_.Games.Game.outsideCard_empty {n : ℕ} :
    outsideCard (n := n) (∅ : Finset (Fin n)) = n := by
  simp [outsideCard]

@[simp]
theorem _root_.Games.Game.outsideCard_univ {n : ℕ} :
    outsideCard (n := n) (Finset.univ : Finset (Fin n)) = 0 := by
  simp [outsideCard]

/-- `outsideCard` is the usual `n - S.card` because every `S : Finset (Fin n)` is a subset of
all coordinates. -/
theorem _root_.Games.Game.outsideCard_eq_sub {n : ℕ} (S : Finset (Fin n)) :
    outsideCard S = n - S.card := by
  unfold outsideCard
  rw [Finset.card_sdiff_of_subset]
  · simp
  · intro i _hi
    simp

theorem _root_.Games.Game.outsideCard_pos_of_card_lt {n : ℕ} {S : Finset (Fin n)}
    (hcard : S.card < n) :
    0 < outsideCard S := by
  rw [outsideCard_eq_sub]
  exact Nat.sub_pos_of_lt hcard

/-- If `S` has at most `k` coordinates, then at least `n - k` coordinates are outside it. -/
theorem _root_.Games.Game.sub_le_outsideCard_of_card_le {n k : ℕ} {S : Finset (Fin n)}
    (hcard : S.card ≤ k) :
    n - k ≤ outsideCard S := by
  rw [outsideCard_eq_sub]
  exact Nat.sub_le_sub_left hcard n

/-- Strictly selecting fewer than `k` coordinates also leaves at least `n - k` outside. -/
theorem _root_.Games.Game.sub_le_outsideCard_of_card_lt {n k : ℕ} {S : Finset (Fin n)}
    (hcard : S.card < k) :
    n - k ≤ outsideCard S :=
  sub_le_outsideCard_of_card_le (Nat.le_of_lt hcard)

/-- Real-valued version of `sub_le_outsideCard_of_card_le`. -/
theorem _root_.Games.Game.sub_le_outsideCard_cast_of_card_le {n k : ℕ} {S : Finset (Fin n)}
    (hcard : S.card ≤ k) :
    ((n - k : ℕ) : ℝ) ≤ (outsideCard S : ℝ) := by
  exact_mod_cast sub_le_outsideCard_of_card_le hcard

/-- Real-valued version of `sub_le_outsideCard_of_card_lt`. -/
theorem _root_.Games.Game.sub_le_outsideCard_cast_of_card_lt {n k : ℕ} {S : Finset (Fin n)}
    (hcard : S.card < k) :
    ((n - k : ℕ) : ℝ) ≤ (outsideCard S : ℝ) := by
  exact_mod_cast sub_le_outsideCard_of_card_lt hcard

/-- The sum over `i ∉ S` of `KL((X_i, Y_i) | W_S ‖ G.q)` is at most `log₂(1/Pr[W_S])`. -/
theorem _root_.Games.Game.sumOutside_conditionedQuestionCoordRelEnt_le_log_inv
    (G : Game X Y A B)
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
    simpa [rawWinsOnProb, rawWinsOnProbNNReal, FDist.prob] using htotal)

/-- The average over `i ∉ S` of `KL((X_i, Y_i) | W_S ‖ G.q)` is at most
`log₂(1/Pr[W_S]) / (n - |S|)`. When `S` is everything both sides are `0`, by the conventions for
the empty average and division by zero. -/
theorem _root_.Games.Game.avgOutside_conditionedQuestionCoordRelEnt_le_log_inv_div_outsideCard
    (G : Game X Y A B)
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

/-- The sum over `i ∉ S` of `TV((X_i, Y_i) | W_S, G.q)` is at most
`√((n - |S|) · log₂(1/Pr[W_S]))`, by Pinsker's inequality, Cauchy–Schwarz and
`sumOutside_conditionedQuestionCoordRelEnt_le_log_inv`. -/
theorem _root_.Games.Game.sumOutside_conditionedQuestionCoordTv_le_sqrt_log_inv
    (G : Game X Y A B)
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

/-- If `2^{-β²(n - |S|)} ≤ Pr[W_S]`, then `log₂(1/Pr[W_S]) ≤ β²(n - |S|)`. -/
theorem _root_.Games.Game.logInv_rawWinsOnProb_le_beta_sq_mul_outsideCard
    (G : Game X Y A B)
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

/-- If `2^{-β²(n - |S|)} ≤ Pr[W_S]`, the average over `i ∉ S` of `KL((X_i, Y_i) | W_S ‖ G.q)` is at
most `β²`. -/
theorem _root_.Games.Game.avgOutside_conditionedQuestionCoordRelEnt_le_beta_sq
    (G : Game X Y A B)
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

/-- Claim 29: if `0 ≤ β` and `2^{-β²(n - |S|)} ≤ Pr[W_S]`, the average over `i ∉ S` of
`TV((X_i, Y_i) | W_S, G.q)` is at most `β`. -/
theorem _root_.Games.Game.avgOutside_conditionedQuestionCoordTv_le_beta
    (G : Game X Y A B)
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

/-- If `0 ≤ β` and `2^{-β²(n - |S|)} ≤ Pr[W_S]`, the average over `i ∉ S` of
`20 · TV((X_i, Y_i) | W_S, G.q) + 80β` is at most `100β`. -/
theorem _root_.Games.Game.avgOutside_linearConditionedQuestionCoordTvError_le
    (G : Game X Y A B)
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

/-- If `S` is not everything and `2^{-β²(n - |S|)} ≤ Pr[W_S]`, some `i ∉ S` has
`KL((X_i, Y_i) | W_S ‖ G.q) ≤ β²`. -/
theorem _root_.Games.Game.exists_outside_conditionedQuestionCoordRelEnt_le_beta_sq
    (G : Game X Y A B)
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

/-- If `S` is not everything, `0 ≤ β` and `2^{-β²(n - |S|)} ≤ Pr[W_S]`, some `i ∉ S` has
`TV((X_i, Y_i) | W_S, G.q) ≤ β`. -/
theorem _root_.Games.Game.exists_outside_conditionedQuestionCoordTv_le_beta
    (G : Game X Y A B)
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

end

end

end Games.Rao
