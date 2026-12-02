import Mathlib.Algebra.Order.Floor.Semiring
import Games.Projection.Edge.Basic
import Games.Rao.Edge.CoordinateSelection
import Games.Rao.Edge.EmbeddingReduction
import Games.Rao.Edge.FinalInduction
import Games.Rao.Statements

/-!
# Parallel repetition for edge-sampled projection games

This file states the parallel repetition bound of Anup Rao, *Parallel Repetition in Projection
Games and a Concentration Bound*, for edge-sampled projection games (`EdgeProjectionGame`): the
verifier samples a hidden edge, and each prover sees only one endpoint. In the repeated game the
hidden sample is a vector of edges, and the provers see the vectors of their endpoints.

The main result `parallel_repetition_large` says that if `G` has value at most `1 - ε` with
`0 < ε ≤ 1` and `n` satisfies `largeEnoughForRao ε n`, then the `n`-fold repetition has value at
most `(1 - ε / 2)^⌊ε n / 500000⌋`. The file also proves the reductions leading to it: from
coordinate-embedding hypotheses, from a coordinate-selection hypothesis (the stopping-time
induction), from linear view embeddings with `β = ε / 200`, and from the side conditions of the
main lemma.
-/

namespace Games.Rao

noncomputable section

section
open Probability Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- If `0 ≤ ε`, `G` has value at most `1 - ε`, and the prefix edge-embedding hypothesis
`PrefixEmbeddingHypothesis n ε` holds, then the `n`-fold repeated value is at most
`(1 - ε / 2)^n`. -/
theorem _root_.Games.EdgeProjectionGame.parallel_repetition_from_prefix_embeddings
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    {ε : ℝ} {n : ℕ}
    (hε0 : 0 ≤ ε)
    (hval : G.value ≤ 1 - ε)
    (hemb : G.PrefixEmbeddingHypothesis n ε) :
    (G.parallelRepeat n).value ≤ (1 - ε / 2) ^ n :=
  G.parallelRepeat_value_le_gap_pow_of_prefixEmbeddingHypothesis n hε0 hval hemb

/-- The bound `(1 - ε / 2)^n` of `parallel_repetition_from_prefix_embeddings`, with the embedding
hypothesis in coordinate-view form (`PrefixViewEmbeddingHypothesis`). -/
theorem _root_.Games.EdgeProjectionGame.parallel_repetition_from_prefix_view_embeddings
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    {ε : ℝ} {n : ℕ}
    (hε0 : 0 ≤ ε)
    (hval : G.value ≤ 1 - ε)
    (hemb : G.PrefixViewEmbeddingHypothesis n ε) :
    (G.parallelRepeat n).value ≤ (1 - ε / 2) ^ n :=
  G.parallelRepeat_value_le_gap_pow_of_prefixViewEmbeddingHypothesis n hε0 hval hemb

/-- Under the hypotheses of `parallel_repetition_from_prefix_embeddings` and `ε ≤ 1`, the repeated
value is at most `(1 - ε / 2)^⌊ε n / 500000⌋`, since `⌊ε n / 500000⌋ ≤ n` and
`0 ≤ 1 - ε / 2 ≤ 1`. -/
theorem _root_.Games.EdgeProjectionGame.parallel_repetition_large_of_prefixEmbeddingHypothesis
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    {ε : ℝ} {n : ℕ}
    (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε)
    (hemb : G.PrefixEmbeddingHypothesis n ε) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) := by
  let k : ℕ := Nat.floor ((ε * (n : ℝ)) / 500000)
  have hprefix :
      (G.parallelRepeat n).value ≤ (1 - ε / 2) ^ n :=
    G.parallel_repetition_from_prefix_embeddings hε0 hval hemb
  have hk : k ≤ n := by
    exact ProjectionGame.raoLargeExponent_le_n (ε := ε) (n := n) hε1
  have hbase0 : 0 ≤ 1 - ε / 2 := by
    nlinarith
  have hbase1 : 1 - ε / 2 ≤ 1 := by
    nlinarith
  have hpow : (1 - ε / 2) ^ n ≤ (1 - ε / 2) ^ k := by
    have hn_eq : n = k + (n - k) := by omega
    rw [hn_eq, pow_add]
    have hd : (1 - ε / 2) ^ (n - k) ≤ 1 := by
      exact pow_le_one₀ (n := n - k) hbase0 hbase1
    calc
      (1 - ε / 2) ^ k * (1 - ε / 2) ^ (n - k)
          ≤ (1 - ε / 2) ^ k * 1 := by
            exact mul_le_mul_of_nonneg_left hd (pow_nonneg hbase0 k)
      _ = (1 - ε / 2) ^ k := by
            ring
  exact le_trans hprefix (by simpa [k] using hpow)

/-- The bound `(1 - ε / 2)^⌊ε n / 500000⌋` from the prefix view-embedding hypothesis. -/
theorem _root_.Games.EdgeProjectionGame.parallel_repetition_large_of_prefixViewEmbeddingHypothesis
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    {ε : ℝ} {n : ℕ}
    (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε)
    (hemb : G.PrefixViewEmbeddingHypothesis n ε) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) :=
  G.parallel_repetition_large_of_prefixEmbeddingHypothesis hε0 hε1 hval
    (hemb.toPrefixEmbeddingHypothesis G n)

/-- The stopping-time induction: if every strategy satisfies the coordinate-selection hypothesis
up to `k = ⌊ε n / 500000⌋` steps with threshold `τ ≥ 0` and base `1 - ε / 2`, and
`τ ≤ (1 - ε / 2)^k`, then the repeated value is at most `(1 - ε / 2)^k`. The selection hypothesis
is supplied by the main lemma in the theorems below. -/
theorem _root_.Games.EdgeProjectionGame.parallel_repetition_large_of_coordinateSelection
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B] [DecidableEq A]
    {ε τ : ℝ} {n : ℕ}
    (hε1 : ε ≤ 1)
    (hτ0 : 0 ≤ τ)
    (hselect :
      ∀ σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B),
        G.CoordinateSelectionHypothesisUpTo n σ τ (1 - ε / 2)
          (Nat.floor ((ε * (n : ℝ)) / 500000)))
    (hτpow : τ ≤ (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000)) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) := by
  classical
  have hbase_nonneg : 0 ≤ 1 - ε / 2 := by
    nlinarith
  exact G.parallelRepeat_value_le_pow_of_selection_upTo n
    (Nat.floor ((ε * (n : ℝ)) / 500000)) hτ0 hbase_nonneg hselect
    (ProjectionGame.raoLargeExponent_le_n hε1) hτpow

/-- If `G` has value at most `1 - ε` with `0 < ε ≤ 1`, every strategy has linear edge view
embeddings with `β = ε / 200` up to `k = ⌊ε n / 500000⌋` steps, and the threshold `τ` satisfies
`2^(-β² (n - |S|)) ≤ τ ≤ (1 - ε / 2)^k` for `|S| < k`, then the repeated value is at most
`(1 - ε / 2)^k`. The proof reduces to `parallel_repetition_large_of_coordinateSelection` via
`coordinateSelectionHypothesisUpTo_of_linearViewEmbeddings`. -/
theorem _root_.Games.EdgeProjectionGame.parallel_repetition_large_of_linearViewEmbeddings
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    {ε τ : ℝ} {n : ℕ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε)
    (hτ0 : 0 ≤ τ)
    (hview :
      ∀ σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B),
        G.LinearViewEmbeddingHypothesisUpTo n σ (ε / 200)
          (Nat.floor ((ε * (n : ℝ)) / 500000)))
    (hthreshold :
      ∀ S : Finset (Fin n),
        S.card < Nat.floor ((ε * (n : ℝ)) / 500000) →
          pow2 (-((ε / 200) ^ 2) * (outsideCard S : ℝ)) ≤ τ)
    (hτpow : τ ≤ (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000)) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) := by
  classical
  let k : ℕ := Nat.floor ((ε * (n : ℝ)) / 500000)
  have hβ : 0 ≤ ε / 200 := by
    positivity
  have hbase : 1 - ε + 100 * (ε / 200) = 1 - ε / 2 := by
    ring
  refine G.parallel_repetition_large_of_coordinateSelection (ε := ε) (τ := τ) (n := n)
    hε1 hτ0 ?_ hτpow
  intro σ
  have hselect :
      G.CoordinateSelectionHypothesisUpTo n σ τ (1 - ε + 100 * (ε / 200)) k :=
    G.coordinateSelectionHypothesisUpTo_of_linearViewEmbeddings n σ k hval hβ
      (hview σ)
      (by
        intro S hS
        exact hthreshold S (by simpa [k] using hS))
  simpa [k, hbase] using hselect

/-- The conclusion of `parallel_repetition_large_of_linearViewEmbeddings` with the threshold
`τ = (1 - ε / 2)^⌊ε n / 500000⌋`, so that only the linear view embeddings are assumed. -/
theorem _root_.Games.EdgeProjectionGame.parallel_repetition_large_of_linearViewEmbeddings_finalThreshold
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    {ε : ℝ} {n : ℕ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε)
    (hview :
      ∀ σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B),
        G.LinearViewEmbeddingHypothesisUpTo n σ (ε / 200)
          (Nat.floor ((ε * (n : ℝ)) / 500000))) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) := by
  classical
  let τ : ℝ := (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000)
  have hbase_nonneg : 0 ≤ 1 - ε / 2 := by
    nlinarith
  exact G.parallel_repetition_large_of_linearViewEmbeddings
    (ε := ε) (τ := τ) (n := n) hε0 hε1 hval
    (by
      dsimp [τ]
      exact pow_nonneg hbase_nonneg _)
    hview
    (by
      intro S hS
      dsimp [τ]
      have hthreshold :=
        ProjectionGame.raoThreshold_le_final_pow (le_of_lt hε0) hε1 S hS
      simpa [outsideCard, ProjectionGame.outsideCard] using hthreshold)
    (by
      dsimp [τ]
      exact le_rfl)

/-- If `G` has value at most `1 - ε` with `0 < ε ≤ 1`, `β = ε / 200`, `k = ⌊ε n / 500000⌋`, the
size condition `log₂ (5β²)⁻¹ / (2β²) ≤ n - k` holds, and the threshold `τ` satisfies
`2^(-β² (n - |S|)) ≤ τ ≤ (1 - ε / 2)^k` for `|S| < k`, then the repeated value is at most
`(1 - ε / 2)^k`.

This version assumes the class `RaoFixedEventSampleCompletionTv`, which is stronger than Rao's
printed Claim 30; `parallel_repetition_large_of_mainLemma_side_conditions_arMinus` below does not
assume it. -/
theorem _root_.Games.EdgeProjectionGame.parallel_repetition_large_of_mainLemma_side_conditions
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    [RaoFixedEventSampleCompletionTv X Y A B E]
    {ε τ : ℝ} {n : ℕ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε)
    (hτ0 : 0 ≤ τ)
    (hsize :
      log2 ((5 * (ε / 200) ^ 2)⁻¹) / (2 * (ε / 200) ^ 2) ≤
        ((n - Nat.floor ((ε * (n : ℝ)) / 500000) : ℕ) : ℝ))
    (hthreshold :
      ∀ S : Finset (Fin n), S.card < Nat.floor ((ε * (n : ℝ)) / 500000) →
        pow2 (-((ε / 200) ^ 2) * (outsideCard S : ℝ)) ≤ τ)
    (hτpow : τ ≤ (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000)) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) := by
  classical
  let β : ℝ := ε / 200
  let k : ℕ := Nat.floor ((ε * (n : ℝ)) / 500000)
  have hβ : 0 < β := by
    dsimp [β]
    positivity
  have hbase : 1 - ε + 100 * β = 1 - ε / 2 := by
    dsimp [β]
    ring
  let τ' : ℝ := τ
  have hτ0' : 0 ≤ τ' := hτ0
  have hselect :
      ∀ σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B),
        G.CoordinateSelectionHypothesisUpTo n σ τ' (1 - ε / 2) k := by
    intro σ
    have hselect' :
        G.CoordinateSelectionHypothesisUpTo n σ τ' (1 - ε + 100 * β) k :=
      G.coordinateSelectionHypothesisUpTo_of_mainLemma n σ k hval hβ
        (by
          intro S hS
          exact le_trans (by simpa [β, k] using hsize)
            (sub_le_outsideCard_cast_of_card_lt hS))
        (by
          intro S hS
          simpa [β, neg_mul] using hthreshold S (by simpa [k] using hS))
    simpa [hbase] using hselect'
  exact G.parallel_repetition_large_of_coordinateSelection
    (ε := ε) (τ := τ') (n := n) hε1 hτ0' hselect
    (by simpa [τ'] using hτpow)

/-- The conclusion of `parallel_repetition_large_of_mainLemma_side_conditions` without the class
`RaoFixedEventSampleCompletionTv`.

The main lemma used here, `coordinateSelectionHypothesisUpTo_of_mainLemma_arMinus`, applies
correlated sampling to Rao's variable `(A, R_{-i})` and completes the question views locally, so it
needs only the fixed-event TV estimate in the form printed in the paper. -/
theorem _root_.Games.EdgeProjectionGame.parallel_repetition_large_of_mainLemma_side_conditions_arMinus
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    {ε τ : ℝ} {n : ℕ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε)
    (hτ0 : 0 ≤ τ)
    (hsize :
      log2 ((5 * (ε / 200) ^ 2)⁻¹) / (2 * (ε / 200) ^ 2) ≤
        ((n - Nat.floor ((ε * (n : ℝ)) / 500000) : ℕ) : ℝ))
    (hthreshold :
      ∀ S : Finset (Fin n), S.card < Nat.floor ((ε * (n : ℝ)) / 500000) →
        pow2 (-((ε / 200) ^ 2) * (outsideCard S : ℝ)) ≤ τ)
    (hτpow : τ ≤ (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000)) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) := by
  classical
  let β : ℝ := ε / 200
  let k : ℕ := Nat.floor ((ε * (n : ℝ)) / 500000)
  have hβ : 0 < β := by
    dsimp [β]
    positivity
  have hbase : 1 - ε + 100 * β = 1 - ε / 2 := by
    dsimp [β]
    ring
  let τ' : ℝ := τ
  have hτ0' : 0 ≤ τ' := hτ0
  have hselect :
      ∀ σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B),
        G.CoordinateSelectionHypothesisUpTo n σ τ' (1 - ε / 2) k := by
    intro σ
    have hselect' :
        G.CoordinateSelectionHypothesisUpTo n σ τ' (1 - ε + 100 * β) k :=
      G.coordinateSelectionHypothesisUpTo_of_mainLemma_arMinus
        n σ k hval hβ
        (by
          intro S hS
          exact le_trans (by simpa [β, k] using hsize)
            (sub_le_outsideCard_cast_of_card_lt hS))
        (by
          intro S hS
          simpa [β, neg_mul] using hthreshold S (by simpa [k] using hS))
    simpa [hbase] using hselect'
  exact G.parallel_repetition_large_of_coordinateSelection
    (ε := ε) (τ := τ') (n := n) hε1 hτ0' hselect
    (by simpa [τ'] using hτpow)

/-- Rao's parallel repetition bound for edge-sampled projection games: if `G` has value at most
`1 - ε` with `0 < ε ≤ 1` and `largeEnoughForRao ε n`, then the `n`-fold repetition has value at
most `(1 - ε / 2)^⌊ε n / 500000⌋`. The constants are those of the `ProjectionGame` statement. -/
theorem _root_.Games.EdgeProjectionGame.parallel_repetition_large
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    {ε : ℝ} {n : ℕ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε)
    (hn : largeEnoughForRao ε n) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) := by
  classical
  let τ : ℝ := (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000)
  refine G.parallel_repetition_large_of_mainLemma_side_conditions_arMinus
    (ε := ε) (τ := τ) (n := n) hε0 hε1 hval ?_ ?_ ?_ ?_
  ·
    have hbase_nonneg : 0 ≤ 1 - ε / 2 := by
      nlinarith
    dsimp [τ]
    exact pow_nonneg hbase_nonneg _
  ·
    simpa using ProjectionGame.raoSizeCondition_of_largeEnough hε0 hε1 hn
  · intro S hS
    dsimp [τ]
    exact ProjectionGame.raoThreshold_le_final_pow (le_of_lt hε0) hε1 S hS
  ·
    dsimp [τ]
    exact le_rfl

/-- The bound of `parallel_repetition_large`, with the same hypotheses and the same proof from
`parallel_repetition_large_of_mainLemma_side_conditions_arMinus`. -/
theorem _root_.Games.EdgeProjectionGame.parallel_repetition_large_arMinus
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    {ε : ℝ} {n : ℕ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε)
    (hn : largeEnoughForRao ε n) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) := by
  classical
  let τ : ℝ := (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000)
  refine G.parallel_repetition_large_of_mainLemma_side_conditions_arMinus
    (ε := ε) (τ := τ) (n := n) hε0 hε1 hval ?_ ?_ ?_ ?_
  ·
    have hbase_nonneg : 0 ≤ 1 - ε / 2 := by
      nlinarith
    dsimp [τ]
    exact pow_nonneg hbase_nonneg _
  ·
    simpa using ProjectionGame.raoSizeCondition_of_largeEnough hε0 hε1 hn
  · intro S hS
    dsimp [τ]
    exact ProjectionGame.raoThreshold_le_final_pow (le_of_lt hε0) hε1 S hS
  ·
    dsimp [τ]
    exact le_rfl

end

end

end Games.Rao
