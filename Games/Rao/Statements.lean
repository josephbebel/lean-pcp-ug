import Mathlib.Algebra.Order.Floor.Semiring
import Games.Unique.Basic
import Games.Rao.Projection.EmbeddingReduction
import Games.Rao.ExponentBounds
import Games.Rao.Projection.FinalInduction

/-!
# Large-`n` parallel repetition for projection games

This file proves Rao's parallel repetition bound for projection games for all sufficiently large
`n`: if `0 < ε ≤ 1`, `G` has value at most `1 - ε` and `n` satisfies `largeEnoughForRao ε n`,
then `val(G^n) ≤ (1 - ε/2)^⌊εn / 500000⌋` (`ProjectionGame.parallel_repetition_large`, with the
unique-game specialization).  The proof iterates the main lemma with `β = ε / 200` for
`k = ⌊εn / 500000⌋` steps.  The file also records the reduction to the prefix-embedding
hypothesis, which gives `(1 - ε/2)^n`.
-/

namespace Games.Rao
open Probability

noncomputable section

/-- The large-`n` threshold: `largeEnoughForRao ε n` asserts
`10⁶ ε⁻² · log₂(10⁶ ε⁻²) ≤ n`.  The constant is chosen large for convenience in the proof, not
optimized. -/
def largeEnoughForRao (ε : ℝ) (n : ℕ) : Prop :=
  (1000000 : ℝ) * ε⁻¹ ^ 2 * log2 ((1000000 : ℝ) * ε⁻¹ ^ 2) ≤ n

section
open Games.ProjectionGame

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- If `0 ≤ ε`, `G` has value at most `1 - ε` and `G.PrefixEmbeddingHypothesis n ε` holds, then
`val(G^n) ≤ (1 - ε/2)^n`. -/
theorem _root_.Games.ProjectionGame.parallel_repetition_from_prefix_embeddings
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    {ε : ℝ} {n : ℕ}
    (hε0 : 0 ≤ ε)
    (hval : G.value ≤ 1 - ε)
    (hemb : G.PrefixEmbeddingHypothesis n ε) :
    (G.parallelRepeat n).value ≤ (1 - ε / 2) ^ n :=
  G.parallelRepeat_value_le_gap_pow_of_prefixEmbeddingHypothesis n hε0 hval hemb

/-- For `ε ≤ 1`, the exponent `⌊εn / 500000⌋` is at most `n`. -/
theorem _root_.Games.ProjectionGame.raoLargeExponent_le_n {ε : ℝ} {n : ℕ}
    (hε1 : ε ≤ 1) :
    Nat.floor ((ε * (n : ℝ)) / 500000) ≤ n := by
  apply Nat.floor_le_of_le
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hfrac : (1 : ℝ) / 500000 ≤ 1 := by norm_num
  calc
    (ε * (n : ℝ)) / 500000
        ≤ (1 * (n : ℝ)) / 500000 := by
          gcongr
    _ = (n : ℝ) * ((1 : ℝ) / 500000) := by
          ring
    _ ≤ (n : ℝ) * 1 := by
          exact mul_le_mul_of_nonneg_left hfrac hn0
    _ = n := by
          ring

/-- The large-`n` bound `val(G^n) ≤ (1 - ε/2)^k`, `k = ⌊εn / 500000⌋`, from the side conditions
of the main-lemma iteration with `β = ε / 200`: the size condition
`log₂(1/(5β²)) / (2β²) ≤ n - k`, and a threshold `τ ≤ (1 - ε/2)^k` above `2^(-β² (n - |S|))` for
every `S` with `|S| < k`.  `parallel_repetition_large` derives these from
`largeEnoughForRao`. -/
theorem _root_.Games.ProjectionGame.parallel_repetition_large_of_mainLemma_side_conditions
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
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
  let β : ℝ := ε / 200
  let k : ℕ := Nat.floor ((ε * (n : ℝ)) / 500000)
  have hβ : 0 < β := by
    dsimp [β]
    positivity
  have hc0 : 0 ≤ 1 - ε + 100 * β := by
    dsimp [β]
    nlinarith
  have hbase : 1 - ε + 100 * β = 1 - ε / 2 := by
    dsimp [β]
    ring
  have hbound :
      (G.parallelRepeat n).value ≤ (1 - ε + 100 * β) ^ k := by
    exact G.parallelRepeat_value_le_pow_of_mainLemma_upTo n k hval hβ hτ0 hc0
      (by
        intro S hS
        exact le_trans (by simpa [β, k] using hsize)
          (sub_le_outsideCard_cast_of_card_lt hS))
      (by
        intro S hS
        simpa [β, neg_mul] using hthreshold S hS)
      (raoLargeExponent_le_n hε1)
      (by
        simpa [k, hbase] using hτpow)
  simpa [k, hbase] using hbound

/-- For `0 ≤ ε ≤ 1`, `k = ⌊εn / 500000⌋` and every `S` with `|S| < k`,
`2^(-(ε/200)² (n - |S|)) ≤ (1 - ε/2)^k`. -/
theorem _root_.Games.ProjectionGame.raoThreshold_le_final_pow
    {ε : ℝ} {n : ℕ}
    (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1)
    (S : Finset (Fin n))
    (hS : S.card < Nat.floor ((ε * (n : ℝ)) / 500000)) :
    pow2 (-((ε / 200) ^ 2) * (outsideCard S : ℝ)) ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) := by
  let k : ℕ := Nat.floor ((ε * (n : ℝ)) / 500000)
  have hbudget := raoExponentBudget_le (n := n) hε0 hε1
  have hout : ((n - k : ℕ) : ℝ) ≤ (outsideCard S : ℝ) := by
    exact sub_le_outsideCard_cast_of_card_lt (n := n) (k := k) (S := S)
      (by simpa [k] using hS)
  have hcoef0 : 0 ≤ (ε / 200) ^ 2 := sq_nonneg _
  have hy : ε * (k : ℝ) ≤ (ε / 200) ^ 2 * (outsideCard S : ℝ) := by
    calc
      ε * (k : ℝ) ≤ (ε / 200) ^ 2 * ((n - k : ℕ) : ℝ) := by
        simpa [k] using hbudget
      _ ≤ (ε / 200) ^ 2 * (outsideCard S : ℝ) := by
        exact mul_le_mul_of_nonneg_left hout hcoef0
  calc
    pow2 (-((ε / 200) ^ 2) * (outsideCard S : ℝ))
        = pow2 (-(((ε / 200) ^ 2) * (outsideCard S : ℝ))) := by
          ring_nf
    _ ≤ (1 - ε / 2) ^ k :=
        pow2_neg_le_one_sub_half_pow_of_natCast_mul_le hε0 hε1 hy
    _ = (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) := by
        rfl

/-- For `0 < ε ≤ 1`, `largeEnoughForRao ε n` implies the main-lemma size condition
`log₂(1/(5β²)) / (2β²) ≤ n - ⌊εn / 500000⌋` at `β = ε / 200`. -/
theorem _root_.Games.ProjectionGame.raoSizeCondition_of_largeEnough
    {ε : ℝ} {n : ℕ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hn : largeEnoughForRao ε n) :
    log2 ((5 * (ε / 200) ^ 2)⁻¹) / (2 * (ε / 200) ^ 2) ≤
      ((n - Nat.floor ((ε * (n : ℝ)) / 500000) : ℕ) : ℝ) := by
  have hε0' : 0 ≤ ε := le_of_lt hε0
  let C : ℝ := (1000000 : ℝ) * ε⁻¹ ^ 2
  have harg_pos : 0 < (5 * (ε / 200) ^ 2)⁻¹ := by
    positivity
  have harg_le_C : (5 * (ε / 200) ^ 2)⁻¹ ≤ C := by
    dsimp [C]
    field_simp [hε0.ne']
    nlinarith [sq_nonneg ε]
  have hlog_le : log2 ((5 * (ε / 200) ^ 2)⁻¹) ≤ log2 C :=
    log2_le_log2 harg_pos harg_le_C
  have hC_ge_one : 1 ≤ C := by
    dsimp [C]
    field_simp [hε0.ne']
    nlinarith [sq_nonneg ε, hε1]
  have hlog_nonneg : 0 ≤ log2 C :=
    log2_nonneg_of_one_le hC_ge_one
  have hcoeff : (2 * (ε / 200) ^ 2)⁻¹ ≤ (19 / 20 : ℝ) * C := by
    dsimp [C]
    field_simp [hε0.ne']
    nlinarith [sq_nonneg ε]
  have hden_pos : 0 < 2 * (ε / 200) ^ 2 := by
    positivity
  have hleft_le :
      log2 ((5 * (ε / 200) ^ 2)⁻¹) / (2 * (ε / 200) ^ 2) ≤
        (19 / 20 : ℝ) * (C * log2 C) := by
    calc
      log2 ((5 * (ε / 200) ^ 2)⁻¹) / (2 * (ε / 200) ^ 2)
          = log2 ((5 * (ε / 200) ^ 2)⁻¹) * (2 * (ε / 200) ^ 2)⁻¹ := by
            rw [div_eq_mul_inv]
      _ ≤ log2 C * (2 * (ε / 200) ^ 2)⁻¹ := by
            exact mul_le_mul_of_nonneg_right hlog_le
              (inv_nonneg.mpr (le_of_lt hden_pos))
      _ ≤ log2 C * ((19 / 20 : ℝ) * C) := by
            exact mul_le_mul_of_nonneg_left hcoeff hlog_nonneg
      _ = (19 / 20 : ℝ) * (C * log2 C) := by
            ring
  have hnC : C * log2 C ≤ (n : ℝ) := by
    simpa [largeEnoughForRao, C, mul_assoc] using hn
  have hout := raoOutside_floor_lower (n := n) hε0' hε1
  calc
    log2 ((5 * (ε / 200) ^ 2)⁻¹) / (2 * (ε / 200) ^ 2)
        ≤ (19 / 20 : ℝ) * (C * log2 C) := hleft_le
    _ ≤ (19 / 20 : ℝ) * (n : ℝ) := by
        exact mul_le_mul_of_nonneg_left hnC (by norm_num)
    _ ≤ ((n - Nat.floor ((ε * (n : ℝ)) / 500000) : ℕ) : ℝ) := hout

/-- Rao's parallel repetition bound for projection games, for large `n`: if `0 < ε ≤ 1`, `G` has
value at most `1 - ε` and `largeEnoughForRao ε n`, then
`val(G^n) ≤ (1 - ε/2)^⌊εn / 500000⌋`. -/
theorem _root_.Games.ProjectionGame.parallel_repetition_large
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    {ε : ℝ} {n : ℕ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε)
    (hn : largeEnoughForRao ε n) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) := by
  classical
  let τ : ℝ := (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000)
  have hbase_nonneg : 0 ≤ 1 - ε / 2 := by
    nlinarith
  exact G.parallel_repetition_large_of_mainLemma_side_conditions
    (ε := ε) (τ := τ) (n := n) hε0 hε1 hval
    (by
      dsimp [τ]
      exact pow_nonneg hbase_nonneg _)
    (raoSizeCondition_of_largeEnough hε0 hε1 hn)
    (by
      intro S hS
      dsimp [τ]
      exact raoThreshold_le_final_pow (le_of_lt hε0) hε1 S hS)
    (by
      dsimp [τ]
      exact le_rfl)

end

section

variable {X Y S : Type*}
variable [Fintype X] [Fintype Y] [Fintype S]

/-- Unique-game specialization of `ProjectionGame.parallel_repetition_large`. -/
theorem _root_.Games.UniqueGame.parallel_repetition_large
    (G : UniqueGame X Y S) [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    {ε : ℝ} {n : ℕ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε)
    (hn : largeEnoughForRao ε n) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) := by
  simpa [UniqueGame.value] using
    ProjectionGame.parallel_repetition_large
      (G := G.toProjectionGame) (ε := ε) (n := n) hε0 hε1 hval hn

end

end

end Games.Rao
