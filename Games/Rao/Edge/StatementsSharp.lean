import Games.Rao.Edge.Lemma18Sharp
import Games.Rao.Statements

/-!
# Edge-sampled parallel repetition with exponent `⌊ε n / 50000⌋`

This file derives a sharper large-`n` bound for edge-sampled projection games from the `75β + ζ`
form of Lemma 18 of Anup Rao, *Parallel Repetition in Projection Games and a Concentration
Bound*. Taking `β = ε / 160` and additive slack `ζ = ε / 32` gives `75β + ζ = ε / 2`, so the base
is still `1 - ε / 2` while the exponent `⌊ε n / 500000⌋` of `parallel_repetition_large` improves
to `⌊ε n / 50000⌋` (`parallel_repetition_large_arMinus_slack`). The first section proves the
arithmetic facts about this exponent.
-/

namespace Games.Rao

noncomputable section

section
open Games.ProjectionGame Probability

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- For `ε ≤ 1`, the exponent `⌊ε n / 50000⌋` is at most `n`. -/
theorem _root_.Games.ProjectionGame.raoSharpLargeExponent_le_n {ε : ℝ} {n : ℕ}
    (hε1 : ε ≤ 1) :
    Nat.floor ((ε * (n : ℝ)) / 50000) ≤ n := by
  apply Nat.floor_le_of_le
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hfrac : (1 : ℝ) / 50000 ≤ 1 := by norm_num
  calc
    (ε * (n : ℝ)) / 50000
        ≤ (1 * (n : ℝ)) / 50000 := by
          gcongr
    _ = (n : ℝ) * ((1 : ℝ) / 50000) := by
          ring
    _ ≤ (n : ℝ) * 1 := by
          exact mul_le_mul_of_nonneg_left hfrac hn0
    _ = n := by
          ring

/-- For `0 ≤ ε ≤ 1`, at least `19n/20` coordinates remain after removing `⌊ε n / 50000⌋`. -/
theorem _root_.Games.ProjectionGame.raoSharpOutside_floor_lower {ε : ℝ} {n : ℕ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (19 / 20 : ℝ) * (n : ℝ) ≤
      ((n - Nat.floor ((ε * (n : ℝ)) / 50000) : ℕ) : ℝ) := by
  let k : ℕ := Nat.floor ((ε * (n : ℝ)) / 50000)
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hk_le_real : (k : ℝ) ≤ (n : ℝ) / 50000 := by
    calc
      (k : ℝ) ≤ (ε * (n : ℝ)) / 50000 := by
        dsimp [k]
        exact Nat.floor_le (by positivity)
      _ ≤ (1 * (n : ℝ)) / 50000 := by
        gcongr
      _ = (n : ℝ) / 50000 := by
        ring
  have hk_le_n_real : (k : ℝ) ≤ (n : ℝ) := by
    calc
      (k : ℝ) ≤ (n : ℝ) / 50000 := hk_le_real
      _ ≤ (n : ℝ) := by
        nlinarith [hn0]
  have hk_le_n : k ≤ n := by
    exact_mod_cast hk_le_n_real
  have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
    exact Nat.cast_sub hk_le_n
  have hk_twentieth : (k : ℝ) ≤ (n : ℝ) / 20 := by
    calc
      (k : ℝ) ≤ (n : ℝ) / 50000 := hk_le_real
      _ ≤ (n : ℝ) / 20 := by
        nlinarith [hn0]
  dsimp [k] at hcast
  rw [hcast]
  nlinarith [hk_twentieth]

/-- For `0 ≤ ε ≤ 1` and `k = ⌊ε n / 50000⌋`, `ε k ≤ (ε / 160)² (n - k)`. -/
theorem _root_.Games.ProjectionGame.raoSharpExponentBudget_le {ε : ℝ} {n : ℕ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ε * (Nat.floor ((ε * (n : ℝ)) / 50000) : ℝ) ≤
      (ε / 160) ^ 2 *
        ((n - Nat.floor ((ε * (n : ℝ)) / 50000) : ℕ) : ℝ) := by
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hk_le :
      ((Nat.floor ((ε * (n : ℝ)) / 50000) : ℕ) : ℝ) ≤
        (ε * (n : ℝ)) / 50000 :=
    Nat.floor_le (by positivity)
  have hout := raoSharpOutside_floor_lower (n := n) hε0 hε1
  have hlhs :
      ε * (Nat.floor ((ε * (n : ℝ)) / 50000) : ℝ) ≤
        ε * ((ε * (n : ℝ)) / 50000) := by
    exact mul_le_mul_of_nonneg_left hk_le hε0
  have hrhs :
      (ε / 160) ^ 2 * ((19 / 20 : ℝ) * (n : ℝ)) ≤
        (ε / 160) ^ 2 *
          ((n - Nat.floor ((ε * (n : ℝ)) / 50000) : ℕ) : ℝ) := by
    exact mul_le_mul_of_nonneg_left hout (sq_nonneg (ε / 160))
  nlinarith [hlhs, hrhs, hε0, hn0]

/-- For `0 ≤ ε ≤ 1` and `|S| < k = ⌊ε n / 50000⌋`, the threshold
`2^(-(ε / 160)² (n - |S|))` is at most `(1 - ε / 2)^k`. -/
theorem _root_.Games.ProjectionGame.raoSharpThreshold_le_final_pow
    {ε : ℝ} {n : ℕ}
    (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1)
    (S : Finset (Fin n))
    (hS : S.card < Nat.floor ((ε * (n : ℝ)) / 50000)) :
    pow2 (-((ε / 160) ^ 2) * (outsideCard S : ℝ)) ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 50000) := by
  let k : ℕ := Nat.floor ((ε * (n : ℝ)) / 50000)
  have hbudget := raoSharpExponentBudget_le (n := n) hε0 hε1
  have hout : ((n - k : ℕ) : ℝ) ≤ (outsideCard S : ℝ) := by
    exact sub_le_outsideCard_cast_of_card_lt (n := n) (k := k) (S := S)
      (by simpa [k] using hS)
  have hcoef0 : 0 ≤ (ε / 160) ^ 2 := sq_nonneg _
  have hy : ε * (k : ℝ) ≤ (ε / 160) ^ 2 * (outsideCard S : ℝ) := by
    calc
      ε * (k : ℝ) ≤ (ε / 160) ^ 2 * ((n - k : ℕ) : ℝ) := by
        simpa [k] using hbudget
      _ ≤ (ε / 160) ^ 2 * (outsideCard S : ℝ) := by
        exact mul_le_mul_of_nonneg_left hout hcoef0
  calc
    pow2 (-((ε / 160) ^ 2) * (outsideCard S : ℝ))
        = pow2 (-(((ε / 160) ^ 2) * (outsideCard S : ℝ))) := by
          ring_nf
    _ ≤ (1 - ε / 2) ^ k :=
        pow2_neg_le_one_sub_half_pow_of_natCast_mul_le hε0 hε1 hy
    _ = (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 50000) := by
        rfl

/-- The explicit `largeEnoughForRao` threshold implies the sharper main-lemma size condition at
`β = ε / 160`. -/
theorem _root_.Games.ProjectionGame.raoSharpSizeCondition_of_largeEnough
    {ε : ℝ} {n : ℕ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hn : largeEnoughForRao ε n) :
    log2 ((5 * (ε / 160) ^ 2)⁻¹) / (2 * (ε / 160) ^ 2) ≤
      ((n - Nat.floor ((ε * (n : ℝ)) / 50000) : ℕ) : ℝ) := by
  let C : ℝ := (1000000 : ℝ) * ε⁻¹ ^ 2
  have harg_pos : 0 < (5 * (ε / 160) ^ 2)⁻¹ := by
    positivity
  have harg_le_C : (5 * (ε / 160) ^ 2)⁻¹ ≤ C := by
    dsimp [C]
    field_simp [hε0.ne']
    nlinarith [sq_nonneg ε]
  have hlog_le : log2 ((5 * (ε / 160) ^ 2)⁻¹) ≤ log2 C :=
    log2_le_log2 harg_pos harg_le_C
  have hC_ge_one : 1 ≤ C := by
    dsimp [C]
    field_simp [hε0.ne']
    nlinarith [sq_nonneg ε, hε1]
  have hlog_nonneg : 0 ≤ log2 C :=
    log2_nonneg_of_one_le hC_ge_one
  have hcoeff : (2 * (ε / 160) ^ 2)⁻¹ ≤ (19 / 20 : ℝ) * C := by
    dsimp [C]
    field_simp [hε0.ne']
    nlinarith [sq_nonneg ε]
  have hden_pos : 0 < 2 * (ε / 160) ^ 2 := by
    positivity
  have hleft_le :
      log2 ((5 * (ε / 160) ^ 2)⁻¹) / (2 * (ε / 160) ^ 2) ≤
        (19 / 20 : ℝ) * (C * log2 C) := by
    calc
      log2 ((5 * (ε / 160) ^ 2)⁻¹) / (2 * (ε / 160) ^ 2)
          = log2 ((5 * (ε / 160) ^ 2)⁻¹) * (2 * (ε / 160) ^ 2)⁻¹ := by
            rw [div_eq_mul_inv]
      _ ≤ log2 C * (2 * (ε / 160) ^ 2)⁻¹ := by
            exact mul_le_mul_of_nonneg_right hlog_le
              (inv_nonneg.mpr (le_of_lt hden_pos))
      _ ≤ log2 C * ((19 / 20 : ℝ) * C) := by
            exact mul_le_mul_of_nonneg_left hcoeff hlog_nonneg
      _ = (19 / 20 : ℝ) * (C * log2 C) := by
            ring
  have hnC : C * log2 C ≤ (n : ℝ) := by
    simpa [largeEnoughForRao, C, mul_assoc] using hn
  have hout := raoSharpOutside_floor_lower (n := n) (le_of_lt hε0) hε1
  calc
    log2 ((5 * (ε / 160) ^ 2)⁻¹) / (2 * (ε / 160) ^ 2)
        ≤ (19 / 20 : ℝ) * (C * log2 C) := hleft_le
    _ ≤ (19 / 20 : ℝ) * (n : ℝ) := by
        exact mul_le_mul_of_nonneg_left hnC (by norm_num)
    _ ≤ ((n - Nat.floor ((ε * (n : ℝ)) / 50000) : ℕ) : ℝ) := hout

end

section
open Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- Parallel repetition for edge-sampled projection games with the sharper exponent: if `G` has
value at most `1 - ε` with `0 < ε ≤ 1` and `largeEnoughForRao ε n`, then the `n`-fold repetition
has value at most `(1 - ε / 2)^⌊ε n / 50000⌋`.

The proof applies `parallelRepeat_value_le_max_of_raoProjectionLemma18_arMinus_slack`, the
`75β + ζ` form of Lemma 18, with `β = ε / 160` and `ζ = ε / 32`. -/
theorem _root_.Games.EdgeProjectionGame.parallel_repetition_large_arMinus_slack
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    {ε : ℝ} {n : ℕ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε)
    (hn : largeEnoughForRao ε n) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 50000) := by
  classical
  let β : ℝ := ε / 160
  let ζ : ℝ := ε / 32
  let k : ℕ := Nat.floor ((ε * (n : ℝ)) / 50000)
  have hβ : 0 < β := by
    dsimp [β]
    positivity
  have hζ : 0 < ζ := by
    dsimp [ζ]
    positivity
  have hbase : 1 - ε + (75 * β + ζ) = 1 - ε / 2 := by
    dsimp [β, ζ]
    ring
  have hc0 : 0 ≤ 1 - ε + (75 * β + ζ) := by
    rw [hbase]
    nlinarith
  have hbound :=
    G.parallelRepeat_value_le_max_of_raoProjectionLemma18_arMinus_slack
      (n := n) (k := k) (ε := ε) (β := β) (ζ := ζ)
      hval hβ hζ hc0
      (by
        dsimp [β, k]
        exact ProjectionGame.raoSharpSizeCondition_of_largeEnough hε0 hε1 hn)
      (ProjectionGame.raoSharpLargeExponent_le_n (ε := ε) (n := n) hε1)
  have hthreshold :
      pow2 (-(β ^ 2) * ((n - k : ℕ) : ℝ)) ≤ (1 - ε / 2) ^ k := by
    have hbudget := ProjectionGame.raoSharpExponentBudget_le (n := n) (le_of_lt hε0) hε1
    calc
      pow2 (-(β ^ 2) * ((n - k : ℕ) : ℝ))
          = pow2 (-(β ^ 2 * ((n - k : ℕ) : ℝ))) := by
            ring_nf
      _ ≤ (1 - ε / 2) ^ k := by
          dsimp [β, k]
          exact pow2_neg_le_one_sub_half_pow_of_natCast_mul_le
            (le_of_lt hε0) hε1 hbudget
  exact le_trans hbound (by
    rw [hbase]
    exact max_le hthreshold le_rfl)

end

end

end Games.Rao
