import Games.General.Monotonicity
import Games.General.BlockRepetition
import Games.Rao.Concentration.General.Theorem7

/-!
# Rao's Theorem 2 (Holenstein's bound) for arbitrary games

Rao's paper includes a proof of Holenstein's parallel repetition theorem for arbitrary games, whose
bound depends on the answer length.  This file derives it from the concentration bound of
Theorem 7 with `δ = ε`: winning all `n` coordinates is contained in the event of winning at least
`n` coordinates, which gives
`val(G^n) ≤ 2 (1 - (ε/2)/(1 - ε/4))^(ε² n / (320000 (c - log₂(1 - 3ε/4))))`
when Alice's answer set has at most `2^c` elements.  The printed form
`val(G^n) ≤ (1 - ε/2)^(α ε² n / c)` (`Game.parallelRepeat_value_theorem2`, with
`α = raoTheorem2Alpha`) follows by passing to a block multiple `r n` large enough that the
factor `2` is absorbed, and using `val(G^n)^r ≤ val(G^(r n))`.  The file also proves the case of
exponent at most one directly from `val(G^n) ≤ val(G)`.
-/

namespace Games.Rao
open Probability

noncomputable section

open scoped BigOperators

/-- The universal exponent `α = 1 / 1920000` in Theorem 2. -/
def raoTheorem2Alpha : ℝ := (1920000 : ℝ)⁻¹

theorem raoTheorem2Alpha_pos : 0 < raoTheorem2Alpha := by
  norm_num [raoTheorem2Alpha]

section
open Games.Game

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Winning all coordinates is contained in the event of winning at least `n` coordinates. -/
theorem _root_.Games.Game.rawRepeatWinProb_le_rawWinsAtLeastProb_all
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) :
    G.rawRepeatWinProb n σ ≤ G.rawWinsAtLeastProb n σ n := by
  classical
  unfold rawRepeatWinProb rawWinsAtLeastProb
  exact (FDist.iid G.q n).prob_mono (by
    intro q hwin
    have hsubset : (Finset.univ : Finset (Fin n)) ⊆ G.rawWonSet n σ q := by
      intro i _hi
      exact (G.mem_rawWonSet n σ q i).mpr ((G.rawRepeatWins_iff n σ q).mp hwin i)
    have hcard := Finset.card_le_card hsubset
    simpa using hcard)

/-- The repeated-game value is at most `G.rawWinsAtLeastValue n n`, the largest probability over
strategies of winning all `n` coordinates when the `n` questions are sampled independently. -/
theorem _root_.Games.Game.parallelRepeat_value_le_rawWinsAtLeastValue_all
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
    (n : ℕ) :
    (G.parallelRepeat n).value ≤ G.rawWinsAtLeastValue n n := by
  classical
  exact (G.parallelRepeat n).value_le_of_forall_strategy (by
    intro σ
    rw [G.parallelRepeat_winProb_eq_rawRepeatWinProb n σ]
    exact le_trans
      (G.rawRepeatWinProb_le_rawWinsAtLeastProb_all n σ)
      (G.rawWinsAtLeastProb_le_rawWinsAtLeastValue n σ n))

theorem _root_.Games.Game.ceil_one_sub_add_self_mul_nat (ε : ℝ) (n : ℕ) :
    Nat.ceil ((1 - ε + ε) * (n : ℝ)) = n := by
  have hcoeff : 1 - ε + ε = (1 : ℝ) := by
    ring
  rw [hcoeff, one_mul]
  exact Nat.ceil_natCast n

theorem _root_.Games.Game.theorem2_log2_one_four :
    log2 (1 / 4 : ℝ) = -2 := by
  have h : (1 / 4 : ℝ) = pow2 (-2 : ℝ) := by
    unfold pow2
    norm_num [Real.rpow_natCast]
  rw [h, log2_pow2]

/-- For `ε ≤ 1`, `log₂(1 - 3ε/4) ≥ -2`; with `c ≥ 1` this bounds the denominator
`c - log₂(1 - 3ε/4)` of the concentration exponent by `3c`. -/
theorem _root_.Games.Game.theorem2_log2_base_ge_neg_two
    {ε : ℝ}
    (hε1 : ε ≤ 1) :
    -2 ≤ log2 (1 - 3 * ε / 4) := by
  have hbase : (1 / 4 : ℝ) ≤ 1 - 3 * ε / 4 := by
    nlinarith
  have hlog := log2_le_log2 (by norm_num : (0 : ℝ) < 1 / 4) hbase
  rw [← theorem2_log2_one_four]
  exact hlog

theorem _root_.Games.Game.theorem2_denominator_le_three_mul_c
    {c ε : ℝ}
    (hc : 1 ≤ c)
    (hε1 : ε ≤ 1) :
    c - log2 (1 - 3 * ε / 4) ≤ 3 * c := by
  have hlog := theorem2_log2_base_ge_neg_two (ε := ε) hε1
  nlinarith

theorem _root_.Games.Game.theorem2_decayBase_le_base
    {ε : ℝ}
    (hε1 : ε ≤ 1) :
    1 - (ε / 2) / (1 - ε / 4) ≤ 1 - ε / 2 := by
  have hden : 0 < 1 - ε / 4 := by
    nlinarith
  have hratio : ε / 2 ≤ (ε / 2) / (1 - ε / 4) := by
    rw [le_div_iff₀ hden]
    nlinarith [sq_nonneg ε]
  nlinarith

/-- For `c ≥ 1` and `0 < ε ≤ 1`,
`(ε² / 320000) n / (c - log₂(1 - 3ε/4)) ≥ ε² n / (960000 c)`. -/
theorem _root_.Games.Game.theorem2_concentration_exponent_lower
    {c ε : ℝ} (n : ℕ)
    (hc : 1 ≤ c)
    (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    (ε ^ 2 / 320000) * (n : ℝ) /
        (c - log2 (1 - 3 * ε / 4)) ≥
      ε ^ 2 * (n : ℝ) / (960000 * c) := by
  let D : ℝ := c - log2 (1 - 3 * ε / 4)
  let N : ℝ := (ε ^ 2 / 320000) * (n : ℝ)
  have hbasePos : 0 < 1 - 3 * ε / 4 := by
    nlinarith
  have hbaseLeOne : 1 - 3 * ε / 4 ≤ 1 := by
    nlinarith
  have hlogNonpos : log2 (1 - 3 * ε / 4) ≤ 0 :=
    log2_nonpos_of_pos_le_one hbasePos hbaseLeOne
  have hDpos : 0 < D := by
    dsimp [D]
    nlinarith
  have hDle : D ≤ 3 * c := by
    dsimp [D]
    exact theorem2_denominator_le_three_mul_c hc hε1
  have hNnonneg : 0 ≤ N := by
    dsimp [N]
    positivity
  have hdiv : N / (3 * c) ≤ N / D :=
    div_le_div_of_nonneg_left hNnonneg hDpos hDle
  show ε ^ 2 * (n : ℝ) / (960000 * c) ≤
      (ε ^ 2 / 320000) * (n : ℝ) /
        (c - log2 (1 - 3 * ε / 4))
  calc
    ε ^ 2 * (n : ℝ) / (960000 * c)
        = N / (3 * c) := by
          dsimp [N]
          ring
    _ ≤ N / D := hdiv
    _ = (ε ^ 2 / 320000) * (n : ℝ) /
        (c - log2 (1 - 3 * ε / 4)) := by
          dsimp [N, D]

/-- All-`n` parallel repetition bound for arbitrary games from Theorem 7 with `δ = ε`: if `c ≥ 1`,
`ε > 0`, `G` has value at most `1 - ε` and `|A| ≤ 2^c`, then `val(G^n)` is at most
`2 (1 - (ε/2)/(1 - ε + 3ε/4))^((ε²/320000) n / (c - log₂(1 - ε + ε/4)))`.  The printed form of
Theorem 2 is derived from it in `parallelRepeat_value_theorem2`. -/
theorem _root_.Games.Game.parallelRepeat_value_theorem2_concentration
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    (n : ℕ)
    {c ε : ℝ}
    (hc : 1 ≤ c)
    (hε : 0 < ε)
    (hval : G.value ≤ 1 - ε)
    (hA : AnswerAlphabetBound A c) :
    (G.parallelRepeat n).value ≤
      2 * (1 - (ε / 2) / (1 - ε + 3 * ε / 4)) ^
        ((ε ^ 2 / 320000) * (n : ℝ) /
          (c - log2 (1 - ε + ε / 4))) := by
  have hconcentration :
      G.rawWinsAtLeastValue n (Nat.ceil ((1 - ε + ε) * (n : ℝ))) ≤
        2 * (1 - (ε / 2) / (1 - ε + 3 * ε / 4)) ^
          ((ε ^ 2 / 320000) * (n : ℝ) /
            (c - log2 (1 - ε + ε / 4))) :=
    G.rawWinsAtLeastValue_theorem7 n hc hε hval hA
  rw [ceil_one_sub_add_self_mul_nat ε n] at hconcentration
  exact le_trans (G.parallelRepeat_value_le_rawWinsAtLeastValue_all n) hconcentration

/-- `parallelRepeat_value_theorem2_concentration` with the arithmetic simplified:
`val(G^n) ≤ 2 (1 - (ε/2)/(1 - ε/4))^((ε²/320000) n / (c - log₂(1 - 3ε/4)))`. -/
theorem _root_.Games.Game.parallelRepeat_value_theorem2_concentration_simplified
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    (n : ℕ)
    {c ε : ℝ}
    (hc : 1 ≤ c)
    (hε : 0 < ε)
    (hval : G.value ≤ 1 - ε)
    (hA : AnswerAlphabetBound A c) :
    (G.parallelRepeat n).value ≤
      2 * (1 - (ε / 2) / (1 - ε / 4)) ^
        ((ε ^ 2 / 320000) * (n : ℝ) /
          (c - log2 (1 - 3 * ε / 4))) := by
  convert G.parallelRepeat_value_theorem2_concentration n hc hε hval hA using 4 <;> ring_nf

/-- For `0 < ε ≤ 1` and `r ≤ 1`, `1 - ε ≤ (1 - ε/2)^r`.  This gives Theorem 2 when its exponent
is at most one. -/
theorem _root_.Games.Game.one_sub_le_theorem2_base_rpow
    {ε r : ℝ}
    (hε : 0 < ε)
    (hε1 : ε ≤ 1)
    (hr1 : r ≤ 1) :
    1 - ε ≤ (1 - ε / 2) ^ r := by
  let b : ℝ := 1 - ε / 2
  have hb0 : 0 < b := by
    dsimp [b]
    nlinarith
  have hb1 : b ≤ 1 := by
    dsimp [b]
    nlinarith
  have hpow : b ^ (1 : ℝ) ≤ b ^ r :=
    Real.rpow_le_rpow_of_exponent_ge hb0 hb1 hr1
  have hb_le : b ≤ b ^ r := by
    simpa [b] using hpow
  dsimp [b] at hb_le
  nlinarith

/-- A quantitative form of `(1 - ε/2)^(2/ε) ≤ 1/2`. -/
theorem _root_.Games.Game.theorem2_base_rpow_two_div_epsilon_le_half
    {ε : ℝ}
    (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    (1 - ε / 2) ^ (2 / ε) ≤ (1 / 2 : ℝ) := by
  let p : ℝ := 1 - ε / 2
  have hp : 0 < p := by
    dsimp [p]
    nlinarith
  have hlogp : Real.log p ≤ -ε / 2 := by
    have h := Real.log_le_sub_one_of_pos hp
    dsimp [p] at h
    linarith
  have hcoef_pos : 0 < 2 / ε := by
    positivity
  have hcoef_eval : 2 / ε * (-ε / 2) = (-1 : ℝ) := by
    field_simp [ne_of_gt hε]
  have hlogpow : Real.log (p ^ (2 / ε)) ≤ -1 := by
    rw [Real.log_rpow hp]
    calc
      2 / ε * Real.log p ≤ 2 / ε * (-ε / 2) :=
        mul_le_mul_of_nonneg_left hlogp hcoef_pos.le
      _ = -1 := hcoef_eval
  have hneg_one_le_log_half : (-1 : ℝ) ≤ Real.log (1 / 2 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hlog2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      rw [Real.log_inv]
    rw [hlog2]
    linarith
  have hlogpow_le_loghalf : Real.log (p ^ (2 / ε)) ≤ Real.log (1 / 2 : ℝ) := by
    linarith
  exact
    (Real.log_le_log_iff (Real.rpow_pos_of_pos hp _)
      (by norm_num : (0 : ℝ) < 1 / 2)).mp hlogpow_le_loghalf

/-- For `0 < ε ≤ 1`, if `2/ε ≤ S - T` then `2 (1 - ε/2)^S ≤ (1 - ε/2)^T`. -/
theorem _root_.Games.Game.theorem2_absorb_two_of_gap
    {ε S T : ℝ}
    (hε : 0 < ε)
    (hε1 : ε ≤ 1)
    (hgap : 2 / ε ≤ S - T) :
    2 * (1 - ε / 2) ^ S ≤ (1 - ε / 2) ^ T := by
  let p : ℝ := 1 - ε / 2
  have hp : 0 < p := by
    dsimp [p]
    nlinarith
  have hp1 : p ≤ 1 := by
    dsimp [p]
    nlinarith
  have hsmall0 : 0 ≤ 2 / ε := by
    positivity
  have hgap_pow : p ^ (S - T) ≤ p ^ (2 / ε) :=
    Real.rpow_le_rpow_of_exponent_ge' hp.le hp1 hsmall0 hgap
  have hhalf : p ^ (2 / ε) ≤ (1 / 2 : ℝ) := by
    dsimp [p]
    exact theorem2_base_rpow_two_div_epsilon_le_half hε hε1
  have hgap_half : 2 * p ^ (S - T) ≤ 1 := by
    nlinarith
  have hpT_nonneg : 0 ≤ p ^ T :=
    Real.rpow_nonneg hp.le T
  calc
    2 * p ^ S = p ^ T * (2 * p ^ (S - T)) := by
      rw [show S = T + (S - T) by ring]
      rw [Real.rpow_add hp]
      ring_nf
    _ ≤ p ^ T * 1 := by
          exact mul_le_mul_of_nonneg_left hgap_half hpT_nonneg
    _ = p ^ T := by
          ring

/-- Theorem 2 when its exponent is at most one: if `0 < ε ≤ 1`, `G` has value at most `1 - ε`
and `α ε² n / c ≤ 1`, then `val(G^n) ≤ (1 - ε/2)^(α ε² n / c)`.  The bound follows from
`val(G^n) ≤ val(G)`, without the concentration theorem. -/
theorem _root_.Games.Game.parallelRepeat_value_theorem2_of_exponent_le_one
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
    (n : ℕ)
    {α c ε : ℝ}
    (hε : 0 < ε)
    (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε)
    (hexp : α * ε ^ 2 * (n : ℝ) / c ≤ 1) :
    (G.parallelRepeat n).value ≤ (1 - ε / 2) ^ (α * ε ^ 2 * (n : ℝ) / c) := by
  classical
  let r : ℝ := α * ε ^ 2 * (n : ℝ) / c
  have hbase : 1 - ε ≤ (1 - ε / 2) ^ r :=
    one_sub_le_theorem2_base_rpow hε hε1 (by simpa [r] using hexp)
  by_cases hn0 : n = 0
  · subst n
    simpa [r] using (G.parallelRepeat 0).value_le_one
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    exact le_trans (G.parallelRepeat_value_le_value_of_pos n hnpos) (le_trans hval hbase)

/-- Theorem 2 from the concentration bound, given the absorption inequality
`2 (1 - ε/2)^(ε² n / (960000 c)) ≤ (1 - ε/2)^(α ε² n / c)` as the hypothesis `habsorb`: under the
hypotheses of Theorem 2, `val(G^n) ≤ (1 - ε/2)^(α ε² n / c)`. -/
theorem _root_.Games.Game.parallelRepeat_value_theorem2_of_concentration_absorption
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    (n : ℕ)
    {α c ε : ℝ}
    (hc : 1 ≤ c)
    (hε : 0 < ε)
    (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε)
    (hA : AnswerAlphabetBound A c)
    (habsorb :
      2 * (1 - ε / 2) ^ (ε ^ 2 * (n : ℝ) / (960000 * c)) ≤
        (1 - ε / 2) ^ (α * ε ^ 2 * (n : ℝ) / c)) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ (α * ε ^ 2 * (n : ℝ) / c) := by
  let q : ℝ := 1 - (ε / 2) / (1 - ε / 4)
  let p : ℝ := 1 - ε / 2
  let R : ℝ :=
    (ε ^ 2 / 320000) * (n : ℝ) /
      (c - log2 (1 - 3 * ε / 4))
  let S : ℝ := ε ^ 2 * (n : ℝ) / (960000 * c)
  have hconc :
      (G.parallelRepeat n).value ≤ 2 * q ^ R := by
    dsimp [q, R]
    exact G.parallelRepeat_value_theorem2_concentration_simplified n hc hε hval hA
  have hq0 : 0 ≤ q := by
    dsimp [q]
    have h :=
      raoConcentrationDecayBase_pos (ε := ε) (δ := ε) hε1 hε
    have hden : 1 - ε + 3 * ε / 4 = 1 - ε / 4 := by
      ring
    rw [hden] at h
    exact le_of_lt h
  have hq_le_p : q ≤ p := by
    dsimp [q, p]
    exact theorem2_decayBase_le_base hε1
  have hp0 : 0 < p := by
    dsimp [p]
    nlinarith
  have hp1 : p ≤ 1 := by
    dsimp [p]
    nlinarith
  have hbasePos : 0 < 1 - 3 * ε / 4 := by
    nlinarith
  have hbaseLeOne : 1 - 3 * ε / 4 ≤ 1 := by
    nlinarith
  have hlogNonpos : log2 (1 - 3 * ε / 4) ≤ 0 :=
    log2_nonpos_of_pos_le_one hbasePos hbaseLeOne
  have hDpos : 0 < c - log2 (1 - 3 * ε / 4) := by
    nlinarith
  have hR0 : 0 ≤ R := by
    dsimp [R]
    positivity
  have hS0 : 0 ≤ S := by
    dsimp [S]
    positivity
  have hRgeS : S ≤ R := by
    dsimp [R, S]
    exact theorem2_concentration_exponent_lower n hc hε hε1
  have hq_pow_le_p_pow_R : q ^ R ≤ p ^ R :=
    Real.rpow_le_rpow hq0 hq_le_p hR0
  have hp_R_le_S : p ^ R ≤ p ^ S :=
    Real.rpow_le_rpow_of_exponent_ge' hp0.le hp1 hS0 hRgeS
  have hpow : q ^ R ≤ p ^ S :=
    le_trans hq_pow_le_p_pow_R hp_R_le_S
  calc
    (G.parallelRepeat n).value ≤ 2 * q ^ R := hconc
    _ ≤ 2 * p ^ S := by
          exact mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 2)
    _ ≤ (1 - ε / 2) ^ (α * ε ^ 2 * (n : ℝ) / c) := by
          simpa [p, S] using habsorb

/-- Theorem 2 when `2/ε ≤ ε² n / (960000 c) - α ε² n / c`, which lets the factor `2` of the
concentration bound be absorbed (`theorem2_absorb_two_of_gap`). -/
theorem _root_.Games.Game.parallelRepeat_value_theorem2_of_large_exponent_gap
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    (n : ℕ)
    {α c ε : ℝ}
    (hc : 1 ≤ c)
    (hε : 0 < ε)
    (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε)
    (hA : AnswerAlphabetBound A c)
    (hgap :
      2 / ε ≤
        ε ^ 2 * (n : ℝ) / (960000 * c) -
          α * ε ^ 2 * (n : ℝ) / c) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ (α * ε ^ 2 * (n : ℝ) / c) := by
  exact
    G.parallelRepeat_value_theorem2_of_concentration_absorption n hc hε hε1 hval hA
      (theorem2_absorb_two_of_gap hε hε1 hgap)

/-- If `3840000 c ≤ ε³ m`, then at `α = raoTheorem2Alpha` the exponent gap
`ε² m / (960000 c) - α ε² m / c` is at least `2/ε`. -/
theorem _root_.Games.Game.theorem2_largeGap_condition
    {c ε : ℝ} {m : ℕ}
    (hc : 1 ≤ c)
    (hε : 0 < ε)
    (hlarge : (3840000 : ℝ) * c ≤ ε ^ 3 * (m : ℝ)) :
    2 / ε ≤
      ε ^ 2 * (m : ℝ) / (960000 * c) -
        raoTheorem2Alpha * ε ^ 2 * (m : ℝ) / c := by
  have hcpos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  rw [raoTheorem2Alpha]
  field_simp [ne_of_gt hε, ne_of_gt hcpos]
  nlinarith

/-- For `ε > 0` and `n > 0`, some multiple `r n` with `r ≠ 0` satisfies
`3840000 c ≤ ε³ (r n)`. -/
theorem _root_.Games.Game.exists_theorem2_largeGap_mul
    (c ε : ℝ) {n : ℕ}
    (hε : 0 < ε)
    (hn : 0 < n) :
    ∃ r : ℕ, r ≠ 0 ∧
      (3840000 : ℝ) * c ≤ ε ^ 3 * ((r * n : ℕ) : ℝ) := by
  let C : ℝ := (3840000 : ℝ) * c / ε ^ 3
  rcases exists_nat_ge (C / (n : ℝ)) with ⟨r0, hr0⟩
  refine ⟨r0 + 1, Nat.succ_ne_zero r0, ?_⟩
  have hnpos : 0 < (n : ℝ) := by
    exact_mod_cast hn
  have hmul : C ≤ (r0 : ℝ) * (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hr0 (le_of_lt hnpos)
    field_simp [hnpos.ne'] at h
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
  have hmono : (r0 : ℝ) * (n : ℝ) ≤ ((r0 + 1 : ℕ) : ℝ) * (n : ℝ) := by
    gcongr
    exact_mod_cast Nat.le_succ r0
  have hC : C ≤ ((r0 + 1 : ℕ) : ℝ) * (n : ℝ) := le_trans hmul hmono
  have hε3pos : 0 < ε ^ 3 := by
    positivity
  have hmulε := mul_le_mul_of_nonneg_left hC hε3pos.le
  dsimp [C] at hmulε
  rw [Nat.cast_mul]
  field_simp [ne_of_gt hε3pos] at hmulε
  nlinarith

/-- Rao's Theorem 2 (Holenstein's bound) for arbitrary games: if `c ≥ 1`, `0 < ε ≤ 1`, `G` has
value at most `1 - ε` and Alice's answer set has at most `2^c` elements, then for every `n`,
`val(G^n) ≤ (1 - ε/2)^(α ε² n / c)` with `α = raoTheorem2Alpha`. -/
theorem _root_.Games.Game.parallelRepeat_value_theorem2
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    (n : ℕ)
    {c ε : ℝ}
    (hc : 1 ≤ c)
    (hε : 0 < ε)
    (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε)
    (hA : AnswerAlphabetBound A c) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ (raoTheorem2Alpha * ε ^ 2 * (n : ℝ) / c) := by
  classical
  let b : ℝ := 1 - ε / 2
  let T : ℝ := raoTheorem2Alpha * ε ^ 2 * (n : ℝ) / c
  change (G.parallelRepeat n).value ≤ b ^ T
  by_cases hnzero : n = 0
  · subst n
    have hT : T = 0 := by
      dsimp [T]
      ring
    rw [hT, Real.rpow_zero]
    exact (G.parallelRepeat 0).value_le_one
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hnzero
    have hb0 : 0 ≤ b := by
      dsimp [b]
      nlinarith
    by_contra hnot
    have hlt : b ^ T < (G.parallelRepeat n).value := lt_of_not_ge hnot
    rcases exists_theorem2_largeGap_mul c ε hε hnpos with ⟨r, hr_ne, hr_large⟩
    let M : ℕ := r * n
    have hgap :
        2 / ε ≤
          ε ^ 2 * (M : ℝ) / (960000 * c) -
            raoTheorem2Alpha * ε ^ 2 * (M : ℝ) / c := by
      dsimp [M]
      exact theorem2_largeGap_condition hc hε hr_large
    have hupper :
        (G.parallelRepeat M).value ≤
          b ^ (raoTheorem2Alpha * ε ^ 2 * (M : ℝ) / c) := by
      dsimp [M, b]
      exact G.parallelRepeat_value_theorem2_of_large_exponent_gap
        (r * n) hc hε hε1 hval hA hgap
    have hblock := G.parallelRepeat_value_pow_le_parallelRepeat_mul_value r n
    have hstrict :
        b ^ (raoTheorem2Alpha * ε ^ 2 * (M : ℝ) / c) <
          (G.parallelRepeat n).value ^ r := by
      have hpow := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hb0 T) hr_ne
      have hpow_eq :
          (b ^ T) ^ r = b ^ (raoTheorem2Alpha * ε ^ 2 * (M : ℝ) / c) := by
        calc
          (b ^ T) ^ r = (b ^ T) ^ (r : ℝ) := by
            rw [Real.rpow_natCast]
          _ = b ^ (T * (r : ℝ)) := by
            rw [Real.rpow_mul hb0]
          _ = b ^ (raoTheorem2Alpha * ε ^ 2 * (M : ℝ) / c) := by
            congr 1
            dsimp [T, M]
            norm_num [Nat.cast_mul]
            ring
      rwa [hpow_eq] at hpow
    exact (not_lt_of_ge (le_trans hblock hupper)) hstrict

end

/-- There is `α > 0` such that every game with value at most `1 - ε` (`ε > 0`) and
`|A| ≤ 2^c` (`c ≥ 1`) satisfies
`val(G^n) ≤ 2 (1 - (ε/2)/(1 - ε/4))^(α ε² n / (c - log₂(1 - 3ε/4)))` for every `n`. -/
theorem raoTheorem2_general_concentration :
    ∃ α : ℝ, 0 < α ∧
      ∀ {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
        [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
        [DecidableEq X] [DecidableEq Y] [DecidableEq A],
        ∀ (G : Game X Y A B) {c ε : ℝ},
          1 ≤ c → 0 < ε → G.value ≤ 1 - ε → Game.AnswerAlphabetBound A c →
            ∀ n : ℕ,
              (G.parallelRepeat n).value ≤
                2 * (1 - (ε / 2) / (1 - ε / 4)) ^
                  (α * ε ^ 2 * (n : ℝ) /
                    (c - log2 (1 - 3 * ε / 4))) := by
  refine ⟨generalRaoTheorem7Alpha, generalRaoTheorem7Alpha_pos, ?_⟩
  intro X Y A B _ _ _ _ _ _ _ _ _ _ _ G c ε hc hε hval hA n
  rw [generalRaoTheorem7Alpha]
  convert G.parallelRepeat_value_theorem2_concentration_simplified n hc hε hval hA using 4
  ring

/-- Rao's Theorem 2: there is `α > 0` such that every game with value at most `1 - ε` (`ε > 0`)
and `|A| ≤ 2^c` (`c ≥ 1`) satisfies `val(G^n) ≤ (1 - ε/2)^(α ε² n / c)` for every `n`. -/
theorem raoTheorem2_general :
    ∃ α : ℝ, 0 < α ∧
      ∀ {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
        [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
        [DecidableEq X] [DecidableEq Y] [DecidableEq A],
        ∀ (G : Game X Y A B) {c ε : ℝ},
          1 ≤ c → 0 < ε → G.value ≤ 1 - ε → Game.AnswerAlphabetBound A c →
            ∀ n : ℕ,
              (G.parallelRepeat n).value ≤
                (1 - ε / 2) ^ (α * ε ^ 2 * (n : ℝ) / c) := by
  refine ⟨raoTheorem2Alpha, raoTheorem2Alpha_pos, ?_⟩
  intro X Y A B _ _ _ _ _ _ _ _ _ _ _ G c ε hc hε hval hA n
  have hε1 : ε ≤ 1 := by
    have hv0 := G.value_nonneg
    linarith
  exact G.parallelRepeat_value_theorem2 n hc hε hε1 hval hA

end

end Games.Rao
