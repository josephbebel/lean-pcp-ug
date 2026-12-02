import Games.Rao.Concentration.General.Time
import Games.Rao.Concentration.Theorem7Paper

/-!
# Theorem 7 of Rao for arbitrary games, for all `n`

This file proves the concentration bound of Theorem 7 of Anup Rao, *Parallel Repetition in
Projection Games and a Concentration Bound*, for arbitrary finite games whose answer alphabet has
size at most `2^c`, with exponent constant `α = 1/320000` (`raoTheorem7_general`): the probability
of winning at least `⌈(1 - ε + δ) n⌉` of `n` coordinates is at most
`2 (1 - (δ/2) / (1 - ε + 3δ/4))^(α δ² n / (c - log₂(1 - ε + δ/4)))`.

When `δ ≤ ε` and Rao's time parameter `t` of equation (4) is at least one, the bound follows from
the floor-time theorem `rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_floor_time`, since
`⌊t⌋ ≥ t/2`. When `t < 1` the exponent is at most `1/16` and the base is at least `1/3`, so the
right side is at least `1`. When `δ > ε` more than `n` wins are required and the probability is `0`.
-/

namespace Games.Rao
open Probability

noncomputable section

open scoped BigOperators

/-- The exponent constant `α = 1/320000` used in Theorem 7 for arbitrary games. -/
def generalRaoTheorem7Alpha : ℝ := (320000 : ℝ)⁻¹

theorem generalRaoTheorem7Alpha_pos : 0 < generalRaoTheorem7Alpha := by
  norm_num [generalRaoTheorem7Alpha]

theorem generalRaoTheorem7Exponent_eq (c ε δ : ℝ) (n : ℕ) :
    generalRaoTheorem7Alpha * δ ^ 2 * (n : ℝ) /
        (c - log2 (1 - ε + δ / 4)) =
      (δ ^ 2 / 320000) * (n : ℝ) /
        (c - log2 (1 - ε + δ / 4)) := by
  rw [generalRaoTheorem7Alpha]
  ring

/-- If `t ≥ 1`, then `⌊t⌋` is at least half of `t`. -/
theorem half_le_floor_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    t / 2 ≤ (Nat.floor t : ℝ) := by
  have ht0 : 0 ≤ t := le_trans zero_le_one ht
  have hfloor_one : (1 : ℕ) ≤ Nat.floor t :=
    Nat.le_floor (n := 1) (by simpa using ht)
  have hfloor_one_real : (1 : ℝ) ≤ (Nat.floor t : ℝ) := by
    exact_mod_cast hfloor_one
  have hlt : t < (Nat.floor t : ℝ) + 1 := by
    exact (Nat.floor_eq_iff ht0).mp rfl |>.2
  nlinarith

/-- If `1/3 ≤ q ≤ 1` and `r ≤ 1/16`, then `1 ≤ 2 q^r`. -/
theorem one_le_two_mul_rpow_of_one_div_three_le_of_exp_le_one_sixteen
    {q r : ℝ}
    (hq13 : (1 / 3 : ℝ) ≤ q)
    (hq1 : q ≤ 1)
    (hr : r ≤ (1 / 16 : ℝ)) :
    1 ≤ 2 * q ^ r := by
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 3) hq13
  have hq0' : 0 ≤ q := hq0.le
  have hq_pow_floor : (1 / 2 : ℝ) ≤ q ^ ((16 : ℝ)⁻¹) := by
    have hpow_lower : (1 / 2 : ℝ) ^ (16 : ℕ) ≤ q := by
      nlinarith [hq13]
    have hpow_nat :
        (1 / 2 : ℝ) ^ (16 : ℕ) ≤ (q ^ ((16 : ℝ)⁻¹)) ^ (16 : ℕ) := by
      rw [show ((16 : ℝ)⁻¹) = (((16 : ℕ) : ℝ)⁻¹) by norm_num]
      rw [Real.rpow_inv_natCast_pow hq0' (by norm_num : (16 : ℕ) ≠ 0)]
      exact hpow_lower
    have hpow :
        (1 / 2 : ℝ) ^ (16 : ℝ) ≤ (q ^ ((16 : ℝ)⁻¹)) ^ (16 : ℝ) := by
      simpa [Real.rpow_natCast] using hpow_nat
    exact (Real.rpow_le_rpow_iff
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (Real.rpow_nonneg hq0' ((16 : ℝ)⁻¹))
      (by norm_num : (0 : ℝ) < 16)).mp hpow
  have hq_pow_mono : q ^ ((16 : ℝ)⁻¹) ≤ q ^ r :=
    Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (by simpa using hr)
  have hhalf : (1 / 2 : ℝ) ≤ q ^ r := le_trans hq_pow_floor hq_pow_mono
  nlinarith

/-- For `ε ≤ 1` and `0 < δ`, the decay base `1 - (δ/2) / (1 - ε + 3δ/4)` of Theorem 7 is at
least `1/3`. -/
theorem one_div_three_le_raoConcentrationDecayBase
    {ε δ : ℝ}
    (hε1 : ε ≤ 1)
    (hδ : 0 < δ) :
    (1 / 3 : ℝ) ≤ 1 - (δ / 2) / (1 - ε + 3 * δ / 4) := by
  have hdenBase : 0 < 1 - ε + 3 * δ / 4 :=
    raoConcentrationDenominatorBase_pos hε1 hδ
  rw [← general_rao_paper_ratio_eq_one_sub (ne_of_gt hdenBase)]
  rw [le_div_iff₀ hdenBase]
  nlinarith

section
open Games.Game

variable {X Y A B R : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Theorem 7 for a fixed deterministic strategy in an arbitrary game, for every `n`: if `1 ≤ c`,
`0 < δ`, the game has value at most `1 - ε` and `|A| ≤ 2^c`, then `σ` wins at least
`⌈(1 - ε + δ) n⌉` coordinates with probability at most
`2 (1 - (δ/2) / (1 - ε + 3δ/4))^((δ² / 320000) n / (c - log₂(1 - ε + δ/4)))`. -/
theorem _root_.Games.Game.rawWinsAtLeastProb_theorem7
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {c ε δ : ℝ}
    (hc : 1 ≤ c)
    (hδ : 0 < δ)
    (hval : G.value ≤ 1 - ε)
    (hA : AnswerAlphabetBound A c) :
    G.rawWinsAtLeastProb n σ (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        ((δ ^ 2 / 320000) * (n : ℝ) /
          (c - log2 (1 - ε + δ / 4))) := by
  classical
  have hε1 : ε ≤ 1 := by
    have hv0 := G.value_nonneg
    linarith
  by_cases hδε : δ ≤ ε
  · let t : ℝ := raoConcentrationTime (δ / 100) (n : ℝ) c ε
    let D : ℝ := c - log2 (1 - ε + δ / 4)
    let q : ℝ := 1 - (δ / 2) / (1 - ε + 3 * δ / 4)
    let rExp : ℝ := (δ ^ 2 / 320000) * (n : ℝ) / D
    have hc0 : 0 ≤ c := le_trans zero_le_one hc
    have hδ1 : δ ≤ 1 := le_trans hδε hε1
    have hbasePos : 0 < 1 - ε + δ / 4 :=
      raoConcentrationNumeratorBase_pos hε1 hδ
    have hdenBase : 0 < 1 - ε + 3 * δ / 4 :=
      raoConcentrationDenominatorBase_pos hε1 hδ
    have hdom : (δ / 100) ^ 2 ≤ D := by
      dsimp [D]
      exact rao_concentration_denominator_dominates_beta_sq hc0 hδ.le hδε hbasePos
    have hDpos : 0 < D :=
      lt_of_lt_of_le (by positivity : 0 < (δ / 100) ^ 2) hdom
    have ht0 : 0 ≤ t := by
      dsimp [t]
      exact raoConcentrationTime_delta_over_hundred_nonneg_of_delta_le_epsilon
        (n := n) (c := c) (ε := ε) (δ := δ) hc0 hδ hδε hbasePos
    have hrate_le_t :
        (δ ^ 2 / 20000) * (n : ℝ) / D ≤ t := by
      dsimp [t, D]
      convert rao_theorem7_rate_le_concentration_time
        (n := (n : ℝ)) (c := c) (ε := ε) (δ := δ)
        (Nat.cast_nonneg n) (by simpa [D] using hDpos) (by simpa [D] using hdom) using 1
      ring
    have hr_le_t_div : rExp ≤ t / 16 := by
      have hr_eq : rExp = ((δ ^ 2 / 20000) * (n : ℝ) / D) / 16 := by
        dsimp [rExp, D]
        ring
      rw [hr_eq]
      nlinarith
    by_cases ht1 : 1 ≤ t
    · have hfloor : t / 2 ≤ (Nat.floor t : ℝ) :=
        half_le_floor_of_one_le ht1
      have hrfloor :
          rExp ≤ (Nat.floor (raoConcentrationTime (δ / 100) (n : ℝ) c ε) : ℝ) := by
        dsimp [t] at hfloor
        dsimp [rExp] at hr_le_t_div
        nlinarith
      change
        G.rawWinsAtLeastProb n σ (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
          2 * q ^ rExp
      exact
        G.rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_floor_time
          n σ hc hδ hδ1 hδε hbasePos hdenBase hval hA hrfloor
    · have ht_lt_one : t < 1 := lt_of_not_ge ht1
      have hr_le : rExp ≤ (1 / 16 : ℝ) := by
        nlinarith
      have hq13 : (1 / 3 : ℝ) ≤ q := by
        dsimp [q]
        exact one_div_three_le_raoConcentrationDecayBase hε1 hδ
      have hq1 : q ≤ 1 := by
        dsimp [q]
        rw [← general_rao_paper_ratio_eq_one_sub (ne_of_gt hdenBase)]
        exact le_of_lt (general_rao_paper_ratio_lt_one hdenBase hδ)
      have htrivial : 1 ≤ 2 * q ^ rExp :=
        one_le_two_mul_rpow_of_one_div_three_le_of_exp_le_one_sixteen
          hq13 hq1 hr_le
      calc
        G.rawWinsAtLeastProb n σ (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤ 1 :=
          G.rawWinsAtLeastProb_le_one n σ _
        _ ≤ 2 * q ^ rExp := htrivial
  · have hδgt : ε < δ := lt_of_not_ge hδε
    by_cases hn0 : n = 0
    · subst n
      have hprob_le :
          G.rawWinsAtLeastProb 0 σ
              (Nat.ceil ((1 - ε + δ) * (((0 : ℕ) : ℝ)))) ≤ 1 :=
        G.rawWinsAtLeastProb_le_one 0 σ _
      calc
        G.rawWinsAtLeastProb 0 σ
            (Nat.ceil ((1 - ε + δ) * (((0 : ℕ) : ℝ)))) ≤ 1 := hprob_le
        _ ≤ 2 := by norm_num
        _ = 2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
            ((δ ^ 2 / 320000) * (((0 : ℕ) : ℝ)) /
              (c - log2 (1 - ε + δ / 4))) := by
              simp
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hfactor : 1 < 1 - ε + δ := by linarith
      have hceil_gt : n < Nat.ceil ((1 - ε + δ) * (n : ℝ)) :=
        nat_lt_ceil_mul_nat_of_one_lt hfactor hnpos
      rw [G.rawWinsAtLeastProb_eq_zero_of_nat_lt n σ hceil_gt]
      have hbase_nonneg : 0 ≤ 1 - (δ / 2) / (1 - ε + 3 * δ / 4) :=
        le_of_lt (raoConcentrationDecayBase_pos hε1 hδ)
      positivity

/-- The bound of `rawWinsAtLeastProb_theorem7` for the best deterministic strategy. -/
theorem _root_.Games.Game.rawWinsAtLeastValue_theorem7
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    (n : ℕ)
    {c ε δ : ℝ}
    (hc : 1 ≤ c)
    (hδ : 0 < δ)
    (hval : G.value ≤ 1 - ε)
    (hA : AnswerAlphabetBound A c) :
    G.rawWinsAtLeastValue n (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        ((δ ^ 2 / 320000) * (n : ℝ) /
          (c - log2 (1 - ε + δ / 4))) := by
  exact G.rawWinsAtLeastValue_le_of_forall_strategy (by
    intro σ
    exact G.rawWinsAtLeastProb_theorem7 n σ hc hδ hval hA)

/-- The bound of `rawWinsAtLeastProb_theorem7` for a strategy using finite shared randomness
`ρ`. -/
theorem _root_.Games.Game.randomized_rawWinsAtLeastProb_theorem7
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    {R : Type*} [Fintype R]
    (ρ : FDist R)
    (n : ℕ)
    (sa : R → (Fin n → X) → (Fin n → A))
    (sb : R → (Fin n → Y) → (Fin n → B))
    {c ε δ : ℝ}
    (hc : 1 ≤ c)
    (hδ : 0 < δ)
    (hval : G.value ≤ 1 - ε)
    (hA : AnswerAlphabetBound A c) :
    (∑ r, (ρ.p r : ℝ) *
      G.rawWinsAtLeastProb n (sa r, sb r)
        (Nat.ceil ((1 - ε + δ) * (n : ℝ)))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        ((δ ^ 2 / 320000) * (n : ℝ) /
          (c - log2 (1 - ε + δ / 4))) := by
  have hvalue :
      G.rawWinsAtLeastValue n (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
        2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
          ((δ ^ 2 / 320000) * (n : ℝ) /
            (c - log2 (1 - ε + δ / 4))) :=
    G.rawWinsAtLeastValue_theorem7 n hc hδ hval hA
  exact le_trans
    (G.randomized_rawWinsAtLeastProb_le_rawWinsAtLeastValue ρ n sa sb
      (Nat.ceil ((1 - ε + δ) * (n : ℝ)))) hvalue

end

/-- Theorem 7 of Rao for arbitrary finite games: there is a universal `α > 0` such that, whenever
`1 ≤ c`, `0 < δ`, `G` has value at most `1 - ε` and its answer alphabet `A` has size at most `2^c`,
for every `n` the best probability of winning at least `⌈(1 - ε + δ) n⌉` coordinates of `G^n` is at
most `2 (1 - (δ/2) / (1 - ε + 3δ/4))^(α δ² n / (c - log₂(1 - ε + δ/4)))`. -/
theorem raoTheorem7_general :
    ∃ α : ℝ, 0 < α ∧
      ∀ {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
        [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
        [DecidableEq X] [DecidableEq Y] [DecidableEq A],
        ∀ (G : Game X Y A B) {c ε δ : ℝ},
          1 ≤ c → 0 < δ → G.value ≤ 1 - ε → Game.AnswerAlphabetBound A c →
            ∀ n : ℕ,
              G.rawWinsAtLeastValue n (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
                2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
                  (α * δ ^ 2 * (n : ℝ) / (c - log2 (1 - ε + δ / 4))) := by
  refine ⟨generalRaoTheorem7Alpha, generalRaoTheorem7Alpha_pos, ?_⟩
  intro X Y A B _ _ _ _ _ _ _ _ _ _ _ G c ε δ hc hδ hval hA n
  rw [generalRaoTheorem7Exponent_eq]
  exact G.rawWinsAtLeastValue_theorem7 n hc hδ hval hA

end

end Games.Rao
