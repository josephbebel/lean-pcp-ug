import PCP.Hastad.InnerGap
import Games.Rao.UniqueGapTheorem4
import Games.Rao.Soundness.Theorem4Sharp

/-!
# Rao's Theorem 4 composed with the folded Håstad verifier

This module composes the folded Håstad verifier with Rao's parallel repetition Theorem 4, which
bounds the value of `G^n` for every repetition count `n`: `G.value ≤ 1 - ε` gives
`(G^n).value ≤ (1 - ε/2)^⌊αεn⌋` with `α = 10⁻⁶` (`raoTheorem4Alpha`), and versions with real
exponent `α'εn` for `α' = 1/2000000` (`raoTheorem4RealAlpha`) and the sharper
`α' = 1/200000` (`raoTheorem4SharpRealAlpha`).  Unlike `PCP.Hastad.Composition.RaoGap`, the
statements here need no `largeEnoughForRao` hypothesis.

Each gap theorem says: for `0 < ρ ≤ 1/2`, `0 ≤ δ`, `0 < ε`, and `n` such that Rao's bound is at
most `ρδ²`, the folded MAX-3LIN instance over `G^n` has value at least `1 - ρ` when `G.value = 1`
(at least `1/2 + (1/2 - ρ)(1 - nη)` when `G` is a unique game with `1 - η ≤ G.value`) and at most
`1/2 + δ` when `G.value ≤ 1 - ε`.  The `bitGap` versions state the same for `bitValue`, the
optimum over Boolean (XOR-form) assignments.  The `exists_..._repetition_count_...` theorems
choose such an `n`.
-/

namespace PCP.Hastad
open Games

noncomputable section

section

open Games.Rao

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y]
variable [DecidableEq A] [DecidableEq B]

/-- The MAX-3LIN gap after Rao repetition for a projection game, with the integral Theorem 4
exponent: if `(1 - ε/2)^⌊αεn⌋ ≤ ρδ²`, the folded MAX-3LIN instance over `G^n` has value at least
`1 - ρ` if `G.value = 1`, and at most `1/2 + δ` if `G.value ≤ 1 - ε`. -/
theorem foldedMax3Lin_parallelRepeat_gap_correct_theorem4
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    {ε δ : ℝ} {n : ℕ} (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (hδ : 0 ≤ δ)
    (hε0 : 0 < ε)
    (houter :
      (1 - ε / 2) ^ Nat.floor (raoTheorem4Alpha * ε * (n : ℝ)) ≤
        (ρ : ℝ) * δ ^ 2) :
    (G.value = 1 →
        1 - (ρ : ℝ) ≤ (foldedMax3Lin (G.parallelRepeat n) ρ hρ).value) ∧
      (G.value ≤ 1 - ε →
        (foldedMax3Lin (G.parallelRepeat n) ρ hρ).value ≤ 1 / 2 + δ) := by
  constructor
  · intro hyes
    have hrep : 1 ≤ (G.parallelRepeat n).value := by
      have hpow := ProjectionGame.value_pow_le_parallelRepeat_value (G := G) n
      simp [hyes] at hpow
      exact hpow
    have hcoef : 0 ≤ 1 / 2 - (ρ : ℝ) := by
      linarith
    have hmono :
        1 - (ρ : ℝ) ≤
          1 / 2 + (1 / 2 - (ρ : ℝ)) * (G.parallelRepeat n).value := by
      nlinarith
    exact hmono.trans (foldedMax3Lin_value_ge_completeness (G.parallelRepeat n) ρ hρ)
  · intro hno
    have hrep :
        (G.parallelRepeat n).value ≤
          (1 - ε / 2) ^ Nat.floor (raoTheorem4Alpha * ε * (n : ℝ)) :=
      G.parallel_repetition_theorem4_explicit n hε0 hno
    exact foldedMax3Lin_value_le_half_add_of_value_le
      (G.parallelRepeat n) ρ hρ hρpos hρhalf δ hδ (hrep.trans houter)

/-- `foldedMax3Lin_parallelRepeat_gap_correct_theorem4` for `bitValue`. -/
theorem foldedMax3Lin_parallelRepeat_bitGap_correct_theorem4
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    {ε δ : ℝ} {n : ℕ} (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (hδ : 0 ≤ δ)
    (hε0 : 0 < ε)
    (houter :
      (1 - ε / 2) ^ Nat.floor (raoTheorem4Alpha * ε * (n : ℝ)) ≤
        (ρ : ℝ) * δ ^ 2) :
    (G.value = 1 →
        1 - (ρ : ℝ) ≤ (foldedMax3Lin (G.parallelRepeat n) ρ hρ).bitValue) ∧
      (G.value ≤ 1 - ε →
        (foldedMax3Lin (G.parallelRepeat n) ρ hρ).bitValue ≤ 1 / 2 + δ) := by
  rw [WeightedMax3Lin.bitValue_eq_value]
  exact foldedMax3Lin_parallelRepeat_gap_correct_theorem4
    G ρ hρ hρpos hρhalf hδ hε0 houter

/-- Completeness after repetition: if `1 - β ≤ G.value` (with `1 - β ≥ 0` and `ρ ≤ 1/2`), the
folded MAX-3LIN instance over `G^n` has `bitValue` at least `1/2 + (1/2 - ρ)(1 - β)^n`. -/
theorem foldedMax3Lin_parallelRepeat_bitValue_ge_repeated_completeness
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    {β : ℝ} {n : ℕ} (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (hβnonneg : 0 ≤ 1 - β)
    (hyes : 1 - β ≤ G.value) :
    1 / 2 + (1 / 2 - (ρ : ℝ)) * (1 - β) ^ n ≤
      (foldedMax3Lin (G.parallelRepeat n) ρ hρ).bitValue := by
  have hpow_mono : (1 - β) ^ n ≤ G.value ^ n :=
    pow_le_pow_left₀ hβnonneg hyes n
  have hrepeat_pow : G.value ^ n ≤ (G.parallelRepeat n).value :=
    ProjectionGame.value_pow_le_parallelRepeat_value (G := G) n
  have hrepeat : (1 - β) ^ n ≤ (G.parallelRepeat n).value :=
    hpow_mono.trans hrepeat_pow
  have hcoef : 0 ≤ 1 / 2 - (ρ : ℝ) := by
    linarith
  have hmono :
      1 / 2 + (1 / 2 - (ρ : ℝ)) * (1 - β) ^ n ≤
        1 / 2 + (1 / 2 - (ρ : ℝ)) * (G.parallelRepeat n).value := by
    nlinarith
  have hinner :
      1 / 2 + (1 / 2 - (ρ : ℝ)) * (G.parallelRepeat n).value ≤
        (foldedMax3Lin (G.parallelRepeat n) ρ hρ).bitValue := by
    rw [WeightedMax3Lin.bitValue_eq_value]
    exact foldedMax3Lin_value_ge_completeness (G.parallelRepeat n) ρ hρ
  exact hmono.trans hinner

/-- `foldedMax3Lin_parallelRepeat_gap_correct_theorem4` with the real exponent of Theorem 4:
the hypothesis is `(1 - ε/2)^(α'εn) ≤ ρδ²` with `α' = raoTheorem4RealAlpha`. -/
theorem foldedMax3Lin_parallelRepeat_gap_correct_theorem4_real_exp
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    {ε δ : ℝ} {n : ℕ} (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (hδ : 0 ≤ δ)
    (hε0 : 0 < ε)
    (houter :
      (1 - ε / 2) ^ (raoTheorem4RealAlpha * ε * (n : ℝ)) ≤
        (ρ : ℝ) * δ ^ 2) :
    (G.value = 1 →
        1 - (ρ : ℝ) ≤ (foldedMax3Lin (G.parallelRepeat n) ρ hρ).value) ∧
      (G.value ≤ 1 - ε →
        (foldedMax3Lin (G.parallelRepeat n) ρ hρ).value ≤ 1 / 2 + δ) := by
  constructor
  · intro hyes
    have hrep : 1 ≤ (G.parallelRepeat n).value := by
      have hpow := ProjectionGame.value_pow_le_parallelRepeat_value (G := G) n
      simp [hyes] at hpow
      exact hpow
    have hcoef : 0 ≤ 1 / 2 - (ρ : ℝ) := by
      linarith
    have hmono :
        1 - (ρ : ℝ) ≤
          1 / 2 + (1 / 2 - (ρ : ℝ)) * (G.parallelRepeat n).value := by
      nlinarith
    exact hmono.trans (foldedMax3Lin_value_ge_completeness (G.parallelRepeat n) ρ hρ)
  · intro hno
    have hrep :
        (G.parallelRepeat n).value ≤
          (1 - ε / 2) ^ (raoTheorem4RealAlpha * ε * (n : ℝ)) :=
      G.parallel_repetition_theorem4_real_exp n hε0 hno
    exact foldedMax3Lin_value_le_half_add_of_value_le
      (G.parallelRepeat n) ρ hρ hρpos hρhalf δ hδ (hrep.trans houter)

/-- `foldedMax3Lin_parallelRepeat_gap_correct_theorem4_real_exp` for `bitValue`. -/
theorem foldedMax3Lin_parallelRepeat_bitGap_correct_theorem4_real_exp
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    {ε δ : ℝ} {n : ℕ} (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (hδ : 0 ≤ δ)
    (hε0 : 0 < ε)
    (houter :
      (1 - ε / 2) ^ (raoTheorem4RealAlpha * ε * (n : ℝ)) ≤
        (ρ : ℝ) * δ ^ 2) :
    (G.value = 1 →
        1 - (ρ : ℝ) ≤ (foldedMax3Lin (G.parallelRepeat n) ρ hρ).bitValue) ∧
      (G.value ≤ 1 - ε →
        (foldedMax3Lin (G.parallelRepeat n) ρ hρ).bitValue ≤ 1 / 2 + δ) := by
  rw [WeightedMax3Lin.bitValue_eq_value]
  exact foldedMax3Lin_parallelRepeat_gap_correct_theorem4_real_exp
    G ρ hρ hρpos hρhalf hδ hε0 houter

/-- `foldedMax3Lin_parallelRepeat_gap_correct_theorem4` with the sharper real exponent: the
hypothesis is `(1 - ε/2)^(α'εn) ≤ ρδ²` with `α' = raoTheorem4SharpRealAlpha`. -/
theorem foldedMax3Lin_parallelRepeat_gap_correct_theorem4_sharp_real_exp
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    {ε δ : ℝ} {n : ℕ} (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (hδ : 0 ≤ δ)
    (hε0 : 0 < ε)
    (houter :
      (1 - ε / 2) ^ (raoTheorem4SharpRealAlpha * ε * (n : ℝ)) ≤
        (ρ : ℝ) * δ ^ 2) :
    (G.value = 1 →
        1 - (ρ : ℝ) ≤ (foldedMax3Lin (G.parallelRepeat n) ρ hρ).value) ∧
      (G.value ≤ 1 - ε →
        (foldedMax3Lin (G.parallelRepeat n) ρ hρ).value ≤ 1 / 2 + δ) := by
  constructor
  · intro hyes
    have hrep : 1 ≤ (G.parallelRepeat n).value := by
      have hpow := ProjectionGame.value_pow_le_parallelRepeat_value (G := G) n
      simp [hyes] at hpow
      exact hpow
    have hcoef : 0 ≤ 1 / 2 - (ρ : ℝ) := by
      linarith
    have hmono :
        1 - (ρ : ℝ) ≤
          1 / 2 + (1 / 2 - (ρ : ℝ)) * (G.parallelRepeat n).value := by
      nlinarith
    exact hmono.trans (foldedMax3Lin_value_ge_completeness (G.parallelRepeat n) ρ hρ)
  · intro hno
    have hrep :
        (G.parallelRepeat n).value ≤
          (1 - ε / 2) ^ (raoTheorem4SharpRealAlpha * ε * (n : ℝ)) :=
      G.parallel_repetition_theorem4_sharp_real_exp n hε0 hno
    exact foldedMax3Lin_value_le_half_add_of_value_le
      (G.parallelRepeat n) ρ hρ hρpos hρhalf δ hδ (hrep.trans houter)

/-- `foldedMax3Lin_parallelRepeat_gap_correct_theorem4_sharp_real_exp` for `bitValue`. -/
theorem foldedMax3Lin_parallelRepeat_bitGap_correct_theorem4_sharp_real_exp
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    {ε δ : ℝ} {n : ℕ} (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (hδ : 0 ≤ δ)
    (hε0 : 0 < ε)
    (houter :
      (1 - ε / 2) ^ (raoTheorem4SharpRealAlpha * ε * (n : ℝ)) ≤
        (ρ : ℝ) * δ ^ 2) :
    (G.value = 1 →
        1 - (ρ : ℝ) ≤ (foldedMax3Lin (G.parallelRepeat n) ρ hρ).bitValue) ∧
      (G.value ≤ 1 - ε →
        (foldedMax3Lin (G.parallelRepeat n) ρ hρ).bitValue ≤ 1 / 2 + δ) := by
  rw [WeightedMax3Lin.bitValue_eq_value]
  exact foldedMax3Lin_parallelRepeat_gap_correct_theorem4_sharp_real_exp
    G ρ hρ hρpos hρhalf hδ hε0 houter

/-- The MAX-3LIN gap after Rao repetition with one parameter `ε` on both sides, for `bitValue`:
if `ρ ≤ ε` and `(1 - εOuter/2)^⌊α·εOuter·n⌋ ≤ ρε²`, the folded MAX-3LIN instance over `G^n` has
value at least `1 - ε` if `G.value = 1`, and at most `1/2 + ε` if `G.value ≤ 1 - εOuter`. -/
theorem foldedMax3Lin_parallelRepeat_epsilon_bitGap_correct_theorem4
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    {ε εOuter : ℝ} {n : ℕ} (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (hε0 : 0 ≤ ε) (hρleε : (ρ : ℝ) ≤ ε)
    (hεOuter0 : 0 < εOuter)
    (houter :
      (1 - εOuter / 2) ^ Nat.floor (raoTheorem4Alpha * εOuter * (n : ℝ)) ≤
        (ρ : ℝ) * ε ^ 2) :
    (G.value = 1 →
        1 - ε ≤ (foldedMax3Lin (G.parallelRepeat n) ρ hρ).bitValue) ∧
      (G.value ≤ 1 - εOuter →
        (foldedMax3Lin (G.parallelRepeat n) ρ hρ).bitValue ≤ 1 / 2 + ε) := by
  have hgap := foldedMax3Lin_parallelRepeat_bitGap_correct_theorem4
    G ρ hρ hρpos hρhalf hε0 hεOuter0 houter
  constructor
  · intro hyes
    have hbase : 1 - (ρ : ℝ) ≤ (foldedMax3Lin (G.parallelRepeat n) ρ hρ).bitValue :=
      hgap.1 hyes
    linarith
  · exact hgap.2

variable {S : Type*}
variable [Fintype S] [DecidableEq S]

/-- The MAX-3LIN gap after Rao repetition for a unique game, with the integral Theorem 4
exponent: if `(1 - ε/2)^⌊αεn⌋ ≤ ρδ²`, the folded MAX-3LIN instance over `G^n` has value at least
`1/2 + (1/2 - ρ)(1 - nη)` if `1 - η ≤ G.value`, and at most `1/2 + δ` if `G.value ≤ 1 - ε`. -/
theorem unique_foldedMax3Lin_parallelRepeat_gap_correct_theorem4
    (G : UniqueGame X Y S) [Nonempty S]
    {η ε δ : ℝ} {n : ℕ} (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (hδ : 0 ≤ δ)
    (hε0 : 0 < ε)
    (houter :
      (1 - ε / 2) ^ Nat.floor (raoTheorem4Alpha * ε * (n : ℝ)) ≤
        (ρ : ℝ) * δ ^ 2) :
    (1 - η ≤ G.value →
        1 / 2 + (1 / 2 - (ρ : ℝ)) * (1 - (n : ℝ) * η) ≤
          (foldedMax3Lin (G.parallelRepeat n).toProjectionGame ρ hρ).value) ∧
      (G.value ≤ 1 - ε →
        (foldedMax3Lin (G.parallelRepeat n).toProjectionGame ρ hρ).value ≤ 1 / 2 + δ) := by
  constructor
  · intro hyes
    have hrep : 1 - (n : ℝ) * η ≤ (G.parallelRepeat n).value :=
      G.one_sub_nat_mul_le_parallelRepeat_value' n hyes
    have hrep' : 1 - (n : ℝ) * η ≤ (G.parallelRepeat n).toProjectionGame.value := by
      simpa [UniqueGame.value] using hrep
    have hcoef : 0 ≤ 1 / 2 - (ρ : ℝ) := by
      linarith
    have hmono :
        1 / 2 + (1 / 2 - (ρ : ℝ)) * (1 - (n : ℝ) * η) ≤
          1 / 2 + (1 / 2 - (ρ : ℝ)) * (G.parallelRepeat n).toProjectionGame.value := by
      nlinarith
    exact hmono.trans
      (foldedMax3Lin_value_ge_completeness (G.parallelRepeat n).toProjectionGame ρ hρ)
  · intro hno
    have hrep :
        (G.parallelRepeat n).value ≤
          (1 - ε / 2) ^ Nat.floor (raoTheorem4Alpha * ε * (n : ℝ)) :=
      G.parallel_repetition_theorem4_explicit n hε0 hno
    have hrep' :
        (G.parallelRepeat n).toProjectionGame.value ≤ (ρ : ℝ) * δ ^ 2 := by
      have hrepToProjection :
          (G.parallelRepeat n).toProjectionGame.value ≤
            (1 - ε / 2) ^ Nat.floor (raoTheorem4Alpha * ε * (n : ℝ)) := by
        simpa [UniqueGame.value] using hrep
      exact hrepToProjection.trans houter
    exact foldedMax3Lin_value_le_half_add_of_value_le
      (G.parallelRepeat n).toProjectionGame ρ hρ hρpos hρhalf δ hδ hrep'

/-- `unique_foldedMax3Lin_parallelRepeat_gap_correct_theorem4` for `bitValue`. -/
theorem unique_foldedMax3Lin_parallelRepeat_bitGap_correct_theorem4
    (G : UniqueGame X Y S) [Nonempty S]
    {η ε δ : ℝ} {n : ℕ} (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (hδ : 0 ≤ δ)
    (hε0 : 0 < ε)
    (houter :
      (1 - ε / 2) ^ Nat.floor (raoTheorem4Alpha * ε * (n : ℝ)) ≤
        (ρ : ℝ) * δ ^ 2) :
    (1 - η ≤ G.value →
        1 / 2 + (1 / 2 - (ρ : ℝ)) * (1 - (n : ℝ) * η) ≤
          (foldedMax3Lin (G.parallelRepeat n).toProjectionGame ρ hρ).bitValue) ∧
      (G.value ≤ 1 - ε →
        (foldedMax3Lin (G.parallelRepeat n).toProjectionGame ρ hρ).bitValue ≤ 1 / 2 + δ) := by
  rw [WeightedMax3Lin.bitValue_eq_value]
  exact unique_foldedMax3Lin_parallelRepeat_gap_correct_theorem4
    G ρ hρ hρpos hρhalf hδ hε0 houter

/-- For `0 < ε ≤ 1`, `ρ > 0` and `δ > 0` there is `n` with `(1 - ε/2)^⌊αεn⌋ ≤ ρδ²`
(`α = raoTheorem4Alpha`). -/
theorem exists_raoTheorem4_repetition_count_for_hastad_outer
    {ε ρ δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hρ0 : 0 < ρ) (hδ0 : 0 < δ) :
    ∃ n : ℕ,
      (1 - ε / 2) ^ Nat.floor (raoTheorem4Alpha * ε * (n : ℝ)) ≤ ρ * δ ^ 2 := by
  have htarget0 : 0 < ρ * δ ^ 2 := by
    have hδsq : 0 < δ ^ 2 := by
      nlinarith
    exact mul_pos hρ0 hδsq
  exact Games.Rao.exists_raoTheorem4_pow_le hε0 hε1 htarget0

/-- For `0 < ε ≤ 1`, `ρ > 0` and `δ > 0` there is `n` with `(1 - ε/2)^(α'εn) ≤ ρδ²`
(`α' = raoTheorem4RealAlpha`). -/
theorem exists_raoTheorem4_real_repetition_count_for_hastad_outer
    {ε ρ δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hρ0 : 0 < ρ) (hδ0 : 0 < δ) :
    ∃ n : ℕ,
      (1 - ε / 2) ^ (raoTheorem4RealAlpha * ε * (n : ℝ)) ≤ ρ * δ ^ 2 := by
  have htarget0 : 0 < ρ * δ ^ 2 := by
    have hδsq : 0 < δ ^ 2 := by
      nlinarith
    exact mul_pos hρ0 hδsq
  exact Games.Rao.exists_raoTheorem4_real_pow_le hε0 hε1 htarget0

/-- For `0 < ε ≤ 1`, `ρ > 0` and `δ > 0` there is `n` with `(1 - ε/2)^(α'εn) ≤ ρδ²`
(`α' = raoTheorem4SharpRealAlpha`). -/
theorem exists_raoTheorem4Sharp_real_repetition_count_for_hastad_outer
    {ε ρ δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hρ0 : 0 < ρ) (hδ0 : 0 < δ) :
    ∃ n : ℕ,
      (1 - ε / 2) ^ (raoTheorem4SharpRealAlpha * ε * (n : ℝ)) ≤ ρ * δ ^ 2 := by
  have htarget0 : 0 < ρ * δ ^ 2 := by
    have hδsq : 0 < δ ^ 2 := by
      nlinarith
    exact mul_pos hρ0 hδsq
  exact Games.Rao.exists_raoTheorem4Sharp_real_pow_le hε0 hε1 htarget0

end

end

end PCP.Hastad
