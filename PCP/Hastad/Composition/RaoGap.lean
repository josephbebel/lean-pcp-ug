import PCP.Hastad.InnerGap
import PCP.Hastad.Composition.Outer
import Games.Rao.UniqueGap

/-!
# Håstad MAX-3LIN gaps from Rao parallel repetition

Completeness and soundness together for the folded Håstad MAX-3LIN instance over the `n`-fold
parallel repetition `G^n` of an outer game `G`, using Rao's parallel repetition theorem for the
soundness side.  For a projection game `G`: if `G.value = 1` the instance has value at least
`1 - ρ`, and if `G.value ≤ 1 - ε` it has value at most `1/2 + δ`, once the Rao bound
`(1 - ε/2)^⌊εn/500000⌋` is at most `ρδ²`.  For a unique game the completeness side is
`1 - η ≤ G.value ⟹ value ≥ 1/2 + (1/2 - ρ)(1 - nη)`.  Each gap is also stated for `bitValue`,
the optimum over Boolean (XOR-form) assignments, which equals `value`.
`exists_rao_repetition_count_for_hastad_outer` chooses an `n` meeting the Rao hypothesis.
These results are kept apart from the direct inner PCP theorem of `PCP.Hastad.PCPTheorem`.
-/

namespace PCP.Hastad
open Games

noncomputable section

section

open Games.Rao Probability

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y]
variable [DecidableEq A] [DecidableEq B]

/-- The MAX-3LIN gap after Rao repetition, for a projection game `G`: for `0 < ρ ≤ 1/2`,
`0 ≤ δ`, `0 < ε ≤ 1`, `n` large enough for Rao's theorem and `(1 - ε/2)^⌊εn/500000⌋ ≤ ρδ²`, the
folded MAX-3LIN instance over `G^n` has value at least `1 - ρ` if `G.value = 1`, and at most
`1/2 + δ` if `G.value ≤ 1 - ε`. -/
theorem foldedMax3Lin_parallelRepeat_gap_correct
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    {ε δ : ℝ} {n : ℕ} (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (hδ : 0 ≤ δ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hn : largeEnoughForRao ε n)
    (houter :
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) ≤ (ρ : ℝ) * δ ^ 2) :
    (G.value = 1 →
        1 - (ρ : ℝ) ≤ (foldedMax3Lin (G.parallelRepeat n) ρ hρ).value) ∧
      (G.value ≤ 1 - ε →
        (foldedMax3Lin (G.parallelRepeat n) ρ hρ).value ≤ 1 / 2 + δ) := by
  constructor
  · intro hyes
    have hrep : 1 ≤ (G.parallelRepeat n).value := by
      have hpow := ProjectionGame.value_pow_le_parallelRepeat_value (G := G) n
      simpa [hyes] using hpow
    have hcoef : 0 ≤ 1 / 2 - (ρ : ℝ) := by
      linarith
    have hmono :
        1 - (ρ : ℝ) ≤
          1 / 2 + (1 / 2 - (ρ : ℝ)) * (G.parallelRepeat n).value := by
      nlinarith
    exact hmono.trans (foldedMax3Lin_value_ge_completeness (G.parallelRepeat n) ρ hρ)
  · intro hno
    exact foldedMax3Lin_parallelRepeat_value_le_half_add_of_rao
      G ρ hρ hρpos hρhalf hδ hε0 hε1 hno hn houter

/-- `foldedMax3Lin_parallelRepeat_gap_correct` for `bitValue`, the optimum over Boolean
(XOR-form) assignments. -/
theorem foldedMax3Lin_parallelRepeat_bitGap_correct
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    {ε δ : ℝ} {n : ℕ} (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (hδ : 0 ≤ δ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hn : largeEnoughForRao ε n)
    (houter :
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) ≤ (ρ : ℝ) * δ ^ 2) :
    (G.value = 1 →
        1 - (ρ : ℝ) ≤ (foldedMax3Lin (G.parallelRepeat n) ρ hρ).bitValue) ∧
      (G.value ≤ 1 - ε →
        (foldedMax3Lin (G.parallelRepeat n) ρ hρ).bitValue ≤ 1 / 2 + δ) := by
  rw [WeightedMax3Lin.bitValue_eq_value]
  exact foldedMax3Lin_parallelRepeat_gap_correct
    G ρ hρ hρpos hρhalf hδ hε0 hε1 hn houter

/-- The MAX-3LIN gap after Rao repetition with one parameter `ε` on both sides, for `bitValue`:
if `ρ ≤ ε` and the Rao bound for outer soundness `1 - εOuter` is at most `ρε²`, the folded
MAX-3LIN instance over `G^n` has value at least `1 - ε` if `G.value = 1`, and at most `1/2 + ε`
if `G.value ≤ 1 - εOuter`. -/
theorem foldedMax3Lin_parallelRepeat_epsilon_bitGap_correct
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    {ε εOuter : ℝ} {n : ℕ} (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (hε0 : 0 ≤ ε) (hρleε : (ρ : ℝ) ≤ ε)
    (hεOuter0 : 0 < εOuter) (hεOuter1 : εOuter ≤ 1)
    (hn : largeEnoughForRao εOuter n)
    (houter :
      (1 - εOuter / 2) ^ Nat.floor ((εOuter * (n : ℝ)) / 500000) ≤
        (ρ : ℝ) * ε ^ 2) :
    (G.value = 1 →
        1 - ε ≤ (foldedMax3Lin (G.parallelRepeat n) ρ hρ).bitValue) ∧
      (G.value ≤ 1 - εOuter →
        (foldedMax3Lin (G.parallelRepeat n) ρ hρ).bitValue ≤ 1 / 2 + ε) := by
  have hgap := foldedMax3Lin_parallelRepeat_bitGap_correct
    G ρ hρ hρpos hρhalf hε0 hεOuter0 hεOuter1 hn houter
  constructor
  · intro hyes
    have hbase : 1 - (ρ : ℝ) ≤ (foldedMax3Lin (G.parallelRepeat n) ρ hρ).bitValue :=
      hgap.1 hyes
    linarith
  · exact hgap.2

variable {S : Type*}
variable [Fintype S] [DecidableEq S]

/-- The MAX-3LIN gap after Rao repetition, for a unique game `G`: under the hypotheses of
`foldedMax3Lin_parallelRepeat_gap_correct`, the folded MAX-3LIN instance over the repeated game
`G^n` has value at least `1/2 + (1/2 - ρ)(1 - nη)` if `1 - η ≤ G.value`, and at most `1/2 + δ` if
`G.value ≤ 1 - ε`. -/
theorem unique_foldedMax3Lin_parallelRepeat_gap_correct
    (G : UniqueGame X Y S) [Nonempty S]
    {η ε δ : ℝ} {n : ℕ} (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (hδ : 0 ≤ δ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hn : largeEnoughForRao ε n)
    (houter :
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) ≤ (ρ : ℝ) * δ ^ 2) :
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
    have hno' : G.toProjectionGame.value ≤ 1 - ε := by
      simpa [UniqueGame.value] using hno
    have hsound :=
      foldedMax3Lin_parallelRepeat_value_le_half_add_of_rao
        G.toProjectionGame ρ hρ hρpos hρhalf hδ hε0 hε1 hno' hn houter
    simpa [UniqueGame.parallelRepeat_toProjectionGame] using hsound

/-- `unique_foldedMax3Lin_parallelRepeat_gap_correct` for `bitValue`, the optimum over Boolean
(XOR-form) assignments. -/
theorem unique_foldedMax3Lin_parallelRepeat_bitGap_correct
    (G : UniqueGame X Y S) [Nonempty S]
    {η ε δ : ℝ} {n : ℕ} (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (hδ : 0 ≤ δ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hn : largeEnoughForRao ε n)
    (houter :
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) ≤ (ρ : ℝ) * δ ^ 2) :
    (1 - η ≤ G.value →
        1 / 2 + (1 / 2 - (ρ : ℝ)) * (1 - (n : ℝ) * η) ≤
          (foldedMax3Lin (G.parallelRepeat n).toProjectionGame ρ hρ).bitValue) ∧
      (G.value ≤ 1 - ε →
        (foldedMax3Lin (G.parallelRepeat n).toProjectionGame ρ hρ).bitValue ≤ 1 / 2 + δ) := by
  rw [WeightedMax3Lin.bitValue_eq_value]
  exact unique_foldedMax3Lin_parallelRepeat_gap_correct
    G ρ hρ hρpos hρhalf hδ hε0 hε1 hn houter

/-- For `0 < ε ≤ 1`, `ρ > 0` and `δ > 0` there is a repetition count `n`, large enough for Rao's
theorem, with `(1 - ε/2)^⌊εn/500000⌋ ≤ ρδ²`: the outer-soundness hypothesis of
`unique_foldedMax3Lin_parallelRepeat_bitGap_correct`.  When `ρδ² < 1` this is
`Games.UniqueGame.exists_repetition_count_soundness`; otherwise any `n` large enough for Rao's
theorem works. -/
theorem exists_rao_repetition_count_for_hastad_outer
    {ε ρ δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hρ0 : 0 < ρ) (hδ0 : 0 < δ) :
    ∃ n : ℕ,
      largeEnoughForRao ε n ∧
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) ≤ ρ * δ ^ 2 := by
  by_cases htarget_lt : ρ * δ ^ 2 < 1
  · have htarget0 : 0 < ρ * δ ^ 2 := by
      have hδsq : 0 < δ ^ 2 := by nlinarith
      exact mul_pos hρ0 hδsq
    exact Games.UniqueGame.exists_repetition_count_soundness
      hε0 hε1 htarget0 htarget_lt
  · have htarget_ge : 1 ≤ ρ * δ ^ 2 := le_of_not_gt htarget_lt
    let C : ℝ :=
      (1000000 : ℝ) * ε⁻¹ ^ 2 * log2 ((1000000 : ℝ) * ε⁻¹ ^ 2)
    rcases exists_nat_ge C with ⟨n, hn⟩
    refine ⟨n, ?_, ?_⟩
    · simpa [largeEnoughForRao, C, mul_assoc] using hn
    · have hbase_nonneg : 0 ≤ 1 - ε / 2 := by nlinarith
      have hbase_le_one : 1 - ε / 2 ≤ 1 := by nlinarith
      have hpow_le_one :
          (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) ≤ (1 : ℝ) := by
        exact pow_le_one₀ hbase_nonneg hbase_le_one
      exact hpow_le_one.trans htarget_ge

end

end

end PCP.Hastad
