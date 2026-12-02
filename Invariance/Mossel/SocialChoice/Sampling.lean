import Mathlib.Tactic
import Invariance.Mossel.CorrelatedSpaces.MarkovOptimizer

/-!
# The sampled-vote correlated space

This file proves Lemma 7.1 of Mossel, "Gaussian bounds for noise correlation of functions": if
a uniform binary vote is revealed with probability `ρ` and hidden otherwise, the maximal
correlation between the observed status and the true vote is `√ρ`. The upper bound is proved in
both forms used in the library (`PairMaximalCorrelationAtMost` and the unit-second-moment form
`maxCorrelationAtMost` of Mossel's Definition 1.9); for `ρ > 0` the normalized revealed sign
`sign(status)/√ρ` attains it.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

/-- The underlying binary vote. -/
inductive SampleVote where
  | neg
  | pos
  deriving DecidableEq

instance : Fintype SampleVote where
  elems := {.neg, .pos}
  complete x := by
    cases x <;> simp

namespace SampleVote

/-- The real sign of a binary vote. -/
def sign : SampleVote → ℝ
  | neg => -1
  | pos => 1

theorem sum_eq (f : SampleVote → ℝ) :
    (∑ v : SampleVote, f v) = f neg + f pos := by
  rw [show (Finset.univ : Finset SampleVote) = {neg, pos} by
    ext v
    fin_cases v <;> simp]
  simp

end SampleVote

/-- The observed status: hidden, revealed negative, or revealed positive. -/
inductive SampleStatus where
  | hidden
  | neg
  | pos
  deriving DecidableEq

instance : Fintype SampleStatus where
  elems := {.hidden, .neg, .pos}
  complete x := by
    cases x <;> simp

namespace SampleStatus

/-- The real value revealed by the sample, with hidden status sent to `0`. -/
def sign : SampleStatus → ℝ
  | hidden => 0
  | neg => -1
  | pos => 1

theorem sum_eq (f : SampleStatus → ℝ) :
    (∑ s : SampleStatus, f s) = f hidden + f neg + f pos := by
  rw [show (Finset.univ : Finset SampleStatus) = {hidden, neg, pos} by
    ext s
    fin_cases s <;> simp]
  simp [add_assoc]

end SampleStatus

namespace FiniteProbabilityMass

/--
Joint law of `(observed status, true vote)`: the vote is uniform, and it is revealed with
probability `ρ` and hidden with probability `1 - ρ`.
-/
def sampleVoteJoint (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    FiniteProbabilityMass (SampleStatus × SampleVote) where
  weight sv :=
    match sv with
    | (SampleStatus.hidden, _) => (1 - ρ) / 2
    | (SampleStatus.neg, SampleVote.neg) => ρ / 2
    | (SampleStatus.neg, SampleVote.pos) => 0
    | (SampleStatus.pos, SampleVote.neg) => 0
    | (SampleStatus.pos, SampleVote.pos) => ρ / 2
  nonneg sv := by
    rcases sv with ⟨s, v⟩
    fin_cases s <;> fin_cases v <;> simp <;> nlinarith
  total := by
    rw [Fintype.sum_prod_type]
    rw [SampleStatus.sum_eq]
    rw [SampleVote.sum_eq, SampleVote.sum_eq, SampleVote.sum_eq]
    simp
    ring

theorem sampleVoteJoint_marginalLeft_weight
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (s : SampleStatus) :
    (marginalLeft (sampleVoteJoint ρ hρ0 hρ1)).weight s =
      match s with
      | SampleStatus.hidden => 1 - ρ
      | SampleStatus.neg => ρ / 2
      | SampleStatus.pos => ρ / 2 := by
  fin_cases s <;>
    simp [marginalLeft, sampleVoteJoint, SampleVote.sum_eq]

theorem sampleVoteJoint_marginalRight_weight
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (v : SampleVote) :
    (marginalRight (sampleVoteJoint ρ hρ0 hρ1)).weight v = 1 / 2 := by
  fin_cases v <;>
    simp [marginalRight, sampleVoteJoint, SampleStatus.sum_eq] <;>
    ring_nf

theorem sampleVoteJoint_leftAvg_eq
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (A : SampleStatus → ℝ) :
    (sampleVoteJoint ρ hρ0 hρ1).leftAvg A =
      (1 - ρ) * A SampleStatus.hidden +
        (ρ / 2) * A SampleStatus.neg +
          (ρ / 2) * A SampleStatus.pos := by
  unfold Probability.FiniteProbabilityMass.leftAvg
    Probability.FiniteProbabilityMass.avg
  rw [Fintype.sum_prod_type]
  rw [SampleStatus.sum_eq]
  rw [SampleVote.sum_eq, SampleVote.sum_eq, SampleVote.sum_eq]
  simp [sampleVoteJoint]
  ring_nf

theorem sampleVoteJoint_rightAvg_eq
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (B : SampleVote → ℝ) :
    (sampleVoteJoint ρ hρ0 hρ1).rightAvg B =
      (B SampleVote.neg + B SampleVote.pos) / 2 := by
  unfold Probability.FiniteProbabilityMass.rightAvg
    Probability.FiniteProbabilityMass.avg
  rw [Fintype.sum_prod_type]
  rw [SampleStatus.sum_eq]
  rw [SampleVote.sum_eq, SampleVote.sum_eq, SampleVote.sum_eq]
  simp [sampleVoteJoint]
  ring_nf

theorem sampleVoteJoint_rightSecondMoment_eq
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (B : SampleVote → ℝ) :
    (sampleVoteJoint ρ hρ0 hρ1).rightSecondMoment B =
      (B SampleVote.neg ^ (2 : ℕ) + B SampleVote.pos ^ (2 : ℕ)) / 2 := by
  unfold Probability.FiniteProbabilityMass.rightSecondMoment
    Probability.FiniteProbabilityMass.secondMoment
    Probability.FiniteProbabilityMass.avg
  rw [Fintype.sum_prod_type]
  rw [SampleStatus.sum_eq]
  rw [SampleVote.sum_eq, SampleVote.sum_eq, SampleVote.sum_eq]
  simp [sampleVoteJoint]
  ring_nf

theorem sampleVoteJoint_pairProductAvg_eq
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (A : SampleStatus → ℝ) (B : SampleVote → ℝ) :
    (sampleVoteJoint ρ hρ0 hρ1).pairProductAvg A B =
      ((1 - ρ) / 2) * (A SampleStatus.hidden * B SampleVote.neg) +
        ((1 - ρ) / 2) * (A SampleStatus.hidden * B SampleVote.pos) +
          (ρ / 2) * (A SampleStatus.neg * B SampleVote.neg) +
            (ρ / 2) * (A SampleStatus.pos * B SampleVote.pos) := by
  unfold Probability.FiniteProbabilityMass.pairProductAvg
    Probability.FiniteProbabilityMass.avg
  rw [Fintype.sum_prod_type]
  rw [SampleStatus.sum_eq]
  rw [SampleVote.sum_eq, SampleVote.sum_eq, SampleVote.sum_eq]
  simp [sampleVoteJoint]

theorem sampleVoteJoint_voteSign_rightAvg
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (sampleVoteJoint ρ hρ0 hρ1).rightAvg SampleVote.sign = 0 := by
  simp [sampleVoteJoint_rightAvg_eq, SampleVote.sign]

theorem sampleVoteJoint_voteSign_rightSecondMoment
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (sampleVoteJoint ρ hρ0 hρ1).rightSecondMoment SampleVote.sign = 1 := by
  simp [sampleVoteJoint_rightSecondMoment_eq, SampleVote.sign]

theorem sampleVoteJoint_sampleSign_leftSecondMoment
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (sampleVoteJoint ρ hρ0 hρ1).leftSecondMoment SampleStatus.sign = ρ := by
  unfold Probability.FiniteProbabilityMass.leftSecondMoment
    Probability.FiniteProbabilityMass.secondMoment
    Probability.FiniteProbabilityMass.avg
  rw [Fintype.sum_prod_type]
  rw [SampleStatus.sum_eq]
  rw [SampleVote.sum_eq, SampleVote.sum_eq, SampleVote.sum_eq]
  simp [sampleVoteJoint, SampleStatus.sign]

theorem sampleVoteJoint_pairProductAvg_sampleSign_voteSign
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (sampleVoteJoint ρ hρ0 hρ1).pairProductAvg
        SampleStatus.sign SampleVote.sign = ρ := by
  simp [sampleVoteJoint_pairProductAvg_eq, SampleStatus.sign, SampleVote.sign]

theorem sampleVoteJoint_marginalLeft_weight_ne
    {ρ : ℝ} (hρpos : 0 < ρ) (hρlt : ρ < 1) :
    ∀ s : SampleStatus,
      (marginalLeft
        (sampleVoteJoint ρ (le_of_lt hρpos) (le_of_lt hρlt))).weight s ≠ 0 := by
  intro s
  have hhidden : 1 - ρ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hρlt)
  have hhalf : ρ / 2 ≠ 0 := by positivity
  fin_cases s
  · simpa [sampleVoteJoint_marginalLeft_weight] using hhidden
  · simpa [sampleVoteJoint_marginalLeft_weight] using hhalf
  · simpa [sampleVoteJoint_marginalLeft_weight] using hhalf

theorem sampleVoteJoint_markovRightToLeft_voteSign
    {ρ : ℝ} (hρpos : 0 < ρ) (hρlt : ρ < 1)
    (s : SampleStatus) :
    markovRightToLeft
        (sampleVoteJoint ρ (le_of_lt hρpos) (le_of_lt hρlt))
        SampleVote.sign s =
      SampleStatus.sign s := by
  let P := sampleVoteJoint ρ (le_of_lt hρpos) (le_of_lt hρlt)
  fin_cases s
  · unfold markovRightToLeft
    rw [sampleVoteJoint_marginalLeft_weight]
    rw [SampleVote.sum_eq]
    simp [sampleVoteJoint, SampleStatus.sign, SampleVote.sign]
  · unfold markovRightToLeft
    rw [sampleVoteJoint_marginalLeft_weight]
    rw [SampleVote.sum_eq]
    simp [sampleVoteJoint, SampleStatus.sign, SampleVote.sign]
    field_simp [hρpos.ne']
  · unfold markovRightToLeft
    rw [sampleVoteJoint_marginalLeft_weight]
    rw [SampleVote.sum_eq]
    simp [sampleVoteJoint, SampleStatus.sign, SampleVote.sign]
    exact hρpos.ne'

theorem sampleVoteJoint_markovSecondMoment_voteSign
    {ρ : ℝ} (hρpos : 0 < ρ) (hρlt : ρ < 1) :
    (marginalLeft
        (sampleVoteJoint ρ (le_of_lt hρpos) (le_of_lt hρlt))).secondMoment
        (markovRightToLeft
          (sampleVoteJoint ρ (le_of_lt hρpos) (le_of_lt hρlt))
          SampleVote.sign)
      = ρ := by
  let P := sampleVoteJoint ρ (le_of_lt hρpos) (le_of_lt hρlt)
  have hmarkov :
      markovRightToLeft P SampleVote.sign = SampleStatus.sign := by
    funext s
    exact sampleVoteJoint_markovRightToLeft_voteSign hρpos hρlt s
  rw [hmarkov]
  rw [← leftSecondMoment_eq_marginalLeft_secondMoment P SampleStatus.sign]
  exact sampleVoteJoint_sampleSign_leftSecondMoment
    (le_of_lt hρpos) (le_of_lt hρlt)

theorem sampleVoteJoint_pairProductAvg_voteSign_eq_leftAvg_mul_sampleSign
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (A : SampleStatus → ℝ) :
    (sampleVoteJoint ρ hρ0 hρ1).pairProductAvg A SampleVote.sign =
      (marginalLeft (sampleVoteJoint ρ hρ0 hρ1)).avg
        (fun s : SampleStatus => A s * SampleStatus.sign s) := by
  let P := sampleVoteJoint ρ hρ0 hρ1
  have hright :
      (marginalLeft P).avg
          (fun s : SampleStatus => A s * SampleStatus.sign s)
        =
      P.leftAvg (fun s : SampleStatus => A s * SampleStatus.sign s) := by
    change (marginalLeft P).avg
        (fun s : SampleStatus => A s * SampleStatus.sign s) =
      P.avg
        (fun p : SampleStatus × SampleVote => A p.1 * SampleStatus.sign p.1)
    exact marginalLeft_avg P
      (fun s : SampleStatus => A s * SampleStatus.sign s)
  rw [hright]
  rw [sampleVoteJoint_pairProductAvg_eq hρ0 hρ1 A SampleVote.sign]
  rw [sampleVoteJoint_leftAvg_eq hρ0 hρ1
    (fun s : SampleStatus => A s * SampleStatus.sign s)]
  simp [SampleStatus.sign, SampleVote.sign]

theorem sampleVoteJoint_abs_pairProductAvg_voteSign_le
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (A : SampleStatus → ℝ) :
    |(sampleVoteJoint ρ hρ0 hρ1).pairProductAvg A SampleVote.sign|
      ≤ Real.sqrt ((sampleVoteJoint ρ hρ0 hρ1).leftSecondMoment A) *
          Real.sqrt ρ := by
  let P := sampleVoteJoint ρ hρ0 hρ1
  have hcs :=
    (marginalLeft P).abs_avg_mul_le_sqrt_secondMoment_mul_sqrt_secondMoment
      A SampleStatus.sign
  have hpair :
      P.pairProductAvg A SampleVote.sign =
        (marginalLeft P).avg
          (fun s : SampleStatus => A s * SampleStatus.sign s) :=
    sampleVoteJoint_pairProductAvg_voteSign_eq_leftAvg_mul_sampleSign hρ0 hρ1 A
  have hleft :
      (marginalLeft P).secondMoment A = P.leftSecondMoment A := by
    exact (leftSecondMoment_eq_marginalLeft_secondMoment P A).symm
  have hstatus :
      (marginalLeft P).secondMoment SampleStatus.sign = ρ := by
    rw [← leftSecondMoment_eq_marginalLeft_secondMoment P SampleStatus.sign]
    exact sampleVoteJoint_sampleSign_leftSecondMoment hρ0 hρ1
  rw [hpair]
  simpa [hleft, hstatus] using hcs

theorem sampleVoteJoint_centered_vote_function_eq_mul_sign
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {B : SampleVote → ℝ}
    (hB : (sampleVoteJoint ρ hρ0 hρ1).rightAvg B = 0)
    (v : SampleVote) :
    B v = B SampleVote.pos * SampleVote.sign v := by
  have hsum : B SampleVote.neg + B SampleVote.pos = 0 := by
    have h := hB
    rw [sampleVoteJoint_rightAvg_eq hρ0 hρ1 B] at h
    nlinarith
  fin_cases v
  · simp [SampleVote.sign]
    linarith
  · simp [SampleVote.sign]

theorem sampleVoteJoint_rightSecondMoment_eq_pos_sq_of_centered
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {B : SampleVote → ℝ}
    (hB : (sampleVoteJoint ρ hρ0 hρ1).rightAvg B = 0) :
    (sampleVoteJoint ρ hρ0 hρ1).rightSecondMoment B =
      B SampleVote.pos ^ (2 : ℕ) := by
  have hneg :=
    sampleVoteJoint_centered_vote_function_eq_mul_sign
      hρ0 hρ1 hB SampleVote.neg
  rw [sampleVoteJoint_rightSecondMoment_eq hρ0 hρ1 B]
  simp [SampleVote.sign] at hneg
  rw [hneg]
  ring

/--
Upper bound of Mossel's Lemma 7.1: the observed status and the true vote have maximal correlation
at most `√ρ`.
-/
theorem sampleVoteJoint_pairMaximalCorrelationAtMost_sqrt
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (sampleVoteJoint ρ hρ0 hρ1).PairMaximalCorrelationAtMost
      (Real.sqrt ρ) := by
  intro A B _hA hB
  let P := sampleVoteJoint ρ hρ0 hρ1
  let c : ℝ := B SampleVote.pos
  have hB_point :
      ∀ v : SampleVote, B v = c * SampleVote.sign v := by
    intro v
    exact sampleVoteJoint_centered_vote_function_eq_mul_sign
      hρ0 hρ1 hB v
  have hpair :
      P.pairProductAvg A B = c * P.pairProductAvg A SampleVote.sign := by
    have hBneg : B SampleVote.neg = -c := by
      simpa [SampleVote.sign, c] using hB_point SampleVote.neg
    have hBpos : B SampleVote.pos = c := rfl
    rw [sampleVoteJoint_pairProductAvg_eq hρ0 hρ1 A B]
    rw [sampleVoteJoint_pairProductAvg_eq hρ0 hρ1 A SampleVote.sign]
    rw [hBneg, hBpos]
    simp [SampleVote.sign]
    ring_nf
  have hright :
      P.rightSecondMoment B = c ^ (2 : ℕ) := by
    exact sampleVoteJoint_rightSecondMoment_eq_pos_sq_of_centered hρ0 hρ1 hB
  have hright_sqrt :
      Real.sqrt (P.rightSecondMoment B) = |c| := by
    rw [hright, Real.sqrt_sq_eq_abs]
  have hbase :=
    sampleVoteJoint_abs_pairProductAvg_voteSign_le hρ0 hρ1 A
  calc
    |P.pairProductAvg A B|
        = |c| * |P.pairProductAvg A SampleVote.sign| := by
        rw [hpair, abs_mul]
    _ ≤ |c| *
        (Real.sqrt (P.leftSecondMoment A) * Real.sqrt ρ) := by
        exact mul_le_mul_of_nonneg_left hbase (abs_nonneg c)
    _ =
        Real.sqrt ρ *
          (Real.sqrt (P.leftSecondMoment A) *
            Real.sqrt (P.rightSecondMoment B)) := by
        rw [hright_sqrt]
        ring

/--
Upper bound of Mossel's Lemma 7.1 in the unit-second-moment form `maxCorrelationAtMost`: the
observed status and the true vote have maximal correlation at most `√ρ`.
-/
theorem sampleVoteJoint_maxCorrelationAtMost_sqrt
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    maxCorrelationAtMost (sampleVoteJoint ρ hρ0 hρ1) (Real.sqrt ρ) := by
  exact maxCorrelationAtMost_of_pairMaximalCorrelationAtMost
    (Real.sqrt_nonneg ρ)
    (sampleVoteJoint_pairMaximalCorrelationAtMost_sqrt hρ0 hρ1)

/--
For `ρ > 0`, the normalized revealed sign `sign(status)/√ρ` and the vote sign have product
expectation exactly `√ρ`.
-/
theorem sampleVoteJoint_normalizedSampleSign_pairProductAvg_voteSign
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρpos : 0 < ρ) :
    (sampleVoteJoint ρ hρ0 hρ1).pairProductAvg
        (fun s : SampleStatus => SampleStatus.sign s / Real.sqrt ρ)
        SampleVote.sign =
      Real.sqrt ρ := by
  let P := sampleVoteJoint ρ hρ0 hρ1
  have hsqrt_ne : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.mpr hρpos).ne'
  have hbase := sampleVoteJoint_pairProductAvg_sampleSign_voteSign hρ0 hρ1
  unfold Probability.FiniteProbabilityMass.pairProductAvg
    Probability.FiniteProbabilityMass.avg at hbase ⊢
  rw [Fintype.sum_prod_type]
  rw [SampleStatus.sum_eq]
  rw [SampleVote.sum_eq, SampleVote.sum_eq, SampleVote.sum_eq]
  simp [sampleVoteJoint, SampleStatus.sign, SampleVote.sign]
  field_simp [hsqrt_ne]
  ring_nf
  rw [Real.sq_sqrt hρ0]

/-- The normalized sampled sign has zero mean under the sampled-status marginal. -/
theorem sampleVoteJoint_normalizedSampleSign_leftAvg
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (sampleVoteJoint ρ hρ0 hρ1).leftAvg
        (fun s : SampleStatus => SampleStatus.sign s / Real.sqrt ρ) = 0 := by
  rw [sampleVoteJoint_leftAvg_eq hρ0 hρ1]
  simp [SampleStatus.sign]
  ring

/-- The normalized sampled sign has unit second moment when `ρ > 0`. -/
theorem sampleVoteJoint_normalizedSampleSign_leftSecondMoment
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρpos : 0 < ρ) :
    (sampleVoteJoint ρ hρ0 hρ1).leftSecondMoment
        (fun s : SampleStatus => SampleStatus.sign s / Real.sqrt ρ) = 1 := by
  have hsqrt_ne : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.mpr hρpos).ne'
  unfold Probability.FiniteProbabilityMass.leftSecondMoment
    Probability.FiniteProbabilityMass.secondMoment
    Probability.FiniteProbabilityMass.avg
  rw [Fintype.sum_prod_type]
  rw [SampleStatus.sum_eq]
  rw [SampleVote.sum_eq, SampleVote.sum_eq, SampleVote.sum_eq]
  simp [sampleVoteJoint, SampleStatus.sign]
  field_simp [hsqrt_ne]
  ring_nf
  rw [Real.sq_sqrt hρ0]

/--
Lower bound of Mossel's Lemma 7.1: for `ρ > 0` there are centered functions of the status and of
the vote, each with second moment `1`, whose product expectation is `√ρ`.
-/
theorem sampleVoteJoint_sqrt_correlation_witness
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρpos : 0 < ρ) :
    ∃ A : SampleStatus → ℝ, ∃ B : SampleVote → ℝ,
      (sampleVoteJoint ρ hρ0 hρ1).leftAvg A = 0 ∧
        (sampleVoteJoint ρ hρ0 hρ1).leftSecondMoment A = 1 ∧
          (sampleVoteJoint ρ hρ0 hρ1).rightAvg B = 0 ∧
            (sampleVoteJoint ρ hρ0 hρ1).rightSecondMoment B = 1 ∧
              (sampleVoteJoint ρ hρ0 hρ1).pairProductAvg A B =
                Real.sqrt ρ := by
  refine ⟨fun s : SampleStatus => SampleStatus.sign s / Real.sqrt ρ,
    SampleVote.sign, ?_, ?_, ?_, ?_, ?_⟩
  · exact sampleVoteJoint_normalizedSampleSign_leftAvg hρ0 hρ1
  · exact sampleVoteJoint_normalizedSampleSign_leftSecondMoment hρ0 hρ1 hρpos
  · exact sampleVoteJoint_voteSign_rightAvg hρ0 hρ1
  · exact sampleVoteJoint_voteSign_rightSecondMoment hρ0 hρ1
  · exact sampleVoteJoint_normalizedSampleSign_pairProductAvg_voteSign
      hρ0 hρ1 hρpos

/--
Sharpness in Mossel's Lemma 7.1: for `ρ > 0` and `τ < √ρ`, the maximal-correlation bound `τ`
fails.
-/
theorem sampleVoteJoint_not_pairMaximalCorrelationAtMost_lt_sqrt
    {ρ τ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρpos : 0 < ρ)
    (hτ : τ < Real.sqrt ρ) :
    ¬ (sampleVoteJoint ρ hρ0 hρ1).PairMaximalCorrelationAtMost τ := by
  intro hmax
  rcases sampleVoteJoint_sqrt_correlation_witness hρ0 hρ1 hρpos with
    ⟨A, B, hAmean, hA2, hBmean, hB2, hcorr⟩
  have hbound := hmax A B hAmean hBmean
  have hle : Real.sqrt ρ ≤ τ := by
    rw [hcorr, hA2, hB2, Real.sqrt_one] at hbound
    simpa [abs_of_nonneg (Real.sqrt_nonneg ρ)] using hbound
  linarith

/--
Sharpness in Mossel's Lemma 7.1 in the unit-second-moment form: for `ρ > 0` and `τ < √ρ`,
`maxCorrelationAtMost (sampleVoteJoint ρ _ _) τ` fails.
-/
theorem sampleVoteJoint_not_maxCorrelationAtMost_lt_sqrt
    {ρ τ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρpos : 0 < ρ)
    (hτ : τ < Real.sqrt ρ) :
    ¬ maxCorrelationAtMost (sampleVoteJoint ρ hρ0 hρ1) τ := by
  intro hmax
  let P := sampleVoteJoint ρ hρ0 hρ1
  rcases sampleVoteJoint_sqrt_correlation_witness hρ0 hρ1 hρpos with
    ⟨A, B, hAmean, hA2, hBmean, hB2, hcorr⟩
  have hAmean_marg : (marginalLeft P).avg A = 0 := by
    calc
      (marginalLeft P).avg A
          = P.leftAvg A := marginalLeft_avg P A
      _ = 0 := hAmean
  have hBmean_marg : (marginalRight P).avg B = 0 := by
    calc
      (marginalRight P).avg B
          = P.rightAvg B := marginalRight_avg P B
      _ = 0 := hBmean
  have hA2_marg : (marginalLeft P).secondMoment A ≤ 1 := by
    rw [← leftSecondMoment_eq_marginalLeft_secondMoment P A]
    exact le_of_eq hA2
  have hB2_marg : (marginalRight P).secondMoment B ≤ 1 := by
    rw [← rightSecondMoment_eq_marginalRight_secondMoment P B]
    exact le_of_eq hB2
  have hbound := hmax A B hAmean_marg hBmean_marg hA2_marg hB2_marg
  have hle : Real.sqrt ρ ≤ τ := by
    rw [show pairAvg P A B = P.pairProductAvg A B by rfl, hcorr] at hbound
    simpa [abs_of_nonneg (Real.sqrt_nonneg ρ)] using hbound
  linarith

end FiniteProbabilityMass

end

end Invariance.Mossel
