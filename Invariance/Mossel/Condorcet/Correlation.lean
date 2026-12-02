import Invariance.Mossel.Condorcet.RankCount
import Invariance.Mossel.CorrelatedSpaces.MarkovOptimizer

/-!
# Reduced Condorcet maximal-correlation computation

This file proves the finite rank-count form of Lemma 7.3 of Mossel, "Gaussian bounds for noise
correlation of functions": for the reduced law where `s` is the number of known pairwise
comparisons won by candidate `1`, the maximal correlation between `s` and the next comparison is
at most

`sqrt ((r - 1) / (3 * (r + 1)))`,

and for `r > 1` this value is attained.
-/

namespace Invariance.Mossel

open scoped BigOperators


noncomputable section

namespace Condorcet

/-- The squared Condorcet correlation `(r - 1) / (3 (r + 1))` of Mossel's Lemma 7.3. -/
def rhoMaxVoteSq (r : ℕ) : ℝ :=
  ((r : ℝ) - 1) / (3 * ((r : ℝ) + 1))

/-- The Condorcet correlation `√((r - 1) / (3 (r + 1)))` of Mossel's Lemma 7.3. -/
def rhoMaxVote (r : ℕ) : ℝ :=
  Real.sqrt (rhoMaxVoteSq r)

namespace FiniteProbabilityMass

open Mossel.FiniteProbabilityMass

theorem sum_rankCountWinProb {r : ℕ} (hr : 0 < r) :
    (∑ s : Fin r, rankCountWinProb r s) = (r : ℝ) / 2 := by
  have hrp_ne : (r : ℝ) + 1 ≠ 0 := by positivity
  unfold rankCountWinProb
  calc
    (∑ s : Fin r, ((s.val : ℝ) + 1) / ((r : ℝ) + 1))
        =
      ∑ x ∈ Finset.range r, ((x : ℝ) + 1) / ((r : ℝ) + 1) := by
      simpa using
        (Fin.sum_univ_eq_sum_range
          (fun x : ℕ => ((x : ℝ) + 1) / ((r : ℝ) + 1)) r)
    _ =
      (∑ x ∈ Finset.range r, ((x : ℝ) + 1)) / ((r : ℝ) + 1) := by
      rw [Finset.sum_div]
    _ =
      ((∑ x ∈ Finset.range r, (x : ℝ)) + (r : ℝ)) /
        ((r : ℝ) + 1) := by
      rw [Finset.sum_add_distrib]
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = (r : ℝ) / 2 := by
      rw [sum_range_id_real]
      field_simp [hrp_ne]
      ring

theorem sum_rankCountLoseProb {r : ℕ} (hr : 0 < r) :
    (∑ s : Fin r, rankCountLoseProb r s) = (r : ℝ) / 2 := by
  have htotal :
      (∑ s : Fin r, (rankCountWinProb r s + rankCountLoseProb r s))
        = (r : ℝ) := by
    calc
      (∑ s : Fin r, (rankCountWinProb r s + rankCountLoseProb r s))
          = ∑ _s : Fin r, (1 : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro s _hs
          rw [rankCountWinProb_add_loseProb hr s]
      _ = (r : ℝ) := by
          simp
  have hsplit :
      (∑ s : Fin r, (rankCountWinProb r s + rankCountLoseProb r s))
        =
      (∑ s : Fin r, rankCountWinProb r s) +
        ∑ s : Fin r, rankCountLoseProb r s := by
    rw [Finset.sum_add_distrib]
  have hwin := sum_rankCountWinProb (r := r) hr
  linarith

theorem condorcetRankCountJoint_marginalRight_weight_loses
    {r : ℕ} (hr : 0 < r) :
    (marginalRight (condorcetRankCountJoint r hr)).weight Comparison.loses =
      1 / 2 := by
  have hr_ne : (r : ℝ) ≠ 0 := by positivity
  unfold marginalRight condorcetRankCountJoint
  calc
    (∑ s : Fin r, (1 / (r : ℝ)) * rankCountLoseProb r s)
        = (1 / (r : ℝ)) * ∑ s : Fin r, rankCountLoseProb r s := by
        rw [Finset.mul_sum]
    _ = 1 / 2 := by
        rw [sum_rankCountLoseProb hr]
        field_simp [hr_ne]

theorem condorcetRankCountJoint_marginalRight_weight_wins
    {r : ℕ} (hr : 0 < r) :
    (marginalRight (condorcetRankCountJoint r hr)).weight Comparison.wins =
      1 / 2 := by
  have hr_ne : (r : ℝ) ≠ 0 := by positivity
  unfold marginalRight condorcetRankCountJoint
  calc
    (∑ s : Fin r, (1 / (r : ℝ)) * rankCountWinProb r s)
        = (1 / (r : ℝ)) * ∑ s : Fin r, rankCountWinProb r s := by
        rw [Finset.mul_sum]
    _ = 1 / 2 := by
        rw [sum_rankCountWinProb hr]
        field_simp [hr_ne]

theorem condorcetRankCountJoint_rightAvg_eq
    {r : ℕ} (hr : 0 < r) (B : Comparison → ℝ) :
    (condorcetRankCountJoint r hr).rightAvg B =
      (B Comparison.loses + B Comparison.wins) / 2 := by
  let P := condorcetRankCountJoint r hr
  calc
    P.rightAvg B
        = (marginalRight P).avg B := by
        exact (marginalRight_avg P B).symm
    _ = (B Comparison.loses + B Comparison.wins) / 2 := by
        unfold Probability.FiniteProbabilityMass.avg
        rw [Comparison.sum_eq]
        rw [condorcetRankCountJoint_marginalRight_weight_loses hr]
        rw [condorcetRankCountJoint_marginalRight_weight_wins hr]
        ring

theorem condorcetRankCountJoint_rightSecondMoment_eq
    {r : ℕ} (hr : 0 < r) (B : Comparison → ℝ) :
    (condorcetRankCountJoint r hr).rightSecondMoment B =
      (B Comparison.loses ^ (2 : ℕ) + B Comparison.wins ^ (2 : ℕ)) / 2 := by
  let P := condorcetRankCountJoint r hr
  calc
    P.rightSecondMoment B
        = (marginalRight P).secondMoment B := by
        exact rightSecondMoment_eq_marginalRight_secondMoment P B
    _ = (B Comparison.loses ^ (2 : ℕ) + B Comparison.wins ^ (2 : ℕ)) / 2 := by
        unfold Probability.FiniteProbabilityMass.secondMoment
          Probability.FiniteProbabilityMass.avg
        rw [Comparison.sum_eq]
        rw [condorcetRankCountJoint_marginalRight_weight_loses hr]
        rw [condorcetRankCountJoint_marginalRight_weight_wins hr]
        ring

theorem condorcetRankCountJoint_centered_comparison_eq_mul_sign
    {r : ℕ} (hr : 0 < r) {B : Comparison → ℝ}
    (hB : (condorcetRankCountJoint r hr).rightAvg B = 0)
    (c : Comparison) :
    B c = B Comparison.wins * Comparison.sign c := by
  have hsum : B Comparison.loses + B Comparison.wins = 0 := by
    have h := hB
    rw [condorcetRankCountJoint_rightAvg_eq hr B] at h
    nlinarith
  cases c
  · simp [Comparison.sign]
    linarith
  · simp [Comparison.sign]

theorem condorcetRankCountJoint_rightSecondMoment_eq_wins_sq_of_centered
    {r : ℕ} (hr : 0 < r) {B : Comparison → ℝ}
    (hB : (condorcetRankCountJoint r hr).rightAvg B = 0) :
    (condorcetRankCountJoint r hr).rightSecondMoment B =
      B Comparison.wins ^ (2 : ℕ) := by
  have hloses :=
    condorcetRankCountJoint_centered_comparison_eq_mul_sign
      hr hB Comparison.loses
  rw [condorcetRankCountJoint_rightSecondMoment_eq hr B]
  simp [Comparison.sign] at hloses
  rw [hloses]
  ring

theorem condorcetRankCountJoint_pairProductAvg_sign_eq_leftAvg_mul_markov
    {r : ℕ} (hr : 0 < r) (A : Fin r → ℝ) :
    (condorcetRankCountJoint r hr).pairProductAvg A Comparison.sign =
      (marginalLeft (condorcetRankCountJoint r hr)).avg
        (fun s : Fin r =>
          A s * markovRightToLeft (condorcetRankCountJoint r hr)
            Comparison.sign s) := by
  let P := condorcetRankCountJoint r hr
  exact (marginalLeft_avg_mul_markovRightToLeft
    P (condorcetRankCountJoint_marginalLeft_weight_ne hr)
    A Comparison.sign).symm

theorem condorcetRankCountJoint_abs_pairProductAvg_sign_le
    {r : ℕ} (hr : 0 < r) (A : Fin r → ℝ) :
    |(condorcetRankCountJoint r hr).pairProductAvg A Comparison.sign|
      ≤ Real.sqrt ((condorcetRankCountJoint r hr).leftSecondMoment A) *
          rhoMaxVote r := by
  let P := condorcetRankCountJoint r hr
  have hpair :=
    condorcetRankCountJoint_pairProductAvg_sign_eq_leftAvg_mul_markov
      hr A
  have hcs :=
    (marginalLeft P).abs_avg_mul_le_sqrt_secondMoment_mul_sqrt_secondMoment
      A (markovRightToLeft P Comparison.sign)
  have hleft :
      (marginalLeft P).secondMoment A = P.leftSecondMoment A := by
    exact (leftSecondMoment_eq_marginalLeft_secondMoment P A).symm
  have hmarkov :
      (marginalLeft P).secondMoment (markovRightToLeft P Comparison.sign)
        = rhoMaxVoteSq r := by
    rw [condorcetRankCountJoint_markovSecondMoment_sign hr]
    rfl
  rw [hpair]
  simpa [hleft, hmarkov, rhoMaxVote] using hcs

/--
Reduced form of Mossel's Lemma 7.3: the rank-count law has maximal correlation at most
`rhoMaxVote r`.
-/
theorem condorcetRankCountJoint_pairMaximalCorrelationAtMost
    {r : ℕ} (hr : 0 < r) :
    (condorcetRankCountJoint r hr).PairMaximalCorrelationAtMost
      (rhoMaxVote r) := by
  intro A B _hA hB
  let P := condorcetRankCountJoint r hr
  let c : ℝ := B Comparison.wins
  have hB_point : ∀ v : Comparison, B v = c * Comparison.sign v := by
    intro v
    exact condorcetRankCountJoint_centered_comparison_eq_mul_sign
      hr hB v
  have hpair :
      P.pairProductAvg A B = c * P.pairProductAvg A Comparison.sign := by
    unfold Probability.FiniteProbabilityMass.pairProductAvg
      Probability.FiniteProbabilityMass.avg
    calc
      (∑ p : Fin r × Comparison,
          P.weight p * (A p.1 * B p.2))
          =
        ∑ p : Fin r × Comparison,
          c * (P.weight p * (A p.1 * Comparison.sign p.2)) := by
        refine Finset.sum_congr rfl ?_
        intro p _hp
        rw [hB_point p.2]
        ring
      _ =
        c * ∑ p : Fin r × Comparison,
          P.weight p * (A p.1 * Comparison.sign p.2) := by
        rw [Finset.mul_sum]
  have hright :
      P.rightSecondMoment B = c ^ (2 : ℕ) := by
    exact condorcetRankCountJoint_rightSecondMoment_eq_wins_sq_of_centered hr hB
  have hright_sqrt :
      Real.sqrt (P.rightSecondMoment B) = |c| := by
    rw [hright, Real.sqrt_sq_eq_abs]
  have hbase :=
    condorcetRankCountJoint_abs_pairProductAvg_sign_le hr A
  calc
    |P.pairProductAvg A B|
        = |c| * |P.pairProductAvg A Comparison.sign| := by
        rw [hpair, abs_mul]
    _ ≤ |c| *
        (Real.sqrt (P.leftSecondMoment A) * rhoMaxVote r) := by
        exact mul_le_mul_of_nonneg_left hbase (abs_nonneg c)
    _ =
        rhoMaxVote r *
          (Real.sqrt (P.leftSecondMoment A) *
            Real.sqrt (P.rightSecondMoment B)) := by
        rw [hright_sqrt]
        ring

/-- The Condorcet correlation `rhoMaxVote r` is at most `1 / √3`. -/
theorem rhoMaxVote_le_inv_sqrt_three {r : ℕ} (hr : 0 < r) :
    rhoMaxVote r ≤ 1 / Real.sqrt 3 := by
  simpa [rhoMaxVote, rhoMaxVoteSq] using
    sqrt_conditionalExpectationSquareAverage_le_inv_sqrt_three (r := r) hr

/--
Upper bound in Mossel's Lemma 7.3: the reduced Condorcet rank-count space has maximal
correlation at most `1 / sqrt 3`.
-/
theorem condorcetRankCountJoint_pairMaximalCorrelationAtMost_inv_sqrt_three
    {r : ℕ} (hr : 0 < r) :
    (condorcetRankCountJoint r hr).PairMaximalCorrelationAtMost
      (1 / Real.sqrt 3) := by
  intro A B hA hB
  have hbase :=
    condorcetRankCountJoint_pairMaximalCorrelationAtMost
      (r := r) hr A B hA hB
  have hle := rhoMaxVote_le_inv_sqrt_three (r := r) hr
  have hprod_nonneg :
      0 ≤ Real.sqrt ((condorcetRankCountJoint r hr).leftSecondMoment A) *
        Real.sqrt ((condorcetRankCountJoint r hr).rightSecondMoment B) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact hbase.trans (mul_le_mul_of_nonneg_right hle hprod_nonneg)

/--
The bound `1 / sqrt 3` of Mossel's Lemma 7.3 for the reduced Condorcet rank-count law, stated
with `maxCorrelationAtMost`.
-/
theorem condorcetRankCountJoint_maxCorrelationAtMost_inv_sqrt_three
    {r : ℕ} (hr : 0 < r) :
    maxCorrelationAtMost (condorcetRankCountJoint r hr) (1 / Real.sqrt 3) := by
  exact maxCorrelationAtMost_of_pairMaximalCorrelationAtMost
    (by positivity)
    (condorcetRankCountJoint_pairMaximalCorrelationAtMost_inv_sqrt_three hr)

theorem rhoMaxVoteSq_pos {r : ℕ} (hr : 1 < r) :
    0 < rhoMaxVoteSq r := by
  unfold rhoMaxVoteSq
  have hr_real : (1 : ℝ) < r := by exact_mod_cast hr
  have hnum : 0 < (r : ℝ) - 1 := sub_pos.mpr hr_real
  have hden : 0 < 3 * ((r : ℝ) + 1) := by positivity
  exact div_pos hnum hden

theorem rhoMaxVote_pos {r : ℕ} (hr : 1 < r) :
    0 < rhoMaxVote r := by
  exact Real.sqrt_pos.mpr (rhoMaxVoteSq_pos hr)

/-- Squaring `rhoMaxVote` recovers the displayed squared correlation. -/
theorem rhoMaxVote_sq {r : ℕ} (hr : 1 < r) :
    rhoMaxVote r ^ (2 : ℕ) = rhoMaxVoteSq r := by
  unfold rhoMaxVote
  exact Real.sq_sqrt (le_of_lt (rhoMaxVoteSq_pos hr))

/--
The exponent `(1 - ρ²) / ρ²` of Mossel's Lemma 5.4 at the Condorcet correlation
`ρ = rhoMaxVote r` equals `2 (r + 2) / (r - 1)`.
-/
theorem rhoMaxVote_rhoBoundExponent_eq {r : ℕ} (hr : 1 < r) :
    (1 - rhoMaxVote r ^ (2 : ℕ)) / rhoMaxVote r ^ (2 : ℕ)
      =
    (2 * ((r : ℝ) + 2)) / ((r : ℝ) - 1) := by
  have hr_real : (1 : ℝ) < r := by exact_mod_cast hr
  have hden₁ : (r : ℝ) - 1 ≠ 0 :=
    ne_of_gt (sub_pos.mpr hr_real)
  have hrp : 0 < (r : ℝ) + 1 := by positivity
  have hden₂ : 3 * ((r : ℝ) + 1) ≠ 0 :=
    ne_of_gt (mul_pos (by norm_num) hrp)
  rw [rhoMaxVote_sq hr]
  unfold rhoMaxVoteSq
  field_simp [hden₁, hden₂]
  ring

/-- The exponent `(1 - ρ²) / ρ²` of Mossel's Lemma 5.4 at `ρ = rhoMaxVote r` exceeds `2`. -/
theorem two_lt_rhoMaxVote_rhoBoundExponent {r : ℕ} (hr : 1 < r) :
    2 < (1 - rhoMaxVote r ^ (2 : ℕ)) / rhoMaxVote r ^ (2 : ℕ) := by
  rw [rhoMaxVote_rhoBoundExponent_eq hr]
  have hr_real : (1 : ℝ) < r := by exact_mod_cast hr
  have hden : 0 < (r : ℝ) - 1 := sub_pos.mpr hr_real
  rw [lt_div_iff₀ hden]
  nlinarith

theorem condorcetRankCountJoint_rightAvg_sign
    {r : ℕ} (hr : 0 < r) :
    (condorcetRankCountJoint r hr).rightAvg Comparison.sign = 0 := by
  rw [condorcetRankCountJoint_rightAvg_eq hr]
  simp [Comparison.sign]

theorem condorcetRankCountJoint_rightSecondMoment_sign
    {r : ℕ} (hr : 0 < r) :
    (condorcetRankCountJoint r hr).rightSecondMoment Comparison.sign = 1 := by
  rw [condorcetRankCountJoint_rightSecondMoment_eq hr]
  simp [Comparison.sign]

theorem condorcetRankCountJoint_markovSecondMoment_sign_eq_rhoMaxVoteSq
    {r : ℕ} (hr : 0 < r) :
    (marginalLeft (condorcetRankCountJoint r hr)).secondMoment
        (markovRightToLeft (condorcetRankCountJoint r hr) Comparison.sign)
      =
    rhoMaxVoteSq r := by
  rw [condorcetRankCountJoint_markovSecondMoment_sign hr]
  rfl

theorem condorcetRankCountJoint_pairProductAvg_normalizedMarkov_sign
    {r : ℕ} (hr : 1 < r) :
    (condorcetRankCountJoint r (Nat.zero_lt_of_lt hr)).pairProductAvg
        (normalizedMarkovRightToLeft
          (condorcetRankCountJoint r (Nat.zero_lt_of_lt hr))
          Comparison.sign)
        Comparison.sign =
      rhoMaxVote r := by
  let h0 : 0 < r := Nat.zero_lt_of_lt hr
  let P := condorcetRankCountJoint r h0
  have hT_nonzero :
      (marginalLeft P).secondMoment (markovRightToLeft P Comparison.sign) ≠ 0 := by
    rw [condorcetRankCountJoint_markovSecondMoment_sign_eq_rhoMaxVoteSq h0]
    exact ne_of_gt (rhoMaxVoteSq_pos hr)
  calc
    P.pairProductAvg (normalizedMarkovRightToLeft P Comparison.sign)
        Comparison.sign
        =
      pairAvg P (normalizedMarkovRightToLeft P Comparison.sign)
        Comparison.sign := by
        rfl
    _ =
      Real.sqrt
        ((marginalLeft P).secondMoment
          (markovRightToLeft P Comparison.sign)) :=
        pairAvg_normalizedMarkovRightToLeft_eq_sqrt
          P (condorcetRankCountJoint_marginalLeft_weight_ne h0)
          Comparison.sign hT_nonzero
    _ = rhoMaxVote r := by
        rw [condorcetRankCountJoint_markovSecondMoment_sign_eq_rhoMaxVoteSq h0]
        rfl

/--
Lower witness for the reduced form of Mossel's Lemma 7.3: when `r > 1`, the value
`rhoMaxVote r` is attained by the normalized conditional expectation of the comparison sign.
-/
theorem condorcetRankCountJoint_rhoMaxVote_lowerWitness
    {r : ℕ} (hr : 1 < r) :
    ∃ A : Fin r → ℝ, ∃ B : Comparison → ℝ,
      (condorcetRankCountJoint r (Nat.zero_lt_of_lt hr)).leftAvg A = 0 ∧
      (condorcetRankCountJoint r (Nat.zero_lt_of_lt hr)).rightAvg B = 0 ∧
      (condorcetRankCountJoint r (Nat.zero_lt_of_lt hr)).leftSecondMoment A = 1 ∧
      (condorcetRankCountJoint r (Nat.zero_lt_of_lt hr)).rightSecondMoment B = 1 ∧
      (condorcetRankCountJoint r (Nat.zero_lt_of_lt hr)).pairProductAvg A B =
        rhoMaxVote r := by
  let h0 : 0 < r := Nat.zero_lt_of_lt hr
  let P := condorcetRankCountJoint r h0
  let A : Fin r → ℝ := normalizedMarkovRightToLeft P Comparison.sign
  let B : Comparison → ℝ := Comparison.sign
  have hT_nonzero :
      (marginalLeft P).secondMoment (markovRightToLeft P Comparison.sign) ≠ 0 := by
    rw [condorcetRankCountJoint_markovSecondMoment_sign_eq_rhoMaxVoteSq h0]
    exact ne_of_gt (rhoMaxVoteSq_pos hr)
  have hright_marginal :
      (marginalRight P).avg Comparison.sign = 0 := by
    calc
      (marginalRight P).avg Comparison.sign
          = P.rightAvg Comparison.sign := by
          exact marginalRight_avg P Comparison.sign
      _ = 0 := condorcetRankCountJoint_rightAvg_sign h0
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      P.leftAvg A
          = (marginalLeft P).avg A := by
          exact (marginalLeft_avg P A).symm
      _ = 0 :=
          avg_normalizedMarkovRightToLeft_eq_zero
            P (condorcetRankCountJoint_marginalLeft_weight_ne h0)
            hright_marginal hT_nonzero
  · exact condorcetRankCountJoint_rightAvg_sign h0
  · calc
      P.leftSecondMoment A
          = (marginalLeft P).secondMoment A := by
          exact leftSecondMoment_eq_marginalLeft_secondMoment P A
      _ = 1 :=
          secondMoment_normalizedMarkovRightToLeft P
            Comparison.sign hT_nonzero
  · exact condorcetRankCountJoint_rightSecondMoment_sign h0
  · exact condorcetRankCountJoint_pairProductAvg_normalizedMarkov_sign hr

/--
Exactness half of the reduced form of Mossel's Lemma 7.3: for `r > 1`, no maximal-correlation
constant strictly below `rhoMaxVote r` works.
-/
theorem condorcetRankCountJoint_not_pairMaximalCorrelationAtMost_lt_rhoMaxVote
    {r : ℕ} (hr : 1 < r) {τ : ℝ} (hτ : τ < rhoMaxVote r) :
    ¬ (condorcetRankCountJoint r (Nat.zero_lt_of_lt hr)).PairMaximalCorrelationAtMost τ := by
  intro hmax
  rcases condorcetRankCountJoint_rhoMaxVote_lowerWitness hr with
    ⟨A, B, hAmean, hBmean, hA2, hB2, hcorr⟩
  have hbound := hmax A B hAmean hBmean
  have hle : rhoMaxVote r ≤ τ := by
    rw [hcorr, hA2, hB2, Real.sqrt_one] at hbound
    have hnonneg : 0 ≤ rhoMaxVote r := by
      exact Real.sqrt_nonneg _
    simpa [abs_of_nonneg hnonneg] using hbound
  linarith

/--
The exactness half of the reduced form of Mossel's Lemma 7.3, stated with
`maxCorrelationAtMost`: for `r > 1`, no constant strictly below `rhoMaxVote r` works.
-/
theorem condorcetRankCountJoint_not_maxCorrelationAtMost_lt_rhoMaxVote
    {r : ℕ} (hr : 1 < r) {τ : ℝ} (hτ : τ < rhoMaxVote r) :
    ¬ maxCorrelationAtMost
      (condorcetRankCountJoint r (Nat.zero_lt_of_lt hr)) τ := by
  intro hmax
  let h0 : 0 < r := Nat.zero_lt_of_lt hr
  let P := condorcetRankCountJoint r h0
  rcases condorcetRankCountJoint_rhoMaxVote_lowerWitness hr with
    ⟨A, B, hAmean, hBmean, hA2, hB2, hcorr⟩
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
  have hle : rhoMaxVote r ≤ τ := by
    rw [show pairAvg P A B = P.pairProductAvg A B by rfl, hcorr] at hbound
    have hnonneg : 0 ≤ rhoMaxVote r := Real.sqrt_nonneg _
    simpa [abs_of_nonneg hnonneg] using hbound
  linarith

end FiniteProbabilityMass

end Condorcet

end

end Invariance.Mossel
