import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.General.Basic

Scalar coefficient package for the general filtered-diagonal note.

This file does **not** try to formalize the full finite-field Fourier/operator layer. The repo is
still fundamentally `F2`-based, so the first coherent general `q,d` slice is the exact scalar
coefficient calculus:

* the support-size coefficient `c_{q,d}`;
* raw/acceptance coefficients as functions of support size;
* monotonicity in support size;
* the folded minimum-support parameter;
* the concrete `q = 2`, `d = 4` evaluations used by the binary bridge.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- The basic filtered-diagonal scalar
`c_{q,d} = 1 - ((q - 1) / q)^(d - 2)`. -/
def filteredDiagC (q d : ℕ) : ℝ :=
  1 - (((q : ℝ) - 1) / q) ^ (d - 2)

/-- The raw eigenvalue contribution for support size `k`. -/
def filteredDiagRawCoeff (q d k : ℕ) : ℝ :=
  filteredDiagC q d ^ k

/-- The equality-test acceptance coefficient attached to support size `k`. -/
def filteredDiagAcceptCoeff (q d k : ℕ) : ℝ :=
  (1 + ((q : ℝ) - 1) * filteredDiagRawCoeff q d k) / q

/-- The minimum non-dictator folded support size in the note. -/
def filteredDiagFoldedMinSupport (q : ℕ) : ℕ :=
  if q = 2 then 3 else 2

/-- The honest/dictator acceptance coefficient. -/
def filteredDiagHonestCoeff (q d : ℕ) : ℝ :=
  filteredDiagAcceptCoeff q d 1

/-- The first non-dictator folded acceptance coefficient. -/
def filteredDiagBadCoeff (q d : ℕ) : ℝ :=
  filteredDiagAcceptCoeff q d (filteredDiagFoldedMinSupport q)

/-- The verifier baseline obtained by plugging the bad folded coefficient into the equality test
acceptance formula with answer alphabet size `Q`. -/
def filteredDiagBaseline (q d Q : ℕ) : ℝ :=
  (1 : ℝ) / Q + (1 - (1 : ℝ) / Q) * filteredDiagBadCoeff q d

/-- The honest completeness obtained from the singleton coefficient. -/
def filteredDiagCompleteness (q d Q : ℕ) : ℝ :=
  (1 : ℝ) / Q + (1 - (1 : ℝ) / Q) * filteredDiagHonestCoeff q d

section ScalarBounds

theorem filteredDiagC_nonneg
    {q d : ℕ}
    (hq : 2 ≤ q) :
    0 ≤ filteredDiagC q d := by
  unfold filteredDiagC
  have hq0 : (0 : ℝ) < q := by exact_mod_cast lt_of_lt_of_le (by norm_num) hq
  have hq1 : (0 : ℝ) ≤ ((q : ℝ) - 1) / q := by
    have hq1' : (1 : ℝ) ≤ q := by
      have : 1 ≤ q := by omega
      exact_mod_cast this
    exact div_nonneg (by linarith) (le_of_lt hq0)
  have hbase_le_one : ((q : ℝ) - 1) / q ≤ 1 := by
    have : (q : ℝ) - 1 ≤ q := by linarith
    exact (div_le_iff₀ hq0).2 (by simp [this])
  have hpow_le : (((q : ℝ) - 1) / q) ^ (d - 2) ≤ 1 := by
    have hpow0 :
        (((q : ℝ) - 1) / q) ^ (d - 2) ≤ (((q : ℝ) - 1) / q) ^ 0 := by
      exact pow_le_pow_of_le_one hq1 hbase_le_one (m := 0) (n := d - 2) (Nat.zero_le _)
    simp at hpow0
    exact hpow0
  linarith

theorem filteredDiagC_le_one
    {q d : ℕ} :
    filteredDiagC q d ≤ 1 := by
  unfold filteredDiagC
  have hpow_nonneg : 0 ≤ (((q : ℝ) - 1) / q) ^ (d - 2) := by
    by_cases hq0 : q = 0
    · subst hq0
      simp
    · have hq0r : (0 : ℝ) < q := by
        exact_mod_cast Nat.pos_of_ne_zero hq0
      have hq1r : (1 : ℝ) ≤ q := by
        have : 1 ≤ q := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hq0)
        exact_mod_cast this
      have hbase_nonneg : 0 ≤ ((q : ℝ) - 1) / q := by
        exact div_nonneg (by linarith) (le_of_lt hq0r)
      exact pow_nonneg hbase_nonneg _
  linarith

theorem filteredDiagRawCoeff_antitone
    {q d : ℕ}
    (hq : 2 ≤ q) :
    Antitone (filteredDiagRawCoeff q d) := by
  intro m n hmn
  unfold filteredDiagRawCoeff
  exact (pow_right_anti₀ (a := filteredDiagC q d) (filteredDiagC_nonneg hq) (filteredDiagC_le_one)) hmn

theorem filteredDiagAcceptCoeff_antitone
    {q d : ℕ}
    (hq : 2 ≤ q) :
    Antitone (filteredDiagAcceptCoeff q d) := by
  intro m n hmn
  unfold filteredDiagAcceptCoeff
  have hraw :
      filteredDiagRawCoeff q d n ≤ filteredDiagRawCoeff q d m :=
    filteredDiagRawCoeff_antitone hq hmn
  have hfac : 0 ≤ (q : ℝ) - 1 := by
    have : 1 ≤ q := by omega
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast this
    linarith
  have hmul :
      ((q : ℝ) - 1) * filteredDiagRawCoeff q d n
        ≤
      ((q : ℝ) - 1) * filteredDiagRawCoeff q d m := by
    exact mul_le_mul_of_nonneg_left hraw hfac
  have hq0 : (0 : ℝ) < q := by exact_mod_cast lt_of_lt_of_le (by norm_num) hq
  have hnum :
      1 + ((q : ℝ) - 1) * filteredDiagRawCoeff q d n
        ≤
      1 + ((q : ℝ) - 1) * filteredDiagRawCoeff q d m := by
    linarith
  have hq0' : 0 ≤ (q : ℝ) := le_of_lt hq0
  exact (div_le_div_of_nonneg_right hnum hq0')

theorem filteredDiagAcceptCoeff_le_of_support_ge
    {q d k r : ℕ}
    (hq : 2 ≤ q)
    (hr : r ≤ k) :
    filteredDiagAcceptCoeff q d k ≤ filteredDiagAcceptCoeff q d r :=
  filteredDiagAcceptCoeff_antitone hq hr

end ScalarBounds

section ConcreteQ2D4

theorem filteredDiagC_q2_d4 :
    filteredDiagC 2 4 = (3 : ℝ) / 4 := by
  unfold filteredDiagC
  norm_num

theorem filteredDiagRawCoeff_q2_d4_three :
    filteredDiagRawCoeff 2 4 3 = (27 : ℝ) / 64 := by
  unfold filteredDiagRawCoeff
  rw [filteredDiagC_q2_d4]
  norm_num

theorem filteredDiagHonestCoeff_q2_d4 :
    filteredDiagHonestCoeff 2 4 = (7 : ℝ) / 8 := by
  unfold filteredDiagHonestCoeff filteredDiagAcceptCoeff filteredDiagRawCoeff
  rw [filteredDiagC_q2_d4]
  norm_num

theorem filteredDiagBadCoeff_q2_d4 :
    filteredDiagBadCoeff 2 4 = (91 : ℝ) / 128 := by
  unfold filteredDiagBadCoeff filteredDiagFoldedMinSupport
  simp
  unfold filteredDiagAcceptCoeff
  rw [filteredDiagRawCoeff_q2_d4_three]
  norm_num

theorem filteredDiagGap_q2_d4 :
    filteredDiagHonestCoeff 2 4 - filteredDiagBadCoeff 2 4 = (21 : ℝ) / 128 := by
  rw [filteredDiagHonestCoeff_q2_d4, filteredDiagBadCoeff_q2_d4]
  norm_num

theorem filteredDiagBaseline_q2_d4
    (Q : ℕ) :
    filteredDiagBaseline 2 4 Q = (91 : ℝ) / 128 + 37 / (128 * Q) := by
  unfold filteredDiagBaseline
  rw [filteredDiagBadCoeff_q2_d4]
  field_simp
  ring

theorem filteredDiagCompleteness_q2_d4
    (Q : ℕ) :
    filteredDiagCompleteness 2 4 Q = (7 : ℝ) / 8 + 1 / (8 * Q) := by
  unfold filteredDiagCompleteness
  rw [filteredDiagHonestCoeff_q2_d4]
  field_simp
  ring

theorem filteredDiagCompleteness_gt_baseline_q2_d4
    {Q : ℕ}
    (hQ : 2 ≤ Q) :
    filteredDiagBaseline 2 4 Q < filteredDiagCompleteness 2 4 Q := by
  rw [filteredDiagBaseline_q2_d4, filteredDiagCompleteness_q2_d4]
  have hQ1 : (1 : ℝ) < Q := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hQ)
  have hQ0r : (Q : ℝ) ≠ 0 := by linarith
  field_simp [hQ0r]
  nlinarith

end ConcreteQ2D4

end

end UniqueGames.ConstantRegime
