import Invariance.Mossel.CorrelatedSpaces.MarkovOperator
import Invariance.Mossel.Regularization.Finite

/-!
# Optimizer from finite conditional expectation

This file proves the normalization step in Lemma 2.8 of Mossel, "Gaussian bounds for noise
correlation of functions": when `Tg` is not zero, `Tg / sqrt(E[(Tg)^2])` has unit second moment
and attains correlation `sqrt(E[(Tg)^2])` with `g`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Normalized conditional expectation `Tg / sqrt(E[(Tg)^2])`. -/
def normalizedMarkovRightToLeft
    (P : FiniteProbabilityMass (X × Y)) (g : Y → ℝ) : X → ℝ :=
  fun x : X =>
    markovRightToLeft P g x /
      Real.sqrt ((marginalLeft P).secondMoment (markovRightToLeft P g))

theorem avg_div_const (P : FiniteProbabilityMass X)
    (f : X → ℝ) {c : ℝ} (hc : c ≠ 0) :
    P.avg (fun x : X => f x / c) = P.avg f / c := by
  unfold Probability.FiniteProbabilityMass.avg
  calc
    (∑ x : X, P.weight x * (f x / c))
        = ∑ x : X, (P.weight x * f x) / c := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        field_simp [hc]
    _ = (∑ x : X, P.weight x * f x) / c := by
        simp [div_eq_mul_inv, Finset.sum_mul]

theorem secondMoment_normalizedMarkovRightToLeft
    (P : FiniteProbabilityMass (X × Y)) (g : Y → ℝ)
    (hT_nonzero :
      (marginalLeft P).secondMoment (markovRightToLeft P g) ≠ 0) :
    (marginalLeft P).secondMoment (normalizedMarkovRightToLeft P g) = 1 := by
  let T : X → ℝ := markovRightToLeft P g
  let s : ℝ := (marginalLeft P).secondMoment T
  have hs_nonneg : 0 ≤ s := (marginalLeft P).secondMoment_nonneg T
  have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hT_nonzero)
  have hsqrt_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  unfold normalizedMarkovRightToLeft
  change (marginalLeft P).secondMoment
      (fun x : X => T x / Real.sqrt s) = 1
  unfold Probability.FiniteProbabilityMass.secondMoment
  calc
    (marginalLeft P).avg (fun x : X => (T x / Real.sqrt s) ^ (2 : ℕ))
        =
      (marginalLeft P).avg (fun x : X => T x ^ (2 : ℕ)) / s := by
        rw [← avg_div_const (marginalLeft P)
          (fun x : X => T x ^ (2 : ℕ)) (by exact hT_nonzero)]
        refine congrArg ((marginalLeft P).avg) ?_
        funext x
        calc
          (T x / Real.sqrt s) ^ (2 : ℕ)
              = T x ^ (2 : ℕ) / (Real.sqrt s) ^ (2 : ℕ) := by
              field_simp [hsqrt_ne]
          _ = T x ^ (2 : ℕ) / s := by
              rw [Real.sq_sqrt hs_nonneg]
    _ = s / s := by rfl
    _ = 1 := by field_simp [hT_nonzero]

theorem avg_normalizedMarkovRightToLeft_eq_zero
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    {g : Y → ℝ}
    (hg : (marginalRight P).avg g = 0)
    (hT_nonzero :
      (marginalLeft P).secondMoment (markovRightToLeft P g) ≠ 0) :
    (marginalLeft P).avg (normalizedMarkovRightToLeft P g) = 0 := by
  let T : X → ℝ := markovRightToLeft P g
  let s : ℝ := (marginalLeft P).secondMoment T
  have hs_nonneg : 0 ≤ s := (marginalLeft P).secondMoment_nonneg T
  have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hT_nonzero)
  have hsqrt_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  unfold normalizedMarkovRightToLeft
  change (marginalLeft P).avg (fun x : X => T x / Real.sqrt s) = 0
  rw [avg_div_const (marginalLeft P) T hsqrt_ne]
  rw [marginalLeft_avg_markovRightToLeft_eq_zero P hleft hg]
  simp

/--
Conditional expectation is the Riesz representative for correlation with `g`:
every left observable correlates with `g` by at most its `L²` norm times
`‖Tg‖₂`.
-/
theorem abs_pairAvg_le_sqrt_secondMoment_mul_sqrt_markovSecondMoment
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    (f : X → ℝ) (g : Y → ℝ) :
    |pairAvg P f g|
      ≤
    Real.sqrt ((marginalLeft P).secondMoment f) *
      Real.sqrt ((marginalLeft P).secondMoment (markovRightToLeft P g)) := by
  rw [← marginalLeft_avg_mul_markovRightToLeft P hleft f g]
  exact (marginalLeft P).abs_avg_mul_le_sqrt_secondMoment_mul_sqrt_secondMoment
    f (markovRightToLeft P g)

theorem abs_pairAvg_le_sqrt_markovSecondMoment_of_leftSecondMoment_le_one
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    (f : X → ℝ) (g : Y → ℝ)
    (hf2 : (marginalLeft P).secondMoment f ≤ 1) :
    |pairAvg P f g|
      ≤ Real.sqrt ((marginalLeft P).secondMoment (markovRightToLeft P g)) := by
  have hbase :=
    abs_pairAvg_le_sqrt_secondMoment_mul_sqrt_markovSecondMoment P hleft f g
  have hf_sqrt : Real.sqrt ((marginalLeft P).secondMoment f) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hf2
  have hmarkov_nonneg :
      0 ≤ Real.sqrt ((marginalLeft P).secondMoment (markovRightToLeft P g)) :=
    Real.sqrt_nonneg _
  exact hbase.trans
    (by
      calc
        Real.sqrt ((marginalLeft P).secondMoment f) *
            Real.sqrt ((marginalLeft P).secondMoment (markovRightToLeft P g))
            ≤ 1 *
              Real.sqrt ((marginalLeft P).secondMoment (markovRightToLeft P g)) := by
              exact mul_le_mul_of_nonneg_right hf_sqrt hmarkov_nonneg
        _ = Real.sqrt ((marginalLeft P).secondMoment (markovRightToLeft P g)) := by
              ring)

/-- When `Tg ≠ 0`, the normalized conditional expectation `Tg / ‖Tg‖₂` attains correlation
`‖Tg‖₂` with `g`. -/
theorem pairAvg_normalizedMarkovRightToLeft_eq_sqrt
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    (g : Y → ℝ)
    (hT_nonzero :
      (marginalLeft P).secondMoment (markovRightToLeft P g) ≠ 0) :
    pairAvg P (normalizedMarkovRightToLeft P g) g
      =
    Real.sqrt ((marginalLeft P).secondMoment (markovRightToLeft P g)) := by
  let T : X → ℝ := markovRightToLeft P g
  let s : ℝ := (marginalLeft P).secondMoment T
  have hs_nonneg : 0 ≤ s := (marginalLeft P).secondMoment_nonneg T
  have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hT_nonzero)
  have hsqrt_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  unfold normalizedMarkovRightToLeft
  change pairAvg P (fun x : X => T x / Real.sqrt s) g = Real.sqrt s
  rw [← marginalLeft_avg_mul_markovRightToLeft P hleft
    (fun x : X => T x / Real.sqrt s) g]
  calc
    (marginalLeft P).avg (fun x : X => (T x / Real.sqrt s) * T x)
        =
      (marginalLeft P).avg (fun x : X => T x ^ (2 : ℕ)) / Real.sqrt s := by
        rw [← avg_div_const (marginalLeft P)
          (fun x : X => T x ^ (2 : ℕ)) hsqrt_ne]
        refine congrArg ((marginalLeft P).avg) ?_
        funext x
        field_simp [hsqrt_ne]
    _ = s / Real.sqrt s := by rfl
    _ = Real.sqrt s := by
        field_simp [hsqrt_ne]
        rw [Real.sq_sqrt hs_nonneg]

end FiniteProbabilityMass

end

end Invariance.Mossel
