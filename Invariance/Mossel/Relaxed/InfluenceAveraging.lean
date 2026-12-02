import Invariance.Mossel.Relaxed.InfluenceSelection
import Invariance.Mossel.Averaging.Iteration

/-!
# Averaging error from the relaxed influence selection

This file combines the selection of high-influence coordinates
(`Invariance.Mossel.Relaxed.InfluenceSelection`) with the iterated averaging estimate. It
formalizes the displayed bound in the proof of the relaxed influence conditions in Mossel's paper
(Section 6.4): if averaging each selected coordinate changes the product expectation by at most
the square root of `smoothedTailInfluenceBudget θ e τ' = τ' + θ^(2e)`, then the total change is
at most the bound on the number of selected coordinates times that square root.
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

/-- A chain `E 0, …, E N` whose steps are at most `√η`, with `N ≤ B`, has
`|E 0 - E N| ≤ B √η`. -/
theorem relaxed_average_chain_error_le_cardBound_sqrt
    {N : ℕ} (E : ℕ → ℝ) {η B : ℝ}
    (hstep : ∀ t : ℕ, t < N → |E t - E (t + 1)| ≤ Real.sqrt η)
    (hN : (N : ℝ) ≤ B) :
    |E 0 - E N| ≤ B * Real.sqrt η := by
  have hchain :
      |E 0 - E N| ≤ (N : ℝ) * Real.sqrt η :=
    abs_chain_endpoint_le_steps_mul_bound
      E (N := N) (B := Real.sqrt η) hstep
  have hscale :
      (N : ℝ) * Real.sqrt η ≤ B * Real.sqrt η :=
    mul_le_mul_of_nonneg_right hN (Real.sqrt_nonneg η)
  exact hchain.trans hscale

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ}

/--
Relaxed two-function averaging error with separate variance bounds `Var P ≤ 1`, `Var R ≤ 1`:
the selected union has at most `2d/τ` coordinates, so a chain of steps of size at most
`√(τ' + θ^(2e))` over it moves by at most `(2d/τ) √(τ' + θ^(2e))`.
-/
theorem twoFunctionHighInfluenceUnion_average_error_le_two_degree_div
    (P R : VectorMultilinearCoefficientModel n m k)
    {d e : ℕ} {τ τ' θ : ℝ}
    (hτ : 0 < τ) (hPvar : P.variance ≤ 1) (hRvar : R.variance ≤ 1)
    (E : ℕ → ℝ)
    (hstep : ∀ t : ℕ, t < (P.twoFunctionHighInfluenceUnion R d τ).card →
      |E t - E (t + 1)| ≤ Real.sqrt (smoothedTailInfluenceBudget θ e τ')) :
    |E 0 - E ((P.twoFunctionHighInfluenceUnion R d τ).card)|
      ≤ (2 * (d : ℝ) / τ) *
        Real.sqrt (smoothedTailInfluenceBudget θ e τ') := by
  have hcard :
      ((P.twoFunctionHighInfluenceUnion R d τ).card : ℝ)
        ≤ 2 * (d : ℝ) / τ := by
    simpa [twoFunctionHighInfluenceUnion] using
      P.highLowDegreeInfluenceSet_union_card_le_two_mul_degree_div R
        d hτ hPvar hRvar
  exact relaxed_average_chain_error_le_cardBound_sqrt
    E hstep hcard

/--
The bound of `twoFunctionHighInfluenceUnion_average_error_le_two_degree_div` with `d/τ` in
place of `2d/τ`, when `Var P + Var R ≤ 1`.
-/
theorem twoFunctionHighInfluenceUnion_average_error_le_degree_div
    (P R : VectorMultilinearCoefficientModel n m k)
    {d e : ℕ} {τ τ' θ : ℝ}
    (hτ : 0 < τ) (hvar : P.variance + R.variance ≤ 1)
    (E : ℕ → ℝ)
    (hstep : ∀ t : ℕ, t < (P.twoFunctionHighInfluenceUnion R d τ).card →
      |E t - E (t + 1)| ≤ Real.sqrt (smoothedTailInfluenceBudget θ e τ')) :
    |E 0 - E ((P.twoFunctionHighInfluenceUnion R d τ).card)|
      ≤ ((d : ℝ) / τ) *
        Real.sqrt (smoothedTailInfluenceBudget θ e τ') := by
  have hcard :
      ((P.twoFunctionHighInfluenceUnion R d τ).card : ℝ)
        ≤ (d : ℝ) / τ :=
    P.twoFunctionHighInfluenceUnion_card_le_degree_div_of_totalVariance_le_one
      R d hτ hvar
  exact relaxed_average_chain_error_le_cardBound_sqrt
    E hstep hcard

section Family

variable {J : Type*} [Fintype J]

/--
Family relaxed averaging error: if `∑ j Var(F j) ≤ 1`, the union of the high-influence sets
has at most `d/τ` coordinates, so a chain of steps of size at most `|J| √(τ' + θ^(2e))` over it
moves by at most `(|J| d/τ) √(τ' + θ^(2e))`.
-/
theorem familyHighInfluenceUnion_average_error_le_card_mul_degree_div
    (F : J → VectorMultilinearCoefficientModel n m k)
    {d e : ℕ} {τ τ' θ : ℝ}
    (hτ : 0 < τ) (hvar : (∑ j : J, (F j).variance) ≤ 1)
    (E : ℕ → ℝ)
    (hstep : ∀ t : ℕ, t < (familyHighInfluenceUnion F d τ).card →
      |E t - E (t + 1)|
        ≤ (Fintype.card J : ℝ) *
          Real.sqrt (smoothedTailInfluenceBudget θ e τ')) :
    |E 0 - E ((familyHighInfluenceUnion F d τ).card)|
      ≤ ((Fintype.card J : ℝ) * (d : ℝ) / τ) *
        Real.sqrt (smoothedTailInfluenceBudget θ e τ') := by
  have hchain :
      |E 0 - E ((familyHighInfluenceUnion F d τ).card)|
        ≤ ((familyHighInfluenceUnion F d τ).card : ℝ) *
          ((Fintype.card J : ℝ) *
            Real.sqrt (smoothedTailInfluenceBudget θ e τ')) :=
    abs_chain_endpoint_le_steps_mul_bound
      E
      (N := (familyHighInfluenceUnion F d τ).card)
      (B := (Fintype.card J : ℝ) *
        Real.sqrt (smoothedTailInfluenceBudget θ e τ'))
      hstep
  have hcard :
      ((familyHighInfluenceUnion F d τ).card : ℝ)
        ≤ (d : ℝ) / τ :=
    familyHighInfluenceUnion_card_le_degree_div_of_totalVariance_le_one
      F d hτ hvar
  have hstep_nonneg :
      0 ≤ (Fintype.card J : ℝ) *
        Real.sqrt (smoothedTailInfluenceBudget θ e τ') :=
    mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hscale :
      ((familyHighInfluenceUnion F d τ).card : ℝ) *
          ((Fintype.card J : ℝ) *
            Real.sqrt (smoothedTailInfluenceBudget θ e τ'))
        ≤
      ((d : ℝ) / τ) *
          ((Fintype.card J : ℝ) *
            Real.sqrt (smoothedTailInfluenceBudget θ e τ')) :=
    mul_le_mul_of_nonneg_right hcard hstep_nonneg
  calc
    |E 0 - E ((familyHighInfluenceUnion F d τ).card)|
        ≤ ((familyHighInfluenceUnion F d τ).card : ℝ) *
          ((Fintype.card J : ℝ) *
            Real.sqrt (smoothedTailInfluenceBudget θ e τ')) := hchain
    _ ≤ ((d : ℝ) / τ) *
          ((Fintype.card J : ℝ) *
            Real.sqrt (smoothedTailInfluenceBudget θ e τ')) := hscale
    _ = ((Fintype.card J : ℝ) * (d : ℝ) / τ) *
          Real.sqrt (smoothedTailInfluenceBudget θ e τ') := by
        ring

end Family

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
