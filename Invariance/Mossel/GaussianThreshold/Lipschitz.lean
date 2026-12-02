import Invariance.Mossel.MIST.Recursive.Iteration
import Gaussian.OU.Regularization.BorellJ
import Gaussian.Borell.J.Monotone
import Gaussian.Borell.J.Symmetric

/-!
# Lipschitz control for Mossel's Gaussian threshold recursion

The iterative proof of Proposition 6.4 of Mossel, *Gaussian bounds for noise correlation of
functions*, uses that `StabThrmax` has Lipschitz constant `1` in each mean coordinate. This file
proves the one-sided form in the second coordinate that the recursive product bound needs,
`stabThrMax₂UpperLipschitz_of_mem_Icc`.
-/

namespace Invariance.Mossel

noncomputable section

namespace FiniteProbabilityMass

open Gaussian

/-- Closed-boundary form of `borellJ(1,v,ρ)=v` on `v ∈ [0,1]`. -/
theorem borellJ_one_left_of_mem_Icc {v ρ : ℝ}
    (hv : 0 ≤ v ∧ v ≤ 1) :
    borellJ 1 v ρ = v := by
  by_cases hv0 : v = 0
  · rw [hv0]
    exact Gaussian.Regularization.borellJ_zero_right 1 ρ
  · by_cases hv1 : v = 1
    · rw [hv1]
      exact Gaussian.Regularization.borellJ_one_one ρ
    · have hvint : 0 < v ∧ v < 1 := by
        constructor
        · exact lt_of_le_of_ne hv.1 (Ne.symm hv0)
        · exact lt_of_le_of_ne hv.2 hv1
      exact Gaussian.Regularization.borellJ_one_left hvint

/-- Closed-boundary form of `borellJ(u,1,ρ)=u` on `u ∈ [0,1]`. -/
theorem borellJ_one_right_of_mem_Icc {u ρ : ℝ}
    (hu : 0 ≤ u ∧ u ≤ 1) :
    borellJ u 1 ρ = u := by
  by_cases hu0 : u = 0
  · rw [hu0]
    exact Gaussian.Regularization.borellJ_zero_left 1 ρ
  · by_cases hu1 : u = 1
    · rw [hu1]
      exact Gaussian.Regularization.borellJ_one_one ρ
    · have huint : 0 < u ∧ u < 1 := by
        constructor
        · exact lt_of_le_of_ne hu.1 (Ne.symm hu0)
        · exact lt_of_le_of_ne hu.2 hu1
      exact Gaussian.Regularization.borellJ_one_right huint

/-- `StabThrmax₂` is monotone in its second mean coordinate. -/
theorem stabThrMax₂_monotone_second
    {ρ a b μ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (hab : a ≤ b) :
    stabThrMax₂ ρ μ a ≤ stabThrMax₂ ρ μ b := by
  have hρsq : ρ ^ (2 : ℕ) ≤ 1 := by
    nlinarith [hρ.1, hρ.2]
  calc
    stabThrMax₂ ρ μ a = borellJ a μ ρ := by
      rw [stabThrMax₂]
      exact borellJ_symmetric μ a ρ hρsq
    _ ≤ borellJ b μ ρ :=
      (borellJ_monotone_left μ ρ hρ) hab
    _ = stabThrMax₂ ρ μ b := by
      rw [stabThrMax₂]
      exact (borellJ_symmetric μ b ρ hρsq).symm

/-- `StabThrmax₂` is `1`-Lipschitz in its second mean coordinate on `[0,1]`. -/
theorem stabThrMax₂_lipschitz_second
    {ρ μ a b : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hμ : 0 ≤ μ ∧ μ ≤ 1) (ha : 0 ≤ a ∧ a ≤ 1)
    (hb : 0 ≤ b ∧ b ≤ 1) :
    |stabThrMax₂ ρ μ a - stabThrMax₂ ρ μ b| ≤ |a - b| := by
  by_cases hμ0 : μ = 0
  · simp [stabThrMax₂, hμ0, Gaussian.Regularization.borellJ_zero_left]
  by_cases hμ1 : μ = 1
  · rw [hμ1]
    simp [stabThrMax₂, borellJ_one_left_of_mem_Icc ha,
      borellJ_one_left_of_mem_Icc hb]
  have hμint : 0 < μ ∧ μ < 1 := by
    constructor
    · exact lt_of_le_of_ne hμ.1 (Ne.symm hμ0)
    · exact lt_of_le_of_ne hμ.2 hμ1
  by_cases haint : 0 < a ∧ a < 1
  · have h :=
      Gaussian.Regularization.borellJ_lipschitz_general
        (ρ := ρ) (u₁ := μ) (v₁ := a) (u₂ := μ) (v₂ := b)
        hρ hμint haint hμ hb
    simpa [stabThrMax₂] using h
  · by_cases hbint : 0 < b ∧ b < 1
    · have h :=
        Gaussian.Regularization.borellJ_lipschitz_general
          (ρ := ρ) (u₁ := μ) (v₁ := b) (u₂ := μ) (v₂ := a)
          hρ hμint hbint hμ ha
      calc
        |stabThrMax₂ ρ μ a - stabThrMax₂ ρ μ b|
            = |borellJ μ b ρ - borellJ μ a ρ| := by
              simp [stabThrMax₂, abs_sub_comm]
        _ ≤ |b - a| := by
              simpa using h
        _ = |a - b| := abs_sub_comm b a
    · have haedge : a = 0 ∨ a = 1 := by
        by_cases ha_pos : 0 < a
        · right
          have hnot_lt : ¬ a < 1 := by
            intro ha_lt
            exact haint ⟨ha_pos, ha_lt⟩
          exact le_antisymm ha.2 (not_lt.mp hnot_lt)
        · left
          exact le_antisymm (not_lt.mp ha_pos) ha.1
      have hbedge : b = 0 ∨ b = 1 := by
        by_cases hb_pos : 0 < b
        · right
          have hnot_lt : ¬ b < 1 := by
            intro hb_lt
            exact hbint ⟨hb_pos, hb_lt⟩
          exact le_antisymm hb.2 (not_lt.mp hnot_lt)
        · left
          exact le_antisymm (not_lt.mp hb_pos) hb.1
      rcases haedge with rfl | rfl <;> rcases hbedge with rfl | rfl
      · simp [stabThrMax₂, Gaussian.Regularization.borellJ_zero_right]
      · simp [stabThrMax₂, Gaussian.Regularization.borellJ_zero_right,
          borellJ_one_right_of_mem_Icc hμ, abs_of_nonneg hμ.1, hμ.2]
      · simp [stabThrMax₂, Gaussian.Regularization.borellJ_zero_right,
          borellJ_one_right_of_mem_Icc hμ, abs_of_nonneg hμ.1, hμ.2]
      · simp [stabThrMax₂, borellJ_one_right_of_mem_Icc hμ]

/--
For `0 < ρ < 1`, `stabThrMax₂ ρ` satisfies `StabThrMax₂UpperLipschitz ρ`: if `a ≤ b + δ` with
means in `[0,1]`, then `stabThrMax₂ ρ μ a ≤ stabThrMax₂ ρ μ b + δ`. This is the threshold
property used by the recursive Majority is Stablest bound.
-/
theorem stabThrMax₂UpperLipschitz_of_mem_Icc
    {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) :
    StabThrMax₂UpperLipschitz ρ := by
  intro μ a b δ hδ hμ ha hb hab
  by_cases hab_le : a ≤ b
  · have hmono := stabThrMax₂_monotone_second (ρ := ρ) (μ := μ) hρ hab_le
    linarith
  · have hba : b < a := lt_of_not_ge hab_le
    have habs : |a - b| ≤ δ := by
      rw [abs_of_nonneg (by linarith : 0 ≤ a - b)]
      linarith
    have hlip := stabThrMax₂_lipschitz_second hρ hμ ha hb
    have hdiff :
        stabThrMax₂ ρ μ a - stabThrMax₂ ρ μ b ≤ δ := by
      have hle_abs :
          stabThrMax₂ ρ μ a - stabThrMax₂ ρ μ b
            ≤ |stabThrMax₂ ρ μ a - stabThrMax₂ ρ μ b| :=
        le_abs_self _
      linarith
    linarith

end FiniteProbabilityMass

end

end Invariance.Mossel
