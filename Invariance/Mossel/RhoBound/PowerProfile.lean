import Invariance.Mossel.RhoBound.Asymptotic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Power-law decay in Mossel's Lemma 5.4

The Gaussian estimates in `Invariance.Mossel.RhoBound.Asymptotic` show that the recursive
threshold sequence of Lemma 5.4 in Mossel's "Gaussian bounds for noise correlation of
functions" eventually satisfies the nonlinear drop recurrence `x ↦ x - x^{1 + 1/α}/2`. This
file supplies the deterministic remainder of the argument: once the constant `C` is large
enough, the profile `C j^{-α}` is preserved by that recurrence, so the sequence is eventually
bounded by `C j^{-α}` for every `0 < α < (1 - ρ²)/ρ²`
(`rhoBoundSequence_powerProfile_eventually`, `rhoBoundSequence_isBigO_rpow_neg`).
-/

namespace Invariance.Mossel

open Real Filter Asymptotics

noncomputable section

/-- Mean-value bound `j^{-α} - (j+1)^{-α} ≤ α j^{-α-1}` for `α > 0` and `j ≥ 1`. -/
theorem rpow_neg_sub_succ_le
    {α : ℝ} (hα : 0 < α) {j : ℕ} (hj : 1 ≤ j) :
    (j : ℝ) ^ (-α) - (j + 1 : ℝ) ^ (-α) ≤
      α * (j : ℝ) ^ (-α - 1) := by
  let f : ℝ → ℝ := fun x => -x ^ (-α)
  have hjpos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hjle : (j : ℝ) ≤ (j + 1 : ℝ) := by exact_mod_cast Nat.le_succ j
  have hcont : ContinuousOn f (Set.Icc (j : ℝ) (j + 1 : ℝ)) := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hjpos hx.1
    exact ((Real.continuousAt_rpow_const x (-α) (Or.inl hxpos.ne')).neg).continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc (j : ℝ) (j + 1 : ℝ))) := by
    intro x hx
    have hxI : x ∈ Set.Ioo (j : ℝ) (j + 1 : ℝ) := by
      simpa [interior_Icc] using hx
    have hxpos : 0 < x := lt_trans hjpos hxI.1
    exact ((Real.hasDerivAt_rpow_const (x := x) (p := -α) (Or.inl hxpos.ne')).neg)
        |>.differentiableAt
        |>.differentiableWithinAt
  have hderiv_le :
      ∀ x ∈ interior (Set.Icc (j : ℝ) (j + 1 : ℝ)),
        deriv f x ≤ α * (j : ℝ) ^ (-α - 1) := by
    intro x hx
    have hxI : x ∈ Set.Ioo (j : ℝ) (j + 1 : ℝ) := by
      simpa [interior_Icc] using hx
    have hxpos : 0 < x := lt_trans hjpos hxI.1
    have hxderiv : deriv f x = α * x ^ (-α - 1) := by
      have hhas0 :=
        (Real.hasDerivAt_rpow_const (x := x) (p := -α) (Or.inl hxpos.ne')).neg
      have hhas : HasDerivAt (fun x : ℝ => -x ^ (-α)) (α * x ^ (-α - 1)) x := by
        have hcoeff :
            -(-α * x ^ (-α - 1)) = α * x ^ (-α - 1) := by
          ring
        change HasDerivAt (-fun x : ℝ => x ^ (-α)) (α * x ^ (-α - 1)) x
        rw [← hcoeff]
        exact hhas0
      simpa [f] using hhas.deriv
    rw [hxderiv]
    have hqpos : 0 < α + 1 := by linarith
    have hpow_pos_j : 0 < (j : ℝ) ^ (α + 1) :=
      Real.rpow_pos_of_pos hjpos (α + 1)
    have hbase : (j : ℝ) ^ (α + 1) ≤ x ^ (α + 1) :=
      Real.rpow_le_rpow hjpos.le hxI.1.le hqpos.le
    have hneg : x ^ (-(α + 1)) ≤ (j : ℝ) ^ (-(α + 1)) := by
      rw [Real.rpow_neg hxpos.le, Real.rpow_neg hjpos.le]
      simpa [one_div] using one_div_le_one_div_of_le hpow_pos_j hbase
    have hrewrite_x : x ^ (-α - 1) = x ^ (-(α + 1)) := by ring_nf
    have hrewrite_j : (j : ℝ) ^ (-α - 1) = (j : ℝ) ^ (-(α + 1)) := by ring_nf
    rw [hrewrite_x, hrewrite_j]
    exact mul_le_mul_of_nonneg_left hneg hα.le
  have hmvt := (convex_Icc (j : ℝ) (j + 1 : ℝ)).image_sub_le_mul_sub_of_deriv_le
    hcont hdiff hderiv_le (j : ℝ) (by simp) (j + 1 : ℝ) (by simp) hjle
  dsimp [f] at hmvt
  have hsub :
      -(j + 1 : ℝ) ^ (-α) - -(j : ℝ) ^ (-α) =
        (j : ℝ) ^ (-α) - (j + 1 : ℝ) ^ (-α) := by
    ring
  have hstep : ((j + 1 : ℝ) - (j : ℝ)) = 1 := by norm_num
  rw [hsub, hstep, mul_one] at hmvt
  exact hmvt

/-- The gap `C j^{-α} - C (j+1)^{-α}` of the power profile is at most `α C j^{-α-1}`. -/
theorem rhoBoundPowerProfile_gap_upper
    {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C) {j : ℕ} (hj : 1 ≤ j) :
    rhoBoundPowerProfile α C j - rhoBoundPowerProfile α C (j + 1) ≤
      α * C * (j : ℝ) ^ (-α - 1) := by
  have hdiff := rpow_neg_sub_succ_le hα hj
  have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by norm_num
  unfold rhoBoundPowerProfile
  rw [hcast]
  calc
    C * (j : ℝ) ^ (-α) - C * ((j : ℝ) + 1) ^ (-α)
        = C * ((j : ℝ) ^ (-α) - ((j : ℝ) + 1) ^ (-α)) := by ring
    _ ≤ C * (α * (j : ℝ) ^ (-α - 1)) :=
      mul_le_mul_of_nonneg_left hdiff hC
    _ = α * C * (j : ℝ) ^ (-α - 1) := by ring

/--
If `2α 2^{α+1} ≤ C^{1/α}`, the profile gap `C j^{-α} - C (j+1)^{-α}` is at most
`(1/2) (C (j+1)^{-α})^{1 + 1/α}`.
-/
theorem rhoBoundPowerProfile_gap_le_next_power
    {α C : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hCroot : 2 * α * (2 : ℝ) ^ (α + 1) ≤ C ^ (1 / α))
    {j : ℕ} (hj : 1 ≤ j) :
    rhoBoundPowerProfile α C j - rhoBoundPowerProfile α C (j + 1) ≤
      (1 / 2 : ℝ) * (rhoBoundPowerProfile α C (j + 1)) ^ (1 + 1 / α) := by
  have hgap := rhoBoundPowerProfile_gap_upper hα hC.le hj
  have hjpos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hj1pos : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
  have hj1le2j : ((j + 1 : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by
    have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    norm_num
    linarith
  have hexp_pos : 0 < α + 1 := by linarith
  have hpow_j1_pos : 0 < ((j + 1 : ℕ) : ℝ) ^ (α + 1) :=
    Real.rpow_pos_of_pos hj1pos (α + 1)
  have hpow_j1_lower :
      ((j + 1 : ℕ) : ℝ) ^ (-α - 1) ≥
        (2 : ℝ) ^ (-α - 1) * (j : ℝ) ^ (-α - 1) := by
    have hbase :
        ((j + 1 : ℕ) : ℝ) ^ (α + 1) ≤ ((2 : ℝ) * (j : ℝ)) ^ (α + 1) :=
      Real.rpow_le_rpow hj1pos.le hj1le2j hexp_pos.le
    have hneg :
        ((2 : ℝ) * (j : ℝ)) ^ (-(α + 1)) ≤
          ((j + 1 : ℕ) : ℝ) ^ (-(α + 1)) := by
      rw [Real.rpow_neg hj1pos.le, Real.rpow_neg (mul_pos (by norm_num) hjpos).le]
      simpa [one_div] using one_div_le_one_div_of_le hpow_j1_pos hbase
    have hmul_decomp :
        ((2 : ℝ) * (j : ℝ)) ^ (-(α + 1)) =
          (2 : ℝ) ^ (-(α + 1)) * (j : ℝ) ^ (-(α + 1)) := by
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hjpos.le]
    rw [hmul_decomp] at hneg
    have hrewrite_j1 :
        ((j + 1 : ℕ) : ℝ) ^ (-α - 1) =
          ((j + 1 : ℕ) : ℝ) ^ (-(α + 1)) := by ring_nf
    have hrewrite_2 : (2 : ℝ) ^ (-α - 1) = (2 : ℝ) ^ (-(α + 1)) := by
      ring_nf
    have hrewrite_j : (j : ℝ) ^ (-α - 1) = (j : ℝ) ^ (-(α + 1)) := by
      ring_nf
    rw [hrewrite_j1, hrewrite_2, hrewrite_j]
    exact hneg
  have hcoeff :
      α ≤ (1 / 2 : ℝ) * C ^ (1 / α) * (2 : ℝ) ^ (-α - 1) := by
    have hApos : 0 < (2 : ℝ) ^ (α + 1) :=
      Real.rpow_pos_of_pos (by norm_num) (α + 1)
    have hneg : (2 : ℝ) ^ (-α - 1) = ((2 : ℝ) ^ (α + 1))⁻¹ := by
      have hs : -α - 1 = -(α + 1) := by ring
      rw [hs, Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
    rw [hneg]
    rw [← div_eq_mul_inv]
    rw [le_div_iff₀ hApos]
    nlinarith
  have hjneg_nonneg : 0 ≤ (j : ℝ) ^ (-α - 1) := Real.rpow_nonneg hjpos.le _
  have hcoef_mul :
      α * C * (j : ℝ) ^ (-α - 1) ≤
        ((1 / 2 : ℝ) * C ^ (1 / α) * (2 : ℝ) ^ (-α - 1)) *
          C * (j : ℝ) ^ (-α - 1) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoeff hC.le) hjneg_nonneg
  have hCpow : C ^ (1 + 1 / α) = C * C ^ (1 / α) := by
    rw [Real.rpow_add hC]
    rw [Real.rpow_one]
  have hprofile_pow :
      (rhoBoundPowerProfile α C (j + 1)) ^ (1 + 1 / α) =
        C ^ (1 + 1 / α) * (((j + 1 : ℕ) : ℝ) ^ (-α - 1)) := by
    unfold rhoBoundPowerProfile
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg hj1pos.le (-α))]
    congr 1
    rw [← Real.rpow_mul hj1pos.le]
    congr 1
    field_simp [hα.ne']
    ring
  have hlower :
      C ^ (1 + 1 / α) * (((j + 1 : ℕ) : ℝ) ^ (-α - 1)) ≥
        C ^ (1 + 1 / α) *
          ((2 : ℝ) ^ (-α - 1) * (j : ℝ) ^ (-α - 1)) := by
    exact mul_le_mul_of_nonneg_left hpow_j1_lower (Real.rpow_nonneg hC.le _)
  have hnext :
      α * C * (j : ℝ) ^ (-α - 1) ≤
        (1 / 2 : ℝ) * (rhoBoundPowerProfile α C (j + 1)) ^ (1 + 1 / α) := by
    rw [hprofile_pow]
    calc
      α * C * (j : ℝ) ^ (-α - 1)
          ≤ ((1 / 2 : ℝ) * C ^ (1 / α) * (2 : ℝ) ^ (-α - 1)) *
              C * (j : ℝ) ^ (-α - 1) := hcoef_mul
      _ = (1 / 2 : ℝ) *
          (C ^ (1 + 1 / α) * ((2 : ℝ) ^ (-α - 1) * (j : ℝ) ^ (-α - 1))) := by
        rw [hCpow]
        ring
      _ ≤ (1 / 2 : ℝ) *
          (C ^ (1 + 1 / α) * (((j + 1 : ℕ) : ℝ) ^ (-α - 1))) := by
        exact mul_le_mul_of_nonneg_left hlower (by norm_num)
  exact hgap.trans hnext

/--
If the profile gap at `j` is at most `(1/2) P_{j+1}^{1 + 1/α}` (with `P_j = C j^{-α}`), then
`rhoBoundRecurrenceDrop α x ≤ P_{j+1}` for every `x ∈ [0, P_j]`.
-/
theorem rhoBoundRecurrenceDrop_le_next_powerProfile
    {α C x : ℝ} (hα : 0 < α) (hC : 0 < C)
    {j : ℕ} (hj : 1 ≤ j)
    (hgap :
      rhoBoundPowerProfile α C j - rhoBoundPowerProfile α C (j + 1) ≤
        (1 / 2 : ℝ) * (rhoBoundPowerProfile α C (j + 1)) ^ (1 + 1 / α))
    (hx0 : 0 ≤ x) (hxle : x ≤ rhoBoundPowerProfile α C j) :
    rhoBoundRecurrenceDrop α x ≤ rhoBoundPowerProfile α C (j + 1) := by
  by_cases hxnext : x ≤ rhoBoundPowerProfile α C (j + 1)
  · exact (rhoBoundRecurrenceDrop_le_self hx0).trans hxnext
  · push Not at hxnext
    let Pnext := rhoBoundPowerProfile α C (j + 1)
    let Pj := rhoBoundPowerProfile α C j
    have hPnext_pos : 0 < Pnext := by
      dsimp [Pnext, rhoBoundPowerProfile]
      positivity
    have hxpos : 0 < x := lt_of_lt_of_le hPnext_pos hxnext.le
    have hexp_pos : 0 < 1 + 1 / α := by positivity
    have hpow_le : Pnext ^ (1 + 1 / α) ≤ x ^ (1 + 1 / α) :=
      Real.rpow_le_rpow hPnext_pos.le hxnext.le hexp_pos.le
    rw [rhoBoundRecurrenceDrop_eq_sub_power (α := α) (x := x) hxpos]
    have hmain : x - (1 / 2 : ℝ) * x ^ (1 + 1 / α) ≤ Pnext := by
      have hgap' : Pj - Pnext ≤ (1 / 2 : ℝ) * Pnext ^ (1 + 1 / α) := hgap
      have hxle' : x ≤ Pj := hxle
      nlinarith
    exact hmain

/--
Power-law form of Mossel's Lemma 5.4. For every exponent `0 < α < (1 - ρ²) / ρ²` there are
`C > 0` and `N` such that the recursive Gaussian threshold sequence satisfies
`B_j ≤ C j^{-α}` for all `j ≥ N`.
-/
theorem rhoBoundSequence_powerProfile_eventually
    {ρ μ α : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hμ : 0 < μ ∧ μ < 1) (hα : 0 < α)
    (hαlt : α < (1 - ρ ^ (2 : ℕ)) / ρ ^ (2 : ℕ)) :
    ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧
      ∀ j : ℕ, N ≤ j → rhoBoundSequence ρ μ j ≤ rhoBoundPowerProfile α C j := by
  rcases rhoBoundSequence_recurrenceDrop_eventually hρ hμ hα hαlt with ⟨Ndrop, hdrop⟩
  let N := max Ndrop 1
  let A := 2 * α * (2 : ℝ) ^ (α + 1)
  have hpow_tend : Tendsto (fun C : ℝ => C ^ (1 / α)) atTop atTop :=
    tendsto_rpow_atTop (by positivity)
  rcases Filter.eventually_atTop.1 (hpow_tend.eventually_ge_atTop A) with
    ⟨Croot0, hCroot0⟩
  let C := max 1 (max Croot0 ((N : ℝ) ^ α))
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hCroot0_le : Croot0 ≤ C := le_trans (le_max_left _ _) (le_max_right 1 _)
  have hCroot : A ≤ C ^ (1 / α) := hCroot0 C hCroot0_le
  have hN_ge_drop : Ndrop ≤ N := le_max_left Ndrop 1
  have hN_ge_one_nat : 1 ≤ N := le_max_right Ndrop 1
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN_ge_one_nat
  have hC_ge_Npow : (N : ℝ) ^ α ≤ C :=
    le_trans (le_max_right _ _) (le_max_right 1 _)
  have hbase_profile_ge_one : 1 ≤ rhoBoundPowerProfile α C N := by
    have hnonneg : 0 ≤ (N : ℝ) ^ (-α) := Real.rpow_nonneg hNpos.le _
    have hmul := mul_le_mul_of_nonneg_right hC_ge_Npow hnonneg
    have hprod : (N : ℝ) ^ α * (N : ℝ) ^ (-α) = 1 := by
      rw [Real.rpow_neg hNpos.le]
      rw [← div_eq_mul_inv]
      rw [div_self]
      exact (Real.rpow_pos_of_pos hNpos α).ne'
    unfold rhoBoundPowerProfile
    rw [hprod] at hmul
    exact hmul
  have hBbase : rhoBoundSequence ρ μ N ≤ rhoBoundPowerProfile α C N := by
    have hB_le_one :=
      (rhoBoundSequence_mem_Icc hρ ⟨le_of_lt hμ.1, le_of_lt hμ.2⟩ N).2
    exact hB_le_one.trans hbase_profile_ge_one
  have hstep :
      ∀ j : ℕ, N ≤ j →
        rhoBoundSequence ρ μ (j + 1) ≤
          rhoBoundRecurrenceDrop α (rhoBoundSequence ρ μ j) := by
    intro j hj
    exact hdrop j (le_trans hN_ge_drop hj)
  have hprofile :
      ∀ j : ℕ, N ≤ j →
        rhoBoundSequence ρ μ j ≤ rhoBoundPowerProfile α C j →
          rhoBoundRecurrenceDrop α (rhoBoundSequence ρ μ j) ≤
            rhoBoundPowerProfile α C (j + 1) := by
    intro j hj hBj
    have hj1 : 1 ≤ j := le_trans hN_ge_one_nat hj
    have hgap := rhoBoundPowerProfile_gap_le_next_power hα hCpos hCroot hj1
    have hx0 := (rhoBoundSequence_mem_Icc hρ ⟨le_of_lt hμ.1, le_of_lt hμ.2⟩ j).1
    exact rhoBoundRecurrenceDrop_le_next_powerProfile hα hCpos hj1 hgap hx0 hBj
  refine ⟨C, N, hCpos, ?_⟩
  exact rhoBoundSequence_powerProfile_bound_of_recurrenceDrop hBbase hstep hprofile

/--
Asymptotic form of Mossel's Lemma 5.4.

This is the formal big-O reading of the paper's display
`B_k ≤ k^{(ρ^2 - 1) / ρ^2 + o(1)}`: for every exponent strictly below the
sharp value `(1 - ρ^2) / ρ^2`, the recursive threshold sequence is
eventually bounded by a constant multiple of `j^{-α}`.
-/
theorem rhoBoundSequence_isBigO_rpow_neg
    {ρ μ α : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hμ : 0 < μ ∧ μ < 1) (hα : 0 < α)
    (hαlt : α < (1 - ρ ^ (2 : ℕ)) / ρ ^ (2 : ℕ)) :
    (fun j : ℕ => rhoBoundSequence ρ μ j) =O[atTop]
      (fun j : ℕ => (j : ℝ) ^ (-α)) := by
  rcases rhoBoundSequence_powerProfile_eventually hρ hμ hα hαlt with
    ⟨C, N, hCpos, hbound⟩
  refine IsBigO.of_bound C ?_
  refine Filter.eventually_atTop.2 ⟨max N 1, ?_⟩
  intro j hj
  have hN : N ≤ j := (Nat.le_max_left N 1).trans hj
  have hseq_nonneg :
      0 ≤ rhoBoundSequence ρ μ j :=
    (rhoBoundSequence_mem_Icc hρ ⟨le_of_lt hμ.1, le_of_lt hμ.2⟩ j).1
  have hpow_nonneg : 0 ≤ (j : ℝ) ^ (-α) :=
    Real.rpow_nonneg (Nat.cast_nonneg j) _
  have hj := hbound j hN
  unfold rhoBoundPowerProfile at hj
  calc
    ‖rhoBoundSequence ρ μ j‖ = rhoBoundSequence ρ μ j := by
      simp [Real.norm_eq_abs, abs_of_nonneg hseq_nonneg]
    _ ≤ C * (j : ℝ) ^ (-α) := hj
    _ = C * ‖(j : ℝ) ^ (-α)‖ := by
      simp [Real.norm_eq_abs, abs_of_nonneg hpow_nonneg]

end

end Invariance.Mossel
