import Mathlib.Analysis.SpecificLimits.Normed
import UniqueGames.ConstantRegime.InfluenceList.TailAware.Increment

/-!
# Exact parameter choices for the tail-aware Doob route

The corrected Rao/Doob route uses the last-support high-degree tail scale
`2 * ρ^(d+1)`, rather than the older degree-counting budget
`2 * longCodeDegreeTailBudget ρ d R`.  This file isolates the scalar
parameter arithmetic needed by that route.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem tailAwareDoobConstant_pos_of_nonneg {K : ℝ} (hK : 0 ≤ K) :
    0 < tailAwareDoobConstant K := by
  unfold tailAwareDoobConstant
  nlinarith

/--
If both the no-common threshold and the total high-degree tail are at most
`(ε / (2D))^2`, then the tail-aware tensor error
`D * (sqrt τ + sqrt Rtail)` is at most `ε`.
-/
theorem tailAwareTensorError_le_epsilon_of_tau_Rtail_le
    {D τ Rtail ε : ℝ}
    (hD_nonneg : 0 ≤ D)
    (hε_nonneg : 0 ≤ ε)
    (hscale_pos : 0 < 2 * D)
    (hτ : τ ≤ (ε / (2 * D)) ^ (2 : ℕ))
    (hRtail : Rtail ≤ (ε / (2 * D)) ^ (2 : ℕ)) :
    D * (Real.sqrt τ + Real.sqrt Rtail) ≤ ε := by
  have htarget_nonneg : 0 ≤ ε / (2 * D) :=
    div_nonneg hε_nonneg hscale_pos.le
  have hsqrtτ : Real.sqrt τ ≤ ε / (2 * D) := by
    rw [Real.sqrt_le_iff]
    exact ⟨htarget_nonneg, hτ⟩
  have hsqrt_tail : Real.sqrt Rtail ≤ ε / (2 * D) := by
    rw [Real.sqrt_le_iff]
    exact ⟨htarget_nonneg, hRtail⟩
  have hsum :
      Real.sqrt τ + Real.sqrt Rtail ≤ 2 * (ε / (2 * D)) := by
    nlinarith
  have hmul :
      D * (Real.sqrt τ + Real.sqrt Rtail)
        ≤ D * (2 * (ε / (2 * D))) :=
    mul_le_mul_of_nonneg_left hsum hD_nonneg
  have hD_pos : 0 < D := by nlinarith
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  calc
    D * (Real.sqrt τ + Real.sqrt Rtail)
        ≤ D * (2 * (ε / (2 * D))) := hmul
    _ = ε := by
          field_simp [hD_ne]

/--
For `0 ≤ ρ < 1`, choose a degree cutoff making the exact two-endpoint
last-support tail scale `2 * ρ^(d+1)` smaller than a requested allowance.
-/
theorem exists_degree_for_two_pow_succ_le
    {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : 0 < ε) :
    ∃ d : ℕ, 2 * ρ ^ (d + 1) ≤ ε := by
  have hhalf : 0 < ε / 2 := by linarith
  have ht :
      Filter.Tendsto (fun n : ℕ => ρ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  have hsmall : ∀ᶠ n : ℕ in Filter.atTop, ρ ^ n < ε / 2 :=
    ht (Iio_mem_nhds hhalf)
  rcases Filter.eventually_atTop.1 hsmall with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  have hN' : ρ ^ (N + 1) < ε / 2 :=
    hN (N + 1) (Nat.le_succ N)
  linarith

/--
Choose `τ`, an exact high-degree tail allowance, and a degree cutoff for the
tail-aware tensorized Doob estimate.  The tail allowance is also forced below
`1`, which is the hypothesis used when absorbing the linear tail term into
`sqrt Rtail`.
-/
theorem exists_tau_Rtail_degree_for_tailAwareExactTensorError
    {ρ C K ε : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hC : 0 < C) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ τ : ℝ, ∃ Rtail : ℝ, ∃ d : ℕ,
      0 < τ ∧
      0 < Rtail ∧
      Rtail ≤ 1 ∧
      2 * ρ ^ (d + 1) ≤ Rtail ∧
      C * tailAwareDoobConstant K * (Real.sqrt τ + Real.sqrt Rtail) ≤ ε := by
  let D : ℝ := C * tailAwareDoobConstant K
  have htail_const_pos : 0 < tailAwareDoobConstant K :=
    tailAwareDoobConstant_pos_of_nonneg hK
  have hD_pos : 0 < D := by
    dsimp [D]
    positivity
  have hD_nonneg : 0 ≤ D := le_of_lt hD_pos
  have hscale_pos : 0 < 2 * D := by positivity
  let η0 : ℝ := (ε / (2 * D)) ^ (2 : ℕ)
  let η : ℝ := min 1 η0
  have hη0_pos : 0 < η0 := by
    dsimp [η0]
    positivity
  have hη_pos : 0 < η := by
    dsimp [η]
    exact lt_min (by norm_num) hη0_pos
  have hη_le_one : η ≤ 1 := by
    dsimp [η]
    exact min_le_left _ _
  have hη_le_η0 : η ≤ η0 := by
    dsimp [η]
    exact min_le_right _ _
  rcases exists_degree_for_two_pow_succ_le hρ0 hρ1 hη_pos with ⟨d, hd⟩
  refine ⟨η, η, d, hη_pos, hη_pos, hη_le_one, hd, ?_⟩
  have hmain :
      D * (Real.sqrt η + Real.sqrt η) ≤ ε :=
    tailAwareTensorError_le_epsilon_of_tau_Rtail_le
      hD_nonneg (le_of_lt hε) hscale_pos hη_le_η0 hη_le_η0
  simpa [D] using hmain

end

end UniqueGames.ConstantRegime
