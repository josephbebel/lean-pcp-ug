import UniqueGames.ConstantRegime.InfluenceList.TwoEndpoint.TailProfileTensorization
import UniqueGames.LongCodeMOO.Smoothed.InfluenceTailProfile

/-!
# UniqueGames.ConstantRegime.InfluenceList.TwoEndpoint.TailProfileParameters

Parameter choices for the tail-profile tensorization route.

The tensorized replacement error has the form

`C * (2 * sqrt τ + 2 * sqrt Rtail)`.

This file records the finite arithmetic needed to make that term smaller than
a requested local error, together with the uniform high-degree cutoff for the
long-code tail budget.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/--
If the no-common threshold and total high-degree tail are both at most
`(ε / (4C))^2`, then the tail-profile tensorization error is at most `ε`.
-/
theorem tailProfileTensorError_le_epsilon_of_tau_Rtail_le
    {C τ Rtail ε : ℝ}
    (hC_nonneg : 0 ≤ C)
    (hε_nonneg : 0 ≤ ε)
    (hscale_pos : 0 < 4 * C)
    (hτ : τ ≤ (ε / (4 * C)) ^ (2 : ℕ))
    (hRtail : Rtail ≤ (ε / (4 * C)) ^ (2 : ℕ)) :
    C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) ≤ ε := by
  have htarget_nonneg : 0 ≤ ε / (4 * C) :=
    div_nonneg hε_nonneg hscale_pos.le
  have hsqrtτ : Real.sqrt τ ≤ ε / (4 * C) := by
    rw [Real.sqrt_le_iff]
    exact ⟨htarget_nonneg, hτ⟩
  have hsqrt_tail : Real.sqrt Rtail ≤ ε / (4 * C) := by
    rw [Real.sqrt_le_iff]
    exact ⟨htarget_nonneg, hRtail⟩
  have hsum :
      2 * Real.sqrt τ + 2 * Real.sqrt Rtail
        ≤ 4 * (ε / (4 * C)) := by
    nlinarith
  have hmul :
      C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail)
        ≤ C * (4 * (ε / (4 * C))) :=
    mul_le_mul_of_nonneg_left hsum hC_nonneg
  have hC_pos : 0 < C := by nlinarith
  have hC_ne : C ≠ 0 := ne_of_gt hC_pos
  calc
    C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail)
        ≤ C * (4 * (ε / (4 * C))) := hmul
    _ = ε := by
          field_simp [hC_ne]

/--
Choose a no-common threshold, total tail allowance, and degree cutoff so the
tail-profile tensorization error is below `ε`, uniformly in the long-code
dimension.
-/
theorem exists_tau_Rtail_degree_for_tailProfileTensorError
    {ρ C ε : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hC_pos : 0 < C) (hε : 0 < ε) :
    ∃ τ : ℝ, ∃ Rtail : ℝ, ∃ d : ℕ,
      0 < τ ∧
      0 < Rtail ∧
      (∀ R : ℕ, 2 * longCodeDegreeTailBudget ρ d R ≤ Rtail) ∧
      C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) ≤ ε := by
  let η : ℝ := (ε / (4 * C)) ^ (2 : ℕ)
  have hscale_pos : 0 < 4 * C := by positivity
  have hη_pos : 0 < η := by
    unfold η
    positivity
  rcases exists_degree_for_two_longCodeDegreeTailBudget_le
      hρ0 hρ1 hη_pos with
    ⟨d, hd⟩
  refine ⟨η, η, d, hη_pos, hη_pos, hd, ?_⟩
  exact tailProfileTensorError_le_epsilon_of_tau_Rtail_le
    (le_of_lt hC_pos) (le_of_lt hε) hscale_pos (le_refl η) (le_refl η)

end

end UniqueGames.ConstantRegime
