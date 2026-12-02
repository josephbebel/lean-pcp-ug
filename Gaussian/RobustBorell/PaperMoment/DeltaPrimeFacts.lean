import Gaussian.RobustBorell.PaperMoment.BranchBounds

/-!
# Positivity of the Section 6 times, `Δ` and `δ'`

Elementary facts about the Section 6 quantities of Mossel–Neeman, *Robust optimality of Gaussian
noise stability*, in the set case `η = 0`: the base time `t₀ = -log θ` is positive for
`0 < θ < 1`, the top time satisfies `t₁ - t₀ = ε t₀`, and the transferred deficit
`Δ = section6_paperDelta ε θ X 0` and `δ' = section6_paperMomentDeltaPrimeKmin ...` are
nonnegative when `X ≥ 0`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

namespace BorellTexUniform

namespace WitnessPower

lemma baseTime_pos_of_theta
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    0 < section6_paperBaseTime θ := by
  have hlog : Real.log θ < 0 := by
    have : Real.log θ < Real.log 1 := Real.log_lt_log hθ hθ1
    simpa using (this.trans_eq (by simp))
  simpa [section6_paperBaseTime] using (neg_pos.2 hlog)

lemma section6_paperTopTime_sub_baseTime
    {ε θ : ℝ} :
    section6_paperTopTime ε θ - section6_paperBaseTime θ = ε * section6_paperBaseTime θ := by
  simp [section6_paperTopTime, section6_paperBaseTime]
  ring

lemma section6_paperDelta_nonneg
    {ε θ X : ℝ}
    (hε : 0 < ε)
    (hθ : 0 < θ) (hθ1 : θ < 1)
    (hX0 : 0 ≤ X) :
    0 ≤ section6_paperDelta ε θ X 0 := by
  unfold section6_paperDelta
  have htBase_pos : 0 < section6_paperBaseTime θ := baseTime_pos_of_theta hθ hθ1
  simp [section6_paperTopTime_sub_baseTime, div_nonneg hX0 (mul_pos hε htBase_pos).le]

lemma section6_paperMomentDeltaPrimeKmin_nonneg
    {ε θ X r : ℝ}
    (hε : 0 < ε)
    (hθ : 0 < θ) (hθ1 : θ < 1)
    (hX0 : 0 ≤ X) :
    0 ≤ section6_paperMomentDeltaPrimeKmin θ r (section6_paperBaseTime θ) 0
        (section6_paperDelta ε θ X 0) := by
  unfold section6_paperMomentDeltaPrimeKmin
  refine Real.rpow_nonneg ?_ _
  have hK_pos :
      0 < section6_K_paperMoment_simplified_lower θ r (section6_paperBaseTime θ)
        (((1 / 2 : ℝ) - (0 : ℝ)) ^ 2) := by
    exact section6_K_paperMoment_simplified_lower_pos (ρ := θ) (r := r)
      (tLeft := section6_paperBaseTime θ) (Vmin := (((1 / 2 : ℝ) - (0 : ℝ)) ^ 2))
      ⟨hθ, hθ1⟩ (by norm_num)
  exact div_nonneg (section6_paperDelta_nonneg hε hθ hθ1 hX0) hK_pos.le

end WitnessPower

end BorellTexUniform

end

end Gaussian.RobustBorell
