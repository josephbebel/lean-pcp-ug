import Invariance.Mossel.GaussianThreshold.Defs
import Gaussian.RobustBorell.Assembly.DegenerateSlopeExclusion

/-!
# Sheppard's formula for the balanced Gaussian thresholds

The social-choice applications in Mossel, *Gaussian bounds for noise correlation of functions*,
use the closed forms `StabThrmax(ρ; 1/2, 1/2) = 1/4 + arcsin ρ / (2π)` and
`StabThrmin(ρ; 1/2, 1/2) = 1/4 - arcsin ρ / (2π)` for `-1 < ρ < 1`. This file derives both from
Sheppard's formula
for Borell's function, `borellJ_half_half_eq_half_sub_arccos_div_two_pi`.
-/

namespace Invariance.Mossel

noncomputable section

namespace FiniteProbabilityMass
open Gaussian

/-- Sheppard's formula for the balanced two-function upper threshold. -/
theorem stabThrMax₂_half_half_eq_quarter_add_arcsin
    {ρ : ℝ} (hρ : -1 < ρ ∧ ρ < 1) :
    stabThrMax₂ ρ (1 / 2) (1 / 2) =
      (1 / 4 : ℝ) + Real.arcsin ρ / (2 * Real.pi) := by
  have hJ :=
    Gaussian.RobustBorell.BorellTexUniform.borellJ_half_half_eq_half_sub_arccos_div_two_pi
      (ρ := ρ) hρ
  have h_arccos : Real.arccos ρ = Real.pi / 2 - Real.arcsin ρ :=
    Real.arccos_eq_pi_div_two_sub_arcsin ρ
  rw [stabThrMax₂, hJ, h_arccos]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hπ]
  ring

/-- Sheppard's formula for the balanced two-function lower threshold. -/
theorem stabThrMin₂_half_half_eq_quarter_sub_arcsin
    {ρ : ℝ} (hρ : -1 < ρ ∧ ρ < 1) :
    stabThrMin₂ ρ (1 / 2) (1 / 2) =
      (1 / 4 : ℝ) - Real.arcsin ρ / (2 * Real.pi) := by
  rw [stabThrMin₂]
  have hmax :
      borellJ (1 / 2) (1 - 1 / 2) ρ =
        (1 / 4 : ℝ) + Real.arcsin ρ / (2 * Real.pi) := by
    have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by
      norm_num
    rw [hhalf]
    simpa [stabThrMax₂] using
      stabThrMax₂_half_half_eq_quarter_add_arcsin (ρ := ρ) hρ
  rw [hmax]
  ring

end FiniteProbabilityMass

end

end Invariance.Mossel
