import Gaussian.Borell.RtDeriv.ArithmeticBounds
import Gaussian.Borell.RtDeriv.MomentBounds
import Gaussian.Borell.RtDeriv.OUGradientBounds
import Gaussian.Borell.RtDeriv.IntegrandBounds
import Gaussian.OU.Parameters
import Gaussian.Borell.BivariateIBP.Measurability

/-!
# Continuity of `v_t`

`v_t = Φ⁻¹ ∘ P_t f` is continuous for every `C¹`, measurable `f` with values in `(0, 1)`, where
`P_t` is the Ornstein–Uhlenbeck semigroup and `Φ⁻¹` the standard normal quantile function.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory OUParameterHelpers

variable {n r : ℕ}

open Classical

/-- `v_t = Φ⁻¹ ∘ P_t f` is continuous when `f` is `C¹`, measurable and `(0, 1)`-valued.

`P_t f` is continuous (`ornsteinUhlenbeck'_continuous_poly`, since a bounded `f` has polynomial
growth) and takes values in `(0, 1)`, where `Φ⁻¹` is continuous. -/
lemma v_t_continuous {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t : ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hf_smooth : ContDiff ℝ 1 f)
    (hf_meas : Measurable f) :
    Continuous (v_t t f) := by
  unfold v_t v_t'
  -- Step 1: `P_t f` is continuous (a bounded function has polynomial growth)
  have hf_bound : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖^m) := by
    use 1, 0, one_pos, le_refl 0
    intro y
    simp only [Real.rpow_zero]
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hf y).1, (hf y).2]
  have hPt_cont : Continuous (ornsteinUhlenbeck' n t f) :=
    ornsteinUhlenbeck'_continuous_poly t f hf_smooth.continuous hf_bound
  -- Step 2: `P_t f` maps into `(0, 1)`
  have hPt_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo 0 1 := fun x => by
    constructor
    · exact ornsteinUhlenbeck'_pos (fun y => (hf_interior y).1) (fun y => (hf y).2) hf_meas
    · exact ornsteinUhlenbeck'_lt_one (fun y => (hf_interior y).2) (fun y => (hf y).1) hf_meas
  -- Step 3: compose with `stdNormalQuantile`, which is continuous on `(0, 1)`
  apply ContinuousOn.comp_continuous stdNormalQuantile_continuousOn hPt_cont
  intro x
  exact hPt_interior x


end Gaussian
