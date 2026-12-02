import Gaussian.RobustBorell.PaperMoment.SetWitness.Defs
import Gaussian.RobustBorell.PaperMoment.SetWitness.Lower
import Gaussian.RobustBorell.PaperMoment.SetWitness.Quantities
import Gaussian.RobustBorell.PaperMoment.SetWitness.Bridge
import Gaussian.RobustBorell.PaperMoment.WindowBounds
import Gaussian.RobustBorell.TimeReversal.WindowBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Elementary bounds on `r(θ)` and the correlation window

Elementary inequalities used to bound the Section 6 witnesses of Mossel–Neeman, *Robust
optimality of Gaussian noise stability*, on the change-of-correlation window
`θ ∈ [sin(ε/2), sin ε]`:

* lower bounds `1 - 6θ² ≤ r(θ)` and `1/2 ≤ r(θ)` for `r(θ) = section6_paperR θ`, which has the
  closed form `(1 - θ²) / (1 + 5θ²)`;
* the exponent inequality `1 - 4ε ≤ r(θ) / (1 + ε)` for `0 < θ ≤ ε < 1/4`;
* the facts `0 < θ < 1` and `θ ≤ ε` for `θ` in the window.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

namespace BorellTexUniform

/-!
## Lower bounds for `section6_paperR`

On the correlation window `r = section6_paperR θ` is close to `1`. The closed form
`r = (1 - θ^2) / (1 + 5 θ^2)` gives the bounds after clearing denominators.
-/

lemma paperR_ge_one_sub_six_mul_sq
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    1 - 6 * θ ^ 2 ≤ section6_paperR θ := by
  have hR :
      section6_paperR θ = (1 - θ ^ 2) / (1 + 5 * θ ^ 2) :=
    paperR_eq_one_sub_sq_div_one_add_five_sq (hρ := hθ) (hρ1 := hθ1)
  -- With `u = θ²`, `(1 - u) / (1 + 5u) ≥ 1 - 6u` after clearing denominators.
  have hden_pos : 0 < (1 + 5 * θ ^ 2 : ℝ) := by nlinarith
  have hineq :
      (1 - 6 * θ ^ 2) ≤ (1 - θ ^ 2) / (1 + 5 * θ ^ 2) := by
    have hmul :
        (1 - 6 * θ ^ 2) * (1 + 5 * θ ^ 2) ≤ (1 - θ ^ 2) := by
      nlinarith
    exact (le_div_iff₀ hden_pos).2 hmul
  simpa [hR] using hineq

lemma paperR_ge_half
    {θ : ℝ} (hθ : 0 < θ) (hθsq : θ ^ 2 ≤ (1 / 7 : ℝ)) :
    (1 / 2 : ℝ) ≤ section6_paperR θ := by
  have hθ1 : θ < 1 := by
    have : θ ^ 2 < 1 := lt_of_le_of_lt hθsq (by norm_num)
    nlinarith
  have hR :
      section6_paperR θ = (1 - θ ^ 2) / (1 + 5 * θ ^ 2) :=
    paperR_eq_one_sub_sq_div_one_add_five_sq (hρ := hθ) (hρ1 := hθ1)
  have hden_pos : 0 < (1 + 5 * θ ^ 2 : ℝ) := by nlinarith
  have hineq :
      (1 / 2 : ℝ) ≤ (1 - θ ^ 2) / (1 + 5 * θ ^ 2) := by
    have hmul : (1 / 2 : ℝ) * (1 + 5 * θ ^ 2) ≤ (1 - θ ^ 2) := by
      nlinarith
    exact (le_div_iff₀ hden_pos).2 hmul
  simpa [hR] using hineq

/-!
## An exponent inequality for the final power law

The final power law has exponent `1/4 - ε`. The time-reversal bound involves `r / (1 + α)`; with
the choice `α := ε` the lemma below bounds it below by `1 - 4ε`.
-/

lemma paperR_div_one_add_eps_ge_one_sub_four_eps_of_sq_le
    {ε θ : ℝ} (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ))
    (hθ : 0 < θ) (hθle : θ ≤ ε) :
    (1 - 4 * ε : ℝ) ≤ section6_paperR θ / (1 + ε) := by
  have hθ1 : θ < 1 := by
    have : θ ≤ (1 / 4 : ℝ) := le_trans hθle (le_of_lt hε_lt)
    linarith
  have hR1 :
      (1 - 6 * ε ^ 2 : ℝ) ≤ section6_paperR θ := by
    have hR :
        1 - 6 * θ ^ 2 ≤ section6_paperR θ :=
      paperR_ge_one_sub_six_mul_sq (θ := θ) hθ hθ1
    have hsq : θ ^ 2 ≤ ε ^ 2 := by nlinarith
    have hlin : (1 - 6 * ε ^ 2 : ℝ) ≤ 1 - 6 * θ ^ 2 := by nlinarith
    exact le_trans hlin hR
  have hden_pos : 0 < (1 + ε : ℝ) := by linarith
  have hgoal :
      (1 - 4 * ε : ℝ) ≤ (1 - 6 * ε ^ 2) / (1 + ε) := by
    -- `1 - 6ε^2 ≥ (1 - 4ε)(1 + ε) = 1 - 3ε - 4ε^2` for `ε ≤ 3/2`.
    have : (1 - 4 * ε : ℝ) * (1 + ε) ≤ (1 - 6 * ε ^ 2) := by
      nlinarith
    exact (le_div_iff₀ hden_pos).2 this
  have hstep :
      (1 - 6 * ε ^ 2 : ℝ) / (1 + ε) ≤ section6_paperR θ / (1 + ε) := by
    exact div_le_div_of_nonneg_right hR1 (by linarith [hε])
  exact le_trans hgoal hstep

/-!
## The correlation window `θ ∈ [sin(ε/2), sin ε]`

The power bounds on the Section 6 witnesses (`εcloseTR` and `εsmallS`, of the form
`C(ε) * X^(1/2 - 2ε)` with `X := δ / sqrt(1 - ρ)`) are proved for `θ` in the compact window
`[sin(ε/2), sin ε]`, in `Gaussian.RobustBorell.PaperMoment.Witness.PowerBounds`. This section
records the elementary facts about the window they use: `0 < θ < 1`, `θ ≤ ε`, and `1/2 ≤ r(θ)`
when `θ ≤ 1/4`.
-/

namespace WitnessPower

lemma theta_pos_of_mem_window
    {ε θ : ℝ}
    (hε : 0 < ε) (hε_lt_piDiv2 : ε < Real.pi / 2)
    (hθ : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε)) :
    0 < θ := by
  have hsin_pos : 0 < Real.sin (ε / 2) := by
    have hε2 : 0 < ε / 2 := by linarith
    have hε2_lt_pi : ε / 2 < Real.pi := by
      have : ε / 2 < Real.pi / 2 := by nlinarith [hε_lt_piDiv2]
      exact lt_of_lt_of_le this (by nlinarith [Real.pi_pos])
    exact Real.sin_pos_of_pos_of_lt_pi hε2 hε2_lt_pi
  exact lt_of_lt_of_le hsin_pos hθ.1

lemma theta_lt_one_of_mem_window
    {ε θ : ℝ}
    (hε : 0 < ε) (hε_lt_piDiv2 : ε < Real.pi / 2)
    (hθ : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε)) :
    θ < 1 := by
  have hsin_lt : Real.sin ε < Real.sin (Real.pi / 2) := by
    have hε_lb : -(Real.pi / 2) ≤ ε := by
      have : 0 ≤ ε := le_of_lt hε
      linarith [this, Real.pi_pos]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two hε_lb (le_rfl) hε_lt_piDiv2
  simpa using lt_of_le_of_lt hθ.2 (by simpa using hsin_lt)

lemma theta_le_eps_of_mem_window
    {ε θ : ℝ}
    (hε : 0 < ε) (hθ : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε)) :
    θ ≤ ε := by
  have hθ_le_sin : θ ≤ Real.sin ε := hθ.2
  have hsin_le : Real.sin ε ≤ ε := by
    -- `sin x ≤ x` for `x ≥ 0`.
    exact Real.sin_le (by linarith [hε])
  exact le_trans hθ_le_sin hsin_le

lemma paperR_half_of_theta_le_quarter
    {θ : ℝ} (hθ : 0 < θ) (hθ_le : θ ≤ (1 / 4 : ℝ)) :
    (1 / 2 : ℝ) ≤ section6_paperR θ := by
  have hθsq : θ ^ 2 ≤ (1 / 7 : ℝ) := by
    have : θ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
    nlinarith
  exact paperR_ge_half (θ := θ) hθ hθsq

end WitnessPower

end BorellTexUniform

end

end Gaussian.RobustBorell
