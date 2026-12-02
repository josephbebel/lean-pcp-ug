import Gaussian.RobustBorell.Defect
import Gaussian.RobustBorell.Final

/-!
# The robust theorem stated with the one-function Borell deficit

The one-scale form of the robust Borell theorem,
`Gaussian.RobustBorell.robust_gaussian_stability_1_func_sub_eps_oneScale`, with the
near-optimality hypothesis expressed through the deficit `borellDefect1Func`.
-/

namespace Gaussian.RobustBorell

namespace OneFunc

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/--
`Gaussian.RobustBorell.robust_gaussian_stability_1_func_sub_eps_oneScale` with `δ` replaced by the
deficit `δ(f,f) = borellDefect1Func n ρ f`.

For `0 < ε < 1/4`, measurable `[0,1]`-valued `f` of Gaussian mean `1/2`, `0 < ρ < 1` and
`δ(f,f) > 0`: there is `C > 0` such that, if `δ(f,f) ≤ 1`, there is `ε0 > 0` such that, if
moreover `2δ(f,f) ≤ ε0/4` and `2δ(f,f) ≤ (ε0/(4C))⁴ √(1-ρ) / 2`, some affine-CDF function
`Φ(⟪a, ·⟫ - b)` is within `(2 + C · 2^{1/4}) · (2δ(f,f)/√(1-ρ))^{1/4 - ε}` of `f` in `L¹`.
-/
theorem robust_gaussian_stability_1_func_sub_eps_oneScale_of_borellDefect
    (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ))
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h_mean : gaussianMean n f = 1 / 2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (hδ : 0 < borellDefect1Func n ρ f) :
    ∃ C : ℝ, 0 < C ∧
      (borellDefect1Func n ρ f ≤ 1 →
        ∃ ε0 : ℝ, 0 < ε0 ∧
          (2 * borellDefect1Func n ρ f ≤ ε0 / 4 →
            2 * borellDefect1Func n ρ f ≤ ((ε0 / (4 * C)) ^ (4 : ℕ)) * (1 - ρ).sqrt / 2 →
              ∃ (a : Fin n → ℝ) (b : ℝ),
                gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
                  (2 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) *
                    ((2 * borellDefect1Func n ρ f) / (1 - ρ).sqrt) ^ (1 / 4 - ε : ℝ))) := by
  simpa [borellDefect1Func] using
    (Gaussian.RobustBorell.robust_gaussian_stability_1_func_sub_eps_oneScale
      (ε := ε) (hε := hε) (hε_lt := hε_lt)
      (n := n) (f := f) (hf_meas := hf_meas) (h_range := hf_range) (h_mean := h_mean)
      (ρ := ρ) (hρ := hρ)
      (δ := borellDefect1Func n ρ f) (hδ := hδ)
      (h_near_opt := near_opt_of_borellDefect1Func (n := n) (ρ := ρ) (f := f)))

end

end OneFunc

end Gaussian.RobustBorell
