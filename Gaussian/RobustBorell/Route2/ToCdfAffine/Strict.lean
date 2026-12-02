import Gaussian.RobustBorell.Route2.ToEpigraph.Paper
import Gaussian.RobustBorell.Halfspace.SignFree.Slack
import Gaussian.RobustBorell.PaperFacts
import Gaussian.RobustBorell.Defect

/-!
# The `1/4 - ε` bound for functions with values in `(0, 1)`

The one-function robust Borell inequality with exponent `1/4 - ε` (Theorem 1.5 of Mossel–Neeman,
*Robust optimality of Gaussian noise stability*) for measurable `f` with values in `(0, 1)` and
mean `1/2`, with the bound `C(ε)·(δ/√(1-ρ))^(1/4-ε) + τ`:

* the robust set inequality applied to `epigraphSet f`
  (`robust_epigraphSet_halfspace_borellTex_aux`) gives a halfspace close to the epigraph;
* `SignFreeSlack.exists_cdfAffine_shiftZero_of_epigraph_halfspace_symmDiff_slack` converts this
  into an `L¹` approximation of `f` by some `cdfAffine a 0`, up to an arbitrary slack `τ > 0`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

namespace OneFunc

/-- One-function robust Borell inequality with exponent `1/4 - ε` for `(0,1)`-valued `f` of mean
`1/2`, with uniform constants: for `0 < ε < 1/4` there are `ρ0 < 1` and `C > 0` such that for
all `τ > 0`, all `n`, `f`, `ρ ∈ (max ρ0 0, 1)` and `δ > 0` with noise stability of `f` at `ρ`
within `δ` of `borellJ (1/2) (1/2) ρ`, some `cdfAffine a 0` is within `L¹` distance
`C·(δ/√(1-ρ))^(1/4-ε) + τ` of `f`. -/
theorem robust_gaussian_stability_1_func_borellTex_strict_aux
    (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) :
    ∃ ρ0 C : ℝ, ρ0 < 1 ∧ 0 < C ∧
      ∀ {τ : ℝ}, 0 < τ →
        ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ δ : ℝ},
          Measurable f →
            (∀ x, 0 < f x ∧ f x < 1) →
              gaussianMean n f = (1 / 2 : ℝ) →
                ρ0 < ρ →
                  (0 < ρ ∧ ρ < 1) →
                    0 < δ →
                      gaussianNoiseStabilityJ' n ρ f f ≥
                          borellJ (1 / 2) (1 / 2) ρ - δ →
                        ∃ a : Fin n → ℝ,
                          gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤
                            C * (δ / Real.sqrt (1 - ρ)) ^ (1 / 4 - ε) + τ := by
  rcases robust_epigraphSet_halfspace_borellTex_aux (ε := ε) hε hε_lt with
    ⟨ρ0, C, hρ0_lt, hC_pos, htransport⟩
  refine ⟨ρ0, C, hρ0_lt, hC_pos, ?_⟩
  intro τ hτ n f ρ δ hf_meas hf_strict h_mean hρ0 hρ hδ hnear
  rcases htransport (n := n) (f := f) (ρ := ρ) (δ := δ)
      hf_meas hf_strict h_mean hρ0 hρ hδ hnear with
    ⟨w, c, hμ, hclose⟩
  exact SignFreeSlack.exists_cdfAffine_shiftZero_of_epigraph_halfspace_symmDiff_slack
    (n := n) (f := f) (hf_meas := hf_meas) (hf_strict := hf_strict)
    (w := w) (c := c) (hμ := hμ)
    (ε := C * (δ / Real.sqrt (1 - ρ)) ^ (1 / 4 - ε))
    (τ := τ) hτ hclose

/-- `robust_gaussian_stability_1_func_borellTex_strict_aux` with `δ` the one-function deficit
`borellDefect1Func n ρ f`, assumed positive, for fixed `τ > 0`. -/
theorem robust_gaussian_stability_1_func_borellTex_strict_of_borellDefect
    (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ))
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ ρ0 C : ℝ, ρ0 < 1 ∧ 0 < C ∧
      ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ : ℝ},
        Measurable f →
          (∀ x, 0 < f x ∧ f x < 1) →
            gaussianMean n f = (1 / 2 : ℝ) →
              ρ0 < ρ →
                (0 < ρ ∧ ρ < 1) →
                  0 < borellDefect1Func n ρ f →
                    ∃ a : Fin n → ℝ,
                      gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤
                        C * (borellDefect1Func n ρ f / Real.sqrt (1 - ρ)) ^ (1 / 4 - ε) + τ := by
  exact map_borellTex_constants
    (robust_gaussian_stability_1_func_borellTex_strict_aux
      (ε := ε) hε hε_lt)
    (fun {ρ0 C} hmain {n} {f} {ρ} hf_meas hf_strict h_mean hρ0 hρ hδ =>
      hmain (τ := τ) hτ (n := n) (f := f) (ρ := ρ) (δ := borellDefect1Func n ρ f)
        hf_meas hf_strict h_mean hρ0 hρ hδ
        (near_opt_of_borellDefect1Func (n := n) (ρ := ρ) (f := f)))

end OneFunc

end

end Gaussian.RobustBorell
