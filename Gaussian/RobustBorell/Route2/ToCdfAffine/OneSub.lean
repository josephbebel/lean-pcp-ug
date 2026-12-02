import Gaussian.RobustBorell.Route2.ToEpigraph.Paper
import Gaussian.RobustBorell.Halfspace.OneSubHypographBridge

/-!
# Halfspace approximation of the epigraph of `1 - f`

The case of the epigraph argument in which a halfspace approximates the epigraph set of `1 - f`
and has nonpositive head coefficient `w 0 ≤ 0`: such a halfspace yields a `cdfAffine a 0`
approximation of `f` itself
(`exists_cdfAffine_shiftZero_of_epigraph_one_sub_halfspace_symmDiff_slack_of_head_nonpos`).
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc

/-- For `0 < ε < 1/4` and `τ > 0` there are `ρ0 < 1` and `C > 0` with the following property. Let
`f` be measurable with values in `(0, 1)` and mean `1/2`, `ρ ∈ (max ρ0 0, 1)`, `δ > 0`, and suppose
the noise stability of `f` at `ρ` is within `δ` of `borellJ (1/2) (1/2) ρ`. If a halfspace
`{w, c}` of Gaussian mass `1/2` with `w 0 ≤ 0` satisfies
`γ(epigraphSet (1 - f) △ H) ≤ C·(δ/√(1-ρ))^(1/4-ε)`, then some `cdfAffine a 0` is within `L¹`
distance `C·(δ/√(1-ρ))^(1/4-ε) + τ` of `f`.

The halfspace is a hypothesis of the statement, not produced by it. -/
theorem robust_gaussian_stability_1_func_borellTex_one_sub_nonpos_aux
    (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ))
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ ρ0 C : ℝ, ρ0 < 1 ∧ 0 < C ∧
      ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ δ : ℝ},
        Measurable f →
          (∀ x, 0 < f x ∧ f x < 1) →
            gaussianMean n f = (1 / 2 : ℝ) →
              ρ0 < ρ →
                (0 < ρ ∧ ρ < 1) →
                  0 < δ →
                    gaussianNoiseStabilityJ' n ρ f f ≥
                        borellJ (1 / 2) (1 / 2) ρ - δ →
                      ∀ {w : Fin (n + 1) → ℝ} {c : ℝ},
                        gaussianMeasure' (n + 1) (halfspaceSet (n := n + 1) w c) =
                            (1 / 2 : ℝ) →
                          gaussianMeasure' (n + 1)
                              (symmDiff (epigraphSet (n := n) (fun x => 1 - f x))
                                (halfspaceSet (n := n + 1) w c)) ≤
                            C * (δ / Real.sqrt (1 - ρ)) ^ (1 / 4 - ε) →
                            w 0 ≤ 0 →
                              ∃ a : Fin n → ℝ,
                                gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤
                                  C * (δ / Real.sqrt (1 - ρ)) ^ (1 / 4 - ε) + τ := by
  rcases robust_epigraphSet_one_sub_halfspace_borellTex_aux (ε := ε) hε hε_lt with
    ⟨ρ0, C, hρ0_lt, hC_pos, htransport⟩
  refine ⟨ρ0, C, hρ0_lt, hC_pos, ?_⟩
  intro n f ρ δ hf_meas hf_strict h_mean hρ0 hρ hδ hnear w c hμ hclose hw0
  rcases exists_cdfAffine_shiftZero_of_epigraph_one_sub_halfspace_symmDiff_slack_of_head_nonpos
      (n := n) (f := f) (hf_meas := hf_meas) (hf_strict := hf_strict)
      (w := w) (c := c) hw0 (hμ := hμ)
      (ε := C * (δ / Real.sqrt (1 - ρ)) ^ (1 / 4 - ε))
      (τ := τ) hτ hclose with
    ⟨a, ha⟩
  exact ⟨a, ha⟩

end OneFunc

end

end Gaussian.RobustBorell
