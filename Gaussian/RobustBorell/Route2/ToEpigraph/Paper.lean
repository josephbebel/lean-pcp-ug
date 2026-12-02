import Gaussian.RobustBorell.Route2.ToEpigraph.Basic
import Gaussian.RobustBorell.Sets.UniformPower.Bound
import Gaussian.RobustBorell.ComplementNoiseStability

/-!
# The robust set inequality for epigraph sets with uniform constants

This file applies the robust set inequality with exponent `1/4 - ε` and uniform constants
(`BorellTexUniform.robust_gaussian_stability_set_borellTex_aux`, from Mossel–Neeman, *Robust
optimality of Gaussian noise stability*) to the epigraph set `epigraphSet f` of
`f : ℝⁿ → (0,1)` with mean `1/2` (`robust_epigraphSet_halfspace_borellTex_aux`), and to the
epigraph set of `1 - f` (`robust_epigraphSet_one_sub_halfspace_borellTex_aux`). The constants
`ρ0` and `C` depend only on `ε`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc

/-- For `0 < ε < 1/4` there are `ρ0 < 1` and `C > 0` such that for all `n`, measurable `f` with
values in `(0, 1)` and mean `1/2`, `ρ ∈ (max ρ0 0, 1)` and `δ > 0` with noise stability of `f` at
`ρ` within `δ` of `borellJ (1/2) (1/2) ρ`, some halfspace `H` of Gaussian mass `1/2` satisfies
`γ(epigraphSet f △ H) ≤ C·(δ/√(1-ρ))^(1/4-ε)`. -/
theorem robust_epigraphSet_halfspace_borellTex_aux
    (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) :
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
                      ∃ w : Fin (n + 1) → ℝ, ∃ c : ℝ,
                        gaussianMeasure' (n + 1) (halfspaceSet (n := n + 1) w c) =
                            (1 / 2 : ℝ) ∧
                        gaussianMeasure' (n + 1)
                            (symmDiff (epigraphSet (n := n) f)
                              (halfspaceSet (n := n + 1) w c)) ≤
                          C * (δ / Real.sqrt (1 - ρ)) ^ (1 / 4 - ε) := by
  rcases BorellTexUniform.robust_gaussian_stability_set_borellTex_aux (ε := ε) hε hε_lt with
    ⟨ρ0, C, hρ0_lt, hC_pos, hset⟩
  refine ⟨ρ0, C, hρ0_lt, hC_pos, ?_⟩
  intro n f ρ δ hf_meas hf_strict h_mean hρ0 hρ hδ hnear
  obtain ⟨hE_meas, hμE, hnearE⟩ :=
    epigraphSet_transport_data (n := n) (f := f) hf_meas hf_strict h_mean ρ δ hnear
  rcases hset (n := n + 1) (A := epigraphSet (n := n) f) hE_meas hμE hρ0 hρ hδ hnearE with
    ⟨w, c, hμH, hclose⟩
  refine ⟨w, c, ?_, ?_⟩
  · simpa [halfspaceSet] using hμH
  · simpa [halfspaceSet] using hclose

/-- `robust_epigraphSet_halfspace_borellTex_aux` for the epigraph set of `1 - f`, which has the same
mean `1/2` and the same noise stability deficit as `f`. -/
theorem robust_epigraphSet_one_sub_halfspace_borellTex_aux
    (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) :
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
                      ∃ w : Fin (n + 1) → ℝ, ∃ c : ℝ,
                        gaussianMeasure' (n + 1) (halfspaceSet (n := n + 1) w c) =
                            (1 / 2 : ℝ) ∧
                        gaussianMeasure' (n + 1)
                            (symmDiff (epigraphSet (n := n) (fun x => 1 - f x))
                              (halfspaceSet (n := n + 1) w c)) ≤
                          C * (δ / Real.sqrt (1 - ρ)) ^ (1 / 4 - ε) := by
  rcases robust_epigraphSet_halfspace_borellTex_aux (ε := ε) hε hε_lt with
    ⟨ρ0, C, hρ0_lt, hC_pos, htransport⟩
  refine ⟨ρ0, C, hρ0_lt, hC_pos, ?_⟩
  intro n f ρ δ hf_meas hf_strict h_mean hρ0 hρ hδ hnear
  have hmean_one_sub :
      gaussianMean n (fun x => 1 - f x) = (1 / 2 : ℝ) :=
    gaussianMean_one_sub_eq_half_of_mean_half
      (n := n) (f := f) hf_meas hf_strict h_mean
  have hnear_one_sub :
      gaussianNoiseStabilityJ' n ρ (fun x => 1 - f x) (fun x => 1 - f x) ≥
        borellJ (1 / 2) (1 / 2) ρ - δ :=
    near_opt_one_sub_of_mean_half
      (n := n) (f := f) hf_meas hf_strict hρ h_mean hnear
  exact htransport (n := n) (f := fun x => 1 - f x) (ρ := ρ) (δ := δ)
    (measurable_const.sub hf_meas)
    (by
      intro x
      have hx := hf_strict x
      constructor <;> linarith)
    hmean_one_sub hρ0 hρ hδ hnear_one_sub

end OneFunc

end

end Gaussian.RobustBorell
