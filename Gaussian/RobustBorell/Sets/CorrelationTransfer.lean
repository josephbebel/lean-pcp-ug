import Gaussian.RobustBorell.ChangeRhoDeficit
import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.Main
import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.Wrappers
import Gaussian.RobustBorell.PaperMoment.Witness.Shared
import Gaussian.RobustBorell.PaperMoment.Witness.PowerBounds

/-!
# The robust Borell inequality for sets after a change of correlation

For a set `A` of Gaussian measure `1/2` whose noise stability at correlation `ρ > cos(ε/2)` is
within `δ` of Borell's bound, Proposition 6.8 of Mossel–Neeman, *Robust optimality of Gaussian
noise stability* (`Borell.change_rho_deficit_bound_explicit`) gives a correlation
`θ ∈ [sin(ε/2), sin ε]` at which the deficit is at most `((π/2)/√(2(1-ρ)) + 1) δ`. The robust
set theorem
`robust_gaussian_stability_set_paperSharp_of_eta_timeRev_of_alpha_explicitBranchWitnessKminMixed`
is then applied at correlation `θ`.

The conclusion keeps that theorem's three cases (`s = 0`, `s > 0`, and small noise stability at
`θ`). It is the starting point for the uniform bound on `γ(A △ B)` in
`Gaussian.RobustBorell.Sets.UniformPower.Bound`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-- Robust Borell inequality for a measurable set `A` with `γ(A) = 1/2`, for `0 < ε < π/2`,
`cos(ε/2) < ρ < 1`, deficit `δ > 0` at correlation `ρ` and a regularization parameter `η > 0`.

There are `θ ∈ [sin(ε/2), sin ε]`, a halfspace `B = {x | ⟪a, x⟫ ≥ b}` with `γ(B) = 1/2`, a time
`t₀` strictly between `t_θ = -log θ` and `(1 + ε) t_θ`, a shift `s ≥ 0`, and an error `εcloseTR`
given by the explicit formula in the statement, such that one of the following holds:
* `s = 0`, `‖P_{t_θ} 1_A - P_{t_θ+s} 1_B‖₂ ≤ εcloseTR` and
  `γ(A △ B) ≤ 8 max(εcloseTR, (e^{2t_θ} - 1)^{1/4} √εcloseTR)`;
* `s > 0`, the same `L²` bound, and the same bound on `γ(A △ B)` with `εcloseTR` replaced by
  `smallSSetWitnessMeanHalf t_θ εcloseTR δ'`, where `δ' = ((π/2)/√(2(1-ρ)) + 1) δ`;
* the noise stability of `A` at correlation `θ` is at most `1/4 + εcloseTR / 2` (and
  `γ(A △ B) ≤ 1`). -/
theorem robust_gaussian_stability_set_change_rho_explicitBranchWitnessKminMixed
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hμ : gaussianMeasure' n A = (1 / 2 : ℝ))
    (ε : ℝ) (hε : 0 < ε) (hε_lt_piDiv2 : ε < π / 2)
    (ρ : ℝ) (hρ0 : Real.cos (ε / 2) < ρ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt :
      gaussianNoiseStabilitySet (n := n) A ρ ≥ borellJ (1/2) (1/2) ρ - δ)
    (η : ℝ) (hη : 0 < η) :
    ∃ θ : ℝ,
      (θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε)) ∧
      ∃ (a : Fin n → ℝ) (b t₀ s εcloseTR : ℝ),
        section6_paperBaseTime θ < t₀ ∧
        t₀ < section6_paperTopTime ε θ ∧
        0 ≤ s ∧
        gaussianMeasure' n ({x | ∑ i : Fin n, a i * x i ≥ b}) = (1 / 2 : ℝ) ∧
        εcloseTR =
            (1 + max
                  ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                    (1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + s))))) 8) ^ (1 / (1 + ε)) *
              section6_paperSameTimeWitnessKminMixed_paper η θ t₀ ε
                (((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ) ∧
        ((s = 0 ∧
            l2Dist (ornsteinUhlenbeck' n (section6_paperBaseTime θ) (gaussianIndicator (n := n) A))
                (ornsteinUhlenbeck' n ((section6_paperBaseTime θ) + s)
                  (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
              εcloseTR ∧
            gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤
              8 * max εcloseTR
                ((Real.exp (2 * section6_paperBaseTime θ) - 1) ^ ((1 : ℝ) / 4) *
                  Real.sqrt εcloseTR)) ∨
          ((0 < s ∧
              l2Dist (ornsteinUhlenbeck' n (section6_paperBaseTime θ) (gaussianIndicator (n := n) A))
                  (ornsteinUhlenbeck' n ((section6_paperBaseTime θ) + s)
                    (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
                εcloseTR ∧
              gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤
                8 * max
                  (smallSSetWitnessMeanHalf (section6_paperBaseTime θ) εcloseTR
                    (((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ))
                  ((Real.exp (2 * section6_paperBaseTime θ) - 1) ^ ((1 : ℝ) / 4) *
                      Real.sqrt
                        (smallSSetWitnessMeanHalf (section6_paperBaseTime θ) εcloseTR
                          (((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ))))) ∨
              (gaussianNoiseStabilitySet (n := n) A θ ≤ (1 / 4 : ℝ) + εcloseTR / 2 ∧
                gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤ 1)) := by
  have hδ_nonneg : 0 ≤ δ := le_of_lt hδ
  have hρ_lt_one : ρ < 1 := hρ.2
  have h_deficit :
      borellJ (1/2) (1/2) ρ - gaussianNoiseStabilitySet (n := n) A ρ ≤ δ := by
    linarith [h_near_opt]
  obtain ⟨k, θ, hθ_def, hθ_interval, h_deficit_θ⟩ :=
    Borell.change_rho_deficit_bound_explicit (n := n)
      (A := A) (hA := hA) (hμ := by simpa [gaussianMeasure] using hμ)
      (ε := ε) (hε := hε) (hε_piDiv2 := le_of_lt hε_lt_piDiv2)
      (ρ := ρ) (hρ0 := hρ0) (hρ := hρ_lt_one)
      (δ := δ) (hδ := hδ_nonneg) (h_deficit := h_deficit)
  have hθ_mem : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε) := hθ_interval
  have hθ_pos : 0 < θ :=
    BorellTexUniform.WitnessPower.theta_pos_of_mem_thetaWindow
      (ε := ε) (θ := θ) hε hε_lt_piDiv2 hθ_mem
  have hθ_lt_one : θ < 1 :=
    BorellTexUniform.WitnessPower.theta_lt_one_of_mem_thetaWindow
      (ε := ε) (θ := θ) hε hε_lt_piDiv2 hθ_mem
  have h_near_opt_θ :
      gaussianNoiseStabilitySet (n := n) A θ ≥ borellJ (1/2) (1/2) θ -
        (((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ) := by
    have : borellJ (1/2) (1/2) θ - gaussianNoiseStabilitySet (n := n) A θ ≤
        (((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ) := by
      simpa using h_deficit_θ
    linarith
  have hδθ_pos : 0 < (((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ) := by
    have hsqrt_pos : 0 < Real.sqrt (2 * (1 - ρ)) := by
      have : 0 < 2 * (1 - ρ) := by nlinarith [hρ.2]
      exact Real.sqrt_pos.2 this
    have hfactor_pos : 0 < (π / 2) / Real.sqrt (2 * (1 - ρ)) + 1 := by
      have : 0 < (π / 2) / Real.sqrt (2 * (1 - ρ)) := div_pos (by positivity) hsqrt_pos
      linarith
    exact mul_pos hfactor_pos hδ
  rcases robust_gaussian_stability_set_paperSharp_of_eta_timeRev_of_alpha_explicitBranchWitnessKminMixed
      (n := n) (α := ε) (hα := hε)
      (A := A) (hA := hA) (hμ := hμ)
      (ρ := θ) (hρ := ⟨hθ_pos, hθ_lt_one⟩)
      (δ := (((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ)) (hδ := hδθ_pos)
      (h_near_opt := h_near_opt_θ) (η := η) hη with
    ⟨a, b, t₀, s, εcloseTR, ht₀_left, ht₀_right, hs0, hμB, hεcloseTR_def, hbranches⟩
  refine ⟨θ, ?_, a, b, t₀, s, εcloseTR, ht₀_left, ht₀_right, hs0, hμB, ?_, ?_⟩
  · exact hθ_interval
  · simpa using hεcloseTR_def
  · exact hbranches

end

end Gaussian.RobustBorell
