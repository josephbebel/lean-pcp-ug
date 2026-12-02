import Gaussian.RobustBorell.Route2.ChangeRho
import Gaussian.RobustBorell.Assembly.CoarseSetPaperSharp
import Gaussian.RobustBorell.PaperMoment.Witness.PowerBounds

/-!
# Epigraph sets after an explicit change of correlation, with a non-uniform constant

The change of correlation with explicit `ρ₀(ε) := cos(ε/2)` followed by the robust set
inequality `robust_gaussian_stability_set_paperSharp_of_eta` at the new correlation `θ`, giving a
bound `η + C·(...)^(1/4)` on the symmetric difference between the epigraph set and a halfspace.

This is weaker than the statement of Mossel–Neeman, *Robust optimality of Gaussian noise
stability*: the constant `C` is existential and chosen after `f`, `ρ`, `δ` and `η`, so as
stated the bound holds trivially for `C` large. The time-reversal form is
`Gaussian.RobustBorell.OneFunc.robust_epigraphSet_halfspace_paperSharp_of_eta_change_rho_explicit_timeRev`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc

/-- For `f` measurable with values in `(0, 1)` and mean `1/2`, `0 < ε < π/2`,
`cos(ε/2) < ρ < 1`, noise stability of `f` at `ρ` within `δ > 0` of `borellJ (1/2) (1/2) ρ`, and
`η > 0`, there are `θ ∈ [sin(ε/2), sin ε]`, `C > 0` and a halfspace `H = {w, c}` with
`γ(E(f) △ H) ≤ η + C·((((π/2)/√(2(1-ρ)) + 1)·δ + η)/√(1-θ))^(1/4)`. -/
theorem robust_epigraphSet_halfspace_paperSharp_of_eta_change_rho_explicit
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (h_mean : gaussianMean n f = 1/2)
    (ε : ℝ) (hε : 0 < ε) (hε_lt_piDiv2 : ε < π / 2)
    (ρ : ℝ) (hρ0 : Real.cos (ε / 2) < ρ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ)
    (η : ℝ) (hη : 0 < η) :
    ∃ θ : ℝ,
      (Real.sin (ε / 2) ≤ θ ∧ θ ≤ Real.sin ε) ∧
      ∃ C : ℝ, 0 < C ∧
        ∃ (w : Fin (n + 1) → ℝ) (c : ℝ),
          gaussianMeasure' (n + 1)
              (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤
            η +
              C *
                ((((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ + η) / (1 - θ).sqrt) ^
                  (1 / 4 : ℝ) := by
  obtain ⟨hE_meas, hμE, _hnearEρ⟩ :=
    epigraphSet_transport_data (n := n) (f := f) hf_meas hf_strict h_mean ρ δ h_near_opt

  have hρ_lt_one : ρ < 1 := hρ.2
  have hnearθ :
      ∃ θ : ℝ,
        (Real.sin (ε / 2) ≤ θ ∧ θ ≤ Real.sin ε) ∧
        gaussianNoiseStabilitySet (n := n + 1) (epigraphSet (n := n) f) θ ≥
          borellJ (1/2) (1/2) θ - (((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ) := by
    simpa [le_of_lt hε_lt_piDiv2] using
      (near_opt_epigraphSet_change_rho_explicit (n := n) (f := f)
        (hf_meas := hf_meas) (hf_strict := hf_strict) (h_mean := h_mean)
        (ε := ε) (hε := hε) (hε_piDiv2 := le_of_lt hε_lt_piDiv2)
        (ρ := ρ) (hρ0 := hρ0) (hρ := hρ_lt_one)
        (δ := δ) (hδ := le_of_lt hδ) (h_near_opt := h_near_opt))

  rcases hnearθ with ⟨θ, hθ_interval, hnearθ⟩

  have hδθ : 0 < (((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ) := by
    have hsqrt_pos : 0 < Real.sqrt (2 * (1 - ρ)) := by
      have : 0 < 2 * (1 - ρ) := by nlinarith [hρ.2]
      exact Real.sqrt_pos.2 this
    have hfactor_pos : 0 < (π / 2) / Real.sqrt (2 * (1 - ρ)) + 1 := by
      have : 0 < (π / 2) / Real.sqrt (2 * (1 - ρ)) := div_pos (by positivity) hsqrt_pos
      linarith
    exact mul_pos hfactor_pos hδ

  have hθ_mem : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε) := hθ_interval
  have hθ_pos : 0 < θ :=
    BorellTexUniform.WitnessPower.theta_pos_of_mem_thetaWindow
      (ε := ε) (θ := θ) hε hε_lt_piDiv2 hθ_mem
  have hθ_lt_one : θ < 1 :=
    BorellTexUniform.WitnessPower.theta_lt_one_of_mem_thetaWindow
      (ε := ε) (θ := θ) hε hε_lt_piDiv2 hθ_mem

  obtain ⟨C, hC, w, c, hbound⟩ :=
    robust_gaussian_stability_set_paperSharp_of_eta (n := n + 1)
      (A := epigraphSet (n := n) f) hE_meas hμE
      (ρ := θ) (hρ := ⟨hθ_pos, hθ_lt_one⟩)
      (δ := (((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ)) (hδ := hδθ)
      (h_near_opt := hnearθ)
      (η := η) hη

  refine ⟨θ, hθ_interval, C, hC, w, c, ?_⟩
  simpa [halfspaceSet, add_assoc, add_left_comm, add_comm] using hbound

end OneFunc

end

end Gaussian.RobustBorell
