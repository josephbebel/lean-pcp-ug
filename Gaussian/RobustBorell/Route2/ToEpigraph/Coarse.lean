import Gaussian.RobustBorell.Route2.TransportData
import Gaussian.RobustBorell.Assembly.CoarseSetPaperSharp
import Gaussian.RobustBorell.TimeReversal.HalfspaceNormalize

/-!
# The robust set inequality for epigraph sets, with a non-uniform constant

The bound `γ(E(f) △ H) ≤ η + C·((δ + η)/√(1-ρ))^(1/4)` for the epigraph set `E(f)` of
`f : ℝⁿ → (0,1)` and some halfspace `H`, obtained by applying the robust set inequality
`Gaussian.RobustBorell.robust_gaussian_stability_set_paperSharp_of_eta` to `E(f)`.

This is weaker than the statement of Mossel–Neeman, *Robust optimality of Gaussian noise
stability*: the constant `C` is existential and chosen after `f`, `ρ`, `δ` and `η`, so as
stated the bound holds trivially for `C` large. The time-reversal form is
`robust_epigraphSet_halfspace_paperSharp_of_eta_timeRev`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc

/-- For `f` measurable with values in `(0, 1)` and mean `1/2`, and noise stability at
`ρ ∈ (0, 1)` within `δ > 0` of `borellJ (1/2) (1/2) ρ`, and `η > 0`, there are `C > 0` and a
halfspace `H = {w, c}` with `γ(E(f) △ H) ≤ η + C·((δ + η)/√(1-ρ))^(1/4)`. -/
theorem robust_epigraphSet_halfspace_paperSharp_of_eta
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (h_mean : gaussianMean n f = 1/2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∃ (w : Fin (n + 1) → ℝ) (c : ℝ),
        gaussianMeasure' (n + 1)
            (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤
          η + C * ((δ + η) / (1 - ρ).sqrt) ^ (1/4 : ℝ) := by
  obtain ⟨hE_meas, hμE, hnearE⟩ :=
    epigraphSet_transport_data (n := n) (f := f) hf_meas hf_strict h_mean ρ δ h_near_opt

  obtain ⟨C, hC, a, b, hbound⟩ :=
    robust_gaussian_stability_set_paperSharp_of_eta (n := n + 1)
      (A := epigraphSet (n := n) f) hE_meas hμE
      (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ) (h_near_opt := hnearE)
      (η := η) hη

  refine ⟨C, hC, a, b, ?_⟩
  simpa [halfspaceSet] using hbound

/-- `robust_epigraphSet_halfspace_paperSharp_of_eta` for an arbitrary mean `μ ∈ (0, 1)`, with
near-optimality measured against `borellJ μ μ ρ`. -/
theorem robust_epigraphSet_halfspace_paperSharp_of_eta_of_mean
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    {μ : ℝ}
    (hμIoo : μ ∈ Set.Ioo (0 : ℝ) 1)
    (h_mean : gaussianMean n f = μ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ μ μ ρ - δ)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∃ (w : Fin (n + 1) → ℝ) (c : ℝ),
        gaussianMeasure' (n + 1)
            (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤
          η + C * ((δ + η) / (1 - ρ).sqrt) ^ (1/4 : ℝ) := by
  obtain ⟨hE_meas, hμE, hnearE⟩ :=
    epigraphSet_transport_data (n := n) (f := f) hf_meas hf_strict h_mean ρ δ h_near_opt

  obtain ⟨C, hC, a, b, hbound⟩ :=
    robust_gaussian_stability_set_paperSharp_of_eta_of_mean (n := n + 1)
      (A := epigraphSet (n := n) f) hE_meas hμIoo hμE
      (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ) (h_near_opt := hnearE)
      (η := η) hη

  refine ⟨C, hC, a, b, ?_⟩
  simpa [halfspaceSet] using hbound

end OneFunc

end

end Gaussian.RobustBorell
