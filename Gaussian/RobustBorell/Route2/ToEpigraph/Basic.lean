import Gaussian.RobustBorell.Route2.TransportData
import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.Main
import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.Wrappers
import Gaussian.RobustBorell.TimeReversal.HalfspaceNormalize

/-!
# The robust set inequality for epigraph sets, time-reversal form

This file applies the robust set inequality of Mossel–Neeman, *Robust optimality of Gaussian
noise stability*, to the epigraph set `E(f) ⊆ ℝⁿ⁺¹` of `f : ℝⁿ → (0,1)`:

* near-optimality of `f` for `gaussianNoiseStabilityJ'` is near-optimality of `E(f)` for the
  noise stability of sets (`epigraphSet_transport_data`);
* the robust set inequality in time-reversal form
  (`robust_gaussian_stability_set_paperSharp_of_eta_timeRev_of_mean`) gives a halfspace in
  `ℝⁿ⁺¹` close to `E(f)` in Gaussian symmetric difference.

The passage from such a halfspace to an `L¹` approximation of `f` by a `cdfAffine` function is
in `Gaussian.RobustBorell.Halfspace.SymmDiffToL1`. The form with a constant `C` chosen after the
halfspace is `OneFunc.robust_epigraphSet_halfspace_paperSharp_of_eta`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc

/--
The robust set inequality for the epigraph set, time-reversal form, mean `μ ∈ (0, 1)`. For `f`
measurable with values in `(0, 1)`, mean `μ`, and noise stability at `ρ ∈ (0, 1)` within `δ > 0`
of `borellJ μ μ ρ`, there are a halfspace `H = {w, c}` of Gaussian mass `μ` and a real `ε` with
`γ(E(f) △ H) ≤ 8·max(ε, (e^{2t}-1)^{1/4}·√ε)`, `t = -log ρ` (the bound of Proposition 5.1 of the
paper).

The statement places no bound on `ε` in terms of `δ`, so it holds trivially with `ε ≥ 1/8`;
`η` does not appear in the conclusion.
-/
theorem robust_epigraphSet_halfspace_paperSharp_of_eta_timeRev_of_mean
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
    ∃ (w : Fin (n + 1) → ℝ) (c ε : ℝ),
      gaussianMeasure' (n + 1) (halfspaceSet (n := n + 1) w c) = μ ∧
      gaussianMeasure' (n + 1)
          (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤
        8 * max ε
          ((Real.exp (2 * (-Real.log ρ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt ε) := by
  obtain ⟨hE_meas, hμE, hnearE⟩ :=
    epigraphSet_transport_data (n := n) (f := f) hf_meas hf_strict h_mean ρ δ h_near_opt
  rcases robust_gaussian_stability_set_paperSharp_of_eta_timeRev_of_mean (n := n + 1)
      (μ := μ) (hμIoo := hμIoo)
      (A := epigraphSet (n := n) f) (hA := hE_meas) (hμ := hμE)
      (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ) (h_near_opt := hnearE)
      (η := η) hη with
    ⟨w, c, ε, hμH, hbound⟩
  refine ⟨w, c, ε, ?_, ?_⟩
  · simpa [halfspaceSet] using hμH
  · simpa [halfspaceSet] using hbound

/-- `robust_epigraphSet_halfspace_paperSharp_of_eta_timeRev_of_mean` for mean `1/2`. -/
theorem robust_epigraphSet_halfspace_paperSharp_of_eta_timeRev
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (h_mean : gaussianMean n f = 1/2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ)
    (η : ℝ) (hη : 0 < η) :
    ∃ (w : Fin (n + 1) → ℝ) (c ε : ℝ),
      gaussianMeasure' (n + 1) (halfspaceSet (n := n + 1) w c) = (1 / 2 : ℝ) ∧
      gaussianMeasure' (n + 1)
          (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤
        8 * max ε
          ((Real.exp (2 * (-Real.log ρ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt ε) := by
  simpa using robust_epigraphSet_halfspace_paperSharp_of_eta_timeRev_of_mean
    (n := n) (μ := (1 / 2 : ℝ)) (hμIoo := by norm_num)
    (f := f) hf_meas hf_strict h_mean ρ hρ δ hδ h_near_opt η hη

end OneFunc

end

end Gaussian.RobustBorell
