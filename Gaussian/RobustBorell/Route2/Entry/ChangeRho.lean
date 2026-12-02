import Gaussian.RobustBorell.Route2.ToEpigraph.CoarseChangeRho
import Gaussian.RobustBorell.Halfspace.NearOptToCdfAffine

/-!
# Epigraph argument with an explicit change of correlation

This file adds the change of correlation with explicit `ρ₀(ε) := cos(ε/2)` (Proposition 6.8 of
Mossel–Neeman, *Robust optimality of Gaussian noise stability*) to the epigraph argument for the
one-function robust Borell inequality:
- assume near-optimality of `f` at correlation `ρ > cos(ε/2)`;
- change correlation to some `θ ∈ [sin(ε/2), sin ε]`;
- apply the robust set inequality at `θ` to obtain a halfspace close to the epigraph set
  (`OneFunc.robust_epigraphSet_halfspace_paperSharp_of_eta_change_rho_explicit`);
- if the symmetric-difference bound is smaller than `∫ min(f, 1-f)`, convert it to `L¹`
  closeness of `f` to a `cdfAffine` function.

The constant `C` is existential, chosen after the halfspace. The theorems in
`Gaussian.RobustBorell.Route2.Entry.ChangeRhoTimeRev` use the explicit time-reversal bound
instead and have no such constant.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc

local notation3 "γn" =>
  (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))

/--
Epigraph argument with explicit change of correlation, conditional form. Let `f` be measurable
with values in `(0, 1)` and mean `1/2`, `0 < ε < π/2`, `cos(ε/2) < ρ < 1`, and suppose the noise
stability of `f` at `ρ` is within `δ > 0` of `borellJ (1/2) (1/2) ρ`. Then there are
`θ ∈ [sin(ε/2), sin ε]` and `C > 0` such that, with `δ' := ((π/2)/√(2(1-ρ)) + 1)·δ`, if
`E := η + C·((δ' + η)/√(1-θ))^(1/4) < ∫ min(f, 1-f) dγn` then some `cdfAffine a b` is within
`L¹` distance `E` of `f`.
-/
theorem robust_gaussian_stability_1_func_route2_paperSharp_of_eta_assuming_lt_integral_min_change_rho_explicit
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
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
        (η +
              C *
                ((((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ + η) / (1 - θ).sqrt) ^
                  (1 / 4 : ℝ) <
            ∫ x : Fin n → ℝ, Gaussian.RobustBorell.OneFunc.min01 (f x) ∂γn →
          ∃ (a : Fin n → ℝ) (b : ℝ),
            gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
              η +
                C *
                  ((((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ + η) / (1 - θ).sqrt) ^
                    (1 / 4 : ℝ)) := by
  classical
  obtain ⟨θ, hθ_interval, C, hC, w, c, hsymm⟩ :=
    robust_epigraphSet_halfspace_paperSharp_of_eta_change_rho_explicit (n := n)
      (f := f) (hf_meas := hf_meas) (hf_strict := hf_strict) (h_mean := h_mean)
      (ε := ε) (hε := hε) (hε_lt_piDiv2 := hε_lt_piDiv2)
      (ρ := ρ) (hρ0 := hρ0) (hρ := hρ) (δ := δ) (hδ := hδ) (h_near_opt := h_near_opt)
      (η := η) hη

  refine ⟨θ, hθ_interval, C, hC, ?_⟩
  intro hsmall
  have hsymm' :
      gaussianMeasure' (n + 1)
          (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤
        η +
          C *
            ((((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ + η) / (1 - θ).sqrt) ^ (1 / 4 : ℝ) :=
    hsymm
  -- Convert the symmetric-difference bound into an `L¹` bound.
  have := exists_cdfAffine_of_epigraph_halfspace_symmDiff_lt_integral_min (n := n)
    (f := f) (hf_meas := hf_meas) (hf_range := hf_range) (hf_strict := hf_strict)
    (w := w) (c := c)
    (ε := η +
      C *
        ((((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ + η) / (1 - θ).sqrt) ^ (1 / 4 : ℝ))
    hsmall hsymm'
  simpa using this

end OneFunc

end

end Gaussian.RobustBorell
