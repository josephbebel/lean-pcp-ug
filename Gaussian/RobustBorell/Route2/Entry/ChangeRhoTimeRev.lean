import Gaussian.OU.Regularization.Main
import Gaussian.RobustBorell.Route2.ToEpigraph.ChangeRho
import Gaussian.RobustBorell.Route2.ToCdfAffine.TimeRevShiftZero
import Gaussian.RobustBorell.CdfAffine.Facts
import Gaussian.RobustBorell.Base.RegularizationFacts
import Gaussian.RobustBorell.Base.L1Triangle

/-!
# Epigraph argument with regularization, explicit change of correlation and time reversal

The steps parallel `Gaussian.RobustBorell.Route2.Entry.RegularizedChangeRho`, but the robust set
inequality is used in its time-reversal form (the bound `8·max(ε, (e^{2t}-1)^{1/4}·√ε)` of
Proposition 5.1 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*):

* replace `f` by a Gaussian regularization with values in `[ε0, 1-ε0]`
  (`Gaussian.Regularization.exists_regularized_for_derivative_chain`), which removes the
  hypothesis `0 < f < 1`;
* change correlation (`ρ₀(ε) := cos(ε/2)`) to some `θ ∈ [sin(ε/2), sin ε]`;
* apply the robust set inequality in its time-reversal form to the epigraph set;
* convert the halfspace approximation (by a halfspace of Gaussian mass `1/2`) into an `L¹`
  approximation by `Φ(⟨a,x⟩)`, a `cdfAffine` function with shift `0`, provided the bound is
  smaller than the interior margin `ε0`.

No constant is chosen after the halfspace. The quantity `εTR` in the conclusions is existential
and the statements impose no bound on it in terms of `δ`; taking `εTR` large makes the
hypothesis `E < ε0` false, so as stated they hold trivially.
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
Epigraph argument with regularization (error `ηreg`), explicit change of correlation and the
time-reversal bound. Let `f` be measurable, `[0,1]`-valued with mean `1/2`, let
`0 < εchg < π/2` and `cos(εchg/2) < ρ < 1`, and suppose the noise stability of `f` at `ρ` is within
`δ > 0` of `borellJ (1/2) (1/2) ρ`. Then there are `θ ∈ [sin(εchg/2), sin εchg]`, `ε0 > 0`, a
halfspace `{w, c}` of Gaussian mass `1/2` and a real `εTR` such that, writing
`E := 8·max(εTR, (e^{2t}-1)^{1/4}·√εTR)` with `t = -log θ`, if `E < ε0` then
`‖f - cdfAffine a 0‖₁ ≤ ηreg + E` for some `a`.

The statement does not bound `εTR`, so it holds trivially for large `εTR`; the parameter `ηset`
does not appear in the conclusion.
-/
theorem robust_gaussian_stability_1_func_route2_timeRev_shiftZero_regularized_of_etaReg_etaSet_change_rho_explicit
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h_mean : gaussianMean n f = 1/2)
    (εchg : ℝ) (hεchg : 0 < εchg) (hεchg_lt_piDiv2 : εchg < π / 2)
    (ρ : ℝ) (hρ0 : Real.cos (εchg / 2) < ρ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (ηreg : ℝ) (hηreg : 0 < ηreg)
    (ηset : ℝ) (hηset : 0 < ηset)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ) :
    ∃ θ : ℝ,
      (Real.sin (εchg / 2) ≤ θ ∧ θ ≤ Real.sin εchg) ∧
      ∃ ε0 : ℝ, 0 < ε0 ∧
        ∃ (w : Fin (n + 1) → ℝ) (c εTR : ℝ),
          gaussianMeasure' (n + 1) (halfspaceSet (n := n + 1) w c) = (1 / 2 : ℝ) ∧
          (8 * max εTR
                ((Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt εTR) < ε0 →
            ∃ a : Fin n → ℝ,
              gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤
                ηreg +
                  8 * max εTR
                    ((Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt εTR)) := by
  classical
  -- Regularize with error `ηreg`: the deficit increases by at most `ηreg`.
  obtain ⟨ε0, treg, hε0, htreg, hf_reg_interior, hf_reg_mean, hf_reg_smooth,
    _hf_reg_grad, _hf_reg_hess, _hf_reg_third, hL1_close, h_deficit_transfer⟩ :=
    Gaussian.Regularization.exists_regularized_for_derivative_chain
      (n := n) (f := f) (hf_meas := hf_meas) (hf_range := hf_range)
      (μ := (1/2 : ℝ)) (hμ := h_mean)
      (ρ := ρ) (hρ := hρ) (η := ηreg) hηreg

  let f_reg := Gaussian.Regularization.regularize (n := n) ε0 treg f
  have hf_reg_interior' : ∀ x, ε0 ≤ f_reg x ∧ f_reg x ≤ 1 - ε0 := by
    simpa [f_reg] using hf_reg_interior
  obtain ⟨hf_reg_meas, hf_reg_range, hf_reg_strict, hf_reg_mean'⟩ :=
    regularized_route2_data
      (n := n) (ε0 := ε0) hε0.1 (f := f_reg) hf_reg_smooth.continuous
      hf_reg_interior'
      (by simpa [f_reg] using hf_reg_mean)

  have h_near_opt_reg :
      gaussianNoiseStabilityJ' n ρ f_reg f_reg ≥ borellJ (1/2) (1/2) ρ - (δ + ηreg) := by
    have := h_deficit_transfer δ h_near_opt
    simpa [f_reg, add_assoc, add_comm, add_left_comm] using this

  -- Change of correlation and the robust set inequality (time-reversal form) for `f_reg`.
  rcases robust_epigraphSet_halfspace_paperSharp_of_eta_change_rho_explicit_timeRev (n := n)
      (f := f_reg) (hf_meas := hf_reg_meas) (hf_strict := hf_reg_strict) (h_mean := hf_reg_mean')
      (ε := εchg) (hε := hεchg) (hε_lt_piDiv2 := hεchg_lt_piDiv2)
      (ρ := ρ) (hρ0 := hρ0) (hρ := hρ)
      (δ := (δ + ηreg)) (hδ := by linarith [hδ, hηreg])
      (h_near_opt := h_near_opt_reg)
      (η := ηset) hηset with
    ⟨θ, hθ_interval, w, c, εTR, hμH, hsymm⟩

  refine ⟨θ, hθ_interval, ε0, hε0.1, w, c, εTR, hμH, ?_⟩
  intro hsmall

  set t : ℝ := -Real.log θ
  set E : ℝ :=
      8 * max εTR ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt εTR)
  have hE_small : E < ε0 := by
    simpa [E, t] using hsmall

  have hL1_reg :
      gaussianL1Distance' n f_reg
          (cdfAffine (n := n) (epigraphA_ofHalfspace (n := n) w) 0) ≤ E := by
    simpa [E, t] using
      (gaussianL1Distance'_cdfAffine_of_epigraph_halfspace_symmDiff_timeRev_shiftZero_of_interior_small
        (n := n) (ε0 := ε0) (hε0_pos := hε0.1)
        (f := f_reg) (hf_meas := hf_reg_meas) (hf_interior := hf_reg_interior')
        (w := w) (c := c) (hμ := hμH) (ε := E) (hε := hE_small) (hclose := hsymm))

  have hL1_ffreg : gaussianL1Distance' n f f_reg ≤ ηreg := by
    exact gaussianL1Distance'_le_of_integral_norm_sub_le (n := n) f f_reg hL1_close

  let a : Fin n → ℝ := epigraphA_ofHalfspace (n := n) w
  have hf_reg01 : ∀ x, 0 ≤ f_reg x ∧ f_reg x ≤ 1 := hf_reg_range
  have htri :=
    gaussianL1Distance'_triangle_of_range01_cdfAffine
      (n := n) (f := f) (g := f_reg) hf_meas hf_reg_meas hf_range hf_reg01 a 0
  refine ⟨a, ?_⟩
  have hL1_reg' : gaussianL1Distance' n f_reg (cdfAffine (n := n) a 0) ≤ E := by
    simpa [a] using hL1_reg
  calc
    gaussianL1Distance' n f (cdfAffine (n := n) a 0)
        ≤ gaussianL1Distance' n f f_reg +
            gaussianL1Distance' n f_reg (cdfAffine (n := n) a 0) := htri
    _ ≤ ηreg + E := by nlinarith [hL1_ffreg, hL1_reg']

/-- `robust_gaussian_stability_1_func_route2_timeRev_shiftZero_regularized_of_etaReg_etaSet_change_rho_explicit`
with `ηreg = ηset = η` and the bound weakened to `2η + E`. -/
theorem robust_gaussian_stability_1_func_route2_timeRev_shiftZero_regularized_of_eta_change_rho_explicit
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h_mean : gaussianMean n f = 1/2)
    (εchg : ℝ) (hεchg : 0 < εchg) (hεchg_lt_piDiv2 : εchg < π / 2)
    (ρ : ℝ) (hρ0 : Real.cos (εchg / 2) < ρ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (η : ℝ) (hη : 0 < η)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ) :
    ∃ θ : ℝ,
      (Real.sin (εchg / 2) ≤ θ ∧ θ ≤ Real.sin εchg) ∧
      ∃ ε0 : ℝ, 0 < ε0 ∧
        ∃ (w : Fin (n + 1) → ℝ) (c εTR : ℝ),
          gaussianMeasure' (n + 1) (halfspaceSet (n := n + 1) w c) = (1 / 2 : ℝ) ∧
          (8 * max εTR
                ((Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt εTR) < ε0 →
            ∃ a : Fin n → ℝ,
              gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤
                2 * η +
                  8 * max εTR
                    ((Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt εTR)) := by
  classical
  rcases
      (robust_gaussian_stability_1_func_route2_timeRev_shiftZero_regularized_of_etaReg_etaSet_change_rho_explicit
        (n := n)
        (f := f) (hf_meas := hf_meas) (hf_range := hf_range) (h_mean := h_mean)
        (εchg := εchg) (hεchg := hεchg) (hεchg_lt_piDiv2 := hεchg_lt_piDiv2)
        (ρ := ρ) (hρ0 := hρ0) (hρ := hρ)
        (δ := δ) (hδ := hδ)
        (ηreg := η) (hηreg := hη)
        (ηset := η) (hηset := hη)
        (h_near_opt := h_near_opt)) with
    ⟨θ, hθ_interval, ε0, hε0, w, c, εTR, hμH, hImp⟩
  refine ⟨θ, hθ_interval, ε0, hε0, w, c, εTR, hμH, ?_⟩
  intro hsmall
  rcases hImp hsmall with ⟨a, hL1⟩
  refine ⟨a, ?_⟩
  set E : ℝ :=
      8 * max εTR
        ((Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt εTR)
  have hηE : η + E ≤ 2 * η + E := by nlinarith [le_of_lt hη]
  have hL1' :
      gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤ η + E := by
    simpa [E] using hL1
  exact le_trans hL1' (by simpa [E, two_mul, add_assoc, add_comm, add_left_comm] using hηE)

end OneFunc

end

end Gaussian.RobustBorell
