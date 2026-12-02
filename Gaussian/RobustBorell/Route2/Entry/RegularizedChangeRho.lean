import Gaussian.OU.Regularization.Main
import Gaussian.RobustBorell.Route2.Entry.ChangeRho
import Gaussian.RobustBorell.Route2.Unconditionalize
import Gaussian.RobustBorell.CdfAffine.Facts
import Gaussian.RobustBorell.Base.RegularizationFacts
import Gaussian.RobustBorell.Base.L1Triangle

/-!
# Epigraph argument with explicit change of correlation for `[0,1]`-valued functions

This file removes the hypothesis `0 < f < 1` from
`robust_gaussian_stability_1_func_route2_paperSharp_of_eta_assuming_lt_integral_min_change_rho_explicit`
by applying it to a regularization `f_reg` of `f`
(`Gaussian.Regularization.exists_regularized_for_derivative_chain`).

The extra step compares the integral `∫ min(f, 1-f) dγ` for `f` and `f_reg`: `min(u, 1-u)` is
`1`-Lipschitz, so the two integrals differ by at most the `L¹` distance
(`integral_min01_sub_le_gaussianL1Distance'`).
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc

local notation3 "γn" =>
  (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))

/-- `u ↦ min(u, 1-u)` is `1`-Lipschitz. -/
lemma min01_abs_sub_le_abs_sub (u v : ℝ) :
    |Gaussian.RobustBorell.OneFunc.min01 u - Gaussian.RobustBorell.OneFunc.min01 v| ≤ |u - v| := by
  have h :=
    abs_min_sub_min_le_max (a := u) (b := 1 - u) (c := v) (d := 1 - v)
  have habs : |(1 - u) - (1 - v)| = |u - v| := by
    have h' : (1 - u) - (1 - v) = v - u := by ring
    calc
      |(1 - u) - (1 - v)| = |v - u| := by simp [h']
      _ = |u - v| := by simpa using (abs_sub_comm v u)
  calc
    |Gaussian.RobustBorell.OneFunc.min01 u - Gaussian.RobustBorell.OneFunc.min01 v|
        = |min u (1 - u) - min v (1 - v)| := by rfl
    _ ≤ max |u - v| |(1 - u) - (1 - v)| := by
          simpa [Gaussian.RobustBorell.OneFunc.min01] using h
    _ = |u - v| := by
          have h' : (1 - u) - (1 - v) = v - u := by ring
          calc
            max |u - v| |(1 - u) - (1 - v)| = max |u - v| |v - u| := by simp [h']
            _ = |u - v| := by
                  have : |v - u| = |u - v| := by simpa using (abs_sub_comm v u)
                  simp [this]

/-- For `[0,1]`-valued measurable `f, g`,
`∫ min(f, 1-f) dγ - ∫ min(g, 1-g) dγ ≤ ‖f - g‖₁`. -/
lemma integral_min01_sub_le_gaussianL1Distance'
    (f g : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    (∫ x : Fin n → ℝ, Gaussian.RobustBorell.OneFunc.min01 (f x) ∂γn) -
        (∫ x : Fin n → ℝ, Gaussian.RobustBorell.OneFunc.min01 (g x) ∂γn) ≤
      gaussianL1Distance' n f g := by
  -- Both `min01 ∘ f` and `min01 ∘ g` are integrable by boundedness.
  have hf_int : MeasureTheory.Integrable (fun x => Gaussian.RobustBorell.OneFunc.min01 (f x)) γn := by
    refine MeasureTheory.Integrable.of_bound (C := (1 : ℝ)) ?_ ?_
    · have hmeas : Measurable fun x : Fin n → ℝ => Gaussian.RobustBorell.OneFunc.min01 (f x) := by
        unfold Gaussian.RobustBorell.OneFunc.min01
        exact (hf_meas.min (measurable_const.sub hf_meas))
      exact hmeas.aestronglyMeasurable
    · refine Filter.Eventually.of_forall ?_
      intro x
      have hx := hf_range x
      have h0 : 0 ≤ Gaussian.RobustBorell.OneFunc.min01 (f x) := Gaussian.RobustBorell.OneFunc.min01_nonneg hx.1 hx.2
      have h1 : Gaussian.RobustBorell.OneFunc.min01 (f x) ≤ 1 := by
        unfold Gaussian.RobustBorell.OneFunc.min01
        have : min (f x) (1 - f x) ≤ (f x) := min_le_left _ _
        have : min (f x) (1 - f x) ≤ 1 := le_trans this hx.2
        exact this
      have hnorm : ‖Gaussian.RobustBorell.OneFunc.min01 (f x)‖ ≤ (1 : ℝ) := by
        simpa [Real.norm_eq_abs, abs_of_nonneg h0] using h1
      simpa using hnorm
  have hg_int : MeasureTheory.Integrable (fun x => Gaussian.RobustBorell.OneFunc.min01 (g x)) γn := by
    refine MeasureTheory.Integrable.of_bound (C := (1 : ℝ)) ?_ ?_
    · have hmeas : Measurable fun x : Fin n → ℝ => Gaussian.RobustBorell.OneFunc.min01 (g x) := by
        unfold Gaussian.RobustBorell.OneFunc.min01
        exact (hg_meas.min (measurable_const.sub hg_meas))
      exact hmeas.aestronglyMeasurable
    · refine Filter.Eventually.of_forall ?_
      intro x
      have hx := hg_range x
      have h0 : 0 ≤ Gaussian.RobustBorell.OneFunc.min01 (g x) := Gaussian.RobustBorell.OneFunc.min01_nonneg hx.1 hx.2
      have h1 : Gaussian.RobustBorell.OneFunc.min01 (g x) ≤ 1 := by
        unfold Gaussian.RobustBorell.OneFunc.min01
        have : min (g x) (1 - g x) ≤ (g x) := min_le_left _ _
        have : min (g x) (1 - g x) ≤ 1 := le_trans this hx.2
        exact this
      have hnorm : ‖Gaussian.RobustBorell.OneFunc.min01 (g x)‖ ≤ (1 : ℝ) := by
        simpa [Real.norm_eq_abs, abs_of_nonneg h0] using h1
      simpa using hnorm

  have hsub :
      (∫ x : Fin n → ℝ, Gaussian.RobustBorell.OneFunc.min01 (f x) ∂γn) -
          (∫ x : Fin n → ℝ, Gaussian.RobustBorell.OneFunc.min01 (g x) ∂γn) =
        ∫ x : Fin n → ℝ, (Gaussian.RobustBorell.OneFunc.min01 (f x) - Gaussian.RobustBorell.OneFunc.min01 (g x)) ∂γn := by
    simpa [sub_eq_add_neg] using (MeasureTheory.integral_sub hf_int hg_int).symm

  -- Bound `∫ (a-b)` by `∫ |a-b|`.
  have hle_abs :
      (∫ x : Fin n → ℝ, (Gaussian.RobustBorell.OneFunc.min01 (f x) - Gaussian.RobustBorell.OneFunc.min01 (g x)) ∂γn) ≤
        ∫ x : Fin n → ℝ, |Gaussian.RobustBorell.OneFunc.min01 (f x) - Gaussian.RobustBorell.OneFunc.min01 (g x)| ∂γn := by
    have habs :
        |∫ x : Fin n → ℝ,
            (Gaussian.RobustBorell.OneFunc.min01 (f x) - Gaussian.RobustBorell.OneFunc.min01 (g x)) ∂γn| ≤
          ∫ x : Fin n → ℝ, |Gaussian.RobustBorell.OneFunc.min01 (f x) - Gaussian.RobustBorell.OneFunc.min01 (g x)| ∂γn := by
      simpa [Real.norm_eq_abs] using
        (MeasureTheory.abs_integral_le_integral_abs
          (f := fun x : Fin n → ℝ => (Gaussian.RobustBorell.OneFunc.min01 (f x) - Gaussian.RobustBorell.OneFunc.min01 (g x)))
          (μ := γn))
    exact le_trans (le_abs_self _) habs

  -- Pointwise Lipschitz bound for `min01`.
  have hpoint :
      (fun x : Fin n → ℝ => |Gaussian.RobustBorell.OneFunc.min01 (f x) - Gaussian.RobustBorell.OneFunc.min01 (g x)|) ≤ᵐ[γn]
        fun x => |f x - g x| := by
    refine Filter.Eventually.of_forall ?_
    intro x
    simpa using (min01_abs_sub_le_abs_sub (u := f x) (v := g x))

  have hint : MeasureTheory.Integrable (fun x : Fin n → ℝ => |f x - g x|) γn := by
    refine MeasureTheory.Integrable.of_bound (C := (1 : ℝ)) ?_ ?_
    · have hsub : MeasureTheory.AEStronglyMeasurable (fun x => f x - g x) γn :=
        (hf_meas.aestronglyMeasurable.sub hg_meas.aestronglyMeasurable)
      simpa [Real.norm_eq_abs] using (MeasureTheory.AEStronglyMeasurable.norm hsub)
    · refine Filter.Eventually.of_forall ?_
      intro x
      have hfg : |f x - g x| ≤ 1 :=
        ForMathlib.abs_sub_le_one_of_bounds (hf_range x).1 (hf_range x).2 (hg_range x).1 (hg_range x).2
      have h0 : 0 ≤ |f x - g x| := abs_nonneg _
      simpa [Real.norm_eq_abs, abs_of_nonneg h0] using hfg

  have hmono := MeasureTheory.integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun x => by positivity))
    hint
    hpoint

  have : (∫ x : Fin n → ℝ, Gaussian.RobustBorell.OneFunc.min01 (f x) ∂γn) -
        (∫ x : Fin n → ℝ, Gaussian.RobustBorell.OneFunc.min01 (g x) ∂γn) ≤
      ∫ x : Fin n → ℝ, |f x - g x| ∂γn := by
    calc
      (∫ x : Fin n → ℝ, Gaussian.RobustBorell.OneFunc.min01 (f x) ∂γn) -
          (∫ x : Fin n → ℝ, Gaussian.RobustBorell.OneFunc.min01 (g x) ∂γn)
          = ∫ x : Fin n → ℝ, (Gaussian.RobustBorell.OneFunc.min01 (f x) - Gaussian.RobustBorell.OneFunc.min01 (g x)) ∂γn := hsub
      _ ≤ ∫ x : Fin n → ℝ, |Gaussian.RobustBorell.OneFunc.min01 (f x) - Gaussian.RobustBorell.OneFunc.min01 (g x)| ∂γn := hle_abs
      _ ≤ ∫ x : Fin n → ℝ, |f x - g x| ∂γn := hmono
  simpa [gaussianL1Distance'] using this

/--
Epigraph argument with explicit change of correlation for `[0,1]`-valued `f`, conditional form.
Let `f` be measurable with values in `[0, 1]` and mean `1/2`, `0 < ε < π/2`,
`cos(ε/2) < ρ < 1`, and suppose the noise stability of `f` at `ρ` is within `δ > 0` of
`borellJ (1/2) (1/2) ρ`; let `η > 0`. Then there are `θ ∈ [sin(ε/2), sin ε]` and `C > 0` such
that, with `δ' := ((π/2)/√(2(1-ρ)) + 1)·(δ + η)`, if
`E := 2η + C·((δ' + η)/√(1-θ))^(1/4) < ∫ min(f, 1-f) dγn`, some `cdfAffine a b` is within
`L¹` distance `E` of `f`.

The proof applies the strict case to a regularization `f_reg` within `L¹` distance `η` of `f`,
whose deficit is at most `δ + η`.
-/
theorem robust_gaussian_stability_1_func_route2_paperSharp_regularized_of_eta_assuming_lt_integral_min_change_rho_explicit
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h_mean : gaussianMean n f = 1/2)
    (ε : ℝ) (hε : 0 < ε) (hε_lt_piDiv2 : ε < π / 2)
    (ρ : ℝ) (hρ0 : Real.cos (ε / 2) < ρ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (η : ℝ) (hη : 0 < η)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ) :
    ∃ θ : ℝ,
      (Real.sin (ε / 2) ≤ θ ∧ θ ≤ Real.sin ε) ∧
      ∃ C : ℝ, 0 < C ∧
        (2 * η +
              C *
                ((((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * (δ + η) + η) / (1 - θ).sqrt) ^
                  (1 / 4 : ℝ) <
            ∫ x : Fin n → ℝ, Gaussian.RobustBorell.OneFunc.min01 (f x) ∂γn →
          ∃ (a : Fin n → ℝ) (b : ℝ),
            gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
              2 * η +
                C *
                  ((((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * (δ + η) + η) / (1 - θ).sqrt) ^
                    (1 / 4 : ℝ)) := by
  classical
  -- Regularize with error `η`: the deficit increases by at most `η`.
  obtain ⟨ε0, t, hε0, ht0, hf_reg_interior, hf_reg_mean, hf_reg_smooth,
    hf_reg_grad, hf_reg_hess, hf_reg_third, hL1_close, h_deficit_transfer⟩ :=
    Gaussian.Regularization.exists_regularized_for_derivative_chain
      (n := n) (f := f) (hf_meas := hf_meas) (hf_range := hf_range)
      (μ := (1/2 : ℝ)) (hμ := h_mean)
      (ρ := ρ) (hρ := hρ) (η := η) hη

  let f_reg := Gaussian.Regularization.regularize (n := n) ε0 t f
  have hf_reg_interior' : ∀ x, ε0 ≤ f_reg x ∧ f_reg x ≤ 1 - ε0 := by
    simpa [f_reg] using hf_reg_interior
  obtain ⟨hf_reg_meas, hf_reg_range, hf_reg_strict, hf_reg_mean'⟩ :=
    regularized_route2_data
      (n := n) (ε0 := ε0) hε0.1 (f := f_reg) hf_reg_smooth.continuous
      hf_reg_interior'
      (by simpa [f_reg] using hf_reg_mean)

  -- Transfer near-optimality to `f_reg` with deficit `δ + η`.
  have h_near_opt_reg :
      gaussianNoiseStabilityJ' n ρ f_reg f_reg ≥ borellJ (1/2) (1/2) ρ - (δ + η) := by
    have := h_deficit_transfer δ h_near_opt
    simpa [f_reg, add_comm, add_left_comm, add_assoc] using this

  -- The explicit change-of-correlation theorem for the strict function `f_reg`.
  obtain ⟨θ, hθ_interval, C, hC, hImp⟩ :=
    robust_gaussian_stability_1_func_route2_paperSharp_of_eta_assuming_lt_integral_min_change_rho_explicit (n := n)
      (f := f_reg) (hf_meas := hf_reg_meas) (hf_range := hf_reg_range) (hf_strict := hf_reg_strict)
      (h_mean := hf_reg_mean')
      (ε := ε) (hε := hε) (hε_lt_piDiv2 := hε_lt_piDiv2)
      (ρ := ρ) (hρ0 := hρ0) (hρ := hρ) (δ := (δ + η)) (hδ := by linarith [hδ, hη])
      (h_near_opt := h_near_opt_reg)
      (η := η) hη

  refine ⟨θ, hθ_interval, C, hC, ?_⟩
  intro hsmall
  -- The smallness hypothesis for `f` implies the one for `f_reg`.
  have hL1_ffreg : gaussianL1Distance' n f f_reg ≤ η := by
    exact gaussianL1Distance'_le_of_integral_norm_sub_le (n := n) f f_reg hL1_close
  have hI_le :
      (∫ x : Fin n → ℝ, Gaussian.RobustBorell.OneFunc.min01 (f x) ∂γn) -
          (∫ x : Fin n → ℝ, Gaussian.RobustBorell.OneFunc.min01 (f_reg x) ∂γn) ≤ η := by
    have hmin :=
      integral_min01_sub_le_gaussianL1Distance' (n := n)
        (f := f) (g := f_reg) (hf_meas := hf_meas) (hg_meas := hf_reg_meas)
        (hf_range := hf_range) (hg_range := hf_reg_range)
    exact le_trans hmin hL1_ffreg
  have hI_reg :
      η +
              C *
                ((((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * (δ + η) + η) / (1 - θ).sqrt) ^
                  (1 / 4 : ℝ) <
            ∫ x : Fin n → ℝ, Gaussian.RobustBorell.OneFunc.min01 (f_reg x) ∂γn := by
    -- `I_reg ≥ I - η` and `η + E < I` implies `E < I - η`.
    have hI_reg_lb :
        (∫ x : Fin n → ℝ, Gaussian.RobustBorell.OneFunc.min01 (f_reg x) ∂γn) ≥
          (∫ x : Fin n → ℝ, Gaussian.RobustBorell.OneFunc.min01 (f x) ∂γn) - η := by
      linarith [hI_le]
    have :
        η +
              C *
                ((((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * (δ + η) + η) / (1 - θ).sqrt) ^
                  (1 / 4 : ℝ) <
            (∫ x : Fin n → ℝ, Gaussian.RobustBorell.OneFunc.min01 (f x) ∂γn) - η := by
      linarith [hsmall]
    exact lt_of_lt_of_le this hI_reg_lb

  obtain ⟨a, b, h_reg_close⟩ := hImp hI_reg
  refine ⟨a, b, ?_⟩

  -- Triangle inequality: `L¹(f,cdf) ≤ L¹(f,f_reg) + L¹(f_reg,cdf)`.
  have htri :=
    gaussianL1Distance'_triangle_of_range01_cdfAffine
      (n := n) (f := f) (g := f_reg) hf_meas hf_reg_meas hf_range hf_reg_range a b
  have h_reg_close' := h_reg_close
  calc
    gaussianL1Distance' n f (cdfAffine (n := n) a b)
        ≤ gaussianL1Distance' n f f_reg + gaussianL1Distance' n f_reg (cdfAffine (n := n) a b) := htri
    _ ≤ η +
          (η +
            C *
              ((((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * (δ + η) + η) / (1 - θ).sqrt) ^
                (1 / 4 : ℝ)) := by
          nlinarith [hL1_ffreg, h_reg_close']
    _ = 2 * η +
          C *
            ((((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * (δ + η) + η) / (1 - θ).sqrt) ^
              (1 / 4 : ℝ) := by ring

/--
The unconditional form of
`robust_gaussian_stability_1_func_route2_paperSharp_regularized_of_eta_assuming_lt_integral_min_change_rho_explicit`
for `I := ∫ min(f, 1-f) dγ > 0`: there are `θ ∈ [sin(ε/2), sin ε]`, `C > 0` and `a, b` with
`‖f - cdfAffine a b‖₁ ≤ max 1 (1/I) · E`, `E` the error of that theorem. If `E ≥ I`, the
trivial bound `gaussianL1Distance' ≤ 1` is at most `E/I`.
-/
theorem robust_gaussian_stability_1_func_route2_paperSharp_regularized_of_eta_integral_min_unconditional_change_rho_explicit
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h_mean : gaussianMean n f = 1/2)
    (ε : ℝ) (hε : 0 < ε) (hε_lt_piDiv2 : ε < π / 2)
    (ρ : ℝ) (hρ0 : Real.cos (ε / 2) < ρ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (η : ℝ) (hη : 0 < η)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ)
    (hIpos : 0 < ∫ x : Fin n → ℝ, Gaussian.RobustBorell.OneFunc.min01 (f x) ∂γn) :
    ∃ θ : ℝ,
      (Real.sin (ε / 2) ≤ θ ∧ θ ≤ Real.sin ε) ∧
      ∃ C : ℝ, 0 < C ∧
        ∃ (a : Fin n → ℝ) (b : ℝ),
          gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
            max (1 : ℝ) (1 / (∫ x : Fin n → ℝ, Gaussian.RobustBorell.OneFunc.min01 (f x) ∂γn)) *
              (2 * η +
                C *
                  ((((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * (δ + η) + η) / (1 - θ).sqrt) ^
                    (1 / 4 : ℝ)) := by
  classical
  obtain ⟨θ, hθ_interval, C, hC, hImp⟩ :=
    robust_gaussian_stability_1_func_route2_paperSharp_regularized_of_eta_assuming_lt_integral_min_change_rho_explicit
      (n := n) (f := f) (hf_meas := hf_meas) (hf_range := hf_range) (h_mean := h_mean)
      (ε := ε) (hε := hε) (hε_lt_piDiv2 := hε_lt_piDiv2)
      (ρ := ρ) (hρ0 := hρ0) (hρ := hρ) (δ := δ) (hδ := hδ) (η := η) (hη := hη)
      (h_near_opt := h_near_opt)
  set I : ℝ := ∫ x : Fin n → ℝ, Gaussian.RobustBorell.OneFunc.min01 (f x) ∂γn with hI
  set E : ℝ :=
      2 * η +
        C *
          ((((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * (δ + η) + η) / (1 - θ).sqrt) ^ (1 / 4 : ℝ) with hE
  have hIpos' : 0 < I := by simpa [I, hI] using hIpos
  have hEpos : 0 ≤ E := by
    have : 0 ≤ 2 * η := by nlinarith [le_of_lt hη]
    have : 0 ≤
        C *
          ((((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * (δ + η) + η) / (1 - θ).sqrt) ^ (1 / 4 : ℝ) := by
      positivity
    simpa [E, hE] using add_nonneg (show 0 ≤ 2 * η from by nlinarith [le_of_lt hη]) this
  obtain ⟨a, b, hL1⟩ :=
    exists_cdfAffine_of_lt_threshold_imp (n := n) (f := f) hf_meas hf_range
      (A := I) (E := E) hIpos' hEpos
      (fun hsmall => hImp (by simpa [I, hI, E, hE] using hsmall))
  refine ⟨θ, hθ_interval, C, hC, a, b, ?_⟩
  simpa [I, hI, E, hE, mul_assoc] using hL1

end OneFunc

end

end Gaussian.RobustBorell
