import Gaussian.RobustBorell.Route2.WiringDefs
import Gaussian.OU.Regularization.Main
import Gaussian.RobustBorell.CdfAffine.Facts
import Gaussian.RobustBorell.Base.RegularizationFacts

/-!
# Existence of regularization data

Regularizing a measurable `[0,1]`-valued function of Gaussian mean `1/2` produces a
`Route2RegularizedData` (`exists_route2_regularizedData`, and
`exists_route2_regularizedData_of_fixed_eps` with a prescribed margin `ε0 < η/2`). The `L¹`
triangle inequality then transfers a `cdfAffine` approximation of `f_reg` back to `f`
(`Route2RegularizedData.gaussianL1Distance'_cdfAffine_le`).
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc

/-- Every measurable `f : ℝⁿ → [0,1]` of Gaussian mean `1/2` admits regularization data at every
correlation `ρ ∈ (0,1)` and accuracy `η > 0`. -/
theorem exists_route2_regularizedData
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h_mean : gaussianMean n f = 1 / 2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (η : ℝ) (hη : 0 < η) :
    Nonempty (Route2RegularizedData n ρ η f) := by
  obtain ⟨ε0, t, hε0, ht, hf_reg_interior_raw, hf_reg_mean_raw, hf_reg_smooth,
    hf_reg_grad, hf_reg_hess, hf_reg_third, hL1_close, h_deficit_transfer⟩ :=
    Gaussian.Regularization.exists_regularized_for_derivative_chain
      (n := n) (f := f) (hf_meas := hf_meas) (hf_range := hf_range)
      (μ := (1 / 2 : ℝ)) (hμ := h_mean) (ρ := ρ) (hρ := hρ) (η := η) hη
  let f_reg := Gaussian.Regularization.regularize (n := n) ε0 t f
  have hf_reg_interior : ∀ x, ε0 ≤ f_reg x ∧ f_reg x ≤ 1 - ε0 := by
    simpa [f_reg] using hf_reg_interior_raw
  obtain ⟨hf_reg_meas, hf_reg_range, _, hf_reg_mean⟩ :=
    regularized_route2_data
      (n := n) (ε0 := ε0) hε0.1 (f := f_reg) hf_reg_smooth.continuous
      hf_reg_interior
      (by simpa [f_reg] using hf_reg_mean_raw)
  refine ⟨{
      ε0 := ε0
      t := t
      f_reg := f_reg
      hε0 := hε0
      ht := ht
      hf_reg_def := rfl
      hf_reg_interior := hf_reg_interior
      hf_reg_meas := hf_reg_meas
      hf_reg_range := hf_reg_range
      hf_reg_mean := hf_reg_mean
      hf_reg_smooth := hf_reg_smooth
      hf_reg_grad := hf_reg_grad
      hf_reg_hess := hf_reg_hess
      hf_reg_third := hf_reg_third
      hL1_close := hL1_close
      h_deficit_transfer := ?_ }⟩
  intro δ0 hnear
  exact h_deficit_transfer δ0 hnear

/-- A choice of regularization data for `f`, from `exists_route2_regularizedData`. -/
noncomputable def route2_regularizedData
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h_mean : gaussianMean n f = 1 / 2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (η : ℝ) (hη : 0 < η) :
    Route2RegularizedData n ρ η f :=
  Classical.choice <|
    exists_route2_regularizedData (n := n) (f := f) (hf_meas := hf_meas) (hf_range := hf_range)
      (h_mean := h_mean) (ρ := ρ) (hρ := hρ) (η := η) hη

/-- Regularization data exists with any prescribed margin `ε0 ∈ (0, 1/2)` satisfying `ε0 < η/2`. -/
theorem exists_route2_regularizedData_of_fixed_eps
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h_mean : gaussianMean n f = 1 / 2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (ε0 : ℝ) (hε0 : 0 < ε0 ∧ ε0 < (1 / 2 : ℝ))
    (η : ℝ) (hη : 0 < η) (hεη : ε0 < η / 2) :
    ∃ data : Route2RegularizedData n ρ η f, data.ε0 = ε0 := by
  obtain ⟨t, ht, hf_reg_interior_raw, hf_reg_mean_raw, hf_reg_smooth, hf_reg_grad, hf_reg_hess,
    hf_reg_third, hL1_close, h_deficit_transfer⟩ :=
    Gaussian.Regularization.exists_regularized_for_derivative_chain_of_fixed_eps
      (n := n) (f := f) (hf_meas := hf_meas) (hf_range := hf_range)
      (μ := (1 / 2 : ℝ)) (hμ := h_mean) (ρ := ρ) (hρ := hρ)
      (ε := ε0) (hε := hε0) (η := η) ( _hη := hη) (hεη := hεη)
  let f_reg := Gaussian.Regularization.regularize (n := n) ε0 t f
  have hf_reg_interior : ∀ x, ε0 ≤ f_reg x ∧ f_reg x ≤ 1 - ε0 := by
    simpa [f_reg] using hf_reg_interior_raw
  obtain ⟨hf_reg_meas, hf_reg_range, _, hf_reg_mean⟩ :=
    regularized_route2_data
      (n := n) (ε0 := ε0) hε0.1 (f := f_reg) hf_reg_smooth.continuous
      hf_reg_interior
      (by simpa [f_reg] using hf_reg_mean_raw)
  refine ⟨{
      ε0 := ε0
      t := t
      f_reg := f_reg
      hε0 := hε0
      ht := ht
      hf_reg_def := rfl
      hf_reg_interior := hf_reg_interior
      hf_reg_meas := hf_reg_meas
      hf_reg_range := hf_reg_range
      hf_reg_mean := hf_reg_mean
      hf_reg_smooth := hf_reg_smooth
      hf_reg_grad := hf_reg_grad
      hf_reg_hess := hf_reg_hess
      hf_reg_third := hf_reg_third
      hL1_close := hL1_close
      h_deficit_transfer := ?_ }, rfl⟩
  intro δ0 hnear
  exact h_deficit_transfer δ0 hnear

/-- A choice of regularization data for `f` with prescribed margin `ε0`, from
`exists_route2_regularizedData_of_fixed_eps`. -/
noncomputable def route2_regularizedData_of_fixed_eps
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h_mean : gaussianMean n f = 1 / 2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (ε0 : ℝ) (hε0 : 0 < ε0 ∧ ε0 < (1 / 2 : ℝ))
    (η : ℝ) (hη : 0 < η) (hεη : ε0 < η / 2) :
    Route2RegularizedData n ρ η f :=
  Classical.choose <|
    exists_route2_regularizedData_of_fixed_eps (n := n) (f := f) (hf_meas := hf_meas)
      (hf_range := hf_range) (h_mean := h_mean) (ρ := ρ) (hρ := hρ)
      (ε0 := ε0) (hε0 := hε0) (η := η) hη hεη

theorem route2_regularizedData_of_fixed_eps_eps0
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h_mean : gaussianMean n f = 1 / 2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (ε0 : ℝ) (hε0 : 0 < ε0 ∧ ε0 < (1 / 2 : ℝ))
    (η : ℝ) (hη : 0 < η) (hεη : ε0 < η / 2) :
    (route2_regularizedData_of_fixed_eps (n := n) (f := f) (hf_meas := hf_meas)
      (hf_range := hf_range) (h_mean := h_mean) (ρ := ρ) (hρ := hρ)
      (ε0 := ε0) (hε0 := hε0) (η := η) hη hεη).ε0 = ε0 := by
  exact (Classical.choose_spec <|
    exists_route2_regularizedData_of_fixed_eps (n := n) (f := f) (hf_meas := hf_meas)
      (hf_range := hf_range) (h_mean := h_mean) (ρ := ρ) (hρ := hρ)
      (ε0 := ε0) (hε0 := hε0) (η := η) hη hεη)

/-- If `f_reg` is within `B` of `Φ(⟨a,·⟩ - b)` in `L¹(γₙ)`, then `f` is within `η + B`. -/
theorem Route2RegularizedData.gaussianL1Distance'_cdfAffine_le
    {ρ η : ℝ} {f : (Fin n → ℝ) → ℝ}
    (data : Route2RegularizedData n ρ η f)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (a : Fin n → ℝ) (b B : ℝ)
    (hmodel : gaussianL1Distance' n data.f_reg (cdfAffine (n := n) a b) ≤ B) :
    gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤ η + B := by
  have htri :=
    gaussianL1Distance'_triangle_of_range01_cdfAffine
      (n := n) (f := f) (g := data.f_reg) hf_meas data.hf_reg_meas hf_range data.hf_reg_range a b
  have hL1_ffreg : gaussianL1Distance' n f data.f_reg ≤ η := by
    exact gaussianL1Distance'_le_of_integral_norm_sub_le (n := n) f data.f_reg data.hL1_close
  calc
    gaussianL1Distance' n f (cdfAffine (n := n) a b)
        ≤ gaussianL1Distance' n f data.f_reg + gaussianL1Distance' n data.f_reg (cdfAffine (n := n) a b) := htri
    _ ≤ η + gaussianL1Distance' n data.f_reg (cdfAffine (n := n) a b) := by gcongr
    _ ≤ η + B := by gcongr

end OneFunc

end

end Gaussian.RobustBorell
