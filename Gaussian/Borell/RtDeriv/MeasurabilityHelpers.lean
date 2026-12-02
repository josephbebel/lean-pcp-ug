import Gaussian.Borell.RtDeriv.HessianGrowth
import Gaussian.Borell.RtDeriv.GradientContinuity
import Gaussian.Borell.RtDeriv.HessianContinuity
import Gaussian.Borell.RtDeriv.VtContinuity
open Finset

/-!
# Measurability of the generator-term integrands in `dR_t/dt`

Measurability lemmas, on `(ℝ × ℝ)ⁿ`, for the integrands of the drift and Laplacian terms
`∑ᵢ xᵢ Φ((w - ρv)/σ) ∂ᵢ(P_t f)(x)` and `∑ᵢ Φ((w - ρv)/σ) ∂ᵢ∂ᵢ(P_t f)(x)` (and their `y`-versions
for `g`), where `P_t` is the Ornstein–Uhlenbeck semigroup, `v = Φ⁻¹(P_t f(x))`,
`w = Φ⁻¹(P_t g(y))` and `σ = √(1 - ρ²)`. They supply the measurability part of
`drift_term_integrable` and `laplacian_term_integrable`.

## Main lemmas

* `cdf_wMinusRhoV_continuous`, `cdf_vMinusRhoW_continuous`: continuity of `Φ((w - ρv)/σ)` and
  `Φ((v - ρw)/σ)`.
* `gradient_ornstein_x_measurable`, `hessian_ornstein_x_measurable` and their `y`-versions:
  measurability of the gradient and Hessian entries of `P_t f` at the `x`-coordinates.
* `drift_term_aestronglyMeasurable`, `laplacian_term_aestronglyMeasurable` and their
  `g`-versions: a.e. strong measurability of the full integrands.
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n : ℕ}

/-! ### Coordinate projections -/

/-- The i-th x-coordinate is measurable. -/
lemma x_coord_measurable (i : Fin n) :
    Measurable (fun xy : Fin n → ℝ × ℝ => (xy i).1) :=
  measurable_fst.comp (measurable_pi_apply i)

/-- The i-th y-coordinate is measurable. -/
lemma y_coord_measurable (i : Fin n) :
    Measurable (fun xy : Fin n → ℝ × ℝ => (xy i).2) :=
  measurable_snd.comp (measurable_pi_apply i)

/-- The x-coordinate projection is continuous. -/
lemma x_coords_continuous :
    Continuous (fun xy : Fin n → ℝ × ℝ => fun i => (xy i).1) :=
  continuous_pi (fun j => continuous_fst.comp (continuous_apply j))

/-- The y-coordinate projection is continuous. -/
lemma y_coords_continuous :
    Continuous (fun xy : Fin n → ℝ × ℝ => fun i => (xy i).2) :=
  continuous_pi (fun j => continuous_snd.comp (continuous_apply j))

/-! ### Continuity of the CDF factors -/

/-- Continuity of `xy ↦ Φ((w - ρv)/σ)` with `v = v_t t f (x)`, `w = v_t t g (y)`. -/
lemma cdf_wMinusRhoV_continuous {f g : (Fin n → ℝ) → ℝ} {t ρ : ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (hf_smooth : ContDiff ℝ 1 f)
    (hg_smooth : ContDiff ℝ 1 g)
    (hf_meas : Measurable f)
    (hg_meas : Measurable g) :
    let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
    let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
    let σ := Real.sqrt (1 - ρ^2)
    let v := fun xy => v_t t f (x_coords xy)
    let w := fun xy => v_t t g (y_coords xy)
    Continuous (fun xy => stdNormalCDF ((w xy - ρ * v xy) / σ)) := by
  intro x_coords y_coords σ v w
  apply stdNormalCDF_continuous.comp
  apply Continuous.div_const
  apply Continuous.sub
  · exact (v_t_continuous g t hg hg_interior hg_smooth hg_meas).comp y_coords_continuous
  · apply Continuous.mul continuous_const
    exact (v_t_continuous f t hf hf_interior hf_smooth hf_meas).comp x_coords_continuous

/-- Continuity of `xy ↦ Φ((v - ρw)/σ)` with `v = v_t t f (x)`, `w = v_t t g (y)`. -/
lemma cdf_vMinusRhoW_continuous {f g : (Fin n → ℝ) → ℝ} {t ρ : ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (hf_smooth : ContDiff ℝ 1 f)
    (hg_smooth : ContDiff ℝ 1 g)
    (hf_meas : Measurable f)
    (hg_meas : Measurable g) :
    let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
    let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
    let σ := Real.sqrt (1 - ρ^2)
    let v := fun xy => v_t t f (x_coords xy)
    let w := fun xy => v_t t g (y_coords xy)
    Continuous (fun xy => stdNormalCDF ((v xy - ρ * w xy) / σ)) := by
  intro x_coords y_coords σ v w
  apply stdNormalCDF_continuous.comp
  apply Continuous.div_const
  apply Continuous.sub
  · exact (v_t_continuous f t hf hf_interior hf_smooth hf_meas).comp x_coords_continuous
  · apply Continuous.mul continuous_const
    exact (v_t_continuous g t hg hg_interior hg_smooth hg_meas).comp y_coords_continuous

/-! ### Gradient measurability -/

/-- Measurability of `xy ↦ ∂ᵢ(P_t f)(x)`, the gradient of the Ornstein–Uhlenbeck semigroup at the
`x`-coordinates. -/
lemma gradient_ornstein_x_measurable {f : (Fin n → ℝ) → ℝ} {t : ℝ}
    (ht : 0 < t)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (i : Fin n) :
    Measurable (fun xy : Fin n → ℝ × ℝ =>
      gradient' (ornsteinUhlenbeck' n t f) (fun j => (xy j).1) i) :=
  (gradient_ornsteinUhlenbeck'_continuous t ht f hf hf_smooth hf_grad_growth i).measurable.comp
    x_coords_continuous.measurable

/-- Measurability of `xy ↦ ∂ᵢ(P_t g)(y)`, the gradient of the Ornstein–Uhlenbeck semigroup at the
`y`-coordinates. -/
lemma gradient_ornstein_y_measurable {g : (Fin n → ℝ) → ℝ} {t : ℝ}
    (ht : 0 < t)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hg_smooth : ContDiff ℝ 2 g)
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (i : Fin n) :
    Measurable (fun xy : Fin n → ℝ × ℝ =>
      gradient' (ornsteinUhlenbeck' n t g) (fun j => (xy j).2) i) :=
  (gradient_ornsteinUhlenbeck'_continuous t ht g hg hg_smooth hg_grad_growth i).measurable.comp
    y_coords_continuous.measurable

/-! ### Hessian measurability -/

/-- Measurability of `xy ↦ ∂ⱼ∂ᵢ(P_t f)(x)`, a Hessian entry of the Ornstein–Uhlenbeck semigroup at
the `x`-coordinates. -/
lemma hessian_ornstein_x_measurable {f : (Fin n → ℝ) → ℝ} {t : ℝ}
    (ht : 0 < t)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i j y, ‖gradient' (fun x => gradient' f x i) y j‖ ≤ C * (1 + ‖y‖^m))
    (i j : Fin n) :
    Measurable (fun xy : Fin n → ℝ × ℝ =>
      gradient' (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) (fun k => (xy k).1) j) :=
  (continuous_hessian_ornsteinUhlenbeck' f t hf hf_smooth hf_hess_growth ht hf_grad_growth i j).measurable.comp
    x_coords_continuous.measurable

/-- Measurability of `xy ↦ ∂ⱼ∂ᵢ(P_t g)(y)`, a Hessian entry of the Ornstein–Uhlenbeck semigroup at
the `y`-coordinates. -/
lemma hessian_ornstein_y_measurable {g : (Fin n → ℝ) → ℝ} {t : ℝ}
    (ht : 0 < t)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hg_smooth : ContDiff ℝ 3 g)
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (hg_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i j y, ‖gradient' (fun x => gradient' g x i) y j‖ ≤ C * (1 + ‖y‖^m))
    (i j : Fin n) :
    Measurable (fun xy : Fin n → ℝ × ℝ =>
      gradient' (fun z => gradient' (ornsteinUhlenbeck' n t g) z i) (fun k => (xy k).2) j) :=
  (continuous_hessian_ornsteinUhlenbeck' g t hg hg_smooth hg_hess_growth ht hg_grad_growth i j).measurable.comp
    y_coords_continuous.measurable

/-! ### Measurability of the integrands -/

/-- The drift integrand `xy ↦ -∑ᵢ xᵢ Φ((w - ρv)/σ) ∂ᵢ(P_t f)(x)` is a.e. strongly measurable for
every measure. -/
lemma drift_term_aestronglyMeasurable {f g : (Fin n → ℝ) → ℝ} {t ρ : ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 2 f)
    (hg_smooth : ContDiff ℝ 2 g)
    (hf_meas : Measurable f)
    (hg_meas : Measurable g)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (μn : MeasureTheory.Measure (Fin n → ℝ × ℝ)) :
    let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
    let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
    let σ := Real.sqrt (1 - ρ^2)
    let v := fun xy => v_t t f (x_coords xy)
    let w := fun xy => v_t t g (y_coords xy)
    AEStronglyMeasurable (fun xy => -∑ i, (x_coords xy) i *
      stdNormalCDF ((w xy - ρ * v xy) / σ) *
      gradient' (ornsteinUhlenbeck' n t f) (x_coords xy) i) μn := by
  intro x_coords y_coords σ v w
  have hcdf : Measurable (fun xy => stdNormalCDF ((w xy - ρ * v xy) / σ)) :=
    (cdf_wMinusRhoV_continuous hf hg hf_interior hg_interior
      (hf_smooth.of_le (by norm_num)) (hg_smooth.of_le (by norm_num)) hf_meas hg_meas).measurable
  have hs := Finset.measurable_fun_sum (s := Finset.univ) (fun i _ =>
    ((x_coord_measurable i).mul hcdf).mul
      (gradient_ornstein_x_measurable ht hf hf_smooth hf_grad_growth i))
  exact hs.neg.aestronglyMeasurable

/-- The drift integrand `xy ↦ -∑ᵢ yᵢ Φ((v - ρw)/σ) ∂ᵢ(P_t g)(y)` is a.e. strongly measurable for
every measure. -/
lemma drift_term_g_aestronglyMeasurable {f g : (Fin n → ℝ) → ℝ} {t ρ : ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 2 f)
    (hg_smooth : ContDiff ℝ 2 g)
    (hf_meas : Measurable f)
    (hg_meas : Measurable g)
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (μn : MeasureTheory.Measure (Fin n → ℝ × ℝ)) :
    let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
    let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
    let σ := Real.sqrt (1 - ρ^2)
    let v := fun xy => v_t t f (x_coords xy)
    let w := fun xy => v_t t g (y_coords xy)
    AEStronglyMeasurable (fun xy => -∑ i, (y_coords xy) i *
      stdNormalCDF ((v xy - ρ * w xy) / σ) *
      gradient' (ornsteinUhlenbeck' n t g) (y_coords xy) i) μn := by
  intro x_coords y_coords σ v w
  have hcdf : Measurable (fun xy => stdNormalCDF ((v xy - ρ * w xy) / σ)) :=
    (cdf_vMinusRhoW_continuous hf hg hf_interior hg_interior
      (hf_smooth.of_le (by norm_num)) (hg_smooth.of_le (by norm_num)) hf_meas hg_meas).measurable
  have hs := Finset.measurable_fun_sum (s := Finset.univ) (fun i _ =>
    ((y_coord_measurable i).mul hcdf).mul
      (gradient_ornstein_y_measurable ht hg hg_smooth hg_grad_growth i))
  exact hs.neg.aestronglyMeasurable

/-- The Laplacian integrand `xy ↦ ∑ᵢ Φ((w - ρv)/σ) ∂ᵢ∂ᵢ(P_t f)(x)` is a.e. strongly measurable for
every measure. -/
lemma laplacian_term_aestronglyMeasurable {f g : (Fin n → ℝ) → ℝ} {t ρ : ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 3 f)
    (hg_smooth : ContDiff ℝ 2 g)
    (hf_meas : Measurable f)
    (hg_meas : Measurable g)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i j y, ‖gradient' (fun x => gradient' f x i) y j‖ ≤ C * (1 + ‖y‖^m))
    (μn : MeasureTheory.Measure (Fin n → ℝ × ℝ)) :
    let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
    let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
    let σ := Real.sqrt (1 - ρ^2)
    let v := fun xy => v_t t f (x_coords xy)
    let w := fun xy => v_t t g (y_coords xy)
    AEStronglyMeasurable (fun xy => ∑ i, stdNormalCDF ((w xy - ρ * v xy) / σ) *
      gradient' (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) (x_coords xy) i) μn := by
  intro x_coords y_coords σ v w
  apply Measurable.aestronglyMeasurable
  apply Finset.measurable_sum _ (fun i _ => ?_)
  apply Measurable.mul
  · have hf_c1 : ContDiff ℝ 1 f := hf_smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
    have hg_c1 : ContDiff ℝ 1 g := hg_smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    exact (cdf_wMinusRhoV_continuous hf hg hf_interior hg_interior hf_c1 hg_c1 hf_meas hg_meas).measurable
  · exact hessian_ornstein_x_measurable ht hf hf_smooth hf_grad_growth hf_hess_growth i i

/-- The Laplacian integrand `xy ↦ ∑ᵢ Φ((v - ρw)/σ) ∂ᵢ∂ᵢ(P_t g)(y)` is a.e. strongly measurable for
every measure. -/
lemma laplacian_term_g_aestronglyMeasurable {f g : (Fin n → ℝ) → ℝ} {t ρ : ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 2 f)
    (hg_smooth : ContDiff ℝ 3 g)
    (hf_meas : Measurable f)
    (hg_meas : Measurable g)
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (hg_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i j y, ‖gradient' (fun x => gradient' g x i) y j‖ ≤ C * (1 + ‖y‖^m))
    (μn : MeasureTheory.Measure (Fin n → ℝ × ℝ)) :
    let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
    let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
    let σ := Real.sqrt (1 - ρ^2)
    let v := fun xy => v_t t f (x_coords xy)
    let w := fun xy => v_t t g (y_coords xy)
    AEStronglyMeasurable (fun xy => ∑ i, stdNormalCDF ((v xy - ρ * w xy) / σ) *
      gradient' (fun z => gradient' (ornsteinUhlenbeck' n t g) z i) (y_coords xy) i) μn := by
  intro x_coords y_coords σ v w
  apply Measurable.aestronglyMeasurable
  apply Finset.measurable_sum _ (fun i _ => ?_)
  apply Measurable.mul
  · have hf_c1 : ContDiff ℝ 1 f := hf_smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have hg_c1 : ContDiff ℝ 1 g := hg_smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
    exact (cdf_vMinusRhoW_continuous hf hg hf_interior hg_interior hf_c1 hg_c1 hf_meas hg_meas).measurable
  · exact hessian_ornstein_y_measurable ht hg hg_smooth hg_grad_growth hg_hess_growth i i

end Gaussian
