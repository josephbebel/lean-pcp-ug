import Gaussian.Borell.BivariateIBP.DensityIdentity
import Gaussian.IBP.PolyGrowth.OUPaths
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-!
# Gradient formulas for the integration by parts in `dR_t/dt`

The gradient of `v_t = Φ⁻¹ ∘ P_t f` (`gradient_v_t`), the gradients of the conditional CDFs
`Φ((w - ρv(x))/σ)` and `Φ((v(x) - ρw)/σ)` in each variable, and norm and growth helpers
used by `borell_IBP_term1` and `borell_IBP_term2`.
-/

/-- The gradient of `v_t = Φ⁻¹ ∘ P_t f`, for `t > 0` and a measurable `C²` function `f` with
values in `(0, 1)` whose gradient has polynomial growth.

By the chain rule,
  ∇v_t = (Φ⁻¹)'(P_t f) · ∇(P_t f) = (1/φ(v_t)) · ∇(P_t f),
where φ is the standard normal density. -/
lemma gradient_v_t {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (hf_interior : ∀ y, 0 < f y ∧ f y < 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_meas : Measurable f) :
    gradient' (v_t t f) x = fun i =>
      (1 / stdNormalPDF (v_t t f x)) * gradient' (ornsteinUhlenbeck' n t f) x i := by
  /-
  Proof: `(Φ⁻¹)'(p) = 1/φ(Φ⁻¹(p))`, then the one-variable chain rule along the `i`-th
  coordinate section.
  -/
  ext i
  -- The ornsteinUhlenbeck' value is in (0,1)
  have hPt_pos : 0 < ornsteinUhlenbeck' n t f x :=
    ornsteinUhlenbeck'_pos (fun y => (hf_interior y).1) (fun y => (hf y).2) hf_meas
  have hPt_lt1 : ornsteinUhlenbeck' n t f x < 1 :=
    ornsteinUhlenbeck'_lt_one (fun y => (hf_interior y).2) (fun y => (hf y).1) hf_meas
  -- Derivative of the quantile function: `(Φ⁻¹)'(p) = 1/φ(Φ⁻¹(p))`
  have h_deriv_quant : deriv stdNormalQuantile (ornsteinUhlenbeck' n t f x) =
      1 / stdNormalPDF (stdNormalQuantile (ornsteinUhlenbeck' n t f x)) := by
    rw [stdNormalQuantile_deriv_eq hPt_pos hPt_lt1]
    -- `stdNormalQuantile_deriv_eq` gives `√(2π) · exp(v²/2)`, which equals `1/φ(v)`.
    simp only [stdNormalPDF]
    have h2π_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have h2π_ne : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt h2π_pos
    have hexp_pos : 0 < Real.exp (-stdNormalQuantile (ornsteinUhlenbeck' n t f x) ^ 2 / 2) :=
      Real.exp_pos _
    have hexp_ne : Real.exp (-stdNormalQuantile (ornsteinUhlenbeck' n t f x) ^ 2 / 2) ≠ 0 :=
      ne_of_gt hexp_pos
    rw [one_div, mul_inv, inv_inv]
    congr 1
    rw [← Real.exp_neg]
    congr 1
    ring
  -- Chain rule for `gradient'`: the i-th partial of `g ∘ h` is the derivative of the section
  -- s ↦ g(h(update x i s)) at x i, which equals deriv g (h x) * gradient' h x i.

  have hPt_diff : DifferentiableAt ℝ (ornsteinUhlenbeck' n t f) x := by
    have hf_smooth2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
    have hf_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖^m) := by
      refine ⟨1, 0, one_pos, le_refl 0, fun y => ?_⟩
      simp only [Real.rpow_zero]
      have h := hf y
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    exact ornsteinUhlenbeck'_differentiable f t x ht hf_smooth2 hf_growth hf_grad_growth

  have hq_diff : DifferentiableAt ℝ stdNormalQuantile (ornsteinUhlenbeck' n t f x) :=
    (stdNormalQuantile_hasDerivAt hPt_pos hPt_lt1).differentiableAt

  -- The `i`-th coordinate section `s ↦ P_t f (update x i s)`.
  let section_Pt : ℝ → ℝ := fun s => ornsteinUhlenbeck' n t f (Function.update x i s)

  have h_at_xi : section_Pt (x i) = ornsteinUhlenbeck' n t f x := by
    show ornsteinUhlenbeck' n t f (Function.update x i (x i)) = ornsteinUhlenbeck' n t f x
    rw [Function.update_eq_self]

  have h_section_diff : DifferentiableAt ℝ section_Pt (x i) := by
    have hupd : DifferentiableAt ℝ (fun s => Function.update x i s) (x i) :=
      (hasFDerivAt_update x (x i)).differentiableAt
    have hPt_at : DifferentiableAt ℝ (ornsteinUhlenbeck' n t f) (Function.update x i (x i)) := by
      simp only [Function.update_eq_self]; exact hPt_diff
    exact hPt_at.comp (x i) hupd

  let section_vt : ℝ → ℝ := fun s => stdNormalQuantile (section_Pt s)

  have h_vt_diff : DifferentiableAt ℝ section_vt (x i) := by
    have hq_at_value : DifferentiableAt ℝ stdNormalQuantile (section_Pt (x i)) := by
      rw [h_at_xi]; exact hq_diff
    exact hq_at_value.comp (x i) h_section_diff

  -- Chain rule: `∂ᵢ(Φ⁻¹ ∘ P_t f) = (Φ⁻¹)'(P_t f) · ∂ᵢ(P_t f)`.
  have h_chain : gradient' (fun y => stdNormalQuantile (ornsteinUhlenbeck' n t f y)) x i =
      deriv stdNormalQuantile (ornsteinUhlenbeck' n t f x) * gradient' (ornsteinUhlenbeck' n t f) x i := by
    simp only [gradient']
    rw [fderiv_apply_one_eq_deriv, fderiv_apply_one_eq_deriv]
    have hq_at : DifferentiableAt ℝ stdNormalQuantile (section_Pt (x i)) := by
      rw [h_at_xi]; exact hq_diff
    have hq_hasderiv : HasDerivAt stdNormalQuantile (deriv stdNormalQuantile (section_Pt (x i))) (section_Pt (x i)) :=
      hq_at.hasDerivAt
    have hs_hasderiv : HasDerivAt section_Pt (deriv section_Pt (x i)) (x i) :=
      h_section_diff.hasDerivAt
    have h_comp := hq_hasderiv.comp (x i) hs_hasderiv
    simp only [Function.comp_def]
    have h_fn_eq : (fun s => stdNormalQuantile (ornsteinUhlenbeck' n t f (Function.update x i s))) =
        stdNormalQuantile ∘ section_Pt := by funext s; rfl
    have h_fn_eq2 : (fun s => ornsteinUhlenbeck' n t f (Function.update x i s)) = section_Pt := by funext s; rfl
    rw [h_fn_eq, h_fn_eq2, h_comp.deriv, h_at_xi]

  -- v_t = v_t' is stdNormalQuantile ∘ ornsteinUhlenbeck', so their gradients match
  have h_v_eq : gradient' (v_t t f) x i = gradient' (fun y => stdNormalQuantile (ornsteinUhlenbeck' n t f y)) x i := by
    rfl
  rw [h_v_eq, h_chain, h_deriv_quant]
  simp only [v_t, v_t']

-- ═══════════════════════════════════════════════════════════════════════════
-- Norm and power inequalities
-- ═══════════════════════════════════════════════════════════════════════════

lemma sum_norm_nonneg {n : ℕ} (xy : Fin n → ℝ × ℝ) :
    0 ≤ ∑ j : Fin n, (‖(xy j).1‖ + ‖(xy j).2‖) :=
  Finset.sum_nonneg (fun j _ => by linarith [norm_nonneg (xy j).1, norm_nonneg (xy j).2])

/-- For EuclideanSpace, the norm is bounded by sum of absolute values.
    This is the L² ≤ L¹ inequality: √(∑ xᵢ²) ≤ ∑ |xᵢ|. -/
lemma euclideanNorm_le_sum {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ‖x‖ ≤ ∑ j, ‖x j‖ := by
  rw [EuclideanSpace.norm_eq]
  -- `√a ≤ b ↔ a ≤ b²` for `b ≥ 0`
  have h_sum_nonneg : 0 ≤ ∑ j, ‖x j‖ := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  rw [Real.sqrt_le_iff]
  constructor
  · exact h_sum_nonneg
  · -- `∑ ‖xᵢ‖² ≤ (∑ ‖xᵢ‖)²` since all cross terms are nonnegative
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => norm_nonneg (x i))

/-- For functions `Fin n → ℝ` with pi norm, each component is bounded by the norm. -/
lemma piNorm_component_le {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ‖x i‖ ≤ ‖x‖ :=
  norm_le_pi_norm x i

/-- The sup norm of the first coordinates is at most `∑ⱼ (‖(xy j).1‖ + ‖(xy j).2‖)`. -/
lemma x_coords_norm_le_sum' {n : ℕ} (xy : Fin n → ℝ × ℝ) :
    ‖fun i => (xy i).1‖ ≤ ∑ j, (‖(xy j).1‖ + ‖(xy j).2‖) := by
  -- With pi norm, ‖x‖ = sup_i ‖x i‖, so ‖x‖ ≤ any upper bound that holds for all components
  apply pi_norm_le_iff_of_nonneg (sum_norm_nonneg xy) |>.mpr
  intro i
  have h_single : ‖(xy i).1‖ + ‖(xy i).2‖ ≤ ∑ j, (‖(xy j).1‖ + ‖(xy j).2‖) :=
    Finset.single_le_sum (s := Finset.univ) (f := fun j => ‖(xy j).1‖ + ‖(xy j).2‖)
      (fun j _ => by linarith [norm_nonneg (xy j).1, norm_nonneg (xy j).2])
      (Finset.mem_univ i)
  linarith [norm_nonneg (xy i).2]

/-- The sup norm of the second coordinates is at most `∑ⱼ (‖(xy j).1‖ + ‖(xy j).2‖)`. -/
lemma y_coords_norm_le_sum' {n : ℕ} (xy : Fin n → ℝ × ℝ) :
    ‖fun i => (xy i).2‖ ≤ ∑ j, (‖(xy j).1‖ + ‖(xy j).2‖) := by
  apply pi_norm_le_iff_of_nonneg (sum_norm_nonneg xy) |>.mpr
  intro i
  have h_single : ‖(xy i).1‖ + ‖(xy i).2‖ ≤ ∑ j, (‖(xy j).1‖ + ‖(xy j).2‖) :=
    Finset.single_le_sum (s := Finset.univ) (f := fun j => ‖(xy j).1‖ + ‖(xy j).2‖)
      (fun j _ => by linarith [norm_nonneg (xy j).1, norm_nonneg (xy j).2])
      (Finset.mem_univ i)
  linarith [norm_nonneg (xy i).1]

/-- For u ≥ 0 and m ≥ 0, we have u ≤ 1 + u^(m+1). -/
lemma le_one_add_rpow {m : ℝ} (hm : 0 ≤ m) (u : ℝ) (hu : 0 ≤ u) :
    u ≤ 1 + u ^ (m + 1) := by
  by_cases h : u ≤ 1
  · have hpow : 0 ≤ u ^ (m + 1) := Real.rpow_nonneg hu _
    linarith
  · have hu1 : 1 ≤ u := le_of_not_ge h
    have : u ≤ u ^ (m + 1) := by
      have : u ^ (1 : ℝ) ≤ u ^ (m + 1) :=
        Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
      simpa [Real.rpow_one] using this
    linarith

/-- `S^(m+1) = S^m * S` for `S ≥ 0` and `m ≥ 0` (real powers). -/
lemma rpow_add_one_eq {m : ℝ} (hm : 0 ≤ m) (S : ℝ) (hS : 0 ≤ S) :
    S ^ (m + 1) = S ^ m * S := by
  have hm_ne : m + (1 : ℝ) ≠ 0 := by linarith
  have h := Real.rpow_add' hS hm_ne
  simpa [Real.rpow_one, mul_comm] using h

-- ═══════════════════════════════════════════════════════════════════════════
-- Differentiability of `v_t` and gradients of the conditional CDFs
-- ═══════════════════════════════════════════════════════════════════════════

/-- A function with values in `[0, 1]` has polynomial growth, with `C = 1`, `m = 0`. -/
lemma bounded_01_polynomial_growth {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖^m) := by
  refine ⟨1, 0, one_pos, le_rfl, ?_⟩
  intro y
  have hfy := hf y
  have hnorm : ‖f y‖ ≤ 1 := by
    have hnonneg : 0 ≤ f y := hfy.1
    have hle : f y ≤ 1 := hfy.2
    have habs : |f y| = f y := abs_of_nonneg hnonneg
    simpa [Real.norm_eq_abs, habs] using hle
  simp only [Real.rpow_zero, one_mul]
  linarith

/-- `v_t = Φ⁻¹ ∘ P_t f` is differentiable at each point, for `t > 0` and `f` a `C²` function
with values in `(0, 1)` whose gradient has polynomial growth. -/
lemma v_t_differentiableAt_of_interior {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (hf_interior : ∀ y, 0 < f y ∧ f y < 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m)) :
    DifferentiableAt ℝ (v_t t f) x := by
  have hf_meas : Measurable f := hf_smooth.continuous.measurable
  have hf_growth := bounded_01_polynomial_growth f hf
  have hPt_diff : DifferentiableAt ℝ (ornsteinUhlenbeck' n t f) x :=
    ornsteinUhlenbeck'_differentiable f t x ht hf_smooth hf_growth hf_grad_growth
  have hPt_pos : 0 < ornsteinUhlenbeck' n t f x :=
    ornsteinUhlenbeck'_pos (fun y => (hf_interior y).1) (fun y => (hf y).2) hf_meas
  have hPt_lt1 : ornsteinUhlenbeck' n t f x < 1 :=
    ornsteinUhlenbeck'_lt_one (fun y => (hf_interior y).2) (fun y => (hf y).1) hf_meas
  have h_quant_diff : DifferentiableAt ℝ stdNormalQuantile (ornsteinUhlenbeck' n t f x) :=
    (stdNormalQuantile_hasDerivAt hPt_pos hPt_lt1).differentiableAt
  change DifferentiableAt ℝ (stdNormalQuantile ∘ ornsteinUhlenbeck' n t f) x
  exact h_quant_diff.comp x hPt_diff

/-- `v_t = Φ⁻¹ ∘ P_t f` is differentiable, under the hypotheses of
`v_t_differentiableAt_of_interior`. -/
lemma v_t_differentiable_of_interior {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t : ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (hf_interior : ∀ y, 0 < f y ∧ f y < 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m)) :
    Differentiable ℝ (v_t t f) :=
  fun x => v_t_differentiableAt_of_interior f t x hf hf_interior ht hf_smooth hf_grad_growth

/-- Gradient of Φ((w - ρv)/σ) with respect to x (where v depends on x):
  ∂/∂xᵢ[Φ((w - ρv(x))/σ)] = -(ρ/σ) · φ((w - ρv(x))/σ) · ∂ᵢv

where σ = √(1-ρ²). -/
lemma gradient_conditionalCDF_x_formula {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (t : ℝ) (x y : Fin n → ℝ) (ρ : ℝ) (w_val : ℝ)
    (hρ : |ρ| < 1)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (hf_interior : ∀ y, 0 < f y ∧ f y < 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m)) :
    let σ := Real.sqrt (1 - ρ^2)
    gradient' (fun x' => stdNormalCDF ((w_val - ρ * v_t t f x') / σ)) x =
      fun i => -(ρ / σ) * stdNormalPDF ((w_val - ρ * v_t t f x) / σ) *
               gradient' (v_t t f) x i := by
  intro σ
  have hv_diff : DifferentiableAt ℝ (v_t t f) x :=
    v_t_differentiableAt_of_interior f t x hf hf_interior ht hf_smooth hf_grad_growth
  have h := gradient_conditionalCDF (v_t t f) (fun _ => w_val) ρ x y hρ hv_diff
  simp only at h ⊢
  exact h

/-- Gradient of Φ((w(y) - ρv)/σ) with respect to y (where w depends on y):
  ∂/∂yᵢ[Φ((w(y) - ρv)/σ)] = (1/σ) · φ((w(y) - ρv)/σ) · ∂ᵢw

where σ = √(1-ρ²). -/
lemma gradient_conditionalCDF_y_formula {n : ℕ}
    (g : (Fin n → ℝ) → ℝ) (t : ℝ) (_x y : Fin n → ℝ) (ρ : ℝ) (v_val : ℝ)
    (hρ : |ρ| < 1)
    (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1)
    (hg_interior : ∀ y, 0 < g y ∧ g y < 1)
    (ht : 0 < t)
    (hg_smooth : ContDiff ℝ 2 g)
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m)) :
    let σ := Real.sqrt (1 - ρ^2)
    gradient' (fun y' => stdNormalCDF ((v_t t g y' - ρ * v_val) / σ)) y =
      fun i => (1 / σ) * stdNormalPDF ((v_t t g y - ρ * v_val) / σ) *
               gradient' (v_t t g) y i := by
  intro σ
  have hw_diff : DifferentiableAt ℝ (v_t t g) y :=
    v_t_differentiableAt_of_interior g t y hg hg_interior ht hg_smooth hg_grad_growth
  have hσ_pos : 0 < σ := by
    simp only [σ]
    apply Real.sqrt_pos_of_pos
    have hρ_sq : ρ^2 < 1 := (sq_lt_one_iff_abs_lt_one ρ).mpr hρ
    linarith
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos
  -- Define inner function h(y') = (v_t t g y' - ρ * v_val) / σ
  let h : (Fin n → ℝ) → ℝ := fun y' => (v_t t g y' - ρ * v_val) / σ
  have h_diff : DifferentiableAt ℝ h y := by
    have h_sub_diff : DifferentiableAt ℝ (fun y' => v_t t g y' - ρ * v_val) y :=
      hw_diff.sub (differentiableAt_const _)
    have h_as_smul : (fun y' => (v_t t g y' - ρ * v_val) / σ) =
        fun y' => σ⁻¹ * (v_t t g y' - ρ * v_val) := by ext y'; ring
    simpa [h, h_as_smul] using h_sub_diff.const_mul σ⁻¹
  have hcomp_diff : DifferentiableAt ℝ (fun y' => stdNormalCDF (h y')) y :=
    (stdNormalCDF_hasDerivAt (h y)).differentiableAt.comp y h_diff
  ext i
  rw [gradient_eq_fderiv i hcomp_diff]
  have h_cdf_deriv : HasDerivAt stdNormalCDF (gaussianPDF01 (h y)) (h y) :=
    stdNormalCDF_hasDerivAt (h y)
  have h_chain : fderiv ℝ (fun y' => stdNormalCDF (h y')) y =
      gaussianPDF01 (h y) • fderiv ℝ h y :=
    (h_cdf_deriv.comp_hasFDerivAt y h_diff.hasFDerivAt).fderiv
  rw [h_chain]
  simp only [smul_apply, smul_eq_mul]
  have h_fderiv_h : fderiv ℝ h y (Pi.single i (1 : ℝ)) =
      (1 / σ) * fderiv ℝ (v_t t g) y (Pi.single i (1 : ℝ)) := by
    have h_sub_diff : DifferentiableAt ℝ (fun y' => v_t t g y' - ρ * v_val) y :=
      hw_diff.sub (differentiableAt_const (ρ * v_val))
    have h_sub_map : fderiv ℝ (fun y' => v_t t g y' - ρ * v_val) y = fderiv ℝ (v_t t g) y := by
      have h_const_fderiv : fderiv ℝ (fun _ : Fin n → ℝ => ρ * v_val) y = 0 :=
        fderiv_const_apply (ρ * v_val)
      change fderiv ℝ ((v_t t g) - fun _ : Fin n → ℝ => ρ * v_val) y =
        fderiv ℝ (v_t t g) y
      simpa [h_const_fderiv] using fderiv_sub hw_diff (differentiableAt_const (ρ * v_val))
    have h_as_smul : (fun y' => (v_t t g y' - ρ * v_val) / σ) =
        fun y' => σ⁻¹ * (v_t t g y' - ρ * v_val) := by ext y'; ring
    have h_mul_map : fderiv ℝ (fun y' => σ⁻¹ * (v_t t g y' - ρ * v_val)) y =
        σ⁻¹ • fderiv ℝ (fun y' => v_t t g y' - ρ * v_val) y :=
      fderiv_const_mul h_sub_diff σ⁻¹
    have h_mul_apply := congrArg (fun L => L (Pi.single i (1 : ℝ))) h_mul_map
    simpa [h, h_as_smul, smul_apply, smul_eq_mul, h_sub_map, div_eq_mul_inv]
      using h_mul_apply
  rw [h_fderiv_h]
  have h_grad_eq : fderiv ℝ (v_t t g) y (Pi.single i (1 : ℝ)) = gradient' (v_t t g) y i :=
    (gradient_eq_fderiv i hw_diff).symm
  rw [h_grad_eq]
  simp only [h, gaussianPDF01_eq_stdNormalPDF, div_eq_mul_inv]
  ring

/-- Gradient of Φ((v(x) - ρw)/σ) with respect to x (where v depends on x), the counterpart
of `gradient_conditionalCDF_x_formula` with the roles of `v` and `w` exchanged:
  ∂/∂xᵢ[Φ((v(x) - ρw)/σ)] = (1/σ) · φ((v(x) - ρw)/σ) · ∂ᵢv

where σ = √(1-ρ²). -/
lemma gradient_conditionalCDF_x_formula' {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (t : ℝ) (x _y : Fin n → ℝ) (ρ : ℝ) (w_val : ℝ)
    (hρ : |ρ| < 1)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (hf_interior : ∀ y, 0 < f y ∧ f y < 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m)) :
    let σ := Real.sqrt (1 - ρ^2)
    gradient' (fun x' => stdNormalCDF ((v_t t f x' - ρ * w_val) / σ)) x =
      fun i => (1 / σ) * stdNormalPDF ((v_t t f x - ρ * w_val) / σ) *
               gradient' (v_t t f) x i := by
  intro σ
  have hv_diff : DifferentiableAt ℝ (v_t t f) x :=
    v_t_differentiableAt_of_interior f t x hf hf_interior ht hf_smooth hf_grad_growth
  have hσ_pos : 0 < σ := by
    simp only [σ]
    apply Real.sqrt_pos_of_pos
    have hρ_sq : ρ^2 < 1 := (sq_lt_one_iff_abs_lt_one ρ).mpr hρ
    linarith
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos
  let h : (Fin n → ℝ) → ℝ := fun x' => (v_t t f x' - ρ * w_val) / σ
  have h_diff : DifferentiableAt ℝ h x := by
    have h_sub_diff : DifferentiableAt ℝ (fun x' => v_t t f x' - ρ * w_val) x :=
      hv_diff.sub (differentiableAt_const _)
    have h_as_smul : (fun x' => (v_t t f x' - ρ * w_val) / σ) =
        fun x' => σ⁻¹ * (v_t t f x' - ρ * w_val) := by ext x'; ring
    simpa [h, h_as_smul] using h_sub_diff.const_mul σ⁻¹
  have hcomp_diff : DifferentiableAt ℝ (fun x' => stdNormalCDF (h x')) x :=
    (stdNormalCDF_hasDerivAt (h x)).differentiableAt.comp x h_diff
  ext i
  rw [gradient_eq_fderiv i hcomp_diff]
  have h_cdf_deriv : HasDerivAt stdNormalCDF (gaussianPDF01 (h x)) (h x) :=
    stdNormalCDF_hasDerivAt (h x)
  have h_chain : fderiv ℝ (fun x' => stdNormalCDF (h x')) x =
      gaussianPDF01 (h x) • fderiv ℝ h x :=
    (h_cdf_deriv.comp_hasFDerivAt x h_diff.hasFDerivAt).fderiv
  rw [h_chain]
  simp only [smul_apply, smul_eq_mul]
  have h_fderiv_h : fderiv ℝ h x (Pi.single i (1 : ℝ)) =
      (1 / σ) * fderiv ℝ (v_t t f) x (Pi.single i (1 : ℝ)) := by
    have h_sub_diff : DifferentiableAt ℝ (fun x' => v_t t f x' - ρ * w_val) x :=
      hv_diff.sub (differentiableAt_const (ρ * w_val))
    have h_sub_map : fderiv ℝ (fun x' => v_t t f x' - ρ * w_val) x = fderiv ℝ (v_t t f) x := by
      have h_const_fderiv : fderiv ℝ (fun _ : Fin n → ℝ => ρ * w_val) x = 0 :=
        fderiv_const_apply (ρ * w_val)
      change fderiv ℝ ((v_t t f) - fun _ : Fin n → ℝ => ρ * w_val) x =
        fderiv ℝ (v_t t f) x
      simpa [h_const_fderiv] using fderiv_sub hv_diff (differentiableAt_const (ρ * w_val))
    have h_as_smul : (fun x' => (v_t t f x' - ρ * w_val) / σ) =
        fun x' => σ⁻¹ * (v_t t f x' - ρ * w_val) := by ext x'; ring
    have h_mul_map : fderiv ℝ (fun x' => σ⁻¹ * (v_t t f x' - ρ * w_val)) x =
        σ⁻¹ • fderiv ℝ (fun x' => v_t t f x' - ρ * w_val) x :=
      fderiv_const_mul h_sub_diff σ⁻¹
    have h_mul_apply := congrArg (fun L => L (Pi.single i (1 : ℝ))) h_mul_map
    simpa [h, h_as_smul, smul_apply, smul_eq_mul, h_sub_map, div_eq_mul_inv]
      using h_mul_apply
  rw [h_fderiv_h]
  have h_grad_eq : fderiv ℝ (v_t t f) x (Pi.single i (1 : ℝ)) = gradient' (v_t t f) x i :=
    (gradient_eq_fderiv i hv_diff).symm
  rw [h_grad_eq]
  simp only [h, gaussianPDF01_eq_stdNormalPDF, div_eq_mul_inv]
  ring

/-- Gradient of Φ((v - ρw(y))/σ) with respect to y (where w depends on y), the counterpart
of `gradient_conditionalCDF_y_formula` with the roles of `v` and `w` exchanged:
  ∂/∂yᵢ[Φ((v - ρw(y))/σ)] = -(ρ/σ) · φ((v - ρw(y))/σ) · ∂ᵢw

where σ = √(1-ρ²). -/
lemma gradient_conditionalCDF_y_formula' {n : ℕ}
    (g : (Fin n → ℝ) → ℝ) (t : ℝ) (_x y : Fin n → ℝ) (ρ : ℝ) (v_val : ℝ)
    (hρ : |ρ| < 1)
    (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1)
    (hg_interior : ∀ y, 0 < g y ∧ g y < 1)
    (ht : 0 < t)
    (hg_smooth : ContDiff ℝ 2 g)
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m)) :
    let σ := Real.sqrt (1 - ρ^2)
    gradient' (fun y' => stdNormalCDF ((v_val - ρ * v_t t g y') / σ)) y =
      fun i => -(ρ / σ) * stdNormalPDF ((v_val - ρ * v_t t g y) / σ) *
               gradient' (v_t t g) y i := by
  intro σ
  have hw_diff : DifferentiableAt ℝ (v_t t g) y :=
    v_t_differentiableAt_of_interior g t y hg hg_interior ht hg_smooth hg_grad_growth
  have hσ_pos : 0 < σ := by
    simp only [σ]
    apply Real.sqrt_pos_of_pos
    have hρ_sq : ρ^2 < 1 := (sq_lt_one_iff_abs_lt_one ρ).mpr hρ
    linarith
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos
  let h : (Fin n → ℝ) → ℝ := fun y' => (v_val - ρ * v_t t g y') / σ
  have h_diff : DifferentiableAt ℝ h y := by
    have h_sub_diff : DifferentiableAt ℝ (fun y' => v_val - ρ * v_t t g y') y :=
      (differentiableAt_const _).sub (hw_diff.const_mul ρ)
    have h_as_smul : (fun y' => (v_val - ρ * v_t t g y') / σ) =
        fun y' => σ⁻¹ * (v_val - ρ * v_t t g y') := by ext y'; ring
    simpa [h, h_as_smul] using h_sub_diff.const_mul σ⁻¹
  have hcomp_diff : DifferentiableAt ℝ (fun y' => stdNormalCDF (h y')) y :=
    (stdNormalCDF_hasDerivAt (h y)).differentiableAt.comp y h_diff
  ext i
  rw [gradient_eq_fderiv i hcomp_diff]
  have h_cdf_deriv : HasDerivAt stdNormalCDF (gaussianPDF01 (h y)) (h y) :=
    stdNormalCDF_hasDerivAt (h y)
  have h_chain : fderiv ℝ (fun y' => stdNormalCDF (h y')) y =
      gaussianPDF01 (h y) • fderiv ℝ h y :=
    (h_cdf_deriv.comp_hasFDerivAt y h_diff.hasFDerivAt).fderiv
  rw [h_chain]
  simp only [smul_apply, smul_eq_mul]
  have h_fderiv_h : fderiv ℝ h y (Pi.single i (1 : ℝ)) =
      -(ρ / σ) * fderiv ℝ (v_t t g) y (Pi.single i (1 : ℝ)) := by
    have h_sub_diff : DifferentiableAt ℝ (fun y' => v_val - ρ * v_t t g y') y :=
      (differentiableAt_const v_val).sub (hw_diff.const_mul ρ)
    have h_as_smul : (fun y' => (v_val - ρ * v_t t g y') / σ) =
        fun y' => σ⁻¹ * (v_val - ρ * v_t t g y') := by ext y'; ring
    have h_sub_fderiv : fderiv ℝ (fun y' => v_val - ρ * v_t t g y') y =
        -ρ • fderiv ℝ (v_t t g) y := by
      have h_const_fderiv : fderiv ℝ (fun _ : Fin n → ℝ => v_val) y = 0 :=
        fderiv_const_apply v_val
      have h_mul_fderiv : fderiv ℝ (fun y' => ρ * v_t t g y') y = ρ • fderiv ℝ (v_t t g) y :=
        fderiv_const_mul hw_diff ρ
      have h_sub := fderiv_sub (differentiableAt_const v_val) (hw_diff.const_mul ρ)
      have h_eq_fun : (fun y' => v_val - ρ * v_t t g y') = ((fun _ => v_val) - (fun y' => ρ * v_t t g y')) := rfl
      rw [h_eq_fun, h_sub, h_const_fderiv, h_mul_fderiv, zero_sub]
      exact (neg_smul ρ (fderiv ℝ (v_t t g) y)).symm
    have h_mul_map : fderiv ℝ (fun y' => σ⁻¹ * (v_val - ρ * v_t t g y')) y =
        σ⁻¹ • fderiv ℝ (fun y' => v_val - ρ * v_t t g y') y :=
      fderiv_const_mul h_sub_diff σ⁻¹
    have h_mul_apply := congrArg (fun L => L (Pi.single i (1 : ℝ))) h_mul_map
    simp [h, h_as_smul, smul_apply, smul_eq_mul, h_sub_fderiv,
          div_eq_mul_inv] at h_mul_apply ⊢
    linarith
  rw [h_fderiv_h]
  have h_grad_eq : fderiv ℝ (v_t t g) y (Pi.single i (1 : ℝ)) = gradient' (v_t t g) y i :=
    (gradient_eq_fderiv i hw_diff).symm
  rw [h_grad_eq]
  simp only [h, gaussianPDF01_eq_stdNormalPDF, div_eq_mul_inv]
  ring



end Gaussian
