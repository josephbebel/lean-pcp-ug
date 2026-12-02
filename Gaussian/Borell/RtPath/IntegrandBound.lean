import Gaussian.OU.PolynomialGrowth.BorellJMeasurability
import Gaussian.Borell.J.Range
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Gaussian.Borell.RtPath.CoeffAlgebra
import Gaussian.Borell.RtPath.IntegrandBoundHelpers
import Gaussian.Borell.RtPath.WindowControl
import Gaussian.Borell.RtPath.ConstantControl
import Gaussian.Borell.RtPath.Envelope

/-!
# Domination of the `R_t` integrand derivative

For every `s ≥ t/2 > 0`, the derivative `∂_s J(P_s f(x), P_s g(y))` is bounded by the
integrable envelope `K (1 + Σⱼ (‖xⱼ‖ + ‖yⱼ‖))^(m+1)`, with `K` independent of `s`
(`R_t_deriv_helpers.F'_norm_le_bound`).
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

namespace R_t_deriv_helpers

/-- Domination for the Leibniz rule. Let `f, g` be measurable `C³` functions with values in
`(0, 1)` whose gradients satisfy `‖∇f(y)ᵢ‖ ≤ Cf (1 + ‖y‖^mf)` and `‖∇g(y)ᵢ‖ ≤ Cg (1 + ‖y‖^mg)`,
and let `m = max mf mg`. For `0 < ρ < 1` and `s ≥ t/2 > 0`,

  `|∂_s J(P_s f(x), P_s g(y))| ≤ K (1 + Σᵢ (‖xᵢ‖ + ‖yᵢ‖))^(m+1)`,

with the `s`-independent constant `K` of `K_nonneg`. This is the derivative bound required by
`hasDerivAt_integral_of_dominated_loc_of_deriv_le`. The proof combines `F'_triangle_ineq`, the
time-derivative bound `ornsteinUhlenbeck'_deriv_bound`, and the constant bounds of
`Gaussian.Borell.RtPath.ConstantControl`. -/
lemma F'_norm_le_bound
    (f g : (Fin n → ℝ) → ℝ)
    (s t ρ Cf Cg mf mg m : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (hf_meas : Measurable f)
    (hg_meas : Measurable g)
    (hf_smooth : ContDiff ℝ 3 f)
    (hg_smooth : ContDiff ℝ 3 g)
    (hCf_pos : 0 < Cf) (hCg_pos : 0 < Cg)
    (hmf_nonneg : 0 ≤ mf) (hmg_nonneg : 0 ≤ mg)
    (hf_grad_bound : ∀ i y, ‖gradient' f y i‖ ≤ Cf * (1 + ‖y‖^mf))
    (hg_grad_bound : ∀ i y, ‖gradient' g y i‖ ≤ Cg * (1 + ‖y‖^mg))
    (ht : 0 < t)
    (hs_pos : 0 < s) (hs_ge : t / 2 ≤ s)
    (hm_eq : m = max mf mg)
    (xy : Fin n → ℝ × ℝ) :
    let x_coords := fun i => (xy i).1
    let y_coords := fun i => (xy i).2
    let F'_val := deriv (fun u => borellJ u (ornsteinUhlenbeck' n s g y_coords) ρ)
                        (ornsteinUhlenbeck' n s f x_coords) *
                  deriv (fun s' => ornsteinUhlenbeck' n s' f x_coords) s +
                  deriv (fun v => borellJ (ornsteinUhlenbeck' n s f x_coords) v ρ)
                        (ornsteinUhlenbeck' n s g y_coords) *
                  deriv (fun s' => ornsteinUhlenbeck' n s' g y_coords) s
    let C := max Cf Cg
    let γn_unif := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let ρ_max := Real.exp (-t / 2)
    let σ_min := Real.sqrt (1 - Real.exp (-t))
    let kmax_max := Real.exp (-t) / σ_min
    let C0_max := 1 + 2 * (2 : ℝ)^m
    let Cz_max := ∫ z, (1 + ‖z‖^(m + 1)) ∂γn_unif
    let CxConst_max := 8 * (n : ℝ) * C * C0_max * (ρ_max + kmax_max)
    let K := 2 * (CxConst_max * (2 * Cz_max + 1) + 1)
    |F'_val| ≤ K * (1 + ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖))^(m + 1) := by
  intro x_coords y_coords F'_val C γn_unif ρ_max σ_min kmax_max C0_max Cz_max CxConst_max K
  have hρ_abs : |ρ| < 1 := abs_lt.mpr ⟨by linarith [hρ.1], hρ.2⟩
  have hPf_s : 0 < ornsteinUhlenbeck' n s f x_coords ∧ ornsteinUhlenbeck' n s f x_coords < 1 :=
    ⟨ornsteinUhlenbeck'_pos (fun y => (hf_interior y).1) (fun y => (hf y).2) hf_meas,
     ornsteinUhlenbeck'_lt_one (fun y => (hf_interior y).2) (fun y => (hf y).1) hf_meas⟩
  have hPg_s : 0 < ornsteinUhlenbeck' n s g y_coords ∧ ornsteinUhlenbeck' n s g y_coords < 1 :=
    ⟨ornsteinUhlenbeck'_pos (fun y => (hg_interior y).1) (fun y => (hg y).2) hg_meas,
     ornsteinUhlenbeck'_lt_one (fun y => (hg_interior y).2) (fun y => (hg y).1) hg_meas⟩
  have h_Jx_bound : |deriv (fun u => borellJ u (ornsteinUhlenbeck' n s g y_coords) ρ)
                          (ornsteinUhlenbeck' n s f x_coords)| ≤ 1 :=
    borellJ_partial_x_abs_le_one _ _ _ hρ_abs hPf_s hPg_s
  have h_Jy_bound : |deriv (fun v => borellJ (ornsteinUhlenbeck' n s f x_coords) v ρ)
                          (ornsteinUhlenbeck' n s g y_coords)| ≤ 1 :=
    borellJ_partial_y_abs_le_one _ _ _ hρ_abs hPf_s hPg_s
  have h_tri : |F'_val| ≤ |deriv (fun s' => ornsteinUhlenbeck' n s' f x_coords) s| +
      |deriv (fun s' => ornsteinUhlenbeck' n s' g y_coords) s| :=
    F'_triangle_ineq _ _ _ _ h_Jx_bound h_Jy_bound
  have hf_deriv_bound := ornsteinUhlenbeck'_deriv_bound f s x_coords Cf mf hf hs_pos hf_smooth
    hCf_pos hmf_nonneg hf_grad_bound
  have hg_deriv_bound := ornsteinUhlenbeck'_deriv_bound g s y_coords Cg mg hg hs_pos hg_smooth
    hCg_pos hmg_nonneg hg_grad_bound
  have hmf_le : mf ≤ m := by
    simp only [hm_eq]
    exact le_max_left _ _
  have hmg_le : mg ≤ m := by
    simp only [hm_eq]
    exact le_max_right _ _
  have hmf_one_le : 1 ≤ mf + 1 := by linarith [hmf_nonneg]
  have hmg_one_le : 1 ≤ mg + 1 := by linarith [hmg_nonneg]
  let ρ_s : ℝ := Real.exp (-s)
  let σ_s : ℝ := Real.sqrt (1 - Real.exp (-2 * s))
  let kmax_s : ℝ := |Real.exp (-2 * s) / σ_s|
  let C0f : ℝ := 1 + (2 : ℝ)^mf + (2 : ℝ)^mf * |ρ_s|^mf
  let C0g : ℝ := 1 + (2 : ℝ)^mg + (2 : ℝ)^mg * |ρ_s|^mg
  let Czf : ℝ := ∫ z, (1 + ‖z‖^(mf + 1)) ∂γn_unif
  let CxConstf : ℝ := 8 * (n : ℝ) * Cf * C0f * (|ρ_s| + kmax_s)
  let Czg : ℝ := ∫ z, (1 + ‖z‖^(mg + 1)) ∂γn_unif
  let CxConstg : ℝ := 8 * (n : ℝ) * Cg * C0g * (|ρ_s| + kmax_s)
  have h_x_bound := x_coords_poly_bound xy mf m hmf_nonneg hmf_le hmf_one_le
  have h_y_bound := y_coords_poly_bound xy mg m hmg_nonneg hmg_le hmg_one_le
  have hCxConstf_nn : 0 ≤ CxConstf := by
    have hsum_nn := rho_kmax_sum_nonneg s hs_pos
    have hC0f_nn := C0f_nonneg mf ρ_s
    have hA : 0 ≤ (8 : ℝ) * (n : ℝ) := mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (Nat.cast_nonneg n)
    simp only [CxConstf]
    exact mul_nonneg (mul_nonneg (mul_nonneg hA (le_of_lt hCf_pos)) hC0f_nn) hsum_nn
  have hCxConstg_nn : 0 ≤ CxConstg := by
    have hsum_nn := rho_kmax_sum_nonneg s hs_pos
    have hC0g_nn := C0f_nonneg mg ρ_s
    have hA : 0 ≤ (8 : ℝ) * (n : ℝ) := mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (Nat.cast_nonneg n)
    simp only [CxConstg]
    exact mul_nonneg (mul_nonneg (mul_nonneg hA (le_of_lt hCg_pos)) hC0g_nn) hsum_nn
  let Cf' : ℝ := CxConstf * (Czf + 1) + 1
  let Cg' : ℝ := CxConstg * (Czg + 1) + 1
  have hCf'_nn : 0 ≤ Cf' := Cf'_nonneg CxConstf Czf hCxConstf_nn (Cz_max_nonneg (n := n) mf)
  have hCg'_nn : 0 ≤ Cg' := Cf'_nonneg CxConstg Czg hCxConstg_nn (Cz_max_nonneg (n := n) mg)
  have hCf'_Cg'_le : Cf' + Cg' ≤ K := by
    simpa [ρ_s, σ_s, kmax_s, C0f, γn_unif, Czf, CxConstf, Cf', C0g, Czg, CxConstg, Cg',
      C, ρ_max, σ_min, kmax_max, C0_max, Cz_max, CxConst_max, K]
      using F'_constant_sum_le_K s t Cf Cg mf mg m n hCf_pos hCg_pos hmf_nonneg hmg_nonneg
        hs_pos ht hs_ge hm_eq
  exact F'_final_combine xy mf mg m Cf' Cg' K F'_val
    (deriv (fun s' => ornsteinUhlenbeck' n s' f x_coords) s)
    (deriv (fun s' => ornsteinUhlenbeck' n s' g y_coords) s)
    h_tri hf_deriv_bound hg_deriv_bound hCf'_nn hCg'_nn h_x_bound h_y_bound hCf'_Cg'_le

end R_t_deriv_helpers

end Gaussian
