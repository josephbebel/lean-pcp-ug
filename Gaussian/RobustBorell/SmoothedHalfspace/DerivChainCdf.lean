import Gaussian.RobustBorell.SmoothedHalfspace.FromChain
import Gaussian.RobustBorell.Base.EnergyBound
import Gaussian.Measure.Basic
import Gaussian.Hermite.Multi.Coeff
import Gaussian.Hermite.Multi.Index

/-!
# From the derivative chain to a CDF-affine approximation

`section6_cdfAffine_l2_of_derivative_chain` (Section 6 of Mossel–Neeman, *Robust optimality of
Gaussian noise stability*): if the correlated gradient-difference energy
`‖∇v_t(X) - ∇v_t(Y)‖²` of `v_t = Φ⁻¹ ∘ P_t f` has a small `r`-moment (the output of the
derivative chain), then `P_t f` is close in `L²` to `Φ(affineOfExpectedGradient (v_t t f))`.
The proof bounds the energy uniformly by `(2 k_t t)²`, passes from the `r`-moment to the first
moment, and applies the Poincaré inequality for correlated Gaussians
(`poincare_to_cdf_affineApprox`).
-/

open Finset

namespace Gaussian.RobustBorell

open Classical
open scoped BigOperators
open BigOperators Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- Let `f` take values in `(0,1)`, be measurable and `C²` with polynomially growing gradient,
let `0 < ρ < 1`, `0 < t`, `0 < r < 1`, and let `v_t` satisfy `VtHermiteAffineData`. If
`E_ρ[‖∇v_t(X) - ∇v_t(Y)‖^{2r}] ≤ C δ`, then `‖P_t f - Φ(⟨E[∇v_t], x⟩ + E[v_t])‖₂` is at most
`(2π)^{-1/2} · √(1 / (4(1 - ρ))) · √(((2 k_t t)²)^{1-r} · C δ)`. -/
theorem section6_cdfAffine_l2_of_derivative_chain
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (t : ℝ) (ht : 0 < t)
    (hPt_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo 0 1)
    -- Regularity hypotheses used for the uniform bound on the gradient energy:
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' f y j‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    -- The correlated `r`-moment bound on the gradient-difference energy (from the derivative chain):
    (r C δ : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (h_grad_r :
      gaussianExpectation (n := n) ρ (fun x y =>
        (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r) ≤ C * δ)
    -- Standard Hermite/Poincaré side conditions:
    (hvtData : VtHermiteAffineData n t f) :
    gaussianL2Distance' n
        (ornsteinUhlenbeck' n t f)
        (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t f) x)) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.sqrt (1 / (4 * (1 - ρ))) *
          Real.sqrt ((((2 * k_t t) ^ 2) ^ (1 - r)) * (C * δ))) := by
  classical
  -- Step 1: derive a dimension-free uniform bound `Energy ≤ B`.
  set B : ℝ := (2 * k_t t) ^ 2
  have hB_pos : 0 < B := by
    have hk : 0 < (2 * k_t t) ^ 2 := by
      have h2k : 0 < 2 * k_t t := by nlinarith [k_t_pos t ht]
      have : 0 < (2 * k_t t) ^ (2 : ℕ) := pow_pos h2k _
      simpa using this
    simpa [B] using hk
  have hf_bound : ∀ x, f x ∈ Set.Icc 0 1 := fun x => ⟨(hf_range x).1, (hf_range x).2⟩
  have hgrad_leB : ∀ x y,
      (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ≤ B := by
    intro x y
    simpa [B, gradEnergy] using
      (gradEnergy_v_t_le_four_mul_k_t_sq (n := n) (t := t) ht (f := f)
        hf_smooth hf_bound hf_grad_growth hPt_interior x y)

  have hgrad_meas :
      Measurable fun xy : Fin n → ℝ × ℝ =>
        (∑ i : Fin n,
          (gradient' (v_t t f) (fun j => (xy j).1) i -
              gradient' (v_t t f) (fun j => (xy j).2) i) ^ 2) := by
    simpa [gradEnergy] using
      (measurable_gradEnergy_v_t_bivariate (n := n) (t := t) ht (f := f)
        (hf := hf_range) (hf_interior := hf_strict) (hf_smooth := hf_smooth)
        (hf_meas := hf_meas) (hf_grad_growth := hf_grad_growth))

  -- Step 2: pass from `r`-moment to first-moment energy.
  have hgrad0 :
      ∀ x y,
        0 ≤ (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) := by
    intro x y
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hgrad_first :
      gaussianExpectation (n := n) ρ (fun x y =>
          ∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ≤
        (B ^ (1 - r)) * (C * δ) :=
    energy_le_of_rmoment_le (n := n)
      (ρ := ρ) (r := r) (C := C) (δ := δ) (B := B)
      (hr0 := hr0) (hr1 := hr1) (hB := hB_pos)
      (E := fun x y => ∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2)
      (hE_meas := by simpa using hgrad_meas)
      (hE0 := hgrad0) (hEB := hgrad_leB) (hEr := h_grad_r)

  -- Step 3: apply the correlated Poincaré/Hermite CDF-affine approximation.
  have hPt_eq : ornsteinUhlenbeck' n t f = fun x => stdNormalCDF ((v_t t f) x) :=
    ornsteinUhlenbeck'_eq_stdNormalCDF_v_t_of_interior (n := n) f t hPt_interior
  have h_cdf_close_vt :
      gaussianL2Distance' n
          (fun x => stdNormalCDF ((v_t t f) x))
          (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t f) x)) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.sqrt (1 / (4 * (1 - ρ))) * Real.sqrt ((B ^ (1 - r)) * (C * δ))) :=
    poincare_to_cdf_affineApprox (n := n) (v := v_t t f) (ρ := ρ) hρ
      hvtData ((B ^ (1 - r)) * (C * δ)) hgrad_first
  have h_cdf_close_vt' :
      gaussianL2Distance' n
          (fun x => stdNormalCDF ((v_t t f) x))
          (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t f) x)) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.sqrt (1 / (4 * (1 - ρ))) * Real.sqrt ((((2 * k_t t) ^ 2) ^ (1 - r)) * (C * δ))) := by
    simpa [B, mul_assoc, mul_left_comm, mul_comm] using h_cdf_close_vt

  -- Replace `P_t f` by `Φ ∘ v_t` to match the Poincaré/CDF statement.
  rw [hPt_eq]
  exact h_cdf_close_vt'

end

end Gaussian.RobustBorell
