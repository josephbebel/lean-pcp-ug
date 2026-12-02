import Gaussian.RobustBorell.SmoothedHalfspace.DerivChainCdf

/-!
# From the derivative chain to a smoothed halfspace

`section6_smoothed_halfspace_l2_of_derivative_chain` (Section 6 of Mossel–Neeman, *Robust
optimality of Gaussian noise stability*): under the hypotheses of
`section6_cdfAffine_l2_of_derivative_chain` and `E[∇v_t] ≠ 0`, `P_t f` is close in `L²` to a
smoothed halfspace `P_{t'} 1_B` at the matching-slope time `t' = timeOfSlope ‖E[∇v_t]‖₂`, with
the same error. The proof applies `section6_chain_to_smoothed_halfspace_l2` with the uniform
energy bound `(2 k_t t)²`.
-/

open Finset

namespace Gaussian.RobustBorell

open Classical
open scoped BigOperators
open BigOperators Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- Under the hypotheses of `section6_cdfAffine_l2_of_derivative_chain` and `E[∇v_t] ≠ 0`,
there is a halfspace `{⟨a, x⟩ ≥ b}` such that, at `t' = timeOfSlope ‖E[∇v_t]‖₂`,
`‖P_t f - P_{t'} 1_{⟨a, x⟩ ≥ b}‖₂` is at most the error
`(2π)^{-1/2} · √(1 / (4(1 - ρ))) · √(((2 k_t t)²)^{1-r} · C δ)` of that theorem. -/
theorem section6_smoothed_halfspace_l2_of_derivative_chain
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
    -- Regularity of `v_t` for the Poincaré step:
    (hvtData : VtHermiteAffineData n t f)
    -- Nonzero slope, so that `timeOfSlope ‖E[∇v_t]‖₂` is positive:
    (hg_nonzero : (expectedGradient (n := n) (v_t t f)) ≠ 0) :
    ∃ (t' : ℝ) (a : Fin n → ℝ) (b : ℝ),
      t' = timeOfSlope (slopeNorm (n := n) (expectedGradient (n := n) (v_t t f))) ∧
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t f)
          (ornsteinUhlenbeck' n t' (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.sqrt (1 / (4 * (1 - ρ))) *
                Real.sqrt ((((2 * k_t t) ^ 2) ^ (1 - r)) * (C * δ))) := by
  classical
  set B : ℝ := (2 * k_t t) ^ 2
  have hB_pos : 0 < B := by
    have h2k : 0 < 2 * k_t t := by nlinarith [k_t_pos t ht]
    have hsq : 0 < (2 * k_t t) ^ (2 : ℕ) := pow_pos h2k _
    simpa [B] using hsq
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
  obtain ⟨t', a, b, ht', hclose⟩ :=
    section6_chain_to_smoothed_halfspace_l2 (n := n)
      (f := f) (ρ := ρ) (hρ := hρ) (t := t) (hPt_interior := hPt_interior)
      (r := r) (C := C) (δ := δ) (hr0 := hr0) (hr1 := hr1)
      (B := B) (hB := hB_pos) (hgrad_leB := hgrad_leB) (hgrad_meas := hgrad_meas)
      (h_grad_r := h_grad_r)
      (hvtData := hvtData)
      (hg_nonzero := hg_nonzero)
  refine ⟨t', a, b, ht', ?_⟩
  simpa [B] using hclose

end

end Gaussian.RobustBorell
