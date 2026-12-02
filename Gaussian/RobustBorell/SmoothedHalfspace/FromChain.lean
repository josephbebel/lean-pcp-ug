import Gaussian.RobustBorell.Slope.Statements
import Gaussian.RobustBorell.Poincare.ToSmoothedHalfspace
import Gaussian.RobustBorell.Slope.PoincareBridge
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Gaussian.Measure.Basic
import Gaussian.Hermite.Multi.Coeff
import Gaussian.Hermite.Multi.Index

/-!
# From the derivative chain to a smoothed halfspace in `L²`

A step of the one-function argument in Section 6 of Mossel–Neeman, *Robust optimality of
Gaussian noise stability*. The derivative chain gives a time `t` at which the correlated
`r`-moment `E_ρ[(∑ᵢ (∂ᵢ v(X) - ∂ᵢ v(Y))²)^r]` of `v = v_t t f` is at most `C δ`.

* `energy_le_of_rmoment_le`: if the energy is bounded by `B`, its first moment is at most
  `B^{1-r} · C δ`.
* `section6_chain_to_smoothed_halfspace_l2`: combined with the Poincaré step
  (`poincare_to_smoothedHalfspace_at_timeOfSlope`), `P_t f` is close in `L²` to a smoothed
  halfspace `P_{t'} 1_B` at the matching-slope time `t' = timeOfSlope ‖E[∇v_t]‖₂`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

noncomputable section

/-!
## From `r`-moment to first moment

For `0 ≤ E ≤ B` and `0 < r < 1` the pointwise bound `E ≤ B^{1-r} E^r` holds; integrating it
turns `E_ρ[E^r] ≤ C δ` into `E_ρ[E] ≤ B^{1-r} C δ`.
-/

/-- If `0 ≤ E ≤ B` with `B > 0`, `0 < r < 1`, `E` is measurable on the product space and
`E_ρ[E^r] ≤ C δ`, then `E_ρ[E] ≤ B^{1-r} · C δ`. -/
lemma energy_le_of_rmoment_le
    {ρ r C δ B : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hB : 0 < B)
    (E : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hE_meas :
      Measurable fun xy : Fin n → ℝ × ℝ => E (fun i => (xy i).1) (fun i => (xy i).2))
    (hE0 : ∀ x y, 0 ≤ E x y)
    (hEB : ∀ x y, E x y ≤ B)
    (hEr :
      gaussianExpectation (n := n) ρ (fun x y => (E x y) ^ r) ≤ C * δ) :
    gaussianExpectation (n := n) ρ (fun x y => E x y) ≤ (B ^ (1 - r)) * (C * δ) := by
  classical
  -- Let `μ` be the correlated bivariate Gaussian measure.
  let μ : MeasureTheory.Measure (Fin n → ℝ × ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  have hμ : MeasureTheory.IsFiniteMeasure μ := by
    infer_instance
  let F : (Fin n → ℝ × ℝ) → ℝ := fun xy => E (fun i => (xy i).1) (fun i => (xy i).2)

  have hF0 : ∀ xy, 0 ≤ F xy := by
    intro xy
    exact hE0 (fun i => (xy i).1) (fun i => (xy i).2)
  have hFB : ∀ xy, F xy ≤ B := by
    intro xy
    exact hEB (fun i => (xy i).1) (fun i => (xy i).2)

  -- Pointwise: `F ≤ B^(1-r) * F^r` (valid since `0 ≤ F ≤ B` and `0 < r < 1`).
  have h_point : ∀ xy, F xy ≤ (B ^ (1 - r)) * (F xy) ^ r := by
    intro xy
    have hF0' : 0 ≤ F xy := hF0 xy
    have hFB' : F xy ≤ B := hFB xy
    -- Normalize: `u = F/B ∈ [0,1]`, then `u ≤ u^r`, hence `F = B*u ≤ B*u^r = B^(1-r) * F^r`.
    have hB0 : 0 ≤ B := hB.le
    by_cases hFz : F xy = 0
    · -- `F = 0`: the right-hand side is nonnegative.
      have hB1r0 : 0 ≤ B ^ (1 - r) := Real.rpow_nonneg hB0 _
      have h0r0 : 0 ≤ (0 : ℝ) ^ r := Real.rpow_nonneg (by simp) _
      simpa [hFz] using (mul_nonneg hB1r0 h0r0)
    · have hFpos : 0 < F xy := lt_of_le_of_ne hF0' (Ne.symm hFz)
      set u : ℝ := (F xy) / B
      have hu_pos : 0 < u := by
        have : 0 < (F xy) / B := div_pos hFpos hB
        simpa [u] using this
      have hu_le1 : u ≤ 1 := by
        -- `F ≤ B` and `B>0` imply `F/B ≤ 1`.
        have : (F xy) / B ≤ B / B := by
          exact div_le_div_of_nonneg_right hFB' hB0
        simpa [u, div_self hB.ne'] using this
      have hr_le1 : r ≤ (1 : ℝ) := le_of_lt hr1
      have hu_pow : u ≤ u ^ r := by
        -- `u^1 ≤ u^r` since `u ∈ (0,1]` and `r ≤ 1`.
        have : u ^ (1 : ℝ) ≤ u ^ r :=
          Real.rpow_le_rpow_of_exponent_ge hu_pos (by linarith) hr_le1
        simpa using this
      have hF_le : F xy ≤ B * (u ^ r) := by
        -- `F = B*u ≤ B*u^r`
        have hmul : B * u ≤ B * (u ^ r) := mul_le_mul_of_nonneg_left hu_pow hB0
        have hBu : B * u = F xy := by
          have hBne : B ≠ 0 := hB.ne'
          simp [u, div_eq_mul_inv, mul_comm, hBne]
        simpa [hBu] using hmul
      -- Rewrite `B * (u^r)` as `B^(1-r) * F^r`.
      have hBr0 : 0 ≤ B ^ r := Real.rpow_nonneg hB0 _
      have hB1r0 : 0 ≤ B ^ (1 - r) := Real.rpow_nonneg hB0 _
      have hu_r : u ^ r = (F xy) ^ r / B ^ r := by
        -- `(F/B)^r = F^r / B^r`
        have : (F xy / B) ^ r = (F xy) ^ r / B ^ r := by
          simp [Real.div_rpow hF0' hB0]
        simpa [u] using this
      calc
        F xy ≤ B * (u ^ r) := hF_le
        _ = B * ((F xy) ^ r / B ^ r) := by simp [hu_r]
        _ = (B / B ^ r) * (F xy) ^ r := by
              ring_nf
        _ = (B ^ (1 - r)) * (F xy) ^ r := by
              -- `B / B^r = B^(1-r)` for `B>0`.
              have : B ^ (1 - r) = B / B ^ r := by
                simp [Real.rpow_sub hB (1 : ℝ) r, Real.rpow_one]
              simp [this]

  -- Integrability of `G := B^(1-r) * F^r` by a uniform bound (finite measure).
  have hG_int :
      MeasureTheory.Integrable (fun xy : Fin n → ℝ × ℝ => (B ^ (1 - r)) * (F xy) ^ r) μ := by
    have hG_meas :
        MeasureTheory.AEStronglyMeasurable (fun xy : Fin n → ℝ × ℝ => (B ^ (1 - r)) * (F xy) ^ r) μ := by
      have : Measurable (fun xy : Fin n → ℝ × ℝ => (B ^ (1 - r)) * (F xy) ^ r) := by
        -- `F` is measurable, hence so are `F^r` and the constant multiple.
        have hFr : Measurable fun xy : Fin n → ℝ × ℝ => (F xy) ^ r := by
          simpa [F] using (hE_meas.pow_const r)
        exact measurable_const.mul hFr
      exact this.aestronglyMeasurable
    refine MeasureTheory.Integrable.of_bound (μ := μ) (E := ℝ) hG_meas B ?_
    filter_upwards with xy
    have hF0' : 0 ≤ F xy := hF0 xy
    have hFB' : F xy ≤ B := hFB xy
    have hB0 : 0 ≤ B := hB.le
    have hBr : (F xy) ^ r ≤ B ^ r :=
      Real.rpow_le_rpow hF0' hFB' (le_of_lt hr0)
    have hB1r0 : 0 ≤ B ^ (1 - r) := Real.rpow_nonneg hB0 _
    have hBr0 : 0 ≤ B ^ r := Real.rpow_nonneg hB0 _
    have hG0 : 0 ≤ (B ^ (1 - r)) * (F xy) ^ r := mul_nonneg hB1r0 (Real.rpow_nonneg hF0' _)
    have hG_le : (B ^ (1 - r)) * (F xy) ^ r ≤ (B ^ (1 - r)) * (B ^ r) :=
      mul_le_mul_of_nonneg_left hBr hB1r0
    have hG_le' : (B ^ (1 - r)) * (B ^ r) = B := by
      -- `B^(1-r) * B^r = B^((1-r)+r) = B^1 = B`.
      calc
        B ^ (1 - r) * B ^ r = B ^ ((1 - r) + r) := by
          symm
          exact Real.rpow_add hB (1 - r) r
        _ = B ^ (1 : ℝ) := by
          congr 1
          linarith
        _ = B := by simp
    have h_norm :
        ‖(B ^ (1 - r)) * (F xy) ^ r‖ = (B ^ (1 - r)) * (F xy) ^ r := by
      rw [Real.norm_eq_abs, abs_of_nonneg hG0]
    rw [h_norm]
    exact le_trans hG_le (by simp [hG_le'])

  -- Compare `∫ F` to `∫ G`.
  have hFG :
      (∫ xy, F xy ∂μ) ≤ ∫ xy, (B ^ (1 - r)) * (F xy) ^ r ∂μ := by
    refine MeasureTheory.integral_mono_of_nonneg ?_ hG_int ?_
    · exact Filter.Eventually.of_forall (fun xy => hF0 xy)
    · exact Filter.Eventually.of_forall (fun xy => h_point xy)

  have hEr' :
      (∫ xy : Fin n → ℝ × ℝ, (F xy) ^ r ∂μ) ≤ C * δ := by
    simpa [gaussianExpectation, μ, F] using hEr
  calc
    gaussianExpectation (n := n) ρ (fun x y => E x y)
        = ∫ xy : Fin n → ℝ × ℝ, F xy ∂μ := by
              simp [gaussianExpectation, μ, F]
    _ ≤ ∫ xy : Fin n → ℝ × ℝ, (B ^ (1 - r)) * (F xy) ^ r ∂μ := hFG
    _ = (B ^ (1 - r)) * (∫ xy : Fin n → ℝ × ℝ, (F xy) ^ r ∂μ) := by
          simpa using (MeasureTheory.integral_const_mul (μ := μ) (B ^ (1 - r)) (fun xy => (F xy) ^ r))
    _ ≤ (B ^ (1 - r)) * (C * δ) := by gcongr
    _ = (B ^ (1 - r)) * (C * δ) := rfl

/-!
## Derivative chain output to smoothed halfspace
-/

/-- Let `P_t f` take values in `(0,1)`, `0 < ρ < 1`, `0 < r < 1`, let `v_t` satisfy
`VtHermiteAffineData` and `E[∇v_t] ≠ 0`, and let the measurable gradient-difference energy
`‖∇v_t(x) - ∇v_t(y)‖²` be bounded by `B > 0` with `r`-moment `E_ρ[·^r] ≤ C δ`. Then there is a
halfspace `{⟨a, x⟩ ≥ b}` such that, at `t' = timeOfSlope ‖E[∇v_t]‖₂`,
`‖P_t f - P_{t'} 1_{⟨a, x⟩ ≥ b}‖₂ ≤ (2π)^{-1/2} · √(1 / (4(1 - ρ))) · √(B^{1-r} · C δ)`. -/
lemma section6_chain_to_smoothed_halfspace_l2
    (f : (Fin n → ℝ) → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (t : ℝ)
    -- `P_t f` takes values in `(0,1)`:
    (hPt_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo 0 1)
    -- The correlated `r`-moment bound on the gradient energy (from the derivative chain):
    (r C δ : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    -- A uniform bound on the gradient-difference energy, used to pass from the `r`-moment to the
    -- first moment.
    (B : ℝ) (hB : 0 < B)
    (hgrad_leB : ∀ x y,
      (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ≤ B)
    (hgrad_meas :
      Measurable fun xy : Fin n → ℝ × ℝ =>
        (∑ i : Fin n,
          (gradient' (v_t t f) (fun j => (xy j).1) i -
            gradient' (v_t t f) (fun j => (xy j).2) i) ^ 2))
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
          (Real.sqrt (1 / (4 * (1 - ρ))) * Real.sqrt ((B ^ (1 - r)) * (C * δ))) := by
  classical
  -- Step 1: pass from the `r`-moment bound to a first-moment bound using a uniform upper bound.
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
      (hr0 := hr0) (hr1 := hr1) (hB := hB)
      (E := fun x y => ∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2)
      (hE_meas := by simpa using hgrad_meas)
      (hE0 := hgrad0) (hEB := hgrad_leB) (hEr := h_grad_r)

  -- Step 2: rewrite as a smoothed halfspace at the matching-slope time (no `|t'-t|` estimate).
  obtain ⟨t', a, b, ht', hclose⟩ :=
    poincare_to_smoothedHalfspace_at_timeOfSlope (n := n)
      (f := f) (t := t) (hPt_interior := hPt_interior)
      (ρ := ρ) hρ
      (hvtData := hvtData)
      (η := (B ^ (1 - r)) * (C * δ)) (hgrad := hgrad_first)
      (hg_nonzero := hg_nonzero)
  refine ⟨t', a, b, ht', ?_⟩
  simpa using hclose

end

end Gaussian.RobustBorell
