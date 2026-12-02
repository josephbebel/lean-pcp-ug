import Gaussian.RobustBorell.Base.Bridges
import Gaussian.RobustBorell.Base.FiniteDimensional
import Gaussian.RobustBorell.Vt.Basic
import Gaussian.RobustBorell.Poincare.VtHermiteData
import Gaussian.NoiseStability.BorellDefs
import Gaussian.Measure.Basic
import Gaussian.Hermite.Multi.Coeff
import Gaussian.Hermite.Multi.Index

/-!
# From the Poincaré step to a smoothed halfspace, under slope normalization

The point in Section 6 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*, where
the affine CDF `x ↦ Φ(⟨g,x⟩ + m)` is identified as an Ornstein–Uhlenbeck-smoothed halfspace
`P_t 1_B`. This identification holds at a fixed time `t` only when the slope magnitude equals
`k_t(t)`, so the lemmas here assume the normalization `‖E[∇v]‖₂ = k_t(t)` for `v = v_t t f`.
Under it, `P_t f` is within `(2π)^{-1/2} √(1/(4(1-ρ))) √η` in `L²` of some `P_t 1_B`, and of some
`Φ(⟨a',x⟩ - b')` with `‖a'‖ = k_t(t)`.

The time-shift version `poincare_to_smoothedHalfspace_via_timeShift'` does not need the
normalization.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

noncomputable section

/-- If `P_t f` takes values in `(0,1)`, `v_t t f` satisfies `VtHermiteAffineData`, the correlated
gradient energy `E_ρ[|∇v_t(X) - ∇v_t(Y)|²]` is at most `η`, and `‖E[∇v_t]‖₂ = k_t(t)`, then some
halfspace `B` has `‖P_t f - P_t 1_B‖₂ ≤ (2π)^{-1/2} √(1/(4(1-ρ))) √η`. -/
lemma poincare_to_smoothedHalfspace_of_expectedGradient_norm
    (f : (Fin n → ℝ) → ℝ)
    (t : ℝ) (ht : 0 < t)
    -- Interior so `Φ(Φ⁻¹(p)) = p` for `p = P_t f x`.
    (hPt_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo 0 1)
    -- Correlation parameter for the correlated Poincaré step:
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    -- Hermite/Poincaré and affine-transfer hypotheses for `v := v_t t f`:
    (hvtData : VtHermiteAffineData n t f)
    -- The correlated gradient-difference energy bound:
    (η : ℝ)
    (hgrad :
      gaussianExpectation (n := n) ρ (fun x y =>
          ∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ≤ η)
    -- The slope normalization at time `t`.
    (hEG_norm : (∑ i : Fin n, (expectedGradient (n := n) (v_t t f) i) ^ 2) = (k_t t) ^ 2) :
    ∃ (a : Fin n → ℝ) (b : ℝ),
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t f)
          (ornsteinUhlenbeck' n t (gaussianIndicator {y | ∑ i : Fin n, a i * y i ≥ b})) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (1 / (4 * (1 - ρ))) * Real.sqrt η) := by
  classical
  -- Step 1: `P_t f = Φ ∘ v_t` pointwise (under the interior hypothesis).
  have hPt_eq : ornsteinUhlenbeck' n t f = fun x => stdNormalCDF ((v_t t f) x) :=
    ornsteinUhlenbeck'_eq_stdNormalCDF_v_t_of_interior (n := n) f t hPt_interior

  -- Step 2: Poincaré/Hermite ⇒ `L²` control after pushing through `Φ`.
  have h_cdf_close :
      gaussianL2Distance' n
          (fun x => stdNormalCDF ((v_t t f) x))
          (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t f) x)) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (1 / (4 * (1 - ρ))) * Real.sqrt η) :=
    poincare_to_cdf_affineApprox (v := v_t t f) (ρ := ρ) hρ hvtData η hgrad

  -- Step 3: identify `Φ(affine)` as `P_t 1_B` using the slope normalization hypothesis.
  -- Let `g := E[∇v]`. Set `a := g / k_t(t)` so `∑ a_i^2 = 1`.
  let g : Fin n → ℝ := expectedGradient (n := n) (v_t t f)
  let a : Fin n → ℝ := fun i => g i / (k_t t)
  have ha_norm : (∑ i : Fin n, (a i) ^ 2) = 1 := by
    have hk0 : (k_t t) ≠ 0 := ne_of_gt (k_t_pos t ht)
    simpa [a] using
      (sum_sq_div_eq_one_of_sum_sq_eq_sq (n := n) (g := g) (L := k_t t) hk0
        (by simpa [g] using hEG_norm))

  obtain ⟨b, hB⟩ :=
    stdNormalCDF_k_t_linear_eq_ornsteinUhlenbeck'_halfspace (n := n) (t := t) ht a ha_norm
      (c := expectedValue (n := n) (v_t t f))

  -- Relate `affineOfExpectedGradient` to the `k_t`-normalized linear form.
  have h_aff :
      affineOfExpectedGradient (n := n) (v_t t f) =
        fun x => k_t t * (∑ i : Fin n, a i * x i) + expectedValue (n := n) (v_t t f) := by
    funext x
    have hk0 : (k_t t) ≠ 0 := ne_of_gt (k_t_pos t ht)
    have hlin : (∑ i : Fin n, x i * g i) = k_t t * (∑ i : Fin n, a i * x i) := by
      simpa [a] using sum_mul_div_eq_mul_sum_div (n := n) (x := x) (g := g) hk0
    simp [affineOfExpectedGradient, g, hlin, add_comm]

  refine ⟨a, b, ?_⟩
  have h_cdf_close' :
      gaussianL2Distance' n
          (fun x => stdNormalCDF ((v_t t f) x))
          (fun x => stdNormalCDF (k_t t * (∑ i : Fin n, a i * x i) + expectedValue (n := n) (v_t t f))) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (1 / (4 * (1 - ρ))) * Real.sqrt η) := by
    simpa [h_aff] using h_cdf_close
  -- Replace `Φ(v_t)` by `P_t f`, and replace the affine CDF by `P_t 1_B`.
  simpa [hPt_eq, hB] using h_cdf_close'

end

/-!
## The CDF-of-affine form: `P_t f` is close to `Φ(⟨a',x⟩ - b')`

In the paper, the output of the Poincaré/Hermite step is a CDF of an affine functional; the
smoothed-halfspace form above is a corollary.
-/

/-- Under the hypotheses of `poincare_to_smoothedHalfspace_of_expectedGradient_norm`, there are
`a'` with `‖a'‖₂ = k_t(t)` and `b'` such that
`‖P_t f - Φ(⟨a',·⟩ - b')‖₂ ≤ (2π)^{-1/2} √(1/(4(1-ρ))) √η`. -/
lemma poincare_to_cdfAffine_of_expectedGradient_norm
    (f : (Fin n → ℝ) → ℝ)
    (t : ℝ) (ht : 0 < t)
    -- Interior so `Φ(Φ⁻¹(p)) = p` for `p = P_t f x`.
    (hPt_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo 0 1)
    -- Correlation parameter for the correlated Poincaré step:
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    -- Hermite/Poincaré and affine-transfer hypotheses for `v := v_t t f`:
    (hvtData : VtHermiteAffineData n t f)
    -- The correlated gradient-difference energy bound:
    (η : ℝ)
    (hgrad :
      gaussianExpectation (n := n) ρ (fun x y =>
          ∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ≤ η)
    -- The slope normalization at time `t`.
    (hEG_norm : (∑ i : Fin n, (expectedGradient (n := n) (v_t t f) i) ^ 2) = (k_t t) ^ 2) :
    ∃ (a' : Fin n → ℝ) (b' : ℝ),
      Real.sqrt (∑ i : Fin n, (a' i) ^ 2) = k_t t ∧
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t f)
          (fun x => stdNormalCDF (∑ i : Fin n, a' i * x i - b')) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (1 / (4 * (1 - ρ))) * Real.sqrt η) := by
  classical

  -- Step 1: `P_t f = Φ ∘ v_t` pointwise (under the interior hypothesis).
  have hPt_eq : ornsteinUhlenbeck' n t f = fun x => stdNormalCDF ((v_t t f) x) :=
    ornsteinUhlenbeck'_eq_stdNormalCDF_v_t_of_interior (n := n) f t hPt_interior

  -- Step 2: Poincaré/Hermite ⇒ `L²` control after pushing through `Φ`.
  have h_cdf_close :
      gaussianL2Distance' n
          (fun x => stdNormalCDF ((v_t t f) x))
          (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t f) x)) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (1 / (4 * (1 - ρ))) * Real.sqrt η) :=
    poincare_to_cdf_affineApprox (n := n)
      (v := v_t t f) (ρ := ρ) hρ hvtData η hgrad

  -- Step 3: write the affine model as `⟨a',x⟩ - b'` with `‖a'‖ = k_t t`.
  let g : Fin n → ℝ := expectedGradient (n := n) (v_t t f)
  let a : Fin n → ℝ := fun i => g i / (k_t t)
  have hk0 : (k_t t) ≠ 0 := ne_of_gt (k_t_pos t ht)
  have ha_norm : (∑ i : Fin n, (a i) ^ 2) = 1 := by
    simpa [a] using
      (sum_sq_div_eq_one_of_sum_sq_eq_sq (n := n) (g := g) (L := k_t t) hk0
        (by simpa [g] using hEG_norm))

  have h_aff :
      affineOfExpectedGradient (n := n) (v_t t f) =
        fun x => k_t t * (∑ i : Fin n, a i * x i) + expectedValue (n := n) (v_t t f) := by
    funext x
    have hlin : (∑ i : Fin n, x i * g i) = k_t t * (∑ i : Fin n, a i * x i) := by
      simpa [a] using sum_mul_div_eq_mul_sum_div (n := n) (x := x) (g := g) hk0
    simp [affineOfExpectedGradient, g, hlin, add_comm]

  let a' : Fin n → ℝ := fun i => (k_t t) * a i
  let b' : ℝ := -expectedValue (n := n) (v_t t f)
  have ha'_norm : Real.sqrt (∑ i : Fin n, (a' i) ^ 2) = k_t t := by
    simpa [a'] using
      (sqrt_sum_sq_mul_of_sum_sq_eq_one (n := n) (a := a) (L := k_t t)
        (k_t_pos t ht).le ha_norm)

  refine ⟨a', b', ha'_norm, ?_⟩
  -- Apply the CDF-affine approximation, with the model written as `∑ a'_i x_i - b'`.
  have h_cdf_close' :
      gaussianL2Distance' n
          (fun x => stdNormalCDF ((v_t t f) x))
          (fun x => stdNormalCDF (∑ i : Fin n, a' i * x i - b')) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (1 / (4 * (1 - ρ))) * Real.sqrt η) := by
    -- `k_t t · ∑ a_i x_i + m = ∑ (k_t t · a_i) x_i - (-m)`
    have h_model :
        (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t f) x)) =
          fun x => stdNormalCDF (∑ i : Fin n, a' i * x i - b') := by
      funext x
      have :
          k_t t * (∑ i : Fin n, a i * x i) + expectedValue (n := n) (v_t t f) =
            (∑ i : Fin n, a' i * x i - b') := by
        have hsum : (∑ i : Fin n, a' i * x i) = k_t t * (∑ i : Fin n, a i * x i) := by
          simpa [a'] using
            (sum_mul_left_eq_mul_sum (n := n) (x := x) (a := a) (L := k_t t))
        simp [b', sub_eq_add_neg, hsum, add_comm]
      simp [h_aff, this]
    simpa [h_model] using h_cdf_close

  simpa [hPt_eq] using h_cdf_close'

end Gaussian.RobustBorell
