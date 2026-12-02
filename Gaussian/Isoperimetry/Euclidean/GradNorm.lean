import Gaussian.BakryLedoux.Curvature
import Gaussian.BakryLedoux.WeightedQuantile
import ForMathlib.Analysis.CauchySchwarzTriangle
open Finset

namespace Gaussian

open BigOperators Real

open Classical

variable {n : ℕ}

/-!
# `eGradNorm` equals `‖fderiv‖` on `GaussianSpaceEuc`

For a scalar function on `GaussianSpaceEuc n` differentiable at `x`, the operator norm of the
Fréchet derivative equals the Euclidean norm of the coordinate gradient:
`eGradNorm f x = ‖fderiv ℝ f x‖` (`eGradNorm_eq_norm_fderiv'`). The file also compares the
Euclidean norm with the sup norm, `‖x‖ ≤ √n · ‖x.ofLp‖`.
-/

/-- The Euclidean norm on `GaussianSpaceEuc n` is at most `√n` times the sup norm. -/
lemma GaussianSpaceEuc_norm_le_sqrt_n_mul_sup {n : ℕ} (x : GaussianSpaceEuc n) :
    ‖x‖ ≤ Real.sqrt n * ‖x.ofLp‖ := by
  rw [PiLp.norm_eq_of_L2]
  calc
    Real.sqrt (∑ i : Fin n, ‖x.ofLp i‖ ^ 2)
        ≤ Real.sqrt (∑ _ : Fin n, ‖x.ofLp‖ ^ 2) := by
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro i _
      have h := norm_le_pi_norm x.ofLp i
      exact sq_le_sq' (by linarith [norm_nonneg (x.ofLp i)]) h
    _ = Real.sqrt (n * ‖x.ofLp‖ ^ 2) := by simp [Finset.sum_const]
    _ = Real.sqrt n * ‖x.ofLp‖ := by
      rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg _)]

/-- `‖fderiv ℝ f x‖ ≤ eGradNorm f x` when `f` is differentiable at `x`, by Cauchy–Schwarz. -/
lemma norm_fderiv_le_eGradNorm {n : ℕ} (f : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n)
    (hf : DifferentiableAt ℝ f x) :
    ‖fderiv ℝ f x‖ ≤ eGradNorm f x := by
  classical
  -- Use `opNorm_le_iff` and Cauchy–Schwarz on the coordinate representation.
  have hM : 0 ≤ eGradNorm f x := by
    simp [eGradNorm]
  refine (ContinuousLinearMap.opNorm_le_iff (f := fderiv ℝ f x) (M := eGradNorm f x) hM).2 ?_
  intro v
  -- Rewrite `fderiv` as a dot product with the coordinate gradient.
  have hsum : fderiv ℝ f x v = ∑ i : Fin n, eGrad f x i * v.ofLp i :=
    fderiv_eq_sum_eGrad f x hf v
  -- Put the gradient vector into `GaussianSpaceEuc`.
  let gvec : GaussianSpaceEuc n := WithLp.toLp 2 (fun i : Fin n => eGrad f x i)
  have hinner : (∑ i : Fin n, eGrad f x i * v.ofLp i) = inner ℝ gvec v := by
    -- The inner product is the dot product of coordinate vectors.
    have : inner ℝ gvec v = v.ofLp ⬝ᵥ (gvec.ofLp) := by
      simpa [inner, star_trivial] using
        (EuclideanSpace.inner_eq_star_dotProduct (𝕜 := ℝ) (ι := Fin n) gvec v)
    have hg : gvec.ofLp = fun i : Fin n => eGrad f x i := by
      ext i
      simp [gvec]
    simp [this, hg, dotProduct, mul_comm]
  have hnorm_gvec : ‖gvec‖ = eGradNorm f x := by
    -- L2 norm of `gvec` is the square root of the sum of squares.
    rw [EuclideanSpace.norm_eq]
    -- `gvec.ofLp i = eGrad f x i` and `‖r‖^2 = r^2` on `ℝ`.
    simp [gvec, eGradNorm, Real.norm_eq_abs, sq_abs]
  have hcs : ‖∑ i : Fin n, eGrad f x i * v.ofLp i‖ ≤ ‖gvec‖ * ‖v‖ := by
    -- Cauchy–Schwarz: `|⟪gvec, v⟫| ≤ ‖gvec‖‖v‖`.
    have habsInner : |inner ℝ gvec v| ≤ ‖gvec‖ * ‖v‖ := by
      simpa using ForMathlib.CauchySchwarzHelpers.inner_euclidean_abs_le_norm gvec v
    have : ‖∑ i : Fin n, eGrad f x i * v.ofLp i‖ ≤ ‖gvec‖ * ‖v‖ := by
      simpa [Real.norm_eq_abs, hinner] using habsInner
    exact this
  simpa [hsum, hnorm_gvec, mul_assoc] using hcs

/-- `eGradNorm f x = ‖fderiv ℝ f x‖` when `f` is differentiable at `x`. -/
lemma eGradNorm_eq_norm_fderiv' {n : ℕ} (f : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n)
    (hf : DifferentiableAt ℝ f x) :
    eGradNorm f x = ‖fderiv ℝ f x‖ := by
  apply le_antisymm
  · -- `eGradNorm ≤ ‖fderiv‖`
    simpa [eGradNorm] using
      (sqrt_sum_eGrad_sq_le_fderiv_norm (n := n) (f := f) x hf)
  · -- `‖fderiv‖ ≤ eGradNorm`
    simpa using (norm_fderiv_le_eGradNorm (n := n) (f := f) x hf)

end Gaussian
