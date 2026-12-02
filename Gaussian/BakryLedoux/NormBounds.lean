import Gaussian.Isoperimetry.Euclidean.Space
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import ForMathlib.Analysis.CauchySchwarzTriangle
open Finset

/-!
# Norm bounds on `Fin n → ℝ` and `EuclideanSpace ℝ (Fin n)`

Comparisons between the sup norm on `Fin n → ℝ` and the Euclidean (L²) norm on
`WithLp 2 (Fin n → ℝ)` and `GaussianSpaceEuc n`, used in the Bakry–Ledoux development.

## Main results

* `euclidean_norm_le_sqrt_n_mul_pi_norm` - L² norm bounded by √n times sup norm
* `pi_norm_le_euclidean_norm` - sup norm bounded by L² norm
* `WithLp_coord_le_norm` - each coordinate bounded by L² norm
* `WithLp_sum_coord_le` - sum of coordinate norms bounded by n times L² norm
* `WithLp_sum_abs_coord_le` - sum of absolute values of coordinates bounded by n times L² norm
* `bilinear_double_sum_bound` - `|∑ⱼₖ f j k vⱼ wₖ| ≤ M n² ‖v‖ ‖w‖` when all `|f j k| ≤ M`
* `toLp_continuousLinearMap_opNorm_le_sqrt_add_one` - the operator norm of
  `toLp : (Fin n → ℝ) → GaussianSpaceEuc n` is at most `√n + 1`
-/

namespace Gaussian
open ForMathlib

open BigOperators Real _root_.MeasureTheory

/-! ### Euclidean space norm bounds -/

/-- The L² norm of `e z` is bounded by `√n * ‖z‖` where `e` is the measurable equivalence
    between `Fin n → ℝ` (with sup norm) and `EuclideanSpace ℝ (Fin n)` (with L² norm). -/
lemma euclidean_norm_le_sqrt_n_mul_pi_norm {n : ℕ} (z : Fin n → ℝ) :
    ‖(MeasurableEquiv.toLp 2 (Fin n → ℝ)) z‖ ≤ Real.sqrt n * ‖z‖ := by
  rw [EuclideanSpace.norm_eq]
  have h1 : (∑ i, ‖z i‖^2) ≤ (∑ _i : Fin n, ‖z‖^2) := by
    apply Finset.sum_le_sum; intro i _
    apply sq_le_sq'
    · have h1 : 0 ≤ ‖z i‖ := norm_nonneg _
      have h2 : 0 ≤ ‖z‖ := norm_nonneg _
      linarith
    · exact norm_le_pi_norm z i
  calc Real.sqrt (∑ i, ‖z i‖^2)
      ≤ Real.sqrt (∑ _i : Fin n, ‖z‖^2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt (n * ‖z‖^2) := by simp [Finset.sum_const]
    _ = Real.sqrt n * ‖z‖ := by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg _)]

/-- The sup norm (pi norm) is bounded by the L² norm. -/
lemma pi_norm_le_euclidean_norm {n : ℕ} (z : Fin n → ℝ) :
    ‖z‖ ≤ ‖(MeasurableEquiv.toLp 2 (Fin n → ℝ)) z‖ := by
  rw [EuclideanSpace.norm_eq, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  have h_sq : ‖z i‖^2 ≤ ∑ j, ‖z j‖^2 :=
    Finset.single_le_sum (f := fun j => ‖z j‖^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  calc ‖z i‖ = Real.sqrt (‖z i‖^2) := by rw [Real.sqrt_sq (norm_nonneg _)]
    _ ≤ Real.sqrt (∑ j, ‖z j‖^2) := Real.sqrt_le_sqrt h_sq

/-! ### WithLp coordinate bounds -/

/-- For WithLp 2, each coordinate is bounded by the L² norm. -/
lemma WithLp_coord_le_norm {n : ℕ} (x : WithLp 2 (Fin n → ℝ)) (i : Fin n) :
    ‖x.ofLp i‖ ≤ ‖x‖ := by
  have h_sq : ‖x.ofLp i‖^2 ≤ ‖x‖^2 := by
    have h1 : ‖x.ofLp i‖^2 ≤ ∑ j : Fin n, ‖x.ofLp j‖^2 := by
      apply Finset.single_le_sum (f := fun j => ‖x.ofLp j‖^2)
      · intro j _; exact sq_nonneg _
      · exact Finset.mem_univ i
    have h2 : ‖x‖^2 = ∑ j : Fin n, ‖x.ofLp j‖^2 := by
      simp only [EuclideanSpace.norm_eq]
      rw [Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg _))]
    linarith
  have h_nn1 : 0 ≤ ‖x.ofLp i‖ := norm_nonneg _
  have h_nn2 : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith [sq_nonneg ‖x.ofLp i‖, sq_nonneg ‖x‖, sq_nonneg (‖x.ofLp i‖ - ‖x‖),
    sq_nonneg (‖x.ofLp i‖ + ‖x‖)]

/-- For GaussianSpaceEuc, each coordinate is bounded by the norm. -/
lemma GaussianSpaceEuc_coord_le_norm {n : ℕ} (x : GaussianSpaceEuc n) (i : Fin n) :
    ‖x.ofLp i‖ ≤ ‖x‖ := WithLp_coord_le_norm x i

/-- Sum of coordinate norms is bounded by n times the L² norm. -/
lemma WithLp_sum_coord_le {n : ℕ} (x : WithLp 2 (Fin n → ℝ)) :
    ∑ i : Fin n, ‖x.ofLp i‖ ≤ n * ‖x‖ := by
  calc ∑ i : Fin n, ‖x.ofLp i‖
      ≤ ∑ _i : Fin n, ‖x‖ := Finset.sum_le_sum (fun i _ => WithLp_coord_le_norm x i)
    _ = n * ‖x‖ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Sum of absolute values of coordinates is bounded by n times the L² norm.
Alias for `ForMathlib.CauchySchwarzHelpers.sum_abs_le_n_mul_norm`. -/
lemma WithLp_sum_abs_coord_le {n : ℕ} (x : WithLp 2 (Fin n → ℝ)) :
    ∑ i : Fin n, |x.ofLp i| ≤ n * ‖x‖ :=
  CauchySchwarzHelpers.sum_abs_le_n_mul_norm x

/-- Sum of coordinate norms for GaussianSpaceEuc. -/
lemma GaussianSpaceEuc_sum_coord_le {n : ℕ} (x : GaussianSpaceEuc n) :
    ∑ i : Fin n, ‖x.ofLp i‖ ≤ n * ‖x‖ := WithLp_sum_coord_le x

/-! ### PiLp norm application bounds -/

/-- Each component of a PiLp vector has norm bounded by the overall norm. -/
lemma PiLp_norm_apply_le' {n : ℕ} (v : PiLp 2 (fun _ : Fin n => ℝ)) (k : Fin n) :
    ‖v k‖ ≤ ‖v‖ := PiLp.norm_apply_le v k

/-- The absolute value of each component of a PiLp vector is bounded by the overall norm. -/
lemma PiLp_abs_apply_le {n : ℕ} (v : PiLp 2 (fun _ : Fin n => ℝ)) (k : Fin n) :
    |v.ofLp k| ≤ ‖v‖ := by
  calc |v.ofLp k| = ‖v.ofLp k‖ := (Real.norm_eq_abs _).symm
    _ = ‖v k‖ := rfl
    _ ≤ ‖v‖ := PiLp.norm_apply_le v k

/-! ### Square root inequality -/

/-- If `a² ≤ b²` and `0 ≤ a`, `0 ≤ b`, then `a ≤ b`. -/
lemma le_of_sq_le_sq {a b : ℝ} (h_sq : a^2 ≤ b^2) (_ha : 0 ≤ a) (hb : 0 ≤ b) : a ≤ b := by
  nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a - b), sq_nonneg (a + b), h_sq, hb]

/-! ### Bilinear form bounds -/

/-- Bound on a bilinear double sum: if `|f j k| ≤ M` for all `j, k`, then for
`v, w : PiLp 2 (Fin n → ℝ)`,
  `|∑ⱼ ∑ₖ f j k · vⱼ · wₖ| ≤ M · n² · ‖v‖ · ‖w‖`. -/
lemma bilinear_double_sum_bound {n : ℕ} {M_bound : ℝ} (hM : 0 ≤ M_bound)
    (f : Fin n → Fin n → ℝ) (hf : ∀ j k, |f j k| ≤ M_bound)
    (v w : PiLp 2 (fun _ : Fin n => ℝ)) :
    |∑ j : Fin n, ∑ k : Fin n, f j k * v.ofLp j * w.ofLp k| ≤
      M_bound * n^2 * ‖v‖ * ‖w‖ := by
  calc |∑ j : Fin n, ∑ k : Fin n, f j k * v.ofLp j * w.ofLp k|
      ≤ ∑ j : Fin n, ∑ k : Fin n, |f j k * v.ofLp j * w.ofLp k| := by
        apply le_trans (Finset.abs_sum_le_sum_abs _ _)
        apply Finset.sum_le_sum; intro j _
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, ∑ k : Fin n, |f j k| * |v.ofLp j| * |w.ofLp k| := by
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro k _
        rw [abs_mul, abs_mul]
    _ ≤ ∑ j : Fin n, ∑ k : Fin n, M_bound * |v.ofLp j| * |w.ofLp k| := by
        apply Finset.sum_le_sum; intro j _
        apply Finset.sum_le_sum; intro k _
        apply mul_le_mul_of_nonneg_right
        apply mul_le_mul_of_nonneg_right (hf j k) (abs_nonneg _)
        exact abs_nonneg _
    _ = M_bound * (∑ j : Fin n, |v.ofLp j|) * (∑ k : Fin n, |w.ofLp k|) := by
        conv_lhs =>
          arg 2; ext j
          rw [← Finset.mul_sum]
          rw [show M_bound * |v.ofLp j| * (∑ k, |w.ofLp k|) =
              M_bound * (∑ k, |w.ofLp k|) * |v.ofLp j| by ring]
        rw [← Finset.mul_sum]
        ring
    _ ≤ M_bound * (n * ‖v‖) * (n * ‖w‖) := by
        apply mul_le_mul
        · apply mul_le_mul_of_nonneg_left (WithLp_sum_abs_coord_le v) hM
        · exact WithLp_sum_abs_coord_le w
        · apply Finset.sum_nonneg; intro k _; exact abs_nonneg _
        · apply mul_nonneg hM
          apply mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _)
    _ = M_bound * n^2 * ‖v‖ * ‖w‖ := by ring

/-- The operator norm of the continuous linear map `toLp` from `Fin n → ℝ` (sup norm) to
`GaussianSpaceEuc n` is at most `√n + 1`. -/
lemma toLp_continuousLinearMap_opNorm_le_sqrt_add_one {n : ℕ} :
    ‖((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap : (Fin n → ℝ) →L[ℝ] GaussianSpaceEuc n)‖
      ≤ Real.sqrt n + 1 := by
  let L : (Fin n → ℝ) →L[ℝ] GaussianSpaceEuc n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap
  rw [ContinuousLinearMap.opNorm_le_iff (by positivity : 0 ≤ Real.sqrt n + 1)]
  intro v
  calc ‖L v‖ = ‖WithLp.toLp 2 v‖ := rfl
    _ ≤ Real.sqrt n * ‖v‖ := euclidean_norm_le_sqrt_n_mul_pi_norm v
    _ ≤ (Real.sqrt n + 1) * ‖v‖ := by
      apply mul_le_mul_of_nonneg_right
      · linarith [Real.sqrt_nonneg n]
      · exact norm_nonneg v

end Gaussian
