import Gaussian.BakryLedoux.Arithmetic
import Gaussian.BakryLedoux.Curvature
import Gaussian.BakryLedoux.GeneratorSmoothness
import Gaussian.BakryLedoux.NormBounds
import Gaussian.BakryLedoux.Growth.Lift

/-!
# Polynomial growth bounds: algebra and transport

Squaring and multiplying bounds of the form `C * (1 + t^m)`, transporting polynomial growth of a
function and of its first two derivatives from `GaussianSpaceEuc n` to the coordinate model
`Fin n → ℝ` along `WithLp.toLp 2`, and the bound `fderiv_ouGeneratorEuc_bound` on the derivative
of the Ornstein–Uhlenbeck generator.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-! ### Algebra of polynomial growth bounds -/

/-- Square a polynomial growth bound.
If `0 ≤ a ≤ C * (1 + t^m)`, then `a² ≤ C² * (1 + t^m)²`. -/
lemma polyGrowth_sq {a C t m : ℝ} (ha_nn : 0 ≤ a) (ha : a ≤ C * (1 + t^m))
    (ht : 0 ≤ t) (hC : 0 ≤ C) :
    a^2 ≤ C^2 * (1 + t^m)^2 := by
  have h_bound_nn : 0 ≤ C * (1 + t^m) := by
    apply mul_nonneg hC
    linarith [Real.rpow_nonneg ht m]
  calc a^2 ≤ (C * (1 + t^m))^2 := sq_le_sq' (by linarith) ha
    _ = C^2 * (1 + t^m)^2 := by ring

/-- Multiply two polynomial growth bounds.
If `a ≤ C₁ * (1 + t^m)` and `0 ≤ b ≤ C₂ * (1 + t^m)`, with `t ≥ 0` and `C₁ ≥ 0`,
then `a * b ≤ C₁ * C₂ * (1 + t^m)²`. -/
lemma polyGrowth_mul {a b C₁ C₂ t m : ℝ} (ha : a ≤ C₁ * (1 + t^m))
    (hb_nn : 0 ≤ b) (hb : b ≤ C₂ * (1 + t^m))
    (ht : 0 ≤ t) (hC₁ : 0 ≤ C₁) :
    a * b ≤ C₁ * C₂ * (1 + t^m)^2 := by
  have h_poly_nn : 0 ≤ 1 + t^m := by linarith [Real.rpow_nonneg ht m]
  calc a * b ≤ (C₁ * (1 + t^m)) * (C₂ * (1 + t^m)) :=
      mul_le_mul ha hb hb_nn (mul_nonneg hC₁ h_poly_nn)
    _ = C₁ * C₂ * (1 + t^m)^2 := by ring

/-- `t ≤ 1 + t^m` when `t ≥ 0` and `m ≥ 1`. This is because either t ≤ 1 ≤ 1 + t^m,
or t > 1 and then t = t^1 ≤ t^m ≤ 1 + t^m. -/
lemma rpow_le_one_add_rpow_of_exponent_ge_one {t m : ℝ} (ht : 0 ≤ t) (hm : 1 ≤ m) :
    t ≤ 1 + t^m := by
  by_cases ht1 : t ≤ 1
  · calc t ≤ 1 := ht1
      _ ≤ 1 + t^m := by linarith [Real.rpow_nonneg ht m]
  · push Not at ht1
    have h1 : t^(1 : ℝ) = t := Real.rpow_one t
    have h2 : t^(1 : ℝ) ≤ t^m := Real.rpow_le_rpow_of_exponent_le (le_of_lt ht1) hm
    calc t = t^(1 : ℝ) := h1.symm
      _ ≤ t^m := h2
      _ ≤ 1 + t^m := by linarith [Real.rpow_nonneg ht m]

/-- Convert polynomial growth from the Euclidean norm to the sup norm.

If `f : GaussianSpaceEuc n → ℝ` satisfies `‖f x‖ ≤ C * (1 + ‖x‖^m)` for all `x`,
then `‖f (WithLp.toLp 2 z)‖ ≤ C' * (1 + ‖z‖^m)` for all `z : Fin n → ℝ`, with
`C' = C * (1 + n^(m/2))`.

This uses the norm bound `‖WithLp.toLp 2 z‖ ≤ √n * ‖z‖`. -/
lemma polyGrowth_toLp_convert {n : ℕ} {f : GaussianSpaceEuc n → ℝ} {C m : ℝ}
    (hC : 0 < C) (hm : 0 ≤ m)
    (hbound : ∀ x : GaussianSpaceEuc n, ‖f x‖ ≤ C * (1 + ‖x‖^m)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ z : Fin n → ℝ,
      ‖f (WithLp.toLp 2 z)‖ ≤ C' * (1 + ‖z‖^m) := by
  refine ⟨C * (1 + (n : ℝ)^(m/2)), by positivity, fun z => ?_⟩
  -- Norm bound: ‖WithLp.toLp 2 z‖ ≤ √n * ‖z‖
  have h_norm_bound : ‖WithLp.toLp 2 z‖ ≤ Real.sqrt n * ‖z‖ := by
    rw [EuclideanSpace.norm_eq]
    have h1 : (∑ i, ‖z i‖^2) ≤ (∑ _i : Fin n, ‖z‖^2) := by
      apply Finset.sum_le_sum
      intro i _
      have hi : ‖z i‖ ≤ ‖z‖ := norm_le_pi_norm z i
      exact sq_le_sq' (by linarith [norm_nonneg (z i)]) hi
    have h2 : (∑ _i : Fin n, ‖z‖^2) = n * ‖z‖^2 := by simp [Finset.sum_const]
    calc Real.sqrt (∑ i, ‖z i‖^2)
        ≤ Real.sqrt (n * ‖z‖^2) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt n * ‖z‖ := by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg _)]
  -- Power bound: ‖WithLp.toLp 2 z‖^m ≤ n^(m/2) * ‖z‖^m
  have h_norm_pow : ‖WithLp.toLp 2 z‖^m ≤ (n : ℝ)^(m/2) * ‖z‖^m := by
    have hsqrt_pow : (Real.sqrt n)^m = (n : ℝ)^(m/2) :=
      (Real.rpow_div_two_eq_sqrt m (Nat.cast_nonneg n)).symm
    rcases eq_or_lt_of_le hm with rfl | hm_pos
    · simp
    · have h1 : ‖WithLp.toLp 2 z‖^m ≤ (Real.sqrt n * ‖z‖)^m :=
        Real.rpow_le_rpow (norm_nonneg _) h_norm_bound (le_of_lt hm_pos)
      rw [Real.mul_rpow (Real.sqrt_nonneg n) (norm_nonneg z), hsqrt_pow] at h1
      exact h1
  have h1 : ‖f (WithLp.toLp 2 z)‖ ≤ C * (1 + ‖WithLp.toLp 2 z‖^m) := hbound _
  calc ‖f (WithLp.toLp 2 z)‖ ≤ C * (1 + ‖WithLp.toLp 2 z‖^m) := h1
    _ ≤ C * (1 + (n : ℝ)^(m/2) * ‖z‖^m) := by nlinarith [h_norm_pow]
    _ ≤ C * (1 + (n : ℝ)^(m/2)) * (1 + ‖z‖^m) := by
        have hn : 0 ≤ (n : ℝ)^(m/2) := Real.rpow_nonneg (Nat.cast_nonneg n) (m/2)
        have hz : 0 ≤ ‖z‖^m := Real.rpow_nonneg (norm_nonneg z) m
        nlinarith

/-- Existential form of `polyGrowth_toLp_convert`: if `f : GaussianSpaceEuc n → ℝ` has
polynomial growth, then so does `f ∘ WithLp.toLp 2` on `Fin n → ℝ`, with the same exponent. -/
lemma polyGrowth_toLp_convert' {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (hf : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖^m)) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ z : Fin n → ℝ,
      ‖f (WithLp.toLp 2 z)‖ ≤ C * (1 + ‖z‖^m) := by
  obtain ⟨C, m, hC, hm, hbound⟩ := hf
  obtain ⟨C', hC', hbound'⟩ := polyGrowth_toLp_convert hC hm hbound
  exact ⟨C', m, hC', hm, hbound'⟩

/-- Transport polynomial growth of first derivatives through `toLp`.

If `‖fderiv f x‖ ≤ C * (1 + ‖x‖^m)` on `GaussianSpaceEuc n`, then the composed function
`f ∘ WithLp.toLp 2 : (Fin n → ℝ) → ℝ` has the same type of bound in the sup norm model. -/
lemma polyGrowth_fderiv_toLp_convert' {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (hf_diff : ContDiff ℝ 1 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖^m)) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ z : Fin n → ℝ,
      ‖fderiv ℝ (fun y : Fin n → ℝ => f (WithLp.toLp 2 y)) z‖ ≤ C * (1 + ‖z‖^m) := by
  obtain ⟨C, m, hC, hm, hbound⟩ := hf_grad_growth
  let L : (Fin n → ℝ) →L[ℝ] GaussianSpaceEuc n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap
  refine ⟨C * (Real.sqrt n + 1) * (1 + (n : ℝ)^(m/2)), m, by positivity, hm, fun z => ?_⟩
  have hL_norm : ‖L‖ ≤ Real.sqrt n + 1 := toLp_continuousLinearMap_opNorm_le_sqrt_add_one
  have hLz : ‖L z‖ ≤ Real.sqrt n * ‖z‖ := by
    calc ‖L z‖ = ‖WithLp.toLp 2 z‖ := rfl
      _ ≤ Real.sqrt n * ‖z‖ := euclidean_norm_le_sqrt_n_mul_pi_norm z
  have hf_at : DifferentiableAt ℝ f (L z) :=
    (hf_diff.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
  have h_op : ‖fderiv ℝ (fun y : Fin n → ℝ => f (WithLp.toLp 2 y)) z‖ ≤
      ‖fderiv ℝ f (L z)‖ * ‖L‖ := by
    have h_chain : fderiv ℝ (fun y : Fin n → ℝ => f (WithLp.toLp 2 y)) z =
        (fderiv ℝ f (L z)).comp L := by
      have hf_fderiv : HasFDerivAt f (fderiv ℝ f (L z)) (L z) := hf_at.hasFDerivAt
      have hL_fderiv : HasFDerivAt (⇑L) L z := L.hasFDerivAt
      have h_comp : HasFDerivAt (f ∘ ⇑L) ((fderiv ℝ f (L z)).comp L) z :=
        hf_fderiv.comp z hL_fderiv
      change fderiv ℝ (f ∘ ⇑L) z = (fderiv ℝ f (L z)).comp L
      exact h_comp.fderiv
    rw [h_chain]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  have h1 : ‖fderiv ℝ f (L z)‖ ≤ C * (1 + ‖L z‖^m) := hbound _
  have hsqrt_pow : (Real.sqrt n)^m = (n : ℝ)^(m/2) :=
    (Real.rpow_div_two_eq_sqrt m (Nat.cast_nonneg n)).symm
  have h2 : ‖L z‖^m ≤ (n : ℝ)^(m/2) * ‖z‖^m := by
    have hsn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
    have hz : 0 ≤ ‖z‖ := norm_nonneg z
    calc ‖L z‖^m ≤ (Real.sqrt n * ‖z‖)^m := by
            apply Real.rpow_le_rpow (norm_nonneg _) hLz hm
      _ = (Real.sqrt n)^m * ‖z‖^m := by rw [Real.mul_rpow hsn hz]
      _ = (n : ℝ)^(m/2) * ‖z‖^m := by rw [hsqrt_pow]
  have hs : 0 ≤ Real.sqrt n + 1 := by positivity
  have hn : 0 ≤ (n : ℝ)^(m/2) := Real.rpow_nonneg (Nat.cast_nonneg n) (m/2)
  have hz : 0 ≤ ‖z‖^m := Real.rpow_nonneg (norm_nonneg z) m
  have h3 : 1 + ‖L z‖^m ≤ 1 + (n : ℝ)^(m/2) * ‖z‖^m := Gaussian.Arithmetic.one_add_le_one_add h2
  have h4 : 1 + (n : ℝ)^(m/2) * ‖z‖^m ≤ (1 + (n : ℝ)^(m/2)) * (1 + ‖z‖^m) :=
    Gaussian.Arithmetic.one_add_mul_le_one_add_mul_one_add hn hz
  calc ‖fderiv ℝ (fun y : Fin n → ℝ => f (WithLp.toLp 2 y)) z‖
      ≤ ‖fderiv ℝ f (L z)‖ * ‖L‖ := h_op
    _ ≤ ‖fderiv ℝ f (L z)‖ * (Real.sqrt n + 1) := by
        apply mul_le_mul_of_nonneg_left hL_norm (norm_nonneg _)
    _ ≤ C * (1 + ‖L z‖^m) * (Real.sqrt n + 1) := by
        apply mul_le_mul_of_nonneg_right h1 hs
    _ ≤ C * (1 + (n : ℝ)^(m/2) * ‖z‖^m) * (Real.sqrt n + 1) := by
        apply mul_le_mul_of_nonneg_right _ hs
        apply mul_le_mul_of_nonneg_left h3 (le_of_lt hC)
    _ ≤ C * ((1 + (n : ℝ)^(m/2)) * (1 + ‖z‖^m)) * (Real.sqrt n + 1) := by
        apply mul_le_mul_of_nonneg_right _ hs
        apply mul_le_mul_of_nonneg_left h4 (le_of_lt hC)
    _ = C * (Real.sqrt n + 1) * (1 + (n : ℝ)^(m/2)) * (1 + ‖z‖^m) := by ring

/-- Transport polynomial growth of Hessians through `toLp`.

If `‖iteratedFDeriv 2 g x‖ ≤ C * (1 + ‖x‖^m)` on `GaussianSpaceEuc n`, then the composed
function `g ∘ WithLp.toLp 2 : (Fin n → ℝ) → ℝ` has a corresponding Hessian growth bound. -/
lemma polyGrowth_iteratedFDeriv2_toLp_convert' {n : ℕ} {g : GaussianSpaceEuc n → ℝ}
    (hg_diff : ContDiff ℝ 2 g)
    (hg_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ C * (1 + ‖x‖^m)) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ z : Fin n → ℝ,
      ‖iteratedFDeriv ℝ 2 (fun y : Fin n → ℝ => g (WithLp.toLp 2 y)) z‖ ≤ C * (1 + ‖z‖^m) := by
  obtain ⟨C, m, hC, hm, hbound⟩ := hg_hess_growth
  let L : (Fin n → ℝ) →L[ℝ] GaussianSpaceEuc n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap
  refine ⟨C * 3 * (n + 1) * (1 + (n : ℝ)^(m/2)), m, by positivity, hm, fun z => ?_⟩
  have h_iter : iteratedFDeriv ℝ 2 (fun y : Fin n → ℝ => g (WithLp.toLp 2 y)) z =
      (iteratedFDeriv ℝ 2 g (L z)).compContinuousLinearMap (fun _ => L) := by
    change iteratedFDeriv ℝ 2 (g ∘ ⇑L) z =
      (iteratedFDeriv ℝ 2 g (L z)).compContinuousLinearMap (fun _ => L)
    exact ContinuousLinearMap.iteratedFDeriv_comp_right L hg_diff z le_rfl
  have h_hess_bound : ‖iteratedFDeriv ℝ 2 (fun y : Fin n → ℝ => g (WithLp.toLp 2 y)) z‖ ≤
      ‖iteratedFDeriv ℝ 2 g (L z)‖ * (∏ _i : Fin 2, ‖L‖) := by
    rw [h_iter]
    exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
  have hL_norm : ‖L‖ ≤ Real.sqrt n + 1 := toLp_continuousLinearMap_opNorm_le_sqrt_add_one
  have h_prod : (∏ _i : Fin 2, ‖L‖) ≤ (Real.sqrt n + 1)^2 := by
    simp only [Finset.prod_const, Finset.card_fin]
    exact sq_le_sq' (by nlinarith [norm_nonneg L]) hL_norm
  have h_final : (∏ _i : Fin 2, ‖L‖) ≤ 3 * (n + 1) := by
    calc (∏ _i : Fin 2, ‖L‖) ≤ (Real.sqrt n + 1)^2 := h_prod
      _ ≤ 3 * (n + 1) := Gaussian.Arithmetic.sq_sqrt_add_one_le n
  have h1 : ‖iteratedFDeriv ℝ 2 g (L z)‖ ≤ C * (1 + ‖L z‖^m) := hbound _
  have hLz : ‖L z‖ ≤ Real.sqrt n * ‖z‖ := by
    calc ‖L z‖ = ‖WithLp.toLp 2 z‖ := rfl
      _ ≤ Real.sqrt n * ‖z‖ := euclidean_norm_le_sqrt_n_mul_pi_norm z
  have hsqrt_pow : (Real.sqrt n)^m = (n : ℝ)^(m/2) :=
    (Real.rpow_div_two_eq_sqrt m (Nat.cast_nonneg n)).symm
  have h2 : ‖L z‖^m ≤ (n : ℝ)^(m/2) * ‖z‖^m := by
    have hsn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
    have hz' : 0 ≤ ‖z‖ := norm_nonneg z
    calc ‖L z‖^m ≤ (Real.sqrt n * ‖z‖)^m := by
            apply Real.rpow_le_rpow (norm_nonneg _) hLz hm
      _ = (Real.sqrt n)^m * ‖z‖^m := by rw [Real.mul_rpow hsn hz']
      _ = (n : ℝ)^(m/2) * ‖z‖^m := by rw [hsqrt_pow]
  have hn1 : (0 : ℝ) ≤ 3 * (n + 1) := by positivity
  have hn : 0 ≤ (n : ℝ)^(m/2) := Real.rpow_nonneg (Nat.cast_nonneg n) (m/2)
  have hz : 0 ≤ ‖z‖^m := Real.rpow_nonneg (norm_nonneg z) m
  have h3 : 1 + ‖L z‖^m ≤ 1 + (n : ℝ)^(m/2) * ‖z‖^m := Gaussian.Arithmetic.one_add_le_one_add h2
  have h4 : 1 + (n : ℝ)^(m/2) * ‖z‖^m ≤ (1 + (n : ℝ)^(m/2)) * (1 + ‖z‖^m) :=
    Gaussian.Arithmetic.one_add_mul_le_one_add_mul_one_add hn hz
  calc ‖iteratedFDeriv ℝ 2 (fun y : Fin n → ℝ => g (WithLp.toLp 2 y)) z‖
      ≤ ‖iteratedFDeriv ℝ 2 g (L z)‖ * (∏ _i : Fin 2, ‖L‖) := h_hess_bound
    _ ≤ ‖iteratedFDeriv ℝ 2 g (L z)‖ * (3 * (n + 1)) := by
        apply mul_le_mul_of_nonneg_left h_final (norm_nonneg _)
    _ ≤ C * (1 + ‖L z‖^m) * (3 * (n + 1)) := by
        apply mul_le_mul_of_nonneg_right h1 hn1
    _ ≤ C * (1 + (n : ℝ)^(m/2) * ‖z‖^m) * (3 * (n + 1)) := by
        apply mul_le_mul_of_nonneg_right _ hn1
        apply mul_le_mul_of_nonneg_left h3 (le_of_lt hC)
    _ ≤ C * ((1 + (n : ℝ)^(m/2)) * (1 + ‖z‖^m)) * (3 * (n + 1)) := by
        apply mul_le_mul_of_nonneg_right _ hn1
        apply mul_le_mul_of_nonneg_left h4 (le_of_lt hC)
    _ = C * 3 * (n + 1) * (1 + (n : ℝ)^(m/2)) * (1 + ‖z‖^m) := by ring

/-- Bound on the derivative of the Ornstein–Uhlenbeck generator.

For `f : GaussianSpaceEuc n → ℝ` with `f ∈ C³`, this bounds the operator norm of the
Fréchet derivative of `Lf := ouGeneratorEuc f` at a point `x`:

`‖D(Lf)(x)‖ ≤ n²‖D³f(x)‖ + n‖Df(x)‖ + n²‖x‖‖D²f(x)‖`.

The proof writes the generator as Laplacian minus drift and differentiates its
coordinates using the identities from `Gaussian.BakryLedoux.Curvature`:

   ```
   eGrad (ouGeneratorEuc f) x k
     = eGrad (eLaplacian f) x k - eGrad f x k - ∑ j, x.ofLp j * eHess f x j k.
   ```

Bounds on the third partials, gradient, and Hessian give a coordinate estimate.
Cauchy–Schwarz converts it to the stated operator-norm bound, with the zero-dimensional
case treated separately.
-/
lemma fderiv_ouGeneratorEuc_bound {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 3 f) (x : GaussianSpaceEuc n) :
    ‖fderiv ℝ (ouGeneratorEuc f) x‖ ≤
      n^2 * ‖iteratedFDeriv ℝ 3 f x‖ + n * ‖fderiv ℝ f x‖ +
      n^2 * ‖x‖ * ‖iteratedFDeriv ℝ 2 f x‖ := by
  classical
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)

  -- Cauchy–Schwarz: ‖Dg(x)‖ ≤ √(∑ᵢ (∂ᵢg(x))²).
  have hLf_contDiff : ContDiff ℝ 1 (ouGeneratorEuc f) := by
    -- `ouGeneratorEuc_contDiff` needs `f ∈ C^(1+2)`, i.e. `C³`, which is `hf`.
    exact ouGeneratorEuc_contDiff (k := (1 : ℕ∞)) f (by
      change ContDiff ℝ 3 f
      exact hf)
  have hLf_diff : DifferentiableAt ℝ (ouGeneratorEuc f) x :=
    (hLf_contDiff.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
  have h_fderiv_le_sqrt :
      ‖fderiv ℝ (ouGeneratorEuc f) x‖ ≤ Real.sqrt (∑ i : Fin n, (eGrad (ouGeneratorEuc f) x i)^2) := by
    rw [ContinuousLinearMap.opNorm_le_iff (Real.sqrt_nonneg _)]
    intro w
    have h_fderiv_sum :
        fderiv ℝ (ouGeneratorEuc f) x w =
          ∑ i : Fin n, eGrad (ouGeneratorEuc f) x i * w.ofLp i :=
      fderiv_eq_sum_eGrad (ouGeneratorEuc f) x hLf_diff w
    rw [h_fderiv_sum]
    have hCS :
        ∑ i : Fin n, eGrad (ouGeneratorEuc f) x i * w.ofLp i ≤
          Real.sqrt (∑ i : Fin n, (eGrad (ouGeneratorEuc f) x i)^2) *
            Real.sqrt (∑ i : Fin n, (w.ofLp i)^2) :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun i => eGrad (ouGeneratorEuc f) x i) (fun i => w.ofLp i)
    calc |∑ i : Fin n, eGrad (ouGeneratorEuc f) x i * w.ofLp i|
        ≤ Real.sqrt (∑ i : Fin n, (eGrad (ouGeneratorEuc f) x i)^2) *
            Real.sqrt (∑ i : Fin n, (w.ofLp i)^2) := by
          -- Apply Cauchy–Schwarz to `a` and to `-a`, then combine.
          have h_pos :
              ∑ i : Fin n, eGrad (ouGeneratorEuc f) x i * w.ofLp i ≤
                Real.sqrt (∑ i : Fin n, (eGrad (ouGeneratorEuc f) x i)^2) *
                  Real.sqrt (∑ i : Fin n, (w.ofLp i)^2) := hCS
          have h_neg_raw :
              ∑ i : Fin n, (-eGrad (ouGeneratorEuc f) x i) * w.ofLp i ≤
                Real.sqrt (∑ i : Fin n, (-eGrad (ouGeneratorEuc f) x i)^2) *
                  Real.sqrt (∑ i : Fin n, (w.ofLp i)^2) :=
            Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
              (fun i => -eGrad (ouGeneratorEuc f) x i) (fun i => w.ofLp i)
          have h_neg :
              -(∑ i : Fin n, eGrad (ouGeneratorEuc f) x i * w.ofLp i) ≤
                Real.sqrt (∑ i : Fin n, (eGrad (ouGeneratorEuc f) x i)^2) *
                  Real.sqrt (∑ i : Fin n, (w.ofLp i)^2) := by
            simpa [Finset.sum_neg_distrib, neg_mul, neg_sq] using h_neg_raw
          exact abs_le.mpr ⟨by linarith, h_pos⟩
      _ ≤ Real.sqrt (∑ i : Fin n, (eGrad (ouGeneratorEuc f) x i)^2) * ‖w‖ := by
          gcongr
          rw [EuclideanSpace.norm_eq]
          apply Real.sqrt_le_sqrt
          apply Finset.sum_le_sum
          intro i _
          rw [Real.norm_eq_abs, sq_abs]

  -- The case `n = 0`.
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true]
    -- For n = 0, ouGeneratorEuc f x = 0 (sum over empty Fin 0), so fderiv = 0
    have h_ou_zero : ouGeneratorEuc f x = 0 := by
      simp only [ouGeneratorEuc, ouGenerator, Fintype.sum_empty]
    have h_const : fderiv ℝ (ouGeneratorEuc f) x = 0 := by
      have : ouGeneratorEuc f = fun _ => 0 := by ext y; simp [ouGeneratorEuc, ouGenerator]
      simp [this]
    simp [h_const]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hn_ge_one : (1 : ℝ) ≤ n := by
    exact Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)
  have hn_nonneg : (0 : ℝ) ≤ n := by positivity

  -- Drift / Laplacian decomposition.
  let drift : GaussianSpaceEuc n → ℝ := fun y => ∑ j : Fin n, y.ofLp j * eGrad f y j
  let lapl : GaussianSpaceEuc n → ℝ := fun y => eLaplacian f y

  have h_lapl_C1 : ContDiff ℝ 1 lapl := by
    change ContDiff ℝ 1 (eLaplacian f)
    exact eLaplacian_contDiff (n := n) (m := (1 : ℕ∞)) f (by
      change ContDiff ℝ 3 f
      exact hf)
  have h_drift_C1 : ContDiff ℝ 1 drift := by
    simp only [drift]
    apply ContDiff.sum
    intro j _
    apply ContDiff.mul
    · -- coordinate projection y ↦ y.ofLp j
      have h1 : ContDiff ℝ 1 (fun y : GaussianSpaceEuc n => y.ofLp) :=
        PiLp.contDiff_ofLp.of_le (by
          -- `WithTop ℕ∞` has no `OrderTop`, so avoid `le_top`.
          change
            @LE.le (WithTop ℕ∞) WithTop.instLE (1 : WithTop ℕ∞) (⊤ : WithTop ℕ∞)
          rw [WithTop.le_def]
          exact Or.inl rfl)
      have h2 : ContDiff ℝ 1 (fun coords : Fin n → ℝ => coords j) :=
        (contDiff_apply ℝ (fun _ => ℝ) j).of_le (by
          change
            @LE.le (WithTop ℕ∞) WithTop.instLE (1 : WithTop ℕ∞) (⊤ : WithTop ℕ∞)
          rw [WithTop.le_def]
          exact Or.inl rfl)
      exact h2.comp h1
    · -- y ↦ eGrad f y j
      have hf' : ContDiff ℝ (1 + 1) f := by
        have h2le3 : (2 : WithTop ℕ∞) ≤ (3 : WithTop ℕ∞) := by
          change @LE.le (WithTop ℕ∞) WithTop.instLE (2 : WithTop ℕ∞) (3 : WithTop ℕ∞)
          rw [WithTop.le_def]
          refine Or.inr ?_
          refine ⟨(2 : ℕ∞), (3 : ℕ∞), (by decide), rfl, rfl⟩
        change ContDiff ℝ 2 f
        exact hf.of_le h2le3
      exact eGrad_contDiff f hf' j

  -- Coordinate identity for ∇(Lf).
  have h_eGrad_Lf : ∀ k : Fin n, eGrad (ouGeneratorEuc f) x k =
      eGrad (eLaplacian f) x k - eGrad f x k - ∑ j : Fin n, x.ofLp j * eHess f x j k := by
    intro k
    have h_drift_grad :
        eGrad drift x k = eGrad f x k + ∑ j : Fin n, x.ofLp j * eHess f x j k :=
      eGrad_drift f hf2 x k
    have h_Lf_fn : (ouGeneratorEuc f) = lapl - drift := by
      ext y
      simpa [lapl, drift] using (ouGeneratorEuc_eq_eLaplacian_sub_drift f hf2 y)
    rw [h_Lf_fn]
    have h_sub := eGrad_sub (n := n) lapl drift h_lapl_C1 h_drift_C1 x k
    simp only [lapl] at h_sub
    calc
      eGrad (lapl - drift) x k
          = eGrad lapl x k - eGrad drift x k := h_sub
      _ = eGrad (eLaplacian f) x k - (eGrad f x k + ∑ j : Fin n, x.ofLp j * eHess f x j k) := by
            simp [lapl, h_drift_grad]
      _ = eGrad (eLaplacian f) x k - eGrad f x k - ∑ j : Fin n, x.ofLp j * eHess f x j k := by ring

  -- Uniform per-coordinate bound: |∂ₖ(Lf)| ≤ n‖D³f‖ + ‖Df‖ + n‖x‖‖D²f‖.
  let B : ℝ :=
    n * ‖iteratedFDeriv ℝ 3 f x‖ + ‖fderiv ℝ f x‖ + n * ‖x‖ * ‖iteratedFDeriv ℝ 2 f x‖
  have hB_nonneg : 0 ≤ B := by
    simp only [B]
    positivity
  have h_eGrad_bound : ∀ k : Fin n, |eGrad (ouGeneratorEuc f) x k| ≤ B := by
    intro k
    have hk := h_eGrad_Lf k
    -- Bound the Laplacian gradient' term using the third derivative.
    have h_lapl_term :
        |eGrad (eLaplacian f) x k| ≤ n * ‖iteratedFDeriv ℝ 3 f x‖ := by
      have h_third_sum : eGrad (eLaplacian f) x k = ∑ j : Fin n, eThirdDeriv f x k j j := by
        symm
        exact sum_third_deriv_eq_eGrad_eLaplacian f hf x k
      rw [h_third_sum]
      calc |∑ j : Fin n, eThirdDeriv f x k j j|
          ≤ ∑ j : Fin n, |eThirdDeriv f x k j j| := by
                exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin n, ‖iteratedFDeriv ℝ 3 f x‖ := by
              apply Finset.sum_le_sum
              intro j _
              exact eThirdDeriv_le_iteratedFDeriv_norm f hf x k j j
        _ = n * ‖iteratedFDeriv ℝ 3 f x‖ := by
              simp [Finset.sum_const]
    have h_grad_term : |eGrad f x k| ≤ ‖fderiv ℝ f x‖ := by
      have hf_diffAt : DifferentiableAt ℝ f x :=
        (hf.differentiable (by decide : (3 : WithTop ℕ∞) ≠ 0)) x
      exact eGrad_le_fderiv_norm f x k hf_diffAt
    have h_drift_term :
        |∑ j : Fin n, x.ofLp j * eHess f x j k| ≤ n * ‖x‖ * ‖iteratedFDeriv ℝ 2 f x‖ := by
      calc |∑ j : Fin n, x.ofLp j * eHess f x j k|
          ≤ ∑ j : Fin n, |x.ofLp j * eHess f x j k| := by
                exact Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, |x.ofLp j| * |eHess f x j k| := by
              apply Finset.sum_congr rfl
              intro j _
              simp [abs_mul]
        _ ≤ ∑ _j : Fin n, ‖x‖ * ‖iteratedFDeriv ℝ 2 f x‖ := by
              apply Finset.sum_le_sum
              intro j _
              -- |x_j| ≤ ‖x‖
              have hxj : |x.ofLp j| ≤ ‖x‖ := by
                -- `xⱼ² ≤ ∑ᵢ xᵢ²`, then take square roots.
                rw [EuclideanSpace.norm_eq]
                have h_sq :
                    (x.ofLp j) ^ 2 ≤ ∑ i : Fin n, (x.ofLp i) ^ 2 :=
                  Finset.single_le_sum (f := fun i => (x.ofLp i) ^ 2)
                    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
                have h_sqrt := Real.sqrt_le_sqrt h_sq
                simpa [Real.sqrt_sq_eq_abs] using h_sqrt
              have hH : |eHess f x j k| ≤ ‖iteratedFDeriv ℝ 2 f x‖ :=
                eHess_le_iteratedFDeriv_norm f hf2 x j k
              have hx_nonneg : 0 ≤ ‖x‖ := norm_nonneg _
              exact mul_le_mul hxj hH (abs_nonneg _) hx_nonneg
        _ = n * ‖x‖ * ‖iteratedFDeriv ℝ 2 f x‖ := by
              simp [Finset.sum_const, mul_assoc]
    -- Triangle inequality.
    have h_tri :
        |eGrad (ouGeneratorEuc f) x k| ≤
          |eGrad (eLaplacian f) x k| + |eGrad f x k| + |∑ j : Fin n, x.ofLp j * eHess f x j k| := by
      calc
        |eGrad (ouGeneratorEuc f) x k|
            = |eGrad (eLaplacian f) x k + (-eGrad f x k) + (-(∑ j : Fin n, x.ofLp j * eHess f x j k))| := by
                have h_abs := congrArg (fun t => |t|) hk
                simpa only [sub_eq_add_neg, add_assoc] using h_abs
        _ ≤ |eGrad (eLaplacian f) x k + (-eGrad f x k)| +
              |-(∑ j : Fin n, x.ofLp j * eHess f x j k)| := by
                simpa [add_assoc] using (abs_add_le (eGrad (eLaplacian f) x k + (-eGrad f x k))
                  (-(∑ j : Fin n, x.ofLp j * eHess f x j k)))
        _ ≤ (|eGrad (eLaplacian f) x k| + |-eGrad f x k|) +
              |∑ j : Fin n, x.ofLp j * eHess f x j k| := by
                have h1 :
                    |eGrad (eLaplacian f) x k + (-eGrad f x k)| ≤
                      |eGrad (eLaplacian f) x k| + |-eGrad f x k| :=
                  abs_add_le _ _
                have h2 :
                    |-(∑ j : Fin n, x.ofLp j * eHess f x j k)| ≤
                      |∑ j : Fin n, x.ofLp j * eHess f x j k| := by
                  simp [abs_neg]
                exact add_le_add h1 h2
        _ = |eGrad (eLaplacian f) x k| + |eGrad f x k| + |∑ j : Fin n, x.ofLp j * eHess f x j k| := by
              simp only [abs_neg, add_comm]
    have : |eGrad (ouGeneratorEuc f) x k| ≤
        n * ‖iteratedFDeriv ℝ 3 f x‖ + ‖fderiv ℝ f x‖ + n * ‖x‖ * ‖iteratedFDeriv ℝ 2 f x‖ := by
      calc |eGrad (ouGeneratorEuc f) x k|
          ≤ |eGrad (eLaplacian f) x k| + |eGrad f x k| + |∑ j : Fin n, x.ofLp j * eHess f x j k| := h_tri
        _ ≤ (n * ‖iteratedFDeriv ℝ 3 f x‖) + ‖fderiv ℝ f x‖ + (n * ‖x‖ * ‖iteratedFDeriv ℝ 2 f x‖) := by
              have h12 :
                  |eGrad (eLaplacian f) x k| + |eGrad f x k| ≤
                    (n * ‖iteratedFDeriv ℝ 3 f x‖) + ‖fderiv ℝ f x‖ :=
                add_le_add h_lapl_term h_grad_term
              have h123 :=
                add_le_add h12 h_drift_term
              simpa [add_assoc] using h123
    simpa [B, add_assoc, add_left_comm, add_comm] using this

  have h_sum_sq :
      ∑ k : Fin n, (eGrad (ouGeneratorEuc f) x k)^2 ≤ n * B^2 := by
    have h_each : ∀ k : Fin n, (eGrad (ouGeneratorEuc f) x k)^2 ≤ B^2 := by
      intro k
      have hk := h_eGrad_bound k
      have hmul :
          |eGrad (ouGeneratorEuc f) x k| * |eGrad (ouGeneratorEuc f) x k| ≤ B * B :=
        mul_le_mul hk hk (abs_nonneg _) hB_nonneg
      simpa [pow_two, sq_abs] using hmul
    calc ∑ k : Fin n, (eGrad (ouGeneratorEuc f) x k)^2
        ≤ ∑ _k : Fin n, B^2 := Finset.sum_le_sum (fun k _ => h_each k)
      _ = n * B^2 := by simp [Finset.sum_const]

  have h_sqrt_sum :
      Real.sqrt (∑ k : Fin n, (eGrad (ouGeneratorEuc f) x k)^2) ≤ Real.sqrt (n * B^2) :=
    Real.sqrt_le_sqrt h_sum_sq

  have h_sqrt_mul :
      Real.sqrt (n * B^2) = Real.sqrt n * B := by
    have hn' : (0 : ℝ) ≤ n := by positivity
    have hB2 : 0 ≤ B^2 := sq_nonneg _
    calc
      Real.sqrt (n * B^2) = Real.sqrt n * Real.sqrt (B^2) := by
          simp
      _ = Real.sqrt n * |B| := by simp [Real.sqrt_sq_eq_abs]
      _ = Real.sqrt n * B := by simp [abs_of_nonneg hB_nonneg]

  have h_sqrt_n_le_n : Real.sqrt n ≤ n := by
    -- `n ≥ 1` implies `n ≤ n^2`, hence `√n ≤ √(n^2) = n`.
    have hn_le : (n : ℝ) ≤ (n : ℝ)^2 := by
      have hn' : (0 : ℝ) ≤ n := hn_nonneg
      simpa [pow_two, mul_assoc] using (mul_le_mul_of_nonneg_left hn_ge_one hn')
    have := Real.sqrt_le_sqrt hn_le
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg hn_nonneg] using this

  have h_fderiv_le : ‖fderiv ℝ (ouGeneratorEuc f) x‖ ≤ n * B := by
    calc ‖fderiv ℝ (ouGeneratorEuc f) x‖
        ≤ Real.sqrt (∑ k : Fin n, (eGrad (ouGeneratorEuc f) x k)^2) := h_fderiv_le_sqrt
      _ ≤ Real.sqrt (n * B^2) := h_sqrt_sum
      _ = Real.sqrt n * B := h_sqrt_mul
      _ ≤ n * B := by
            exact mul_le_mul_of_nonneg_right h_sqrt_n_le_n hB_nonneg

  have h_expand :
      (n : ℝ) * B =
        n^2 * ‖iteratedFDeriv ℝ 3 f x‖ + n * ‖fderiv ℝ f x‖ + n^2 * ‖x‖ * ‖iteratedFDeriv ℝ 2 f x‖ := by
    simp [B]
    ring
  simpa [h_expand] using h_fderiv_le



end Gaussian
