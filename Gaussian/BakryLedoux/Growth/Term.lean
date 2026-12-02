import Gaussian.BakryLedoux.Curvature
import Gaussian.BakryLedoux.Gap.Nonneg
import Gaussian.Isoperimetry.GaussianIntegrability
import Gaussian.Isoperimetry.Euclidean.GradNorm
import Gaussian.BakryLedoux.Helpers
open Finset

/-!
# Growth bounds for the terms of the Bakry–Ledoux gap

Elementary bounds used to show that the terms in the Bakry–Ledoux gap identity have polynomial
growth: a bound on `‖fderiv f‖` from coordinatewise gradient bounds, comparisons between the sup
norm and the Euclidean norm on `GaussianSpaceEuc n`, polynomial growth of the squared Hessian norm
`eHessNormSq` and of the carré du champ `Γ(u) = |∇u|²` (`carreduChampSelfEuc`), and boundedness
and continuity of the coefficients `gapCoeff1`, `gapCoeff2`. It also contains a few scalar
inequalities for combining constants.
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-- If `f` is differentiable and every coordinate of its gradient satisfies
`|eGrad f x k| ≤ C (1 + ‖x‖^m)`, then `‖fderiv f x‖ ≤ (√n + 1) C (1 + ‖x‖^m)`, stated as an
existential polynomial growth bound.

By Cauchy–Schwarz, `‖fderiv f x‖ ≤ √(∑_k (eGrad f x k)²) ≤ √n · C (1 + ‖x‖^m)`. -/
lemma fderiv_polynomial_growth_of_components {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf_diff : ∀ x, DifferentiableAt ℝ f x)
    (C m : ℝ) (hC : 0 < C) (hm : 0 ≤ m)
    (h_eGrad_bound : ∀ x k, |eGrad f x k| ≤ C * (1 + ‖x‖^m)) :
    ∃ C' m' : ℝ, 0 < C' ∧ 0 ≤ m' ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ C' * (1 + ‖x‖^m') := by
  refine ⟨(Real.sqrt n + 1) * C, m, ?_, hm, fun x => ?_⟩
  · -- Positivity of the constant.
    have hsqrt_nn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
    nlinarith
  -- ∑_k (eGrad f x k)² ≤ n (C (1 + ‖x‖^m))²
  have h_sum_bound : ∑ i : Fin n, (eGrad f x i)^2 ≤ n * (C * (1 + ‖x‖^m))^2 := by
    calc ∑ i : Fin n, (eGrad f x i)^2
        ≤ ∑ _ : Fin n, (C * (1 + ‖x‖^m))^2 := by
          apply Finset.sum_le_sum; intro i _
          have hi : |eGrad f x i| ≤ C * (1 + ‖x‖^m) := h_eGrad_bound x i
          calc (eGrad f x i)^2 = |eGrad f x i|^2 := by rw [sq_abs]
            _ ≤ (C * (1 + ‖x‖^m))^2 := sq_le_sq' (by linarith [abs_nonneg (eGrad f x i)]) hi
      _ = n * (C * (1 + ‖x‖^m))^2 := by simp [Finset.sum_const]
  -- ‖fderiv ℝ f x‖ ≤ √(∑_k (eGrad f x k)²) (`norm_fderiv_le_eGradNorm`)
  have h_fderiv_bound : ‖fderiv ℝ f x‖ ≤ Real.sqrt (∑ i : Fin n, (eGrad f x i)^2) := by
    simpa [eGradNorm] using norm_fderiv_le_eGradNorm f x (hf_diff x)
  calc ‖fderiv ℝ f x‖
      ≤ Real.sqrt (∑ i : Fin n, (eGrad f x i)^2) := h_fderiv_bound
    _ ≤ Real.sqrt (n * (C * (1 + ‖x‖^m))^2) := Real.sqrt_le_sqrt h_sum_bound
    _ = Real.sqrt n * (C * (1 + ‖x‖^m)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (by positivity)]
    _ = C * Real.sqrt n * (1 + ‖x‖^m) := by ring
    _ ≤ (Real.sqrt n + 1) * C * (1 + ‖x‖^m) := by
        have h1 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
        have h2 : 0 ≤ 1 + ‖x‖^m := by
          have := Real.rpow_nonneg (norm_nonneg x) m
          linarith
        nlinarith

/-- `√y / (1 + y) ≤ 1/2` for `y ≥ 0`. -/
lemma sqrt_div_one_add_le_half {y : ℝ} (hy : 0 ≤ y) :
    Real.sqrt y / (1 + y) ≤ (1/2 : ℝ) := by
  have hden : 0 < 1 + y := by linarith
  have hsq : 0 ≤ (Real.sqrt y - 1)^2 := sq_nonneg (Real.sqrt y - 1)
  have hlin : 2 * Real.sqrt y ≤ 1 + y := by
    -- Expand `(√y - 1)^2 ≥ 0` to `y - 2√y + 1 ≥ 0`.
    have hsq_y : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
    have : 0 ≤ y - 2 * Real.sqrt y + 1 := by
      calc y - 2 * Real.sqrt y + 1
          = Real.sqrt y ^ 2 - 2 * Real.sqrt y + 1 := by rw [hsq_y]
        _ = (Real.sqrt y - 1) ^ 2 := by ring
        _ ≥ 0 := sq_nonneg _
    linarith
  have : Real.sqrt y ≤ (1/2 : ℝ) * (1 + y) := by nlinarith
  exact (div_le_iff₀ hden).2 (by simpa [mul_assoc, mul_left_comm, mul_comm] using this)

/-- Triangle inequality for absolute value: |a - b| ≤ |a| + |b|. -/
lemma abs_sub_le_abs_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  have h1 : |a - b| = |a + (-b)| := by ring_nf
  rw [h1]
  have := norm_add_le a (-b)
  simp only [Real.norm_eq_abs, abs_neg] at this ⊢
  exact this

/-- `0 ≤ C (1 + ‖x‖^m)` for `C ≥ 0`. -/
lemma mul_rpow_nonneg_bound {x C : ℝ} {m : ℝ} (hC : 0 ≤ C) :
    0 ≤ C * (1 + ‖x‖^m) := by
  have hrpow : 0 ≤ ‖x‖^m := Real.rpow_nonneg (norm_nonneg x) m
  exact mul_nonneg hC (by linarith)

/-- If `0 ≤ W ≤ φ_inv`, `0 ≤ v_grad ≤ v_bd (2 Cv m1p)` and `0 ≤ S_term ≤ sqrtn Ch m1p`, then
`W (v_grad + S_term) ≤ φ_inv (2 v_bd Cv + sqrtn Ch) m1p`. (The statement also assumes
`0 ≤ (2 v_bd Cv + sqrtn Ch) m1p`.) -/
lemma weight_bound_combine {W φ_inv v_bd v_grad S_term Cv Ch sqrtn m1p : ℝ}
    (hw : W ≤ φ_inv) (hw_nn : 0 ≤ W)
    (hv_term : v_grad ≤ v_bd * (2 * Cv * m1p))
    (hS_term : S_term ≤ sqrtn * Ch * m1p)
    (hv_nn : 0 ≤ v_grad) (hS_nn : 0 ≤ S_term)
    (_hcoef_nn : 0 ≤ (2 * v_bd * Cv + sqrtn * Ch) * m1p) :
    W * (v_grad + S_term) ≤ φ_inv * (2 * v_bd * Cv + sqrtn * Ch) * m1p := by
  have h1 : v_grad + S_term ≤ v_bd * (2 * Cv * m1p) + sqrtn * Ch * m1p := by linarith
  have h2 : v_bd * (2 * Cv * m1p) + sqrtn * Ch * m1p = (2 * v_bd * Cv + sqrtn * Ch) * m1p := by ring
  have h3 : v_grad + S_term ≤ (2 * v_bd * Cv + sqrtn * Ch) * m1p := by linarith
  calc W * (v_grad + S_term)
      ≤ W * ((2 * v_bd * Cv + sqrtn * Ch) * m1p) := by nlinarith [_hcoef_nn]
    _ ≤ φ_inv * ((2 * v_bd * Cv + sqrtn * Ch) * m1p) := by nlinarith [_hcoef_nn]
    _ = φ_inv * (2 * v_bd * Cv + sqrtn * Ch) * m1p := by ring

/-- `√n ≤ n + 1`. -/
lemma sqrt_le_add_one (n : ℕ) : Real.sqrt n ≤ (n : ℝ) + 1 := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith [Real.mul_self_sqrt hn]

/-- Absorbs the constants of `weight_bound_combine`:
`φ_inv (2 v_bd Cv + sqrtn Ch) ≤ 4 φ_inv (v_bd + 1)(Cv + Ch + 1) n1` when `sqrtn ≤ n1`,
`1 ≤ n1` and the constants are nonnegative. -/
lemma coef_absorb {v_bd Cv Ch sqrtn φ_inv n1 : ℝ}
    (hφ : 0 < φ_inv) (hvb_pos : 0 < v_bd + 1) (hCvCh_pos : 0 < Cv + Ch + 1)
    (hn_pos : 0 < n1) (hvb : v_bd ≤ v_bd + 1) (hCv_le : Cv ≤ Cv + Ch + 1)
    (hCh_le : Ch ≤ Cv + Ch + 1) (hsqrt : sqrtn ≤ n1) (hn1 : 1 ≤ n1)
    (hCv_nn : 0 ≤ Cv) (hCh_nn : 0 ≤ Ch) (hvbd_nn : 0 ≤ v_bd) (_hsn_nn : 0 ≤ sqrtn) :
    φ_inv * (2 * v_bd * Cv + sqrtn * Ch) ≤ 4 * φ_inv * (v_bd + 1) * (Cv + Ch + 1) * n1 := by
  -- v_bd Cv ≤ (v_bd + 1)(Cv + Ch + 1)
  have hprod1 : v_bd * Cv ≤ (v_bd + 1) * (Cv + Ch + 1) := by
    have := mul_le_mul hvb hCv_le hCv_nn (by linarith : 0 ≤ v_bd + 1)
    linarith
  -- v_bd Cv ≤ (v_bd + 1)(Cv + Ch + 1) n1
  have hprod1' : v_bd * Cv ≤ (v_bd + 1) * (Cv + Ch + 1) * n1 := by
    have h := mul_le_mul_of_nonneg_right hprod1 (le_of_lt hn_pos)
    have hone : (v_bd + 1) * (Cv + Ch + 1) ≤ (v_bd + 1) * (Cv + Ch + 1) * n1 := by
      have := mul_le_mul_of_nonneg_left hn1 (by nlinarith : 0 ≤ (v_bd + 1) * (Cv + Ch + 1))
      linarith
    linarith
  have hterm1 : 2 * v_bd * Cv ≤ 2 * (v_bd + 1) * (Cv + Ch + 1) * n1 := by linarith
  -- sqrtn Ch ≤ n1 (Cv + Ch + 1)
  have hprod2 : sqrtn * Ch ≤ n1 * (Cv + Ch + 1) := by
    have := mul_le_mul hsqrt hCh_le hCh_nn (le_of_lt hn_pos)
    linarith
  -- sqrtn Ch ≤ (v_bd + 1)(Cv + Ch + 1) n1
  have hterm2 : sqrtn * Ch ≤ 1 * (v_bd + 1) * (Cv + Ch + 1) * n1 := by
    have h1 : n1 * (Cv + Ch + 1) ≤ (v_bd + 1) * (Cv + Ch + 1) * n1 := by
      have hCvCh_nn : 0 ≤ Cv + Ch + 1 := le_of_lt hCvCh_pos
      have hn_nn : 0 ≤ n1 := le_of_lt hn_pos
      nlinarith [mul_nonneg hCvCh_nn hn_nn, mul_nonneg hvbd_nn (mul_nonneg hCvCh_nn hn_nn)]
    linarith
  have hsum : 2 * v_bd * Cv + sqrtn * Ch ≤ 3 * (v_bd + 1) * (Cv + Ch + 1) * n1 := by linarith
  have hφ_nn : 0 ≤ φ_inv := le_of_lt hφ
  calc φ_inv * (2 * v_bd * Cv + sqrtn * Ch)
      ≤ φ_inv * (4 * (v_bd + 1) * (Cv + Ch + 1) * n1) := by
          apply mul_le_mul_of_nonneg_left _ hφ_nn
          nlinarith
    _ = 4 * φ_inv * (v_bd + 1) * (Cv + Ch + 1) * n1 := by ring

/-! ### Norm comparisons on `GaussianSpaceEuc` -/

/-- The sup norm on `Fin n → ℝ` is at most the Euclidean (L²) norm: `‖x.ofLp‖ ≤ ‖x‖`. It turns
bounds in terms of `‖x.ofLp‖` into bounds in terms of `‖x‖`. -/
lemma norm_ofLp_le_norm {n : ℕ} (x : GaussianSpaceEuc n) : ‖x.ofLp‖ ≤ ‖x‖ := by
  apply pi_norm_le_iff_of_nonneg (norm_nonneg x) |>.mpr
  intro i
  calc ‖x.ofLp i‖ = ‖x i‖ := rfl
    _ ≤ ‖x‖ := PiLp.norm_apply_le x i

/-- `‖x.ofLp‖^m ≤ ‖x‖^m` for `m ≥ 0`. -/
lemma rpow_ofLp_le_rpow {n : ℕ} (x : GaussianSpaceEuc n) {m : ℝ} (hm : 0 ≤ m) :
    ‖x.ofLp‖^m ≤ ‖x‖^m :=
  Real.rpow_le_rpow (norm_nonneg _) (norm_ofLp_le_norm x) hm

/-- `1 + ‖x.ofLp‖^m ≤ 1 + ‖x‖^m` for `m ≥ 0`. -/
lemma one_add_rpow_ofLp_le {n : ℕ} (x : GaussianSpaceEuc n) {m : ℝ} (hm : 0 ≤ m) :
    1 + ‖x.ofLp‖^m ≤ 1 + ‖x‖^m := by
  have h := rpow_ofLp_le_rpow x hm
  linarith

/-- `C (1 + ‖x.ofLp‖^m) ≤ C (1 + ‖x‖^m)` for `C ≥ 0` and `m ≥ 0`. -/
lemma polyGrowth_upgrade_ofLp {n : ℕ} (x : GaussianSpaceEuc n) {C m : ℝ}
    (hC : 0 ≤ C) (hm : 0 ≤ m) :
    C * (1 + ‖x.ofLp‖^m) ≤ C * (1 + ‖x‖^m) :=
  mul_le_mul_of_nonneg_left (one_add_rpow_ofLp_le x hm) hC

/-- `C (1 + x^m) ≤ (|C| + 1)(1 + x^m)` for `x ≥ 0`. -/
lemma polyGrowth_absorb_const {C m : ℝ} {x : ℝ} (hx : 0 ≤ x) :
    C * (1 + x^m) ≤ (|C| + 1) * (1 + x^m) := by
  have h1 : 0 ≤ 1 + x^m := by
    have := Real.rpow_nonneg hx m
    linarith
  have h2 : C ≤ |C| := le_abs_self C
  have h3 : |C| ≤ |C| + 1 := by linarith
  calc C * (1 + x^m) ≤ |C| * (1 + x^m) := mul_le_mul_of_nonneg_right h2 h1
    _ ≤ (|C| + 1) * (1 + x^m) := mul_le_mul_of_nonneg_right h3 h1

/-- If `‖D^k f(x)‖ ≤ nPow · C (1 + ‖x.ofLp‖^m)` with `nPow ≥ 0`, `C > 0` and `m ≥ 0`, then
`‖D^k f(x)‖ ≤ (nPow · C + 1)(1 + ‖x‖^m)`. -/
lemma iteratedFDeriv_growth_upgrade {n : ℕ} (f : GaussianSpaceEuc n → ℝ) (k : ℕ)
    {nPow C m : ℝ} (hnPow : 0 ≤ nPow) (hC : 0 < C) (hm : 0 ≤ m)
    (x : GaussianSpaceEuc n)
    (h_bound : ‖iteratedFDeriv ℝ k f x‖ ≤ nPow * (C * (1 + ‖x.ofLp‖^m))) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ (nPow * C + 1) * (1 + ‖x‖^m) := by
  calc ‖iteratedFDeriv ℝ k f x‖
      ≤ nPow * (C * (1 + ‖x.ofLp‖^m)) := h_bound
    _ ≤ nPow * (C * (1 + ‖x‖^m)) := by
        apply mul_le_mul_of_nonneg_left _ hnPow
        exact polyGrowth_upgrade_ofLp x (le_of_lt hC) hm
    _ = nPow * C * (1 + ‖x‖^m) := by ring
    _ ≤ (nPow * C + 1) * (1 + ‖x‖^m) := by
        have h1 : 0 ≤ 1 + ‖x‖^m := BakryLedouxHelpers.one_add_rpow_nonneg ‖x‖ m (norm_nonneg x)
        nlinarith

/-! ### Polynomial growth of `eHessNormSq` -/

/-- The squared Hessian norm is nonnegative. -/
lemma eHessNormSq_nonneg {n : ℕ} (f : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n) :
    0 ≤ eHessNormSq f x := by
  simp only [eHessNormSq]
  apply Finset.sum_nonneg; intro i _; apply Finset.sum_nonneg; intro j _; exact sq_nonneg _

/-- The squared Hessian norm is bounded by n² times the squared operator norm of D²f. -/
lemma eHessNormSq_le_sq_iteratedFDeriv {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 2 f) (x : GaussianSpaceEuc n) :
    eHessNormSq f x ≤ (n : ℝ)^2 * ‖iteratedFDeriv ℝ 2 f x‖^2 := by
  have h_each : ∀ i j : Fin n, (eHess f x i j)^2 ≤ ‖iteratedFDeriv ℝ 2 f x‖^2 := by
    intro i j
    have hle : |eHess f x i j| ≤ ‖iteratedFDeriv ℝ 2 f x‖ :=
      eHess_le_iteratedFDeriv_norm f hf x i j
    have : (eHess f x i j)^2 = |eHess f x i j|^2 := (sq_abs _).symm
    rw [this]
    exact sq_le_sq' (by linarith [abs_nonneg (eHess f x i j)]) hle
  have hsum : ∑ i : Fin n, ∑ j : Fin n, (eHess f x i j)^2 ≤
      ∑ _i : Fin n, ∑ _j : Fin n, ‖iteratedFDeriv ℝ 2 f x‖^2 := by
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    exact h_each i j
  have hconst : ∑ _i : Fin n, ∑ _j : Fin n, ‖iteratedFDeriv ℝ 2 f x‖^2 =
      (n : ℝ)^2 * ‖iteratedFDeriv ℝ 2 f x‖^2 := by
    simp [Finset.sum_const]; ring
  simpa [eHessNormSq, pow_two, mul_assoc] using le_trans hsum (le_of_eq hconst)

/-- If `f` is `C²` and `‖D²f(x)‖ ≤ C (1 + ‖x‖^m)`, then the squared Hessian norm
`eHessNormSq f` has polynomial growth. -/
lemma eHessNormSq_polynomial_growth {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 2 f) (C m : ℝ) (hC : 0 < C) (hm : 0 ≤ m)
    (hD2 : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C * (1 + ‖x‖^m)) :
    ∃ C' m' : ℝ, 0 < C' ∧ 0 ≤ m' ∧ ∀ x, |eHessNormSq f x| ≤ C' * (1 + ‖x‖^m') := by
  -- Polynomial growth of `‖D²f‖²` from `mul_polyGrowth`.
  have hD2sq_poly : ∃ Ch mh : ℝ, 0 < Ch ∧ 0 ≤ mh ∧
      ∀ x, ‖(‖iteratedFDeriv ℝ 2 f x‖ : ℝ) * ‖iteratedFDeriv ℝ 2 f x‖‖ ≤ Ch * (1 + ‖x‖^mh) := by
    refine mul_polyGrowth (n := n)
      (f := fun x => (‖iteratedFDeriv ℝ 2 f x‖ : ℝ))
      (g := fun x => ‖iteratedFDeriv ℝ 2 f x‖)
      (C₁ := C) (m₁ := m) (C₂ := C) (m₂ := m)
      hC hm hC hm (fun x => ?_) (fun x => ?_)
    all_goals simpa using hD2 x
  obtain ⟨Ch, mh, hCh, hmh, hD2sq_bd⟩ := hD2sq_poly
  refine ⟨(n : ℝ)^2 * Ch + 1, mh, by positivity, hmh, fun x => ?_⟩
  have h_nonneg := eHessNormSq_nonneg f x
  have h_le := eHessNormSq_le_sq_iteratedFDeriv f hf x
  have hD2sq_simp : ‖iteratedFDeriv ℝ 2 f x‖^2 ≤ Ch * (1 + ‖x‖^mh) := by
    simpa [pow_two, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      using hD2sq_bd x
  calc |eHessNormSq f x| = eHessNormSq f x := abs_of_nonneg h_nonneg
    _ ≤ (n : ℝ)^2 * ‖iteratedFDeriv ℝ 2 f x‖^2 := h_le
    _ ≤ (n : ℝ)^2 * (Ch * (1 + ‖x‖^mh)) := by gcongr
    _ = ((n : ℝ)^2 * Ch) * (1 + ‖x‖^mh) := by ring
    _ ≤ ((n : ℝ)^2 * Ch + 1) * (1 + ‖x‖^mh) := by
        have hpos : 0 ≤ (1 : ℝ) + ‖x‖^mh := by positivity
        nlinarith

/-! ### Polynomial growth of `carreduChampSelfEuc` -/

/-- If `u` is `C¹` and `‖Du(x)‖ ≤ C (1 + ‖x‖^m)`, then `Γ(u) = |∇u|²` has polynomial growth. -/
lemma carreduChampSelfEuc_polynomial_growth {n : ℕ} (u : GaussianSpaceEuc n → ℝ)
    (hu : ContDiff ℝ 1 u) (C m : ℝ) (hC : 0 < C) (hm : 0 ≤ m)
    (hD1 : ∀ x, ‖fderiv ℝ u x‖ ≤ C * (1 + ‖x‖^m)) :
    ∃ C' m' : ℝ, 0 < C' ∧ 0 ≤ m' ∧ ∀ x, |carreduChampSelfEuc u x| ≤ C' * (1 + ‖x‖^m') := by
  -- Polynomial growth of `‖Du‖²` from `mul_polyGrowth`.
  have hDu_sq_poly : ∃ Cg mg : ℝ, 0 < Cg ∧ 0 ≤ mg ∧
      ∀ x, ‖(‖fderiv ℝ u x‖ : ℝ) * ‖fderiv ℝ u x‖‖ ≤ Cg * (1 + ‖x‖^mg) := by
    refine mul_polyGrowth (n := n)
      (f := fun x => (‖fderiv ℝ u x‖ : ℝ)) (g := fun x => ‖fderiv ℝ u x‖)
      (C₁ := C) (m₁ := m) (C₂ := C) (m₂ := m)
      hC hm hC hm (fun x => ?_) (fun x => ?_)
    all_goals simpa using hD1 x
  obtain ⟨Cg, mg, hCg, hmg, hDu_sq_bd⟩ := hDu_sq_poly
  refine ⟨Cg, mg, hCg, hmg, fun x => ?_⟩
  have hu_diff : DifferentiableAt ℝ u x :=
    (hu.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
  have h_abs_le : |carreduChampSelfEuc u x| ≤ ‖fderiv ℝ u x‖ * ‖fderiv ℝ u x‖ := by
    simpa [carreduChampSelfEuc] using
      abs_carreduChampEuc_le_fderiv_mul (n := n) u u x hu_diff hu_diff
  have h_sq_bd : ‖fderiv ℝ u x‖ * ‖fderiv ℝ u x‖ ≤ Cg * (1 + ‖x‖^mg) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      using hDu_sq_bd x
  exact le_trans h_abs_le h_sq_bd

/-! ### Boundedness of `gapCoeff1`, `gapCoeff2` -/

/-- The coefficient `gapCoeff2 v = φ(v)/√(1 + Γv)` satisfies `|gapCoeff2 v x| ≤ 1`. -/
lemma gapCoeff2_bounded {n : ℕ} (v : GaussianSpaceEuc n → ℝ) :
    ∀ x, |gapCoeff2 v x| ≤ 1 := by
  intro x
  unfold gapCoeff2
  have h_phi_le : stdNormalPDF (v x) ≤ 1 := stdNormalPDF_le_one (v x)
  have h_nonneg : 0 ≤ carreduChampSelfEuc v x := carreduChampSelfEuc_nonneg v x
  have h_denom_ge : 1 ≤ Real.sqrt (1 + carreduChampSelfEuc v x) := by
    calc 1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + carreduChampSelfEuc v x) := Real.sqrt_le_sqrt (by linarith)
  calc |stdNormalPDF (v x) / Real.sqrt (1 + carreduChampSelfEuc v x)|
      = stdNormalPDF (v x) / Real.sqrt (1 + carreduChampSelfEuc v x) := by
          apply abs_of_nonneg
          apply div_nonneg (stdNormalPDF_nonneg _) (Real.sqrt_nonneg _)
    _ ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.2 (by linarith [h_nonneg]))]
        calc stdNormalPDF (v x) ≤ 1 := h_phi_le
          _ ≤ Real.sqrt (1 + carreduChampSelfEuc v x) := h_denom_ge

/-- The coefficient `gapCoeff1 v = φ(v)/(1 + Γv)^(3/2)` satisfies `|gapCoeff1 v x| ≤ 1`. -/
lemma gapCoeff1_bounded {n : ℕ} (v : GaussianSpaceEuc n → ℝ) :
    ∀ x, |gapCoeff1 v x| ≤ 1 := by
  intro x
  have h_phi_le : stdNormalPDF (v x) ≤ 1 := stdNormalPDF_le_one (v x)
  have h_nonneg : 0 ≤ carreduChampSelfEuc v x := carreduChampSelfEuc_nonneg v x
  have h_denom_pos : 0 < Real.sqrt (1 + carreduChampSelfEuc v x) :=
    Real.sqrt_pos.2 (by linarith)
  have h_denom_ge : 1 ≤ Real.sqrt (1 + carreduChampSelfEuc v x) := by
    calc 1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + carreduChampSelfEuc v x) := Real.sqrt_le_sqrt (by linarith)
  have h_denom3_ge : 1 ≤ Real.sqrt (1 + carreduChampSelfEuc v x) ^ 3 := by
    calc 1 = 1 * 1 * 1 := by ring
      _ ≤ Real.sqrt (1 + carreduChampSelfEuc v x) *
          Real.sqrt (1 + carreduChampSelfEuc v x) *
          Real.sqrt (1 + carreduChampSelfEuc v x) := by
          nlinarith [h_denom_ge, Real.sqrt_nonneg (1 + carreduChampSelfEuc v x)]
      _ = Real.sqrt (1 + carreduChampSelfEuc v x) ^ 3 := by ring
  have h_gapCoeff1_eq : gapCoeff1 v x =
      stdNormalPDF (v x) / Real.sqrt (1 + carreduChampSelfEuc v x) ^ 3 := rfl
  calc |gapCoeff1 v x|
      = |stdNormalPDF (v x) / Real.sqrt (1 + carreduChampSelfEuc v x) ^ 3| := by rw [h_gapCoeff1_eq]
    _ = stdNormalPDF (v x) / Real.sqrt (1 + carreduChampSelfEuc v x) ^ 3 := by
          apply abs_of_nonneg
          apply div_nonneg (stdNormalPDF_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _)
    _ ≤ 1 := by
        rw [div_le_one (pow_pos h_denom_pos 3)]
        calc stdNormalPDF (v x) ≤ 1 := h_phi_le
          _ ≤ Real.sqrt (1 + carreduChampSelfEuc v x) ^ 3 := h_denom3_ge

/-! ### Continuity of `gapCoeff1`, `gapCoeff2` -/

/-- The coefficient `gapCoeff2 v` is continuous when `v` is `C¹`. -/
lemma gapCoeff2_continuous {n : ℕ} (v : GaussianSpaceEuc n → ℝ) (hv : ContDiff ℝ 1 v) :
    Continuous (gapCoeff2 v) := by
  have hv_cont : Continuous v := hv.continuous
  have hv1 : ContDiff ℝ (0 + 1) v := by simpa using hv
  have hGamma_cont : Continuous fun x => carreduChampSelfEuc v x := by
    simpa using (carreduChampSelfEuc_contDiff (n := n) (k := (0 : ℕ∞)) v (by simpa using hv1)).continuous
  let denom : GaussianSpaceEuc n → ℝ := fun x => Real.sqrt (1 + carreduChampSelfEuc v x)
  have h_denom_cont : Continuous denom := by
    have h_inside : Continuous fun x => (1 : ℝ) + carreduChampSelfEuc v x :=
      continuous_const.add hGamma_cont
    change Continuous ((fun u : ℝ => Real.sqrt u) ∘
      fun x => (1 : ℝ) + carreduChampSelfEuc v x)
    exact Real.continuous_sqrt.comp h_inside
  have h_denom_ne : ∀ x, denom x ≠ 0 := by
    intro x
    have hnn : 0 ≤ carreduChampSelfEuc v x := carreduChampSelfEuc_nonneg v x
    have hpos : 0 < (1 : ℝ) + carreduChampSelfEuc v x := by linarith
    simpa [denom] using (Real.sqrt_ne_zero').2 hpos
  have h_num_cont : Continuous fun x => stdNormalPDF (v x) :=
    stdNormalPDF_continuous.comp hv_cont
  have h_eq : (fun x => gapCoeff2 v x) = fun x => stdNormalPDF (v x) / denom x := rfl
  change Continuous (fun x => gapCoeff2 v x)
  rw [h_eq]
  exact (h_num_cont.div h_denom_cont h_denom_ne).congr (by
    intro x
    rfl)

/-- The coefficient `gapCoeff1 v` is continuous when `v` is `C¹`. -/
lemma gapCoeff1_continuous {n : ℕ} (v : GaussianSpaceEuc n → ℝ) (hv : ContDiff ℝ 1 v) :
    Continuous (gapCoeff1 v) := by
  have hv_cont : Continuous v := hv.continuous
  have hv1 : ContDiff ℝ (0 + 1) v := by simpa using hv
  have hGamma_cont : Continuous fun x => carreduChampSelfEuc v x := by
    simpa using (carreduChampSelfEuc_contDiff (n := n) (k := (0 : ℕ∞)) v (by simpa using hv1)).continuous
  let denom : GaussianSpaceEuc n → ℝ := fun x => Real.sqrt (1 + carreduChampSelfEuc v x) ^ 3
  have h_denom_cont : Continuous denom := by
    have h_inside : Continuous fun x => (1 : ℝ) + carreduChampSelfEuc v x :=
      continuous_const.add hGamma_cont
    have h_sqrt : Continuous fun x => Real.sqrt ((1 : ℝ) + carreduChampSelfEuc v x) :=
      (Real.continuous_sqrt.comp h_inside).congr (by
        intro x
        rfl)
    exact (h_sqrt.pow 3).congr (by
      intro x
      rfl)
  have h_denom_ne : ∀ x, denom x ≠ 0 := by
    intro x
    have hnn : 0 ≤ carreduChampSelfEuc v x := carreduChampSelfEuc_nonneg v x
    have hpos : 0 < (1 : ℝ) + carreduChampSelfEuc v x := by linarith
    have hsqrt_ne : Real.sqrt ((1 : ℝ) + carreduChampSelfEuc v x) ≠ 0 :=
      (Real.sqrt_ne_zero').2 hpos
    exact pow_ne_zero 3 hsqrt_ne
  have h_num_cont : Continuous fun x => stdNormalPDF (v x) :=
    stdNormalPDF_continuous.comp hv_cont
  have h_eq : (fun x => gapCoeff1 v x) = fun x => stdNormalPDF (v x) / denom x := rfl
  change Continuous (fun x => gapCoeff1 v x)
  rw [h_eq]
  exact (h_num_cont.div h_denom_cont h_denom_ne).congr (by
    intro x
    rfl)

end Gaussian
