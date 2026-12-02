import Gaussian.OU.KernelDensity.SecondDeriv
import Gaussian.OU.KernelDensity.ThirdCurriedNorm

/-!
# The third derivative of the Ornstein–Uhlenbeck kernel

For `t > 0`, an explicit formula for `D³K` in terms of `K`, `L` and `DL` (where `DK = K · L`), for
the Ornstein–Uhlenbeck (OU) kernel density `K(x, y) = ouKernelDensity t x y` and
`L = ouKernelDensity_L_func t x y`, and the resulting pointwise and operator-norm bounds
`‖D³K‖ ≤ K ‖L‖ (‖L‖² + 3C₁)`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

namespace Regularization

open KernelInterior
set_option maxHeartbeats 200000

/-- Explicit formula for the third iterated derivative of the OU kernel (`t > 0`).

    D³K applied to (u, v, w) equals:
    K × [L(u)L(v)L(w) + L(u)DL(v,w) + DL(u,v)L(w) + L(v)DL(u,w)]

    This follows from differentiating D²K = K × (L⊗L + DL):
    - D(K × L⊗L) = DK × L⊗L + K × D(L⊗L)
    - D(K × DL) = DK × DL + K × D(DL) = DK × DL (since D²L = 0)
    - DK = K × L, so DK × anything = K × L × anything
    - D(L⊗L)(u)(v,w) = DL(u,v)L(w) + L(v)DL(u,w) -/
lemma ouKernelDensity_iteratedFDeriv_three_apply {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x y : Fin n → ℝ) (m : Fin 3 → (Fin n → ℝ)) :
    iteratedFDeriv ℝ 3 (fun x' => ouKernelDensity t x' y) x m =
      ouKernelDensity t x y * (
        ouKernelDensity_L_func t x y (m 0) * ouKernelDensity_L_func t x y (m 1) *
          ouKernelDensity_L_func t x y (m 2) +
        ouKernelDensity_L_func t x y (m 0) *
          fderiv ℝ (fun x' => ouKernelDensity_L_func t x' y) x (m 1) (m 2) +
        fderiv ℝ (fun x' => ouKernelDensity_L_func t x' y) x (m 0) (m 1) *
          ouKernelDensity_L_func t x y (m 2) +
        ouKernelDensity_L_func t x y (m 1) *
          fderiv ℝ (fun x' => ouKernelDensity_L_func t x' y) x (m 0) (m 2)) := by
  -- `D³K x m = D(D²K) x (m 0) (tail m)`
  simp only [iteratedFDeriv_succ_apply_left]
  have h_smooth := ouKernelDensity_contDiff_fst (n := n) (t := t) y
  have h_diff2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 (fun x' => ouKernelDensity t x' y)) x :=
    h_smooth.differentiable_iteratedFDeriv (WithTop.coe_lt_top 2) x
  rw [← fderiv_continuousMultilinear_apply_const_apply h_diff2 (Fin.tail m) (m 0)]
  -- `D²K(x')(m 1, m 2) = K(x') (L(x')(m 1) L(x')(m 2) + DL(x')(m 1, m 2))`
  have h_tail : Fin.tail m = ![m 1, m 2] := by
    ext i; fin_cases i <;> rfl
  have h_D2K : ∀ x', iteratedFDeriv ℝ 2 (fun x'' => ouKernelDensity t x'' y) x' (Fin.tail m) =
      ouKernelDensity t x' y * (ouKernelDensity_L_func t x' y (m 1) *
        ouKernelDensity_L_func t x' y (m 2) +
        fderiv ℝ (fun x'' => ouKernelDensity_L_func t x'' y) x' (m 1) (m 2)) := by
    intro x'
    have := ouKernelDensity_iteratedFDeriv_two_apply ht x' y (Fin.tail m)
    simpa [Fin.tail] using this
  have h_func_eq : (fun x' => iteratedFDeriv ℝ 2 (fun x'' => ouKernelDensity t x'' y) x' (Fin.tail m)) =
      (fun x' => ouKernelDensity t x' y * (ouKernelDensity_L_func t x' y (m 1) *
        ouKernelDensity_L_func t x' y (m 2) +
        fderiv ℝ (fun x'' => ouKernelDensity_L_func t x'' y) x' (m 1) (m 2))) := by
    ext x'; exact h_D2K x'
  rw [h_func_eq]
  -- Product rule for `K × (L(m 1) L(m 2) + DL(m 1, m 2))`
  have hK_diff : Differentiable ℝ (fun x' => ouKernelDensity t x' y) :=
    h_smooth.differentiable (by decide : (⊤ : WithTop ℕ∞) ≠ 0)
  have hL_diff : Differentiable ℝ (fun x' => ouKernelDensity_L_func t x' y) :=
    ouKernelDensity_L_func_differentiable y
  let stuff := fun x' => ouKernelDensity_L_func t x' y (m 1) * ouKernelDensity_L_func t x' y (m 2) +
      fderiv ℝ (fun x'' => ouKernelDensity_L_func t x'' y) x' (m 1) (m 2)
  have hstuff_diff : Differentiable ℝ stuff := by
    unfold stuff
    apply Differentiable.add
    · -- L(m1) × L(m2) is differentiable
      apply Differentiable.mul
      · exact Differentiable.clm_apply hL_diff (differentiable_const _)
      · exact Differentiable.clm_apply hL_diff (differentiable_const _)
    · -- the `DL` term
      -- `DL = -(ρ²/σ²) • innerProductBilinear n` is constant in `x'`
      have hDL_const : ∀ x', fderiv ℝ (fun x'' => ouKernelDensity_L_func t x'' y) x' =
          (-(ouRho t)^2 / (ouSigma t)^2) • innerProductBilinear n := fun x' =>
        ouKernelDensity_L_func_fderiv_eq x' y
      simp only [hDL_const]
      exact differentiable_const _
  have h_eq_mul : (fun x' => ouKernelDensity t x' y * stuff x') =
      (fun x' => ouKernelDensity t x' y) * stuff := rfl
  rw [h_eq_mul]
  have h_prod := fderiv_mul (hK_diff x) (hstuff_diff x)
  rw [h_prod]
  simp only [add_apply, smul_apply]
  -- fderiv(K) x (m 0) = K × L(m 0)
  have hDK_app : fderiv ℝ (fun x' => ouKernelDensity t x' y) x (m 0) =
      ouKernelDensity t x y * ouKernelDensity_L_func t x y (m 0) := by
    rw [ouKernelDensity_fderiv_eq ht x y]
    simp only [smul_apply, smul_eq_mul]
    rfl
  rw [hDK_app]
  -- `D(L(m 1) L(m 2) + DL(m 1, m 2))(m 0) = DL(m 0, m 1) L(m 2) + L(m 1) DL(m 0, m 2) + 0`
  have h_fderiv_stuff : fderiv ℝ stuff x (m 0) =
      fderiv ℝ (fun x' => ouKernelDensity_L_func t x' y) x (m 0) (m 1) *
        ouKernelDensity_L_func t x y (m 2) +
      ouKernelDensity_L_func t x y (m 1) *
        fderiv ℝ (fun x' => ouKernelDensity_L_func t x' y) x (m 0) (m 2) := by
    unfold stuff
    have hLm1_diff : Differentiable ℝ (fun x' => ouKernelDensity_L_func t x' y (m 1)) :=
      Differentiable.clm_apply hL_diff (differentiable_const _)
    have hLm2_diff : Differentiable ℝ (fun x' => ouKernelDensity_L_func t x' y (m 2)) :=
      Differentiable.clm_apply hL_diff (differentiable_const _)
    -- fderiv L is constant, so DL(m1,m2) as function of x' is constant
    have hDL_eq : ∀ x', fderiv ℝ (fun x'' => ouKernelDensity_L_func t x'' y) x' =
        (-(ouRho t)^2 / (ouSigma t)^2) • innerProductBilinear n := fun x' =>
      ouKernelDensity_L_func_fderiv_eq x' y
    have hDLm1m2_diff : Differentiable ℝ (fun x' =>
        fderiv ℝ (fun x'' => ouKernelDensity_L_func t x'' y) x' (m 1) (m 2)) := by
      simp only [hDL_eq]
      exact differentiable_const _
    have h_eq_add : (fun x' => ouKernelDensity_L_func t x' y (m 1) * ouKernelDensity_L_func t x' y (m 2) +
        fderiv ℝ (fun x'' => ouKernelDensity_L_func t x'' y) x' (m 1) (m 2)) =
        ((fun x' => ouKernelDensity_L_func t x' y (m 1)) * (fun x' => ouKernelDensity_L_func t x' y (m 2))) +
        (fun x' => fderiv ℝ (fun x'' => ouKernelDensity_L_func t x'' y) x' (m 1) (m 2)) := rfl
    rw [h_eq_add]
    have h_sum := fderiv_add (Differentiable.mul hLm1_diff hLm2_diff x) (hDLm1m2_diff x)
    rw [h_sum]
    -- fderiv of L(m1)×L(m2) using product rule
    have h_prod_LL := fderiv_mul (hLm1_diff x) (hLm2_diff x)
    simp only [add_apply] at h_prod_LL ⊢
    rw [h_prod_LL]
    -- fderiv of DL(m1,m2) = 0 because DL is constant in x
    have hDL_fderiv_zero : (fderiv ℝ (fun x' =>
        fderiv ℝ (fun x'' => ouKernelDensity_L_func t x'' y) x' (m 1) (m 2)) x) (m 0) = 0 := by
      simp only [hDL_eq]
      have : (fun _ : Fin n → ℝ => (((-ouRho t ^ 2 / ouSigma t ^ 2) • innerProductBilinear n) (m 1)) (m 2)) =
          Function.const _ ((((-ouRho t ^ 2 / ouSigma t ^ 2) • innerProductBilinear n) (m 1)) (m 2)) := rfl
      rw [this, fderiv_const]
      simp
    rw [hDL_fderiv_zero, add_zero]
    -- fderiv of L applied at m1 evaluated at m0 = DL(m0)(m1)
    have h_fderiv_Lm1 : (fderiv ℝ (fun x' => ouKernelDensity_L_func t x' y (m 1)) x) (m 0) =
        fderiv ℝ (fun x' => ouKernelDensity_L_func t x' y) x (m 0) (m 1) := by
      rw [fderiv_clm_apply (hL_diff x) (differentiableAt_const (m 1))]
      simp
    have h_fderiv_Lm2 : (fderiv ℝ (fun x' => ouKernelDensity_L_func t x' y (m 2)) x) (m 0) =
        fderiv ℝ (fun x' => ouKernelDensity_L_func t x' y) x (m 0) (m 2) := by
      rw [fderiv_clm_apply (hL_diff x) (differentiableAt_const (m 2))]
      simp
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [h_fderiv_Lm1, h_fderiv_Lm2]
    ring
  rw [h_fderiv_stuff]
  simp only [smul_eq_mul]
  ring

/-- Pointwise bound on the third iterated derivative of the OU kernel (`t > 0`):

    |D³K(m)| ≤ K × ‖L‖ × (‖L‖² + 3C₁) × ∏ᵢ‖mᵢ‖,   C₁ = n(ρ + 1)/σ² + 1.

    Of the four terms of `ouKernelDensity_iteratedFDeriv_three_apply`, `L(m₀)L(m₁)L(m₂)` is at most
    `‖L‖³ ∏‖mᵢ‖` and each of the three terms with one factor `DL` is at most `‖L‖ ‖DL‖ ∏‖mᵢ‖`;
    finally `‖DL‖ ≤ C₁` (`ouKernelDensity_L_func_fderiv_norm_le_C1`). -/
lemma ouKernelDensity_iteratedFDeriv_three_apply_norm_le {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x y : Fin n → ℝ) (m : Fin 3 → (Fin n → ℝ)) :
    let C₁ := (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1
    ‖iteratedFDeriv ℝ 3 (fun x' => ouKernelDensity t x' y) x m‖ ≤
      ouKernelDensity t x y * ‖ouKernelDensity_L_func t x y‖ *
        (‖ouKernelDensity_L_func t x y‖^2 + 3 * C₁) * ∏ i : Fin 3, ‖m i‖ := by
  intro C₁
  rw [ouKernelDensity_iteratedFDeriv_three_apply ht x y m]
  -- Factor out `K ≥ 0`
  rw [Real.norm_eq_abs, abs_mul]
  have hK_nonneg := ouKernelDensity_nonneg t x y
  rw [abs_of_nonneg hK_nonneg]
  -- It suffices to bound the bracket by `‖L‖ (‖L‖² + 3C₁) ∏‖mᵢ‖`
  let L := ouKernelDensity_L_func t x y
  let DL := fderiv ℝ (fun x' => ouKernelDensity_L_func t x' y) x
  have hDL_bound := ouKernelDensity_L_func_fderiv_norm_le_C1 ht x y
  have hL_bound : ∀ v, |L v| ≤ ‖L‖ * ‖v‖ := fun v => L.le_opNorm v
  have hDL_bilin_bound : ∀ v w, |DL v w| ≤ ‖DL‖ * ‖v‖ * ‖w‖ := fun v w => by
    calc |DL v w| ≤ ‖DL v‖ * ‖w‖ := (DL v).le_opNorm w
      _ ≤ (‖DL‖ * ‖v‖) * ‖w‖ := by apply mul_le_mul_of_nonneg_right (DL.le_opNorm v) (norm_nonneg _)
      _ = ‖DL‖ * ‖v‖ * ‖w‖ := by ring
  have hprod : ∏ i : Fin 3, ‖m i‖ = ‖m 0‖ * ‖m 1‖ * ‖m 2‖ := by
    simp only [Fin.prod_univ_three]
  -- Term 1: L(m0) * L(m1) * L(m2)
  have h1 : |L (m 0) * L (m 1) * L (m 2)| ≤ ‖L‖^3 * ∏ i : Fin 3, ‖m i‖ := by
    rw [hprod]
    calc |L (m 0) * L (m 1) * L (m 2)|
        = |L (m 0)| * |L (m 1)| * |L (m 2)| := by rw [abs_mul, abs_mul]
      _ ≤ (‖L‖ * ‖m 0‖) * (‖L‖ * ‖m 1‖) * (‖L‖ * ‖m 2‖) := by
          apply mul_le_mul (mul_le_mul (hL_bound _) (hL_bound _) (abs_nonneg _) (by positivity))
            (hL_bound _) (abs_nonneg _) (by positivity)
      _ = ‖L‖^3 * (‖m 0‖ * ‖m 1‖ * ‖m 2‖) := by ring
  -- Term 2: L(m0) * DL(m1, m2)
  have h2 : |L (m 0) * DL (m 1) (m 2)| ≤ ‖L‖ * ‖DL‖ * ∏ i : Fin 3, ‖m i‖ := by
    rw [hprod]
    calc |L (m 0) * DL (m 1) (m 2)|
        = |L (m 0)| * |DL (m 1) (m 2)| := abs_mul _ _
      _ ≤ (‖L‖ * ‖m 0‖) * (‖DL‖ * ‖m 1‖ * ‖m 2‖) := by
          apply mul_le_mul (hL_bound _) (hDL_bilin_bound _ _) (abs_nonneg _) (by positivity)
      _ = ‖L‖ * ‖DL‖ * (‖m 0‖ * ‖m 1‖ * ‖m 2‖) := by ring
  -- Term 3: DL(m0, m1) * L(m2)
  have h3 : |DL (m 0) (m 1) * L (m 2)| ≤ ‖DL‖ * ‖L‖ * ∏ i : Fin 3, ‖m i‖ := by
    rw [hprod]
    calc |DL (m 0) (m 1) * L (m 2)|
        = |DL (m 0) (m 1)| * |L (m 2)| := abs_mul _ _
      _ ≤ (‖DL‖ * ‖m 0‖ * ‖m 1‖) * (‖L‖ * ‖m 2‖) := by
          apply mul_le_mul (hDL_bilin_bound _ _) (hL_bound _) (abs_nonneg _) (by positivity)
      _ = ‖DL‖ * ‖L‖ * (‖m 0‖ * ‖m 1‖ * ‖m 2‖) := by ring
  -- Term 4: L(m1) * DL(m0, m2)
  have h4 : |L (m 1) * DL (m 0) (m 2)| ≤ ‖L‖ * ‖DL‖ * ∏ i : Fin 3, ‖m i‖ := by
    rw [hprod]
    calc |L (m 1) * DL (m 0) (m 2)|
        = |L (m 1)| * |DL (m 0) (m 2)| := abs_mul _ _
      _ ≤ (‖L‖ * ‖m 1‖) * (‖DL‖ * ‖m 0‖ * ‖m 2‖) := by
          apply mul_le_mul (hL_bound _) (hDL_bilin_bound _ _) (abs_nonneg _) (by positivity)
      _ = ‖L‖ * ‖DL‖ * (‖m 0‖ * ‖m 1‖ * ‖m 2‖) := by ring
  have h_bracket : |L (m 0) * L (m 1) * L (m 2) + L (m 0) * DL (m 1) (m 2) +
      DL (m 0) (m 1) * L (m 2) + L (m 1) * DL (m 0) (m 2)| ≤
      ‖L‖ * (‖L‖^2 + 3 * C₁) * ∏ i : Fin 3, ‖m i‖ := by
    -- Triangle inequality
    have htri : |L (m 0) * L (m 1) * L (m 2) + L (m 0) * DL (m 1) (m 2) +
        DL (m 0) (m 1) * L (m 2) + L (m 1) * DL (m 0) (m 2)| ≤
        |L (m 0) * L (m 1) * L (m 2)| + |L (m 0) * DL (m 1) (m 2)| +
        |DL (m 0) (m 1) * L (m 2)| + |L (m 1) * DL (m 0) (m 2)| := by
      have h_tri1 := abs_add_le (L (m 0) * L (m 1) * L (m 2) + L (m 0) * DL (m 1) (m 2) +
          DL (m 0) (m 1) * L (m 2)) (L (m 1) * DL (m 0) (m 2))
      have h_tri2 := abs_add_le (L (m 0) * L (m 1) * L (m 2) + L (m 0) * DL (m 1) (m 2))
          (DL (m 0) (m 1) * L (m 2))
      have h_tri3 := abs_add_le (L (m 0) * L (m 1) * L (m 2)) (L (m 0) * DL (m 1) (m 2))
      linarith
    calc |L (m 0) * L (m 1) * L (m 2) + L (m 0) * DL (m 1) (m 2) +
           DL (m 0) (m 1) * L (m 2) + L (m 1) * DL (m 0) (m 2)|
        ≤ |L (m 0) * L (m 1) * L (m 2)| + |L (m 0) * DL (m 1) (m 2)| +
            |DL (m 0) (m 1) * L (m 2)| + |L (m 1) * DL (m 0) (m 2)| := htri
      _ ≤ ‖L‖^3 * ∏ i : Fin 3, ‖m i‖ + ‖L‖ * ‖DL‖ * ∏ i : Fin 3, ‖m i‖ +
          ‖DL‖ * ‖L‖ * ∏ i : Fin 3, ‖m i‖ + ‖L‖ * ‖DL‖ * ∏ i : Fin 3, ‖m i‖ := by
          apply add_le_add (add_le_add (add_le_add h1 h2) h3) h4
      _ = (‖L‖^3 + 3 * ‖L‖ * ‖DL‖) * ∏ i : Fin 3, ‖m i‖ := by ring
      _ = ‖L‖ * (‖L‖^2 + 3 * ‖DL‖) * ∏ i : Fin 3, ‖m i‖ := by ring
      _ ≤ ‖L‖ * (‖L‖^2 + 3 * C₁) * ∏ i : Fin 3, ‖m i‖ := by
          have hDL_le : ‖DL‖ ≤ C₁ := hDL_bound
          have h3DL : 3 * ‖DL‖ ≤ 3 * C₁ := mul_le_mul_of_nonneg_left hDL_le (by norm_num)
          have h : ‖L‖^2 + 3 * ‖DL‖ ≤ ‖L‖^2 + 3 * C₁ := add_le_add_right h3DL (‖L‖^2)
          apply mul_le_mul_of_nonneg_right
          · apply mul_le_mul_of_nonneg_left h (norm_nonneg _)
          · apply Finset.prod_nonneg; intro i _; exact norm_nonneg _
  calc ouKernelDensity t x y * |L (m 0) * L (m 1) * L (m 2) + L (m 0) * DL (m 1) (m 2) +
           DL (m 0) (m 1) * L (m 2) + L (m 1) * DL (m 0) (m 2)|
      ≤ ouKernelDensity t x y * (‖L‖ * (‖L‖^2 + 3 * C₁) * ∏ i : Fin 3, ‖m i‖) := by
        apply mul_le_mul_of_nonneg_left h_bracket hK_nonneg
    _ = ouKernelDensity t x y * ‖L‖ * (‖L‖^2 + 3 * C₁) * ∏ i : Fin 3, ‖m i‖ := by ring

/-- For `t > 0`, `‖D(D²_x K_t)(x,y)‖ ≤ K ‖L‖ (‖L‖² + 3C₁)`: the operator-norm form of
`ouKernelDensity_iteratedFDeriv_three_apply_norm_le`, via
`ContinuousMultilinearMap.opNorm_le_bound`. -/
lemma ouKernelDensity_fderiv_iteratedFDeriv_two_norm_bound {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x y : Fin n → ℝ) :
    let C₁ := (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1
    ‖fderiv ℝ (iteratedFDeriv ℝ 2 (fun x' => ouKernelDensity t x' y)) x‖ ≤
      ouKernelDensity t x y * ‖ouKernelDensity_L_func t x y‖ *
        (‖ouKernelDensity_L_func t x y‖^2 + 3 * C₁) := by
  intro C₁
  -- `‖D(D²K)‖ = ‖D³K‖`
  rw [norm_fderiv_iteratedFDeriv]
  -- Transfer the pointwise third-derivative estimate to its operator norm.
  have ⟨hK_nonneg, hK_pos⟩ := kernel_pos_bundle ht x y
  have hC₁_pos : 0 < C₁ := ouKernelDensity_fderiv_const_pos
  have hC₁_ge_one := ouKernelDensity_fderiv_const_ge_one (n := n) (t := t)
  have hL_bound := ouKernelDensity_L_func_norm_bound ht x y
  have hL_bound2 := ouKernelDensity_L_func_norm_sq_bound ht x y
  have hDL_bound := ouKernelDensity_L_func_fderiv_norm_le_C1 ht x y
  have hDK_bound := ouKernelDensity_fderiv_norm_le_K_mul_L ht x y
  have h_smooth := ouKernelDensity_contDiff_fst (n := n) (t := t) y
  have h_diff3 : ContDiff ℝ 3 (fun x' => ouKernelDensity t x' y) :=
    h_smooth.of_le (withTop_enat_nat_le_top 3)
  -- Apply the operator-norm characterization to the pointwise trilinear bound.
  have hC_nonneg : 0 ≤ ouKernelDensity t x y * ‖ouKernelDensity_L_func t x y‖ *
      (‖ouKernelDensity_L_func t x y‖^2 + 3 * C₁) := by
    apply mul_nonneg (mul_nonneg hK_nonneg (norm_nonneg _))
    apply add_nonneg (sq_nonneg _)
    apply mul_nonneg (by norm_num) (le_of_lt hC₁_pos)
  apply ContinuousMultilinearMap.opNorm_le_bound hC_nonneg
  intro m
  have h_pointwise := ouKernelDensity_iteratedFDeriv_three_apply_norm_le ht x y m
  calc ‖iteratedFDeriv ℝ 3 (fun x' => ouKernelDensity t x' y) x m‖
      ≤ ouKernelDensity t x y * ‖ouKernelDensity_L_func t x y‖ *
          (‖ouKernelDensity_L_func t x y‖^2 + 3 * C₁) * ∏ i : Fin 3, ‖m i‖ := h_pointwise
    _ = (ouKernelDensity t x y * ‖ouKernelDensity_L_func t x y‖ *
          (‖ouKernelDensity_L_func t x y‖^2 + 3 * C₁)) * ∏ i : Fin 3, ‖m i‖ := by ring

end Regularization

end
end Gaussian
