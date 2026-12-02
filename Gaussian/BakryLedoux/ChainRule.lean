import Gaussian.Isoperimetry.Bobkov.FunctionalInequality
import Gaussian.Calculus.Gradient.Basic
import Gaussian.Calculus.Gradient.Bridge
import Gaussian.Calculus.Gradient.Chain
import Gaussian.Isoperimetry.Euclidean.Space
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Chain rule for the Ornstein–Uhlenbeck generator

The second-order chain rule along a coordinate direction (`iteratedFDeriv_two_comp_scalar`) and
the resulting composition formula for the Ornstein–Uhlenbeck generator,
`L(Φ ∘ v) = Φ'(v) · Lv + Φ''(v) · |∇v|²` (`ouGeneratorEuc_comp`).
-/

open Finset
namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-- Chain rule for second derivative in the Laplacian direction:
    `∂²(Φ∘v)/∂xᵢ² = Φ''(v) · (∂v/∂xᵢ)² + Φ'(v) · ∂²v/∂xᵢ²`.

This is the Faà di Bruno formula for order 2 in the direction of a single basis vector.
The proof uses the product rule for the derivative of `y ↦ Φ'(v(y)) · ∇v(y)`. -/
lemma iteratedFDeriv_two_comp_scalar {n : ℕ} (Φ : ℝ → ℝ) (v : (Fin n → ℝ) → ℝ)
    (hΦ : ContDiff ℝ 2 Φ) (hv : ContDiff ℝ 2 v) (x : Fin n → ℝ) (i : Fin n) :
    iteratedFDeriv ℝ 2 (Φ ∘ v) x ![Pi.single i (1:ℝ), Pi.single i (1:ℝ)] =
      iteratedDeriv 2 Φ (v x) * (gradient' v x i)^2 +
        deriv Φ (v x) * iteratedFDeriv ℝ 2 v x ![Pi.single i (1:ℝ), Pi.single i (1:ℝ)] := by
  -- This is the second-order chain rule (Faà di Bruno for order 2):
  -- D²(Φ∘v)(eᵢ, eᵢ) = Φ''(v(x))·(Dv(eᵢ))² + Φ'(v(x))·D²v(eᵢ, eᵢ)

  let e_i : Fin n → ℝ := Pi.single i (1 : ℝ)

  have hv_diff : Differentiable ℝ v := hv.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have hΦ_diff : Differentiable ℝ Φ := hΦ.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  -- `deriv Φ` is differentiable: `fderiv ℝ Φ` is `C¹` and `deriv Φ x = fderiv ℝ Φ x 1`.
  have hΦ'_diff : Differentiable ℝ (deriv Φ) := by
    have h_fderiv_cont : ContDiff ℝ 1 (fderiv ℝ Φ) := hΦ.fderiv_right (m := 1) le_rfl
    have h_fderiv_diff : Differentiable ℝ (fderiv ℝ Φ) :=
      h_fderiv_cont.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)
    have h_eq : deriv Φ = fun x => fderiv ℝ Φ x 1 := funext (fun x => fderiv_apply_one_eq_deriv.symm)
    rw [h_eq]
    exact h_fderiv_diff.clm_apply (differentiable_const 1)

  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

  -- First derivative: `D(Φ ∘ v) y = Φ'(v y) • Dv y`.
  have hfderiv_comp : ∀ y, fderiv ℝ (Φ ∘ v) y = deriv Φ (v y) • fderiv ℝ v y := by
    intro y
    have h := fderiv_comp y (hΦ_diff.differentiableAt) (hv_diff.differentiableAt)
    ext w
    rw [h, ContinuousLinearMap.comp_apply]
    have hfderiv_Φ : fderiv ℝ Φ (v y) = deriv Φ (v y) • ContinuousLinearMap.id ℝ ℝ := by
      ext
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
                 fderiv_apply_one_eq_deriv, mul_one]
    rw [hfderiv_Φ]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]

  -- Second derivative: product rule for `y ↦ Φ'(v y) • Dv y`.

  have h_scalar_diff : Differentiable ℝ (fun y => deriv Φ (v y)) := hΦ'_diff.comp hv_diff

  have h_fderiv_v_diff : Differentiable ℝ (fderiv ℝ v) :=
    (hv.fderiv_right (m := 1) le_rfl).differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)

  have hprod : fderiv ℝ (fun y => deriv Φ (v y) • fderiv ℝ v y) x =
      deriv Φ (v x) • fderiv ℝ (fderiv ℝ v) x +
        (fderiv ℝ (fun y => deriv Φ (v y)) x).smulRight (fderiv ℝ v x) :=
    fderiv_smul (h_scalar_diff.differentiableAt) (h_fderiv_v_diff.differentiableAt)

  have hfderiv_fderiv_eq : fderiv ℝ (fderiv ℝ (Φ ∘ v)) x =
      fderiv ℝ (fun y => deriv Φ (v y) • fderiv ℝ v y) x := by
    congr 1
    exact funext hfderiv_comp

  rw [hfderiv_fderiv_eq, hprod]
  simp only [add_apply, smul_apply,
             ContinuousLinearMap.smulRight_apply, smul_eq_mul]

  -- Chain rule: `D(Φ' ∘ v) x eᵢ = Φ''(v x) · Dv x eᵢ`.
  have h_chain_deriv : fderiv ℝ (fun y => deriv Φ (v y)) x =
      (fderiv ℝ (deriv Φ) (v x)).comp (fderiv ℝ v x) := by
    have := fderiv_comp x (hΦ'_diff.differentiableAt) (hv_diff.differentiableAt)
    change fderiv ℝ (deriv Φ ∘ v) x = (fderiv ℝ (deriv Φ) (v x)).comp (fderiv ℝ v x)
    exact this

  have h_iter2 : iteratedDeriv 2 Φ (v x) = deriv (deriv Φ) (v x) := by
    simp only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_zero]

  have h_fderiv_apply_one_eq_deriv : fderiv ℝ (deriv Φ) (v x) =
      iteratedDeriv 2 Φ (v x) • ContinuousLinearMap.id ℝ ℝ := by
    rw [h_iter2]
    have h1 : fderiv ℝ (deriv Φ) (v x) 1 = deriv (deriv Φ) (v x) := fderiv_apply_one_eq_deriv
    apply ContinuousLinearMap.ext
    intro z
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    calc fderiv ℝ (deriv Φ) (v x) z = z • fderiv ℝ (deriv Φ) (v x) 1 := by
            rw [← (fderiv ℝ (deriv Φ) (v x)).map_smul]; simp
      _ = z * deriv (deriv Φ) (v x) := by rw [h1, smul_eq_mul]
      _ = deriv (deriv Φ) (v x) * z := by ring


  have h_scalar_part : (fderiv ℝ (fun y => deriv Φ (v y)) x) e_i =
      iteratedDeriv 2 Φ (v x) * (fderiv ℝ v x) e_i := by
    rw [h_chain_deriv]
    simp only [ContinuousLinearMap.comp_apply, h_fderiv_apply_one_eq_deriv,
               smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]

  have hgrad : (fderiv ℝ v x) e_i = gradient' v x i := by
    rw [← gradient'_eq_fderiv_single v hv x i]

  rw [h_scalar_part, hgrad]
  ring

/-- **Chain rule for the Ornstein–Uhlenbeck generator**: for `Φ : ℝ → ℝ` and
`v : GaussianSpaceEuc n → ℝ`, both `C²`,
`L(Φ ∘ v)(x) = Φ'(v x) · Lv(x) + Φ''(v x) · Γ(v)(x)`, where `L = ouGeneratorEuc` and
`Γ(v) = carreduChampSelfEuc v = |∇v|²` is the carré du champ. -/
lemma ouGeneratorEuc_comp {n : ℕ} (Φ : ℝ → ℝ) (v : GaussianSpaceEuc n → ℝ)
    (hΦ : ContDiff ℝ 2 Φ) (hv : ContDiff ℝ 2 v) (x : GaussianSpaceEuc n) :
    ouGeneratorEuc (Φ ∘ v) x = deriv Φ (v x) * ouGeneratorEuc v x +
      iteratedDeriv 2 Φ (v x) * carreduChampSelfEuc v x := by
  -- Pass to the coordinate model `Fin n → ℝ`.
  let g : (Fin n → ℝ) → ℝ := fun y => v (WithLp.toLp 2 y)
  let xc := x.ofLp

  have hg : ContDiff ℝ 2 g := hv.comp PiLp.contDiff_toLp

  -- On the coordinate model, `ouGeneratorEuc` is `ouGenerator` by definition.
  have hLHS : ouGeneratorEuc (Φ ∘ v) x = ouGenerator (Φ ∘ g) xc := rfl
  have hRHS_Lv : ouGeneratorEuc v x = ouGenerator g xc := rfl
  have hRHS_Gamma : carreduChampSelfEuc v x = ∑ i, (gradient' g xc i)^2 := by
    simp only [carreduChampSelfEuc, carreduChampEuc, eGrad]
    congr 1; ext i; ring

  rw [hLHS, hRHS_Lv, hRHS_Gamma]

  simp only [ouGenerator]


  have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hΦ_diff : Differentiable ℝ Φ := hΦ1.differentiable (by norm_num)

  -- Chain rules for the gradient and the diagonal second derivatives
  have hgrad_chain : ∀ i, gradient' (Φ ∘ g) xc i = deriv Φ (g xc) * gradient' g xc i :=
    fun i => gradient_comp_scalar Φ g hΦ_diff hg1 xc i

  have hiter_chain : ∀ i, iteratedFDeriv ℝ 2 (Φ ∘ g) xc ![Pi.single i (1:ℝ), Pi.single i (1:ℝ)] =
      iteratedDeriv 2 Φ (g xc) * (gradient' g xc i)^2 +
        deriv Φ (g xc) * iteratedFDeriv ℝ 2 g xc ![Pi.single i (1:ℝ), Pi.single i (1:ℝ)] :=
    fun i => iteratedFDeriv_two_comp_scalar Φ g hΦ hg xc i

  calc ∑ i : Fin n, (iteratedFDeriv ℝ 2 (Φ ∘ g) xc ![Pi.single i 1, Pi.single i 1] -
           xc i * gradient' (Φ ∘ g) xc i)
      = ∑ i, (iteratedDeriv 2 Φ (g xc) * (gradient' g xc i)^2 +
              deriv Φ (g xc) * iteratedFDeriv ℝ 2 g xc ![Pi.single i 1, Pi.single i 1] -
              xc i * (deriv Φ (g xc) * gradient' g xc i)) := by
        congr 1; ext i; rw [hiter_chain i, hgrad_chain i]
      _ = ∑ i, (iteratedDeriv 2 Φ (g xc) * (gradient' g xc i)^2 +
              deriv Φ (g xc) * (iteratedFDeriv ℝ 2 g xc ![Pi.single i 1, Pi.single i 1] -
                                xc i * gradient' g xc i)) := by
        congr 1; ext i; ring
      _ = (∑ i, iteratedDeriv 2 Φ (g xc) * (gradient' g xc i)^2) +
          (∑ i, deriv Φ (g xc) * (iteratedFDeriv ℝ 2 g xc ![Pi.single i 1, Pi.single i 1] -
                                  xc i * gradient' g xc i)) := Finset.sum_add_distrib
      _ = iteratedDeriv 2 Φ (g xc) * (∑ i, (gradient' g xc i)^2) +
          deriv Φ (g xc) * (∑ i, (iteratedFDeriv ℝ 2 g xc ![Pi.single i 1, Pi.single i 1] -
                                  xc i * gradient' g xc i)) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = deriv Φ (g xc) * (∑ i, (iteratedFDeriv ℝ 2 g xc ![Pi.single i 1, Pi.single i 1] -
                                  xc i * gradient' g xc i)) +
          iteratedDeriv 2 Φ (g xc) * (∑ i, (gradient' g xc i)^2) := by ring
end Gaussian
