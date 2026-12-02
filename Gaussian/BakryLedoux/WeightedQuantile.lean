import Gaussian.BakryLedoux.ChainRule
import Gaussian.BakryLedoux.Curvature
import Gaussian.BakryLedoux.Arithmetic
import ForMathlib.Analysis.ContDiffIndexCompat

/-!
# The weighted quantile function

For `v = Φ⁻¹(u)`, the weighted quantile `weightedQuantile v = v / √(1 + |∇v|²)` is the function
`g` in the integration-by-parts step `∫ g·Lu dγ = -∫ Γ(g, u) dγ` of the Bakry-Ledoux semigroup
proof of Bobkov's functional inequality. This file computes its gradient
(`eGrad_weightedQuantile`, with the explicit formula `weightedQuantile_eGrad` and the bound
`weightedQuantile_eGrad_bound`), identifies the carré du champ `Γ(weightedQuantile v, u)`
(`carreduChampEuc_weightedQuantile_eq`), and proves smoothness (`weightedQuantile_contDiff`) and
polynomial growth of `weightedQuantile v` and of its derivative (`weightedQuantile_growth`,
`weightedQuantile_grad_growth`).
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-- Every `m : WithTop ℕ∞` (the smoothness index type of `ContDiff`) satisfies `m ≤ ⊤`. -/
lemma withTopNatInf_le_top (m : WithTop ℕ∞) : m ≤ (⊤ : WithTop ℕ∞) := by
  simp

/-! ### The weighted velocity bound

The lemmas below are used for the weighted velocity bound in the Bakry-Ledoux semigroup proof of
Bobkov's functional inequality:
  ∫ (I·I'·Lu + Γ(u,Lu)) / √(I² + |∇u|²) dγ ≤ ∫ Γ(u,Lu) dγ.

That bound is proved by
1. the change of variables `v = Φ⁻¹(u)`, under which `I(u) = φ(v)`;
2. computing the gradient of the weighted function `v/√(1+|∇v|²)` (this file);
3. integration by parts;
4. the curvature bound `Γ₂ ≥ Γ`.
-/

/-- The weighted quantile `v/√(1+|∇v|²)`.

Applied to `v = Φ⁻¹(u)`, it is the function `g` in the integration-by-parts step
`∫ g·Lu dγ = -∫ Γ(g,u) dγ`. -/
noncomputable def weightedQuantile {n : ℕ} (v : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n) : ℝ :=
  let gradV_sq := ∑ i : Fin n, (eGrad v x i)^2
  v x / Real.sqrt (1 + gradV_sq)

/-- The explicit `i`-th partial derivative of `v/√(1+|∇v|²)` given by the quotient rule:
  ∂ᵢ(v/√(1+|∇v|²)) = (∂ᵢv)/√(1+|∇v|²) - v·(∂ᵢ|∇v|²)/(2·(1+|∇v|²)^(3/2)),
where ∂ᵢ|∇v|² = 2·Σⱼ (∂ⱼv)·(∂ᵢ∂ⱼv) = 2·Σⱼ (eGrad v x j)·(eHess v x j i).

The denominator is always positive, so the `else 0` branch is never used.
`eGrad_weightedQuantile` shows that this is the partial derivative when `v` is `C³`. -/
noncomputable def weightedQuantile_eGrad {n : ℕ} (v : GaussianSpaceEuc n → ℝ)
    (x : GaussianSpaceEuc n) (i : Fin n) : ℝ :=
  let gradV_sq := ∑ j : Fin n, (eGrad v x j)^2
  let denom := Real.sqrt (1 + gradV_sq)
  let denom_cubed := (1 + gradV_sq) * denom  -- (1+|∇v|²)^(3/2)
  let grad_of_gradV_sq := 2 * ∑ j : Fin n, eGrad v x j * eHess v x j i
  -- Quotient rule: (f/g)' = f'/g - f·g'/g²
  -- Here f = v, g = √(1+|∇v|²), so g' = (∂ᵢ|∇v|²)/(2√(1+|∇v|²))
  if denom > 0 then
    eGrad v x i / denom - v x * grad_of_gradV_sq / (2 * denom_cubed)
  else 0

/-- Bound on the explicit partial derivative `weightedQuantile_eGrad` of the weighted quantile:
  |∂ᵢ(v/√(1+|∇v|²))| ≤ |∂ᵢv|/√(1+|∇v|²) + |v|·|∇v|·|∂ᵢ∇v|/(1+|∇v|²)^(3/2),
where `|∂ᵢ∇v|` is the Euclidean norm of the `i`-th column of the Hessian. It follows from the
triangle inequality and Cauchy-Schwarz. -/
lemma weightedQuantile_eGrad_bound {n : ℕ} (v : GaussianSpaceEuc n → ℝ)
    (x : GaussianSpaceEuc n) (i : Fin n) :
    |weightedQuantile_eGrad v x i| ≤
      |eGrad v x i| / Real.sqrt (1 + ∑ j, (eGrad v x j)^2) +
      |v x| * Real.sqrt (∑ j, (eGrad v x j)^2) * Real.sqrt (∑ j, (eHess v x j i)^2) /
        ((1 + ∑ j, (eGrad v x j)^2) * Real.sqrt (1 + ∑ j, (eGrad v x j)^2)) := by
  simp only [weightedQuantile_eGrad]
  set gradV_sq := ∑ j : Fin n, (eGrad v x j)^2 with h_gradV_sq
  set denom := Real.sqrt (1 + gradV_sq) with h_denom
  set denom_cubed := (1 + gradV_sq) * denom with h_denom_cubed
  set grad_of_gradV_sq := 2 * ∑ j : Fin n, eGrad v x j * eHess v x j i with h_grad

  have h_one_plus_pos : 1 + gradV_sq > 0 := by positivity

  by_cases hdenom : denom > 0
  · -- case `denom > 0`: triangle inequality and Cauchy–Schwarz
    simp only [hdenom, ↓reduceIte]
    have h_triangle : |eGrad v x i / denom - v x * grad_of_gradV_sq / (2 * denom_cubed)| ≤
        |eGrad v x i / denom| + |v x * grad_of_gradV_sq / (2 * denom_cubed)| := by
      calc |eGrad v x i / denom - v x * grad_of_gradV_sq / (2 * denom_cubed)|
          = |eGrad v x i / denom + (-(v x * grad_of_gradV_sq / (2 * denom_cubed)))| := by ring_nf
        _ ≤ |eGrad v x i / denom| + |-(v x * grad_of_gradV_sq / (2 * denom_cubed))| := abs_add_le _ _
        _ = |eGrad v x i / denom| + |v x * grad_of_gradV_sq / (2 * denom_cubed)| := by rw [abs_neg]
    have h_denom_cubed_pos : 2 * denom_cubed > 0 := by
      simp only [h_denom_cubed]; nlinarith
    calc |eGrad v x i / denom - v x * grad_of_gradV_sq / (2 * denom_cubed)|
        ≤ |eGrad v x i / denom| + |v x * grad_of_gradV_sq / (2 * denom_cubed)| := h_triangle
      _ = |eGrad v x i| / denom + |v x * grad_of_gradV_sq| / (2 * denom_cubed) := by
          rw [abs_div, abs_div, abs_of_pos hdenom, abs_of_pos h_denom_cubed_pos]
      _ = |eGrad v x i| / denom + |v x| * |grad_of_gradV_sq| / (2 * denom_cubed) := by
          rw [abs_mul]
      _ ≤ |eGrad v x i| / denom +
          |v x| * (2 * Real.sqrt gradV_sq * Real.sqrt (∑ j, (eHess v x j i)^2)) /
            (2 * denom_cubed) := by
          -- Cauchy–Schwarz for `grad_of_gradV_sq`
          have hCS : |∑ j : Fin n, eGrad v x j * eHess v x j i| ≤
              Real.sqrt (∑ j, (eGrad v x j)^2) * Real.sqrt (∑ j, (eHess v x j i)^2) := by
            have cs_sum := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
              (fun j => eGrad v x j) (fun j => eHess v x j i)
            rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
            rw [← Real.sqrt_mul (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
            apply Real.sqrt_le_sqrt
            convert cs_sum using 2
          have h_grad_bound : |grad_of_gradV_sq| ≤ 2 * Real.sqrt gradV_sq *
              Real.sqrt (∑ j, (eHess v x j i)^2) := by
            calc |grad_of_gradV_sq|
                = |2 * ∑ j : Fin n, eGrad v x j * eHess v x j i| := rfl
              _ = 2 * |∑ j : Fin n, eGrad v x j * eHess v x j i| := by
                  rw [abs_mul, abs_of_pos (by norm_num : (2 : ℝ) > 0)]
              _ ≤ 2 * (Real.sqrt gradV_sq * Real.sqrt (∑ j, (eHess v x j i)^2)) := by
                  apply mul_le_mul_of_nonneg_left hCS; norm_num
              _ = 2 * Real.sqrt gradV_sq * Real.sqrt (∑ j, (eHess v x j i)^2) := by ring
          gcongr
      _ = |eGrad v x i| / denom +
          |v x| * Real.sqrt gradV_sq * Real.sqrt (∑ j, (eHess v x j i)^2) / denom_cubed := by
          have h2ne : (2 : ℝ) ≠ 0 := by norm_num
          have hdenom_ne : denom_cubed ≠ 0 := ne_of_gt (by simp only [h_denom_cubed]; nlinarith)
          have h2denom_ne : 2 * denom_cubed ≠ 0 := mul_ne_zero h2ne hdenom_ne
          field_simp [h2denom_ne]
      _ = |eGrad v x i| / Real.sqrt (1 + ∑ j, (eGrad v x j)^2) +
          |v x| * Real.sqrt (∑ j, (eGrad v x j)^2) * Real.sqrt (∑ j, (eHess v x j i)^2) /
            ((1 + ∑ j, (eGrad v x j)^2) * Real.sqrt (1 + ∑ j, (eGrad v x j)^2)) := by
          simp only [h_denom, h_denom_cubed, h_gradV_sq]
  · -- case `denom ≤ 0`: the left side is `0`
    simp only [hdenom, ↓reduceIte, abs_zero]
    apply add_nonneg
    · apply div_nonneg (abs_nonneg _)
      exact Real.sqrt_nonneg _
    · apply div_nonneg
      · apply mul_nonneg
        apply mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
        exact Real.sqrt_nonneg _
      · apply mul_nonneg (le_of_lt h_one_plus_pos) (Real.sqrt_nonneg _)

/-- The carré du champ `Γ(v/√(1+|∇v|²), u) = ⟨∇(v/√(1+|∇v|²)), ∇u⟩`, written with the explicit
gradient `weightedQuantile_eGrad`.

For `u = Φ(v)` one has `∇u = φ(v)·∇v`, so this is `φ(v)·⟨∇(v/√(1+|∇v|²)), ∇v⟩`. -/
noncomputable def carreduChamp_weightedQuantile_u {n : ℕ}
    (u v : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n) : ℝ :=
  ∑ i : Fin n, weightedQuantile_eGrad v x i * eGrad u x i

/-- Chain rule for eGrad: `eGrad (Φ ∘ f) x i = Φ'(f x) * eGrad f x i`.

This lifts `gradient_comp_scalar` from coordinate functions to GaussianSpaceEuc. -/
lemma eGrad_comp_scalar {n : ℕ} (Φ : ℝ → ℝ) (f : GaussianSpaceEuc n → ℝ)
    (hΦ : ContDiff ℝ 1 Φ) (hf : ContDiff ℝ 1 f)
    (x : GaussianSpaceEuc n) (i : Fin n) :
    eGrad (Φ ∘ f) x i = deriv Φ (f x) * eGrad f x i := by
  simp only [eGrad]
  have hcomp : (fun y => (Φ ∘ f) (WithLp.toLp 2 y)) =
      Φ ∘ (fun y => f (WithLp.toLp 2 y)) := rfl
  rw [hcomp]
  have h_toLp_smooth : ContDiff ℝ ⊤ (WithLp.toLp (p := 2) (V := Fin n → ℝ)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff
  have hf_coord : ContDiff ℝ 1 (fun y => f (WithLp.toLp 2 y)) :=
    hf.comp (h_toLp_smooth.of_le (m := (1 : WithTop ℕ∞)) (withTopNatInf_le_top (1 : WithTop ℕ∞)))
  have hΦ_diff : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  rw [gradient_comp_scalar Φ (fun y => f (WithLp.toLp 2 y)) hΦ_diff hf_coord x.ofLp i]

/-- Quotient rule for the coordinate gradient.

For differentiable f, g with g x ≠ 0:
  gradient' (f / g) x i = (gradient' f x i * g x - f x * gradient' g x i) / (g x)² -/
lemma gradient_div {n : ℕ} (f g : (Fin n → ℝ) → ℝ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hg_ne : ∀ y, g y ≠ 0) (x : Fin n → ℝ) (i : Fin n) :
    gradient' (fun y => f y / g y) x i =
      (gradient' f x i * g x - f x * gradient' g x i) / (g x)^2 := by
  simp only [gradient']
  simp only [fderiv_apply_one_eq_deriv]
  have h_upd_eq : Function.update x i (x i) = x := Function.update_eq_self i x
  have hupd_diff : DifferentiableAt ℝ (Function.update x i) (x i) :=
    (hasFDerivAt_update x (x i)).differentiableAt
  have hf_upd_diff : DifferentiableAt ℝ (fun t => f (Function.update x i t)) (x i) :=
    (hf (Function.update x i (x i))).comp (x i) hupd_diff
  have hg_upd_diff : DifferentiableAt ℝ (fun t => g (Function.update x i t)) (x i) :=
    (hg (Function.update x i (x i))).comp (x i) hupd_diff
  have hg_ne' : g (Function.update x i (x i)) ≠ 0 := by rw [h_upd_eq]; exact hg_ne x
  have h_comp_eq : (fun y => f y / g y) ∘ (fun t => Function.update x i t) =
      (fun t => f (Function.update x i t)) / (fun t => g (Function.update x i t)) := rfl
  rw [h_comp_eq, deriv_div hf_upd_diff hg_upd_diff hg_ne', h_upd_eq]
  rfl

/-- For `v` of class `C³`, the partial derivatives of `weightedQuantile v` are given by the
explicit formula `weightedQuantile_eGrad` (quotient rule and chain rule). Three derivatives are
needed because `weightedQuantile v` involves `∇v`, which is differentiated once more. -/
lemma eGrad_weightedQuantile {n : ℕ} (v : GaussianSpaceEuc n → ℝ)
    (hv_smooth : ContDiff ℝ 3 v) (x : GaussianSpaceEuc n) (i : Fin n) :
    eGrad (weightedQuantile v) x i = weightedQuantile_eGrad v x i := by
  simp only [eGrad, weightedQuantile, weightedQuantile_eGrad]

  set f := (fun y : Fin n → ℝ => v (WithLp.toLp 2 y)) with hf_def
  set gradV_sq := (fun y : Fin n → ℝ => ∑ j : Fin n, (gradient' f y j)^2) with h_gradV_sq_def
  set denom := (fun y : Fin n → ℝ => Real.sqrt (1 + gradV_sq y)) with h_denom_def
  set quotient := (fun y : Fin n → ℝ => f y / denom y) with h_quot_def


  -- `denom > 0` everywhere, since it is the square root of `1 +` a sum of squares
  have h_denom_pos : ∀ y, 0 < denom y := fun y => by
    simp only [denom]
    apply Real.sqrt_pos_of_pos
    have : 0 ≤ gradV_sq y := Finset.sum_nonneg (fun j _ => sq_nonneg _)
    linarith

  have h_toLp_smooth : ContDiff ℝ ⊤ (WithLp.toLp (p := 2) (V := Fin n → ℝ)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff
  have hf_smooth : ContDiff ℝ 3 f :=
    hv_smooth.comp
      (h_toLp_smooth.of_le (m := (3 : WithTop ℕ∞)) (withTopNatInf_le_top (3 : WithTop ℕ∞)))
  have hf_diff : Differentiable ℝ f := hf_smooth.differentiable (by decide)


  have h_denom_pos_at : 0 < denom (x.ofLp) := h_denom_pos x.ofLp
  have h_rhs_cond : Real.sqrt (1 + ∑ j : Fin n, (gradient' f (x.ofLp) j) ^ 2) > 0 := h_denom_pos_at
  simp only [h_rhs_cond, ↓reduceIte]

  -- Compute the coordinate derivative of `f / denom` by the quotient rule.

  set y := x.ofLp with hy_def

  -- The quotient rule: ∂ᵢ(f/g) = (∂ᵢf · g - f · ∂ᵢg) / g²
  -- Here g = √(1 + gradV_sq), so ∂ᵢg = (∂ᵢ gradV_sq) / (2√(1 + gradV_sq))
  -- And ∂ᵢ gradV_sq = ∂ᵢ (∑ⱼ (∂ⱼf)²) = 2∑ⱼ (∂ⱼf)(∂ᵢⱼf)

  have hf_diff_at : DifferentiableAt ℝ f y := hf_diff y

  have h_grad_f_eq : gradient' f y i = fderiv ℝ f y (Pi.single i 1) :=
    gradient_eq_fderiv i hf_diff_at

  have hgradV_sq_smooth : ContDiff ℝ 2 gradV_sq := by
    apply ContDiff.sum
    intro j _
    have hf_c3' : ContDiff ℝ 3 f := hf_smooth
    have hgrad_c2 : ContDiff ℝ 2 (fun y => gradient' f y j) := by
      have hf_fderiv_c2 : ContDiff ℝ 2 (fderiv ℝ f) :=
        hf_c3'.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
      have h_eq : (fun y => gradient' f y j) = (fun y => fderiv ℝ f y (Pi.single j 1)) := by
        ext y; exact gradient_eq_fderiv j (hf_diff y)
      rw [h_eq]
      exact hf_fderiv_c2.clm_apply contDiff_const
    exact hgrad_c2.pow 2
  have hdenom_diff : Differentiable ℝ denom := by
    apply Differentiable.sqrt
    · exact (hgradV_sq_smooth.differentiable (by decide)).const_add 1
    · intro y
      have hsum_nn : 0 ≤ gradV_sq y := Finset.sum_nonneg (fun j _ => sq_nonneg _)
      linarith
  simp only [gradient']
  simp only [fderiv_apply_one_eq_deriv]

  have h_upd_eq : Function.update y i (y i) = y := Function.update_eq_self i y
  have hupd_diffAt : DifferentiableAt ℝ (Function.update y i) (y i) :=
    (hasFDerivAt_update y (y i)).differentiableAt
  have hf_upd_diff : DifferentiableAt ℝ (fun t => f (Function.update y i t)) (y i) := by
    have : DifferentiableAt ℝ f (Function.update y i (y i)) := by rw [h_upd_eq]; exact hf_diff_at
    exact this.comp (y i) hupd_diffAt
  have hdenom_upd_diff : DifferentiableAt ℝ (fun t => denom (Function.update y i t)) (y i) := by
    have : DifferentiableAt ℝ denom (Function.update y i (y i)) := by rw [h_upd_eq]; exact hdenom_diff y
    exact this.comp (y i) hupd_diffAt
  have hdenom_ne : denom (Function.update y i (y i)) ≠ 0 := by
    rw [h_upd_eq]; exact (h_denom_pos y).ne'

  have h_comp_eq : quotient ∘ (fun t => Function.update y i t) =
      fun t => quotient (Function.update y i t) := rfl
  rw [h_comp_eq]
  have h_quot_upd : (fun t => quotient (Function.update y i t)) =
      (fun t => f (Function.update y i t)) / (fun t => denom (Function.update y i t)) := rfl
  rw [h_quot_upd, deriv_div hf_upd_diff hdenom_upd_diff hdenom_ne]

  have h_deriv_f_upd : deriv (fun t => f (Function.update y i t)) (y i) = gradient' f y i := by
    simp only [gradient']; rfl
  rw [h_deriv_f_upd]

  rw [h_upd_eq]

  have h_deriv_denom_upd : deriv (fun t => denom (Function.update y i t)) (y i) =
      deriv (fun t => gradV_sq (Function.update y i t)) (y i) / (2 * denom y) := by
    simp only [denom]
    have h_gradV_nn : 0 ≤ gradV_sq y := Finset.sum_nonneg (fun j _ => sq_nonneg _)
    have h_inner_pos : 1 + gradV_sq y > 0 := by linarith
    have h_inner_ne : 1 + gradV_sq y ≠ 0 := h_inner_pos.ne'
    have h_gradV_upd_diff : DifferentiableAt ℝ (fun t => gradV_sq (Function.update y i t)) (y i) := by
      have : DifferentiableAt ℝ gradV_sq (Function.update y i (y i)) := by
        rw [h_upd_eq]; exact hgradV_sq_smooth.differentiable (by decide) y
      exact this.comp (y i) hupd_diffAt
    have h_inner_diff : DifferentiableAt ℝ (fun t => 1 + gradV_sq (Function.update y i t)) (y i) :=
      h_gradV_upd_diff.const_add 1
    have h_sqrt_comp := deriv_sqrt h_inner_diff (by rw [h_upd_eq]; exact h_inner_ne)
    rw [h_sqrt_comp, h_upd_eq]
    rw [deriv_const_add]

  rw [h_deriv_denom_upd]


  have h_deriv_gradV_sq : deriv (fun t => gradV_sq (Function.update y i t)) (y i) =
      2 * ∑ j : Fin n, gradient' f y j * gradient' (fun z => gradient' f z j) y i := by
    simp only [gradV_sq]
    have hgrad_j_diff : ∀ j, Differentiable ℝ (fun z => gradient' f z j) := fun j => by
      have hf_c2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
      have h_eq : (fun z => gradient' f z j) = (fun z => fderiv ℝ f z (Pi.single j 1)) := by
        ext z; exact gradient_eq_fderiv j (hf_diff z)
      rw [h_eq]
      have hf_fderiv_c1 : ContDiff ℝ 1 (fderiv ℝ f) := hf_c2.fderiv_right le_rfl
      exact (hf_fderiv_c1.clm_apply contDiff_const).differentiable one_ne_zero
    have h_term_diff : ∀ j, DifferentiableAt ℝ (fun t => (gradient' f (Function.update y i t) j)^2) (y i) := fun j => by
      have hdiff : DifferentiableAt ℝ (fun t => gradient' f (Function.update y i t) j) (y i) := by
        have : DifferentiableAt ℝ (fun z => gradient' f z j) (Function.update y i (y i)) := by
          rw [h_upd_eq]; exact hgrad_j_diff j y
        exact this.comp (y i) hupd_diffAt
      exact hdiff.pow 2
    rw [deriv_fun_sum (fun j _ => h_term_diff j)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hdiff : DifferentiableAt ℝ (fun t => gradient' f (Function.update y i t) j) (y i) := by
      have : DifferentiableAt ℝ (fun z => gradient' f z j) (Function.update y i (y i)) := by
        rw [h_upd_eq]; exact hgrad_j_diff j y
      exact this.comp (y i) hupd_diffAt
    have h_deriv_sq : deriv (fun t => (gradient' f (Function.update y i t) j)^2) (y i) =
        2 * gradient' f y j * deriv (fun t => gradient' f (Function.update y i t) j) (y i) := by
      have : deriv ((fun t => gradient' f (Function.update y i t) j) ^ 2) (y i) =
          2 * (gradient' f (Function.update y i (y i)) j) ^ (2 - 1) *
          deriv (fun t => gradient' f (Function.update y i t) j) (y i) := deriv_pow hdiff 2
      simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one, h_upd_eq] at this
      change deriv ((fun t => gradient' f (Function.update y i t) j) ^ 2) (y i) =
        2 * gradient' f y j * deriv (fun t => gradient' f (Function.update y i t) j) (y i)
      exact this
    rw [h_deriv_sq]
    have h_grad_grad : deriv (fun t => gradient' f (Function.update y i t) j) (y i) =
        gradient' (fun z => gradient' f z j) y i := by
      simp only [gradient']; rfl
    rw [h_grad_grad]
    ring

  rw [h_deriv_gradV_sq]


  have h_denom_sq : (denom y)^2 = 1 + gradV_sq y := by
    simp only [denom]
    rw [Real.sq_sqrt]
    have : 0 ≤ gradV_sq y := Finset.sum_nonneg (fun j _ => sq_nonneg _)
    linarith

  have h_grad_deriv : ∀ j, gradient' f y j = deriv (f ∘ fun t => Function.update y j t) (y j) := by
    intro j; simp only [gradient']; rfl

  have h_eHess_eq : ∀ j, eHess v x j i = gradient' (fun z => gradient' f z j) y i := by
    intro j
    simp only [eHess]
    rfl

  have h_f_y_eq : f y = v x := by simp only [f, y, WithLp.toLp_ofLp]

  have h_gradV_sq_deriv : gradV_sq y = ∑ j : Fin n, (deriv (f ∘ fun t => Function.update y j t) (y j))^2 := by
    simp only [gradV_sq, h_grad_deriv]

  have h_sqrt_denom : √(1 + ∑ j : Fin n, (deriv (f ∘ fun t => Function.update y j t) (y j))^2) = denom y := by
    simp only [denom, ← h_gradV_sq_deriv]

  have hdenom_ne_y : denom y ≠ 0 := (h_denom_pos y).ne'
  simp only [fun j => h_eHess_eq j]
  field_simp [hdenom_ne_y]
  simp only [h_grad_deriv]
  rw [h_sqrt_denom, h_f_y_eq]
  have h_denom_sq' : denom y ^ 2 = 1 + ∑ j : Fin n, (deriv (f ∘ fun t => Function.update y j t) (y j))^2 := by
    rw [← h_gradV_sq_deriv]; exact h_denom_sq
  have h_denom_cubed : denom y ^ 3 = (1 + ∑ j : Fin n, (deriv (f ∘ fun t => Function.update y j t) (y j))^2) * denom y := by
    rw [pow_succ, h_denom_sq']
  rw [h_denom_cubed, h_denom_sq']
  ring

/-- For `v` of class `C³`, `carreduChampEuc (weightedQuantile v) u` equals the explicit
`carreduChamp_weightedQuantile_u u v`. -/
lemma carreduChampEuc_weightedQuantile_eq {n : ℕ} (u v : GaussianSpaceEuc n → ℝ)
    (hv_smooth : ContDiff ℝ 3 v) (x : GaussianSpaceEuc n) :
    carreduChampEuc (weightedQuantile v) u x = carreduChamp_weightedQuantile_u u v x := by
  simp only [carreduChampEuc, carreduChamp_weightedQuantile_u]
  congr 1
  ext i
  rw [eGrad_weightedQuantile v hv_smooth x i]

/-- If `v` is `C^(k+2)`, then `weightedQuantile v = v / √(1 + |∇v|²)` is `C^k`.

Only `∇v` enters the formula, so `weightedQuantile v` is in fact `C^(k+1)`; the lemma states the
weaker conclusion `C^k`. -/
lemma weightedQuantile_contDiff {n : ℕ} {k : ℕ} (v : GaussianSpaceEuc n → ℝ)
    (hv_smooth : ContDiff ℝ (k + 2) v) : ContDiff ℝ k (weightedQuantile v) := by

  -- The coordinate model: f = v ∘ toLp
  let f : (Fin n → ℝ) → ℝ := fun y => v (WithLp.toLp 2 y)

  have hf_smooth : ContDiff ℝ (k + 2) f := by
    have h_toLp : ContDiff ℝ ⊤ (WithLp.toLp (p := 2) (V := Fin n → ℝ)) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff
    exact hv_smooth.comp (h_toLp.of_le (m := (k + 2 : WithTop ℕ∞)) (withTopNatInf_le_top _))

  -- `gradV_sq = Σᵢ (gradient' f y i)²` is `C^k` on coordinate space
  let gradV_sq : (Fin n → ℝ) → ℝ := fun y => ∑ i : Fin n, (gradient' f y i)^2

  have h_gradV_sq_smooth : ContDiff ℝ k gradV_sq := by
    -- Each `gradient' f · i` is `C^(k+1)`, so its square is `C^(k+1)`, hence `C^k`
    apply ContDiff.sum
    intro i _
    have h_ne_zero : (k + 2 : WithTop ℕ∞) ≠ 0 := by
      change ((k + 2 : ℕ∞) : WithTop ℕ∞) ≠ ((0 : ℕ∞) : WithTop ℕ∞)
      intro h
      have hk : (k + 2 : ℕ∞) = 0 := (WithTop.coe_eq_coe).1 h
      have hk' : (k + 2 : ℕ) = 0 := (WithTop.coe_eq_coe).1 hk
      have hpos : 0 < k + 2 := by
        simp only [lt_add_iff_pos_left, add_pos_iff, Nat.ofNat_pos, or_true]
      exact (Nat.ne_of_gt hpos) hk'
    have hf_diff : Differentiable ℝ f := hf_smooth.differentiable h_ne_zero
    have hfderiv_ck1 : ContDiff ℝ (k + 1) (fderiv ℝ f) := by
      have h : (k + 1 : WithTop ℕ∞) + 1 ≤ k + 2 := by
        simp only [add_assoc]
        ring_nf
        rfl
      exact hf_smooth.fderiv_right h
    have h_grad_i_ck1 : ContDiff ℝ (k + 1) (fun y => fderiv ℝ f y (Pi.single i 1)) :=
      hfderiv_ck1.clm_apply contDiff_const
    have h_grad_eq : ∀ y, gradient' f y i = fderiv ℝ f y (Pi.single i 1) :=
      fun y => gradient_eq_fderiv i (hf_diff y)
    have h_grad_i_ck1' : ContDiff ℝ (k + 1) (fun y => gradient' f y i) := by
      convert h_grad_i_ck1 using 1
      ext y; exact h_grad_eq y
    have h_sq_ck1 : ContDiff ℝ (k + 1) (fun y => (gradient' f y i)^2) := h_grad_i_ck1'.pow 2
    exact h_sq_ck1.of_le (by simp : (k : WithTop ℕ∞) ≤ k + 1)

  -- denom = √(1 + gradV_sq) is C^k (since 1 + gradV_sq > 0)
  let denom : (Fin n → ℝ) → ℝ := fun y => Real.sqrt (1 + gradV_sq y)

  have h_denom_pos : ∀ y, 0 < 1 + gradV_sq y := fun y => by
    have : 0 ≤ gradV_sq y := Finset.sum_nonneg (fun j _ => sq_nonneg _)
    linarith

  have h_denom_smooth : ContDiff ℝ k denom := by
    have h1_plus : ContDiff ℝ k (fun y => 1 + gradV_sq y) :=
      contDiff_const.add h_gradV_sq_smooth
    exact h1_plus.sqrt (fun y => ne_of_gt (h_denom_pos y))

  let quotient : (Fin n → ℝ) → ℝ := fun y => f y / denom y

  have h_quotient_smooth : ContDiff ℝ k quotient := by
    have hf_k : ContDiff ℝ k f := hf_smooth.of_le (by norm_num : (k : WithTop ℕ∞) ≤ k + 2)
    exact hf_k.div h_denom_smooth (fun y => ne_of_gt (Real.sqrt_pos_of_pos (h_denom_pos y)))

  -- `weightedQuantile v = quotient ∘ ofLp`, and `ofLp` is smooth.
  have h_ofLp : ContDiff ℝ ⊤ (fun x : GaussianSpaceEuc n => x.ofLp) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).contDiff

  have h_eq : weightedQuantile v = quotient ∘ (fun x : GaussianSpaceEuc n => x.ofLp) := by
    ext x
    simp only [weightedQuantile, Function.comp_apply, quotient, denom, gradV_sq, f]

  rw [h_eq]
  exact h_quotient_smooth.comp (h_ofLp.of_le (m := (k : WithTop ℕ∞)) (withTopNatInf_le_top _))

/-- `‖weightedQuantile v x‖ ≤ ‖v x‖`, because the denominator `√(1 + |∇v|²)` is at least 1. -/
lemma weightedQuantile_norm_bound {n : ℕ} (v : GaussianSpaceEuc n → ℝ)
    (x : GaussianSpaceEuc n) : ‖weightedQuantile v x‖ ≤ ‖v x‖ := by
  unfold weightedQuantile
  set gradV_sq := ∑ i : Fin n, (eGrad v x i)^2 with h_gradV_sq
  have h_pos : 0 ≤ gradV_sq := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have h_one_plus_pos : 0 ≤ 1 + gradV_sq := by linarith
  have h_denom_ge_one : 1 ≤ Real.sqrt (1 + gradV_sq) := by
    rw [Real.one_le_sqrt]
    linarith
  have h_sqrt_pos : 0 < Real.sqrt (1 + gradV_sq) := by
    apply Real.sqrt_pos_of_pos; linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
  apply div_le_self (abs_nonneg _)
  exact h_denom_ge_one

/-- Polynomial growth of `v` passes to `weightedQuantile v`, with the same constants. -/
lemma weightedQuantile_growth {n : ℕ} (v : GaussianSpaceEuc n → ℝ)
    (hv_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖v x‖ ≤ C * (1 + ‖x‖^m)) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖weightedQuantile v x‖ ≤ C * (1 + ‖x‖^m) := by
  obtain ⟨C, m, hC, hm, hbound⟩ := hv_growth
  refine ⟨C, m, hC, hm, fun x => ?_⟩
  calc ‖weightedQuantile v x‖ ≤ ‖v x‖ := weightedQuantile_norm_bound v x
    _ ≤ C * (1 + ‖x‖^m) := hbound x

/-- The Euclidean norm of the coordinate gradient is at most the operator norm of `fderiv`:
for `f` differentiable at `x`,
  √(∑ᵢ (∂ᵢf(x))²) ≤ ‖fderiv ℝ f x‖.

The proof evaluates `fderiv ℝ f x` on the unit vector in the gradient direction. -/
lemma sqrt_sum_eGrad_sq_le_fderiv_norm {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (x : GaussianSpaceEuc n) (hf : DifferentiableAt ℝ f x) :
    Real.sqrt (∑ i : Fin n, (eGrad f x i)^2) ≤ ‖fderiv ℝ f x‖ := by
  set grad_norm_sq := ∑ i : Fin n, (eGrad f x i)^2 with h_grad_norm_sq
  by_cases hzero : grad_norm_sq = 0
  · simp only [hzero, Real.sqrt_zero]; exact norm_nonneg _
  · have h_grad_pos : 0 < grad_norm_sq := lt_of_le_of_ne
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Ne.symm hzero)
    have h_sqrt_pos : 0 < Real.sqrt grad_norm_sq := Real.sqrt_pos.mpr h_grad_pos
    -- unit vector in the gradient direction
    set w_coords : Fin n → ℝ := fun i => eGrad f x i / Real.sqrt grad_norm_sq
    have h_w_norm_sq : ∑ i : Fin n, (w_coords i)^2 = 1 := by
      simp only [w_coords, div_pow]
      rw [← Finset.sum_div, Real.sq_sqrt (le_of_lt h_grad_pos)]
      exact div_self (ne_of_gt h_grad_pos)
    set w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 w_coords
    have h_w_norm : ‖w‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      have h_sum_eq : ∑ i : Fin n, ‖w.ofLp i‖^2 = 1 := by
        have h_ofLp : ∀ i, w.ofLp i = w_coords i := fun i => by simp only [w]
        calc ∑ i : Fin n, ‖w.ofLp i‖^2
            = ∑ i : Fin n, (w_coords i)^2 := by
              apply Finset.sum_congr rfl
              intro i _; rw [h_ofLp, Real.norm_eq_abs, sq_abs]
          _ = 1 := h_w_norm_sq
      rw [h_sum_eq, Real.sqrt_one]
    have h_ofLp : ∀ i, w.ofLp i = w_coords i := fun i => by simp only [w]
    have h_fderiv_w : fderiv ℝ f x w = Real.sqrt grad_norm_sq := by
      have h_fderiv_sum := fderiv_eq_sum_eGrad f x hf w
      rw [h_fderiv_sum]
      calc ∑ i : Fin n, eGrad f x i * w.ofLp i
          = ∑ i : Fin n, eGrad f x i * (eGrad f x i / Real.sqrt grad_norm_sq) := by
            apply Finset.sum_congr rfl
            intro i _; rw [h_ofLp]
        _ = (∑ i : Fin n, (eGrad f x i)^2) / Real.sqrt grad_norm_sq := by
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro i _; ring
        _ = Real.sqrt grad_norm_sq := by
            rw [div_eq_iff (ne_of_gt h_sqrt_pos)]
            rw [← sq, Real.sq_sqrt (le_of_lt h_grad_pos)]
    calc Real.sqrt grad_norm_sq
        = fderiv ℝ f x w := h_fderiv_w.symm
      _ = |fderiv ℝ f x w| := by rw [h_fderiv_w, abs_of_pos h_sqrt_pos]
      _ = ‖fderiv ℝ f x w‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ f x‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ f x‖ := by rw [h_w_norm, mul_one]

/-- Bound on the derivative of the weighted quantile: for `v` of class `C³`,
  `‖fderiv ℝ (weightedQuantile v) x‖ ≤ ‖fderiv ℝ v x‖ + n·‖v x‖·‖iteratedFDeriv ℝ 2 v x‖`.

Each partial derivative is bounded with `weightedQuantile_eGrad_bound` and
`√(1+|∇v|²) ≥ 1`; the factor `n` comes from bounding the Frobenius norm of the Hessian by
`n` times the norm of `iteratedFDeriv ℝ 2 v x`. -/
lemma weightedQuantile_fderiv_bound {n : ℕ} (v : GaussianSpaceEuc n → ℝ)
    (hv_smooth : ContDiff ℝ 3 v) (x : GaussianSpaceEuc n) :
    ‖fderiv ℝ (weightedQuantile v) x‖ ≤
      ‖fderiv ℝ v x‖ + n * ‖v x‖ * ‖iteratedFDeriv ℝ 2 v x‖ := by
  -- The denominator √(1 + |∇v|²) ≥ 1
  have h_denom_ge_one : ∀ y, (1 : ℝ) ≤ Real.sqrt (1 + ∑ i : Fin n, (eGrad v y i)^2) := by
    intro y
    have hsum_nn : 0 ≤ ∑ i : Fin n, (eGrad v y i)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h1 : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    rw [h1]
    apply Real.sqrt_le_sqrt
    linarith
  have hwQ_contDiff : ContDiff ℝ 1 (weightedQuantile v) := weightedQuantile_contDiff v hv_smooth
  have hwQ_diff : Differentiable ℝ (weightedQuantile v) := hwQ_contDiff.differentiable one_ne_zero
  have hv_diff : Differentiable ℝ v := by
    have h1le3 : (1 : WithTop ℕ∞) ≤ (3 : WithTop ℕ∞) := by
      change @LE.le (WithTop ℕ∞) WithTop.instLE (1 : WithTop ℕ∞) (3 : WithTop ℕ∞)
      rw [WithTop.le_def]
      refine Or.inr ?_
      refine ⟨(1 : ℕ∞), (3 : ℕ∞), (by decide), rfl, rfl⟩
    exact (hv_smooth.of_le h1le3).differentiable one_ne_zero
  set gradV_sq := ∑ i : Fin n, (eGrad v x i)^2 with h_gradV_sq
  set denom := Real.sqrt (1 + gradV_sq) with h_denom
  have hgradV_sq_nn : 0 ≤ gradV_sq := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h_denom_pos : 0 < denom := Real.sqrt_pos.mpr (by linarith)
  have h_denom_ge_one' : 1 ≤ denom := h_denom_ge_one x
  have h_gradV_le_denom : Real.sqrt gradV_sq ≤ denom := by
    apply Real.sqrt_le_sqrt
    have hgV_nn : 0 ≤ gradV_sq := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    linarith
  -- `‖Df(x)‖ ≤ √(∑ᵢ (∂ᵢf)²)` for scalar `f` on Euclidean space
  have h_fderiv_wQ_bound : ‖fderiv ℝ (weightedQuantile v) x‖ ≤
      Real.sqrt (∑ i : Fin n, (eGrad (weightedQuantile v) x i)^2) := by
    rw [ContinuousLinearMap.opNorm_le_iff (Real.sqrt_nonneg _)]
    intro w
    have h_fderiv_sum : fderiv ℝ (weightedQuantile v) x w =
        ∑ i : Fin n, eGrad (weightedQuantile v) x i * w.ofLp i :=
      fderiv_eq_sum_eGrad (weightedQuantile v) x (hwQ_diff.differentiableAt) w
    rw [h_fderiv_sum]
    have hCS := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun i => eGrad (weightedQuantile v) x i) (fun i => w.ofLp i)
    calc |∑ i : Fin n, eGrad (weightedQuantile v) x i * w.ofLp i|
        ≤ Real.sqrt (∑ i : Fin n, (eGrad (weightedQuantile v) x i)^2) *
          Real.sqrt (∑ i : Fin n, (w.ofLp i)^2) := by
          have hCS' : ∑ i : Fin n, eGrad (weightedQuantile v) x i * w.ofLp i ≤
              Real.sqrt (∑ i : Fin n, (eGrad (weightedQuantile v) x i)^2) *
              Real.sqrt (∑ i : Fin n, (w.ofLp i)^2) := hCS
          have hCS_neg : ∑ i : Fin n, (-eGrad (weightedQuantile v) x i) * w.ofLp i ≤
              Real.sqrt (∑ i : Fin n, (-eGrad (weightedQuantile v) x i)^2) *
              Real.sqrt (∑ i : Fin n, (w.ofLp i)^2) :=
            Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
          simp only [neg_mul, Finset.sum_neg_distrib, neg_sq] at hCS_neg
          exact abs_le.mpr ⟨by linarith, hCS'⟩
      _ ≤ Real.sqrt (∑ i : Fin n, (eGrad (weightedQuantile v) x i)^2) * ‖w‖ := by
          gcongr
          rw [EuclideanSpace.norm_eq]
          apply Real.sqrt_le_sqrt
          apply Finset.sum_le_sum
          intro i _
          rw [Real.norm_eq_abs, sq_abs]
  -- |∂ᵢ(v/denom)| ≤ |∂ᵢv|/denom + |v|·|∂ᵢ(denom)|/denom²
  -- where |∂ᵢ(denom)| = |∑ⱼ (∂ⱼv)(∂ᵢ∂ⱼv)|/denom ≤ |∇v|·|col_i(Hess)|/denom by CS
  -- So |∂ᵢ(v/denom)| ≤ |∂ᵢv|/denom + |v|·|∇v|·|col_i(Hess)|/denom³
  --                 ≤ |∂ᵢv| + |v|·|col_i(Hess)| (since |∇v|/denom ≤ 1, denom ≥ 1)
  have h_eGrad_wQ_bound : ∀ i : Fin n, |eGrad (weightedQuantile v) x i| ≤
      |eGrad v x i| + |v x| * Real.sqrt (∑ j, (eHess v x j i)^2) := by
    intro i
    -- `weightedQuantile_eGrad_bound`, simplified with `denom ≥ 1` and `|∇v|/denom ≤ 1`
    have hbound := weightedQuantile_eGrad_bound v x i
    have hwQ_eGrad_eq : eGrad (weightedQuantile v) x i = weightedQuantile_eGrad v x i :=
      eGrad_weightedQuantile v hv_smooth x i
    rw [hwQ_eGrad_eq]
    calc |weightedQuantile_eGrad v x i|
        ≤ |eGrad v x i| / Real.sqrt (1 + ∑ j, (eGrad v x j)^2) +
          |v x| * Real.sqrt (∑ j, (eGrad v x j)^2) * Real.sqrt (∑ j, (eHess v x j i)^2) /
            ((1 + ∑ j, (eGrad v x j)^2) * Real.sqrt (1 + ∑ j, (eGrad v x j)^2)) := hbound
      _ ≤ |eGrad v x i| + |v x| * Real.sqrt (∑ j, (eHess v x j i)^2) := by
          have h1 : |eGrad v x i| / Real.sqrt (1 + ∑ j, (eGrad v x j)^2) ≤ |eGrad v x i| :=
            div_le_self (abs_nonneg _) h_denom_ge_one'
          -- Second term: simplify using √(gradV_sq) / ((1+gradV_sq) * denom) ≤ 1/denom² ≤ 1
          have h2_factor : Real.sqrt (∑ j, (eGrad v x j)^2) /
              ((1 + ∑ j, (eGrad v x j)^2) * Real.sqrt (1 + ∑ j, (eGrad v x j)^2)) ≤ 1 := by
            have hone_plus := h_denom_ge_one x
            have hgV_nn : 0 ≤ ∑ j, (eGrad v x j)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
            -- `√a / ((1 + a)√(1 + a)) ≤ 1` since `√a ≤ √(1 + a)` and `1 + a ≥ 1`
            have h_denom_pos : 0 < (1 + ∑ j, (eGrad v x j)^2) * Real.sqrt (1 + ∑ j, (eGrad v x j)^2) := by
              positivity
            have h_num_le_denom : Real.sqrt (∑ j, (eGrad v x j)^2) ≤
                (1 + ∑ j, (eGrad v x j)^2) * Real.sqrt (1 + ∑ j, (eGrad v x j)^2) := by
              have hgradV_le : Real.sqrt (∑ j, (eGrad v x j)^2) ≤ Real.sqrt (1 + ∑ j, (eGrad v x j)^2) :=
                Real.sqrt_le_sqrt (by linarith)
              calc Real.sqrt (∑ j, (eGrad v x j)^2)
                  ≤ Real.sqrt (1 + ∑ j, (eGrad v x j)^2) := hgradV_le
                _ = 1 * Real.sqrt (1 + ∑ j, (eGrad v x j)^2) := (one_mul _).symm
                _ ≤ (1 + ∑ j, (eGrad v x j)^2) * Real.sqrt (1 + ∑ j, (eGrad v x j)^2) := by
                    gcongr; linarith
            rw [div_le_one h_denom_pos]
            exact h_num_le_denom
          have h2 : |v x| * Real.sqrt (∑ j, (eGrad v x j)^2) * Real.sqrt (∑ j, (eHess v x j i)^2) /
              ((1 + ∑ j, (eGrad v x j)^2) * Real.sqrt (1 + ∑ j, (eGrad v x j)^2)) ≤
              |v x| * Real.sqrt (∑ j, (eHess v x j i)^2) := by
            have habs_nn : 0 ≤ |v x| := abs_nonneg _
            have hsqrt_nn : 0 ≤ Real.sqrt (∑ j, (eHess v x j i)^2) := Real.sqrt_nonneg _
            calc |v x| * Real.sqrt (∑ j, (eGrad v x j)^2) * Real.sqrt (∑ j, (eHess v x j i)^2) /
                ((1 + ∑ j, (eGrad v x j)^2) * Real.sqrt (1 + ∑ j, (eGrad v x j)^2))
                = |v x| * Real.sqrt (∑ j, (eHess v x j i)^2) *
                    (Real.sqrt (∑ j, (eGrad v x j)^2) /
                      ((1 + ∑ j, (eGrad v x j)^2) * Real.sqrt (1 + ∑ j, (eGrad v x j)^2))) := by ring
              _ ≤ |v x| * Real.sqrt (∑ j, (eHess v x j i)^2) * 1 := by
                  apply mul_le_mul_of_nonneg_left h2_factor (mul_nonneg habs_nn hsqrt_nn)
              _ = |v x| * Real.sqrt (∑ j, (eHess v x j i)^2) := by ring
          linarith
  -- Minkowski: `√(∑ᵢ (aᵢ + bᵢ)²) ≤ √(∑ᵢ aᵢ²) + √(∑ᵢ bᵢ²)`
  have h_sqrt_sum_bound : Real.sqrt (∑ i : Fin n, (eGrad (weightedQuantile v) x i)^2) ≤
      Real.sqrt (∑ i : Fin n, (eGrad v x i)^2) +
      |v x| * Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (eHess v x j i)^2) := by
    have h_sq_bound : ∑ i : Fin n, (eGrad (weightedQuantile v) x i)^2 ≤
        ∑ i : Fin n, (|eGrad v x i| + |v x| * Real.sqrt (∑ j, (eHess v x j i)^2))^2 := by
      apply Finset.sum_le_sum
      intro i _
      have hbound := h_eGrad_wQ_bound i
      have h1 : (eGrad (weightedQuantile v) x i)^2 = |eGrad (weightedQuantile v) x i|^2 := (sq_abs _).symm
      have h2 : |eGrad (weightedQuantile v) x i| ≤
          |eGrad v x i| + |v x| * Real.sqrt (∑ j, (eHess v x j i)^2) := hbound
      rw [h1]
      apply sq_le_sq'
      · have hnn : 0 ≤ |eGrad v x i| + |v x| * Real.sqrt (∑ j, (eHess v x j i)^2) := by
          apply add_nonneg (abs_nonneg _)
          apply mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
        exact Gaussian.Arithmetic.neg_le_of_nonneg hnn (abs_nonneg _)
      · exact h2
    calc Real.sqrt (∑ i : Fin n, (eGrad (weightedQuantile v) x i)^2)
        ≤ Real.sqrt (∑ i : Fin n, (|eGrad v x i| + |v x| * Real.sqrt (∑ j, (eHess v x j i)^2))^2) :=
          Real.sqrt_le_sqrt h_sq_bound
      _ ≤ Real.sqrt (∑ i : Fin n, (eGrad v x i)^2) +
          Real.sqrt (∑ i : Fin n, (|v x| * Real.sqrt (∑ j, (eHess v x j i)^2))^2) := by
          let a : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => |eGrad v x i|)
          let b : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => |v x| * Real.sqrt (∑ j, (eHess v x j i)^2))
          have ha_nn : ∀ i, 0 ≤ |eGrad v x i| := fun i => abs_nonneg _
          have hb_nn : ∀ i, 0 ≤ |v x| * Real.sqrt (∑ j, (eHess v x j i)^2) := fun i =>
            mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
          have hMink : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
          have ha_norm : ‖a‖ = Real.sqrt (∑ i : Fin n, (|eGrad v x i|)^2) := by
            rw [EuclideanSpace.norm_eq]
            congr 1
            apply Finset.sum_congr rfl
            intro i _
            simp only [a, Real.norm_eq_abs, sq_abs]
          have hb_norm : ‖b‖ = Real.sqrt (∑ i : Fin n, (|v x| * Real.sqrt (∑ j, (eHess v x j i)^2))^2) := by
            rw [EuclideanSpace.norm_eq]
            congr 1
            apply Finset.sum_congr rfl
            intro i _
            simp only [b, Real.norm_eq_abs, abs_of_nonneg (hb_nn i)]
          have hab_norm : ‖a + b‖ = Real.sqrt (∑ i : Fin n,
              (|eGrad v x i| + |v x| * Real.sqrt (∑ j, (eHess v x j i)^2))^2) := by
            rw [EuclideanSpace.norm_eq]
            congr 1
            apply Finset.sum_congr rfl
            intro i _
            simp only [Real.norm_eq_abs]
            rw [sq_abs]
            congr 1
          rw [ha_norm, hb_norm, hab_norm] at hMink
          convert hMink using 2
          congr 1
          apply Finset.sum_congr rfl
          intro i _; rw [sq_abs]
      _ = Real.sqrt (∑ i : Fin n, (eGrad v x i)^2) +
          |v x| * Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (eHess v x j i)^2) := by
          congr 1
          have h_factor_out : ∑ i : Fin n, (|v x| * Real.sqrt (∑ j, (eHess v x j i)^2))^2 =
              (v x)^2 * ∑ i : Fin n, ∑ j : Fin n, (eHess v x j i)^2 := by
            simp only [mul_pow, sq_abs]
            rw [← Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro i _
            rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
          rw [h_factor_out, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have h_fderiv_v_eq : Real.sqrt (∑ i : Fin n, (eGrad v x i)^2) ≤ ‖fderiv ℝ v x‖ :=
    sqrt_sum_eGrad_sq_le_fderiv_norm v x hv_diff.differentiableAt
  -- Each `|∂ⱼ∂ᵢv| ≤ ‖D²v‖`, so the Frobenius norm is at most `n ‖D²v‖`.
  have h_hess_frob : Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (eHess v x j i)^2) ≤
      n * ‖iteratedFDeriv ℝ 2 v x‖ := by
    have hv2 : ContDiff ℝ 2 v := by
      have h2le3 : (2 : WithTop ℕ∞) ≤ (3 : WithTop ℕ∞) := by
        change @LE.le (WithTop ℕ∞) WithTop.instLE (2 : WithTop ℕ∞) (3 : WithTop ℕ∞)
        rw [WithTop.le_def]
        refine Or.inr ?_
        refine ⟨(2 : ℕ∞), (3 : ℕ∞), (by decide), rfl, rfl⟩
      exact hv_smooth.of_le h2le3
    have h_each_bound : ∀ i j : Fin n, (eHess v x j i)^2 ≤ ‖iteratedFDeriv ℝ 2 v x‖^2 := fun i j => by
      have hle : |eHess v x j i| ≤ ‖iteratedFDeriv ℝ 2 v x‖ := eHess_le_iteratedFDeriv_norm v hv2 x j i
      have h_sq : (eHess v x j i)^2 = |eHess v x j i|^2 := (sq_abs _).symm
      rw [h_sq]
      exact sq_le_sq' (by linarith [abs_nonneg (eHess v x j i)]) hle
    have h_sum_bound : ∑ i : Fin n, ∑ j : Fin n, (eHess v x j i)^2 ≤ n^2 * ‖iteratedFDeriv ℝ 2 v x‖^2 := by
      calc ∑ i : Fin n, ∑ j : Fin n, (eHess v x j i)^2
          ≤ ∑ i : Fin n, ∑ j : Fin n, ‖iteratedFDeriv ℝ 2 v x‖^2 := by
            apply Finset.sum_le_sum; intro i _
            apply Finset.sum_le_sum; intro j _
            exact h_each_bound i j
        _ = n * (n * ‖iteratedFDeriv ℝ 2 v x‖^2) := by simp [Finset.sum_const]
        _ = n^2 * ‖iteratedFDeriv ℝ 2 v x‖^2 := by ring
    calc Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (eHess v x j i)^2)
        ≤ Real.sqrt (n^2 * ‖iteratedFDeriv ℝ 2 v x‖^2) := Real.sqrt_le_sqrt h_sum_bound
      _ = n * ‖iteratedFDeriv ℝ 2 v x‖ := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _),
              Real.sqrt_sq (norm_nonneg _)]
  calc ‖fderiv ℝ (weightedQuantile v) x‖
      ≤ Real.sqrt (∑ i : Fin n, (eGrad (weightedQuantile v) x i)^2) := h_fderiv_wQ_bound
    _ ≤ Real.sqrt (∑ i : Fin n, (eGrad v x i)^2) +
        |v x| * Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (eHess v x j i)^2) := h_sqrt_sum_bound
    _ ≤ ‖fderiv ℝ v x‖ + |v x| * (n * ‖iteratedFDeriv ℝ 2 v x‖) := by
        gcongr
    _ = ‖fderiv ℝ v x‖ + n * |v x| * ‖iteratedFDeriv ℝ 2 v x‖ := by ring
    _ = ‖fderiv ℝ v x‖ + n * ‖v x‖ * ‖iteratedFDeriv ℝ 2 v x‖ := by
        rw [Real.norm_eq_abs]

/-- For non-negative `t` and `0 ≤ m₁ ≤ m₂`, we have `1 + t^m₁ ≤ 2 * (1 + t^m₂)`.
Used for combining polynomial growth bounds with different exponents. -/
lemma one_add_rpow_le_two_mul {t m₁ m₂ : ℝ} (ht : 0 ≤ t) (hm₁ : 0 ≤ m₁) (hm₁₂ : m₁ ≤ m₂) :
    1 + t^m₁ ≤ 2 * (1 + t^m₂) := by
  rcases le_or_gt t 1 with ht1 | ht1
  · -- case `t ≤ 1`: `t^m₁ ≤ 1`, so `1 + t^m₁ ≤ 2 ≤ 2(1 + t^m₂)`
    have h1 : t^m₁ ≤ 1 := Real.rpow_le_one ht ht1 hm₁
    have h2 : 0 ≤ t^m₂ := Real.rpow_nonneg ht _
    linarith
  · -- case `t > 1`: `t^m₁ ≤ t^m₂`, so `1 + t^m₁ ≤ 1 + t^m₂ ≤ 2(1 + t^m₂)`
    have h1 : t^m₁ ≤ t^m₂ := Real.rpow_le_rpow_of_exponent_le (le_of_lt ht1) hm₁₂
    have h2 : 0 ≤ 1 + t^m₂ := by positivity
    linarith

/-- For non-negative `t` and `m₀ ≥ 0`, we have `(1 + t^m₀)² ≤ 4 * (1 + t^(2*m₀))`. -/
lemma one_add_rpow_sq_le_four_mul {t m₀ : ℝ} (ht : 0 ≤ t) (hm₀ : 0 ≤ m₀) :
    (1 + t^m₀)^2 ≤ 4 * (1 + t^(2*m₀)) := by
  -- (1 + t^m₀)² = 1 + 2t^m₀ + t^(2m₀)
  have h_sq_rpow : (t^m₀)^2 = t^(2*m₀) := by
    rw [← Real.rpow_natCast (t^m₀) 2, ← Real.rpow_mul ht, mul_comm]
    norm_cast
  have h1 : (1 + t^m₀)^2 = 1 + 2*t^m₀ + t^(2*m₀) := by
    rw [add_sq, one_pow, mul_one, ← h_sq_rpow]
  rw [h1]
  -- It suffices that `t^m₀ ≤ 1 + t^(2m₀)`, which gives `1 + 2t^m₀ + t^(2m₀) ≤ 4 + 4t^(2m₀)`.
  have ht_pow : t^m₀ ≤ 1 + t^(2*m₀) := by
    rcases le_or_gt t 1 with ht1 | ht1
    · calc t^m₀ ≤ 1 := Real.rpow_le_one ht ht1 hm₀
        _ ≤ 1 + t^(2*m₀) := le_add_of_nonneg_right (Real.rpow_nonneg ht _)
    · calc t^m₀ ≤ t^(2*m₀) := by
            apply Real.rpow_le_rpow_of_exponent_le (le_of_lt ht1)
            linarith
        _ ≤ 1 + t^(2*m₀) := le_add_of_nonneg_left (by linarith)
  have ht2_nn : 0 ≤ t^(2*m₀) := Real.rpow_nonneg ht _
  nlinarith

/-- Polynomial growth of the derivative of the weighted quantile: if `v` is `C³` and `v`,
`fderiv ℝ v` and `iteratedFDeriv ℝ 2 v` grow at most polynomially, then so does
`fderiv ℝ (weightedQuantile v)`, with exponent twice the largest of the three exponents. The
proof combines `weightedQuantile_fderiv_bound` with `one_add_rpow_le_two_mul` and
`one_add_rpow_sq_le_four_mul`. -/
lemma weightedQuantile_grad_growth {n : ℕ} (v : GaussianSpaceEuc n → ℝ)
    (hv_smooth : ContDiff ℝ 3 v)
    (hv_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖v x‖ ≤ C * (1 + ‖x‖^m))
    (hv_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖fderiv ℝ v x‖ ≤ C * (1 + ‖x‖^m))
    (hv_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖iteratedFDeriv ℝ 2 v x‖ ≤ C * (1 + ‖x‖^m)) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖fderiv ℝ (weightedQuantile v) x‖ ≤ C * (1 + ‖x‖^m) := by
  obtain ⟨Cv, mv, hCv, hmv, hv_bound⟩ := hv_growth
  obtain ⟨Cg, mg, hCg, hmg, hgrad_bound⟩ := hv_grad_growth
  obtain ⟨Ch, mh, hCh, hmh, hhess_bound⟩ := hv_hess_growth
  -- Take max of exponents (doubled to account for products) and combine constants
  -- The factor `n` comes from the Frobenius-to-operator-norm bound.
  let m₀ := max mv (max mg mh)
  let m := 2 * m₀  -- Double the exponent to handle (1+t^m₀)² ≤ C(1+t^(2m₀))
  let C := 16 * (Cg + n * Cv * Ch)
  have hC_pos : 0 < max 1 C := by simp only [C]; positivity
  have hm_nn : 0 ≤ m := by simp only [m, m₀]; positivity
  refine ⟨max 1 C, m, hC_pos, hm_nn, fun x => ?_⟩
  have hm₀_nn : 0 ≤ m₀ := by simp only [m₀]; positivity
  have hnorm_nn : 0 ≤ ‖x‖ := norm_nonneg _
  have hmv_le : mv ≤ m₀ := le_max_left _ _
  have hmg_le : mg ≤ m₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hmh_le : mh ≤ m₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hg_bound : 1 + ‖x‖^mg ≤ 2 * (1 + ‖x‖^m₀) := one_add_rpow_le_two_mul hnorm_nn hmg hmg_le
  have hv_bound' : 1 + ‖x‖^mv ≤ 2 * (1 + ‖x‖^m₀) := one_add_rpow_le_two_mul hnorm_nn hmv hmv_le
  have hh_bound : 1 + ‖x‖^mh ≤ 2 * (1 + ‖x‖^m₀) := one_add_rpow_le_two_mul hnorm_nn hmh hmh_le
  have h_sq_bound : (1 + ‖x‖^m₀)^2 ≤ 4 * (1 + ‖x‖^m) := by
    simp only [m]; exact one_add_rpow_sq_le_four_mul hnorm_nn hm₀_nn
  have h_fderiv_bound := weightedQuantile_fderiv_bound v hv_smooth x
  have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have h_one_le : 1 ≤ 1 + ‖x‖^m₀ := by
    have : 0 ≤ ‖x‖^m₀ := Real.rpow_nonneg hnorm_nn _
    linarith
  calc ‖fderiv ℝ (weightedQuantile v) x‖
      ≤ ‖fderiv ℝ v x‖ + n * ‖v x‖ * ‖iteratedFDeriv ℝ 2 v x‖ := h_fderiv_bound
    _ ≤ Cg * (1 + ‖x‖^mg) + n * (Cv * (1 + ‖x‖^mv)) * (Ch * (1 + ‖x‖^mh)) := by
        gcongr
        · exact hgrad_bound x
        · exact hv_bound x
        · exact hhess_bound x
    _ ≤ Cg * (2 * (1 + ‖x‖^m₀)) + n * (Cv * (2 * (1 + ‖x‖^m₀))) * (Ch * (2 * (1 + ‖x‖^m₀))) := by
        gcongr
    _ = 2 * Cg * (1 + ‖x‖^m₀) + 4 * n * Cv * Ch * (1 + ‖x‖^m₀)^2 := by ring
    _ ≤ 2 * Cg * (1 + ‖x‖^m₀)^2 + 4 * n * Cv * Ch * (1 + ‖x‖^m₀)^2 := by
        gcongr
        calc 1 + ‖x‖^m₀ = 1 * (1 + ‖x‖^m₀) := (one_mul _).symm
          _ ≤ (1 + ‖x‖^m₀) * (1 + ‖x‖^m₀) := by gcongr
          _ = (1 + ‖x‖^m₀)^2 := (sq _).symm
    _ = (2 * Cg + 4 * n * Cv * Ch) * (1 + ‖x‖^m₀)^2 := by ring
    _ ≤ (2 * Cg + 4 * n * Cv * Ch) * (4 * (1 + ‖x‖^m)) := by gcongr
    _ = (8 * Cg + 16 * n * Cv * Ch) * (1 + ‖x‖^m) := by ring
    _ ≤ max 1 C * (1 + ‖x‖^m) := by
        have hC_bound : 8 * Cg + 16 * n * Cv * Ch ≤ C := by
          simp only [C]
          nlinarith
        gcongr
        exact le_trans hC_bound (le_max_right _ _)



end Gaussian
