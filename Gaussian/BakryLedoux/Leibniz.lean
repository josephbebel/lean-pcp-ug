import Gaussian.Isoperimetry.Euclidean.Space
import Gaussian.Isoperimetry.Euclidean.OU
import Gaussian.Isoperimetry.Bobkov.FunctionalInequality
import Gaussian.BakryLedoux.Curvature
import Gaussian.BakryLedoux.ChainRule
import Gaussian.Borell.GradientBounds.DifferentialRules
import Gaussian.CDF.ContDiff
import Gaussian.CDF.Derivatives
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n : ℕ}

open Classical

/-!
# Leibniz rule and composition lemmas for the gap identity

Identities used in the proof of the Bakry–Ledoux gap identity (`integral_bakryLedouxGap_eq`),
for the Ornstein–Uhlenbeck generator `L = Δ - x·∇` and the carré du champ `Γ` on
`GaussianSpaceEuc n`:

1. Leibniz rule (`ouGeneratorEuc_mul`): `L(F·G) = F·L(G) + G·L(F) + 2·Γ(F,G)`.
2. Derivatives of `φ²`, with `φ` the standard normal density (`stdNormalPDF_sq`):
   `(φ²)'(z) = -2z·φ(z)²` and `(φ²)''(z) = (4z²-2)·φ(z)²`.
3. Chain rule for `L(φ(v)²)` (`ouGeneratorEuc_stdNormalPDF_sq_comp`).
4. For `u = Φ(v)` with `Φ` the standard normal CDF: `Γ(u) = φ(v)²·Γ(v)`
   (`carreduChampSelfEuc_CDF_comp`) and the Leibniz decomposition of `L(Γ(u))`
   (`ouGeneratorEuc_carreduChamp_u_decomp`).
5. The Hessian chain rule `eHess_comp_scalar`, and `|Hess u|²` and `Γ₂(u)` in terms of `v`
   (`eHessNormSq_CDF_comp`, `carreduChamp2Euc_CDF_comp`).
-/

/-! #### Section 1: Leibniz rule for the Ornstein–Uhlenbeck generator -/

/-- **Leibniz rule for `ouGeneratorEuc`**: for `C²` functions `F`, `G`, the Ornstein–Uhlenbeck
generator `L = Δ - x·∇` satisfies
  `L(F·G) = F·L(G) + G·L(F) + 2·Γ(F,G)`,
where `Γ(F,G) = ⟨∇F, ∇G⟩` is the carré du champ.

Proof: expand `L(FG) = Δ(FG) - x·∇(FG)`, with
- `Δ(FG) = F·ΔG + G·ΔF + 2⟨∇F, ∇G⟩` (product rule for the Laplacian),
- `x·∇(FG) = F·(x·∇G) + G·(x·∇F)` (product rule for the gradient). -/
lemma ouGeneratorEuc_mul {n : ℕ} (F G : GaussianSpaceEuc n → ℝ)
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (x : GaussianSpaceEuc n) :
    ouGeneratorEuc (F * G) x =
      F x * ouGeneratorEuc G x + G x * ouGeneratorEuc F x +
        2 * carreduChampEuc F G x := by
  -- Work in the coordinate model.
  let f : (Fin n → ℝ) → ℝ := fun y => F (WithLp.toLp 2 y)
  let g : (Fin n → ℝ) → ℝ := fun y => G (WithLp.toLp 2 y)
  let xc := x.ofLp

  have hf : ContDiff ℝ 2 f := hF.comp PiLp.contDiff_toLp
  have hg : ContDiff ℝ 2 g := hG.comp PiLp.contDiff_toLp

  have hf_diff : Differentiable ℝ f := hf.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have hg_diff : Differentiable ℝ g := hg.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)

  have hLHS : ouGeneratorEuc (F * G) x = ouGenerator (f * g) xc := rfl
  have hLF : ouGeneratorEuc F x = ouGenerator f xc := rfl
  have hLG : ouGeneratorEuc G x = ouGenerator g xc := rfl
  have hΓ : carreduChampEuc F G x = ∑ i, gradient' f xc i * gradient' g xc i := by
    simp only [carreduChampEuc, eGrad]; rfl

  rw [hLHS, hLF, hLG, hΓ]

  simp only [ouGenerator]

  -- Product rule for gradient: ∇(fg) = f·∇g + g·∇f
  have h_grad_prod : ∀ i, gradient' (f * g) xc i = f xc * gradient' g xc i + g xc * gradient' f xc i := by
    intro i
    have h := gradient_mul f g xc i (hf_diff xc) (hg_diff xc)
    change gradient' (fun x' => f x' * g x') xc i =
      f xc * gradient' g xc i + g xc * gradient' f xc i
    convert h using 1
    all_goals ring

  -- Product rule for Hessian diagonal: ∂²(fg)/∂xᵢ² = f·∂²g/∂xᵢ² + g·∂²f/∂xᵢ² + 2·∂f/∂xᵢ·∂g/∂xᵢ
  have h_hess_prod : ∀ i,
      iteratedFDeriv ℝ 2 (f * g) xc ![Pi.single i 1, Pi.single i 1] =
        f xc * iteratedFDeriv ℝ 2 g xc ![Pi.single i 1, Pi.single i 1] +
        g xc * iteratedFDeriv ℝ 2 f xc ![Pi.single i 1, Pi.single i 1] +
        2 * gradient' f xc i * gradient' g xc i := by
    intro i
    have hfg : ContDiff ℝ 2 (f * g) := hf.mul hg
    -- Second-order Leibniz rule: D²(fg) = f·D²g + g·D²f + Df⊗Dg + Dg⊗Df.
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h_fderiv_prod : fderiv ℝ (f * g) = fun y =>
        f y • fderiv ℝ g y + g y • fderiv ℝ f y := by
      ext y w
      have h := fderiv_mul (hf_diff.differentiableAt) (hg_diff.differentiableAt) (x := y)
      rw [h]
    have h_fderiv_fderiv_g_diff : Differentiable ℝ (fderiv ℝ g) :=
      (hg.fderiv_right le_rfl).differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)
    have h_fderiv_fderiv_f_diff : Differentiable ℝ (fderiv ℝ f) :=
      (hf.fderiv_right le_rfl).differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)
    -- Differentiating once more and evaluating at (eᵢ, eᵢ): f·D²g + 2·Df(eᵢ)·Dg(eᵢ) + g·D²f.
    have h_sum_diff : DifferentiableAt ℝ (fun y => f y • fderiv ℝ g y + g y • fderiv ℝ f y) xc := by
      apply DifferentiableAt.add
      · exact (hf_diff.differentiableAt).smul (h_fderiv_fderiv_g_diff.differentiableAt)
      · exact (hg_diff.differentiableAt).smul (h_fderiv_fderiv_f_diff.differentiableAt)
    have h_fderiv_sum : fderiv ℝ (fun y => f y • fderiv ℝ g y + g y • fderiv ℝ f y) xc =
        fderiv ℝ (fun y => f y • fderiv ℝ g y) xc + fderiv ℝ (fun y => g y • fderiv ℝ f y) xc := by
      have h1 : DifferentiableAt ℝ (fun y => f y • fderiv ℝ g y) xc :=
        hf_diff.differentiableAt.smul h_fderiv_fderiv_g_diff.differentiableAt
      have h2 : DifferentiableAt ℝ (fun y => g y • fderiv ℝ f y) xc :=
        hg_diff.differentiableAt.smul h_fderiv_fderiv_f_diff.differentiableAt
      exact fderiv_add h1 h2
    have h_fderiv_smul_g : fderiv ℝ (fun y => f y • fderiv ℝ g y) xc =
        f xc • fderiv ℝ (fderiv ℝ g) xc + (fderiv ℝ f xc).smulRight (fderiv ℝ g xc) :=
      fderiv_smul (hf_diff.differentiableAt) (h_fderiv_fderiv_g_diff.differentiableAt)
    have h_fderiv_smul_f : fderiv ℝ (fun y => g y • fderiv ℝ f y) xc =
        g xc • fderiv ℝ (fderiv ℝ f) xc + (fderiv ℝ g xc).smulRight (fderiv ℝ f xc) :=
      fderiv_smul (hg_diff.differentiableAt) (h_fderiv_fderiv_f_diff.differentiableAt)
    have h_eq_fderiv : fderiv ℝ (fderiv ℝ (f * g)) xc =
        fderiv ℝ (fun y => f y • fderiv ℝ g y + g y • fderiv ℝ f y) xc := by
      congr 1
    rw [h_eq_fderiv, h_fderiv_sum, h_fderiv_smul_g, h_fderiv_smul_f]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    have h_grad_f : fderiv ℝ f xc (Pi.single i 1) = gradient' f xc i :=
      (gradient_eq_fderiv i (hf_diff xc)).symm
    have h_grad_g : fderiv ℝ g xc (Pi.single i 1) = gradient' g xc i :=
      (gradient_eq_fderiv i (hg_diff xc)).symm
    rw [h_grad_f, h_grad_g]
    ring

  calc ∑ i : Fin n, (iteratedFDeriv ℝ 2 (f * g) xc ![Pi.single i 1, Pi.single i 1] -
         xc i * gradient' (f * g) xc i)
      = ∑ i, (f xc * iteratedFDeriv ℝ 2 g xc ![Pi.single i 1, Pi.single i 1] +
              g xc * iteratedFDeriv ℝ 2 f xc ![Pi.single i 1, Pi.single i 1] +
              2 * gradient' f xc i * gradient' g xc i -
              xc i * (f xc * gradient' g xc i + g xc * gradient' f xc i)) := by
        congr 1; ext i; rw [h_hess_prod i, h_grad_prod i]
    _ = ∑ i, (f xc * (iteratedFDeriv ℝ 2 g xc ![Pi.single i 1, Pi.single i 1] - xc i * gradient' g xc i) +
              g xc * (iteratedFDeriv ℝ 2 f xc ![Pi.single i 1, Pi.single i 1] - xc i * gradient' f xc i) +
              2 * gradient' f xc i * gradient' g xc i) := by
        congr 1; ext i; ring
    _ = f xc * ∑ i, (iteratedFDeriv ℝ 2 g xc ![Pi.single i 1, Pi.single i 1] - xc i * gradient' g xc i) +
        g xc * ∑ i, (iteratedFDeriv ℝ 2 f xc ![Pi.single i 1, Pi.single i 1] - xc i * gradient' f xc i) +
        2 * ∑ i, gradient' f xc i * gradient' g xc i := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        conv_lhs => arg 2; ext i; rw [show 2 * gradient' f xc i * gradient' g xc i =
            2 * (gradient' f xc i * gradient' g xc i) by ring]
        rw [← Finset.mul_sum]
    _ = f xc * ouGenerator g xc + g xc * ouGenerator f xc +
        2 * ∑ i, gradient' f xc i * gradient' g xc i := by
        simp only [ouGenerator]

/-! #### Section 2: Derivatives of the squared standard normal density -/

/-- The standard normal PDF is smooth.

Since `stdNormalPDF(x) = (2π)^{-1/2} * exp(-x²/2)` is a composition of
smooth functions (constant, exp, and polynomial), it is infinitely differentiable. -/
lemma contDiff_stdNormalPDF : ContDiff ℝ ⊤ stdNormalPDF := by
  unfold stdNormalPDF
  apply ContDiff.mul
  · exact contDiff_const
  · apply contDiff_exp.comp
    apply ContDiff.div_const
    exact (contDiff_id.pow 2).neg

/-- The function `z ↦ φ(z)²`, where `φ` is the standard normal density; it equals
`(1/(2π)) exp(-z²)`. -/
noncomputable def stdNormalPDF_sq (z : ℝ) : ℝ := (stdNormalPDF z)^2

/-- `stdNormalPDF_sq` is smooth. -/
lemma contDiff_stdNormalPDF_sq : ContDiff ℝ ⊤ stdNormalPDF_sq := by
  unfold stdNormalPDF_sq
  exact ContDiff.pow contDiff_stdNormalPDF 2

/-- First derivative of `φ²`: `(φ²)'(z) = -2z·φ(z)²`.

By the chain rule and `φ'(z) = -z·φ(z)`: `(φ²)' = 2·φ·φ' = -2z·φ²`. -/
lemma deriv_stdNormalPDF_sq (z : ℝ) :
    deriv stdNormalPDF_sq z = -2 * z * (stdNormalPDF z)^2 := by
  unfold stdNormalPDF_sq
  -- chain rule: `(φ²)' = 2φφ'`
  have hphi_diff : Differentiable ℝ stdNormalPDF :=
    contDiff_stdNormalPDF.differentiable (by decide : (⊤ : WithTop ℕ∞) ≠ 0)
  have h_deriv : HasDerivAt (fun x => (stdNormalPDF x)^2)
      (2 * (stdNormalPDF z)^1 * deriv stdNormalPDF z) z := by
    exact HasDerivAt.pow (hphi_diff.differentiableAt.hasDerivAt) 2
  simp only [pow_one] at h_deriv
  rw [h_deriv.deriv]
  -- `φ'(z) = -zφ(z)`
  have h_phi_deriv : deriv stdNormalPDF z = -z * stdNormalPDF z := by
    have h := stdNormalPDF_hasDerivAt z
    exact h.deriv
  rw [h_phi_deriv]
  ring

/-- `HasDerivAt` form of `deriv_stdNormalPDF_sq`. -/
lemma stdNormalPDF_sq_hasDerivAt (z : ℝ) :
    HasDerivAt stdNormalPDF_sq (-2 * z * (stdNormalPDF z)^2) z := by
  have h : deriv stdNormalPDF_sq z = -2 * z * (stdNormalPDF z)^2 := deriv_stdNormalPDF_sq z
  have h_diff : DifferentiableAt ℝ stdNormalPDF_sq z :=
    contDiff_stdNormalPDF_sq.differentiable (by decide : (⊤ : WithTop ℕ∞) ≠ 0) z
  rw [← h]
  exact h_diff.hasDerivAt

/-- Second derivative of `φ²`: `(φ²)''(z) = (4z²-2)·φ(z)²`.

Differentiating `(φ²)' = -2z·φ²`: `(φ²)'' = -2·φ² + (-2z)·(-2z·φ²) = (4z²-2)·φ²`. -/
lemma iteratedDeriv_two_stdNormalPDF_sq (z : ℝ) :
    iteratedDeriv 2 stdNormalPDF_sq z = (4 * z^2 - 2) * (stdNormalPDF z)^2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h_prod : ∀ w, deriv stdNormalPDF_sq w = (-2 * w) * (stdNormalPDF w)^2 := by
    intro w; rw [deriv_stdNormalPDF_sq]
  -- deriv (z ↦ -2z·φ²) = -2·φ² + (-2z)·(-2z·φ²) = (4z²-2)·φ²
  have h_deriv_eq : deriv stdNormalPDF_sq = fun w => -2 * w * (stdNormalPDF w)^2 := by
    ext w; exact deriv_stdNormalPDF_sq w

  let f1 : ℝ → ℝ := fun w => -2 * w
  let f2 : ℝ → ℝ := fun w => (stdNormalPDF w)^2
  have hf1_diff : Differentiable ℝ f1 := by
    simp only [f1]
    exact (differentiable_const _).mul differentiable_id
  have hf2_diff : Differentiable ℝ f2 := by
    simp only [f2]
    exact contDiff_stdNormalPDF_sq.differentiable (by decide : (⊤ : WithTop ℕ∞) ≠ 0)
  have hf1_deriv : deriv f1 z = -2 := by
    simp only [f1]
    have h : HasDerivAt (fun w => -2 * w) (-2) z := by
      have h1 : HasDerivAt (fun w => w) 1 z := hasDerivAt_id z
      have h2 : HasDerivAt (fun w => (-2 : ℝ) * w) ((-2) * 1) z := h1.const_mul (-2)
      simp only [mul_one] at h2; exact h2
    exact h.deriv
  have hf2_deriv : deriv f2 z = -2 * z * (stdNormalPDF z)^2 := by
    simp only [f2]
    exact deriv_stdNormalPDF_sq z

  have h_prod_deriv : deriv (fun w => f1 w * f2 w) z = deriv f1 z * f2 z + f1 z * deriv f2 z := by
    have h := deriv_mul (x := z) (hf1_diff.differentiableAt) (hf2_diff.differentiableAt)
    change deriv (f1 * f2) z = deriv f1 z * f2 z + f1 z * deriv f2 z
    exact h

  have h_deriv_deriv : deriv (deriv stdNormalPDF_sq) z = deriv (fun w => -2 * w * (stdNormalPDF w)^2) z := by
    congr 1

  rw [h_deriv_deriv]
  have h_eq_f1f2 : (fun w => -2 * w * (stdNormalPDF w)^2) = fun w => f1 w * f2 w := by
    ext w; simp only [f1, f2]
  rw [h_eq_f1f2, h_prod_deriv, hf1_deriv, hf2_deriv]
  simp only [f1, f2]
  ring

/-! #### Section 3: Chain rule for `L(φ(v)²)` -/

/-- Chain rule for `L(φ(v)²)`, for `v` of class `C²`: by `ouGeneratorEuc_comp` applied to `φ²`,
  `L(φ(v)²) = (φ²)'(v)·Lv + (φ²)''(v)·|∇v|² = -2v·φ(v)²·Lv + (4v²-2)·φ(v)²·|∇v|²`. -/
lemma ouGeneratorEuc_stdNormalPDF_sq_comp {n : ℕ} (v : GaussianSpaceEuc n → ℝ)
    (hv : ContDiff ℝ 2 v) (x : GaussianSpaceEuc n) :
    ouGeneratorEuc (fun y => (stdNormalPDF (v y))^2) x =
      -2 * v x * (stdNormalPDF (v x))^2 * ouGeneratorEuc v x +
      (4 * (v x)^2 - 2) * (stdNormalPDF (v x))^2 * carreduChampSelfEuc v x := by
  have h_eq : (fun y => (stdNormalPDF (v y))^2) = stdNormalPDF_sq ∘ v := rfl
  rw [h_eq]
  have hΦ : ContDiff ℝ 2 stdNormalPDF_sq :=
    contDiff_stdNormalPDF_sq.of_le (m := (2 : WithTop ℕ∞))
      (by
        change
          @LE.le (WithTop ℕ∞) WithTop.instLE (2 : WithTop ℕ∞) (⊤ : WithTop ℕ∞)
        rw [WithTop.le_def]
        exact Or.inl rfl)
  rw [ouGeneratorEuc_comp stdNormalPDF_sq v hΦ hv x]
  have h_deriv1 : deriv stdNormalPDF_sq (v x) = -2 * v x * (stdNormalPDF (v x))^2 :=
    deriv_stdNormalPDF_sq (v x)
  have h_deriv2 : iteratedDeriv 2 stdNormalPDF_sq (v x) = (4 * (v x)^2 - 2) * (stdNormalPDF (v x))^2 :=
    iteratedDeriv_two_stdNormalPDF_sq (v x)
  rw [h_deriv1, h_deriv2]

/-! #### Section 4: `Γ(u) = φ(v)² · Γ(v)` for `u = Φ(v)` -/

/-- When `u = Φ(v)` where `Φ = stdNormalCDF`, we have `Γ(u) = φ(v)² · Γ(v)`.

This follows from the chain rule: `∇u = Φ'(v)·∇v = φ(v)·∇v`, so
  `Γ(u) = |∇u|² = φ(v)² · |∇v|² = φ(v)² · Γ(v)`. -/
lemma carreduChampSelfEuc_CDF_comp {n : ℕ} (v : GaussianSpaceEuc n → ℝ)
    (hv : ContDiff ℝ 1 v) (x : GaussianSpaceEuc n) :
    carreduChampSelfEuc (stdNormalCDF ∘ v) x =
      (stdNormalPDF (v x))^2 * carreduChampSelfEuc v x := by
  simp only [carreduChampSelfEuc, carreduChampEuc]
  -- chain rule: `∇(Φ ∘ v) = Φ'(v) ∇v = φ(v) ∇v`
  have hΦ1 : ContDiff ℝ 1 stdNormalCDF := contDiff_stdNormalCDF 1
  have hΦ_diff : Differentiable ℝ stdNormalCDF := hΦ1.differentiable (by norm_num)
  have h_grad_chain : ∀ i, eGrad (stdNormalCDF ∘ v) x i = stdNormalPDF (v x) * eGrad v x i := by
    intro i
    simp only [eGrad]
    let g : (Fin n → ℝ) → ℝ := fun y => v (WithLp.toLp 2 y)
    have hg1 : ContDiff ℝ 1 g := hv.comp PiLp.contDiff_toLp
    have h := gradient_comp_scalar stdNormalCDF g hΦ_diff hg1 x.ofLp i
    change gradient' (stdNormalCDF ∘ g) x.ofLp i =
      stdNormalPDF (v x) * gradient' g x.ofLp i
    rw [h, stdNormalCDF_deriv']
  calc ∑ i : Fin n, eGrad (stdNormalCDF ∘ v) x i * eGrad (stdNormalCDF ∘ v) x i
      = ∑ i, (stdNormalPDF (v x) * eGrad v x i) * (stdNormalPDF (v x) * eGrad v x i) := by
        congr 1; ext i; rw [h_grad_chain i]
    _ = ∑ i, (stdNormalPDF (v x))^2 * (eGrad v x i)^2 := by
        congr 1; ext i; ring
    _ = (stdNormalPDF (v x))^2 * ∑ i, (eGrad v x i)^2 := by
        rw [Finset.mul_sum]
    _ = (stdNormalPDF (v x))^2 * carreduChampSelfEuc v x := by
        simp only [carreduChampSelfEuc, carreduChampEuc]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring

/-- The Leibniz rule applied to `L(Γ(u))` when `u = Φ(v)` (`Φ` the standard normal CDF, `v` of
class `C³`), so that `Γ(u) = φ(v)² · Γ(v)`:
  `L(Γ(u)) = φ(v)² · L(Γ(v)) + Γ(v) · L(φ(v)²) + 2 · Γ(φ(v)², Γ(v))`.

This decomposition expresses the gap in terms of `v`. -/
lemma ouGeneratorEuc_carreduChamp_u_decomp {n : ℕ} (u v : GaussianSpaceEuc n → ℝ)
    (_hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 3 v)
    (hu_comp : ∀ x, u x = stdNormalCDF (v x))
    (x : GaussianSpaceEuc n) :
    ouGeneratorEuc (carreduChampSelfEuc u) x =
      (stdNormalPDF (v x))^2 * ouGeneratorEuc (carreduChampSelfEuc v) x +
      carreduChampSelfEuc v x * ouGeneratorEuc (fun y => (stdNormalPDF (v y))^2) x +
      2 * carreduChampEuc (fun y => (stdNormalPDF (v y))^2) (carreduChampSelfEuc v) x := by
  -- `Γ(u) = φ(v)² Γ(v)`
  have h_Γu_eq : carreduChampSelfEuc u = fun y => (stdNormalPDF (v y))^2 * carreduChampSelfEuc v y := by
    ext y
    have h_comp : u = stdNormalCDF ∘ v := funext hu_comp
    rw [h_comp]
    exact carreduChampSelfEuc_CDF_comp v (hv.of_le (by norm_num)) y

  rw [h_Γu_eq]
  -- Leibniz rule: `L(FG) = F LG + G LF + 2Γ(F, G)`
  let F : GaussianSpaceEuc n → ℝ := fun y => (stdNormalPDF (v y))^2
  let G : GaussianSpaceEuc n → ℝ := carreduChampSelfEuc v
  have hF : ContDiff ℝ 2 F := by
    simp only [F]
    have hv2 : ContDiff ℝ 2 v := hv.of_le (by norm_num)
    have h1 : ContDiff ℝ 2 (fun y => stdNormalPDF (v y)) :=
      (contDiff_stdNormalPDF.of_le (m := (2 : WithTop ℕ∞))
          (by
            change
              @LE.le (WithTop ℕ∞) WithTop.instLE (2 : WithTop ℕ∞) (⊤ : WithTop ℕ∞)
            rw [WithTop.le_def]
            exact Or.inl rfl)).comp hv2
    exact h1.pow 2
  have hG : ContDiff ℝ 2 G := by
    simp only [G]
    unfold carreduChampSelfEuc carreduChampEuc
    refine ContDiff.sum (fun i _ => ?_)
    have hv3 : ContDiff ℝ (2 + 1) v := by norm_cast
    have hgrad_v : ContDiff ℝ 2 (fun y => eGrad v y i) := eGrad_contDiff v hv3 i
    exact hgrad_v.mul hgrad_v
  have h_leibniz := ouGeneratorEuc_mul F G hF hG x
  convert h_leibniz using 2

/-! #### Section 5: Second-order quantities for `u = Φ(v)` -/

/-- **Hessian chain rule for scalar composition**: for `Φ : ℝ → ℝ` and `v` of class `C²`,
  `Hess(Φ∘v)(i,j) = Φ''(v)·∂ᵢv·∂ⱼv + Φ'(v)·Hess v(i,j)`.

The proof writes `∂ᵢ(Φ∘v) = Φ'(v)·∂ᵢv` and differentiates this product in direction `j`, using
`∂ⱼ(Φ'(v)) = Φ''(v)·∂ⱼv`. -/
lemma eHess_comp_scalar {n : ℕ} (Φ : ℝ → ℝ) (v : GaussianSpaceEuc n → ℝ)
    (hΦ : ContDiff ℝ 2 Φ) (hv : ContDiff ℝ 2 v)
    (x : GaussianSpaceEuc n) (i j : Fin n) :
    eHess (Φ ∘ v) x i j =
      iteratedDeriv 2 Φ (v x) * eGrad v x i * eGrad v x j +
        deriv Φ (v x) * eHess v x i j := by
  -- Work in the coordinate model.
  let g : (Fin n → ℝ) → ℝ := fun y => v (WithLp.toLp 2 y)
  let xc := x.ofLp

  have hg : ContDiff ℝ 2 g := hv.comp PiLp.contDiff_toLp
  have hg_diff : Differentiable ℝ g := hg.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have hΦ_diff : Differentiable ℝ Φ := hΦ.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)

  simp only [eHess, eGrad]

  -- ∂ⱼ∂ᵢ(Φ∘g) = ∂ⱼ(Φ'(g) · ∂ᵢg) = Φ''(g)·∂ⱼg·∂ᵢg + Φ'(g)·∂ⱼ∂ᵢg

  have hΦ'_diff : Differentiable ℝ (deriv Φ) := by
    have h_fderiv_cont : ContDiff ℝ 1 (fderiv ℝ Φ) := hΦ.fderiv_right (m := 1) le_rfl
    have h_fderiv_diff : Differentiable ℝ (fderiv ℝ Φ) :=
      h_fderiv_cont.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)
    have h_eq : deriv Φ = fun z => fderiv ℝ Φ z 1 := funext (fun z => fderiv_apply_one_eq_deriv.symm)
    rw [h_eq]
    exact h_fderiv_diff.clm_apply (differentiable_const 1)

  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by norm_num)
  have hΦ_diff : Differentiable ℝ Φ := hΦ1.differentiable (by norm_num)
  have h_grad_g_smooth : ∀ k, ContDiff ℝ 1 (fun y => gradient' g y k) := by
    intro k
    have h_fderiv_g : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right le_rfl
    have h_eq : (fun y => gradient' g y k) = fun y => fderiv ℝ g y (Pi.single k 1) := by
      ext y; exact (gradient_eq_fderiv k (hg_diff y))
    rw [h_eq]
    exact h_fderiv_g.clm_apply contDiff_const


  have h_comp_eq : (fun y => (Φ ∘ v) (WithLp.toLp 2 y)) = Φ ∘ g := rfl

  -- ∂ᵢ(Φ ∘ g) = Φ'(g) · ∂ᵢg (`gradient_comp_scalar`)
  have h_grad_comp : ∀ y, gradient' (Φ ∘ g) y i = deriv Φ (g y) * gradient' g y i :=
    fun y => gradient_comp_scalar Φ g hΦ_diff hg1 y i

  let scalar_part : (Fin n → ℝ) → ℝ := fun y => deriv Φ (g y)
  let grad_part : (Fin n → ℝ) → ℝ := fun y => gradient' g y i

  have h_scalar_diff : Differentiable ℝ scalar_part := hΦ'_diff.comp hg_diff
  have h_grad_diff : Differentiable ℝ grad_part :=
    (h_grad_g_smooth i).differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)

  have h_eq_prod : (fun y => gradient' (Φ ∘ g) y i) = scalar_part * grad_part := by
    ext y
    simp only [scalar_part, grad_part, Pi.mul_apply]
    exact h_grad_comp y


  -- ∂ⱼ(Φ'(g)) = Φ''(g) · ∂ⱼg
  have h_fderiv_scalar : fderiv ℝ scalar_part xc (Pi.single j 1) =
      iteratedDeriv 2 Φ (g xc) * gradient' g xc j := by
    simp only [scalar_part]
    have h_scalar_eq : (fun y => deriv Φ (g y)) = deriv Φ ∘ g := rfl
    rw [h_scalar_eq]
    have h_chain := fderiv_comp xc (hΦ'_diff.differentiableAt) (hg_diff.differentiableAt)
    rw [h_chain, ContinuousLinearMap.comp_apply]
    have h_iter2 : iteratedDeriv 2 Φ (g xc) = deriv (deriv Φ) (g xc) := by
      simp only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_zero]
    have h_fderiv_deriv : fderiv ℝ (deriv Φ) (g xc) =
        iteratedDeriv 2 Φ (g xc) • ContinuousLinearMap.id ℝ ℝ := by
      rw [h_iter2]
      apply ContinuousLinearMap.ext
      intro z
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      have h1 : fderiv ℝ (deriv Φ) (g xc) z = z * fderiv ℝ (deriv Φ) (g xc) 1 := by
        have := (fderiv ℝ (deriv Φ) (g xc)).map_smul z (1 : ℝ)
        simp only [smul_eq_mul, mul_one] at this
        exact this
      rw [h1, fderiv_apply_one_eq_deriv]
      ring
    rw [h_fderiv_deriv]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    have h_grad_eq : fderiv ℝ g xc (Pi.single j 1) = gradient' g xc j :=
      (gradient_eq_fderiv j (hg_diff xc)).symm
    rw [h_grad_eq]

  have h_fderiv_grad : fderiv ℝ grad_part xc (Pi.single j 1) =
      fderiv ℝ (fun t => gradient' g (Function.update xc j t) i) (xc j) 1 := by
    simp only [grad_part]
    have h_eq : (fun y => gradient' g y i) = fun y => fderiv ℝ g y (Pi.single i 1) := by
      ext y
      exact (gradient_eq_fderiv i (hg_diff y))
    -- A directional derivative along `eⱼ` is the derivative along the coordinate line through `xc`.
    have h_fderiv_dir : ∀ F : (Fin n → ℝ) → ℝ, Differentiable ℝ F →
        fderiv ℝ F xc (Pi.single j 1) = fderiv ℝ (fun t => F (Function.update xc j t)) (xc j) 1 := by
      intro F hF
      have h_diff_path : DifferentiableAt ℝ (fun t => Function.update xc j t) (xc j) :=
        (hasFDerivAt_update xc (xc j)).differentiableAt
      have h_chain := fderiv_comp (xc j) (hF.differentiableAt) h_diff_path
      have h_update_eq' : Function.update xc j (xc j) = xc := Function.update_eq_self j xc
      simp only [h_update_eq'] at h_chain
      have h_eq : (F ∘ fun t => Function.update xc j t) = fun t => F (Function.update xc j t) := rfl
      rw [h_eq] at h_chain
      rw [h_chain, ContinuousLinearMap.comp_apply]
      congr 1
      have h_eta : (fun t => Function.update xc j t) = Function.update xc j := rfl
      rw [h_eta, fderiv_update]
      ext k
      simp only [ContinuousLinearMap.pi_apply, Pi.single_apply]
      split_ifs with hkj
      · simp
      · simp
    rw [h_eq]
    have h_fderiv_clm : Differentiable ℝ (fun y => fderiv ℝ g y (Pi.single i 1)) := by
      have h_fderiv_g : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right le_rfl
      exact (h_fderiv_g.clm_apply contDiff_const).differentiable (by norm_num)
    rw [h_fderiv_dir _ h_fderiv_clm]
    have h_funext : (fun t => fderiv ℝ g (Function.update xc j t) (Pi.single i 1)) =
        (fun t => gradient' g (Function.update xc j t) i) := by
      ext t
      exact (gradient_eq_fderiv i (hg_diff (Function.update xc j t))).symm
    rw [h_funext]


  have h_update_eq : Function.update xc j (xc j) = xc := Function.update_eq_self j xc


  have h_upd_diff : DifferentiableAt ℝ (fun t => Function.update xc j t) (xc j) :=
    (hasFDerivAt_update xc (xc j)).differentiableAt

  have h_scalar_upd_diff : DifferentiableAt ℝ (scalar_part ∘ (fun t => Function.update xc j t)) (xc j) :=
    h_scalar_diff.differentiableAt.comp _ h_upd_diff

  have h_grad_upd_diff : DifferentiableAt ℝ (grad_part ∘ (fun t => Function.update xc j t)) (xc j) :=
    h_grad_diff.differentiableAt.comp _ h_upd_diff

  have h_prod_deriv : fderiv ℝ (fun t => scalar_part (Function.update xc j t) *
      grad_part (Function.update xc j t)) (xc j) 1 =
      scalar_part xc * fderiv ℝ (fun t => grad_part (Function.update xc j t)) (xc j) 1 +
      grad_part xc * fderiv ℝ (fun t => scalar_part (Function.update xc j t)) (xc j) 1 := by
    have h := deriv_mul h_scalar_upd_diff h_grad_upd_diff
    simp only [Function.comp_apply, h_update_eq] at h
    simp only [← fderiv_apply_one_eq_deriv] at h
    calc fderiv ℝ (fun t => scalar_part (Function.update xc j t) *
        grad_part (Function.update xc j t)) (xc j) 1
        = fderiv ℝ ((scalar_part ∘ fun t => Function.update xc j t) *
            (grad_part ∘ fun t => Function.update xc j t)) (xc j) 1 := rfl
      _ = fderiv ℝ (scalar_part ∘ fun t => Function.update xc j t) (xc j) 1 * grad_part xc +
          scalar_part xc * fderiv ℝ (grad_part ∘ fun t => Function.update xc j t) (xc j) 1 := h
      _ = fderiv ℝ (fun t => scalar_part (Function.update xc j t)) (xc j) 1 * grad_part xc +
          scalar_part xc * fderiv ℝ (fun t => grad_part (Function.update xc j t)) (xc j) 1 := rfl
      _ = scalar_part xc * fderiv ℝ (fun t => grad_part (Function.update xc j t)) (xc j) 1 +
          grad_part xc * fderiv ℝ (fun t => scalar_part (Function.update xc j t)) (xc j) 1 := by ring

  have h_lhs_eq : eHess (Φ ∘ v) x i j =
      fderiv ℝ (fun t => gradient' (Φ ∘ g) (Function.update xc j t) i) (xc j) 1 := rfl

  have h_rhs1 : fderiv ℝ (fun t => scalar_part (Function.update xc j t)) (xc j) 1 =
      iteratedDeriv 2 Φ (g xc) * gradient' g xc j := by
    have h_chain := fderiv_comp (xc j) (h_scalar_diff.differentiableAt) h_upd_diff
    simp only [h_update_eq] at h_chain
    calc fderiv ℝ (fun t => scalar_part (Function.update xc j t)) (xc j) 1
        = fderiv ℝ (scalar_part ∘ fun t => Function.update xc j t) (xc j) 1 := rfl
      _ = (fderiv ℝ scalar_part xc).comp (fderiv ℝ (fun t => Function.update xc j t) (xc j)) 1 := by
          rw [h_chain]
      _ = fderiv ℝ scalar_part xc (fderiv ℝ (fun t => Function.update xc j t) (xc j) 1) := rfl
      _ = fderiv ℝ scalar_part xc (Pi.single j 1) := by
          congr 1
          have h_eta : (fun t => Function.update xc j t) = Function.update xc j := rfl
          rw [h_eta, fderiv_update]
          ext k
          simp only [ContinuousLinearMap.pi_apply, Pi.single_apply]
          split_ifs with hkj <;> simp
      _ = iteratedDeriv 2 Φ (g xc) * gradient' g xc j := h_fderiv_scalar

  have h_rhs2 : fderiv ℝ (fun t => grad_part (Function.update xc j t)) (xc j) 1 =
      eHess v x i j := by
    simp only [grad_part]
    rfl

  simp only [h_comp_eq]

  have h_grad_prod : ∀ y, gradient' (Φ ∘ g) y i = scalar_part y * grad_part y := by
    intro y
    simp only [scalar_part, grad_part]
    exact h_grad_comp y

  have h_fun_eq : (fun t => gradient' (Φ ∘ g) (Function.update xc j t) i) =
      (fun t => scalar_part (Function.update xc j t) * grad_part (Function.update xc j t)) := by
    ext t
    exact h_grad_prod _

  calc fderiv ℝ (fun t => gradient' (Φ ∘ g) (Function.update xc j t) i) (xc j) 1
      = fderiv ℝ (fun t => scalar_part (Function.update xc j t) *
          grad_part (Function.update xc j t)) (xc j) 1 := by rw [h_fun_eq]
    _ = scalar_part xc * fderiv ℝ (fun t => grad_part (Function.update xc j t)) (xc j) 1 +
        grad_part xc * fderiv ℝ (fun t => scalar_part (Function.update xc j t)) (xc j) 1 :=
        h_prod_deriv
    _ = deriv Φ (g xc) * eHess v x i j +
        gradient' g xc i * (iteratedDeriv 2 Φ (g xc) * gradient' g xc j) := by
        simp only [scalar_part, grad_part, h_rhs1, h_rhs2]
    _ = iteratedDeriv 2 Φ (v x) * eGrad v x i * eGrad v x j + deriv Φ (v x) * eHess v x i j := by
        simp only [eGrad]
        ring

/-- **`|Hess u|²` in terms of `v` when `u = Φ(v)`, `Φ` the standard normal CDF.**

For `v` of class `C³`, with `φ = Φ'` and `Φ'' = -v·φ`,
  `|Hess u|² = φ(v)²·|Hess v|² + v²·φ(v)²·Γ(v)² - 2v·φ(v)²·∑ᵢⱼ ∂ᵢv·∂ⱼv·Hess v(i,j)`.
This is the square of the Hessian chain rule `eHess_comp_scalar`, summed over `i, j`. -/
lemma eHessNormSq_CDF_comp {n : ℕ} (u v : GaussianSpaceEuc n → ℝ)
    (_hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 3 v)
    (hu_comp : ∀ x, u x = stdNormalCDF (v x))
    (x : GaussianSpaceEuc n) :
    eHessNormSq u x = (stdNormalPDF (v x))^2 * eHessNormSq v x +
      (v x)^2 * (stdNormalPDF (v x))^2 * (carreduChampSelfEuc v x)^2 +
      2 * (-(v x)) * (stdNormalPDF (v x))^2 *
        (∑ i : Fin n, ∑ j : Fin n, eGrad v x i * eGrad v x j * eHess v x i j) := by

  have h_comp : u = stdNormalCDF ∘ v := funext hu_comp

  have hv2 : ContDiff ℝ 2 v := hv.of_le (by norm_num)
  have h_cdf_smooth : ContDiff ℝ 2 stdNormalCDF := contDiff_stdNormalCDF 2

  -- Φ' = φ and Φ'' = -v·φ
  have h_deriv : deriv stdNormalCDF (v x) = stdNormalPDF (v x) := stdNormalCDF_deriv' (v x)
  have h_iter_deriv : iteratedDeriv 2 stdNormalCDF (v x) = -(v x) * stdNormalPDF (v x) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h_cdf_deriv_eq : deriv stdNormalCDF = stdNormalPDF := by
      ext y; exact stdNormalCDF_deriv' y
    rw [h_cdf_deriv_eq]
    have h_phi_deriv : HasDerivAt stdNormalPDF (-(v x) * stdNormalPDF (v x)) (v x) :=
      stdNormalPDF_hasDerivAt (v x)
    exact h_phi_deriv.deriv

  -- Hessian chain rule (`eHess_comp_scalar`): Hess u(i,j) = Φ''(v)·∂ᵢv·∂ⱼv + Φ'(v)·Hess v(i,j)
  have h_hess_chain : ∀ i j, eHess u x i j =
      -(v x) * stdNormalPDF (v x) * eGrad v x i * eGrad v x j +
        stdNormalPDF (v x) * eHess v x i j := by
    intro i j
    rw [h_comp]
    rw [eHess_comp_scalar stdNormalCDF v h_cdf_smooth hv2 x i j]
    rw [h_deriv, h_iter_deriv]

  simp only [eHessNormSq]

  -- Substitute the Hessian chain rule and expand the square.
  have h_sum_eq : ∑ i : Fin n, ∑ j : Fin n, (eHess u x i j)^2 =
      ∑ i : Fin n, ∑ j : Fin n,
        (-(v x) * stdNormalPDF (v x) * eGrad v x i * eGrad v x j +
          stdNormalPDF (v x) * eHess v x i j)^2 := by
    congr 1; ext i; congr 1; ext j; rw [h_hess_chain i j]
  rw [h_sum_eq]

  have h_expand : ∀ i j,
      (-(v x) * stdNormalPDF (v x) * eGrad v x i * eGrad v x j +
        stdNormalPDF (v x) * eHess v x i j)^2 =
      (v x)^2 * (stdNormalPDF (v x))^2 * (eGrad v x i * eGrad v x j)^2 +
      2 * (-(v x)) * (stdNormalPDF (v x))^2 * eGrad v x i * eGrad v x j * eHess v x i j +
      (stdNormalPDF (v x))^2 * (eHess v x i j)^2 := by
    intro i j
    ring

  have h_sum_expand : ∑ i : Fin n, ∑ j : Fin n,
      (-(v x) * stdNormalPDF (v x) * eGrad v x i * eGrad v x j +
        stdNormalPDF (v x) * eHess v x i j)^2 =
      ∑ i : Fin n, ∑ j : Fin n,
        ((v x)^2 * (stdNormalPDF (v x))^2 * (eGrad v x i * eGrad v x j)^2 +
        2 * (-(v x)) * (stdNormalPDF (v x))^2 * eGrad v x i * eGrad v x j * eHess v x i j +
        (stdNormalPDF (v x))^2 * (eHess v x i j)^2) := by
    congr 1; ext i; congr 1; ext j; exact h_expand i j
  rw [h_sum_expand]

  simp only [Finset.sum_add_distrib]

  -- ∑ᵢⱼ v²·φ²·(∂ᵢv·∂ⱼv)² = v²·φ²·Γ(v)²
  have h_term1 : ∑ i : Fin n, ∑ j : Fin n,
      (v x)^2 * (stdNormalPDF (v x))^2 * (eGrad v x i * eGrad v x j)^2 =
      (v x)^2 * (stdNormalPDF (v x))^2 * (carreduChampSelfEuc v x)^2 := by
    simp only [← Finset.mul_sum]
    congr 1
    -- `∑ᵢⱼ (∂ᵢv ∂ⱼv)² = (∑ᵢ (∂ᵢv)²)² = Γ(v)²`
    simp only [carreduChampSelfEuc, carreduChampEuc]
    have h_sq : ∀ i j, (eGrad v x i * eGrad v x j)^2 = (eGrad v x i)^2 * (eGrad v x j)^2 := by
      intro i j; ring
    calc ∑ i : Fin n, ∑ j : Fin n, (eGrad v x i * eGrad v x j)^2
        = ∑ i : Fin n, ∑ j : Fin n, (eGrad v x i)^2 * (eGrad v x j)^2 := by
          congr 1; ext i; congr 1; ext j; exact h_sq i j
      _ = ∑ i : Fin n, (eGrad v x i)^2 * ∑ j : Fin n, (eGrad v x j)^2 := by
          congr 1; ext i; rw [Finset.mul_sum]
      _ = (∑ i : Fin n, (eGrad v x i)^2) * (∑ j : Fin n, (eGrad v x j)^2) := by
          rw [← Finset.sum_mul]
      _ = (∑ i : Fin n, eGrad v x i * eGrad v x i)^2 := by
          have h1 : ∀ k, (eGrad v x k)^2 = eGrad v x k * eGrad v x k := fun k => by ring
          simp only [h1]
          ring

  -- ∑ᵢⱼ φ²·(Hess v(i,j))² = φ²·|Hess v|²
  have h_term3 : ∑ i : Fin n, ∑ j : Fin n,
      (stdNormalPDF (v x))^2 * (eHess v x i j)^2 =
      (stdNormalPDF (v x))^2 * eHessNormSq v x := by
    simp only [← Finset.mul_sum, eHessNormSq]

  -- The cross term 2·(-v)·φ²·∑ᵢⱼ ∂ᵢv·∂ⱼv·Hess v(i,j).
  have h_term2 : ∑ i : Fin n, ∑ j : Fin n,
      2 * (-(v x)) * (stdNormalPDF (v x))^2 * eGrad v x i * eGrad v x j * eHess v x i j =
      2 * (-(v x)) * (stdNormalPDF (v x))^2 *
        (∑ i : Fin n, ∑ j : Fin n, eGrad v x i * eGrad v x j * eHess v x i j) := by
    rw [Finset.mul_sum]
    congr 1; ext i
    rw [Finset.mul_sum]
    congr 1; ext j
    ring

  rw [h_term1, h_term2, h_term3]
  simp only [eHessNormSq]
  ring

/-- **`Γ₂(u)` in terms of `v` when `u = Φ(v)`, `Φ` the standard normal CDF.**

For `v` of class `C³`,
  `Γ₂(u) = φ²·|Hess v|² + φ²·Γ(v) + v²·φ²·Γ(v)² - 2v·φ²·∑ᵢⱼ ∂ᵢv·∂ⱼv·Hess v(i,j)`,
with `φ = φ(v)`. It combines the Bochner identity `Γ₂ = |Hess|² + Γ`
(`carreduChamp2Euc_eq_hessNormSq_add_gamma`), `Γ(u) = φ(v)²·Γ(v)` and
`eHessNormSq_CDF_comp`. -/
lemma carreduChamp2Euc_CDF_comp {n : ℕ} (u v : GaussianSpaceEuc n → ℝ)
    (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 3 v)
    (hu_comp : ∀ x, u x = stdNormalCDF (v x))
    (x : GaussianSpaceEuc n) :
    carreduChamp2Euc u x = (stdNormalPDF (v x))^2 * eHessNormSq v x +
      (stdNormalPDF (v x))^2 * carreduChampSelfEuc v x +
      (v x)^2 * (stdNormalPDF (v x))^2 * (carreduChampSelfEuc v x)^2 +
      2 * (-(v x)) * (stdNormalPDF (v x))^2 *
        (∑ i : Fin n, ∑ j : Fin n, eGrad v x i * eGrad v x j * eHess v x i j) := by
  -- Bochner: `Γ₂(u) = |Hess u|² + Γ(u)`
  have hu3 : ContDiff ℝ 3 u := hu.of_le (by norm_num)
  have h_bochner : carreduChamp2Euc u x = eHessNormSq u x + carreduChampSelfEuc u x :=
    carreduChamp2Euc_eq_hessNormSq_add_gamma u hu3 x
  -- Γ(u) = φ²·Γ(v)
  have h_gamma_u : carreduChampSelfEuc u x = (stdNormalPDF (v x))^2 * carreduChampSelfEuc v x := by
    have h_comp : u = stdNormalCDF ∘ v := funext hu_comp
    rw [h_comp]
    exact carreduChampSelfEuc_CDF_comp v (hv.of_le (by norm_num)) x
  -- `|Hess u|²` by the chain rule
  have h_hess := eHessNormSq_CDF_comp u v hu hv hu_comp x
  rw [h_bochner, h_hess, h_gamma_u]
  ring

end Gaussian
