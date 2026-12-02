import Gaussian.BakryLedoux.Integrability
import Gaussian.RobustBorell.BakryLedouxF.TimeDeriv
import Gaussian.OU.GeneratorLemmas
import Gaussian.BakryLedoux.Gap.PointwiseAlgebra
import Gaussian.BakryLedoux.Gap.IntegrationByParts
import Gaussian.BakryLedoux.Gap.Endpoint
import Gaussian.BakryLedoux.Velocity
open Finset
namespace Gaussian.RobustBorell

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open Classical

noncomputable section

/-!
# Bakry–Ledoux identities and the integrated velocity bound

This file collects the calculus around the Bakry–Ledoux quantity `bakryLedouxF` used by
Mossel–Neeman, *Robust optimality of Gaussian noise stability*, for `u = P_t f`,
`v = Φ⁻¹ ∘ u` and the Gaussian isoperimetric profile `I = φ ∘ Φ⁻¹`. The tools are the
Gaussian curvature bound `Γ₂ ≥ Γ`, the generator chain rule, the identity
`Γ(v) = Γ(u) / I(u)²`, and `I(p) I''(p) = -1` on `0 < p < 1`.

## Main results

* `curvature_bound_coordinates`: `L(Γg) - 2Γ(g, Lg) ≥ 2Γ(g)` in coordinates on `Fin n → ℝ`.
* `Γv_eq_Γu_div_I_sq`, `bakryLedouxF_le_of_bakryLedouxF_v_le`: the quantity
  `F_v = e^{2t}|∇v|² - 1` and its relation to `bakryLedouxF`.
* `ouGenerator_gaussianIsoProfile_sq_comp`: the generator chain rule for `I(u)²`.
* `integral_velocity_weight_nonpos`: for
  `velocity = I(u) * (-v) * Lu + Γ(u, Lu)` and `weight = 1 / sqrt (I(u)² + |∇u|²)`,
  the Gaussian integral of `velocity * weight` is nonpositive. Integration by parts
  (`integral_velocity_weight_eq_cancellation_deficit`) expresses it as
  `∫ [(1/4) * gapCoeff1 * Γ(Γv) - gapCoeff2 * |Hess v|²]`, whose integrand is nonpositive
  (`cancellation_deficit_nonpos`).

The last theorem assumes that `u` takes values in `(0,1)`, the quantile and gradient relations
between `u` and `v`, smoothness of `u`, `v` and `weight`, and polynomial growth of their
derivatives; these hypotheses justify the integral identities.
-/

namespace BakryLedouxFSubsolution
open Gaussian.BakryLedouxFSubsolution

variable {n : ℕ} (f : (Fin n → ℝ) → ℝ)

/-- The time derivative `∂_t F(t,x)` of `bakryLedouxF`, defined using `deriv`. -/
noncomputable def dBakryLedouxF (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  deriv (fun s => bakryLedouxF (n := n) f s x) t

/-! ### Transfer to the coordinate model

These lemmas translate the `GaussianSpaceEuc` lemmas to the coordinate model `Fin n → ℝ`
used by `bakryLedouxF`. -/

/-- The coordinate sum `Γu = ∑ᵢ (∂ᵢu)²` equals `carreduChampSelfEuc` for the
lifted function on `GaussianSpaceEuc`. -/
lemma Γu_eq_carreduChampSelfEuc (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    ∑ i : Fin n, (gradient' g x i) ^ 2 =
      carreduChampSelfEuc (fun y : GaussianSpaceEuc n => g y.ofLp) (WithLp.toLp 2 x) := by
  simp only [carreduChampSelfEuc, carreduChampEuc, eGrad]
  congr 1
  ext i
  ring


/-- Curvature bound in coordinates: `L(Γg) - 2·Γ(g, Lg) ≥ 2·Γ(g)`.

This is `carreduChamp2Euc_ge_carreduChampSelfEuc` transported to the `Fin n → ℝ` model.
From the definition `Γ₂(g) = ½(L(Γg) - 2Γ(g, Lg))`, the bound `Γ₂ ≥ Γ` gives:
  `L(Γg) - 2Γ(g, Lg) ≥ 2Γ(g)`. -/
lemma curvature_bound_coordinates (g : (Fin n → ℝ) → ℝ) (hg : ContDiff ℝ 3 g) (x : Fin n → ℝ) :
    ouGenerator (fun y => ∑ i : Fin n, (gradient' g y i) ^ 2) x -
        2 * ∑ i : Fin n, gradient' g x i * gradient' (ouGenerator g) x i ≥
      2 * ∑ i : Fin n, (gradient' g x i) ^ 2 := by
  -- Lift to `GaussianSpaceEuc` and apply `carreduChamp2Euc_ge_carreduChampSelfEuc`.
  let G : GaussianSpaceEuc n → ℝ := fun y => g y.ofLp
  let xe : GaussianSpaceEuc n := WithLp.toLp 2 x
  have hG : ContDiff ℝ 3 G := hg.comp PiLp.contDiff_ofLp
  -- The curvature bound Γ₂(G) ≥ Γ(G)
  have h_curv := carreduChamp2Euc_ge_carreduChampSelfEuc G hG xe
  -- Expand Γ₂ definition: Γ₂ = ½(L(Γ) - 2Γ(·,L·))
  simp only [carreduChamp2Euc] at h_curv
  -- Rearranging: L(Γ) - 2Γ(g,Lg) ≥ 2Γ
  have h_rearranged : ouGeneratorEuc (carreduChampSelfEuc G) xe -
      2 * carreduChampEuc G (ouGeneratorEuc G) xe ≥ 2 * carreduChampSelfEuc G xe := by
    linarith
  -- Transport to the coordinate model by unfolding the definitions.
  simp only [ouGeneratorEuc, carreduChampSelfEuc, carreduChampEuc, eGrad, ouGenerator, G, xe] at h_rearranged ⊢
  have hfun : ouGenerator g =
      (fun y : Fin n → ℝ =>
        ∑ j : Fin n, (iteratedFDeriv ℝ 2 g y) ![Pi.single j (1 : ℝ), Pi.single j (1 : ℝ)] -
          ∑ j : Fin n, y j * gradient' g y j) := by
    ext y
    simp [ouGenerator, Finset.sum_sub_distrib]
  convert h_rearranged using 2
  · simp [sq]
  · rw [hfun]
    simp
  · simp [sq]

/-- Γ(g, Lg) in coordinates equals the sum `∑ᵢ (∂ᵢg)(∂ᵢLg)`. -/
lemma carreduChamp_generator_coordinates (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    ∑ i : Fin n, gradient' g x i * gradient' (ouGenerator g) x i =
      carreduChampEuc (fun y : GaussianSpaceEuc n => g y.ofLp)
        (ouGeneratorEuc (fun y : GaussianSpaceEuc n => g y.ofLp))
        (WithLp.toLp 2 x) := by
  simp only [carreduChampEuc, ouGeneratorEuc, eGrad, ouGenerator]
  rfl




/-! ### The quantity `F_v` (Bobkov's form)

For `v = Φ⁻¹(u)` where `u = P_t f`, define `F_v = e^{2t}·|∇v|² - 1`. Where the chain rule
applies, the quantile evolves by `∂_t v = L v - v·Γ(v)`. This section relates `|∇v|²` to
`|∇u|²`, shows that `F_v ≤ 0` implies `bakryLedouxF ≤ 0`, and proves the bound at time zero. -/

/-- `Γv(t,x) = ∑ᵢ (∂ᵢ v_t(x))² = |∇v_t(x)|²`, where `v_t = Φ⁻¹(P_t f)`. -/
noncomputable abbrev Γv (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (gradient' (v (n := n) f t) x i) ^ 2

/-- Bobkov's comparison quantity `F_v(t,x) = e^{2t}·|∇v_t(x)|² - 1`, where
`v_t = Φ⁻¹(P_t f)`. -/
noncomputable def bakryLedouxF_v (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.exp (2 * t) * Γv (n := n) f t x - 1

/-- The time derivative of `F_v`, defined using `deriv`. -/
noncomputable def dBakryLedouxF_v (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  deriv (fun s => bakryLedouxF_v (n := n) f s x) t

/-- The generator of `bakryLedouxF_v` equals `e^{2s}·L(Γv)`.

Since `F_v = e^{2s}·Γv - 1` and the generator is linear with `L(1) = 0`:
`L(F_v) = L(e^{2s}·Γv) - L(1) = e^{2s}·L(Γv)`. -/
lemma ouGenerator_bakryLedouxF_v_eq (s : ℝ) (y : Fin n → ℝ)
    (hΓv_smooth : ContDiff ℝ 2 (Γv (n := n) f s)) :
    ouGenerator (bakryLedouxF_v (n := n) f s) y =
      Real.exp (2 * s) * ouGenerator (Γv (n := n) f s) y := by
  -- bakryLedouxF_v f s y = exp(2*s) * Γv f s y - 1
  -- L(exp(2*s) * Γv - 1) = exp(2*s) * L(Γv) - 0 = exp(2*s) * L(Γv)
  have h_smul : ContDiff ℝ 2 (fun y => Real.exp (2 * s) * Γv (n := n) f s y) := by
    have : (fun y => Real.exp (2 * s) * Γv (n := n) f s y) =
           (fun y => Real.exp (2 * s) • Γv (n := n) f s y) := by
      ext y; simp only [smul_eq_mul]
    rw [this]
    exact hΓv_smooth.const_smul _
  calc ouGenerator (bakryLedouxF_v (n := n) f s) y
      = ouGenerator (fun z => Real.exp (2 * s) * Γv (n := n) f s z - 1) y := rfl
    _ = ouGenerator (fun z => Real.exp (2 * s) * Γv (n := n) f s z) y := by
        exact ouGenerator_sub_const (n := n) _ 1 y h_smul
    _ = Real.exp (2 * s) * ouGenerator (Γv (n := n) f s) y := by
        exact ouGenerator_const_smul (Real.exp (2 * s)) (Γv (n := n) f s) y hΓv_smooth

/-- `|∇v|² = |∇u|²/I(u)²` when `v = Φ⁻¹(u)`, `0 < u(x) < 1` and `u` is differentiable at `x`.

Since `v = Φ⁻¹(u)`, we have `∇v = (Φ⁻¹)'(u)·∇u = (1/I(u))·∇u`,
so `|∇v|² = |∇u|²/I(u)²`. -/
lemma Γv_eq_Γu_div_I_sq {t : ℝ} {x : Fin n → ℝ}
    (hu : u (n := n) f t x ∈ Set.Ioo (0 : ℝ) 1)
    (hu_diff : DifferentiableAt ℝ (u (n := n) f t) x) :
    Γv (n := n) f t x = Γu (n := n) f t x / (I (n := n) f t x) ^ 2 := by

  have hI_pos : 0 < I (n := n) f t x := by
    simp only [I, v, stdNormalPdf]
    exact ProbabilityTheory.gaussianPDFReal_pos 0 1 _ one_ne_zero
  have hI_ne : I (n := n) f t x ≠ 0 := ne_of_gt hI_pos

  -- The derivative of stdNormalQuantile at p ∈ (0,1) is (gaussianPDF01 (stdNormalQuantile p))⁻¹
  have hQuant_deriv : deriv stdNormalQuantile (u (n := n) f t x) =
      (gaussianPDF01 (stdNormalQuantile (u (n := n) f t x)))⁻¹ :=
    (stdNormalQuantile_hasDerivAt hu.1 hu.2).deriv

  have hI_eq : gaussianPDF01 (stdNormalQuantile (u (n := n) f t x)) = I (n := n) f t x := by
    simp only [I, v, stdNormalPdf, gaussianPDF01]

  have hQuant_deriv' : deriv stdNormalQuantile (u (n := n) f t x) = (I (n := n) f t x)⁻¹ := by
    rw [hQuant_deriv, hI_eq]

  -- For each i, gradient' v x i = deriv stdNormalQuantile (u x) * gradient' u x i
  have hQuant_diffAt : DifferentiableAt ℝ stdNormalQuantile (u (n := n) f t x) :=
    (stdNormalQuantile_hasDerivAt hu.1 hu.2).differentiableAt

  have hgrad_chain : ∀ i : Fin n,
      gradient' (v (n := n) f t) x i =
        deriv stdNormalQuantile (u (n := n) f t x) * gradient' (u (n := n) f t) x i := by
    intro i
    have hv_eq : v (n := n) f t = stdNormalQuantile ∘ (u (n := n) f t) := rfl
    rw [hv_eq]
    exact gradient_comp stdNormalQuantile (u (n := n) f t) x i hQuant_diffAt hu_diff

  have hgrad_sq : ∀ i : Fin n,
      (gradient' (v (n := n) f t) x i) ^ 2 =
        (deriv stdNormalQuantile (u (n := n) f t x))^2 * (gradient' (u (n := n) f t) x i) ^ 2 := by
    intro i
    rw [hgrad_chain i]
    ring

  -- Sum to get Γv = (deriv stdNormalQuantile (u x))² * Γu
  simp only [Γv, Γu, hgrad_sq]
  rw [← Finset.mul_sum]

  -- (1/I)² * Γu = Γu / I²
  rw [hQuant_deriv']
  field_simp [hI_ne]

/-- If `F_v(t,x) ≤ 0`, `0 < u(x) < 1` and `u` is differentiable at `x`, then
`bakryLedouxF f t x ≤ 0`.

From `|∇v|² = |∇u|²/I(u)²`, we have `|∇u|² = I(u)²·|∇v|²`.
Therefore:
  `bakryLedouxF = (e^{2t}-1)·|∇u|² - I² ≤ e^{2t}·|∇u|² - I² = I²·(e^{2t}·|∇v|² - 1) = I²·F_v`. -/
lemma bakryLedouxF_le_of_bakryLedouxF_v_le {t : ℝ} {x : Fin n → ℝ}
    (hu : u (n := n) f t x ∈ Set.Ioo (0 : ℝ) 1)
    (hu_diff : DifferentiableAt ℝ (u (n := n) f t) x)
    (hFv : bakryLedouxF_v (n := n) f t x ≤ 0) :
    bakryLedouxF (n := n) f t x ≤ 0 := by
  -- From F_v = e^{2t}·|∇v|² - 1 ≤ 0, we get e^{2t}·|∇v|² ≤ 1
  -- So e^{2t}·|∇u|²/I² ≤ 1, hence e^{2t}·|∇u|² ≤ I²
  -- Therefore (e^{2t}-1)·|∇u|² - I² ≤ e^{2t}·|∇u|² - I² ≤ 0
  have hI_pos : 0 < I (n := n) f t x := by
    simp only [I, v, stdNormalPdf]
    exact ProbabilityTheory.gaussianPDFReal_pos 0 1 _ one_ne_zero
  have hI_sq_pos : 0 < (I (n := n) f t x) ^ 2 := sq_pos_of_pos hI_pos
  have h1 : Real.exp (2 * t) * Γv (n := n) f t x ≤ 1 := by
    simp only [bakryLedouxF_v] at hFv
    linarith
  have hΓv_eq := Γv_eq_Γu_div_I_sq (n := n) (f := f) hu hu_diff
  rw [hΓv_eq] at h1
  have h2 : Real.exp (2 * t) * Γu (n := n) f t x ≤ (I (n := n) f t x) ^ 2 := by
    have hI_sq_ne : (I (n := n) f t x) ^ 2 ≠ 0 := ne_of_gt hI_sq_pos
    have hΓu_nonneg : 0 ≤ Γu (n := n) f t x := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have he2t_pos : 0 < Real.exp (2 * t) := Real.exp_pos _
    calc Real.exp (2 * t) * Γu (n := n) f t x
        = Real.exp (2 * t) * (Γu (n := n) f t x / (I (n := n) f t x) ^ 2) * (I (n := n) f t x) ^ 2 := by
          field_simp
      _ ≤ 1 * (I (n := n) f t x) ^ 2 := by
          apply mul_le_mul_of_nonneg_right h1 (le_of_lt hI_sq_pos)
      _ = (I (n := n) f t x) ^ 2 := one_mul _
  simp only [bakryLedouxF]
  have hΓu_nonneg : 0 ≤ Γu (n := n) f t x := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have h3 : (Real.exp (2 * t) - 1) * Γu (n := n) f t x ≤ Real.exp (2 * t) * Γu (n := n) f t x := by
    have h4 : Real.exp (2 * t) - 1 ≤ Real.exp (2 * t) := by linarith
    exact mul_le_mul_of_nonneg_right h4 hΓu_nonneg
  linarith

/-! ### The equation for `v`

The quantile transform `v = Φ⁻¹(u)` of an Ornstein–Uhlenbeck orbit satisfies
`∂_t v = Lv - v·Γ(v)` rather than the linear equation `∂_t v = Lv`. Differentiating the nonlinear
term produces mixed gradient terms with no pointwise sign, so `Γ₂ ≥ Γ` alone gives no pointwise
comparison. The bound proved at the end of this file is instead an integrated one, obtained by
Gaussian integration by parts.
-/

/-! ### Chain rule for L(I(u)²) -/

/-- Chain rule for the generator applied to `g(p) = I(p)²` composed with `u`.

This gives: `L(I(u)²) = g'(u)·Lu + g''(u)·Γ(u)`
where `g'(p) = -2·I(p)·Φ⁻¹(p)` and `g''(p) = 2·(Φ⁻¹(p))² - 2`.

The proof factors the profile through `stdNormalQuantile` and the globally smooth
square of `stdNormalPDF`. The interior-range hypothesis gives smoothness of the
quantile composition at every point. -/
lemma ouGenerator_gaussianIsoProfile_sq_comp
    (u : GaussianSpaceEuc n → ℝ) (hu : ContDiff ℝ 2 u)
    (hu_range : ∀ x, u x ∈ Set.Ioo (0 : ℝ) 1) (x : GaussianSpaceEuc n) :
    ouGeneratorEuc (fun y => (gaussianIsoProfile (u y))^2) x =
      deriv (fun p => (gaussianIsoProfile p)^2) (u x) * ouGeneratorEuc u x +
        iteratedDeriv 2 (fun p => (gaussianIsoProfile p)^2) (u x) * carreduChampSelfEuc u x := by
  -- Write `I(u) = φ(v)` with `v = Φ⁻¹ ∘ u` (on `(0,1)`, `gaussianIsoProfile = φ ∘ Φ⁻¹`) and
  -- apply `ouGeneratorEuc_stdNormalPDF_sq_comp`, using that `φ²` is smooth.

  have hx_mem := hu_range x

  -- Define v := stdNormalQuantile ∘ u (as explicit composition for better definitional equality)
  set v : GaussianSpaceEuc n → ℝ := stdNormalQuantile ∘ u with hv_def

  have hv : ContDiff ℝ 2 v := by
    rw [contDiff_iff_contDiffAt]
    intro y
    have hy_mem := hu_range y
    have hq_at : ContDiffAt ℝ 2 stdNormalQuantile (u y) := stdNormalQuantile_contDiffAt hy_mem 2
    have hu_at : ContDiffAt ℝ 2 u y := hu.contDiffAt
    exact hq_at.comp y hu_at

  -- `gaussianIsoProfile (u y) = stdNormalPDF (v y)` for `u y ∈ (0,1)`
  have hI_eq : ∀ y, gaussianIsoProfile (u y) = stdNormalPDF (v y) := fun y => by
    have hy_mem := hu_range y
    rw [gaussianIsoProfile_of_mem_Ioo hy_mem]
    rfl

  -- Therefore (gaussianIsoProfile ∘ u)² = stdNormalPDF² ∘ v
  have h_fn_eq : (fun y => (gaussianIsoProfile (u y))^2) = (fun y => (stdNormalPDF (v y))^2) := by
    ext y; rw [hI_eq y]

  rw [h_fn_eq, ouGeneratorEuc_stdNormalPDF_sq_comp v hv x]

  have hv_x : v x = stdNormalQuantile (u x) := rfl

  have hφ_pos : 0 < stdNormalPDF (v x) := stdNormalPDF_pos (v x)
  have hφ_ne : stdNormalPDF (v x) ≠ 0 := ne_of_gt hφ_pos

  have hpdf_eq : gaussianPDF01 (v x) = stdNormalPDF (v x) := gaussianPDF01_eq_stdNormalPDF (v x)

  -- deriv stdNormalQuantile (u x) = 1 / stdNormalPDF (v x)
  have hq_deriv : deriv stdNormalQuantile (u x) = 1 / stdNormalPDF (v x) := by
    rw [(stdNormalQuantile_hasDerivAt hx_mem.1 hx_mem.2).deriv]
    rw [← hv_x, hpdf_eq, one_div]

  -- iteratedDeriv 2 stdNormalQuantile (u x) = v x / (stdNormalPDF (v x))²
  -- (positive sign, computed from chain rule on 1/φ(Φ⁻¹(·)))
  have hq_iterDeriv2 : iteratedDeriv 2 stdNormalQuantile (u x) = v x / (stdNormalPDF (v x))^2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    -- deriv (deriv Φ⁻¹) (u x) where (deriv Φ⁻¹) q = 1/φ(Φ⁻¹(q))
    have h_deriv_eq : ∀ᶠ q in nhds (u x), deriv stdNormalQuantile q =
        (stdNormalPDF (stdNormalQuantile q))⁻¹ := by
      filter_upwards [Ioo_mem_nhds hx_mem.1 hx_mem.2] with q hq
      rw [(stdNormalQuantile_hasDerivAt hq.1 hq.2).deriv, gaussianPDF01_eq_stdNormalPDF]
    rw [Filter.EventuallyEq.deriv_eq h_deriv_eq]
    -- Using d/dq (f(q))⁻¹ = -f'(q)/(f(q))² where f(q) = φ(Φ⁻¹(q))
    have hQ_diff : DifferentiableAt ℝ stdNormalQuantile (u x) :=
      (stdNormalQuantile_hasDerivAt hx_mem.1 hx_mem.2).differentiableAt
    have hφ_diff_at : DifferentiableAt ℝ stdNormalPDF (v x) :=
      contDiff_stdNormalPDF.differentiable WithTop.top_ne_zero (v x)
    have h_comp_diff : DifferentiableAt ℝ (fun q => stdNormalPDF (stdNormalQuantile q)) (u x) := by
      have hφ_diff' : DifferentiableAt ℝ stdNormalPDF (stdNormalQuantile (u x)) :=
        contDiff_stdNormalPDF.differentiable WithTop.top_ne_zero (stdNormalQuantile (u x))
      exact hφ_diff'.comp (u x) hQ_diff
    have h_inv_diff : DifferentiableAt ℝ (fun q => (stdNormalPDF (stdNormalQuantile q))⁻¹) (u x) :=
      h_comp_diff.inv (by rw [← hv_x]; exact hφ_ne)
    -- Derivative of inverse: d/dq (1/g(q)) = -g'(q)/g(q)²
    have h_inv_deriv : deriv (fun q => (stdNormalPDF (stdNormalQuantile q))⁻¹) (u x) =
        -(deriv (fun q => stdNormalPDF (stdNormalQuantile q)) (u x)) /
          (stdNormalPDF (stdNormalQuantile (u x)))^2 := by
      have h := h_comp_diff.hasDerivAt.inv (by rw [← hv_x]; exact hφ_ne)
      change deriv ((fun q => stdNormalPDF (stdNormalQuantile q))⁻¹) (u x) =
        -(deriv (fun q => stdNormalPDF (stdNormalQuantile q)) (u x)) /
          (stdNormalPDF (stdNormalQuantile (u x)))^2
      exact h.deriv
    rw [h_inv_deriv]
    -- Compute deriv (φ ∘ Φ⁻¹) using chain rule
    have hφ_diff' : DifferentiableAt ℝ stdNormalPDF (stdNormalQuantile (u x)) :=
      contDiff_stdNormalPDF.differentiable WithTop.top_ne_zero (stdNormalQuantile (u x))
    have h_deriv_comp : deriv (fun q => stdNormalPDF (stdNormalQuantile q)) (u x) =
        deriv stdNormalPDF (stdNormalQuantile (u x)) * deriv stdNormalQuantile (u x) :=
      (hφ_diff'.hasDerivAt.comp (u x) hQ_diff.hasDerivAt).deriv
    rw [h_deriv_comp]
    -- φ'(v) = -v * φ(v) from stdNormalPDF_hasDerivAt
    have h_deriv_pdf : deriv stdNormalPDF (stdNormalQuantile (u x)) =
        -(stdNormalQuantile (u x)) * stdNormalPDF (stdNormalQuantile (u x)) :=
      (stdNormalPDF_hasDerivAt (stdNormalQuantile (u x))).deriv
    rw [h_deriv_pdf, hq_deriv, ← hv_x]
    field_simp

  -- Γ(v) = (1/φ(v))² · Γ(u) by inverting Γ(u) = φ(v)² · Γ(v) from carreduChampSelfEuc_CDF_comp
  have hΓv_eq : carreduChampSelfEuc v x = (1 / stdNormalPDF (v x))^2 * carreduChampSelfEuc u x := by
    -- u = stdNormalCDF ∘ v (since v = Q(u) and u = Φ(v))
    have hu_eq : u = stdNormalCDF ∘ v := by
      ext y
      simp only [Function.comp_apply]
      have hy := hu_range y
      exact (stdNormalQuantile_spec (u y) hy.1 hy.2).symm
    -- Use carreduChampSelfEuc_CDF_comp: Γ(u) = Γ(Φ∘v) = φ(v)² · Γ(v)
    have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
    have hΓu_eq := carreduChampSelfEuc_CDF_comp v hv1 x
    rw [← hu_eq] at hΓu_eq
    -- Solve for Γ(v) = (1/φ(v))² · Γ(u)
    have hφ_sq_pos : 0 < (stdNormalPDF (v x))^2 := sq_pos_of_pos hφ_pos
    field_simp [ne_of_gt hφ_sq_pos] at hΓu_eq ⊢
    linarith [hΓu_eq]

  -- L(v) = (1/φ(v)) · Lu + (v/φ(v)²) · Γu by inverting Lu = φ(v)·(Lv - v·Γv)
  have hLv_eq : ouGeneratorEuc v x =
      (1 / stdNormalPDF (v x)) * ouGeneratorEuc u x +
      (v x / (stdNormalPDF (v x))^2) * carreduChampSelfEuc u x := by
    -- Use ouGeneratorEuc_of_CDF_comp_v: Lu = φ(v) * (Lv - v*Γv)
    have hu_comp : ∀ y, u y = stdNormalCDF (v y) := fun y => by
      have hy := hu_range y
      exact (stdNormalQuantile_spec (u y) hy.1 hy.2).symm
    have hLu_eq := ouGeneratorEuc_of_CDF_comp_v u v hv hu_comp x
    -- Substitute Γv = (1/φ(v))² * Γu into hLu_eq
    -- Lu = φ(v) * (Lv - v * (1/φ)² * Γu)
    -- Lu = φ(v) * Lv - v * (1/φ) * Γu
    -- φ(v) * Lv = Lu + v * (1/φ) * Γu
    -- Lv = Lu/φ + v/φ² * Γu
    have hφ_ne_sq : (stdNormalPDF (v x))^2 ≠ 0 := pow_ne_zero 2 hφ_ne
    rw [hΓv_eq] at hLu_eq
    field_simp [hφ_ne] at hLu_eq ⊢
    linarith [hLu_eq]

  -- deriv (gaussianIsoProfile²) (u x) = -2 * I(u x) * Φ⁻¹(u x) = -2 * φ(v x) * v x
  have h_deriv_gip_sq : deriv (fun p => (gaussianIsoProfile p)^2) (u x) =
      -2 * gaussianIsoProfile (u x) * stdNormalQuantile (u x) := by
    rw [(BakryLedouxFTimeDerivExplicit.hasDerivAt_gaussianIsoProfile_sq hx_mem).deriv]
    ring

  -- iteratedDeriv 2 (gaussianIsoProfile²) (u x) = 2 * v² - 2
  have h_iterDeriv2_gip_sq : iteratedDeriv 2 (fun p => (gaussianIsoProfile p)^2) (u x) =
      2 * (stdNormalQuantile (u x))^2 - 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    -- First derivative of I² is -2·I·Φ⁻¹
    have h_sq_deriv : ∀ q ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun r => (gaussianIsoProfile r)^2)
          (2 * gaussianIsoProfile q * (-stdNormalQuantile q)) q := fun q hq => by
      have hI := gaussianIsoProfile_hasDerivAt hq
      have hmul := (hI.mul hI).congr_deriv
        (by ring :
          -stdNormalQuantile q * gaussianIsoProfile q +
              gaussianIsoProfile q * -stdNormalQuantile q =
            2 * gaussianIsoProfile q * (-stdNormalQuantile q))
      exact hmul.congr_of_eventuallyEq (by
        filter_upwards with r
        change gaussianIsoProfile r ^ 2 = gaussianIsoProfile r * gaussianIsoProfile r
        ring)
    have h_deriv_eq : ∀ᶠ q in nhds (u x), deriv (fun r => (gaussianIsoProfile r)^2) q =
        -2 * gaussianIsoProfile q * stdNormalQuantile q := by
      filter_upwards [Ioo_mem_nhds hx_mem.1 hx_mem.2] with q hq
      rw [(h_sq_deriv q hq).deriv]; ring
    have h_deriv2_eq : deriv (deriv (fun r => (gaussianIsoProfile r)^2)) (u x) =
        deriv (fun q => -2 * gaussianIsoProfile q * stdNormalQuantile q) (u x) :=
      Filter.EventuallyEq.deriv_eq h_deriv_eq
    rw [h_deriv2_eq]
    -- Differentiate -2·I(q)·Φ⁻¹(q)
    have hI_diff : DifferentiableAt ℝ gaussianIsoProfile (u x) :=
      (gaussianIsoProfile_hasDerivAt hx_mem).differentiableAt
    have hQ_diff : DifferentiableAt ℝ stdNormalQuantile (u x) :=
      (stdNormalQuantile_hasDerivAt hx_mem.1 hx_mem.2).differentiableAt
    have h_prod_deriv : deriv (fun q => -2 * gaussianIsoProfile q * stdNormalQuantile q) (u x) =
        -2 * (deriv gaussianIsoProfile (u x) * stdNormalQuantile (u x) +
              gaussianIsoProfile (u x) * deriv stdNormalQuantile (u x)) := by
      have h_IQ : HasDerivAt (fun q => gaussianIsoProfile q * stdNormalQuantile q)
          (deriv gaussianIsoProfile (u x) * stdNormalQuantile (u x) +
           gaussianIsoProfile (u x) * deriv stdNormalQuantile (u x)) (u x) :=
        hI_diff.hasDerivAt.mul hQ_diff.hasDerivAt
      have h_neg2_IQ : HasDerivAt (fun q => -2 * gaussianIsoProfile q * stdNormalQuantile q)
          (-2 * (deriv gaussianIsoProfile (u x) * stdNormalQuantile (u x) +
                 gaussianIsoProfile (u x) * deriv stdNormalQuantile (u x))) (u x) := by
        have h := h_IQ.const_mul (-2)
        exact h.congr_of_eventuallyEq (by
          filter_upwards with q
          ring)
      exact h_neg2_IQ.deriv
    rw [h_prod_deriv, (gaussianIsoProfile_hasDerivAt hx_mem).deriv,
        (stdNormalQuantile_hasDerivAt hx_mem.1 hx_mem.2).deriv, gaussianPDF01_eq_stdNormalPDF]
    -- gaussianIsoProfile (u x) = stdNormalPDF (v x) from hI_eq
    -- I'(u x) = -v x, (Φ⁻¹)'(u x) = 1/φ(v x)
    -- -2 * ((-v x) * v x + φ(v x) * (1/φ(v x))) = -2 * (-v² + 1) = 2v² - 2
    rw [← hv_x, hI_eq x]
    field_simp
    ring

  rw [h_deriv_gip_sq, h_iterDeriv2_gip_sq, hI_eq x, hv_x, hLv_eq, hΓv_eq]

  simp only [← hv_x]
  -- LHS: -2·v·φ²·((1/φ)·Lu + (v/φ²)·Γu) + (4v²-2)·φ²·(1/φ²)·Γu
  --    = -2v·φ·Lu - 2v²·Γu + (4v²-2)·Γu
  --    = -2v·φ·Lu + 2v²·Γu - 2·Γu
  -- RHS: -2·φ·v·Lu + (2v²-2)·Γu
  --    = -2v·φ·Lu + 2v²·Γu - 2·Γu
  field_simp
  ring

/-! ### Scalar lower bound after dropping a nonnegative term -/

/-- For `e2t ≥ 1` and `HessNormSq ≥ 0`, with `q = stdNormalQuantile p`,
`2*(e2t-1)*HessNormSq - 2*q^2*Γu ≥ -2*q^2*Γu`. All arguments are real numbers. -/
lemma subsolution_gap_formula
    {p : ℝ} (e2t : ℝ) (Γu HessNormSq : ℝ)
    (he2t : 1 ≤ e2t)
    (_hΓu_nonneg : 0 ≤ Γu)
    (hHess_nonneg : 0 ≤ HessNormSq) :
    2 * (e2t - 1) * HessNormSq - 2 * (stdNormalQuantile p)^2 * Γu ≥
      -2 * (stdNormalQuantile p)^2 * Γu := by
  have he2t_sub : 0 ≤ e2t - 1 := by linarith
  have h1 : 0 ≤ 2 * (e2t - 1) * HessNormSq := by nlinarith
  linarith

/-- For `0 < p < 1`, the second derivative of `I(p)²` is `2 (Φ⁻¹(p))² - 2`. -/
lemma iteratedDeriv2_gaussianIsoProfile_sq {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 (fun q => (gaussianIsoProfile q)^2) p =
      2 * (stdNormalQuantile p)^2 - 2 := by
  -- Use the identity I·I'' = -1 to directly compute
  -- g(p) = I(p)², g'(p) = 2·I(p)·I'(p), g''(p) = 2·(I'(p))² + 2·I(p)·I''(p) = 2·(I'(p))² - 2
  -- Since I'(p) = -Φ⁻¹(p), we get g''(p) = 2·(Φ⁻¹(p))² - 2
  have hI_pos : 0 < gaussianIsoProfile p := by
    rw [gaussianIsoProfile_of_mem_Ioo hp]
    exact stdNormalPDF_pos (stdNormalQuantile p)
  have hI_ne : gaussianIsoProfile p ≠ 0 := ne_of_gt hI_pos
  -- First derivative I'(p) = -Φ⁻¹(p)
  have hI_deriv := gaussianIsoProfile_hasDerivAt hp
  -- Second derivative I''(p) = -1/I(p)
  have hI_iterDeriv2 := gaussianIsoProfile_iteratedDeriv2 hp
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  -- First, the first derivative g'(q) = 2·I(q)·I'(q) = -2·I(q)·Φ⁻¹(q)
  have hI_diff : DifferentiableAt ℝ gaussianIsoProfile p :=
    hI_deriv.differentiableAt
  have h_sq_deriv : ∀ q ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun r => (gaussianIsoProfile r)^2)
        (2 * gaussianIsoProfile q * (-stdNormalQuantile q)) q := by
    intro q hq
    have hI_q := gaussianIsoProfile_hasDerivAt hq
    have hmul := (hI_q.mul hI_q).congr_deriv
      (by ring :
        -stdNormalQuantile q * gaussianIsoProfile q +
            gaussianIsoProfile q * -stdNormalQuantile q =
          2 * gaussianIsoProfile q * (-stdNormalQuantile q))
    exact hmul.congr_of_eventuallyEq (by
      filter_upwards with r
      change gaussianIsoProfile r ^ 2 = gaussianIsoProfile r * gaussianIsoProfile r
      ring)
  have h_deriv_eq : ∀ᶠ q in nhds p, deriv (fun r => (gaussianIsoProfile r)^2) q =
      -2 * gaussianIsoProfile q * stdNormalQuantile q := by
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with q hq
    rw [(h_sq_deriv q hq).deriv]
    ring
  have h_deriv2_eq : deriv (deriv (fun r => (gaussianIsoProfile r)^2)) p =
      deriv (fun q => -2 * gaussianIsoProfile q * stdNormalQuantile q) p :=
    Filter.EventuallyEq.deriv_eq h_deriv_eq
  rw [h_deriv2_eq]
  -- Now differentiate -2·I(q)·Φ⁻¹(q) using product rule
  have hQ_diff : DifferentiableAt ℝ stdNormalQuantile p :=
    (stdNormalQuantile_hasDerivAt hp.1 hp.2).differentiableAt
  have h_prod_deriv : deriv (fun q => -2 * gaussianIsoProfile q * stdNormalQuantile q) p =
      -2 * (deriv gaussianIsoProfile p * stdNormalQuantile p +
            gaussianIsoProfile p * deriv stdNormalQuantile p) := by
    have h_IQ : HasDerivAt (fun q => gaussianIsoProfile q * stdNormalQuantile q)
        (deriv gaussianIsoProfile p * stdNormalQuantile p +
         gaussianIsoProfile p * deriv stdNormalQuantile p) p :=
      hI_diff.hasDerivAt.mul hQ_diff.hasDerivAt
    have h_neg2_IQ : HasDerivAt (fun q => -2 * gaussianIsoProfile q * stdNormalQuantile q)
        (-2 * (deriv gaussianIsoProfile p * stdNormalQuantile p +
               gaussianIsoProfile p * deriv stdNormalQuantile p)) p := by
      exact (h_IQ.const_mul (-2)).congr_of_eventuallyEq (by
        filter_upwards with q
        ring)
    exact h_neg2_IQ.deriv
  rw [h_prod_deriv]
  -- Substitute I'(p) = -Φ⁻¹(p) and (Φ⁻¹)'(p) = 1/I(p)
  rw [hI_deriv.deriv]
  have hQ_deriv := stdNormalQuantile_hasDerivAt hp.1 hp.2
  rw [hQ_deriv.deriv]
  -- gaussianPDF01 (Φ⁻¹(p)) = I(p)
  have h_pdf_eq : gaussianPDF01 (stdNormalQuantile p) = gaussianIsoProfile p := by
    rw [gaussianIsoProfile_of_mem_Ioo hp]
    unfold gaussianPDF01 ProbabilityTheory.gaussianPDFReal stdNormalPDF
    simp only [sub_zero, NNReal.coe_one, mul_one]
  rw [h_pdf_eq]
  -- Now simplify: -2·((-Φ⁻¹(p))·Φ⁻¹(p) + I(p)·(1/I(p)))
  --             = -2·(-(Φ⁻¹(p))² + 1) = 2·(Φ⁻¹(p))² - 2
  field_simp [hI_ne]
  ring

/-! ### Initial bounds for `F_v`

`bakryLedouxF_le_of_bakryLedouxF_v_le` transfers a nonpositive `F_v` to `bakryLedouxF`.
The lemmas below show that `F_v(0,·) ≤ 0` when `Γv(0,·) ≤ 1`, and that the
Ornstein–Uhlenbeck semigroup preserves this bound.
-/

/-- If `Γv(0,·) ≤ 1`, then `F_v(0,x) = |∇v_0(x)|² - 1 ≤ 0`. -/
lemma bakryLedouxF_v_zero_nonpos (x : Fin n → ℝ)
    (hf_lip : ∀ y : Fin n → ℝ, Γv (n := n) f 0 y ≤ 1) :
    bakryLedouxF_v (n := n) f 0 x ≤ 0 := by
  simp only [bakryLedouxF_v, mul_zero, Real.exp_zero, one_mul]
  linarith [hf_lip x]

/-! ### Semigroup preservation of the initial bound -/

/-- If `Γv(0,·) ≤ 1`, then `F_v(0,·) ≤ 0` everywhere. -/
lemma bakryLedouxF_v_zero_nonpos_forall (hf_lip0 : ∀ y : Fin n → ℝ, Γv (n := n) f 0 y ≤ 1) :
    ∀ y : Fin n → ℝ, bakryLedouxF_v (n := n) f 0 y ≤ 0 := fun y =>
  bakryLedouxF_v_zero_nonpos (n := n) (f := f) y hf_lip0

/-- If `Γv(0,·) ≤ 1`, then `P_t(F_v(0,·)) ≤ 0`, since `F_v(0,·) ≤ 0` and `P_t` is a positive
operator. -/
lemma ornsteinUhlenbeck'_bakryLedouxF_v_zero_nonpos (t : ℝ) (x : Fin n → ℝ)
    (hf_lip0 : ∀ y : Fin n → ℝ, Γv (n := n) f 0 y ≤ 1) :
    ornsteinUhlenbeck' n t (bakryLedouxF_v (n := n) f 0) x ≤ 0 :=
  ornsteinUhlenbeck'_nonpos (n := n) (t := t) (x := x)
    (bakryLedouxF_v_zero_nonpos_forall (n := n) (f := f) hf_lip0)

/-- `v_t` as a function on `GaussianSpaceEuc n`: `x ↦ v_t(x.ofLp)`. -/
noncomputable abbrev v_toEuc (t : ℝ) : GaussianSpaceEuc n → ℝ :=
  fun x => v (n := n) f t x.ofLp

/-- `Γv(t,y) = carreduChampSelfEuc (v_toEuc t) (WithLp.toLp 2 y)`. -/
lemma Γv_eq_carreduChampSelfEuc_toLp (t : ℝ) (y : Fin n → ℝ) :
    Γv (n := n) f t y = carreduChampSelfEuc (v_toEuc (n := n) f t) (WithLp.toLp 2 y) := by
  -- Both sides are `∑ i, (gradient' (v f t) y i)²`
  simp only [Γv, v_toEuc, carreduChampSelfEuc, carreduChampEuc, eGrad, sq]
end BakryLedouxFSubsolution

/-! ## Integrated velocity bound via Gaussian integration by parts

This part concerns the weighted velocity
`velocity = I(u) * (-v) * Lu + Γ(u,Lu)`, with
`weight = 1 / sqrt (I(u)² + |∇u|²)`. Under the stated smoothness, range,
quantile/gradient relations and polynomial-growth assumptions, Gaussian integration
by parts gives

`∫ velocity * weight = ∫ [(1/4)*gapCoeff1*Γ(Γv) - gapCoeff2*|Hess v|²] ≤ 0`.

The `Γ₂(u)` terms cancel only after the mixed-generator integral `∫ Γ(u,Lu)` and the gap integral
`∫ bakryLedouxGap` are combined; neither has a sign by itself. -/

namespace IntegratedSubsolution

variable {n : ℕ}

/-! ### Curvature and cancellation identities

The Gaussian curvature identity gives `Γ₂(u) - Γ(u) = |Hess u|²` and hence a
nonnegative integrated curvature deficit. The velocity argument also uses Gaussian
integration by parts for `Γ(u,Lu)` and for weighted generator terms.

The sign comes from the estimate
`∫ [(1/4)*gapCoeff1*Γ(Γv) - gapCoeff2*|Hess v|²] ≤ 0`
(`cancellation_deficit_nonpos`), which
`integral_velocity_weight_eq_cancellation_deficit` identifies with the weighted velocity
integral. -/

/-- **Integrated curvature deficit is nonnegative.**

The pointwise curvature bound `Γ₂ ≥ Γ` (`carreduChamp2Euc_ge_carreduChampSelfEuc`) gives
`∫ (Γ₂(u) - Γ(u)) dγ ≥ 0` for `C³` functions `u`. -/
theorem integral_curvature_deficit_nonneg
    (u : GaussianSpaceEuc n → ℝ) (hu : ContDiff ℝ 3 u)
    (_hu_Γ2_integrable : Integrable (fun x => carreduChamp2Euc u x) (gaussianMeasureEuc n))
    (_hu_Γ_integrable : Integrable (fun x => carreduChampSelfEuc u x) (gaussianMeasureEuc n)) :
    ∫ x, (carreduChamp2Euc u x - carreduChampSelfEuc u x) ∂gaussianMeasureEuc n ≥ 0 := by
  -- By the curvature bound Γ₂ ≥ Γ pointwise, the integrand is nonnegative
  have h_pw : ∀ x, carreduChamp2Euc u x - carreduChampSelfEuc u x ≥ 0 := by
    intro x
    have h := carreduChamp2Euc_ge_carreduChampSelfEuc u hu x
    linarith
  exact MeasureTheory.integral_nonneg h_pw

/-- **Bochner identity**: Γ₂(u) - Γ(u) = |Hess u|² (pointwise).

From `carreduChamp2Euc_eq_hessNormSq_add_gamma`:
  Γ₂(u) = |Hess u|² + Γ(u)

Therefore:
  Γ₂(u) - Γ(u) = |Hess u|² ≥ 0 -/
lemma curvature_deficit_eq_hessNormSq
    (u : GaussianSpaceEuc n → ℝ) (hu : ContDiff ℝ 3 u) (x : GaussianSpaceEuc n) :
    carreduChamp2Euc u x - carreduChampSelfEuc u x = eHessNormSq u x := by
  have h := carreduChamp2Euc_eq_hessNormSq_add_gamma u hu x
  linarith

/-- **Integrated Hessian norm is nonnegative** (immediate from pointwise nonnegativity). -/
theorem integral_hessNormSq_nonneg
    (u : GaussianSpaceEuc n → ℝ)
    (_hu_integrable : Integrable (fun x => eHessNormSq u x) (gaussianMeasureEuc n)) :
    ∫ x, eHessNormSq u x ∂gaussianMeasureEuc n ≥ 0 := by
  apply MeasureTheory.integral_nonneg
  intro x
  simp only [eHessNormSq]
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- **Cancellation deficit integral is nonpositive.**

For `C²` functions `v`,
```
∫ [(1/4)·gapCoeff1·Γ(Γv) - gapCoeff2·|Hess v|²] dγ ≤ 0,
```
since the integrand is nonpositive pointwise by
`quarter_gapCoeff1_mul_gammaGamma_le_gapCoeff2_mul_hessNormSq`. By
`integral_velocity_weight_eq_cancellation_deficit` this integral equals `∫ velocity·weight`. -/
theorem cancellation_deficit_nonpos
    (v : GaussianSpaceEuc n → ℝ) (hv_smooth : ContDiff ℝ 2 v) :
    ∫ x, ((1 / 4 : ℝ) * gapCoeff1 v x * carreduChampSelfEuc (carreduChampSelfEuc v) x -
          gapCoeff2 v x * eHessNormSq v x)
        ∂gaussianMeasureEuc n ≤ 0 := by
  -- The integrand is ≤ 0 pointwise by quarter_gapCoeff1_mul_gammaGamma_le_gapCoeff2_mul_hessNormSq
  have h_pointwise : ∀ x, (1 / 4 : ℝ) * gapCoeff1 v x * carreduChampSelfEuc (carreduChampSelfEuc v) x -
      gapCoeff2 v x * eHessNormSq v x ≤ 0 := by
    intro x
    have h := quarter_gapCoeff1_mul_gammaGamma_le_gapCoeff2_mul_hessNormSq v hv_smooth x
    linarith
  exact MeasureTheory.integral_nonpos h_pointwise

/-- Pointwise bound `(1/4)·gapCoeff1·Γ(Γv) ≤ gapCoeff2·|Hess v|²` for `C²` functions `v`. -/
lemma hess_dominates_gammaGamma (v : GaussianSpaceEuc n → ℝ) (hv_smooth : ContDiff ℝ 2 v) (x : GaussianSpaceEuc n) :
    (1 / 4 : ℝ) * gapCoeff1 v x * carreduChampSelfEuc (carreduChampSelfEuc v) x ≤
      gapCoeff2 v x * eHessNormSq v x :=
  quarter_gapCoeff1_mul_gammaGamma_le_gapCoeff2_mul_hessNormSq v hv_smooth x

set_option maxHeartbeats 400000 in
/-- Polynomial growth for `ouGeneratorEuc u` when `u` has polynomial growth derivatives.
It is a separate lemma to keep the elaboration of the larger proofs within the time limit. -/
lemma ouGeneratorEuc_polyGrowth {n : ℕ} (u : GaussianSpaceEuc n → ℝ) (hu_smooth : ContDiff ℝ 3 u)
    (hu_deriv_growth : ∀ k ≤ 2, ∃ (C : ℝ) (m : ℝ), 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ k u x‖ ≤ C * (1 + ‖x‖^m)) :
    ∃ C' m' : ℝ, 0 < C' ∧ 0 ≤ m' ∧ ∀ x, ‖ouGeneratorEuc u x‖ ≤ C' * (1 + ‖x‖^m') := by
  classical
  obtain ⟨C₁, m₁, hC₁, hm₁, h1_bound⟩ := hu_deriv_growth 1 (by norm_num)
  obtain ⟨C₂, m₂, hC₂, hm₂, h2_bound⟩ := hu_deriv_growth 2 (by norm_num)
  set M : ℝ := max m₁ m₂ + 1
  have hM_ge_one : (1 : ℝ) ≤ M := by
    have hmax_nn : 0 ≤ max m₁ m₂ := le_max_of_le_left hm₁
    simpa [M] using (by linarith [hmax_nn] : (1 : ℝ) ≤ max m₁ m₂ + 1)
  have hM_nn : 0 ≤ M := le_trans (by norm_num : (0 : ℝ) ≤ 1) hM_ge_one
  set m' : ℝ := 2 * M
  have hm'_nn : 0 ≤ m' := by nlinarith [hM_nn]
  refine ⟨4 * (n + 1) * (C₁ + C₂ + 1), m', by positivity, hm'_nn, ?_⟩
  intro x
  have ht : 0 ≤ ‖x‖ := norm_nonneg x
  -- Rewrite the derivative bounds in terms of `fderiv`.
  have hDu : ‖fderiv ℝ u x‖ ≤ C₁ * (1 + ‖x‖^m₁) := by
    simpa [norm_iteratedFDeriv_one] using h1_bound x
  have hD2 : ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C₂ * (1 + ‖x‖^m₂) := by
    have hnorm : ‖iteratedFDeriv ℝ 2 u x‖ = ‖fderiv ℝ (fderiv ℝ u) x‖ := by
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    simpa [hnorm] using h2_bound x
  -- Lift both bounds to the common exponent `M`.
  have hm1_le : m₁ ≤ M := by
    have : m₁ ≤ max m₁ m₂ := le_max_left m₁ m₂
    simpa [M] using (by linarith : m₁ ≤ max m₁ m₂ + 1)
  have hm2_le : m₂ ≤ M := by
    have : m₂ ≤ max m₁ m₂ := le_max_right m₁ m₂
    simpa [M] using (by linarith : m₂ ≤ max m₁ m₂ + 1)
  have hDu_M : ‖fderiv ℝ u x‖ ≤ 2 * C₁ * (1 + ‖x‖^M) :=
    polyGrowth_lift_exponent hDu ht (le_of_lt hC₁) hm₁ hM_nn hm1_le
  have hD2_M : ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 2 * C₂ * (1 + ‖x‖^M) :=
    polyGrowth_lift_exponent hD2 ht (le_of_lt hC₂) hm₂ hM_nn hm2_le
  -- Lift `1 + ‖x‖^M` to `1 + ‖x‖^(2*M)`.
  have h_one_add_M_le : 1 + ‖x‖^M ≤ 2 * (1 + ‖x‖^(2 * M)) := by
    have : (1 + ‖x‖^M) ≤ 2 * (1 : ℝ) * (1 + ‖x‖^(2 * M)) :=
      polyGrowth_lift_exponent (a := 1 + ‖x‖^M) (C := (1 : ℝ)) (t := ‖x‖) (m₁ := M) (m := 2 * M)
        (by simp only [one_mul, le_refl])
        ht (by norm_num) hM_nn (by nlinarith [hM_nn]) (by nlinarith [hM_nn])
    simpa [mul_assoc] using this
  -- Bound the drift factor: `‖x‖ * (1 + ‖x‖^M) ≤ 2 * (1 + ‖x‖^(2*M))`.
  have h_drift : ‖x‖ * (1 + ‖x‖^M) ≤ 2 * (1 + ‖x‖^(2 * M)) := by
    have hm'_ge_one : (1 : ℝ) ≤ 2 * M := by nlinarith [hM_ge_one]
    have hx_le : ‖x‖ ≤ 1 + ‖x‖^(2 * M) :=
      rpow_le_one_add_rpow_of_exponent_ge_one (t := ‖x‖) ht hm'_ge_one
    have hxm_le : ‖x‖^(M + 1) ≤ 1 + ‖x‖^(2 * M) := by
      have h_exp : M + 1 ≤ 2 * M := by nlinarith [hM_ge_one]
      by_cases hx1 : ‖x‖ ≤ 1
      · have : ‖x‖^(M + 1) ≤ 1 := Real.rpow_le_one ht hx1 (by linarith [hM_nn])
        linarith [this, Real.rpow_nonneg ht (2 * M)]
      · have hx1' : 1 ≤ ‖x‖ := le_of_lt (lt_of_not_ge hx1)
        have : ‖x‖^(M + 1) ≤ ‖x‖^(2 * M) := Real.rpow_le_rpow_of_exponent_le hx1' h_exp
        linarith [this, Real.rpow_nonneg ht (2 * M)]
    have hx_mul : ‖x‖ * ‖x‖^M = ‖x‖^(M + 1) := by
      by_cases hx0 : ‖x‖ = 0
      · have hne : M + 1 ≠ 0 := by nlinarith [hM_ge_one]
        simp [hx0, Real.zero_rpow hne]
      · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne ht (Ne.symm hx0)
        calc ‖x‖ * ‖x‖^M
            = ‖x‖^(1 : ℝ) * ‖x‖^M := by simp [Real.rpow_one]
          _ = ‖x‖^(1 + M) := by simpa [Real.rpow_one] using (Real.rpow_add hxpos (1 : ℝ) M).symm
          _ = ‖x‖^(M + 1) := by ring_nf
    calc ‖x‖ * (1 + ‖x‖^M)
        = ‖x‖ + ‖x‖ * ‖x‖^M := by ring
      _ = ‖x‖ + ‖x‖^(M + 1) := by simp [hx_mul]
      _ ≤ (1 + ‖x‖^(2 * M)) + (1 + ‖x‖^(2 * M)) := by gcongr
      _ = 2 * (1 + ‖x‖^(2 * M)) := by ring
  -- Apply `ouGeneratorEuc_norm_le` and substitute the growth bounds.
  have hu1 : ContDiff ℝ 1 u := hu_smooth.of_le (by norm_num)
  have hu_diff : DifferentiableAt ℝ u x := (hu1.differentiable one_ne_zero).differentiableAt
  have hL := ouGeneratorEuc_norm_le u x hu_diff
  calc ‖ouGeneratorEuc u x‖
      ≤ n * ‖fderiv ℝ (fderiv ℝ u) x‖ + n * ‖x‖ * ‖fderiv ℝ u x‖ := hL
    _ ≤ n * (2 * C₂ * (1 + ‖x‖^M)) + n * ‖x‖ * (2 * C₁ * (1 + ‖x‖^M)) := by gcongr
    _ ≤ (4 * n * C₂) * (1 + ‖x‖^(2 * M)) + (4 * n * C₁) * (1 + ‖x‖^(2 * M)) := by
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        have hC1 : 0 ≤ C₁ := le_of_lt hC₁
        have hC2 : 0 ≤ C₂ := le_of_lt hC₂
        have h1' : n * (2 * C₂ * (1 + ‖x‖^M)) ≤ (4 * n * C₂) * (1 + ‖x‖^(2 * M)) := by
          have hfac : 0 ≤ n * (2 * C₂) := by positivity
          have := mul_le_mul_of_nonneg_left h_one_add_M_le hfac
          nlinarith
        have h2' : n * ‖x‖ * (2 * C₁ * (1 + ‖x‖^M)) ≤ (4 * n * C₁) * (1 + ‖x‖^(2 * M)) := by
          have hfac : 0 ≤ n * (2 * C₁) := by positivity
          have := mul_le_mul_of_nonneg_left h_drift hfac
          nlinarith
        linarith [h1', h2']
    _ ≤ (4 * (n + 1) * (C₁ + C₂ + 1)) * (1 + ‖x‖^(2 * M)) := by
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        have hcoef : 4 * n * C₂ + 4 * n * C₁ ≤ 4 * (n + 1) * (C₁ + C₂ + 1) := by
          nlinarith [hC₁.le, hC₂.le, hn]
        have hxnonneg : 0 ≤ 1 + ‖x‖^(2 * M) := by
          have := Real.rpow_nonneg (norm_nonneg x) (2 * M)
          linarith
        nlinarith [hcoef, hxnonneg]
    _ = (4 * (n + 1) * (C₁ + C₂ + 1)) * (1 + ‖x‖^m') := by simp [m']

set_option maxHeartbeats 800000 in
/-- `carreduChampEuc u (ouGeneratorEuc u)` has polynomial growth when `u` is `C⁴` and its
derivatives of order at most `3` have polynomial growth.
It is a separate lemma to keep the elaboration of the larger proofs within the time limit. -/
lemma carreduChampEuc_ouGenerator_polyGrowth {n : ℕ} (u : GaussianSpaceEuc n → ℝ)
    (hu_smooth : ContDiff ℝ 4 u)
    (hu_deriv_growth : ∀ k ≤ 3, ∃ (C : ℝ) (m : ℝ), 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ k u x‖ ≤ C * (1 + ‖x‖^m)) :
    ∃ C' m' : ℝ, 0 < C' ∧ 0 ≤ m' ∧
      ∀ x, ‖carreduChampEuc u (ouGeneratorEuc u) x‖ ≤ C' * (1 + ‖x‖^m') := by
  classical
  -- Step 1: Extract derivative bounds
  obtain ⟨C₁, m₁, hC₁, hm₁, h1_bd⟩ := hu_deriv_growth 1 (by norm_num)
  obtain ⟨C₂, m₂, hC₂, hm₂, h2_bd⟩ := hu_deriv_growth 2 (by norm_num)
  obtain ⟨C₃, m₃, hC₃, hm₃, h3_bd⟩ := hu_deriv_growth 3 (by norm_num)
  -- Step 2: Convert to fderiv bounds
  have hDu : ∀ x, ‖fderiv ℝ u x‖ ≤ C₁ * (1 + ‖x‖^m₁) := fun x => by
    simpa [norm_iteratedFDeriv_one] using h1_bd x
  have hD2 : ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C₂ * (1 + ‖x‖^m₂) := h2_bd
  have hD3 : ∀ x, ‖iteratedFDeriv ℝ 3 u x‖ ≤ C₃ * (1 + ‖x‖^m₃) := h3_bd
  -- Step 3: Set up common exponent M for ‖x‖ * ‖D²u‖ product
  set M := max (max m₁ m₂) m₃ + 2
  have hM_nn : 0 ≤ M := by
    have h1 : 0 ≤ max m₁ m₂ := le_max_of_le_left hm₁
    have h2 : 0 ≤ max (max m₁ m₂) m₃ := le_max_of_le_left h1
    simpa [M] using (by linarith : (0 : ℝ) ≤ max (max m₁ m₂) m₃ + 2)
  have hM_ge_two : (2 : ℝ) ≤ M := by
    have h : 0 ≤ max (max m₁ m₂) m₃ := le_max_of_le_left (le_max_of_le_left hm₁)
    simpa [M] using (by linarith : (2 : ℝ) ≤ max (max m₁ m₂) m₃ + 2)
  have hm1_le : m₁ ≤ M := by
    have : m₁ ≤ max m₁ m₂ := le_max_left _ _
    have : max m₁ m₂ ≤ max (max m₁ m₂) m₃ := le_max_left _ _
    simpa [M] using (by linarith : m₁ ≤ max (max m₁ m₂) m₃ + 2)
  have hm2_le : m₂ ≤ M := by
    have : m₂ ≤ max m₁ m₂ := le_max_right _ _
    have : max m₁ m₂ ≤ max (max m₁ m₂) m₃ := le_max_left _ _
    simpa [M] using (by linarith : m₂ ≤ max (max m₁ m₂) m₃ + 2)
  have hm3_le : m₃ ≤ M := by
    have : m₃ ≤ max (max m₁ m₂) m₃ := le_max_right _ _
    simpa [M] using (by linarith : m₃ ≤ max (max m₁ m₂) m₃ + 2)
  -- Step 4: Growth bound for ‖x‖ (trivially polynomial with exponent 1)
  have hx_growth : ∀ x : GaussianSpaceEuc n, ‖(‖x‖ : ℝ)‖ ≤ (1 : ℝ) * (1 + ‖x‖^(1 : ℝ)) := fun x => by
    simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), one_mul, Real.rpow_one]
    linarith [norm_nonneg x]
  -- Step 5: Product growth for ‖x‖ * ‖D²u‖
  have h_xD2_poly : ∃ Cx mx : ℝ, 0 < Cx ∧ 0 ≤ mx ∧
      ∀ x, ‖(‖x‖ : ℝ) * ‖iteratedFDeriv ℝ 2 u x‖‖ ≤ Cx * (1 + ‖x‖^mx) := by
    refine mul_polyGrowth (n := n)
      (f := fun x => (‖x‖ : ℝ)) (g := fun x => ‖iteratedFDeriv ℝ 2 u x‖)
      (C₁ := 1) (m₁ := 1) (C₂ := C₂) (m₂ := m₂)
      (by norm_num) (by norm_num) hC₂ hm₂ hx_growth (fun x => ?_)
    simpa using hD2 x
  obtain ⟨Cx, mx, hCx, hmx, hxD2⟩ := h_xD2_poly
  -- Step 6: Polynomial growth for ‖D(Lu)‖ via `fderiv_ouGeneratorEuc_bound`
  have hu3 : ContDiff ℝ 3 u := hu_smooth.of_le (by norm_num)
  have hDLu_poly : ∃ CLu mLu : ℝ, 0 < CLu ∧ 0 ≤ mLu ∧
      ∀ x, ‖fderiv ℝ (ouGeneratorEuc u) x‖ ≤ CLu * (1 + ‖x‖^mLu) := by
    set mLu : ℝ := max m₃ (max m₁ mx)
    have hmLu : 0 ≤ mLu := by
      have : 0 ≤ max m₁ mx := le_max_of_le_left hm₁
      exact le_max_of_le_left hm₃
    refine ⟨2 * ((n : ℝ)^2 * C₃ + (n : ℝ) * C₁ + (n : ℝ)^2 * Cx) + 1, mLu, by positivity, hmLu,
      fun x => ?_⟩
    have ht : 0 ≤ ‖x‖ := norm_nonneg x
    have hm3_le' : m₃ ≤ mLu := by simp [mLu]
    have hm1_le' : m₁ ≤ mLu := by
      have : m₁ ≤ max m₁ mx := le_max_left _ _
      exact le_trans this (by simp [mLu])
    have hmx_le : mx ≤ mLu := by
      have : mx ≤ max m₁ mx := le_max_right _ _
      exact le_trans this (by simp [mLu])
    have hD3_lu : ‖iteratedFDeriv ℝ 3 u x‖ ≤ 2 * C₃ * (1 + ‖x‖^mLu) :=
      polyGrowth_lift_exponent (hD3 x) ht (le_of_lt hC₃) hm₃ hmLu hm3_le'
    have hDu_lu : ‖fderiv ℝ u x‖ ≤ 2 * C₁ * (1 + ‖x‖^mLu) :=
      polyGrowth_lift_exponent (hDu x) ht (le_of_lt hC₁) hm₁ hmLu hm1_le'
    have hxD2_lu : ‖(‖x‖ : ℝ) * ‖iteratedFDeriv ℝ 2 u x‖‖ ≤ 2 * Cx * (1 + ‖x‖^mLu) :=
      polyGrowth_lift_exponent (hxD2 x) ht (le_of_lt hCx) hmx hmLu hmx_le
    have hDLu_bd := fderiv_ouGeneratorEuc_bound (n := n) u hu3 x
    have hxD2_simp :
        ‖x‖ * ‖iteratedFDeriv ℝ 2 u x‖ ≤ 2 * Cx * (1 + ‖x‖^mLu) := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg _))]
        using hxD2_lu
    calc
      ‖fderiv ℝ (ouGeneratorEuc u) x‖
          ≤ (n : ℝ)^2 * ‖iteratedFDeriv ℝ 3 u x‖ + (n : ℝ) * ‖fderiv ℝ u x‖ +
              (n : ℝ)^2 * ‖x‖ * ‖iteratedFDeriv ℝ 2 u x‖ := hDLu_bd
      _ ≤ (n : ℝ)^2 * (2 * C₃ * (1 + ‖x‖^mLu)) + (n : ℝ) * (2 * C₁ * (1 + ‖x‖^mLu)) +
            (n : ℝ)^2 * (2 * Cx * (1 + ‖x‖^mLu)) := by
            have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
            have hn2 : 0 ≤ (n : ℝ)^2 := by positivity
            have h1 :
                (n : ℝ)^2 * ‖iteratedFDeriv ℝ 3 u x‖ ≤ (n : ℝ)^2 * (2 * C₃ * (1 + ‖x‖^mLu)) :=
              mul_le_mul_of_nonneg_left hD3_lu hn2
            have h2 :
                (n : ℝ) * ‖fderiv ℝ u x‖ ≤ (n : ℝ) * (2 * C₁ * (1 + ‖x‖^mLu)) :=
              mul_le_mul_of_nonneg_left hDu_lu hn
            have h3 :
                (n : ℝ)^2 * ‖x‖ * ‖iteratedFDeriv ℝ 2 u x‖ ≤ (n : ℝ)^2 * (2 * Cx * (1 + ‖x‖^mLu)) := by
              have h3' := mul_le_mul_of_nonneg_left hxD2_simp hn2
              simpa [mul_assoc] using h3'
            nlinarith [h1, h2, h3]
      _ = 2 * ((n : ℝ)^2 * C₃ + (n : ℝ) * C₁ + (n : ℝ)^2 * Cx) * (1 + ‖x‖^mLu) := by ring
      _ ≤ (2 * ((n : ℝ)^2 * C₃ + (n : ℝ) * C₁ + (n : ℝ)^2 * Cx) + 1) * (1 + ‖x‖^mLu) := by
            have hpos : 0 ≤ (1 : ℝ) + ‖x‖^mLu := by positivity
            nlinarith
  obtain ⟨CLu, mLu, hCLu, hmLu, hDLu⟩ := hDLu_poly
  -- Step 7: Product growth for ‖Du‖ · ‖D(Lu)‖
  have h_prod_poly : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖(‖fderiv ℝ u x‖ : ℝ) * ‖fderiv ℝ (ouGeneratorEuc u) x‖‖ ≤ C * (1 + ‖x‖^m) := by
    refine mul_polyGrowth (n := n)
      (f := fun x => (‖fderiv ℝ u x‖ : ℝ))
      (g := fun x => ‖fderiv ℝ (ouGeneratorEuc u) x‖)
      (C₁ := C₁) (m₁ := m₁) (C₂ := CLu) (m₂ := mLu)
      hC₁ hm₁ hCLu hmLu (fun x => ?_) (fun x => ?_)
    · simpa using hDu x
    · simpa using hDLu x
  obtain ⟨Cprod, mprod, hCprod, hmprod, hprod_bd⟩ := h_prod_poly
  -- Step 8: Final bound via carré-du-champ inequality
  refine ⟨Cprod, mprod, hCprod, hmprod, fun x => ?_⟩
  have hu1 : ContDiff ℝ 1 u := hu_smooth.of_le (by norm_num)
  have hLu1 : ContDiff ℝ 1 (ouGeneratorEuc u) := by
    have hu3' : ContDiff ℝ (1 + 2) u := by
      change ContDiff ℝ 3 u
      exact hu_smooth.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
    exact ouGeneratorEuc_contDiff (n := n) (k := (1 : ℕ∞)) u hu3'
  have hu_diff : DifferentiableAt ℝ u x :=
    (hu1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
  have hLu_diff : DifferentiableAt ℝ (ouGeneratorEuc u) x :=
    (hLu1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
  have h_abs_le :
      |carreduChampEuc u (ouGeneratorEuc u) x| ≤
        ‖fderiv ℝ u x‖ * ‖fderiv ℝ (ouGeneratorEuc u) x‖ :=
    abs_carreduChampEuc_le_fderiv_mul (n := n) u (ouGeneratorEuc u) x hu_diff hLu_diff
  have h_prod_simp :
      ‖(‖fderiv ℝ u x‖ : ℝ) * ‖fderiv ℝ (ouGeneratorEuc u) x‖‖ =
        ‖fderiv ℝ u x‖ * ‖fderiv ℝ (ouGeneratorEuc u) x‖ := by
    simp
  have h_prod_le : ‖(‖fderiv ℝ u x‖ : ℝ) * ‖fderiv ℝ (ouGeneratorEuc u) x‖‖ ≤
      Cprod * (1 + ‖x‖^mprod) := hprod_bd x
  calc ‖carreduChampEuc u (ouGeneratorEuc u) x‖
      = |carreduChampEuc u (ouGeneratorEuc u) x| := Real.norm_eq_abs _
    _ ≤ ‖fderiv ℝ u x‖ * ‖fderiv ℝ (ouGeneratorEuc u) x‖ := h_abs_le
    _ = ‖(‖fderiv ℝ u x‖ : ℝ) * ‖fderiv ℝ (ouGeneratorEuc u) x‖‖ := by simp [h_prod_simp]
    _ ≤ Cprod * (1 + ‖x‖^mprod) := h_prod_le

/-- **The combined velocity identity.**

This is the identity used in Bobkov's argument:
```
∫ velocity·weight = ∫ Γ(u,Lu) - ∫ bakryLedouxGap
                  = -∫ Γ₂u - ∫ [gapCoeff2·|Hess|² - Γ₂u - (1/4)·gapCoeff1·Γ(Γv)]
                  = ∫ [(1/4)·gapCoeff1·Γ(Γv) - gapCoeff2·|Hess v|²]  (cancellation)
                  ≤ 0  (by cancellation_deficit_nonpos)
```

The `-Γ₂u` from `∫ Γ(u,Lu)` cancels with the `+Γ₂u` inside `∫ bakryLedouxGap`. -/
theorem integral_velocity_weight_eq_cancellation_deficit
    (u v : GaussianSpaceEuc n → ℝ) (weight : GaussianSpaceEuc n → ℝ)
    (hu_smooth : ContDiff ℝ 4 u) (hv_smooth : ContDiff ℝ 3 v)
    (hweight_smooth : ContDiff ℝ 1 weight)
    (hu_interior : ∀ x, 0 < u x ∧ u x < 1)
    (hv_eq : ∀ x, v x = stdNormalQuantile (u x))
    (h_grad_rel : ∀ x i, eGrad u x i = stdNormalPDF (v x) * eGrad v x i)
    (hweight : ∀ x, weight x = 1 / Real.sqrt ((gaussianIsoProfile (u x))^2 + (eGradNorm u x)^2))
    (hI_eq : ∀ x, gaussianIsoProfile (u x) = stdNormalPDF (v x))
    (hweight_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖weight x‖ ≤ C * (1 + ‖x‖^m))
    (hweight_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖fderiv ℝ weight x‖ ≤ C * (1 + ‖x‖^m))
    (hu_deriv_growth : ∀ k : ℕ, k ≤ 4 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖iteratedFDeriv ℝ k u x‖ ≤ C * (1 + ‖x‖^m))
    (hv_deriv_growth : ∀ k : ℕ, k ≤ 2 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖iteratedFDeriv ℝ k v x‖ ≤ C * (1 + ‖x‖^m))
    (velocity : GaussianSpaceEuc n → ℝ)
    (hvel : ∀ x, velocity x = gaussianIsoProfile (u x) * (-v x) * ouGeneratorEuc u x +
                              carreduChampEuc u (ouGeneratorEuc u) x) :
    ∫ x, velocity x * weight x ∂gaussianMeasureEuc n =
      ∫ x, ((1 / 4 : ℝ) * gapCoeff1 v x * carreduChampSelfEuc (carreduChampSelfEuc v) x -
            gapCoeff2 v x * eHessNormSq v x) ∂gaussianMeasureEuc n := by
  -- Step 1: the pointwise splitting
  -- `velocity·weight = -(weightedQuantile v)·Lu + Γ(u,Lu)·weight`.
  -- This uses the algebraic identity: I(u)·(-v)·weight = -weightedQuantile v

  -- `I(u)·weight = 1/√(1+|∇v|²)`:
  -- Proof: weight = 1/√(I²+|∇u|²) = 1/√(φ²+φ²|∇v|²) = 1/(φ·√(1+|∇v|²))
  --        So I·weight = φ/(φ·√(1+|∇v|²)) = 1/√(1+|∇v|²)

  have h_velocity_weight_split : ∀ x, velocity x * weight x =
      -(weightedQuantile v x) * ouGeneratorEuc u x +
      carreduChampEuc u (ouGeneratorEuc u) x * weight x := fun x => by
    have hvd := hvel x
    -- `I(u)·(-v)·weight = -(weightedQuantile v)`
    have h_key : gaussianIsoProfile (u x) * (-v x) * weight x = -(weightedQuantile v x) := by
      -- |∇u|² = φ(v)² · |∇v|² (from h_grad_rel)
      have hgradU_sq : (eGradNorm u x)^2 = (stdNormalPDF (v x))^2 * (∑ i, (eGrad v x i)^2) := by
        simp only [eGradNorm, sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        calc ∑ i, (eGrad u x i)^2
            = ∑ i, (stdNormalPDF (v x) * eGrad v x i)^2 := by
              congr 1; ext i; rw [h_grad_rel x i]
          _ = ∑ i, (stdNormalPDF (v x))^2 * (eGrad v x i)^2 := by
              congr 1; ext i; ring
          _ = (stdNormalPDF (v x))^2 * ∑ i, (eGrad v x i)^2 := by
              rw [← Finset.mul_sum]
      have hI_phi : gaussianIsoProfile (u x) = stdNormalPDF (v x) := hI_eq x
      have hφ_pos : stdNormalPDF (v x) > 0 := stdNormalPDF_pos (v x)
      have hφ_ne : stdNormalPDF (v x) ≠ 0 := ne_of_gt hφ_pos
      have hgradV_sq_nonneg : 0 ≤ ∑ i, (eGrad v x i)^2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      -- I² + |∇u|² = φ² · (1 + |∇v|²)
      have hsum_eq : (gaussianIsoProfile (u x))^2 + (eGradNorm u x)^2 =
          (stdNormalPDF (v x))^2 * (1 + ∑ i, (eGrad v x i)^2) := by
        rw [hI_phi, hgradU_sq]
        ring
      have h1_plus_pos : 0 < 1 + ∑ i, (eGrad v x i)^2 := by linarith
      -- weight = 1/√(I²+|∇u|²) when positive
      have hweight_x := hweight x
      simp only [weightedQuantile]
      -- √(I²+|∇u|²) = φ·√(1+|∇v|²)
      have hsqrt_eq : Real.sqrt ((gaussianIsoProfile (u x))^2 + (eGradNorm u x)^2) =
          stdNormalPDF (v x) * Real.sqrt (1 + ∑ i, (eGrad v x i)^2) := by
        rw [hsum_eq]
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hφ_pos)]
      -- Now compute: I·(-v)·weight = φ·(-v)·(1/(φ·√(1+|∇v|²))) = -v/√(1+|∇v|²) = -wQ(v)
      calc gaussianIsoProfile (u x) * (-v x) * weight x
          = gaussianIsoProfile (u x) * (-v x) *
              (1 / Real.sqrt ((gaussianIsoProfile (u x))^2 + (eGradNorm u x)^2)) := by
            rw [hweight_x]
        _ = gaussianIsoProfile (u x) * (-v x) *
              (1 / (stdNormalPDF (v x) * Real.sqrt (1 + ∑ i, (eGrad v x i)^2))) := by
            rw [hsqrt_eq]
        _ = stdNormalPDF (v x) * (-v x) *
              (1 / (stdNormalPDF (v x) * Real.sqrt (1 + ∑ i, (eGrad v x i)^2))) := by
            rw [hI_phi]
        _ = -v x / Real.sqrt (1 + ∑ i, (eGrad v x i)^2) := by
            have hsqrt_pos : 0 < Real.sqrt (1 + ∑ i, (eGrad v x i)^2) :=
              Real.sqrt_pos.mpr h1_plus_pos
            have hsqrt_ne : Real.sqrt (1 + ∑ i, (eGrad v x i)^2) ≠ 0 := ne_of_gt hsqrt_pos
            have hprod_ne : stdNormalPDF (v x) * Real.sqrt (1 + ∑ i, (eGrad v x i)^2) ≠ 0 :=
              mul_ne_zero hφ_ne hsqrt_ne
            field_simp [hprod_ne]
        _ = -(v x / Real.sqrt (1 + ∑ i, (eGrad v x i)^2)) := by ring
    calc velocity x * weight x
        = (gaussianIsoProfile (u x) * (-v x) * ouGeneratorEuc u x +
            carreduChampEuc u (ouGeneratorEuc u) x) * weight x := by rw [hvd]
      _ = gaussianIsoProfile (u x) * (-v x) * ouGeneratorEuc u x * weight x +
          carreduChampEuc u (ouGeneratorEuc u) x * weight x := by ring
      _ = gaussianIsoProfile (u x) * (-v x) * weight x * ouGeneratorEuc u x +
          carreduChampEuc u (ouGeneratorEuc u) x * weight x := by ring
      _ = -(weightedQuantile v x) * ouGeneratorEuc u x +
          carreduChampEuc u (ouGeneratorEuc u) x * weight x := by rw [h_key]

  -- Step 2: polynomial growth bounds for `u`, `v` and their derivatives.

  have hv_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖v x‖ ≤ C * (1 + ‖x‖^m) := by
    obtain ⟨C, m, hC, hm, h⟩ := hv_deriv_growth 0 (by norm_num)
    refine ⟨C, m, hC, hm, fun x => ?_⟩
    have := h x
    simp only [iteratedFDeriv_zero_eq_comp] at this
    simpa using this

  have hv_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖fderiv ℝ v x‖ ≤ C * (1 + ‖x‖^m) := by
    obtain ⟨C, m, hC, hm, h⟩ := hv_deriv_growth 1 (by norm_num)
    refine ⟨C, m, hC, hm, fun x => ?_⟩
    rw [norm_fderiv_eq_norm_iteratedFDeriv_one]
    exact h x

  have hv_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖iteratedFDeriv ℝ 2 v x‖ ≤ C * (1 + ‖x‖^m) :=
    hv_deriv_growth 2 (by norm_num)

  have hu_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖u x‖ ≤ C * (1 + ‖x‖^m) := by
    obtain ⟨C, m, hC, hm, h⟩ := hu_deriv_growth 0 (by norm_num)
    refine ⟨C, m, hC, hm, fun x => ?_⟩
    have := h x
    simp only [iteratedFDeriv_zero_eq_comp] at this
    simpa using this

  have hu_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖fderiv ℝ u x‖ ≤ C * (1 + ‖x‖^m) := by
    obtain ⟨C, m, hC, hm, h⟩ := hu_deriv_growth 1 (by norm_num)
    refine ⟨C, m, hC, hm, fun x => ?_⟩
    rw [norm_fderiv_eq_norm_iteratedFDeriv_one]
    exact h x

  have hu_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (1 + ‖x‖^m) :=
    hu_deriv_growth 2 (by norm_num)

  have hu_c2 : ContDiff ℝ 2 u := hu_smooth.of_le (by norm_num)

  -- Step 3: integration by parts for `∫ weightedQuantile v · Lu` (`weighted_velocity_ibp`).

  have h_ibp := weighted_velocity_ibp u v hv_smooth hu_c2
    hv_growth hv_grad_growth hv_hess_growth hu_growth hu_grad_growth hu_hess_growth

  -- Step 4: the integral of `Γ(u,Lu)` (`integral_carreduChampEuc_ouGenerator`).

  have h_gamma_Lu := integral_carreduChampEuc_ouGenerator u hu_smooth hu_deriv_growth

  -- Step 5: the integral of `bakryLedouxGap` (`integral_bakryLedouxGap_eq`).

  have h_gap_integral := integral_bakryLedouxGap_eq u v weight
    hu_smooth hv_smooth hweight_smooth hu_interior hv_eq h_grad_rel hweight hI_eq
    hweight_growth hweight_grad_growth hu_deriv_growth hv_deriv_growth

  -- Step 6: integrability.

  -- Integrability conditions follow from polynomial growth + Gaussian measure.
  -- The arguments parallel those in `Gaussian.Isoperimetry.Bobkov.VelocityInequality`.
  -- Ingredients: weightedQuantile is bounded, ouGeneratorEuc has polynomial growth,
  -- gapCoeff1/gapCoeff2 are bounded, all carré-du-champ terms have polynomial growth.

  have h_int_wQ_Lu : Integrable (fun x => weightedQuantile v x * ouGeneratorEuc u x)
      (gaussianMeasureEuc n) := by
    -- `weightedQuantile v` has polynomial growth: `|wQ| ≤ |v| ≤ Cv(1+‖x‖^mv)`
    have hv0 := hv_deriv_growth 0 (by norm_num)
    obtain ⟨Cv, mv, hCv, hmv, hv_bd⟩ := hv0
    have hwQ_poly : ∀ x, ‖weightedQuantile v x‖ ≤ Cv * (1 + ‖x‖^mv) := fun x => by
      calc ‖weightedQuantile v x‖ ≤ ‖v x‖ := weightedQuantile_norm_bound v x
        _ ≤ Cv * (1 + ‖x‖^mv) := by simpa [norm_iteratedFDeriv_zero] using hv_bd x
    -- `ouGeneratorEuc u` has polynomial growth (`ouGeneratorEuc_polyGrowth`)
    have hLu_poly : ∃ CLu mLu : ℝ, 0 < CLu ∧ 0 ≤ mLu ∧
        ∀ x, ‖ouGeneratorEuc u x‖ ≤ CLu * (1 + ‖x‖^mLu) :=
      ouGeneratorEuc_polyGrowth u (hu_smooth.of_le (by norm_num))
        (fun k hk => hu_deriv_growth k (Nat.le_trans hk (by norm_num)))
    obtain ⟨CLu, mLu, hCLu, hmLu, hLu_bd⟩ := hLu_poly
    have hprod := mul_polyGrowth (n := n)
      (f := fun x => weightedQuantile v x) (g := fun x => ouGeneratorEuc u x)
      (C₁ := Cv) (m₁ := mv) (C₂ := CLu) (m₂ := mLu)
      hCv hmv hCLu hmLu hwQ_poly (fun x => by simpa using hLu_bd x)
    obtain ⟨Cprod, mprod, hCprod, hmprod, hprod_bd⟩ := hprod
    -- integrability against the Gaussian measure (`polyGrowth_integrable_gaussianEuc`)
    have hu2 : ContDiff ℝ 2 u := hu_smooth.of_le (by norm_num)
    have hv2 : ContDiff ℝ 2 v := hv_smooth.of_le (by norm_num)
    have hmeas : AEStronglyMeasurable (fun x => weightedQuantile v x * ouGeneratorEuc u x)
        (gaussianMeasureEuc n) := by
      apply AEStronglyMeasurable.mul
      · exact (weightedQuantile_contDiff (n := n) v hv2).continuous.aestronglyMeasurable
      · exact ((ouGeneratorEuc_contDiff (n := n) (k := 0) u hu2).continuous).aestronglyMeasurable
    exact polyGrowth_integrable_gaussianEuc _ hmeas Cprod mprod hCprod hmprod hprod_bd

  have h_int_gamma_W : Integrable (fun x => carreduChampEuc u (ouGeneratorEuc u) x * weight x)
      (gaussianMeasureEuc n) := by
    -- polynomial growth for `Γ(u, Lu)`, bounded by `|∇u|·|∇(Lu)|`
    obtain ⟨C₁, m₁, hC₁, hm₁, h1_bd⟩ := hu_deriv_growth 1 (by norm_num)
    obtain ⟨C₂, m₂, hC₂, hm₂, h2_bd⟩ := hu_deriv_growth 2 (by norm_num)
    obtain ⟨C₃, m₃, hC₃, hm₃, h3_bd⟩ := hu_deriv_growth 3 (by norm_num)
    have hgamma_poly : ∃ Cg mg : ℝ, 0 < Cg ∧ 0 ≤ mg ∧
        ∀ x, ‖carreduChampEuc u (ouGeneratorEuc u) x‖ ≤ Cg * (1 + ‖x‖^mg) :=
      carreduChampEuc_ouGenerator_polyGrowth u hu_smooth
        (fun k hk => hu_deriv_growth k (Nat.le_trans hk (by norm_num)))
    obtain ⟨Cg, mg, hCg, hmg, hg_bd⟩ := hgamma_poly
    -- combine with the polynomial growth of `weight`
    obtain ⟨Cw, mw, hCw, hmw, hw_bd⟩ := hweight_growth
    have hprod := mul_polyGrowth (n := n)
      (f := fun x => carreduChampEuc u (ouGeneratorEuc u) x) (g := fun x => weight x)
      (C₁ := Cg) (m₁ := mg) (C₂ := Cw) (m₂ := mw)
      hCg hmg hCw hmw (fun x => by simpa using hg_bd x) hw_bd
    obtain ⟨Cprod, mprod, hCprod, hmprod, hprod_bd⟩ := hprod
    have hu3 : ContDiff ℝ 3 u := hu_smooth.of_le (by norm_num)
    have hu4' : ContDiff ℝ (2 + 2) u := by
      change ContDiff ℝ 4 u
      exact hu_smooth
    have hLu_smooth : ContDiff ℝ 2 (ouGeneratorEuc u) :=
      ouGeneratorEuc_contDiff (k := (2 : ℕ∞)) u hu4'
    have hmeas : AEStronglyMeasurable (fun x => carreduChampEuc u (ouGeneratorEuc u) x * weight x)
        (gaussianMeasureEuc n) := by
      apply AEStronglyMeasurable.mul
      · have h1 : ContDiff ℝ (0 + 1) u := by simpa using hu_smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)
        have h2 : ContDiff ℝ (0 + 1) (ouGeneratorEuc u) := by simpa using hLu_smooth.of_le (by norm_num)
        exact (carreduChampEuc_contDiff u (ouGeneratorEuc u) h1 h2).continuous.aestronglyMeasurable
      · exact hweight_smooth.continuous.aestronglyMeasurable
    exact polyGrowth_integrable_gaussianEuc _ hmeas Cprod mprod hCprod hmprod hprod_bd

  have h_int_gamma : Integrable (fun x => carreduChampEuc u (ouGeneratorEuc u) x)
      (gaussianMeasureEuc n) :=
    integrable_carreduChampEuc_ouGenerator u hu_smooth
      (fun k hk => hu_deriv_growth k (Nat.le_trans hk (by norm_num)))

  have h_int_gap : Integrable (fun x => bakryLedouxGap u v weight x) (gaussianMeasureEuc n) := by
    -- gap = Γ(u,Lu)(1-W) - Γ(wQ v, u), all terms have polynomial growth
    simp only [bakryLedouxGap]
    apply Integrable.sub
    · -- Γ(u,Lu) * (1-weight) is integrable (product of poly growth functions)
      obtain ⟨C₁, m₁, hC₁, hm₁, h1_bd⟩ := hu_deriv_growth 1 (by norm_num)
      obtain ⟨C₂, m₂, hC₂, hm₂, h2_bd⟩ := hu_deriv_growth 2 (by norm_num)
      obtain ⟨C₃, m₃, hC₃, hm₃, h3_bd⟩ := hu_deriv_growth 3 (by norm_num)
      have hgamma_poly : ∃ Cg mg : ℝ, 0 < Cg ∧ 0 ≤ mg ∧
          ∀ x, ‖carreduChampEuc u (ouGeneratorEuc u) x‖ ≤ Cg * (1 + ‖x‖^mg) :=
        carreduChampEuc_ouGenerator_polyGrowth u hu_smooth
          (fun k hk => hu_deriv_growth k (Nat.le_trans hk (by norm_num)))
      obtain ⟨Cg, mg, hCg, hmg, hg_bd⟩ := hgamma_poly
      obtain ⟨Cw, mw, hCw, hmw, hw_bd⟩ := hweight_growth
      -- (1-W) has polynomial growth: |1-W| ≤ 1 + |W| ≤ 1 + Cw(1+‖x‖^mw) ≤ (1+Cw)(1+‖x‖^mw)
      have h1mW_poly : ∀ x, ‖1 - weight x‖ ≤ (1 + Cw) * (1 + ‖x‖^mw) := fun x => by
        have h1 : ‖(1 : ℝ)‖ ≤ 1 := by simp
        have h2 : ‖weight x‖ ≤ Cw * (1 + ‖x‖^mw) := hw_bd x
        calc ‖1 - weight x‖ ≤ ‖(1 : ℝ)‖ + ‖weight x‖ := norm_sub_le 1 (weight x)
          _ ≤ 1 + Cw * (1 + ‖x‖^mw) := by linarith [h1, h2]
          _ ≤ (1 + Cw) * (1 + ‖x‖^mw) := by nlinarith [hCw, Real.rpow_nonneg (norm_nonneg x) mw]
      have hprod := mul_polyGrowth (n := n)
        (f := fun x => carreduChampEuc u (ouGeneratorEuc u) x) (g := fun x => 1 - weight x)
        (C₁ := Cg) (m₁ := mg) (C₂ := 1 + Cw) (m₂ := mw)
        hCg hmg (by linarith) hmw (fun x => by simpa using hg_bd x) h1mW_poly
      obtain ⟨Cprod, mprod, hCprod, hmprod, hprod_bd⟩ := hprod
      have hu4' : ContDiff ℝ (2 + 2) u := by
        change ContDiff ℝ 4 u
        exact hu_smooth
      have hLu_smooth : ContDiff ℝ 2 (ouGeneratorEuc u) :=
        ouGeneratorEuc_contDiff (k := (2 : ℕ∞)) u hu4'
      have hmeas : AEStronglyMeasurable (fun x => carreduChampEuc u (ouGeneratorEuc u) x * (1 - weight x))
          (gaussianMeasureEuc n) := by
        apply AEStronglyMeasurable.mul
        · have h1 : ContDiff ℝ (0 + 1) u := by simpa using hu_smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)
          have h2 : ContDiff ℝ (0 + 1) (ouGeneratorEuc u) := by simpa using hLu_smooth.of_le (by norm_num)
          exact (carreduChampEuc_contDiff u (ouGeneratorEuc u) h1 h2).continuous.aestronglyMeasurable
        · exact (aestronglyMeasurable_const.sub hweight_smooth.continuous.aestronglyMeasurable)
      exact polyGrowth_integrable_gaussianEuc _ hmeas Cprod mprod hCprod hmprod hprod_bd
    · -- Γ(wQ v, u) is integrable (polynomial growth)
      -- Γ(wQ v, u) = Σᵢ (∂ᵢ(wQ v)) * (∂ᵢu), bounded by |∇(wQ v)| * |∇u|
      have hwQ_smooth : ContDiff ℝ 1 (weightedQuantile v) :=
        weightedQuantile_contDiff (n := n) (k := 1) v hv_smooth
      obtain ⟨Cu1, mu1, hCu1, hmu1, hDu_bd⟩ := hu_deriv_growth 1 (by norm_num)
      have hDu : ∀ x, ‖fderiv ℝ u x‖ ≤ Cu1 * (1 + ‖x‖^mu1) := by
        intro x; simpa [norm_iteratedFDeriv_one] using hDu_bd x
      -- Since wQ = v/√(1+|∇v|²), DwQ has poly growth from Dv and D²v
      obtain ⟨Cv0, mv0, hCv0, hmv0, hv0_bd⟩ := hv_deriv_growth 0 (by norm_num)
      obtain ⟨Cv1, mv1, hCv1, hmv1, hv1_bd⟩ := hv_deriv_growth 1 (by norm_num)
      obtain ⟨Cv2, mv2, hCv2, hmv2, hv2_bd⟩ := hv_deriv_growth 2 (by norm_num)
      have h_poly : ∃ C' m' : ℝ, 0 < C' ∧ 0 ≤ m' ∧
          ∀ x, ‖carreduChamp_weightedQuantile_u u v x‖ ≤ C' * (1 + ‖x‖^m') := by
        -- polynomial growth of `‖fderiv (weightedQuantile v) x‖` (`weightedQuantile_grad_growth`)
        have hwQ_grad_poly : ∃ CwQ mwQ : ℝ, 0 < CwQ ∧ 0 ≤ mwQ ∧
            ∀ x, ‖fderiv ℝ (weightedQuantile v) x‖ ≤ CwQ * (1 + ‖x‖^mwQ) := by
          refine weightedQuantile_grad_growth v hv_smooth ?_ ?_ ?_
          · -- v has polynomial growth (order 0)
            exact ⟨Cv0, mv0, hCv0, hmv0, fun x => by simpa [norm_iteratedFDeriv_zero] using hv0_bd x⟩
          · -- fderiv v has polynomial growth (order 1)
            exact ⟨Cv1, mv1, hCv1, hmv1, fun x => by simpa [norm_iteratedFDeriv_one] using hv1_bd x⟩
          · -- iteratedFDeriv 2 v has polynomial growth
            exact ⟨Cv2, mv2, hCv2, hmv2, hv2_bd⟩
        obtain ⟨CwQ, mwQ, hCwQ, hmwQ, hwQ_grad_bd⟩ := hwQ_grad_poly
        -- Product growth for |∇(wQ v)| * |∇u|
        have h_prod_poly : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
            ∀ x, ‖(‖fderiv ℝ (weightedQuantile v) x‖ : ℝ) * ‖fderiv ℝ u x‖‖ ≤ C * (1 + ‖x‖^m) := by
          refine mul_polyGrowth (n := n)
            (f := fun x => (‖fderiv ℝ (weightedQuantile v) x‖ : ℝ))
            (g := fun x => ‖fderiv ℝ u x‖)
            (C₁ := CwQ) (m₁ := mwQ) (C₂ := Cu1) (m₂ := mu1)
            hCwQ hmwQ hCu1 hmu1 (fun x => ?_) (fun x => ?_)
          · simpa using hwQ_grad_bd x
          · simpa using hDu x
        obtain ⟨Cprod, mprod, hCprod, hmprod, hprod_bd⟩ := h_prod_poly
        -- Final bound via carré-du-champ inequality
        refine ⟨Cprod, mprod, hCprod, hmprod, fun x => ?_⟩
        have hu1 : ContDiff ℝ 1 u := hu_smooth.of_le (by norm_num)
        have hu_diff : DifferentiableAt ℝ u x := (hu1.differentiable one_ne_zero).differentiableAt
        have hwQ_diff : DifferentiableAt ℝ (weightedQuantile v) x :=
          (hwQ_smooth.of_le (by norm_num)).differentiable one_ne_zero |>.differentiableAt
        have h_eq : carreduChamp_weightedQuantile_u u v x = carreduChampEuc (weightedQuantile v) u x :=
          (carreduChampEuc_weightedQuantile_eq u v hv_smooth x).symm
        have h_abs_le := abs_carreduChampEuc_le_fderiv_mul (n := n) (weightedQuantile v) u x hwQ_diff hu_diff
        calc ‖carreduChamp_weightedQuantile_u u v x‖
            = ‖carreduChampEuc (weightedQuantile v) u x‖ := by rw [h_eq]
          _ = |carreduChampEuc (weightedQuantile v) u x| := Real.norm_eq_abs _
          _ ≤ ‖fderiv ℝ (weightedQuantile v) x‖ * ‖fderiv ℝ u x‖ := h_abs_le
          _ = ‖(‖fderiv ℝ (weightedQuantile v) x‖ : ℝ) * ‖fderiv ℝ u x‖‖ := by simp
          _ ≤ Cprod * (1 + ‖x‖^mprod) := hprod_bd x
      obtain ⟨C', m', hC', hm', h_bd⟩ := h_poly
      have hmeas : AEStronglyMeasurable (fun x => carreduChamp_weightedQuantile_u u v x)
          (gaussianMeasureEuc n) := by
        -- carreduChamp_weightedQuantile_u is continuous since u is C⁴ and v is C³
        have hu1 : ContDiff ℝ 1 u := hu_smooth.of_le (by norm_num)
        have hwQ1 : ContDiff ℝ 1 (weightedQuantile v) := hwQ_smooth.of_le (by norm_num)
        have h_cont : Continuous (fun x => carreduChamp_weightedQuantile_u u v x) := by
          have h_eq : (fun x => carreduChamp_weightedQuantile_u u v x) = (fun x => carreduChampEuc (weightedQuantile v) u x) := by
            ext x; exact (carreduChampEuc_weightedQuantile_eq u v hv_smooth x).symm
          rw [h_eq]
          exact (carreduChampEuc_contDiff (k := 0) (weightedQuantile v) u hwQ1 hu1).continuous
        exact h_cont.aestronglyMeasurable
      exact polyGrowth_integrable_gaussianEuc _ hmeas C' m' hC' hm' h_bd

  have h_int_gamma2 : Integrable (fun x => carreduChamp2Euc u x) (gaussianMeasureEuc n) := by
    have hu3 : ContDiff ℝ 3 u := hu_smooth.of_le (by norm_num)
    exact carreduChamp2Euc_integrable u hu3
      (hu_deriv_growth 1 (by norm_num)) (hu_deriv_growth 2 (by norm_num))

  have h_int_hess : Integrable (fun x => gapCoeff2 v x * eHessNormSq v x) (gaussianMeasureEuc n) :=
    integrable_gapCoeff2_mul_eHessNormSq v (hv_smooth.of_le (by norm_num)) hv_deriv_growth

  have h_int_gammagamma : Integrable (fun x => (1/4 : ℝ) * gapCoeff1 v x *
      carreduChampSelfEuc (carreduChampSelfEuc v) x) (gaussianMeasureEuc n) :=
    integrable_gapCoeff1_mul_gammaGamma v (hv_smooth.of_le (by norm_num)) hv_deriv_growth

  -- Step 7: identify the weighted velocity integral with the cancellation deficit.

  -- This is the integral manipulation of `Gaussian.velocity_weight_integral_eq_deficit`
  -- (in `Gaussian.Isoperimetry.Bobkov.VelocityIntegral`).

  -- Step 7.1: rewrite the integrand using `h_velocity_weight_split`
  have h1 : ∫ x, velocity x * weight x ∂gaussianMeasureEuc n =
      ∫ x, -weightedQuantile v x * ouGeneratorEuc u x +
        carreduChampEuc u (ouGeneratorEuc u) x * weight x ∂gaussianMeasureEuc n := by
    congr 1; ext x; exact h_velocity_weight_split x

  -- Step 7.2: split the integral
  have h_neg_eq : (fun x => -weightedQuantile v x * ouGeneratorEuc u x) =
      (fun x => -(weightedQuantile v x * ouGeneratorEuc u x)) := by ext x; ring
  have h_int_neg : Integrable (fun x => -weightedQuantile v x * ouGeneratorEuc u x)
      (gaussianMeasureEuc n) := by
    rw [h_neg_eq]; exact h_int_wQ_Lu.neg

  rw [h1]
  have h2 : ∫ x, -weightedQuantile v x * ouGeneratorEuc u x +
        carreduChampEuc u (ouGeneratorEuc u) x * weight x ∂gaussianMeasureEuc n =
      ∫ x, -weightedQuantile v x * ouGeneratorEuc u x ∂gaussianMeasureEuc n +
      ∫ x, carreduChampEuc u (ouGeneratorEuc u) x * weight x ∂gaussianMeasureEuc n :=
    MeasureTheory.integral_add h_int_neg h_int_gamma_W
  rw [h2]

  -- Step 7.3: `-∫ (wQ v)·Lu = ∫ Γ(wQ v, u)` by `h_ibp`
  have h3 : ∫ x, -weightedQuantile v x * ouGeneratorEuc u x ∂gaussianMeasureEuc n =
      ∫ x, carreduChamp_weightedQuantile_u u v x ∂gaussianMeasureEuc n := by
    conv_lhs => arg 2; ext x; rw [show -weightedQuantile v x * ouGeneratorEuc u x =
        -(weightedQuantile v x * ouGeneratorEuc u x) by ring]
    rw [MeasureTheory.integral_neg, h_ibp, neg_neg]
  rw [h3]

  -- Step 7.4: Gap rearrangement: Γ(wQ v, u) = Γ(u,Lu) - Γ(u,Lu)·W - gap
  have h_gap_rearrange : ∀ x, carreduChamp_weightedQuantile_u u v x =
      carreduChampEuc u (ouGeneratorEuc u) x - carreduChampEuc u (ouGeneratorEuc u) x * weight x -
        bakryLedouxGap u v weight x := fun x => by
    simp only [bakryLedouxGap]; ring

  -- Step 7.5: Split ∫ (Γ - Γ·W - gap) = ∫ Γ - ∫ Γ·W - ∫ gap
  have h_int_carreduChamp_wQ : Integrable (fun x => carreduChamp_weightedQuantile_u u v x)
      (gaussianMeasureEuc n) := by
    have heq : (fun x => carreduChamp_weightedQuantile_u u v x) =
        (fun x => carreduChampEuc u (ouGeneratorEuc u) x - carreduChampEuc u (ouGeneratorEuc u) x * weight x -
          bakryLedouxGap u v weight x) := by ext x; exact h_gap_rearrange x
    rw [heq]
    exact (h_int_gamma.sub h_int_gamma_W).sub h_int_gap

  have h4 : ∫ x, carreduChamp_weightedQuantile_u u v x ∂gaussianMeasureEuc n =
      ∫ x, carreduChampEuc u (ouGeneratorEuc u) x ∂gaussianMeasureEuc n -
      ∫ x, carreduChampEuc u (ouGeneratorEuc u) x * weight x ∂gaussianMeasureEuc n -
      ∫ x, bakryLedouxGap u v weight x ∂gaussianMeasureEuc n := by
    conv_lhs => arg 2; ext x; rw [h_gap_rearrange x]
    have hfg : ∫ x, carreduChampEuc u (ouGeneratorEuc u) x -
        carreduChampEuc u (ouGeneratorEuc u) x * weight x ∂gaussianMeasureEuc n =
        ∫ x, carreduChampEuc u (ouGeneratorEuc u) x ∂gaussianMeasureEuc n -
        ∫ x, carreduChampEuc u (ouGeneratorEuc u) x * weight x ∂gaussianMeasureEuc n :=
      MeasureTheory.integral_sub h_int_gamma h_int_gamma_W
    have h_int_fg : Integrable (fun x => carreduChampEuc u (ouGeneratorEuc u) x -
        carreduChampEuc u (ouGeneratorEuc u) x * weight x) (gaussianMeasureEuc n) :=
      h_int_gamma.sub h_int_gamma_W
    calc ∫ x, carreduChampEuc u (ouGeneratorEuc u) x -
          carreduChampEuc u (ouGeneratorEuc u) x * weight x -
          bakryLedouxGap u v weight x ∂gaussianMeasureEuc n
        = ∫ x, carreduChampEuc u (ouGeneratorEuc u) x -
          carreduChampEuc u (ouGeneratorEuc u) x * weight x ∂gaussianMeasureEuc n -
          ∫ x, bakryLedouxGap u v weight x ∂gaussianMeasureEuc n :=
            MeasureTheory.integral_sub h_int_fg h_int_gap
      _ = ∫ x, carreduChampEuc u (ouGeneratorEuc u) x ∂gaussianMeasureEuc n -
          ∫ x, carreduChampEuc u (ouGeneratorEuc u) x * weight x ∂gaussianMeasureEuc n -
          ∫ x, bakryLedouxGap u v weight x ∂gaussianMeasureEuc n := by rw [hfg]
  rw [h4]

  -- Step 7.6: Simplify to ∫ Γ(u,Lu) - ∫ gap
  have h5 : ∫ x, carreduChampEuc u (ouGeneratorEuc u) x ∂gaussianMeasureEuc n -
      ∫ x, carreduChampEuc u (ouGeneratorEuc u) x * weight x ∂gaussianMeasureEuc n -
      ∫ x, bakryLedouxGap u v weight x ∂gaussianMeasureEuc n +
      ∫ x, carreduChampEuc u (ouGeneratorEuc u) x * weight x ∂gaussianMeasureEuc n =
      ∫ x, carreduChampEuc u (ouGeneratorEuc u) x ∂gaussianMeasureEuc n -
      ∫ x, bakryLedouxGap u v weight x ∂gaussianMeasureEuc n := by ring
  rw [h5]

  rw [h_gamma_Lu, h_gap_integral]

  -- Step 7.7: the `Γ₂u` terms cancel
  have h_int_hess_gamma2 : Integrable (fun x => gapCoeff2 v x * eHessNormSq v x -
      carreduChamp2Euc u x) (gaussianMeasureEuc n) := h_int_hess.sub h_int_gamma2

  have h_split1 : ∫ x, gapCoeff2 v x * eHessNormSq v x - carreduChamp2Euc u x -
      1 / 4 * gapCoeff1 v x * carreduChampSelfEuc (carreduChampSelfEuc v) x ∂gaussianMeasureEuc n =
      ∫ x, gapCoeff2 v x * eHessNormSq v x - carreduChamp2Euc u x ∂gaussianMeasureEuc n -
      ∫ x, 1 / 4 * gapCoeff1 v x * carreduChampSelfEuc (carreduChampSelfEuc v) x ∂gaussianMeasureEuc n :=
    MeasureTheory.integral_sub h_int_hess_gamma2 h_int_gammagamma

  have h_split2 : ∫ x, gapCoeff2 v x * eHessNormSq v x - carreduChamp2Euc u x ∂gaussianMeasureEuc n =
      ∫ x, gapCoeff2 v x * eHessNormSq v x ∂gaussianMeasureEuc n -
      ∫ x, carreduChamp2Euc u x ∂gaussianMeasureEuc n :=
    MeasureTheory.integral_sub h_int_hess h_int_gamma2

  rw [h_split1, h_split2]

  -- Final algebraic cancellation
  have h_deficit_split : ∫ x, 1 / 4 * gapCoeff1 v x * carreduChampSelfEuc (carreduChampSelfEuc v) x -
      gapCoeff2 v x * eHessNormSq v x ∂gaussianMeasureEuc n =
      ∫ x, 1 / 4 * gapCoeff1 v x * carreduChampSelfEuc (carreduChampSelfEuc v) x ∂gaussianMeasureEuc n -
      ∫ x, gapCoeff2 v x * eHessNormSq v x ∂gaussianMeasureEuc n :=
    MeasureTheory.integral_sub h_int_gammagamma h_int_hess

  rw [h_deficit_split]
  ring

/-- **Velocity integral is nonpositive.** Under the hypotheses of
`integral_velocity_weight_eq_cancellation_deficit`,
`∫ velocity · weight dγ ≤ 0`.

This combines `integral_velocity_weight_eq_cancellation_deficit` with
`cancellation_deficit_nonpos`. -/
theorem integral_velocity_weight_nonpos
    (u v : GaussianSpaceEuc n → ℝ) (weight : GaussianSpaceEuc n → ℝ)
    (hu_smooth : ContDiff ℝ 4 u) (hv_smooth : ContDiff ℝ 3 v)
    (hweight_smooth : ContDiff ℝ 1 weight)
    (hu_interior : ∀ x, 0 < u x ∧ u x < 1)
    (hv_eq : ∀ x, v x = stdNormalQuantile (u x))
    (h_grad_rel : ∀ x i, eGrad u x i = stdNormalPDF (v x) * eGrad v x i)
    (hweight : ∀ x, weight x = 1 / Real.sqrt ((gaussianIsoProfile (u x))^2 + (eGradNorm u x)^2))
    (hI_eq : ∀ x, gaussianIsoProfile (u x) = stdNormalPDF (v x))
    (hweight_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖weight x‖ ≤ C * (1 + ‖x‖^m))
    (hweight_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖fderiv ℝ weight x‖ ≤ C * (1 + ‖x‖^m))
    (hu_deriv_growth : ∀ k : ℕ, k ≤ 4 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖iteratedFDeriv ℝ k u x‖ ≤ C * (1 + ‖x‖^m))
    (hv_deriv_growth : ∀ k : ℕ, k ≤ 2 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖iteratedFDeriv ℝ k v x‖ ≤ C * (1 + ‖x‖^m))
    (velocity : GaussianSpaceEuc n → ℝ)
    (hvel : ∀ x, velocity x = gaussianIsoProfile (u x) * (-v x) * ouGeneratorEuc u x +
                              carreduChampEuc u (ouGeneratorEuc u) x) :
    ∫ x, velocity x * weight x ∂gaussianMeasureEuc n ≤ 0 := by
  have hv2 : ContDiff ℝ 2 v := hv_smooth.of_le (by norm_num)
  have h_eq := integral_velocity_weight_eq_cancellation_deficit u v weight
    hu_smooth hv_smooth hweight_smooth hu_interior hv_eq h_grad_rel hweight hI_eq
    hweight_growth hweight_grad_growth hu_deriv_growth hv_deriv_growth velocity hvel
  rw [h_eq]
  exact cancellation_deficit_nonpos v hv2

end IntegratedSubsolution
end
end Gaussian.RobustBorell
