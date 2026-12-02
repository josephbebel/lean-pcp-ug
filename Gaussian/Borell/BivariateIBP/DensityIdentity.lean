import Gaussian.OU.Differentiation.Block
import Gaussian.CDF.Derivatives
import Gaussian.Bivariate.LogConcavity
import Gaussian.Calculus.Gradient.Basic

/-!
# Density identities for the derivative of `R_t`

Algebraic and differential identities used to combine the two integration-by-parts terms in
the proof of Lemma 2.2 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*:
the gradient of `x ↦ Φ((w - ρ v(x))/σ)`, the symmetric factorization
`φ((w - ρv)/σ) φ(v) = φ((v - ρw)/σ) φ(w) = (2π)⁻¹ exp(-(v² + w² - 2ρvw)/(2(1 - ρ²)))`, and the
identity `⟨a - b, a⟩ - ⟨a - b, b⟩ = |a - b|²`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-- `gaussianPDF01` and `stdNormalPDF` are the same function, the standard normal density. -/
lemma gaussianPDF01_eq_stdNormalPDF (x : ℝ) : gaussianPDF01 x = stdNormalPDF x := by
  unfold gaussianPDF01 ProbabilityTheory.gaussianPDFReal stdNormalPDF
  simp only [sub_zero, NNReal.coe_one, mul_one]

/-- The gradient of the conditional CDF `x ↦ Φ((w(y) - ρ v(x))/σ)`, `σ = √(1 - ρ²)`, is
`-(ρ/σ) · φ((w(y) - ρ v(x))/σ) · ∇v(x)`.

With `v = v_t = Φ⁻¹ ∘ P_t f` and `w = w_t`, this is the gradient that appears when integrating
by parts in the first term of `dR_t/dt`. -/
lemma gradient_conditionalCDF {n : ℕ} (v w : (Fin n → ℝ) → ℝ) (ρ : ℝ) (x y : Fin n → ℝ)
    (hρ : |ρ| < 1)
    (hv_diff : DifferentiableAt ℝ v x) :
    let σ := Real.sqrt (1 - ρ^2)
    gradient' (fun x' => stdNormalCDF ((w y - ρ * v x') / σ)) x =
      fun i => -(ρ / σ) * stdNormalPDF ((w y - ρ * v x) / σ) * gradient' v x i := by
  intro σ
  ext i
  -- σ is positive (since |ρ| < 1)
  have hσ_pos : 0 < σ := by
    apply Real.sqrt_pos_of_pos
    have h := abs_lt.mp hρ
    nlinarith [sq_abs ρ]
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos
  -- Define the inner function h(x') = (w y - ρ * v x') / σ
  let h : (Fin n → ℝ) → ℝ := fun x' => (w y - ρ * v x') / σ
  -- h is differentiable at x (since v is)
  have hv_diff_const_mul : DifferentiableAt ℝ (fun x' => ρ * v x') x :=
    DifferentiableAt.const_mul hv_diff ρ
  have h_sub_diff : DifferentiableAt ℝ (fun x' => w y - ρ * v x') x :=
    (differentiableAt_const _).sub hv_diff_const_mul
  have h_diff : DifferentiableAt ℝ h x := by
    -- h x' = (w y - ρ * v x') / σ = σ⁻¹ * (w y - ρ * v x')
    show DifferentiableAt ℝ (fun x' => (w y - ρ * v x') / σ) x
    rw [show (fun x' => (w y - ρ * v x') / σ) = fun x' => σ⁻¹ * (w y - ρ * v x') by ext x'; ring]
    exact DifferentiableAt.const_mul h_sub_diff σ⁻¹
  -- The composition Φ ∘ h is differentiable
  have hcomp_diff : DifferentiableAt ℝ (fun x' => stdNormalCDF (h x')) x := by
    apply DifferentiableAt.comp
    · exact (stdNormalCDF_hasDerivAt (h x)).differentiableAt
    · exact h_diff
  -- Use gradient_eq_fderiv to convert gradient to fderiv
  rw [gradient_eq_fderiv i hcomp_diff, gradient_eq_fderiv i hv_diff]
  -- The composition has derivative: fderiv (Φ ∘ h) = Φ'(h(x)) • fderiv h
  have h_cdf_deriv : HasDerivAt stdNormalCDF (gaussianPDF01 (h x)) (h x) :=
    stdNormalCDF_hasDerivAt (h x)
  have h_chain : fderiv ℝ (fun x' => stdNormalCDF (h x')) x =
      gaussianPDF01 (h x) • fderiv ℝ h x := by
    have := h_cdf_deriv.comp_hasFDerivAt x h_diff.hasFDerivAt
    exact this.fderiv
  rw [h_chain]
  simp only [smul_apply, smul_eq_mul]
  -- Now compute fderiv ℝ h x (Pi.single i 1) = -ρ/σ * fderiv ℝ v x (Pi.single i 1)
  have h_fderiv_h : fderiv ℝ h x (Pi.single i (1 : ℝ)) = -(ρ / σ) * fderiv ℝ v x (Pi.single i (1 : ℝ)) := by
    -- h x' = (w y - ρ * v x') / σ = σ⁻¹ * (w y - ρ * v x')
    simp only [h]
    have h_as_smul : (fun x' => (w y - ρ * v x') / σ) = (fun x' => σ⁻¹ * (w y - ρ * v x')) := by
      ext x'; ring
    rw [h_as_smul, fderiv_const_mul h_sub_diff]
    simp only [smul_apply, smul_eq_mul]
    have h_sub_eq : (fun x' => w y - ρ * v x') = (fun _ => w y) - (fun x' => ρ * v x') := by
      ext x'; simp only [Pi.sub_apply]
    rw [h_sub_eq, fderiv_sub (differentiableAt_const _) hv_diff_const_mul]
    simp only [sub_apply]
    have h_const_fderiv : fderiv ℝ (fun _ : Fin n → ℝ => w y) x = 0 := by
      have : (fun _ : Fin n → ℝ => w y) = Function.const (Fin n → ℝ) (w y) := rfl
      simp only [this, fderiv_const, Pi.zero_apply]
    rw [h_const_fderiv, fderiv_const_mul hv_diff]
    simp only [zero_apply, smul_apply, smul_eq_mul,
               zero_sub, neg_mul, div_eq_mul_inv]
    ring
  rw [h_fderiv_h]
  -- Simplify using gaussianPDF01 = stdNormalPDF
  rw [gaussianPDF01_eq_stdNormalPDF]
  ring

/-- Density identity: φ((w - ρv)/σ) · φ(v) = (2π)⁻¹ exp(-Q(v,w)),
where σ = √(1-ρ²) and Q(v,w) = (v² + w² - 2ρvw) / (2(1-ρ²)). Since `Q` is symmetric, the
same value is `φ((v - ρw)/σ) · φ(w)` (`bivariate_density_identity_symm`). -/
lemma bivariate_density_identity (v w ρ : ℝ) (hρ : |ρ| < 1) :
    let σ := Real.sqrt (1 - ρ^2)
    stdNormalPDF ((w - ρ * v) / σ) * stdNormalPDF v =
      (2 * Real.pi)⁻¹ * Real.exp (-((v^2 + w^2 - 2*ρ*v*w) / (2*(1 - ρ^2)))) := by
  intro σ
  simp only [stdNormalPDF]
  -- Combine the (√(2π))⁻¹ factors to get (2π)⁻¹
  have hπ_pos : 0 < 2 * Real.pi := by positivity
  have h2π_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos_of_pos hπ_pos
  have h_inv_mul : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
    rw [← mul_inv]
    congr 1
    rw [← Real.sqrt_mul (le_of_lt hπ_pos)]
    have h_sq : 2 * Real.pi * (2 * Real.pi) = (2 * Real.pi) ^ 2 := by ring
    rw [h_sq, Real.sqrt_sq (le_of_lt hπ_pos)]
  -- Combine the exponentials
  have h_exp_mul : ∀ a b : ℝ, Real.exp a * Real.exp b = Real.exp (a + b) := fun a b => (Real.exp_add a b).symm
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((w - ρ * v) / σ) ^ 2 / 2) *
       ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(v ^ 2) / 2))
      = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.exp (-((w - ρ * v) / σ) ^ 2 / 2) * Real.exp (-(v ^ 2) / 2)) := by ring
    _ = (2 * Real.pi)⁻¹ * Real.exp (-((w - ρ * v) / σ) ^ 2 / 2 + (-(v ^ 2) / 2)) := by
        rw [h_inv_mul, h_exp_mul]
    _ = (2 * Real.pi)⁻¹ * Real.exp (-(((w - ρ * v) / σ) ^ 2 + v ^ 2) / 2) := by
        congr 2; ring
    _ = (2 * Real.pi)⁻¹ * Real.exp (-((v ^ 2 + w ^ 2 - 2 * ρ * v * w) / (2 * (1 - ρ ^ 2)))) := by
        congr 2
        -- ((w - ρv)/σ)² + v² = (v² + w² - 2ρvw) / (1 - ρ²)
        -- σ² = 1 - ρ²
        have hσ_sq : σ ^ 2 = 1 - ρ ^ 2 := by
          simp only [σ]
          have h_nonneg : 0 ≤ 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, (abs_lt.mp hρ).1, (abs_lt.mp hρ).2]
          exact Real.sq_sqrt h_nonneg
        have hσ_ne : σ ≠ 0 := by
          simp only [σ]
          apply ne_of_gt
          apply Real.sqrt_pos_of_pos
          nlinarith [sq_abs ρ, (abs_lt.mp hρ).1, (abs_lt.mp hρ).2]
        have h1_sub_ρ2_ne : 1 - ρ ^ 2 ≠ 0 := by
          nlinarith [sq_abs ρ, (abs_lt.mp hρ).1, (abs_lt.mp hρ).2]
        field_simp [hσ_ne, h1_sub_ρ2_ne]
        rw [hσ_sq]
        ring

/-- Symmetry of the density identity:
`φ((v - ρw)/σ) · φ(w) = φ((w - ρv)/σ) · φ(v)`. -/
lemma bivariate_density_identity_symm (v w ρ : ℝ) (hρ : |ρ| < 1) :
    let σ := Real.sqrt (1 - ρ^2)
    stdNormalPDF ((v - ρ * w) / σ) * stdNormalPDF w =
      stdNormalPDF ((w - ρ * v) / σ) * stdNormalPDF v := by
  intro σ
  -- Both sides equal (2π)⁻¹ exp(-Q(v,w)) by bivariate_density_identity
  have h1 := bivariate_density_identity w v ρ hρ
  have h2 := bivariate_density_identity v w ρ hρ
  simp only at h1 h2
  simp only [σ]
  rw [h1, h2]
  -- The quadratic forms Q(v,w) and Q(w,v) are equal
  congr 2
  ring

/-- For vectors `a` and `b`,
  `⟨a - b, a⟩ - ⟨a - b, b⟩ = ∑ i, (a i - b i)²`,
with the Euclidean inner product written as a sum.

This combines the two integration-by-parts terms in the derivative of `R_t`. -/
lemma inner_sub_sub_eq_norm_sq {n : ℕ} (a b : Fin n → ℝ) :
    (∑ i, (a i - b i) * a i) - (∑ i, (a i - b i) * b i) = ∑ i, (a i - b i)^2 := by
  simp only [← Finset.sum_sub_distrib]
  congr 1
  ext i
  ring

/-- The squared Euclidean norm `∑ i, (v i)²` of `v : Fin n → ℝ`.

The default norm on `Fin n → ℝ` is the sup norm, so this is defined separately. -/
noncomputable def finL2NormSq {n : ℕ} (v : Fin n → ℝ) : ℝ := ∑ i, (v i)^2

/-- `finL2NormSq` is nonnegative. -/
lemma finL2NormSq_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ finL2NormSq v :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (v i))

/-- `finL2NormSq (v - w) = ∑ i, (v i - w i)²`. -/
lemma finL2NormSq_sub {n : ℕ} (v w : Fin n → ℝ) :
    finL2NormSq (v - w) = ∑ i, (v i - w i)^2 := by
  simp only [finL2NormSq, Pi.sub_apply]

/-- `⟨a - b, a⟩ - ⟨a - b, b⟩ = finL2NormSq (a - b)`. -/
lemma inner_sub_eq_finL2NormSq {n : ℕ} (a b : Fin n → ℝ) :
    (∑ i, (a i - b i) * a i) - (∑ i, (a i - b i) * b i) = finL2NormSq (a - b) := by
  rw [finL2NormSq_sub, inner_sub_sub_eq_norm_sq]



end Gaussian
