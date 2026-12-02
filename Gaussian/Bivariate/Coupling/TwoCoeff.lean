import Mathlib.Analysis.Fourier.BoundedContinuousFunctionChar
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Gaussian.Bivariate.Defs
import Gaussian.Bivariate.Coupling.CharFun

/-!
# A two-coefficient coupling of three Gaussians

If `X, Z₁, Z₂` are independent standard Gaussians and `α² ≤ 1`, `β² ≤ 1`, then the pair

`(α X + √(1-α²) Z₁, β X + √(1-β²) Z₂)`

has the law `bivariateGaussian (α*β)` (`bivariateGaussian_map_twoCoeffCoupling`). The proof
compares characteristic functions, using the closed form `charFunDual_gaussianCoupling`.

The lemma is used in the time-reversal argument for the robust Borell theorem
(`Gaussian.RobustBorell.TimeReversal.OUInnerProductHalfspace`).
-/

namespace Gaussian

open scoped Real
open _root_.MeasureTheory

noncomputable section

namespace BivariateGaussian

open Real

/-- The linear map `(x, z₁, z₂) ↦ (αx + √(1-α²)z₁, βx + √(1-β²)z₂)` from `ℝ³` to `ℝ²`: two
correlated outputs sharing the coordinate `x`, each with its own noise coordinate. -/
noncomputable def twoCoeffCoupling (α β : ℝ) :
    ℝ × (ℝ × ℝ) →L[ℝ] ℝ × ℝ where
  toFun p :=
    (α * p.1 + Real.sqrt (1 - α ^ 2) * p.2.1,
      β * p.1 + Real.sqrt (1 - β ^ 2) * p.2.2)
  map_add' := by
    rintro ⟨x, z₁, z₂⟩ ⟨x', z₁', z₂'⟩
    ext <;> dsimp <;> ring
  map_smul' := by
    rintro c ⟨x, z₁, z₂⟩
    ext <;> dsimp <;> ring
  cont := by fun_prop

@[simp]
lemma twoCoeffCoupling_apply (α β : ℝ) (x : ℝ × (ℝ × ℝ)) :
    twoCoeffCoupling α β x =
      (α * x.1 + Real.sqrt (1 - α ^ 2) * x.2.1,
        β * x.1 + Real.sqrt (1 - β ^ 2) * x.2.2) :=
  rfl

lemma measurable_twoCoeffCoupling (α β : ℝ) : Measurable (twoCoeffCoupling α β) := by
  exact (twoCoeffCoupling α β).measurable

set_option maxHeartbeats 400000 in
/-- For `α² ≤ 1` and `β² ≤ 1`, the characteristic function of the pushforward of three
independent standard Gaussians by `twoCoeffCoupling α β` is
`exp(-(L₁² + 2αβL₁L₂ + L₂²)/2)`, the same as that of `bivariateGaussian (α*β)`. -/
lemma charFunDual_twoCoeffCoupling
    (α β : ℝ) (hα : α ^ 2 ≤ 1) (hβ : β ^ 2 ≤ 1) (L : ℝ × ℝ →L[ℝ] ℝ) :
    let μ := ProbabilityTheory.gaussianReal 0 1
    let μ3 := μ.prod (μ.prod μ)
    let L₁ := L.comp (.inl ℝ ℝ ℝ) 1
    let L₂ := L.comp (.inr ℝ ℝ ℝ) 1
    charFunDual (μ3.map (twoCoeffCoupling α β)) L =
      Complex.exp (-(L₁ ^ 2 + 2 * (α * β) * L₁ * L₂ + L₂ ^ 2) / 2) := by
  intro μ μ3 L₁ L₂
  -- Change of variables through `integral_map`
  rw [MeasureTheory.charFunDual_apply]
  rw [MeasureTheory.integral_map (measurable_twoCoeffCoupling α β).aemeasurable]
  rotate_left
  ·
    have hmeas :
        Measurable fun v : ℝ × ℝ => Complex.exp (↑(L v) * Complex.I) := by
      have hLmeas : Measurable fun v : ℝ × ℝ => L v := L.continuous.measurable
      have hOfReal : Measurable fun v : ℝ × ℝ => (Complex.ofReal (L v)) :=
        Complex.measurable_ofReal.comp hLmeas
      have hmulI : Measurable fun v : ℝ × ℝ => Complex.ofReal (L v) * Complex.I :=
        hOfReal.mul measurable_const
      exact (Complex.continuous_exp.measurable.comp hmulI)
    exact hmeas.aestronglyMeasurable

  -- Split the `μ3 = μ.prod (μ.prod μ)` integral.
  rw [MeasureTheory.integral_prod]
  rotate_left
  ·
    have hmeas :
        Measurable fun p : ℝ × (ℝ × ℝ) =>
          Complex.exp (↑(L (twoCoeffCoupling α β p)) * Complex.I) := by
      have htc : Measurable (twoCoeffCoupling α β) := measurable_twoCoeffCoupling α β
      have hLmeas : Measurable fun v : ℝ × ℝ => L v := L.continuous.measurable
      have hreal : Measurable fun p : ℝ × (ℝ × ℝ) => L (twoCoeffCoupling α β p) :=
        hLmeas.comp htc
      have hOfReal : Measurable fun p : ℝ × (ℝ × ℝ) => Complex.ofReal (L (twoCoeffCoupling α β p)) :=
        Complex.measurable_ofReal.comp hreal
      have hmulI : Measurable fun p : ℝ × (ℝ × ℝ) =>
          Complex.ofReal (L (twoCoeffCoupling α β p)) * Complex.I :=
        hOfReal.mul measurable_const
      exact (Complex.continuous_exp.measurable.comp hmulI)
    refine MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall (fun _p => by simp only [Complex.norm_exp_ofReal_mul_I,
      le_refl])

  have hL_decomp : ∀ u v : ℝ, L (u, v) = L₁ * u + L₂ * v := by
    intro u v
    have hrepr : (u, v) = u • (1, (0 : ℝ)) + v • ((0 : ℝ), 1) := by
      ext <;> simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero,
        zero_add]
    have hL1 : L₁ = L (1, (0 : ℝ)) := by
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inl_apply,
        L₁]
    have hL2 : L₂ = L ((0 : ℝ), 1) := by
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inr_apply,
        L₂]
    rw [hrepr, map_add, map_smul, map_smul, hL1, hL2]
    simp only [smul_eq_mul]
    ring

  -- Rewrite the integrand into a sum of three independent Gaussian terms.
  have harg :
      ∀ x : ℝ, ∀ z : ℝ × ℝ,
        L (twoCoeffCoupling α β (x, z)) =
          (α * L₁ + β * L₂) * x +
            (Real.sqrt (1 - α ^ 2) * L₁) * z.1 +
            (Real.sqrt (1 - β ^ 2) * L₂) * z.2 := by
    intro x z
    have h1 :
        L (twoCoeffCoupling α β (x, z)) =
          L₁ * (α * x + Real.sqrt (1 - α ^ 2) * z.1) +
            L₂ * (β * x + Real.sqrt (1 - β ^ 2) * z.2) := by
      simp only [twoCoeffCoupling_apply, hL_decomp]
    calc
      L (twoCoeffCoupling α β (x, z))
          = L₁ * (α * x) + L₁ * (Real.sqrt (1 - α ^ 2) * z.1) +
              (L₂ * (β * x) + L₂ * (Real.sqrt (1 - β ^ 2) * z.2)) := by
              simpa [mul_add, add_assoc, add_left_comm, add_comm] using congrArg (fun r => r) h1
      _ = (α * L₁ + β * L₂) * x +
            (Real.sqrt (1 - α ^ 2) * L₁) * z.1 +
            (Real.sqrt (1 - β ^ 2) * L₂) * z.2 := by
            ring

  -- Split `exp(i(a+b+c))` into a product and factor integrals.
  have exp_split :
      ∀ x : ℝ, ∀ z : ℝ × ℝ,
        Complex.exp (↑(L (twoCoeffCoupling α β (x, z))) * Complex.I) =
          Complex.exp (↑((α * L₁ + β * L₂) * x) * Complex.I) *
            (Complex.exp (↑((Real.sqrt (1 - α ^ 2) * L₁) * z.1) * Complex.I) *
              Complex.exp (↑((Real.sqrt (1 - β ^ 2) * L₂) * z.2) * Complex.I)) := by
    intro x z
    rw [harg]
    set A : ℝ := (α * L₁ + β * L₂) * x
    set B : ℝ := (Real.sqrt (1 - α ^ 2) * L₁) * z.1
    set C : ℝ := (Real.sqrt (1 - β ^ 2) * L₂) * z.2
    have hABC :
        A + (B + C) = (α * L₁ + β * L₂) * x +
          (Real.sqrt (1 - α ^ 2) * L₁) * z.1 + (Real.sqrt (1 - β ^ 2) * L₂) * z.2 := by
      simp only [add_assoc, A, B, C]
    have hsplit1 :
        Complex.exp (↑(A + (B + C)) * Complex.I) =
          Complex.exp (↑A * Complex.I) * Complex.exp (↑(B + C) * Complex.I) := by
      have : (↑(A + (B + C)) : ℂ) * Complex.I =
          (↑A : ℂ) * Complex.I + (↑(B + C) : ℂ) * Complex.I := by
        simp only [Complex.ofReal_add, add_mul]
      rw [this, Complex.exp_add]
    have hsplit2 :
        Complex.exp (↑(B + C) * Complex.I) =
          Complex.exp (↑B * Complex.I) * Complex.exp (↑C * Complex.I) := by
      have : (↑(B + C) : ℂ) * Complex.I = (↑B : ℂ) * Complex.I + (↑C : ℂ) * Complex.I := by
        simp only [Complex.ofReal_add, add_mul]
      rw [this, Complex.exp_add]
    have hsplit2' :
        Complex.exp ((↑B + ↑C) * Complex.I) =
          Complex.exp (↑B * Complex.I) * Complex.exp (↑C * Complex.I) := by
      simpa [Complex.ofReal_add] using hsplit2
    calc
      Complex.exp (↑((α * L₁ + β * L₂) * x +
          (Real.sqrt (1 - α ^ 2) * L₁) * z.1 + (Real.sqrt (1 - β ^ 2) * L₂) * z.2) * Complex.I)
          = Complex.exp (↑(A + (B + C)) * Complex.I) := by
              simp only [add_assoc, Complex.ofReal_add, Complex.ofReal_mul, hABC]
      _ = Complex.exp (↑A * Complex.I) * Complex.exp (↑(B + C) * Complex.I) := hsplit1
      _ = Complex.exp (↑A * Complex.I) * (Complex.exp (↑B * Complex.I) * Complex.exp (↑C * Complex.I)) := by
              simpa [mul_assoc] using congrArg (fun w => Complex.exp (↑A * Complex.I) * w) hsplit2'
      _ = Complex.exp (↑((α * L₁ + β * L₂) * x) * Complex.I) *
            (Complex.exp (↑((Real.sqrt (1 - α ^ 2) * L₁) * z.1) * Complex.I) *
              Complex.exp (↑((Real.sqrt (1 - β ^ 2) * L₂) * z.2) * Complex.I)) := by
              simp only [Complex.ofReal_mul, Complex.ofReal_add, mul_assoc, A, B, C]

  simp_rw [exp_split]

  -- Inner integral over `μ.prod μ` splits by independence.
  have inner :
      ∫ z : ℝ × ℝ,
          (Complex.exp (↑((Real.sqrt (1 - α ^ 2) * L₁) * z.1) * Complex.I) *
              Complex.exp (↑((Real.sqrt (1 - β ^ 2) * L₂) * z.2) * Complex.I)) ∂(μ.prod μ) =
        Complex.exp (-(Real.sqrt (1 - α ^ 2) * L₁) ^ 2 / 2) *
          Complex.exp (-(Real.sqrt (1 - β ^ 2) * L₂) ^ 2 / 2) := by
    have hprod :
        ∫ z : ℝ × ℝ,
            Complex.exp (Complex.I * ((z.1 : ℂ) * (↑(Real.sqrt (1 - α ^ 2) * L₁) : ℂ))) *
              Complex.exp (Complex.I * ((z.2 : ℂ) * (↑(Real.sqrt (1 - β ^ 2) * L₂) : ℂ))) ∂(μ.prod μ) =
          (∫ z₁ : ℝ, Complex.exp (Complex.I * ((z₁ : ℂ) * (↑(Real.sqrt (1 - α ^ 2) * L₁) : ℂ))) ∂μ) *
            ∫ z₂ : ℝ, Complex.exp (Complex.I * ((z₂ : ℂ) * (↑(Real.sqrt (1 - β ^ 2) * L₂) : ℂ))) ∂μ := by
      simpa [mul_assoc] using
        (MeasureTheory.integral_prod_mul
          (f := fun z₁ : ℝ =>
            Complex.exp (Complex.I * ((z₁ : ℂ) * (↑(Real.sqrt (1 - α ^ 2) * L₁) : ℂ))))
          (g := fun z₂ : ℝ =>
            Complex.exp (Complex.I * ((z₂ : ℂ) * (↑(Real.sqrt (1 - β ^ 2) * L₂) : ℂ))))
          (μ := μ) (ν := μ))
    have hprod' :
        ∫ z : ℝ × ℝ,
            Complex.exp (↑((Real.sqrt (1 - α ^ 2) * L₁) * z.1) * Complex.I) *
              Complex.exp (↑((Real.sqrt (1 - β ^ 2) * L₂) * z.2) * Complex.I) ∂(μ.prod μ) =
          (∫ z₁ : ℝ, Complex.exp (↑((Real.sqrt (1 - α ^ 2) * L₁) * z₁) * Complex.I) ∂μ) *
            ∫ z₂ : ℝ, Complex.exp (↑((Real.sqrt (1 - β ^ 2) * L₂) * z₂) * Complex.I) ∂μ := by
      simpa [Complex.ofReal_mul, mul_assoc, mul_left_comm, mul_comm] using hprod
    rw [hprod']
    -- Evaluate each 1D characteristic function.
    have hx (c : ℝ) :
        (∫ z : ℝ, Complex.exp (↑(c * z) * Complex.I) ∂μ) = Complex.exp (-(c ^ 2 / 2)) := by
      trans MeasureTheory.charFun μ c
      · rfl
      · rw [ProbabilityTheory.charFun_gaussianReal]
        simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
          one_mul, zero_sub]
    have hx1 :
        (∫ z₁ : ℝ,
            Complex.exp (↑((Real.sqrt (1 - α ^ 2) * L₁) * z₁) * Complex.I) ∂μ) =
          Complex.exp (-((Real.sqrt (1 - α ^ 2) * L₁) ^ 2 / 2)) := by
      simpa [mul_assoc] using hx (Real.sqrt (1 - α ^ 2) * L₁)
    have hx2 :
        (∫ z₂ : ℝ,
            Complex.exp (↑((Real.sqrt (1 - β ^ 2) * L₂) * z₂) * Complex.I) ∂μ) =
          Complex.exp (-((Real.sqrt (1 - β ^ 2) * L₂) ^ 2 / 2)) := by
      simpa [mul_assoc] using hx (Real.sqrt (1 - β ^ 2) * L₂)
    rw [hx1, hx2]
    ring_nf

  -- Pull the `x`-dependent factor out of the inner integral, then use `inner`.
  let outerF : ℝ → ℂ := fun x =>
    Complex.exp (↑((α * L₁ + β * L₂) * x) * Complex.I)
  let innerF : ℝ × ℝ → ℂ := fun z =>
    Complex.exp (↑((Real.sqrt (1 - α ^ 2) * L₁) * z.1) * Complex.I) *
      Complex.exp (↑((Real.sqrt (1 - β ^ 2) * L₂) * z.2) * Complex.I)

  have hpull_inner :
      (∫ x : ℝ, ∫ z : ℝ × ℝ, outerF x * innerF z ∂(μ.prod μ) ∂μ) =
        ∫ x : ℝ, outerF x * (∫ z : ℝ × ℝ, innerF z ∂(μ.prod μ)) ∂μ := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with x
    simpa using
      (MeasureTheory.integral_const_mul (μ := μ.prod μ) (r := outerF x) (f := innerF))

  have hinnerF :
      (∫ z : ℝ × ℝ, innerF z ∂(μ.prod μ)) =
        Complex.exp (-(Real.sqrt (1 - α ^ 2) * L₁) ^ 2 / 2) *
          Complex.exp (-(Real.sqrt (1 - β ^ 2) * L₂) ^ 2 / 2) := by
    simpa [innerF] using inner
  -- outer characteristic function
  have outer :
      ∫ x : ℝ, outerF x ∂μ = Complex.exp (-((α * L₁ + β * L₂) ^ 2 / 2)) := by
    trans MeasureTheory.charFun μ (α * L₁ + β * L₂)
    · rfl
    ·
      rw [ProbabilityTheory.charFun_gaussianReal]
      norm_num

  -- Apply the two factorings and evaluate the outer integral.
  have hfact :
      (∫ x : ℝ, ∫ z : ℝ × ℝ, outerF x * innerF z ∂(μ.prod μ) ∂μ) =
        (∫ x : ℝ, outerF x ∂μ) *
          (Complex.exp (-(Real.sqrt (1 - α ^ 2) * L₁) ^ 2 / 2) *
            Complex.exp (-(Real.sqrt (1 - β ^ 2) * L₂) ^ 2 / 2)) := by
    calc
      (∫ x : ℝ, ∫ z : ℝ × ℝ, outerF x * innerF z ∂(μ.prod μ) ∂μ)
          = ∫ x : ℝ, outerF x * (∫ z : ℝ × ℝ, innerF z ∂(μ.prod μ)) ∂μ := hpull_inner
      _ = ∫ x : ℝ, outerF x *
            (Complex.exp (-(Real.sqrt (1 - α ^ 2) * L₁) ^ 2 / 2) *
              Complex.exp (-(Real.sqrt (1 - β ^ 2) * L₂) ^ 2 / 2)) ∂μ := by
            simp [hinnerF]
      _ =
          (∫ x : ℝ, outerF x ∂μ) *
            (Complex.exp (-(Real.sqrt (1 - α ^ 2) * L₁) ^ 2 / 2) *
              Complex.exp (-(Real.sqrt (1 - β ^ 2) * L₂) ^ 2 / 2)) := by
            simpa using (MeasureTheory.integral_mul_const
              (μ := μ)
              (r :=
                (Complex.exp (-(Real.sqrt (1 - α ^ 2) * L₁) ^ 2 / 2) *
                  Complex.exp (-(Real.sqrt (1 - β ^ 2) * L₂) ^ 2 / 2)))
              (f := outerF))

  have hLHS_rw :
      (∫ x : ℝ,
          ∫ z : ℝ × ℝ,
            Complex.exp (↑((α * L₁ + β * L₂) * x) * Complex.I) *
                (Complex.exp (↑(Real.sqrt (1 - α ^ 2) * L₁ * z.1) * Complex.I) *
                  Complex.exp (↑(Real.sqrt (1 - β ^ 2) * L₂ * z.2) * Complex.I))
              ∂(μ.prod μ) ∂μ) =
        ∫ x : ℝ, ∫ z : ℝ × ℝ, outerF x * innerF z ∂(μ.prod μ) ∂μ := by
    rfl

  rw [hLHS_rw, hfact, outer]

  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hsqα : (Real.sqrt (1 - α ^ 2)) ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by linarith)
  have hsqβ : (Real.sqrt (1 - β ^ 2)) ^ 2 = 1 - β ^ 2 := Real.sq_sqrt (by linarith)
  have hsqαc : (↑(Real.sqrt (1 - α ^ 2)) : ℂ) ^ 2 = (↑1 - ↑(α ^ 2) : ℂ) := by
    exact_mod_cast hsqα
  have hsqβc : (↑(Real.sqrt (1 - β ^ 2)) : ℂ) ^ 2 = (↑1 - ↑(β ^ 2) : ℂ) := by
    exact_mod_cast hsqβ
  simp only [mul_pow, hsqαc, Complex.ofReal_pow, hsqβc, neg_add_rev]
  ring_nf

/-- For `α² ≤ 1` and `β² ≤ 1`, the pushforward of three independent standard Gaussians by
`twoCoeffCoupling α β` is `bivariateGaussian (α*β)`. -/
theorem bivariateGaussian_map_twoCoeffCoupling
    (α β : ℝ) (hα : α ^ 2 ≤ 1) (hβ : β ^ 2 ≤ 1) :
    let μ := ProbabilityTheory.gaussianReal 0 1
    let μ3 := μ.prod (μ.prod μ)
    μ3.map (twoCoeffCoupling α β) = bivariateGaussian (α * β) := by
  intro μ μ3
  -- identify both measures by characteristic functions
  apply MeasureTheory.Measure.ext_of_charFunDual
  ext L
  have hρ : (α * β) ^ 2 ≤ 1 := by
    have : (α * β) ^ 2 = (α ^ 2) * (β ^ 2) := by ring
    have hα0 : 0 ≤ α ^ 2 := sq_nonneg α
    have hβ0 : 0 ≤ β ^ 2 := sq_nonneg β
    have hmul : (α ^ 2) * (β ^ 2) ≤ 1 * 1 := by
      exact mul_le_mul hα hβ hβ0 (by linarith)
    simpa [this] using hmul
  -- `bivariateGaussian` is the pushforward by `gaussianCoupling`, whose characteristic function
  -- is given in closed form by `charFunDual_gaussianCoupling`.
  have h1 :
      charFunDual (μ3.map (twoCoeffCoupling α β)) L =
        Complex.exp (-( (L.comp (.inl ℝ ℝ ℝ) 1) ^ 2 +
          2 * (α * β) * (L.comp (.inl ℝ ℝ ℝ) 1) * (L.comp (.inr ℝ ℝ ℝ) 1) +
          (L.comp (.inr ℝ ℝ ℝ) 1) ^ 2) / 2) := by
    simpa using (charFunDual_twoCoeffCoupling (α := α) (β := β) (hα := hα) (hβ := hβ) (L := L))
  have h2 :
      charFunDual (bivariateGaussian (α * β)) L =
        Complex.exp (-( (L.comp (.inl ℝ ℝ ℝ) 1) ^ 2 +
          2 * (α * β) * (L.comp (.inl ℝ ℝ ℝ) 1) * (L.comp (.inr ℝ ℝ ℝ) 1) +
          (L.comp (.inr ℝ ℝ ℝ) 1) ^ 2) / 2) := by
    simpa [bivariateGaussian] using
      (charFunDual_gaussianCoupling (ρ := α * β) (hρ := hρ) (L := L))
  simp only [h1, ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, neg_add_rev, h2]

end BivariateGaussian

end

end Gaussian
