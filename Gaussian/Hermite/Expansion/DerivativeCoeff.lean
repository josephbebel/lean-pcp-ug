import Gaussian.IBP.PolyGrowth.Arithmetic
import Gaussian.IBP.PolyGrowth.SectionBounds
import Gaussian.IBP.PolyGrowth.OneDim
import Gaussian.IBP.PolyGrowth.Coordinate
import Gaussian.Hermite.Expansion.Parseval
import Gaussian.Hermite.Multi.CoordMul
import Gaussian.Hermite.Multi.Gradient
import Gaussian.Calculus.Gradient.Bridge
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
open Finset

/-!
# Hermite coefficients of derivatives via Gaussian integration by parts

The two coefficient identities assumed by `poincare_gradient_correlated` (the two-function
Poincaré inequality of the robust Borell argument):

* the degree-1 Hermite coefficient is the expected gradient:
  `expectedGradient f i = hermiteCoeff f (unitMultiIndex i)`
  (`expectedGradient_eq_hermiteCoeff_unitMultiIndex`);
* the Hermite coefficients of `∂ᵢf` are the shifted coefficients of `f`:
  `hermiteCoeff (fun x => gradient' f x i) α = √(α i + 1) * hermiteCoeff f (addUnit α i)`
  (`hermiteCoeff_gradient_eq_sqrt_mul_hermiteCoeff_addUnit`).

Both follow from the multivariate Gaussian integration-by-parts identity
`𝔼[xᵢ g(x)] = 𝔼[∂ᵢg(x)]` for `C¹` functions `g` such that `g` and `fderiv g` have polynomial
growth (`Gaussian.gaussianIBP_poly`).
-/

namespace Gaussian
namespace Hermite

open scoped BigOperators
open BigOperators Real MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "μg" => (gaussianPi n)

/-! ## Smoothness of Hermite polynomials -/

lemma contDiff_hermiteMulti (α : Fin n → ℕ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (fun x : Fin n → ℝ => hermiteMulti (n := n) α x) := by
  classical
  -- Each factor `x ↦ hermite (α i)` is smooth, so their finite product is smooth.
  have hfactor :
      ∀ i : Fin n,
        ContDiff ℝ k (fun x : Fin n → ℝ => (Polynomial.hermite (α i)).aeval (x i)) := by
    intro i
    -- `x ↦ x i` is linear hence smooth.
    have hproj : ContDiff ℝ k (fun x : Fin n → ℝ => x i) := by
      change ContDiff ℝ k
        (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i))
      exact ContinuousLinearMap.contDiff (n := k)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)
    -- Compose the smooth polynomial with the smooth projection.
    simpa [Function.comp_def] using
      (Polynomial.contDiff_aeval (R := ℤ) (𝕜 := ℝ) (Polynomial.hermite (α i)) k).comp hproj
  -- Now take the product over `i`.
  have hprod :
      ContDiff ℝ k (fun x : Fin n → ℝ => ∏ i : Fin n, (Polynomial.hermite (α i)).aeval (x i)) := by
    simpa using
      (contDiff_prod (t := (Finset.univ : Finset (Fin n)))
        (f := fun i : Fin n => fun x : Fin n → ℝ => (Polynomial.hermite (α i)).aeval (x i))
        (by
          intro i hi
          simpa using hfactor i))
  simpa [hermiteMulti] using hprod

/-! ## Degree-1 coefficient equals expected gradient -/

/-- The degree-1 Hermite coefficient of `f` in direction `i` is `𝔼[∂ᵢf]`, for `f ∈ C¹` with `f`
and `fderiv f` of polynomial growth. -/
lemma expectedGradient_eq_hermiteCoeff_unitMultiIndex
    (f : (Fin n → ℝ) → ℝ) (i : Fin n)
    (hf_smooth : ContDiff ℝ 1 f)
    (hf_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖ ^ m))
    (hf_fderiv_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖ ^ m)) :
    expectedGradient (n := n) f i = hermiteCoeff (n := n) f (unitMultiIndex (n := n) i) := by
  classical
  -- Gaussian integration by parts: `∫ xᵢ f = ∫ ∂ᵢf`.
  have hf_diff : Differentiable ℝ f := hf_smooth.differentiable_one
  have hIBP :
      (let γn := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
        ∫ x, x i * f x ∂γn = ∫ x, gradient' f x i ∂γn) := by
    simpa using (Gaussian.gaussianIBP_poly (g := f) (i := i) hf_diff hf_growth hf_fderiv_growth)
  -- Convert to `μg` and simplify the coefficient at `e_i` using `hermiteMulti_unitMultiIndex`.
  have hIBP' : ∫ x, x i * f x ∂μg = ∫ x, gradient' f x i ∂μg := by
    change
      (∫ x, x i * f x ∂Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) =
        ∫ x, gradient' f x i ∂Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    simpa using hIBP
  have hden :
      (∏ j : Fin n, Real.sqrt ((unitMultiIndex (n := n) i j).factorial : ℝ)) = 1 := by
    classical
    have hsqrt : ∀ j : Fin n, Real.sqrt ((unitMultiIndex (n := n) i j).factorial : ℝ) = 1 := by
      intro j
      by_cases hij : i = j
      · subst hij
        simp [unitMultiIndex]
      · simp [unitMultiIndex, hij]
    simp [hsqrt]
  have hcoeff :
      hermiteCoeff (n := n) f (unitMultiIndex (n := n) i) = ∫ x, f x * x i ∂μg := by
    unfold hermiteCoeff
    -- `H_{e_i}(x) = x_i` and its normalization denominator is 1.
    simp [hermiteMulti_unitMultiIndex (n := n) i, hden]
  calc
    expectedGradient (n := n) f i = ∫ x, gradient' f x i ∂μg := rfl
    _ = ∫ x, x i * f x ∂μg := by simp [hIBP']
    _ = ∫ x, f x * x i ∂μg := by simp [mul_comm]
    _ = hermiteCoeff (n := n) f (unitMultiIndex (n := n) i) := by simp [hcoeff]

/-! ## Derivative coefficients are shifted coefficients -/

/-- The Hermite coefficients of `∂ᵢf` are shifted coefficients of `f`:
`hermiteCoeff (∂ᵢf) α = √(αᵢ + 1) · hermiteCoeff f (α + eᵢ)`, for `f ∈ C¹` with `f, ∂ᵢf ∈ L²(γⁿ)`
and such that `f · H_α` and its derivative have polynomial growth. -/
lemma hermiteCoeff_gradient_eq_sqrt_mul_hermiteCoeff_addUnit
    (f : (Fin n → ℝ) → ℝ) (i : Fin n) (α : Fin n → ℕ)
    (hf_L2 : MemLp f 2 μg)
    (hgrad_L2 : MemLp (fun x => gradient' f x i) 2 μg)
    (hf_smooth : ContDiff ℝ 1 f)
    -- Growth assumptions for applying `gaussianIBP_poly` to `x ↦ f x * H_α x`.
    (hprod_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x,
        ‖f x * hermiteMulti (n := n) α x‖ ≤ C * (1 + ‖x‖ ^ m))
    (hprod_fderiv_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x,
        ‖fderiv ℝ (fun z : Fin n → ℝ => f z * hermiteMulti (n := n) α z) x‖ ≤
          C * (1 + ‖x‖ ^ m)) :
    hermiteCoeff (n := n) (fun x => gradient' f x i) α =
      Real.sqrt (α i + 1 : ℝ) * hermiteCoeff (n := n) f (addUnit (n := n) α i) := by
  classical
  -- Abbreviations for the Hermite factor and the product.
  let Hα : (Fin n → ℝ) → ℝ := fun x => hermiteMulti (n := n) α x
  let g : (Fin n → ℝ) → ℝ := fun x => f x * Hα x

  have hH_smooth : ContDiff ℝ 1 Hα := by
    simpa only [Hα] using (contDiff_hermiteMulti (n := n) α (1 : WithTop ℕ∞))
  have hg_smooth : ContDiff ℝ 1 g := by
    simpa only [g, Hα] using hf_smooth.mul hH_smooth
  have hg_diff : Differentiable ℝ g := hg_smooth.differentiable_one

  -- Apply polynomial-growth IBP to the product function `g`.
  have hIBP :
      (let γn := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
        ∫ x, x i * g x ∂γn = ∫ x, gradient' g x i ∂γn) := by
    simpa only using
      (Gaussian.gaussianIBP_poly (g := g) (i := i) hg_diff hprod_growth hprod_fderiv_growth)
  have hIBP' : ∫ x, x i * g x ∂μg = ∫ x, gradient' g x i ∂μg := by
    change
      (∫ x, x i * g x ∂Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) =
        ∫ x, gradient' g x i ∂Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    simpa only using hIBP

  -- Product rule for the coordinate derivative of `g = f * Hα`.
  have hgrad_g : ∀ x : Fin n → ℝ,
      gradient' g x i = f x * gradient' Hα x i + Hα x * gradient' f x i := by
    intro x
    have hfAt : DifferentiableAt ℝ f x := hf_smooth.differentiable_one.differentiableAt
    have hHAt : DifferentiableAt ℝ Hα x := hH_smooth.differentiable_one.differentiableAt
    -- `fderiv_mul`, evaluated at the basis vector `Pi.single i 1`.
    have hmul :
        fderiv ℝ g x =
          f x • fderiv ℝ Hα x + Hα x • fderiv ℝ f x := by
      change fderiv ℝ (f * Hα) x =
        f x • fderiv ℝ Hα x + Hα x • fderiv ℝ f x
      simpa [g, Hα] using (fderiv_mul (hc := hfAt) (hd := hHAt))
    have hgrad_g' : gradient' g x i = fderiv ℝ g x (Pi.single i (1 : ℝ)) := by
      simpa using (gradient'_apply_eq_fderiv_pi_single (n := n) g x hg_smooth.differentiable_one.differentiableAt i)
    have hgrad_f' : gradient' f x i = fderiv ℝ f x (Pi.single i (1 : ℝ)) := by
      simpa using (gradient'_apply_eq_fderiv_pi_single (n := n) f x hf_smooth.differentiable_one.differentiableAt i)
    have hgrad_H' : gradient' Hα x i = fderiv ℝ Hα x (Pi.single i (1 : ℝ)) := by
      simpa using (gradient'_apply_eq_fderiv_pi_single (n := n) Hα x hH_smooth.differentiable_one.differentiableAt i)
    rw [hgrad_g', hmul]
    simp only [add_apply, smul_apply, smul_eq_mul, hgrad_H',
      hgrad_f']

  -- Integrability needed to split integrals.
  have hH_L2 : MemLp Hα 2 μg := by
    simpa [Hα] using (hermiteMulti_memLp_two_gaussianPi (n := n) α)
  have hint1 : Integrable (fun x : Fin n → ℝ => f x * gradient' Hα x i) μg := by
    -- `∂ᵢHα = αᵢ H_{α-eᵢ}` is in `L²`, and `f` is in `L²`.
    have hgradH_L2 : MemLp (fun x : Fin n → ℝ => gradient' Hα x i) 2 μg := by
      have hsub : MemLp (fun x : Fin n → ℝ => hermiteMulti (n := n) (subUnit (n := n) α i) x) 2 μg := by
        simpa using (hermiteMulti_memLp_two_gaussianPi (n := n) (subUnit (n := n) α i))
      have hAE :
          (fun x : Fin n → ℝ => gradient' Hα x i) =ᵐ[μg]
            fun x => (α i : ℝ) * hermiteMulti (n := n) (subUnit (n := n) α i) x := by
        refine ae_of_all _ (fun x => ?_)
        simp only [gradient_hermiteMulti (n := n) α i x, Hα]
      have htmp : MemLp (fun x : Fin n → ℝ => (α i : ℝ) * hermiteMulti (n := n) (subUnit (n := n) α i) x) 2 μg :=
        (hsub.const_mul (α i : ℝ))
      exact (memLp_congr_ae hAE).2 htmp
    exact MeasureTheory.MemLp.integrable_mul (hf := hf_L2) (hg := hgradH_L2)
  have hint2 : Integrable (fun x : Fin n → ℝ => Hα x * gradient' f x i) μg := by
    exact MeasureTheory.MemLp.integrable_mul (hf := hH_L2) (hg := hgrad_L2)

  -- Split the RHS integral using the pointwise product rule.
  have hRHS :
      ∫ x, gradient' g x i ∂μg =
        (∫ x, f x * gradient' Hα x i ∂μg) + (∫ x, Hα x * gradient' f x i ∂μg) := by
    have hAE :
        (fun x : Fin n → ℝ => gradient' g x i) =ᵐ[μg]
          fun x => (f x * gradient' Hα x i) + (Hα x * gradient' f x i) := by
      refine ae_of_all _ (fun x => by simp [hgrad_g x])
    rw [MeasureTheory.integral_congr_ae hAE]
    simp only [MeasureTheory.integral_add hint1 hint2]

  -- Rearrange the integration-by-parts identity to isolate `∫ Hα ∂ᵢf`.
  have hmain :
      (∫ x, Hα x * gradient' f x i ∂μg) =
        (∫ x, x i * g x ∂μg) - (∫ x, f x * gradient' Hα x i ∂μg) := by
    -- `∫ xᵢ g = ∫ ∂ᵢg = ∫ f ∂ᵢHα + ∫ Hα ∂ᵢf`.
    have : ∫ x, x i * g x ∂μg =
        (∫ x, f x * gradient' Hα x i ∂μg) + (∫ x, Hα x * gradient' f x i ∂μg) := by
      simpa using hIBP'.trans hRHS
    linarith

  -- The integrand `xᵢ g - f ∂ᵢHα` equals `f H_{α+eᵢ}`.
  have hpoint :
      (fun x : Fin n → ℝ => x i * g x - f x * gradient' Hα x i) =ᵐ[μg]
        fun x => f x * hermiteMulti (n := n) (addUnit (n := n) α i) x := by
    refine ae_of_all _ (fun x => ?_)
    -- `xᵢ Hα = H_{α+eᵢ} + αᵢ H_{α-eᵢ}` and `∂ᵢHα = αᵢ H_{α-eᵢ}`.
    have hcoord := coord_mul_hermiteMulti (n := n) α i x
    have hgrad := gradient_hermiteMulti (n := n) α i x
    simp only [mul_left_comm, hcoord, mul_add, hgrad, sub_eq_add_neg, add_neg_cancel_right, g, Hα]

  -- Hence `∫ ∂ᵢf · H_α = ∫ f · H_{α+eᵢ}`.
  have hcoefInt :
      (∫ x, gradient' f x i * hermiteMulti (n := n) α x ∂μg) =
        ∫ x, f x * hermiteMulti (n := n) (addUnit (n := n) α i) x ∂μg := by
    have hmain' :
        (∫ x, gradient' f x i * hermiteMulti (n := n) α x ∂μg) =
          (∫ x, x i * g x ∂μg) - (∫ x, f x * gradient' Hα x i ∂μg) := by
      simpa only [Hα, mul_comm, mul_left_comm, mul_assoc] using hmain
    have hsub :
        (∫ x, x i * g x ∂μg) - (∫ x, f x * gradient' Hα x i ∂μg) =
          ∫ x, (x i * g x - f x * gradient' Hα x i) ∂μg := by
      have hintL : Integrable (fun x : Fin n → ℝ => x i * g x) μg := by
        -- `xᵢ g = f (xᵢ Hα)`, and `xᵢ Hα` is a linear combination of Hermite polynomials,
        -- hence in `L²`.
        have hlin :
            (fun x : Fin n → ℝ => x i * Hα x) =ᵐ[μg]
              fun x =>
                hermiteMulti (n := n) (addUnit (n := n) α i) x +
                  (α i : ℝ) * hermiteMulti (n := n) (subUnit (n := n) α i) x := by
          refine ae_of_all _ (fun x => ?_)
          simp only [coord_mul_hermiteMulti (n := n) α i x, Hα]
        have hH1 : MemLp
            (fun x : Fin n → ℝ =>
              hermiteMulti (n := n) (addUnit (n := n) α i) x +
                (α i : ℝ) * hermiteMulti (n := n) (subUnit (n := n) α i) x) 2 μg := by
          have h1 : MemLp (fun x : Fin n → ℝ => hermiteMulti (n := n) (addUnit (n := n) α i) x) 2 μg := by
            simpa using (hermiteMulti_memLp_two_gaussianPi (n := n) (addUnit (n := n) α i))
          have h2 : MemLp (fun x : Fin n → ℝ => (α i : ℝ) * hermiteMulti (n := n) (subUnit (n := n) α i) x) 2 μg := by
            simpa using (hermiteMulti_memLp_two_gaussianPi (n := n) (subUnit (n := n) α i)).const_mul (α i : ℝ)
          exact h1.add h2
        have hH : MemLp (fun x : Fin n → ℝ => x i * Hα x) 2 μg :=
          (memLp_congr_ae hlin.symm).1 hH1
        have hint : Integrable (fun x : Fin n → ℝ => f x * (x i * Hα x)) μg :=
          MeasureTheory.MemLp.integrable_mul (hf := hf_L2) (hg := hH)
        have hAE :
            (fun x : Fin n → ℝ => x i * g x) =ᵐ[μg] fun x => f x * (x i * Hα x) := by
          refine ae_of_all _ (fun x => by simp only [mul_left_comm, g])
        exact hint.congr hAE.symm
      simpa only [sub_eq_add_neg, add_comm] using (MeasureTheory.integral_sub hintL hint1).symm
    rw [hmain', hsub]
    simpa using (MeasureTheory.integral_congr_ae hpoint)

  -- Normalization: `∏ⱼ √((α + eᵢ)ⱼ!) = √(αᵢ + 1) ∏ⱼ √(αⱼ!)`.
  have hden :
      (∏ j : Fin n, Real.sqrt (((addUnit (n := n) α i) j).factorial : ℝ)) =
        Real.sqrt (α i + 1 : ℝ) * (∏ j : Fin n, Real.sqrt ((α j).factorial : ℝ)) := by
    classical
    have hprod_erase :
        (∏ j : Fin n, Real.sqrt (((addUnit (n := n) α i) j).factorial : ℝ)) =
          Real.sqrt (((addUnit (n := n) α i) i).factorial : ℝ) *
            ∏ j ∈ (Finset.univ.erase i), Real.sqrt (((addUnit (n := n) α i) j).factorial : ℝ) := by
      simpa using
        (Finset.mul_prod_erase (s := (Finset.univ : Finset (Fin n)))
          (f := fun j : Fin n => Real.sqrt (((addUnit (n := n) α i) j).factorial : ℝ))
          (a := i) (Finset.mem_univ i)).symm
    have hprod_erase' :
        (∏ j : Fin n, Real.sqrt ((α j).factorial : ℝ)) =
          Real.sqrt ((α i).factorial : ℝ) *
            ∏ j ∈ (Finset.univ.erase i), Real.sqrt ((α j).factorial : ℝ) := by
      simpa using
        (Finset.mul_prod_erase (s := (Finset.univ : Finset (Fin n)))
          (f := fun j : Fin n => Real.sqrt ((α j).factorial : ℝ))
          (a := i) (Finset.mem_univ i)).symm
    -- `addUnit α i` agrees with `α` off coordinate `i`.
    have herase :
        (∏ j ∈ (Finset.univ.erase i), Real.sqrt (((addUnit (n := n) α i) j).factorial : ℝ)) =
          ∏ j ∈ (Finset.univ.erase i), Real.sqrt ((α j).factorial : ℝ) := by
      refine Finset.prod_congr rfl ?_
      intro j hj
      have hij : i ≠ j := by
        have hji : j ≠ i := by
          simpa [Finset.mem_erase] using hj
        exact Ne.symm hji
      simp only [addUnit_apply_of_ne (n := n) (α := α) hij]
    have hfac :
        Real.sqrt (((addUnit (n := n) α i) i).factorial : ℝ) =
          Real.sqrt (α i + 1 : ℝ) * Real.sqrt ((α i).factorial : ℝ) := by
      -- `(α_i+1)! = (α_i+1) * (α_i)!`.
      simp only [addUnit_apply_self, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Nat.cast_nonneg', sqrt_mul']
    calc
      (∏ j : Fin n, Real.sqrt (((addUnit (n := n) α i) j).factorial : ℝ))
          = Real.sqrt (((addUnit (n := n) α i) i).factorial : ℝ) *
              ∏ j ∈ (Finset.univ.erase i), Real.sqrt (((addUnit (n := n) α i) j).factorial : ℝ) := hprod_erase
      _ = (Real.sqrt (α i + 1 : ℝ) * Real.sqrt ((α i).factorial : ℝ)) *
              ∏ j ∈ (Finset.univ.erase i), Real.sqrt ((α j).factorial : ℝ) := by
            rw [hfac, herase]
      _ = Real.sqrt (α i + 1 : ℝ) *
            (Real.sqrt ((α i).factorial : ℝ) *
              ∏ j ∈ (Finset.univ.erase i), Real.sqrt ((α j).factorial : ℝ)) := by
            ring
      _ = Real.sqrt (α i + 1 : ℝ) * (∏ j : Fin n, Real.sqrt ((α j).factorial : ℝ)) := by
            simp only [mul_left_comm, hprod_erase']

  -- Combine the integral identity with the normalization identity.
  unfold hermiteCoeff
  have hden_pos : 0 < (∏ j : Fin n, Real.sqrt ((α j).factorial : ℝ)) := by
    exact Finset.prod_pos (fun j _ =>
      Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos (α j))))
  have hden_ne : (∏ j : Fin n, Real.sqrt ((α j).factorial : ℝ)) ≠ 0 := ne_of_gt hden_pos
  have hint_eq :
      (∫ x : Fin n → ℝ, (gradient' f x i) * hermiteMulti (n := n) α x ∂μg) =
        ∫ x : Fin n → ℝ, f x * hermiteMulti (n := n) (addUnit (n := n) α i) x ∂μg := hcoefInt
  calc
    (∫ x : Fin n → ℝ, (gradient' f x i) * hermiteMulti (n := n) α x ∂μg) /
        (∏ j : Fin n, Real.sqrt ((α j).factorial : ℝ))
        =
      (∫ x : Fin n → ℝ, f x * hermiteMulti (n := n) (addUnit (n := n) α i) x ∂μg) /
        (∏ j : Fin n, Real.sqrt ((α j).factorial : ℝ)) := by
          simp only [hint_eq]
    _ =
      Real.sqrt (α i + 1 : ℝ) *
        ((∫ x : Fin n → ℝ, f x * hermiteMulti (n := n) (addUnit (n := n) α i) x ∂μg) /
          (∏ j : Fin n, Real.sqrt (((addUnit (n := n) α i) j).factorial : ℝ))) := by
          rw [hden]
          field_simp [hden_ne]

end

end Hermite
end Gaussian
