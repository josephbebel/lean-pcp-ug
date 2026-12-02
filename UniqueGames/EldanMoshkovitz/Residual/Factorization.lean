import UniqueGames.EldanMoshkovitz.Radial.GaussianFourth
import UniqueGames.EldanMoshkovitz.Radial.GaussianSecond
import UniqueGames.EldanMoshkovitz.Radial.GaussianSixth
import UniqueGames.EldanMoshkovitz.Residual.Moment

/-!
# Factorization of the squared §6.3 residual weight

In §6.3 of Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games*, the
square of the estimate (24) is a product of a polynomial weight in an independent standard
Gaussian `Γ₁` and an inverse-radial factor in a Gaussian vector `Γ₃`. This file factors the
product-measure integral by Fubini, for the weights `|x|^m (2 + |x|)^(16k)` with `m = 2, 4, 6`
against any integrable second factor, and then evaluates the inverse-radial factor
`|Γ₃|^(-m)` with the identities `integral_inv_sq_gaussianPi_mul_eq`,
`integral_inv_fourth_gaussianPi_mul_eq` and `integral_inv_sixth_gaussianPi_mul_eq`.
-/

open MeasureTheory ProbabilityTheory

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-- For integrable `g` on an s-finite measure space, the integral of
`|x|⁴ (2 + |x|)^(16k) · g(y)` over `γ × ν` is the product of the two separate integrals. -/
theorem integral_eq24_weight_mul_prod_factorization
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν] (k : ℕ) (g : α → ℝ)
    (hg : Integrable g ν) :
    ∫ z : ℝ × α,
        |z.1| ^ (4 : ℕ) * (2 + |z.1|) ^ (16 * k) * g z.2
      ∂((gaussianReal 0 1).prod ν) =
      (∫ x : ℝ, |x| ^ (4 : ℕ) * (2 + |x|) ^ (16 * k)
        ∂(gaussianReal 0 1)) * ∫ y : α, g y ∂ν := by
  let a : ℝ → ℝ := fun x => |x| ^ (4 : ℕ) * (2 + |x|) ^ (16 * k)
  have ha : Integrable a (gaussianReal 0 1) := by
    exact integrable_eq24_gamma_one_weight k
  have hprod : Integrable (fun z : ℝ × α => a z.1 * g z.2)
      ((gaussianReal 0 1).prod ν) := by
    exact Integrable.mul_prod ha hg
  change (∫ z : ℝ × α, a z.1 * g z.2 ∂((gaussianReal 0 1).prod ν)) = _
  rw [MeasureTheory.integral_prod (f := fun z : ℝ × α => a z.1 * g z.2) hprod]
  simp_rw [MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_mul_const]

/-- For `N ≥ 5`, `𝔼[|Γ₁|⁴ (2 + |Γ₁|)^(16k) |Γ₃|^(-4)] · (N - 2)(N - 4) =
𝔼[|Γ₁|⁴ (2 + |Γ₁|)^(16k)]`, with `Γ₁` standard Gaussian in `ℝ` and `Γ₃` independent standard
Gaussian in `ℝᴺ`. -/
theorem integral_eq24_weight_mul_gaussianPi_inverse_fourth_mul_eq
    {N k : ℕ} (hN : 5 ≤ N) :
    (∫ z : ℝ × (Fin N → ℝ),
        |z.1| ^ (4 : ℕ) * (2 + |z.1|) ^ (16 * k) *
          ‖(WithLp.toLp 2 z.2 : EuclideanSpace ℝ (Fin N))‖ ^ (-(4 : ℝ))
      ∂((gaussianReal 0 1).prod (_root_.gaussianPi N))) *
        (((N : ℝ) - 2) * ((N : ℝ) - 4)) =
      ∫ x : ℝ, |x| ^ (4 : ℕ) * (2 + |x|) ^ (16 * k)
        ∂(gaussianReal 0 1) := by
  let g : (Fin N → ℝ) → ℝ := fun y =>
    ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin N))‖ ^ (-(4 : ℝ))
  have hg : Integrable g (_root_.gaussianPi N) := by
    simpa [g] using (integrable_inv_fourth_gaussianPi (n := N) hN)
  have hfac := integral_eq24_weight_mul_prod_factorization
    (ν := _root_.gaussianPi N) k g hg
  have hnorm :
      (∫ y : Fin N → ℝ, g y ∂(_root_.gaussianPi N)) *
          (((N : ℝ) - 2) * ((N : ℝ) - 4)) = 1 := by
    simpa [g] using (integral_inv_fourth_gaussianPi_mul_eq (n := N) hN)
  calc
    _ = ((∫ x : ℝ, |x| ^ (4 : ℕ) * (2 + |x|) ^ (16 * k)
          ∂(gaussianReal 0 1)) * ∫ y : Fin N → ℝ, g y ∂(_root_.gaussianPi N)) *
        (((N : ℝ) - 2) * ((N : ℝ) - 4)) := by
      simpa [g] using congrArg
        (fun t : ℝ => t * (((N : ℝ) - 2) * ((N : ℝ) - 4))) hfac
    _ = (∫ x : ℝ, |x| ^ (4 : ℕ) * (2 + |x|) ^ (16 * k)
          ∂(gaussianReal 0 1)) *
        ((∫ y : Fin N → ℝ, g y ∂(_root_.gaussianPi N)) *
          (((N : ℝ) - 2) * ((N : ℝ) - 4))) := by ring
    _ = _ := by rw [hnorm]; ring

/-- For integrable `g` on an s-finite measure space, the integral of
`|x|⁶ (2 + |x|)^(16k) · g(y)` over `γ × ν` is the product of the two separate integrals. This is
the factorization for the cubic inverse-radial term. -/
theorem integral_eq24_sixth_weight_mul_prod_factorization
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν] (k : ℕ) (g : α → ℝ)
    (hg : Integrable g ν) :
    ∫ z : ℝ × α,
        |z.1| ^ (6 : ℕ) * (2 + |z.1|) ^ (16 * k) * g z.2
      ∂((gaussianReal 0 1).prod ν) =
      (∫ x : ℝ, |x| ^ (6 : ℕ) * (2 + |x|) ^ (16 * k)
        ∂(gaussianReal 0 1)) * ∫ y : α, g y ∂ν := by
  let a : ℝ → ℝ := fun x => |x| ^ (6 : ℕ) * (2 + |x|) ^ (16 * k)
  have ha : Integrable a (gaussianReal 0 1) := by
    exact integrable_eq24_gamma_one_weight_sixth k
  have hprod : Integrable (fun z : ℝ × α => a z.1 * g z.2)
      ((gaussianReal 0 1).prod ν) := by
    exact Integrable.mul_prod ha hg
  change (∫ z : ℝ × α, a z.1 * g z.2 ∂((gaussianReal 0 1).prod ν)) = _
  rw [MeasureTheory.integral_prod (f := fun z : ℝ × α => a z.1 * g z.2) hprod]
  simp_rw [MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_mul_const]

/-- For `N ≥ 7`, `𝔼[|Γ₁|⁶ (2 + |Γ₁|)^(16k) |Γ₃|^(-6)] · (N - 2)(N - 4)(N - 6) =
𝔼[|Γ₁|⁶ (2 + |Γ₁|)^(16k)]`, with `Γ₁` standard Gaussian in `ℝ` and `Γ₃` independent standard
Gaussian in `ℝᴺ`. -/
theorem integral_eq24_sixth_weight_mul_gaussianPi_inverse_sixth_mul_eq
    {N k : ℕ} (hN : 7 ≤ N) :
    (∫ z : ℝ × (Fin N → ℝ),
        |z.1| ^ (6 : ℕ) * (2 + |z.1|) ^ (16 * k) *
          ‖(WithLp.toLp 2 z.2 : EuclideanSpace ℝ (Fin N))‖ ^ (-(6 : ℝ))
      ∂((gaussianReal 0 1).prod (_root_.gaussianPi N))) *
        (((N : ℝ) - 2) * ((N : ℝ) - 4) * ((N : ℝ) - 6)) =
      ∫ x : ℝ, |x| ^ (6 : ℕ) * (2 + |x|) ^ (16 * k)
        ∂(gaussianReal 0 1) := by
  let g : (Fin N → ℝ) → ℝ := fun y =>
    ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin N))‖ ^ (-(6 : ℝ))
  have hg : Integrable g (_root_.gaussianPi N) := by
    simpa [g] using (integrable_inv_sixth_gaussianPi (n := N) hN)
  have hfac := integral_eq24_sixth_weight_mul_prod_factorization
    (ν := _root_.gaussianPi N) k g hg
  have hnorm :
      (∫ y : Fin N → ℝ, g y ∂(_root_.gaussianPi N)) *
          (((N : ℝ) - 2) * ((N : ℝ) - 4) * ((N : ℝ) - 6)) = 1 := by
    simpa [g] using (integral_inv_sixth_gaussianPi_mul_eq (n := N) hN)
  calc
    _ = ((∫ x : ℝ, |x| ^ (6 : ℕ) * (2 + |x|) ^ (16 * k)
          ∂(gaussianReal 0 1)) * ∫ y : Fin N → ℝ, g y ∂(_root_.gaussianPi N)) *
        (((N : ℝ) - 2) * ((N : ℝ) - 4) * ((N : ℝ) - 6)) := by
      simpa [g] using congrArg
        (fun t : ℝ => t * (((N : ℝ) - 2) * ((N : ℝ) - 4) * ((N : ℝ) - 6))) hfac
    _ = (∫ x : ℝ, |x| ^ (6 : ℕ) * (2 + |x|) ^ (16 * k)
          ∂(gaussianReal 0 1)) *
        ((∫ y : Fin N → ℝ, g y ∂(_root_.gaussianPi N)) *
          (((N : ℝ) - 2) * ((N : ℝ) - 4) * ((N : ℝ) - 6))) := by ring
    _ = _ := by rw [hnorm]; ring

/-- For integrable `g` on an s-finite measure space, the integral of
`|x|² (2 + |x|)^(16k) · g(y)` over `γ × ν` is the product of the two separate integrals. This is
the factorization for the `θ₁⁴` inverse-square term. -/
theorem integral_eq24_second_weight_mul_prod_factorization
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν] (k : ℕ) (g : α → ℝ)
    (hg : Integrable g ν) :
    ∫ z : ℝ × α,
        |z.1| ^ (2 : ℕ) * (2 + |z.1|) ^ (16 * k) * g z.2
      ∂((gaussianReal 0 1).prod ν) =
      (∫ x : ℝ, |x| ^ (2 : ℕ) * (2 + |x|) ^ (16 * k)
        ∂(gaussianReal 0 1)) * ∫ y : α, g y ∂ν := by
  let a : ℝ → ℝ := fun x => |x| ^ (2 : ℕ) * (2 + |x|) ^ (16 * k)
  have ha : Integrable a (gaussianReal 0 1) := by
    exact integrable_eq24_gamma_one_weight_second k
  have hprod : Integrable (fun z : ℝ × α => a z.1 * g z.2)
      ((gaussianReal 0 1).prod ν) := by
    exact Integrable.mul_prod ha hg
  change (∫ z : ℝ × α, a z.1 * g z.2 ∂((gaussianReal 0 1).prod ν)) = _
  rw [MeasureTheory.integral_prod (f := fun z : ℝ × α => a z.1 * g z.2) hprod]
  simp_rw [MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_mul_const]

/-- For `N ≥ 3`, `𝔼[|Γ₁|² (2 + |Γ₁|)^(16k) |Γ₃|^(-2)] · (N - 2) = 𝔼[|Γ₁|² (2 + |Γ₁|)^(16k)]`,
with `Γ₁` standard Gaussian in `ℝ` and `Γ₃` independent standard Gaussian in `ℝᴺ`. -/
theorem integral_eq24_second_weight_mul_gaussianPi_inverse_sq_mul_eq
    {N k : ℕ} (hN : 3 ≤ N) :
    (∫ z : ℝ × (Fin N → ℝ),
        |z.1| ^ (2 : ℕ) * (2 + |z.1|) ^ (16 * k) *
          ‖(WithLp.toLp 2 z.2 : EuclideanSpace ℝ (Fin N))‖ ^ (-(2 : ℝ))
      ∂((gaussianReal 0 1).prod (_root_.gaussianPi N))) * ((N : ℝ) - 2) =
      ∫ x : ℝ, |x| ^ (2 : ℕ) * (2 + |x|) ^ (16 * k)
        ∂(gaussianReal 0 1) := by
  let g : (Fin N → ℝ) → ℝ := fun y =>
    ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin N))‖ ^ (-(2 : ℝ))
  have hg : Integrable g (_root_.gaussianPi N) := by
    simpa [g] using (integrable_inv_sq_gaussianPi (n := N) hN)
  have hfac := integral_eq24_second_weight_mul_prod_factorization
    (ν := _root_.gaussianPi N) k g hg
  have hnorm :
      (∫ y : Fin N → ℝ, g y ∂(_root_.gaussianPi N)) * ((N : ℝ) - 2) = 1 := by
    simpa [g] using (integral_inv_sq_gaussianPi_mul_eq (n := N) hN)
  calc
    _ = ((∫ x : ℝ, |x| ^ (2 : ℕ) * (2 + |x|) ^ (16 * k)
          ∂(gaussianReal 0 1)) * ∫ y : Fin N → ℝ, g y ∂(_root_.gaussianPi N)) *
        ((N : ℝ) - 2) := by
      simpa [g] using congrArg (fun t : ℝ => t * ((N : ℝ) - 2)) hfac
    _ = (∫ x : ℝ, |x| ^ (2 : ℕ) * (2 + |x|) ^ (16 * k)
          ∂(gaussianReal 0 1)) *
        ((∫ y : Fin N → ℝ, g y ∂(_root_.gaussianPi N)) * ((N : ℝ) - 2)) := by ring
    _ = _ := by rw [hnorm]; ring

end

end UniqueGames.EldanMoshkovitz
