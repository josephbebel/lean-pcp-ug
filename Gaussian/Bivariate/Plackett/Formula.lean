import Gaussian.Bivariate.Density.Differentiability
import Gaussian.Bivariate.Plackett.PDE
import Gaussian.Bivariate.Density.AsymptoticDecay
import Gaussian.Bivariate.Plackett.CornerValue
import Gaussian.Bivariate.Plackett.OuterIntegralDeriv
import Gaussian.Bivariate.Plackett.CDFIntegral
import Gaussian.Bivariate.Density.PDFProperties

/-!
# Plackett's formula

For `0 < ρ < 1`, the joint CDF `G(ρ) = P[X ≤ a, Y ≤ b]` of the bivariate Gaussian has
derivative `G'(ρ) = f_ρ(a, b)`, the density at the corner (`plackett_hasDerivAt`). The proof follows
Plackett (1954).
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-- **Plackett's formula.** For `0 < ρ < 1`, the joint CDF `G(ρ) = P[X ≤ a, Y ≤ b]` under
`bivariateGaussian ρ` has derivative `G'(ρ) = f_ρ(a, b)`, the density at the corner `(a, b)`.

Proof (following Plackett 1954):
1. `G(ρ) = ∫_{-∞}^a ∫_{-∞}^b f_ρ(x,y) dy dx` (`bivariateGaussian_cdf_eq_integral`);
2. differentiate under the integral sign (`outerIntegral_hasDerivAt_rho`):
   `G'(ρ) = ∫∫ ∂f_ρ/∂ρ dy dx`;
3. by the PDE `∂f/∂ρ = ∂²f/∂x∂y` (`bivariateGaussianPDF_pde`),
   `G'(ρ) = ∫_{-∞}^a ∫_{-∞}^b ∂²f/∂x∂y dy dx`;
4. the fundamental theorem of calculus in `y` and then in `x`, with the boundary terms at `-∞`
   vanishing by Gaussian decay, gives `f(a, b)` (`crossPartial_integral_eq_corner`). -/
lemma plackett_hasDerivAt (ρ a b : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    HasDerivAt (fun t => (bivariateGaussian t).real (Set.Iic a ×ˢ Set.Iic b))
      (bivariateGaussianPDF ρ a b) ρ := by
  have hρ_abs : |ρ| < 1 := abs_lt.mpr ⟨by linarith, hρ1⟩
  -- The PDE identity ∂f/∂ρ = ∂²f/∂x∂y
  have h_pde : ∀ x y, deriv (fun t => bivariateGaussianPDF t x y) ρ =
      deriv (fun u => deriv (fun v => bivariateGaussianPDF ρ u v) y) x :=
    fun x y => bivariateGaussianPDF_pde ρ x y hρ_abs
  -- Decay of the density at -∞ in each variable
  have h_decay_y : Filter.Tendsto (fun y => bivariateGaussianPDF ρ a y) Filter.atBot (nhds 0) :=
    bivariateGaussianPDF_tendsto_zero_atBot ρ a hρ_abs
  have h_decay_x : Filter.Tendsto (fun x => bivariateGaussianPDF ρ x b) Filter.atBot (nhds 0) :=
    bivariateGaussianPDF_tendsto_zero_atBot' ρ b hρ_abs

  -- Step 1: CDF equals double integral of PDF
  have h_cdf_eq : ∀ t : ℝ, |t| < 1 →
      (bivariateGaussian t).real (Set.Iic a ×ˢ Set.Iic b) =
      ∫ x in Set.Iic a, ∫ y in Set.Iic b, bivariateGaussianPDF t x y :=
    fun t ht => bivariateGaussian_cdf_eq_integral t a b ht


  -- Steps 3-4: the integral of the cross partial is the corner value
  have h_integral_of_cross_partial :
      ∫ x in Set.Iic a, ∫ y in Set.Iic b,
        deriv (fun u => deriv (fun v => bivariateGaussianPDF ρ u v) y) x =
      bivariateGaussianPDF ρ a b := crossPartial_integral_eq_corner ρ a b hρ_abs



  -- Step 2: differentiation under the integral sign
  have h_deriv_under_integral := outerIntegral_hasDerivAt_rho ρ a b hρ hρ1

  -- Step 3: rewrite ∂f/∂ρ as the cross partial
  have h_deriv_eq_cross :
      ∫ x in Set.Iic a, ∫ y in Set.Iic b, deriv (fun t => bivariateGaussianPDF t x y) ρ =
      ∫ x in Set.Iic a, ∫ y in Set.Iic b,
        deriv (fun u => deriv (fun v => bivariateGaussianPDF ρ u v) y) x := by
    congr 1
    ext x
    congr 1
    ext y
    exact h_pde x y

  rw [h_deriv_eq_cross, h_integral_of_cross_partial] at h_deriv_under_integral

  -- Transfer back to the CDF via Step 1, valid near ρ
  have h_cdf_rewrite :
      (fun t => (bivariateGaussian t).real (Set.Iic a ×ˢ Set.Iic b)) =ᶠ[nhds ρ]
      (fun t => ∫ x in Set.Iic a, ∫ y in Set.Iic b, bivariateGaussianPDF t x y) := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    use Set.Ioo (-1) 1
    constructor
    · exact Ioo_mem_nhds (by linarith : (-1 : ℝ) < ρ) hρ1
    · intro t ht
      exact h_cdf_eq t (abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩)

  exact h_deriv_under_integral.congr_of_eventuallyEq h_cdf_rewrite

/-- **Plackett's formula** (`deriv` form): for `0 < ρ < 1`,
`d/dρ P[X ≤ a, Y ≤ b] = bivariateGaussianPDF ρ a b`. -/
lemma plackett_formula (ρ a b : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    deriv (fun t => (bivariateGaussian t).real (Set.Iic a ×ˢ Set.Iic b)) ρ =
    bivariateGaussianPDF ρ a b :=
  (plackett_hasDerivAt ρ a b hρ hρ1).deriv

end Gaussian
