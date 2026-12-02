import Gaussian.RobustBorell.BakryLedouxF.Basic
import Gaussian.Isoperimetry.Profile
import Gaussian.Isoperimetry.ProfileLemmas
import Gaussian.Borell.BivariateIBP.DensityIdentity
open Finset

namespace Gaussian.RobustBorell

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open Classical

noncomputable section

/-!
# Explicit time derivative of the Bakry–Ledoux quantity

This file gives a closed formula for the time derivative of the Bakry–Ledoux quantity

`bakryLedouxF (n := n) f t x = (exp(2t) - 1) * Γu(t,x) - I(t,x)^2`.

The maximum-principle argument for `bakryLedouxF` needs domination estimates for the integrand

`(fderiv (bakryLedouxF (t-r)) (ouPath r x z)) (ouPathDeriv r x z) - dBakryLedouxF (t-r) (ouPath r x z)`.

The derivative `dBakryLedouxF`, defined via `deriv`, gives no handle on polynomial-growth
bounds, so this file defines the explicit candidate `dBakryLedouxF_explicit`, built from:
- the Ornstein–Uhlenbeck generator applied to `u_t := P_t f`,
- the carré du champ `Γu(t,x) = ∑ᵢ (∂ᵢ u_t(x))²`,
- the mixed term `Γ(u_t, L u_t) = ∑ᵢ (∂ᵢ u_t)(∂ᵢ L u_t)`,
- the chain rule for `I(u)²` with `I = gaussianIsoProfile`.
-/

namespace BakryLedouxFTimeDerivExplicit

variable {n : ℕ} (f : (Fin n → ℝ) → ℝ)

/-! ## Helper abbreviations -/

/-- `u_t = P_t f` as a function of `x`. -/
noncomputable abbrev uFun (t : ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => u (n := n) f t x

/-- `L u_t`, the Ornstein–Uhlenbeck generator `L = Δ - ⟨x, ∇⟩` applied to `u_t = P_t f`. -/
noncomputable abbrev Lu (t : ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => ouGenerator (uFun (n := n) f t) x

/-- The mixed carré du champ `Γ(u_t, L u_t)(x) = ∑ᵢ ∂ᵢ u_t(x) · ∂ᵢ (L u_t)(x)`. -/
noncomputable abbrev ΓuLu (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, gradient' (uFun (n := n) f t) x i * gradient' (Lu (n := n) f t) x i

/-! ## Relating `I(t,x)` to `gaussianIsoProfile (u_t(x))` -/

lemma I_eq_gaussianIsoProfile {t : ℝ} {x : Fin n → ℝ}
    (hu : u (n := n) f t x ∈ Set.Ioo (0 : ℝ) 1) :
    I (n := n) f t x = gaussianIsoProfile (u (n := n) f t x) := by
  -- `I(t,x) = gaussianPDF01 (stdNormalQuantile u) = stdNormalPDF (stdNormalQuantile u)`
  -- and `gaussianIsoProfile u = stdNormalPDF (stdNormalQuantile u)` for `u ∈ (0,1)`.
  have hpdf0 :
      gaussianPDF01 (stdNormalQuantile (u (n := n) f t x)) =
        stdNormalPDF (stdNormalQuantile (u (n := n) f t x)) :=
    gaussianPDF01_eq_stdNormalPDF (stdNormalQuantile (u (n := n) f t x))
  have hpdf :
      stdNormalPdf (stdNormalQuantile (u (n := n) f t x)) =
        stdNormalPDF (stdNormalQuantile (u (n := n) f t x)) := by
    simpa [stdNormalPdf, gaussianPDF01] using hpdf0
  simpa [I, v, u, gaussianIsoProfile_of_mem_Ioo hu] using hpdf

lemma I_sq_eq_gaussianIsoProfile_sq {t : ℝ} {x : Fin n → ℝ}
    (hu : u (n := n) f t x ∈ Set.Ioo (0 : ℝ) 1) :
    (I (n := n) f t x) ^ 2 = (gaussianIsoProfile (u (n := n) f t x)) ^ 2 := by
  simp only [I_eq_gaussianIsoProfile (n := n) (f := f) hu]

/-! ## One-dimensional calculus for the profile squared -/

lemma hasDerivAt_gaussianIsoProfile_sq {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun q => (gaussianIsoProfile q) ^ 2)
      (2 * gaussianIsoProfile p * (-stdNormalQuantile p)) p := by
  -- `d/dp (I(p)^2) = 2 * I(p) * I'(p)` and `I'(p) = -Φ⁻¹(p)`.
  simp only [pow_two]
  change HasDerivAt (gaussianIsoProfile * gaussianIsoProfile)
    (2 * gaussianIsoProfile p * (-stdNormalQuantile p)) p
  have hraw :=
    (gaussianIsoProfile_hasDerivAt (u := p) hp).mul
      (gaussianIsoProfile_hasDerivAt (u := p) hp)
  have hcoeff :
      -stdNormalQuantile p * gaussianIsoProfile p + gaussianIsoProfile p * -stdNormalQuantile p =
        2 * gaussianIsoProfile p * (-stdNormalQuantile p) := by
    ring
  rw [← hcoeff]
  exact hraw

lemma deriv_gaussianIsoProfile_sq {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun q => (gaussianIsoProfile q) ^ 2) p =
      -2 * gaussianIsoProfile p * stdNormalQuantile p := by
  have h := (hasDerivAt_gaussianIsoProfile_sq (p := p) hp).deriv
  -- `2 * I(p) * (-Q(p)) = -2 * I(p) * Q(p)`.
  simpa [mul_assoc, mul_left_comm, mul_comm] using h

/-! ## Explicit candidate time derivative -/

/-- Explicit candidate for `∂ₜ bakryLedouxF(t,x)`:

`2*exp(2t)*Γu(t,x) + (exp(2t)-1)*2*Γ(u_t, L u_t)(x) - (d/du I(u)^2)|_{u=u_t(x)} * L u_t(x)`.

This definition is purely algebraic. -/
noncomputable def dBakryLedouxF_explicit (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  (2 * Real.exp (2 * t)) * Γu (n := n) f t x
    + (Real.exp (2 * t) - 1) * (2 * ΓuLu (n := n) f t x)
    - (deriv (fun q => (gaussianIsoProfile q) ^ 2) (u (n := n) f t x)) * Lu (n := n) f t x

lemma dBakryLedouxF_explicit_eq
    (t : ℝ) (x : Fin n → ℝ) :
    dBakryLedouxF_explicit (n := n) f t x =
      (2 * Real.exp (2 * t)) * Γu (n := n) f t x
        + (Real.exp (2 * t) - 1) * (2 * ΓuLu (n := n) f t x)
        - (deriv (fun q => (gaussianIsoProfile q) ^ 2) (u (n := n) f t x)) * Lu (n := n) f t x := by
  rfl

lemma dBakryLedouxF_explicit_simplify_profile
    {t : ℝ} {x : Fin n → ℝ} (hu : u (n := n) f t x ∈ Set.Ioo (0 : ℝ) 1) :
    dBakryLedouxF_explicit (n := n) f t x =
      (2 * Real.exp (2 * t)) * Γu (n := n) f t x
        + (Real.exp (2 * t) - 1) * (2 * ΓuLu (n := n) f t x)
        + (2 * gaussianIsoProfile (u (n := n) f t x) * stdNormalQuantile (u (n := n) f t x)) *
            Lu (n := n) f t x := by
  -- Use the explicit formula for `deriv (I^2)` on `(0,1)`.
  have hder :
      deriv (fun q => (gaussianIsoProfile q) ^ 2) (u (n := n) f t x) =
        -2 * gaussianIsoProfile (u (n := n) f t x) * stdNormalQuantile (u (n := n) f t x) :=
    deriv_gaussianIsoProfile_sq (p := u (n := n) f t x) hu
  simp only [dBakryLedouxF_explicit, mul_comm, mul_assoc, sub_eq_add_neg, add_comm, mul_left_comm, hder, neg_mul,
    mul_neg, neg_neg]

end BakryLedouxFTimeDerivExplicit

end

end Gaussian.RobustBorell
