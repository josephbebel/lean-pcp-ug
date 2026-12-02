import Invariance.Mossel.CJ.Product.TaylorRemainder
import Invariance.Mossel.CJ.ZetaOneCoordinate

/-!
# One-coordinate replacement step for a product smoother

This file proves the one-coordinate replacement step of the invariance principle (Theorem 4.1 of
Mossel, *Gaussian bounds for noise correlation of functions*, called CJ in Lean names) for a
coordinatewise product smoother, as used for `truncProd` in Theorem 4.2. On a common outside
fiber, degree-two moment matching cancels the low-order product Taylor terms; the product
Taylor remainder from `Invariance.Mossel.CJ.Product.TaylorRemainder` and the `L^3/L^2`
increment hypotheses give the replacement estimate.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Β ΩR ΩS : Type*} [Fintype Β] [Fintype ΩR] [Fintype ΩS]

/--
One-coordinate replacement estimate for a coordinatewise product smoother, from scalar `C^3`
derivative bounds and degree-two moment matching.

This is the `truncProd` analogue of
`abs_avg_truncSmoothApprox_linearFiber_twoMass_le_eta_of_momentMatch`, used for Theorem 4.2 of
Mossel.
-/
theorem abs_avg_productSmooth_linearFiber_twoMass_le_eta_of_momentMatch
    {m k d : ℕ}
    (PB : FiniteProbabilityMass Β)
    (PR : FiniteProbabilityMass ΩR) (PS : FiniteProbabilityMass ΩS)
    {basisR : Fin (m + 1) → ΩR → ℝ}
    {basisS : Fin (m + 1) → ΩS → ℝ}
    (Hmatch : DegreeTwoMomentMatch PR PS basisR basisS)
    {ψ : ℝ → ℝ} {D₁ D₂ D₃ η I : ℝ}
    (Hψ : ScalarProductC3Bounds ψ D₁ D₂ D₃)
    (hη : 0 < η) (hI : 0 ≤ I)
    (base : Β → Fin k → ℝ)
    (coeff : Fin k → Β → Fin (m + 1) → ℝ)
    (hR_l3_l2 : ∀ j : Fin k,
      ((PB.prod PR).thirdAbsMoment
          (fiberLinearIncrement basisR coeff j)) ^ (1 / 3 : ℝ) ≤
        (1 / η ^ d) *
          Real.sqrt
            ((PB.prod PR).secondMoment
              (fiberLinearIncrement basisR coeff j)))
    (hS_l3_l2 : ∀ j : Fin k,
      ((PB.prod PS).thirdAbsMoment
          (fiberLinearIncrement basisS coeff j)) ^ (1 / 3 : ℝ) ≤
        (1 / η ^ d) *
          Real.sqrt
            ((PB.prod PS).secondMoment
              (fiberLinearIncrement basisS coeff j)))
    (hR_second : ∀ j : Fin k,
      (PB.prod PR).secondMoment (fiberLinearIncrement basisR coeff j) ≤ I)
    (hS_second : ∀ j : Fin k,
      (PB.prod PS).secondMoment (fiberLinearIncrement basisS coeff j) ≤ I) :
    |(PB.prod PR).avg
        (fun z : Β × ΩR =>
          productSmooth ψ
            (fun j : Fin k => base z.1 j + fiberLinearIncrement basisR coeff j z)) -
      (PB.prod PS).avg
        (fun z : Β × ΩS =>
          productSmooth ψ
            (fun j : Fin k => base z.1 j + fiberLinearIncrement basisS coeff j z))|
      ≤
    2 * (productLineThirdConstant D₁ D₂ D₃ / 6) *
      (k : ℝ) ^ (3 : ℕ) / η ^ (3 * d) *
        (I * Real.sqrt I) := by
  let lowR : Unit → ℝ := fun _ =>
    (PB.prod PR).avg
      (fun z : Β × ΩR =>
        productTaylorLowAlong ψ (base z.1)
          (fun j : Fin k => fiberLinearIncrement basisR coeff j z))
  let lowS : Unit → ℝ := fun _ =>
    (PB.prod PS).avg
      (fun z : Β × ΩS =>
        productTaylorLowAlong ψ (base z.1)
          (fun j : Fin k => fiberLinearIncrement basisS coeff j z))
  have hlow_total :
      lowR () = lowS () := by
    exact avg_prod_productTaylorLowAlong_linearBasis_eq_of_momentMatch
      PB Hmatch ψ base coeff
  have hlow : ∀ u : Unit, lowR u = lowS u := by
    intro u
    cases u
    exact hlow_total
  have hB : 0 ≤ productLineThirdConstant D₁ D₂ D₃ / 6 := by
    exact div_nonneg
      (productLineThirdConstant_nonneg
        Hψ.deriv_nonneg Hψ.deriv2_nonneg Hψ.deriv3_nonneg)
      (by norm_num)
  have hR_taylor_raw :=
    Invariance.Mossel.FiniteProbabilityMass.abs_avg_productSmooth_add_sub_avg_productTaylorLowAlong_le_of_scalarProductC3Bounds
      (PB.prod PR) Hψ
      (fun z : Β × ΩR => base z.1)
      (fun z : Β × ΩR =>
        fun j : Fin k => fiberLinearIncrement basisR coeff j z)
  have hS_taylor_raw :=
    Invariance.Mossel.FiniteProbabilityMass.abs_avg_productSmooth_add_sub_avg_productTaylorLowAlong_le_of_scalarProductC3Bounds
      (PB.prod PS) Hψ
      (fun z : Β × ΩS => base z.1)
      (fun z : Β × ΩS =>
        fun j : Fin k => fiberLinearIncrement basisS coeff j z)
  have hR_taylor :
      |(PB.prod PR).avg
          (fun z : Β × ΩR =>
            productSmooth ψ
              (fun j : Fin k => base z.1 j + fiberLinearIncrement basisR coeff j z)) -
          ∑ u : Unit, lowR u|
        ≤
      productLineThirdConstant D₁ D₂ D₃ / 6 *
        (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
          (PB.prod PR).avg
            (fun z : Β × ΩR =>
              |fiberLinearIncrement basisR coeff a z *
                fiberLinearIncrement basisR coeff b z *
                fiberLinearIncrement basisR coeff c z|)) := by
    simpa [lowR, fiberLinearIncrement] using hR_taylor_raw
  have hS_taylor :
      |(PB.prod PS).avg
          (fun z : Β × ΩS =>
            productSmooth ψ
              (fun j : Fin k => base z.1 j + fiberLinearIncrement basisS coeff j z)) -
          ∑ u : Unit, lowS u|
        ≤
      productLineThirdConstant D₁ D₂ D₃ / 6 *
        (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
          (PB.prod PS).avg
            (fun z : Β × ΩS =>
              |fiberLinearIncrement basisS coeff a z *
                fiberLinearIncrement basisS coeff b z *
                fiberLinearIncrement basisS coeff c z|)) := by
    simpa [lowS, fiberLinearIncrement] using hS_taylor_raw
  exact
    cjOneCoordinateExpectationDifference_le_eta_of_taylor_twoMass
      (PB.prod PR) (PB.prod PS)
      (fun j : Fin k => fiberLinearIncrement basisR coeff j)
      (fun j : Fin k => fiberLinearIncrement basisS coeff j)
      ((PB.prod PR).avg
        (fun z : Β × ΩR =>
          productSmooth ψ
            (fun j : Fin k => base z.1 j + fiberLinearIncrement basisR coeff j z)))
      ((PB.prod PS).avg
        (fun z : Β × ΩS =>
          productSmooth ψ
            (fun j : Fin k => base z.1 j + fiberLinearIncrement basisS coeff j z)))
      lowR lowS hB hη hI hlow hR_taylor hS_taylor
      hR_l3_l2 hS_l3_l2 hR_second hS_second

end FiniteProbabilityMass

end

end Invariance.Mossel
