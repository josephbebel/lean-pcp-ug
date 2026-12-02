import Invariance.Mossel.CJ.Product.Hybrid
import Invariance.Mossel.CJ.Product.LineConstants

/-!
# Product-smoother invariance bound from scalar derivative growth

This file puts the ordered-hybrid invariance bound for product smoothers
(`cjProductSmoothEndpointError_le_propBddAlphaFactor_of_hybridStepData`) into the `λ^{-2}` form
required by the `truncProd` case of Theorem 4.2 of Mossel, *Gaussian bounds for noise
correlation of functions*. The only analytic input is the scalar derivative-growth estimate for
the chosen smoother; for the transition clamp it is
`exists_scalarProductC3Bounds_transitionSmoothClamp_derivGrowth` in
`Invariance.Mossel.SmoothedTruncation.ClampDerivativeGrowth`.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Mossel.FiniteProbabilityMass

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω]
variable {m n k : ℕ}

/--
Ordered-hybrid invariance bound for a product smoother, with the product-line cubic constant
replaced by a supplied bound `Cline * λ^{-2}`:
`|E 0 - E (n + 2)| ≤ 2 d (Cline / 6) k³ propBddCjAlphaFactor α d λ^{-2} √τ`.
-/
theorem cjProductSmoothEndpointError_le_lineOneDivSq_of_hybridStepData
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    {α τ lam Cline : ℝ} {d : ℕ} {ψ : ℝ → ℝ} {D₁ D₂ D₃ : ℝ}
    (E : ℕ → ℝ)
    (Hψ : ScalarProductC3Bounds ψ D₁ D₂ D₃)
    (hα0 : 0 < α)
    (hline :
      productLineThirdConstant D₁ D₂ D₃ ≤ Cline * (1 / lam ^ (2 : ℕ)))
    (hsmall : ∀ i : Fin ((n + 1) + 1), Q.lowDegreeInfluence d i ≤ τ)
    (hvar : Q.lowDegreeVariance d ≤ 1)
    (Hstep : ∀ i : Fin ((n + 1) + 1),
      CJHybridProductSmoothStepData (Ω := Ω) Q d α ψ
        (E (i : ℕ)) (E ((i : ℕ) + 1)) i) :
    |E 0 - E ((n + 1) + 1)| ≤
      2 * (d : ℝ) * (Cline / 6) * (k : ℝ) ^ (3 : ℕ) *
        propBddCjAlphaFactor α d *
        ((1 / lam ^ (2 : ℕ)) * Real.sqrt τ) := by
  have hbase :=
    Q.cjProductSmoothEndpointError_le_propBddAlphaFactor_of_hybridStepData
      E Hψ hα0 hsmall hvar Hstep
  let F : ℝ :=
    2 * (d : ℝ) * (k : ℝ) ^ (3 : ℕ) *
      propBddCjAlphaFactor α d * Real.sqrt τ
  have hfactor_nonneg : 0 ≤ F := by
    dsimp [F, propBddCjAlphaFactor]
    positivity
  have hline_div :
      productLineThirdConstant D₁ D₂ D₃ / 6
        ≤ (Cline * (1 / lam ^ (2 : ℕ))) / 6 := by
    exact div_le_div_of_nonneg_right hline (by norm_num)
  have hmul :
      F * (productLineThirdConstant D₁ D₂ D₃ / 6)
        ≤ F * ((Cline * (1 / lam ^ (2 : ℕ))) / 6) :=
    mul_le_mul_of_nonneg_left hline_div hfactor_nonneg
  calc
    |E 0 - E ((n + 1) + 1)|
        ≤
      2 * (d : ℝ) * (productLineThirdConstant D₁ D₂ D₃ / 6) *
        (k : ℝ) ^ (3 : ℕ) * propBddCjAlphaFactor α d *
        Real.sqrt τ := hbase
    _ =
      F * (productLineThirdConstant D₁ D₂ D₃ / 6) := by
        dsimp [F]
        ring
    _ ≤ F * ((Cline * (1 / lam ^ (2 : ℕ))) / 6) := hmul
    _ =
      2 * (d : ℝ) * (Cline / 6) * (k : ℝ) ^ (3 : ℕ) *
        propBddCjAlphaFactor α d *
        ((1 / lam ^ (2 : ℕ)) * Real.sqrt τ) := by
        dsimp [F]
        ring

/--
Ordered-hybrid invariance bound for a product smoother from scalar derivative growth bounds
`D₁ ≤ C`, `D₂ ≤ C / λ` and `D₃ ≤ C / λ^2`, for `0 < λ ≤ 1`.
-/
theorem cjProductSmoothEndpointError_le_derivGrowthOneDivSq_of_hybridStepData
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    {α τ lam C : ℝ} {d : ℕ} {ψ : ℝ → ℝ} {D₁ D₂ D₃ : ℝ}
    (E : ℕ → ℝ)
    (Hψ : ScalarProductC3Bounds ψ D₁ D₂ D₃)
    (hα0 : 0 < α)
    (hC : 0 ≤ C) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hD₁ : D₁ ≤ C)
    (hD₂ : D₂ ≤ C * (1 / lam))
    (hD₃ : D₃ ≤ C * (1 / lam ^ (2 : ℕ)))
    (hsmall : ∀ i : Fin ((n + 1) + 1), Q.lowDegreeInfluence d i ≤ τ)
    (hvar : Q.lowDegreeVariance d ≤ 1)
    (Hstep : ∀ i : Fin ((n + 1) + 1),
      CJHybridProductSmoothStepData (Ω := Ω) Q d α ψ
        (E (i : ℕ)) (E ((i : ℕ) + 1)) i) :
    |E 0 - E ((n + 1) + 1)| ≤
      2 * (d : ℝ) * ((C + 3 * C ^ (2 : ℕ) + C ^ (3 : ℕ)) / 6) *
        (k : ℝ) ^ (3 : ℕ) * propBddCjAlphaFactor α d *
        ((1 / lam ^ (2 : ℕ)) * Real.sqrt τ) := by
  have hline :
      productLineThirdConstant D₁ D₂ D₃
        ≤ (C + 3 * C ^ (2 : ℕ) + C ^ (3 : ℕ)) *
          (1 / lam ^ (2 : ℕ)) :=
    productLineThirdConstant_le_one_div_sq_of_derivGrowth
      hC hlam0 hlam1 Hψ.deriv_nonneg Hψ.deriv2_nonneg hD₁ hD₂ hD₃
  exact Q.cjProductSmoothEndpointError_le_lineOneDivSq_of_hybridStepData
    E Hψ hα0 hline hsmall hvar Hstep

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
