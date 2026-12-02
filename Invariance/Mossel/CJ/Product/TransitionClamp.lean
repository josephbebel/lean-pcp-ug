import Invariance.Mossel.CJ.AlphaFactorAbsorption
import Invariance.Mossel.CJ.Product.SmoothDerivativeGrowth
import Invariance.Mossel.SmoothedTruncation.ClampDerivativeGrowth

/-!
# Invariance bound for the transition-clamp product smoothing

This file specializes the hybrid-chain bound of the invariance principle (Theorem 4.1 of Mossel,
*Gaussian bounds for noise correlation of functions*, called CJ in Lean names) to the
coordinatewise product smoothing built from `transitionSmoothClamp lam`. For `0 < λ < 1` the
difference between the source and target expectations is at most a constant times
`λ⁻² √τ`, where `τ` bounds the low-degree influences; the last theorem absorbs the polynomial
prefactor in `d` into a single exponential base `transitionClampProductCjAbsorbBase`.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Mossel.FiniteProbabilityMass

noncomputable section

namespace VectorMultilinearCoefficientModel
open ForMathlib

variable {Ω : Type*} [Fintype Ω]
variable {m n k : ℕ}

/-- The constant `C + 3C² + C³`, where
`C = transitionSmoothClampDerivativeGrowthConstant M₀ M₁ M₂ M₃` is the derivative-growth constant
of a smooth-transition profile with derivative bounds `M₀, …, M₃`. It is the `λ`-independent
constant in the invariance bounds below. -/
def transitionClampProductLineConstant (M₀ M₁ M₂ M₃ : ℝ) : ℝ :=
  let C := transitionSmoothClampDerivativeGrowthConstant M₀ M₁ M₂ M₃
  C + 3 * C ^ (2 : ℕ) + C ^ (3 : ℕ)

theorem transitionClampProductLineConstant_nonneg
    {M₀ M₁ M₂ M₃ : ℝ}
    (H : SmoothTransitionC3DerivativeBounds M₀ M₁ M₂ M₃) :
    0 ≤ transitionClampProductLineConstant M₀ M₁ M₂ M₃ := by
  unfold transitionClampProductLineConstant
  have hC := transitionSmoothClampDerivativeGrowthConstant_nonneg H
  positivity

/--
Let `0 < λ < 1`, let the low-degree influences of `Q` be at most `τ` and its low-degree variance
at most `1`, and let `E` be a chain of hybrid expectations for the transition-clamp product
smoothing with `CJHybridProductSmoothStepData` for each step. Then there is a constant
`Cline ≥ 0` with
`|E 0 - E (n + 2)| ≤ 2 d (Cline / 6) k³ · propBddCjAlphaFactor α d · λ⁻² √τ`.
`Cline` may depend on `λ`.
-/
theorem cjProductTransitionClampEndpointError_le_oneDivSq_of_hybridStepData
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    {α τ lam : ℝ} {d : ℕ}
    (E : ℕ → ℝ)
    (hα0 : 0 < α) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hsmall : ∀ i : Fin ((n + 1) + 1), Q.lowDegreeInfluence d i ≤ τ)
    (hvar : Q.lowDegreeVariance d ≤ 1)
    (Hstep : ∀ i : Fin ((n + 1) + 1),
      CJHybridProductSmoothStepData (Ω := Ω) Q d α (transitionSmoothClamp lam)
        (E (i : ℕ)) (E ((i : ℕ) + 1)) i) :
    ∃ Cline : ℝ, 0 ≤ Cline ∧
      |E 0 - E ((n + 1) + 1)| ≤
        2 * (d : ℝ) * (Cline / 6) * (k : ℝ) ^ (3 : ℕ) *
          propBddCjAlphaFactor α d *
          ((1 / lam ^ (2 : ℕ)) * Real.sqrt τ) := by
  rcases exists_scalarProductC3Bounds_transitionSmoothClamp_derivGrowth
      hlam0 hlam1 with
    ⟨C, hC0, Hψ⟩
  let Cline : ℝ := C + 3 * C ^ (2 : ℕ) + C ^ (3 : ℕ)
  have hCline0 : 0 ≤ Cline := by
    dsimp [Cline]
    positivity
  refine ⟨Cline, hCline0, ?_⟩
  have hD3 :
      C * (1 / lam) ^ (2 : ℕ) ≤ C * (1 / lam ^ (2 : ℕ)) := by
    have hsq : (1 / lam) ^ (2 : ℕ) = 1 / lam ^ (2 : ℕ) := by
      field_simp [hlam0.ne']
    rw [hsq]
  have h :=
    Q.cjProductSmoothEndpointError_le_derivGrowthOneDivSq_of_hybridStepData
      E Hψ hα0 hC0 hlam0 (le_of_lt hlam1)
      (le_rfl : C ≤ C)
      (le_rfl : C * (1 / lam) ≤ C * (1 / lam))
      hD3
      hsmall hvar Hstep
  simpa [Cline] using h

/--
The bound of `cjProductTransitionClampEndpointError_le_oneDivSq_of_hybridStepData` with the explicit
constant `transitionClampProductLineConstant M₀ M₁ M₂ M₃` in place of `Cline`, for a
smooth-transition profile with derivative bounds `M₀, …, M₃`; this constant does not depend on
`λ`.
-/
theorem cjProductTransitionClampEndpointError_le_oneDivSq_of_profileBounds_hybridStepData
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    {α τ lam : ℝ} {d : ℕ}
    {M₀ M₁ M₂ M₃ : ℝ}
    (Hprofile : SmoothTransitionC3DerivativeBounds M₀ M₁ M₂ M₃)
    (E : ℕ → ℝ)
    (hα0 : 0 < α) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hsmall : ∀ i : Fin ((n + 1) + 1), Q.lowDegreeInfluence d i ≤ τ)
    (hvar : Q.lowDegreeVariance d ≤ 1)
    (Hstep : ∀ i : Fin ((n + 1) + 1),
      CJHybridProductSmoothStepData (Ω := Ω) Q d α (transitionSmoothClamp lam)
        (E (i : ℕ)) (E ((i : ℕ) + 1)) i) :
    |E 0 - E ((n + 1) + 1)| ≤
      2 * (d : ℝ) *
        (transitionClampProductLineConstant M₀ M₁ M₂ M₃ / 6) *
        (k : ℝ) ^ (3 : ℕ) * propBddCjAlphaFactor α d *
        ((1 / lam ^ (2 : ℕ)) * Real.sqrt τ) := by
  let C := transitionSmoothClampDerivativeGrowthConstant M₀ M₁ M₂ M₃
  have hC0 : 0 ≤ C := transitionSmoothClampDerivativeGrowthConstant_nonneg Hprofile
  have Hψ :
      ScalarProductC3Bounds (transitionSmoothClamp lam)
        C (C * (1 / lam)) (C * (1 / lam) ^ (2 : ℕ)) := by
    simpa [C] using
      scalarProductC3Bounds_transitionSmoothClamp_of_profileBounds
        Hprofile hlam0 hlam1
  have hD3 :
      C * (1 / lam) ^ (2 : ℕ) ≤ C * (1 / lam ^ (2 : ℕ)) := by
    have hsq : (1 / lam) ^ (2 : ℕ) = 1 / lam ^ (2 : ℕ) := by
      field_simp [hlam0.ne']
    rw [hsq]
  have h :=
    Q.cjProductSmoothEndpointError_le_derivGrowthOneDivSq_of_hybridStepData
      E Hψ hα0 hC0 hlam0 (le_of_lt hlam1)
      (le_rfl : C ≤ C)
      (le_rfl : C * (1 / lam) ≤ C * (1 / lam))
      hD3
      hsmall hvar Hstep
  simpa [transitionClampProductLineConstant, C] using h

/--
The bound of `cjProductTransitionClampEndpointError_le_oneDivSq_of_profileBounds_hybridStepData`
with the prefactor `2 d (Cline / 6) k³ · propBddCjAlphaFactor α d` absorbed into
`transitionClampProductCjAbsorbBase α Cline k ^ d`.
-/
theorem cjProductTransitionClampEndpointError_le_absorbed_of_profileBounds_hybridStepData
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    {α τ lam : ℝ} {d : ℕ}
    {M₀ M₁ M₂ M₃ : ℝ}
    (Hprofile : SmoothTransitionC3DerivativeBounds M₀ M₁ M₂ M₃)
    (E : ℕ → ℝ)
    (hα0 : 0 < α) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hsmall : ∀ i : Fin ((n + 1) + 1), Q.lowDegreeInfluence d i ≤ τ)
    (hvar : Q.lowDegreeVariance d ≤ 1)
    (Hstep : ∀ i : Fin ((n + 1) + 1),
      CJHybridProductSmoothStepData (Ω := Ω) Q d α (transitionSmoothClamp lam)
        (E (i : ℕ)) (E ((i : ℕ) + 1)) i) :
    |E 0 - E ((n + 1) + 1)| ≤
      transitionClampProductCjAbsorbBase α
        (transitionClampProductLineConstant M₀ M₁ M₂ M₃) k ^ d *
        ((1 / lam ^ (2 : ℕ)) * Real.sqrt τ) := by
  have hbase :=
    Q.cjProductTransitionClampEndpointError_le_oneDivSq_of_profileBounds_hybridStepData
      Hprofile E hα0 hlam0 hlam1 hsmall hvar Hstep
  have hpref :
      2 * (d : ℝ) *
          (transitionClampProductLineConstant M₀ M₁ M₂ M₃ / 6) *
          (k : ℝ) ^ (3 : ℕ) * propBddCjAlphaFactor α d
        ≤
      transitionClampProductCjAbsorbBase α
          (transitionClampProductLineConstant M₀ M₁ M₂ M₃) k ^ d :=
    transitionClampProductCjPrefactor_propBdd_le_absorbBase_pow
      α (transitionClampProductLineConstant M₀ M₁ M₂ M₃) k d
  have hscale : 0 ≤ (1 / lam ^ (2 : ℕ)) * Real.sqrt τ := by
    positivity
  calc
    |E 0 - E ((n + 1) + 1)|
        ≤
      2 * (d : ℝ) *
        (transitionClampProductLineConstant M₀ M₁ M₂ M₃ / 6) *
        (k : ℝ) ^ (3 : ℕ) * propBddCjAlphaFactor α d *
        ((1 / lam ^ (2 : ℕ)) * Real.sqrt τ) := hbase
    _ ≤
      transitionClampProductCjAbsorbBase α
        (transitionClampProductLineConstant M₀ M₁ M₂ M₃) k ^ d *
        ((1 / lam ^ (2 : ℕ)) * Real.sqrt τ) :=
        mul_le_mul_of_nonneg_right hpref hscale

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
