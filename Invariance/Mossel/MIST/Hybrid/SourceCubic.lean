import Invariance.Mossel.MIST.Hybrid.ScalarCertificate
import Invariance.Mossel.MIST.Replacement.CubicBudget

/-!
# Third moment of the active part in the ordered hybrid

In the hybrid argument for Mossel's invariance principle (Mossel, *Gaussian bounds for noise
correlation of functions*), the error of replacing coordinate `i` is controlled by the third
moment of the part of the polynomial active in coordinate `i`, evaluated with Gaussian inputs
before `i` and finite inputs from `i` on. This file defines that third moment and the matching
second moment, and shows: if the third moment is at most `propBddCjAlphaFactor α d` times the
second moment to the power `3/2`, and the second moment is at most the degree-`d` influence
`I_i`, then the third moment is at most `propBddCjAlphaFactor α d · I_i √I_i`. The step is the
monotonicity of `x ↦ x^(3/2)` on `[0, ∞)`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace MultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω]
variable {m n : ℕ}

/--
The third absolute moment of the part of `Q` active in coordinate `i`
(`Q.coordinateActivePart i`), evaluated in the ordered mixed hybrid at step `i`: coordinates
before `i` take Gaussian inputs and coordinates from `i` on take finite inputs.
-/
def orderedMixedScalarActiveMoment3
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (i : Fin (n + 1)) : ℝ :=
  gaussianMean (gaussianCoeffTargetDim (n + 1) m)
    (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
      (FiniteProbabilityMass.tensorPrefixMass probSeq n).avg
        (fun x : NonemptyTensorPowerType Ω n =>
          |(Q.coordinateActivePart i).orderedMixedScalarEval probSeq E (i : ℕ) z x| ^
            (3 : ℕ)))

/--
The second moment of the part of `Q` active in coordinate `i`, evaluated in the ordered mixed
hybrid at step `i` (Gaussian inputs before `i`, finite inputs from `i` on).
-/
def orderedMixedScalarActiveSecondMoment
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (i : Fin (n + 1)) : ℝ :=
  gaussianMean (gaussianCoeffTargetDim (n + 1) m)
    (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
      (FiniteProbabilityMass.tensorPrefixMass probSeq n).avg
        (fun x : NonemptyTensorPowerType Ω n =>
          ((Q.coordinateActivePart i).orderedMixedScalarEval probSeq E (i : ℕ) z x) ^
            (2 : ℕ)))

/--
The finite-side cubic term `mixedFiniteGaussianSourceCubic` of the ordered mixed step `i`,
averaged over the Gaussian inputs, equals `orderedMixedScalarActiveMoment3`.
-/
theorem mixedFiniteGaussianSourceCubic_orderedMixedScalarStep_eq_activeMoment3
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (i : Fin (n + 1)) :
    gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          FiniteProbabilityMass.mixedFiniteGaussianSourceCubic
            (FiniteProbabilityMass.tensorPrefixMass probSeq n)
            (probSeq i) (E i)
            (Q.orderedMixedScalarStepCoeff probSeq E i) z)
      =
    Q.orderedMixedScalarActiveMoment3 probSeq E i := by
  exact Q.mixedFiniteGaussianSourceCubic_orderedMixedScalarStep_eq_activeMoment
    probSeq E i

/--
If the active third moment is at most `propBddCjAlphaFactor α d` times the active second moment
to the power `3/2` (`hmixedL3L2`), and the active second moment is nonnegative and at most the
degree-`d` influence `I_i` (`hsecond_le`), then the active third moment is at most
`propBddCjAlphaFactor α d · I_i √I_i`.
-/
theorem orderedMixedScalarActiveMoment3_le_propBddCjAlphaFactor_lowDegreeInfluence
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (i : Fin (n + 1)) (α : ℝ) (d : ℕ)
    (hmixedL3L2 :
      Q.orderedMixedScalarActiveMoment3 probSeq E i
        ≤ propBddCjAlphaFactor α d *
          (Q.orderedMixedScalarActiveSecondMoment probSeq E i) ^ (3 / 2 : ℝ))
    (hsecond_nonneg :
      0 ≤ Q.orderedMixedScalarActiveSecondMoment probSeq E i)
    (hsecond_le :
      Q.orderedMixedScalarActiveSecondMoment probSeq E i
        ≤ Q.lowDegreeInfluence d i) :
    Q.orderedMixedScalarActiveMoment3 probSeq E i
      ≤
    propBddCjAlphaFactor α d *
      (Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i)) := by
  let J := Q.orderedMixedScalarActiveSecondMoment probSeq E i
  let I := Q.lowDegreeInfluence d i
  have hI_nonneg : 0 ≤ I := by
    exact Q.lowDegreeInfluence_nonneg d i
  have hpow :
      J ^ (3 / 2 : ℝ) ≤ I ^ (3 / 2 : ℝ) := by
    exact Real.rpow_le_rpow hsecond_nonneg hsecond_le (by norm_num)
  have hI_pow :
      I ^ (3 / 2 : ℝ) = I * Real.sqrt I := by
    exact
      VectorMultilinearCoefficientModel.rpow_three_halves_eq_mul_sqrt_of_nonneg
        hI_nonneg
  have hC : 0 ≤ propBddCjAlphaFactor α d := by
    unfold propBddCjAlphaFactor
    positivity
  calc
    Q.orderedMixedScalarActiveMoment3 probSeq E i
        ≤ propBddCjAlphaFactor α d * J ^ (3 / 2 : ℝ) := by
          simpa [J] using hmixedL3L2
    _ ≤ propBddCjAlphaFactor α d * (I * Real.sqrt I) := by
          exact mul_le_mul_of_nonneg_left (by simpa [hI_pow] using hpow) hC
    _ = propBddCjAlphaFactor α d *
          (Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i)) := by
          rfl

/--
The same bound as
`orderedMixedScalarActiveMoment3_le_propBddCjAlphaFactor_lowDegreeInfluence`, stated for the
finite-side cubic term `mixedFiniteGaussianSourceCubic`, which is the form used in
`abs_mixedFiniteGaussianZetaSource_sub_target_le_gaussianScalarStepBudget`.
-/
theorem mixedFiniteGaussianSourceCubic_orderedMixedScalarStep_le_propBddCjAlphaFactor
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (i : Fin (n + 1)) (α : ℝ) (d : ℕ)
    (hmixedL3L2 :
      Q.orderedMixedScalarActiveMoment3 probSeq E i
        ≤ propBddCjAlphaFactor α d *
          (Q.orderedMixedScalarActiveSecondMoment probSeq E i) ^ (3 / 2 : ℝ))
    (hsecond_nonneg :
      0 ≤ Q.orderedMixedScalarActiveSecondMoment probSeq E i)
    (hsecond_le :
      Q.orderedMixedScalarActiveSecondMoment probSeq E i
        ≤ Q.lowDegreeInfluence d i) :
    gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          FiniteProbabilityMass.mixedFiniteGaussianSourceCubic
            (FiniteProbabilityMass.tensorPrefixMass probSeq n)
            (probSeq i) (E i)
            (Q.orderedMixedScalarStepCoeff probSeq E i) z)
      ≤
    propBddCjAlphaFactor α d *
      (Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i)) := by
  rw [Q.mixedFiniteGaussianSourceCubic_orderedMixedScalarStep_eq_activeMoment3
    probSeq E i]
  exact Q.orderedMixedScalarActiveMoment3_le_propBddCjAlphaFactor_lowDegreeInfluence
    probSeq E i α d hmixedL3L2 hsecond_nonneg hsecond_le

end MultilinearCoefficientModel

end

end Invariance.Mossel
