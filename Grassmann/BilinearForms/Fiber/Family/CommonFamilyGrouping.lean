import Probability.Average.Basic
import Grassmann.BilinearForms.Fiber.Family.NoncommonFactorSupport
import Grassmann.BilinearForms.Fiber.Family.NoncommonAggregate

/-! HR3.14--16: exact signed common-P family grouping. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical
open scoped BigOperators

def tensorCommonPFamilySpace {p q r : ℕ} (u : Fin p → F2)
    (b b' : NonzeroVector q) : Submodule F2 (TensorSpace p q r) :=
  (tensorStrip u 0 ⊔ tensorStrip 0 b.val) ⊔ tensorStrip 0 b'.val

/-- The physical family product includes every nonzero split a+a'=u. -/
def tensorCommonPFamilyProduct {p q r : ℕ} (f : TensorSpace p q r → ℝ)
    (u : Fin p → F2) (b b' : NonzeroVector q) (x : TensorSpace p q r) : ℝ :=
  ∑ a : NonzeroVector p, ∑ a' : NonzeroVector p,
    if a.val + a'.val = u then
      softTensorProjection Finset.univ (tensorCenteredStripProjection a b f) x *
      softTensorProjection Finset.univ (tensorCenteredStripProjection a' b' f) x
    else 0

/-- The actual common-P group retains each complete signed convolution. -/
def tensorCommonPFamilyConvolution {p q r : ℕ} (f : TensorSpace p q r → ℝ)
    (u : Fin p → F2) (b b' : NonzeroVector q) (X : TensorSpace p q r) : ℝ :=
  ∑ a : NonzeroVector p, ∑ a' : NonzeroVector p,
    if a.val + a'.val = u ∧ tensorCommonPCofactor X a.val a'.val b.val b'.val then
      tensorSoftStripPairConvolution f (a,b) (a',b') X
    else 0

/-- Fourier linearity forms the complete family product before any square. -/
theorem tensorFourierCoeff_commonPFamilyProduct {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) (u : Fin p → F2) (b b' : NonzeroVector q)
    (X : TensorSpace p q r) :
    tensorFourierCoeff (tensorCommonPFamilyProduct f u b b') X =
      ∑ a : NonzeroVector p, ∑ a' : NonzeroVector p,
        if a.val + a'.val = u then tensorSoftStripPairConvolution f (a,b) (a',b') X else 0 := by
  unfold tensorCommonPFamilyProduct
  rw [tensorFourierCoeff_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [tensorFourierCoeff_sum]
  apply Finset.sum_congr rfl
  intro a' _
  by_cases h : a.val + a'.val = u
  · simp only [h, ite_true, tensorFourierCoeff_mul, tensorSoftStripPairConvolution]
  · simp [h, tensorFourierCoeff, matrixFourierCoeff, Probability.avg]

/-- At a fixed group label, commonP is one frequency-space guard, independent
of the retained split. This is the signed HR3.16 coefficient identity. -/
theorem tensorCommonPFamilyConvolution_eq_fourier {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) (u : Fin p → F2) (b b' : NonzeroVector q)
    (X : TensorSpace p q r) :
    tensorCommonPFamilyConvolution f u b b' X =
      if X ∈ tensorCommonPFamilySpace u b b' then
        tensorFourierCoeff (tensorCommonPFamilyProduct f u b b') X else 0 := by
  rw [tensorFourierCoeff_commonPFamilyProduct]
  unfold tensorCommonPFamilyConvolution
  by_cases hX : X ∈ tensorCommonPFamilySpace u b b'
  · rw [ite_eq_left hX]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro a' _
    by_cases hs : a.val + a'.val = u
    · have hc : tensorCommonPCofactor X a.val a'.val b.val b'.val := by
        unfold tensorCommonPCofactor
        rw [hs]
        exact hX
      simp [hs, hc]
    · simp [hs]
  · rw [ite_eq_right hX]
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro a' _
    by_cases hs : a.val + a'.val = u
    · have hc : ¬ tensorCommonPCofactor X a.val a'.val b.val b'.val := by
        unfold tensorCommonPCofactor
        rw [hs]
        exact hX
      simp [hs, hc]
    · simp [hs]

/-- Parseval for a single whole common-P group; no sum over group labels
or deletion of the later rank-three output guard is asserted. -/
theorem tensorCommonPFamilyConvolution_energy {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) (u : Fin p → F2) (b b' : NonzeroVector q) :
    (∑ X : TensorSpace p q r, tensorCommonPFamilyConvolution f u b b' X ^ 2) =
      Probability.avg (fun x => tensorSubmoduleProjection (tensorCommonPFamilySpace u b b')
        (tensorCommonPFamilyProduct f u b b') x ^ 2) := by
  rw [tensorFourier_parseval]
  apply Finset.sum_congr rfl
  intro X _
  rw [tensorFourierCoeff_tensorSubmoduleProjection, tensorCommonPFamilyConvolution_eq_fourier]

end Grassmann.BilinearForms
