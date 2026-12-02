import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Fiber.Filter.TensorFilterKernel
import Grassmann.BilinearForms.Fiber.Strip.CenteredStripSquareFunction

/-! Signed strip-pair convolution, its support, and the energy identity over all strip pairs. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Anchors Classical
open scoped BigOperators

/-- The literal full polynomial filter multiplies each original Fourier coefficient. -/
theorem tensorFourierCoeff_softTensorProjection_univ {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) (A : TensorSpace p q r) :
    tensorFourierCoeff (softTensorProjection Finset.univ f) A =
      tensorSoftMultiplier A * tensorFourierCoeff f A := by
  have hchar (B : TensorSpace p q r) :
      tensorFourierCoeff (tensorCharacter B) A = if B = A then 1 else 0 := by
    unfold tensorFourierCoeff tensorCharacter
    simp [matrixFourierCoeff_character]
  unfold softTensorProjection
  rw [tensorFourierCoeff_sum]
  simp_rw [tensorFourierCoeff_const_mul, hchar]
  simp

/-- A nonzero actual softened-strip coefficient retains the genuine strip
membership and all three strict high-rank conditions. -/
theorem tensorSoftCentered_coefficient_ne_zero_support {p q r : ℕ}
    (a : NonzeroVector p) (b : NonzeroVector q) (f : TensorSpace p q r → ℝ)
    (A : TensorSpace p q r)
    (h : tensorFourierCoeff
      (softTensorProjection Finset.univ (tensorCenteredStripProjection a b f)) A ≠ 0) :
    A ∈ tensorStrip a.val b.val ∧
      4 < (tensorFlattenU p q r A).rank ∧
      4 < (tensorFlattenV p q r A).rank ∧
      4 < (tensorFlattenUV p q r A).rank := by
  rw [tensorFourierCoeff_softTensorProjection_univ] at h
  have hm := (mul_ne_zero_iff.mp h).1
  have hc := (mul_ne_zero_iff.mp h).2
  rw [tensorFourierCoeff_centeredStrip] at hc
  have hs : A ∈ tensorStrip a.val 0 ⊔ tensorStrip 0 b.val := by
    by_contra hn
    simp [hn] at hc
  rw [tensorStrip_sup_axes] at hs
  refine ⟨hs, ?_, ?_, ?_⟩
  · by_contra hlow
    exact hm (tensorSoftMultiplier_low A (Or.inl (Nat.le_of_not_gt hlow)))
  · by_contra hlow
    exact hm (tensorSoftMultiplier_low A (Or.inr (Or.inl (Nat.le_of_not_gt hlow))))
  · by_contra hlow
    exact hm (tensorSoftMultiplier_low A (Or.inr (Or.inr (Nat.le_of_not_gt hlow))))

/-- C_st(X): the complete signed convolution, before any pair-level square. -/
def tensorSoftStripPairConvolution {p q r : ℕ} (f : TensorSpace p q r → ℝ)
    (s t : NonzeroVector p × NonzeroVector q) (X : TensorSpace p q r) : ℝ :=
  ∑ A : TensorSpace p q r,
    tensorFourierCoeff (softTensorProjection Finset.univ
      (tensorCenteredStripProjection s.1 s.2 f)) A *
    tensorFourierCoeff (softTensorProjection Finset.univ
      (tensorCenteredStripProjection t.1 t.2 f)) (A + X)

/-- A nonzero complete convolution has an actual high-supported input witness;
this support argument does not replace its signed value by individual terms. -/
theorem tensorSoftStripPairConvolution_ne_zero_witness {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) (s t : NonzeroVector p × NonzeroVector q)
    (X : TensorSpace p q r) (h : tensorSoftStripPairConvolution f s t X ≠ 0) :
    ∃ A : TensorSpace p q r,
      (A ∈ tensorStrip s.1.val s.2.val ∧
        4 < (tensorFlattenU p q r A).rank ∧ 4 < (tensorFlattenV p q r A).rank ∧
        4 < (tensorFlattenUV p q r A).rank) ∧
      (A + X ∈ tensorStrip t.1.val t.2.val ∧
        4 < (tensorFlattenU p q r (A + X)).rank ∧
        4 < (tensorFlattenV p q r (A + X)).rank ∧
        4 < (tensorFlattenUV p q r (A + X)).rank) := by
  obtain ⟨A, _, hA⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨A, tensorSoftCentered_coefficient_ne_zero_support s.1 s.2 f A
      (mul_ne_zero_iff.mp hA).1,
    tensorSoftCentered_coefficient_ne_zero_support t.1 t.2 f (A + X)
      (mul_ne_zero_iff.mp hA).2⟩

/-- The total energy of complete signed strip-pair convolutions is exactly
the actual softened square function's second moment. -/
theorem tensorSoftStripPairConvolution_energy {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) :
    (∑ s : NonzeroVector p × NonzeroVector q,
      ∑ t : NonzeroVector p × NonzeroVector q,
        ∑ X : TensorSpace p q r, tensorSoftStripPairConvolution f s t X ^ 2) =
      Probability.avg (fun x => (∑ a : NonzeroVector p, ∑ b : NonzeroVector q,
        softTensorProjection Finset.univ (tensorCenteredStripProjection a b f) x ^ 2)^2) := by
  simp_rw [tensorSoftStripPairConvolution, ← tensorFourier_product_moment]
  simp_rw [← Probability.avg_sum_comm]
  apply Probability.avg_eq_of_const
  intro x
  rw [← Fintype.sum_prod_type (fun ab : NonzeroVector p × NonzeroVector q =>
    softTensorProjection Finset.univ (tensorCenteredStripProjection ab.1 ab.2 f) x ^ 2)]
  rw [pow_two, Finset.sum_mul_sum]

end Grassmann.BilinearForms
