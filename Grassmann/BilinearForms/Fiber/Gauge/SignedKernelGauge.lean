import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Fiber.Gauge.TensorGaugeOperator
import Grassmann.BilinearForms.Fiber.Fourier.TensorFourierProduct

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean Classical
open scoped BigOperators

/-- The exact conditional-square version of the signed gauge operator. -/
theorem tensor_gaugeOperator_le_conditional_square {p q r : ℕ}
    (g : TensorSpace p q r → ℝ) (H : Submodule F2 (TensorSpace p q r))
    (u : H → ℝ) (Delta : ℝ)
    (hDelta : ∀ x, tensorSubmoduleProjection H (fun y => g y ^ 2) x ≤ Delta) :
    (∑ B : TensorSpace p q r,
      (∑ z : H, u z * tensorFourierCoeff g (B + z.1)) ^ 2) ≤
      Delta * ∑ z : H, u z ^ 2 := by
  let f := g
  have hshift (z w : H) :
      (∑ B : TensorSpace p q r, tensorFourierCoeff f (B + z.1) *
        tensorFourierCoeff f (B + w.1)) = tensorFourierCoeff (fun y => g y ^ 2) (z + w).1 := by
    have hz : z.1 + z.1 = 0 := by ext i j k; exact f2_add_self _
    have he (B : TensorSpace p q r) : B + z.1 + (z.1 + w.1) = B + w.1 := by
      rw [add_assoc B z.1, ← add_assoc z.1 z.1 w.1, hz, zero_add]
    have ht := Equiv.sum_comp (Equiv.addRight z.1)
      (fun B => tensorFourierCoeff f B * tensorFourierCoeff f (B + (z.1 + w.1)))
    simp only [Equiv.coe_addRight, he] at ht
    rw [ht]
    rw [← tensorFourierCoeff_mul]
    congr 1
    funext y
    ring
  have hgram : (∑ B : TensorSpace p q r,
      (∑ z : H, u z * tensorFourierCoeff f (B + z.1)) ^ 2) =
      ∑ z : H, ∑ w : H, u z * u w * tensorFourierCoeff (fun y => g y ^ 2) (z + w).1 := by
    simp_rw [pow_two, Finset.sum_mul_sum, mul_mul_mul_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    rw [← Finset.mul_sum, hshift]
    simp only [pow_two]
  change (∑ B : TensorSpace p q r,
    (∑ z : H, u z * tensorFourierCoeff f (B + z.1)) ^ 2) ≤ _
  rw [hgram]
  have hcondition :
      (∑ z : H, ∑ w : H, u z * u w * tensorFourierCoeff (fun y => g y ^ 2) (z + w).1) =
      Probability.avg (fun x => tensorSubmoduleProjection H (fun y => g y ^ 2) x *
        (∑ z : H, u z * tensorCharacter z.1 x) ^ 2) := by
    rw [tensorSubmodulePolynomial_weighted_second_moment]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro w _
    rw [tensorFourierCoeff_tensorSubmoduleProjection, ite_eq_left (z + w).property]
  rw [hcondition]
  calc
    _ ≤ Probability.avg (fun x => Delta * (∑ z : H, u z * tensorCharacter z.1 x) ^ 2) := by
      apply Probability.avg_le_avg
      intro x
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact hDelta x
    _ = _ := by rw [Probability.avg_mul_left, tensorSubmodulePolynomial_second_moment]


/-- The explicit signed sum of physical translations. -/
def tensorSignedTranslate {p q r : ℕ} {Z : Type*} [Fintype Z]
    (k : Z → ℝ) (shift : Z → TensorSpace p q r) (f : TensorSpace p q r → ℝ)
    (x : TensorSpace p q r) : ℝ := ∑ z, k z * f (x + shift z)

/-- Weighted Cauchy--Schwarz retains the original bounded function. -/
theorem tensorSignedTranslate_sq_le {p q r : ℕ} {Z : Type*} [Fintype Z]
    (k : Z → ℝ) (shift : Z → TensorSpace p q r) (f : TensorSpace p q r → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : TensorSpace p q r) :
    tensorSignedTranslate k shift f x ^ 2 ≤
      (∑ z, |k z|) * ∑ z, |k z| * f (x + shift z) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro z _
    exact abs_nonneg _
  · intro z _
    exact mul_nonneg (abs_nonneg _) (hf _).1
  · intro z _
    have hsq : f (x + shift z) ^ 2 ≤ f (x + shift z) := by
      nlinarith [(hf (x + shift z)).1, (hf (x + shift z)).2]
    have h := mul_le_mul_of_nonneg_left hsq (sq_nonneg (k z))
    rw [mul_pow]
    nlinarith [sq_abs (k z)]

/-- Complete conditional projection commutes with each actual translation. -/
theorem tensorSubmoduleProjection_translate {p q r : ℕ}
    (H : Submodule F2 (TensorSpace p q r)) (f : TensorSpace p q r → ℝ)
    (z x : TensorSpace p q r) :
    tensorSubmoduleProjection H (fun y => f (y + z)) x =
      tensorSubmoduleProjection H f (x + z) := by
  rw [tensorSubmoduleProjection_eq_kernel_avg, tensorSubmoduleProjection_eq_kernel_avg]
  congr 1
  have hz : z + z = 0 := by ext i j k; exact f2_add_self _
  have he (y : TensorSpace p q r) : y + z + (x + z) = y + x := by
    calc
      _ = y + x + (z + z) := by abel
      _ = _ := by rw [hz, add_zero]
  have h := Probability.avg_equiv (Equiv.addRight z)
    (fun y => f y * tensorPacketKernelIndicator H (y + (x + z)))
  simp only [Equiv.coe_addRight, he] at h
  exact h

/-- The signed translation kernel has a bounded actual conditional square. -/
theorem tensorSignedTranslate_conditional_sq_le {p q r : ℕ} {Z : Type*} [Fintype Z]
    (k : Z → ℝ) (shift : Z → TensorSpace p q r) (f : TensorSpace p q r → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (H : Submodule F2 (TensorSpace p q r)) (Delta : ℝ)
    (hDelta : ∀ x, tensorSubmoduleProjection H f x ≤ Delta)
    (x : TensorSpace p q r) :
    tensorSubmoduleProjection H (fun y => tensorSignedTranslate k shift f y ^ 2) x ≤
      (∑ z, |k z|) ^ 2 * Delta := by
  let L := ∑ z, |k z|
  have hL : 0 ≤ L := Finset.sum_nonneg (fun z _ => abs_nonneg _)
  calc
    _ ≤ (Fintype.card H : ℝ) * Probability.avg (fun y =>
        (L * ∑ z, |k z| * f (y + shift z)) * tensorPacketKernelIndicator H (y + x)) := by
      rw [tensorSubmoduleProjection_eq_kernel_avg]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Probability.avg_le_avg
      intro y
      apply mul_le_mul_of_nonneg_right (tensorSignedTranslate_sq_le k shift f hf y)
      unfold tensorPacketKernelIndicator
      split <;> norm_num
    _ = L * ∑ z, |k z| * tensorSubmoduleProjection H (fun y => f (y + shift z)) x := by
      simp_rw [tensorSubmoduleProjection_eq_kernel_avg]
      simp_rw [mul_assoc, Finset.sum_mul, Probability.avg_mul_left, Probability.avg_sum_comm]
      simp_rw [mul_assoc, Probability.avg_mul_left, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ ≤ L * ∑ z, |k z| * Delta := by
      apply mul_le_mul_of_nonneg_left _ hL
      apply Finset.sum_le_sum
      intro z _
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [tensorSubmoduleProjection_translate]
      exact hDelta _
    _ = _ := by rw [← Finset.sum_mul]; dsimp only [L]; ring

/-- Section 4, Theorem 4.1: every explicit signed translation kernel obeys
this fixed-gauge bound for the original bounded function. -/
theorem tensorSignedTranslate_gaugeOperator_le {p q r : ℕ} {Z : Type*} [Fintype Z]
    (k : Z → ℝ) (shift : Z → TensorSpace p q r) (f : TensorSpace p q r → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (H : Submodule F2 (TensorSpace p q r)) (u : H → ℝ) (Delta : ℝ)
    (hDelta : ∀ x, tensorFiberDensity H f x ≤ Delta) :
    (∑ B : TensorSpace p q r,
      (∑ h : H, u h * tensorFourierCoeff (tensorSignedTranslate k shift f) (B + h.1)) ^ 2) ≤
      (∑ z, |k z|) ^ 2 * Delta * ∑ h : H, u h ^ 2 := by
  apply tensor_gaugeOperator_le_conditional_square
  intro x
  apply tensorSignedTranslate_conditional_sq_le k shift f hf H Delta
  intro y
  rw [tensorSubmoduleProjection_eq_fiberDensity]
  exact hDelta y

/-- Fourier translation keeps the character phase of the physical shift. -/
theorem tensorFourierCoeff_translate {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) (z A : TensorSpace p q r) :
    tensorFourierCoeff (fun x => f (x + z)) A =
      tensorCharacter A z * tensorFourierCoeff f A := by
  rw [tensorFourierCoeff_eq_avg_mul_character, tensorFourierCoeff_eq_avg_mul_character]
  have hz : z + z = 0 := by ext i j k; exact f2_add_self _
  have h := Probability.avg_equiv (Equiv.addRight z)
    (fun x => f (x + z) * tensorCharacter A x)
  simp only [Equiv.coe_addRight, add_assoc, hz, add_zero, tensorCharacter_add] at h
  rw [← h, ← Probability.avg_mul_left]
  apply Probability.avg_eq_of_const
  intro x
  ring

/-- The exact Fourier multiplier of an explicit signed translation tape. -/
theorem tensorFourierCoeff_tensorSignedTranslate {p q r : ℕ} {Z : Type*} [Fintype Z]
    (k : Z → ℝ) (shift : Z → TensorSpace p q r) (f : TensorSpace p q r → ℝ)
    (A : TensorSpace p q r) :
    tensorFourierCoeff (tensorSignedTranslate k shift f) A =
      (∑ z, k z * tensorCharacter A (shift z)) * tensorFourierCoeff f A := by
  rw [tensorFourierCoeff_eq_avg_mul_character]
  unfold tensorSignedTranslate
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Probability.avg_mul_left, ← tensorFourierCoeff_eq_avg_mul_character,
    tensorFourierCoeff_translate]

/-- The literal normalized annihilator kernel of the complete D projector. -/
def tensorProjectionKernel {p q r : ℕ} (D : Submodule F2 (TensorSpace p q r))
    (z : TensorSpace p q r) : ℝ :=
  (Fintype.card D : ℝ) / Fintype.card (TensorSpace p q r) * tensorPacketKernelIndicator D z

theorem tensorProjectionKernel_nonneg {p q r : ℕ}
    (D : Submodule F2 (TensorSpace p q r)) (z : TensorSpace p q r) :
    0 ≤ tensorProjectionKernel D z := by
  unfold tensorProjectionKernel tensorPacketKernelIndicator
  split <;> positivity

/-- Complete projection has an actual translation kernel of total mass one. -/
theorem tensorProjectionKernel_mass {p q r : ℕ}
    (D : Submodule F2 (TensorSpace p q r)) :
    ∑ z, |tensorProjectionKernel D z| = 1 := by
  simp_rw [abs_of_nonneg (tensorProjectionKernel_nonneg D _)]
  unfold tensorProjectionKernel
  rw [← Finset.mul_sum]
  have h := avg_tensorPacketKernelIndicator_translate D 0
  simp only [add_zero] at h
  unfold Probability.avg at h
  have hD : (Fintype.card D : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ = (Fintype.card D : ℝ) *
        ((∑ z, tensorPacketKernelIndicator D z) / Fintype.card (TensorSpace p q r)) := by ring
    _ = _ := by rw [h]; field_simp

/-- Actual kernel realization of the complete subspace projection. -/
theorem tensorSignedTranslate_projectionKernel {p q r : ℕ}
    (D : Submodule F2 (TensorSpace p q r)) (f : TensorSpace p q r → ℝ)
    (x : TensorSpace p q r) :
    tensorSignedTranslate (tensorProjectionKernel D) id f x = tensorSubmoduleProjection D f x := by
  rw [tensorSubmoduleProjection_eq_kernel_avg]
  have hx : x + x = 0 := by ext i j k; exact f2_add_self _
  have h := Probability.avg_equiv (Equiv.addRight x)
    (fun y => f y * tensorPacketKernelIndicator D (y + x))
  simp only [Equiv.coe_addRight, add_assoc, hx, add_zero] at h
  rw [← h]
  unfold tensorSignedTranslate tensorProjectionKernel Probability.avg
  simp only [id_eq]
  rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  rw [add_comm x z]
  ring

/-- Equation (11): a signed translation tape is bounded on the actual
vector-valued fourth moment. This does not assert the centered square-function estimate. -/
theorem tensorSignedTranslate_squareFunction_le {p q r : ℕ}
    {Z I : Type*} [Fintype Z] [Fintype I]
    (k : Z → ℝ) (shift : Z → TensorSpace p q r) (v : I → TensorSpace p q r → ℝ) :
    Probability.avg (fun x => (∑ i, tensorSignedTranslate k shift (v i) x ^ 2) ^ 2) ≤
      (∑ z, |k z|) ^ 4 * Probability.avg (fun x => (∑ i, v i x ^ 2) ^ 2) := by
  let L := ∑ z, |k z|
  have hL : 0 ≤ L := Finset.sum_nonneg (fun z _ => abs_nonneg _)
  have hpoint (x : TensorSpace p q r) :
      (∑ i, tensorSignedTranslate k shift (v i) x ^ 2) ^ 2 ≤
        L ^ 3 * ∑ z, |k z| * (∑ i, v i (x + shift z) ^ 2) ^ 2 := by
    have hfirst (i : I) : tensorSignedTranslate k shift (v i) x ^ 2 ≤
        L * ∑ z, |k z| * v i (x + shift z) ^ 2 := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · intro z _; exact abs_nonneg _
      · intro z _; positivity
      · intro z _
        rw [mul_pow]
        nlinarith [sq_abs (k z)]
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hfirst i)
    rw [← Finset.mul_sum, Finset.sum_comm] at hsum
    simp_rw [← Finset.mul_sum] at hsum
    have hsq := pow_le_pow_left₀
      (Finset.sum_nonneg (fun i _ => sq_nonneg _)) hsum 2
    have hsecond : (∑ z, |k z| * ∑ i, v i (x + shift z) ^ 2) ^ 2 ≤
        L * ∑ z, |k z| * (∑ i, v i (x + shift z) ^ 2) ^ 2 := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · intro z _; exact abs_nonneg _
      · intro z _; positivity
      · intro z _; ring_nf; exact le_rfl
    have hh := mul_le_mul_of_nonneg_left hsecond (sq_nonneg L)
    rw [mul_pow] at hsq
    nlinarith only [hsq, hh]
  calc
    _ ≤ Probability.avg (fun x => L ^ 3 * ∑ z, |k z| *
        (∑ i, v i (x + shift z) ^ 2) ^ 2) := Probability.avg_le_avg hpoint
    _ = L ^ 3 * ∑ z, |k z| * Probability.avg (fun x =>
        (∑ i, v i (x + shift z) ^ 2) ^ 2) := by
      rw [Probability.avg_mul_left, Probability.avg_sum_comm]
      simp_rw [Probability.avg_mul_left]
    _ = L ^ 3 * ∑ z, |k z| * Probability.avg (fun x => (∑ i, v i x ^ 2) ^ 2) := by
      congr 1
      apply Finset.sum_congr rfl
      intro z _
      congr 1
      exact Probability.avg_equiv (Equiv.addRight (shift z)) (fun x => (∑ i, v i x ^ 2) ^ 2)
    _ = _ := by rw [← Finset.sum_mul]; dsimp only [L]; ring

end Grassmann.BilinearForms
