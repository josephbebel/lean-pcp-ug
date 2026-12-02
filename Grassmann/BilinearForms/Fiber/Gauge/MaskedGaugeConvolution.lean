import Probability.Average.IndicatorHolder
import Grassmann.BilinearForms.Fiber.Gauge.GaugeConvolution
import Grassmann.BilinearForms.Fiber.Gauge.TensorGaugeOperator
import Mathlib.Algebra.Order.Chebyshev

/-! Signed gauge masks with a bounded number of holes on each active coset. -/

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms Boolean
open scoped BigOperators

/-- The removed signed coefficient products have an aggregate square bounded
by the number of holes times the actual discarded Fourier energy. Entirely
removed cosets do not contribute to the retained operator. -/
theorem sum_gaugeMask_defect_sq_le_discardedEnergy {p q r : ℕ}
    (c : TensorSpace p q r → ℝ) (H : Submodule F2 (TensorSpace p q r))
    (Lambda : Finset (TensorSpace p q r)) (K : ℕ)
    (hholes : ∀ B : TensorSpace p q r, (∃ z : H, B + z.val ∈ Lambda) →
      (Finset.univ.filter (fun z : H => B + z.val ∉ Lambda)).card ≤ K)
    (u : H → ℝ) :
    (∑ B : TensorSpace p q r, if ∃ z : H, B + z.val ∈ Lambda then
      (∑ z : H, if B + z.val ∈ Lambda then 0 else u z * c (B + z.val)) ^ 2 else 0) ≤
      (K : ℝ) * (∑ D : TensorSpace p q r, if D ∈ Lambda then 0 else c D ^ 2) *
        ∑ z : H, u z ^ 2 := by
  classical
  have hpoint (B : TensorSpace p q r) :
      (if ∃ z : H, B + z.val ∈ Lambda then
        (∑ z : H, if B + z.val ∈ Lambda then 0 else u z * c (B + z.val)) ^ 2 else 0) ≤
      (K : ℝ) * ∑ z : H,
        if B + z.val ∈ Lambda then 0 else (u z * c (B + z.val)) ^ 2 := by
    by_cases ha : ∃ z : H, B + z.val ∈ Lambda
    · let holes := Finset.univ.filter (fun z : H => B + z.val ∉ Lambda)
      have hcard : (holes.card : ℝ) ≤ K := by exact_mod_cast hholes B ha
      have hcs := sq_sum_le_card_mul_sum_sq (s := holes)
        (f := fun z : H => u z * c (B + z.val))
      have hnonneg : 0 ≤ ∑ z ∈ holes, (u z * c (B + z.val)) ^ 2 :=
        Finset.sum_nonneg (fun z _ => sq_nonneg _)
      have hbound := hcs.trans (mul_le_mul_of_nonneg_right hcard hnonneg)
      simp only [holes, Finset.sum_filter, ite_not] at hbound
      simp only [ite_eq_left ha]
      exact hbound
    · simp only [ite_eq_right ha]
      apply mul_nonneg (Nat.cast_nonneg _)
      apply Finset.sum_nonneg
      intro z _
      split_ifs <;> positivity
  have hshift (z : H) :
      (∑ B : TensorSpace p q r,
        if B + z.val ∈ Lambda then 0 else (u z * c (B + z.val)) ^ 2) =
      u z ^ 2 * ∑ D : TensorSpace p q r, if D ∈ Lambda then 0 else c D ^ 2 := by
    simp_rw [mul_pow]
    rw [show (fun B : TensorSpace p q r =>
        if B + z.val ∈ Lambda then 0 else u z ^ 2 * c (B + z.val) ^ 2) =
        fun B => u z ^ 2 * (if B + z.val ∈ Lambda then 0 else c (B + z.val) ^ 2) by
      funext B
      split_ifs <;> simp]
    rw [← Finset.mul_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.addRight z.val)
      (fun D : TensorSpace p q r => if D ∈ Lambda then (0 : ℝ) else c D ^ 2)
  calc
    _ ≤ ∑ B : TensorSpace p q r, (K : ℝ) * ∑ z : H,
        if B + z.val ∈ Lambda then 0 else (u z * c (B + z.val)) ^ 2 :=
      Finset.sum_le_sum (fun B _ => hpoint B)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [hshift]
      rw [← Finset.sum_mul]
      ring

/-- A bounded-hole mask preserves the Boolean gauge operator estimate with an
explicit error proportional to the discarded original Fourier energy. -/
theorem tensorIndicator_maskedGaugeOperator_le_of_bounded_holes {p q r : ℕ}
    (S : TensorSpace p q r → Bool) (H : Submodule F2 (TensorSpace p q r))
    (Lambda : Finset (TensorSpace p q r)) (K : ℕ)
    (hholes : ∀ B : TensorSpace p q r, (∃ z : H, B + z.val ∈ Lambda) →
      (Finset.univ.filter (fun z : H => B + z.val ∉ Lambda)).card ≤ K)
    (u : H → ℝ) (Delta : ℝ)
    (hDelta : ∀ x, tensorFiberDensity H (Probability.boolIndicator S) x ≤ Delta) :
    (∑ B : TensorSpace p q r,
      (∑ z : H, if B + z.val ∈ Lambda then
        u z * tensorFourierCoeff (Probability.boolIndicator S) (B + z.val) else 0) ^ 2) ≤
      2 * (Delta + (K : ℝ) * ∑ D : TensorSpace p q r,
        if D ∈ Lambda then 0 else tensorFourierCoeff (Probability.boolIndicator S) D ^ 2) *
        ∑ z : H, u z ^ 2 := by
  classical
  let c := tensorFourierCoeff (Probability.boolIndicator S)
  let F (B : TensorSpace p q r) := ∑ z : H, u z * c (B + z.val)
  let D (B : TensorSpace p q r) :=
    ∑ z : H, if B + z.val ∈ Lambda then 0 else u z * c (B + z.val)
  have hpoint (B : TensorSpace p q r) :
      (∑ z : H, if B + z.val ∈ Lambda then u z * c (B + z.val) else 0) ^ 2 ≤
      2 * F B ^ 2 + 2 * (if ∃ z : H, B + z.val ∈ Lambda then D B ^ 2 else 0) := by
    by_cases ha : ∃ z : H, B + z.val ∈ Lambda
    · have hsplit :
          (∑ z : H, if B + z.val ∈ Lambda then u z * c (B + z.val) else 0) =
            F B - D B := by
        dsimp only [F, D]
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro z _
        split_ifs <;> ring
      rw [hsplit, ite_eq_left ha]
      nlinarith [sq_nonneg (F B + D B)]
    · have hz (z : H) : B + z.val ∉ Lambda := fun hz => ha ⟨z, hz⟩
      have hm : (∑ z : H,
          if B + z.val ∈ Lambda then u z * c (B + z.val) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro z _
        rw [ite_eq_right (hz z)]
      rw [hm, ite_eq_right ha]
      nlinarith [sq_nonneg (F B)]
  have hsum := Finset.sum_le_sum (fun B (_ : B ∈ Finset.univ) => hpoint B)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hfull := tensorIndicator_gaugeOperator_le_density S H u Delta hDelta
  have hdefect := sum_gaugeMask_defect_sq_le_discardedEnergy c H Lambda K hholes u
  change (∑ B : TensorSpace p q r,
    (∑ z : H, if B + z.val ∈ Lambda then u z * c (B + z.val) else 0) ^ 2) ≤ _
  change (∑ B : TensorSpace p q r, F B ^ 2) ≤ Delta * ∑ z : H, u z ^ 2 at hfull
  change (∑ B : TensorSpace p q r,
    if ∃ z : H, B + z.val ∈ Lambda then D B ^ 2 else 0) ≤
      (K : ℝ) * (∑ A : TensorSpace p q r, if A ∈ Lambda then 0 else c A ^ 2) *
        ∑ z : H, u z ^ 2 at hdefect
  change _ ≤ 2 * (Delta + (K : ℝ) *
    ∑ A : TensorSpace p q r, if A ∈ Lambda then 0 else c A ^ 2) * ∑ z : H, u z ^ 2
  nlinarith only [hsum, hfull, hdefect]

/-- The actual two-sided masked gauge quartic mass has a dimension-independent
bound with explicit discarded-energy error, provided each active coset has
at most the stated number of holes. Both masks remain inside the signed sum. -/
theorem tensorIndicator_maskedGauge_mass_le_of_bounded_holes {p q r : ℕ}
    (S : TensorSpace p q r → Bool) (H : Submodule F2 (TensorSpace p q r))
    (Lambda : Finset (TensorSpace p q r)) (K : ℕ)
    (hholes : ∀ B : TensorSpace p q r, (∃ z : H, B + z.val ∈ Lambda) →
      (Finset.univ.filter (fun z : H => B + z.val ∉ Lambda)).card ≤ K)
    (Delta : ℝ)
    (hDelta : ∀ x, tensorFiberDensity H (Probability.boolIndicator S) x ≤ Delta) :
    (1 / (Fintype.card H : ℝ)) *
      (∑ A : TensorSpace p q r, ∑ B : TensorSpace p q r,
        (∑ z : H,
          (if A + z.val ∈ Lambda then
            tensorFourierCoeff (Probability.boolIndicator S) (A + z.val) else 0) *
          (if B + z.val ∈ Lambda then
            tensorFourierCoeff (Probability.boolIndicator S) (B + z.val) else 0)) ^ 2) ≤
      2 * (Delta + (K : ℝ) * ∑ D : TensorSpace p q r,
        if D ∈ Lambda then 0 else tensorFourierCoeff (Probability.boolIndicator S) D ^ 2) *
        ∑ D ∈ Lambda, tensorFourierCoeff (Probability.boolIndicator S) D ^ 2 := by
  classical
  let c := tensorFourierCoeff (Probability.boolIndicator S)
  let u (A : TensorSpace p q r) (z : H) := if A + z.val ∈ Lambda then c (A + z.val) else 0
  let C := 2 * (Delta + (K : ℝ) *
    ∑ D : TensorSpace p q r, if D ∈ Lambda then 0 else c D ^ 2)
  have hA (A : TensorSpace p q r) :
      (∑ B : TensorSpace p q r, (∑ z : H, u A z * u B z) ^ 2) ≤
        C * ∑ z : H, u A z ^ 2 := by
    have h := tensorIndicator_maskedGaugeOperator_le_of_bounded_holes
      S H Lambda K hholes (u A) Delta hDelta
    dsimp only [C, c, u] at h ⊢
    simp only [mul_ite, mul_zero] at h ⊢
    exact h
  have hshift (z : H) :
      (∑ A : TensorSpace p q r, u A z ^ 2) = ∑ D ∈ Lambda, c D ^ 2 := by
    calc
      _ = ∑ A : TensorSpace p q r,
          if A + z.val ∈ Lambda then c (A + z.val) ^ 2 else 0 := by
        apply Finset.sum_congr rfl
        intro A _
        by_cases h : A + z.val ∈ Lambda <;> simp [u, h]
      _ = ∑ D : TensorSpace p q r, if D ∈ Lambda then c D ^ 2 else 0 :=
        Equiv.sum_comp (Equiv.addRight z.val)
          (fun D : TensorSpace p q r => if D ∈ Lambda then c D ^ 2 else 0)
      _ = _ := by simp
  have henergy : (∑ A : TensorSpace p q r, ∑ z : H, u A z ^ 2) =
      (Fintype.card H : ℝ) * ∑ D ∈ Lambda, c D ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [hshift]
    simp
  have hsum := Finset.sum_le_sum (fun A (_ : A ∈ Finset.univ) => hA A)
  rw [← Finset.mul_sum] at hsum
  have hcard : (Fintype.card H : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := H)
  change (1 / (Fintype.card H : ℝ)) *
    (∑ A : TensorSpace p q r, ∑ B : TensorSpace p q r,
      (∑ z : H, u A z * u B z) ^ 2) ≤ C * ∑ D ∈ Lambda, c D ^ 2
  calc
    _ ≤ (1 / (Fintype.card H : ℝ)) *
        (C * ∑ A : TensorSpace p q r, ∑ z : H, u A z ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by
      rw [henergy]
      field_simp

end Grassmann.BilinearForms
