import Probability.Average.IndicatorHolder
import Grassmann.BilinearForms.Fiber.Gauge.TensorGaugeOperator

/-! Complete fixed-direction gauge cosets, with no quotient-size loss. -/

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms Boolean Classical
open scoped BigOperators

/-- The signed original-indicator coefficient sum on one literal gauge coset. -/
def tensorGaugeCosetSum {p q r : ℕ} (S : TensorSpace p q r → Bool)
    (H J : Submodule F2 (TensorSpace p q r)) (u : H → ℝ)
    (B : TensorSpace p q r) (t : H) : ℝ := by
  classical
  exact ∑ w : H, if w.val - t.val ∈ J then
    u w * tensorFourierCoeff (Probability.boolIndicator S) (B + w.val) else 0

/-- Addition of the coset representative is an exact bijection from J to
the selected elements of H. Both the coefficient and frequency are transported. -/
theorem sum_tensorGaugeCoset_eq {p q r : ℕ}
    (H J : Submodule F2 (TensorSpace p q r)) (hJH : J ≤ H)
    (t : H) (v : H → ℝ) :
    (∑ w : H, if w.val - t.val ∈ J then v w else 0) =
      ∑ z : J, v ⟨t.val + z.val, H.add_mem t.property (hJH z.property)⟩ := by
  classical
  let e (z : J) : H := ⟨t.val + z.val, H.add_mem t.property (hJH z.property)⟩
  have hinj : Function.Injective e := by
    intro z w h
    apply Subtype.ext
    exact add_left_cancel (congrArg Subtype.val h)
  symm
  apply Fintype.sum_of_injective e hinj
  · intro w hw
    by_cases h : w.val - t.val ∈ J
    · exfalso
      apply hw
      refine ⟨⟨w.val - t.val, h⟩, ?_⟩
      apply Subtype.ext
      dsimp [e]
      abel
    · rw [ite_eq_right h]
  · intro z
    have hz : (e z).val - t.val = z.val := by dsimp [e]; abel
    rw [hz, ite_eq_left z.property]

/-- Summing all complete J-cosets preserves the Boolean gauge operator bound.
The representative sum repeats each coset exactly card(J) times. -/
theorem tensorIndicator_allCosetGaugeOperator_le_density {p q r : ℕ}
    (S : TensorSpace p q r → Bool) (H J : Submodule F2 (TensorSpace p q r))
    (hJH : J ≤ H) (u : H → ℝ) (Delta : ℝ)
    (hDelta : ∀ x, tensorFiberDensity J (Probability.boolIndicator S) x ≤ Delta) :
    (1 / (Fintype.card J : ℝ)) *
      (∑ t : H, ∑ B : TensorSpace p q r, tensorGaugeCosetSum S H J u B t ^ 2) ≤
        Delta * ∑ w : H, u w ^ 2 := by
  classical
  let lift (z : J) : H := ⟨z.val, hJH z.property⟩
  have hcoset (B : TensorSpace p q r) (t : H) :
      tensorGaugeCosetSum S H J u B t =
      ∑ z : J, u (t + lift z) *
        tensorFourierCoeff (Probability.boolIndicator S) ((B + t.val) + z.val) := by
    rw [tensorGaugeCosetSum, sum_tensorGaugeCoset_eq H J hJH]
    apply Finset.sum_congr rfl
    intro z _
    congr 2
    exact (add_assoc B t.val z.val).symm
  have hbound (t : H) :
      (∑ B : TensorSpace p q r, tensorGaugeCosetSum S H J u B t ^ 2) ≤
        Delta * ∑ z : J, u (t + lift z) ^ 2 := by
    simp_rw [hcoset]
    have ht := Equiv.sum_comp (Equiv.addRight t.val)
      (fun B : TensorSpace p q r =>
        (∑ z : J, u (t + lift z) *
          tensorFourierCoeff (Probability.boolIndicator S) (B + z.val)) ^ 2)
    simp only [Equiv.coe_addRight] at ht
    rw [ht]
    exact tensorIndicator_gaugeOperator_le_density S J
      (fun z => u (t + lift z)) Delta hDelta
  have henergy : (∑ t : H, ∑ z : J, u (t + lift z) ^ 2) =
      (Fintype.card J : ℝ) * ∑ w : H, u w ^ 2 := by
    rw [Finset.sum_comm]
    have hshift (z : J) : (∑ t : H, u (t + lift z) ^ 2) = ∑ w : H, u w ^ 2 :=
      Equiv.sum_comp (Equiv.addRight (lift z)) (fun w : H => u w ^ 2)
    simp_rw [hshift]
    simp
  have hsum := Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) => hbound t)
  rw [← Finset.mul_sum, henergy] at hsum
  have hcard : (Fintype.card J : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := J)
  calc
    _ ≤ (1 / (Fintype.card J : ℝ)) *
        (Delta * ((Fintype.card J : ℝ) * ∑ w : H, u w ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by field_simp

/-- The literal coset coefficient is unchanged on different representatives
of the same J-coset, with every original coefficient still summed. -/
theorem tensorGaugeCosetSum_eq_of_sub_mem {p q r : ℕ}
    (S : TensorSpace p q r → Bool) (H J : Submodule F2 (TensorSpace p q r))
    (u : H → ℝ) (B : TensorSpace p q r) (s t : H)
    (hst : s.val - t.val ∈ J) :
    tensorGaugeCosetSum S H J u B s = tensorGaugeCosetSum S H J u B t := by
  unfold tensorGaugeCosetSum
  apply Finset.sum_congr rfl
  intro w _
  have hmem : w.val - s.val ∈ J ↔ w.val - t.val ∈ J := by
    rw [show w.val - s.val = (w.val - t.val) - (s.val - t.val) by abel]
    constructor
    · intro h
      have ha := J.add_mem h hst
      simp only [sub_add_cancel] at ha
      exact ha
    · intro h
      exact J.sub_mem h hst
  rw [hmem]

/-- The square of one adaptively chosen complete coset sum is bounded by the
common all-coset envelope, counting each coset once. -/
theorem tensorGaugeCosetSum_sq_le_cosetEnvelope {p q r : ℕ}
    (S : TensorSpace p q r → Bool) (H J : Submodule F2 (TensorSpace p q r))
    (hJH : J ≤ H) (u : H → ℝ) (B : TensorSpace p q r) (t : H) :
    tensorGaugeCosetSum S H J u B t ^ 2 ≤
      (1 / (Fintype.card J : ℝ)) *
        ∑ s : H, tensorGaugeCosetSum S H J u B s ^ 2 := by
  let e (z : J) : H := ⟨t.val + z.val, H.add_mem t.property (hJH z.property)⟩
  have hinj : Function.Injective e := by
    intro z w h
    apply Subtype.ext
    exact add_left_cancel (congrArg Subtype.val h)
  have hcoset (z : J) :
      tensorGaugeCosetSum S H J u B (e z) = tensorGaugeCosetSum S H J u B t := by
    apply tensorGaugeCosetSum_eq_of_sub_mem
    change (t.val + z.val) - t.val ∈ J
    rw [show (t.val + z.val) - t.val = z.val by abel]
    exact z.property
  have hsum : (∑ z : J, tensorGaugeCosetSum S H J u B t ^ 2) ≤
      ∑ s : H, tensorGaugeCosetSum S H J u B s ^ 2 := by
    apply Finset.sum_le_sum_of_injOn e
    · intro z _ w _ h
      exact hinj h
    · intro s _
      exact Finset.mem_univ s
    · intro z _
      rw [hcoset z]
    · intro s _ _
      exact sq_nonneg _
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard : (Fintype.card J : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := J)
  have hbound := mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ (1 / (Fintype.card J : ℝ)) by positivity)
  have hcancel : (1 / (Fintype.card J : ℝ)) *
      ((Fintype.card J : ℝ) * tensorGaugeCosetSum S H J u B t ^ 2) =
        tensorGaugeCosetSum S H J u B t ^ 2 := by field_simp
  rw [hcancel] at hbound
  exact hbound

/-- A coset may be selected separately for every outer frequency without
incurring a factor for the number of quotient cosets. -/
theorem tensorIndicator_selectedCosetGaugeOperator_le_density {p q r : ℕ}
    (S : TensorSpace p q r → Bool) (H J : Submodule F2 (TensorSpace p q r))
    (hJH : J ≤ H) (u : H → ℝ) (select : TensorSpace p q r → H) (Delta : ℝ)
    (hDelta : ∀ x, tensorFiberDensity J (Probability.boolIndicator S) x ≤ Delta) :
    (∑ B : TensorSpace p q r, tensorGaugeCosetSum S H J u B (select B) ^ 2) ≤
      Delta * ∑ w : H, u w ^ 2 := by
  calc
    _ ≤ ∑ B : TensorSpace p q r, (1 / (Fintype.card J : ℝ)) *
        ∑ s : H, tensorGaugeCosetSum S H J u B s ^ 2 :=
      Finset.sum_le_sum (fun B _ =>
        tensorGaugeCosetSum_sq_le_cosetEnvelope S H J hJH u B (select B))
    _ = (1 / (Fintype.card J : ℝ)) *
        ∑ s : H, ∑ B : TensorSpace p q r, tensorGaugeCosetSum S H J u B s ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := tensorIndicator_allCosetGaugeOperator_le_density S H J hJH u Delta hDelta

end Grassmann.BilinearForms
