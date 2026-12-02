import Probability.Average.Basic
import Probability.Average.IndicatorHolder
import Grassmann.BilinearForms.Fiber.Gauge.TwoCellMaskedOperator
import Grassmann.BilinearForms.Fiber.Fourier.TensorFourierProduct

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms Boolean AffineStrips Classical
open scoped BigOperators

/-- The signed convolution at a sum of two strip frequencies is exactly its
simultaneous-translation fiber over their intersection. -/
theorem tensor_strip_convolution_fiber {p q r : ℕ}
    (s t : Submodule F2 (TensorSpace p q r))
    (a b : TensorSpace p q r → ℝ)
    (ha : ∀ A, A ∉ s → a A = 0) (hb : ∀ B, B ∉ t → b B = 0)
    (A B : TensorSpace p q r) (hA : A ∈ s) (hB : B ∈ t) :
    (∑ D : TensorSpace p q r, a D * b (D + (A + B))) =
      ∑ z : ↥(s ⊓ t), a (A + z.val) * b (B + z.val) := by
  have hself (D : TensorSpace p q r) : D + D = 0 := by
    ext i j k
    exact f2_add_self _
  have hshift (D : TensorSpace p q r) : A + D + (A + B) = B + D := by
    calc
      _ = (A + A) + (B + D) := by abel
      _ = _ := by rw [hself, zero_add]
  rw [← Equiv.sum_comp (Equiv.addLeft A)]
  simp only [Equiv.coe_addLeft, hshift]
  have hzero (D : TensorSpace p q r) (hD : D ∉ s ⊓ t) :
      a (A + D) * b (B + D) = 0 := by
    by_cases hDs : D ∈ s
    · have hDt : D ∉ t := fun h => hD ⟨hDs, h⟩
      have hBD : B + D ∉ t := fun h => hDt (by
        have hh := t.sub_mem h hB
        simpa only [add_sub_cancel_left] using hh)
      rw [hb _ hBD, mul_zero]
    · have hAD : A + D ∉ s := fun h => hDs (by
        have hh := s.sub_mem h hA
        simpa only [add_sub_cancel_left] using hh)
      rw [ha _ hAD, zero_mul]
  have he : (∑ D : TensorSpace p q r, a (A + D) * b (B + D)) =
      ∑ D : TensorSpace p q r,
        if D ∈ s ⊓ t then a (A + D) * b (B + D) else 0 := by
    apply Finset.sum_congr rfl
    intro D _
    by_cases hD : D ∈ s ⊓ t <;> simp [hD, hzero]
  rw [he, ← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun _ => by simp)
    (fun D => a (A + D) * b (B + D))

/-- Exact orbit normalization (2.1). The outer frequencies are ambient;
support makes every term off the two strips zero. -/
theorem tensor_twoStrip_orbit_normalization {p q r : ℕ}
    (s t : Submodule F2 (TensorSpace p q r))
    (a b : TensorSpace p q r → ℝ)
    (ha : ∀ A, A ∉ s → a A = 0) (hb : ∀ B, B ∉ t → b B = 0) :
    (∑ A : TensorSpace p q r, ∑ B : TensorSpace p q r,
      (∑ z : ↥(s ⊓ t), a (A + z.val) * b (B + z.val)) ^ 2) =
      (Fintype.card ↥(s ⊓ t) : ℝ) *
        ∑ X : TensorSpace p q r,
          (∑ D : TensorSpace p q r, a D * b (D + X)) ^ 2 := by
  let F := fun A B => ∑ z : ↥(s ⊓ t), a (A + z.val) * b (B + z.val)
  let c := fun X => ∑ D : TensorSpace p q r, a D * b (D + X)
  have hself (D : TensorSpace p q r) : D + D = 0 := by
    ext i j k
    exact f2_add_self _
  have hterm (A B : TensorSpace p q r) (z : ↥(s ⊓ t)) :
      F A B * (a (A + z.val) * b (B + z.val)) =
        c (A + B) * (a (A + z.val) * b (B + z.val)) := by
    by_cases hA : A ∈ s
    · by_cases hB : B ∈ t
      · rw [show F A B = c (A + B) from
          (tensor_strip_convolution_fiber s t a b ha hb A B hA hB).symm]
      · have hz : B + z.val ∉ t := fun h => hB (by
          have hh := t.sub_mem h z.property.2
          simpa only [add_sub_cancel_right] using hh)
        rw [hb _ hz, mul_zero, mul_zero, mul_zero]
    · have hz : A + z.val ∉ s := fun h => hA (by
        have hh := s.sub_mem h z.property.1
        simpa only [add_sub_cancel_right] using hh)
      rw [ha _ hz, zero_mul, mul_zero, mul_zero]
  have htranslate (z : ↥(s ⊓ t)) :
      (∑ A : TensorSpace p q r, ∑ B : TensorSpace p q r,
        c (A + B) * (a (A + z.val) * b (B + z.val))) =
      ∑ A : TensorSpace p q r, ∑ B : TensorSpace p q r,
        c (A + B) * (a A * b B) := by
    have he (A B : TensorSpace p q r) :
        A + z.val + (B + z.val) = A + B := by
      calc
        _ = (A + B) + (z.val + z.val) := by abel
        _ = _ := by rw [hself, add_zero]
    have h := Equiv.sum_comp (Equiv.addRight z.val)
      (fun A : TensorSpace p q r => ∑ B : TensorSpace p q r,
        c (A + B) * (a A * b B))
    conv_lhs at h =>
      enter [2, A]
      rw [← Equiv.sum_comp (Equiv.addRight z.val)]
    simp only [Equiv.coe_addRight, he] at h
    exact h
  have hconv : (∑ A : TensorSpace p q r, ∑ B : TensorSpace p q r,
      c (A + B) * (a A * b B)) = ∑ X : TensorSpace p q r, c X ^ 2 := by
    have hshift (A : TensorSpace p q r) :
        (∑ B : TensorSpace p q r, c (A + B) * (a A * b B)) =
        ∑ X : TensorSpace p q r, c X * (a A * b (A + X)) := by
      have he (X : TensorSpace p q r) : A + (A + X) = X := by
        rw [← add_assoc, hself, zero_add]
      rw [← Equiv.sum_comp (Equiv.addLeft A)]
      simp only [Equiv.coe_addLeft, he]
    simp_rw [hshift]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro X _
    rw [← Finset.mul_sum, pow_two]
  change (∑ A, ∑ B, F A B ^ 2) = _
  calc
    _ = ∑ A : TensorSpace p q r, ∑ B : TensorSpace p q r,
        ∑ z : ↥(s ⊓ t), c (A + B) * (a (A + z.val) * b (B + z.val)) := by
      apply Finset.sum_congr rfl
      intro A _
      apply Finset.sum_congr rfl
      intro B _
      rw [pow_two, show F A B * F A B =
        F A B * ∑ z : ↥(s ⊓ t), a (A + z.val) * b (B + z.val) from rfl,
        Finset.mul_sum]
      exact Finset.sum_congr rfl (fun z _ => hterm A B z)
    _ = ∑ z : ↥(s ⊓ t), ∑ A : TensorSpace p q r, ∑ B : TensorSpace p q r,
        c (A + B) * (a (A + z.val) * b (B + z.val)) := by
      conv_lhs =>
        enter [2, A]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = _ := by simp_rw [htranslate, hconv]; simp [c]

/-- The literal sharp high-frequency projection of a coordinate mixed strip. -/
def tensorCoordinateStripHighProjection {p q r : ℕ} (i : Fin p) (j : Fin q)
    (f : TensorSpace p q r → ℝ) (x : TensorSpace p q r) : ℝ :=
  ∑ A : TensorSpace p q r, if A ∈ coordinateStripHighFrequencies i j 4 then
    tensorFourierCoeff f A * tensorCharacter A x else 0

/-- Orthogonality gives the actual masked coefficients of the sharp projection. -/
theorem tensorFourierCoeff_coordinateStripHighProjection {p q r : ℕ}
    (i : Fin p) (j : Fin q) (f : TensorSpace p q r → ℝ) (A : TensorSpace p q r) :
    tensorFourierCoeff (tensorCoordinateStripHighProjection i j f) A =
      if A ∈ coordinateStripHighFrequencies i j 4 then tensorFourierCoeff f A else 0 := by
  have hchar (B : TensorSpace p q r) :
      tensorFourierCoeff (tensorCharacter B) A = if B = A then 1 else 0 := by
    unfold tensorFourierCoeff tensorCharacter
    simp [matrixFourierCoeff_character]
  have hp : tensorCoordinateStripHighProjection i j f = fun x =>
      ∑ B : TensorSpace p q r,
        (if B ∈ coordinateStripHighFrequencies i j 4 then tensorFourierCoeff f B else 0) *
          tensorCharacter B x := by
    funext x
    simp only [tensorCoordinateStripHighProjection, ite_mul, zero_mul]
  simp_rw [hp, tensorFourierCoeff_sum, tensorFourierCoeff_const_mul, hchar]
  simp

/-- One side of Proposition 2.1: the actual two-strip product is controlled by
its second strip's energy, with exactly the operator constant and no gauge-size loss. -/
theorem tensorIndicator_twoStripHigh_product_le_right {p q r : ℕ}
    (S : TensorSpace p q r → Bool) (i i' : Fin p) (j j' : Fin q)
    (hi : i ≠ i') (hj : j ≠ j') (Delta : ℝ)
    (hDelta : ∀ x, tensorFiberDensity
      (tensorStrip (Pi.single i 1) (Pi.single j 1) ⊓
        tensorStrip (Pi.single i' 1) (Pi.single j' 1))
      (Probability.boolIndicator S) x ≤ Delta) :
    Probability.avg (fun x =>
      tensorCoordinateStripHighProjection i j (Probability.boolIndicator S) x ^ 2 *
      tensorCoordinateStripHighProjection i' j' (Probability.boolIndicator S) x ^ 2) ≤
      (5 * (529 : ℝ) ^ 2) * Delta *
        ∑ A : TensorSpace p q r, if A ∈ coordinateStripHighFrequencies i' j' 4 then
          tensorFourierCoeff (Probability.boolIndicator S) A ^ 2 else 0 := by
  let f := Probability.boolIndicator S
  let s := tensorStrip (Pi.single i 1) (Pi.single j 1) (r := r)
  let t := tensorStrip (Pi.single i' 1) (Pi.single j' 1) (r := r)
  let L := twoCellTensorGaugeMap (r := r) i i' j j'
  let H := L.range
  let e := LinearEquiv.ofInjective L (twoCellTensorGaugeMap_injective i i' j j' hi hj)
  let a := fun A : TensorSpace p q r =>
    if A ∈ coordinateStripHighFrequencies i' j' 4 then tensorFourierCoeff f A else 0
  let b := fun A : TensorSpace p q r =>
    if A ∈ coordinateStripHighFrequencies i j 4 then tensorFourierCoeff f A else 0
  have ha (A : TensorSpace p q r) (hA : A ∉ t) : a A = 0 := by
    have hn : A ∉ coordinateStripHighFrequencies i' j' 4 :=
      fun h => hA (Finset.mem_filter.mp h).2.1
    simp [a, hn]
  have hb (B : TensorSpace p q r) (hB : B ∉ s) : b B = 0 := by
    have hn : B ∉ coordinateStripHighFrequencies i j 4 :=
      fun h => hB (Finset.mem_filter.mp h).2.1
    simp [b, hn]
  have hH : H = t ⊓ s := by
    rw [show H = s ⊓ t from twoCellTensorGaugeMap_range i i' j j' hi hj, inf_comm]
  have hden (x : TensorSpace p q r) : tensorFiberDensity H f x ≤ Delta := by
    rw [show H = s ⊓ t from twoCellTensorGaugeMap_range i i' j j' hi hj]
    exact hDelta x
  have hpoint (A : TensorSpace p q r) :
      (∑ B : TensorSpace p q r,
        (∑ z : H, a (A + z.val) * b (B + z.val)) ^ 2) ≤
      (5 * (529 : ℝ) ^ 2) * Delta * ∑ z : H, a (A + z.val) ^ 2 := by
    have h := tensorIndicator_twoCellHighStrip_operator_le S i i' j j' hi hj
      (fun x => a (A + L x)) Delta hden
    have heval (x : (Fin r → F2) × (Fin r → F2)) : (e x).1 = L x := rfl
    have hsum (B : TensorSpace p q r) := e.toEquiv.sum_comp
      (fun z : H => a (A + z.val) * b (B + z.val))
    simp only [LinearEquiv.coe_toEquiv, heval, Fintype.sum_prod_type] at hsum
    have hsq := e.toEquiv.sum_comp (fun z : H => a (A + z.val) ^ 2)
    simp only [LinearEquiv.coe_toEquiv, heval, Fintype.sum_prod_type] at hsq
    have hterm (B : TensorSpace p q r) (z w : Fin r → F2) :
        (if B + L (z,w) ∈ coordinateStripHighFrequencies i j 4 then
          a (A + L (z,w)) * tensorFourierCoeff f (B + L (z,w)) else 0) =
          a (A + L (z,w)) * b (B + L (z,w)) := by
      simp only [b, mul_ite, mul_zero]
    change (∑ B, (∑ z, ∑ w,
      if B + L (z,w) ∈ coordinateStripHighFrequencies i j 4 then
        a (A + L (z,w)) * tensorFourierCoeff f (B + L (z,w)) else 0) ^ 2) ≤ _ at h
    simp_rw [hterm, hsum] at h
    rw [hsq] at h
    exact h
  have htotal := Finset.sum_le_sum (fun A (_ : A ∈ Finset.univ) => hpoint A)
  rw [← Finset.mul_sum] at htotal
  have henergy : (∑ A : TensorSpace p q r, ∑ z : H, a (A + z.val) ^ 2) =
      (Fintype.card H : ℝ) * ∑ A : TensorSpace p q r, a A ^ 2 := by
    rw [Finset.sum_comm]
    have hshift (z : H) : (∑ A : TensorSpace p q r, a (A + z.val) ^ 2) =
        ∑ A : TensorSpace p q r, a A ^ 2 :=
      Equiv.sum_comp (Equiv.addRight z.val) (fun A => a A ^ 2)
    simp_rw [hshift]
    simp
  have horbit := tensor_twoStrip_orbit_normalization t s a b ha hb
  rw [← hH] at horbit
  rw [horbit, henergy] at htotal
  have hc : 0 < (Fintype.card H : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := H)
  have hbound : (∑ X : TensorSpace p q r, (∑ A : TensorSpace p q r,
      a A * b (A + X)) ^ 2) ≤
        (5 * (529 : ℝ) ^ 2) * Delta * ∑ A : TensorSpace p q r, a A ^ 2 := by
    apply (mul_le_mul_iff_right₀ hc).mp
    calc
      _ ≤ _ := htotal
      _ = _ := by ring
  have hm := tensorFourier_product_moment
    (tensorCoordinateStripHighProjection i' j' f) (tensorCoordinateStripHighProjection i j f)
  simp only [tensorFourierCoeff_coordinateStripHighProjection] at hm
  have he : (∑ A : TensorSpace p q r, a A ^ 2) =
      ∑ A : TensorSpace p q r, if A ∈ coordinateStripHighFrequencies i' j' 4 then
        tensorFourierCoeff f A ^ 2 else 0 := by
    apply Finset.sum_congr rfl
    intro A _
    simp only [a, ite_pow, zero_pow (by decide : 2 ≠ 0)]
  rw [he] at hbound
  calc
    _ = Probability.avg (fun x => tensorCoordinateStripHighProjection i' j' f x ^ 2 *
        tensorCoordinateStripHighProjection i j f x ^ 2) := by
      apply Probability.avg_eq_of_const
      intro x
      exact mul_comm _ _
    _ = _ := hm
    _ ≤ _ := hbound

/-- Proposition 2.1 for distinct coordinate factors. The physical product
moment is bounded by the smaller actual sharp-strip Fourier energy. -/
theorem tensorIndicator_twoStripHigh_product_le {p q r : ℕ}
    (S : TensorSpace p q r → Bool) (i i' : Fin p) (j j' : Fin q)
    (hi : i ≠ i') (hj : j ≠ j') (Delta : ℝ)
    (hDelta : ∀ x, tensorFiberDensity
      (tensorStrip (Pi.single i 1) (Pi.single j 1) ⊓
        tensorStrip (Pi.single i' 1) (Pi.single j' 1))
      (Probability.boolIndicator S) x ≤ Delta) :
    Probability.avg (fun x =>
      tensorCoordinateStripHighProjection i j (Probability.boolIndicator S) x ^ 2 *
      tensorCoordinateStripHighProjection i' j' (Probability.boolIndicator S) x ^ 2) ≤
      (5 * (529 : ℝ) ^ 2) * Delta * min
        (∑ A : TensorSpace p q r, if A ∈ coordinateStripHighFrequencies i j 4 then
          tensorFourierCoeff (Probability.boolIndicator S) A ^ 2 else 0)
        (∑ A : TensorSpace p q r, if A ∈ coordinateStripHighFrequencies i' j' 4 then
          tensorFourierCoeff (Probability.boolIndicator S) A ^ 2 else 0) := by
  have hr := tensorIndicator_twoStripHigh_product_le_right S i i' j j' hi hj Delta hDelta
  have hd : ∀ x, tensorFiberDensity
      (tensorStrip (Pi.single i' 1) (Pi.single j' 1) ⊓
        tensorStrip (Pi.single i 1) (Pi.single j 1))
      (Probability.boolIndicator S) x ≤ Delta := by
    rw [inf_comm]
    exact hDelta
  have hl := tensorIndicator_twoStripHigh_product_le_right S i' i j' j hi.symm hj.symm Delta hd
  have he : Probability.avg (fun x =>
      tensorCoordinateStripHighProjection i' j' (Probability.boolIndicator S) x ^ 2 *
      tensorCoordinateStripHighProjection i j (Probability.boolIndicator S) x ^ 2) =
    Probability.avg (fun x =>
      tensorCoordinateStripHighProjection i j (Probability.boolIndicator S) x ^ 2 *
      tensorCoordinateStripHighProjection i' j' (Probability.boolIndicator S) x ^ 2) := by
    apply Probability.avg_eq_of_const
    intro x
    exact mul_comm _ _
  rw [he] at hl
  by_cases h :
      (∑ A : TensorSpace p q r, if A ∈ coordinateStripHighFrequencies i j 4 then
        tensorFourierCoeff (Probability.boolIndicator S) A ^ 2 else 0) ≤
      (∑ A : TensorSpace p q r, if A ∈ coordinateStripHighFrequencies i' j' 4 then
        tensorFourierCoeff (Probability.boolIndicator S) A ^ 2 else 0)
  · rw [min_eq_left h]
    exact hl
  · rw [min_eq_right (le_of_not_ge h)]
    exact hr

end Grassmann.BilinearForms
