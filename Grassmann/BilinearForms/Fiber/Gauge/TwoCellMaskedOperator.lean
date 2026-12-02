import Probability.Average.IndicatorHolder
import Grassmann.BilinearForms.Fiber.Gauge.TwoCellRankGeometry
import Grassmann.BilinearForms.Fiber.Gauge.TwoCellMaskEstimate
import Grassmann.BilinearForms.Fiber.Gauge.TwoCellGaugeEnergy

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms Boolean AffineStrips Classical
open scoped BigOperators

/-- The actual high-rank part of a coordinate strip satisfies the two-cell
signed operator bound. Both strip factors differ; no mask decomposition or
rank-geometry premise is supplied by the caller. -/
theorem tensorIndicator_twoCellHighStrip_operator_le {p q r : ℕ}
    (S : TensorSpace p q r → Bool) (i i' : Fin p) (j j' : Fin q)
    (hi : i ≠ i') (hj : j ≠ j')
    (u : ((Fin r → F2) × (Fin r → F2)) → ℝ) (Delta : ℝ)
    (hDelta : ∀ x, tensorFiberDensity (twoCellTensorGaugeMap i i' j j').range
      (Probability.boolIndicator S) x ≤ Delta) :
    (∑ B : TensorSpace p q r,
      (∑ z : Fin r → F2, ∑ w : Fin r → F2,
        if B + twoCellTensorGaugeMap i i' j j' (z, w) ∈
            coordinateStripHighFrequencies i j 4 then
          u (z, w) * tensorFourierCoeff (Probability.boolIndicator S)
            (B + twoCellTensorGaugeMap i i' j j' (z, w)) else 0) ^ 2) ≤
      (5 * (529 : ℝ) ^ 2) * Delta *
        ∑ z : Fin r → F2, ∑ w : Fin r → F2, u (z, w) ^ 2 := by
  let L := twoCellTensorGaugeMap (r := r) i i' j j'
  let C := tensorStrip (Pi.single i 1) (Pi.single j 1) (r := r)
  let v := fun (B : TensorSpace p q r) (x : (Fin r → F2) × (Fin r → F2)) =>
    u x * tensorFourierCoeff (Probability.boolIndicator S) (B + L x)
  have hL (x : (Fin r → F2) × (Fin r → F2)) : L x ∈ C := by
    have h : L x ∈ L.range := ⟨x, rfl⟩
    rw [twoCellTensorGaugeMap_range i i' j j' hi hj] at h
    exact h.1
  have hpoint (B : TensorSpace p q r) :
      (∑ z : Fin r → F2, ∑ w : Fin r → F2,
        if B + L (z, w) ∈ coordinateStripHighFrequencies i j 4 then
          v B (z, w) else 0) ^ 2 ≤ (529 : ℝ) ^ 2 * twoCellCosetEnergy (v B) := by
    by_cases hB : B ∈ C
    · let R0 := twoCellRowSpan B i j j'
      let G0 := twoCellColumnSpan B i i' j
      let W0 := twoCellCoreSpan B i i' j j'
      have hRW : R0 ≤ W0 := le_sup_of_le_left le_sup_left
      have hGW : G0 ≤ W0 := le_sup_of_le_left le_sup_right
      have hm (z w : Fin r → F2) :
          B + L (z, w) ∈ coordinateStripHighFrequencies i j 4 ↔
            twoCellHigh R0 G0 W0 (B i j' + z) (B i' j + w) := by
        have hT : B + L (z, w) ∈ C := C.add_mem hB (hL (z, w))
        simp only [coordinateStripHighFrequencies, Finset.mem_filter,
          Finset.mem_univ, true_and]
        change (_ ∈ C ∧ _) ↔ _
        rw [and_iff_right hT]
        exact coordinateStrip_twoCell_highRanks_iff B i i' j j' hi hj hB z w
      have h := twoCellHigh_affine_mask_sq_le R0 G0 W0 hRW hGW
        (B i j') (B i' j) (v B)
      simp only [ite_mul, one_mul, zero_mul] at h
      simp_rw [hm]
      exact h
    · have hm (z w : Fin r → F2) :
          B + L (z, w) ∉ coordinateStripHighFrequencies i j 4 := by
        intro ht
        have hT := (Finset.mem_filter.mp ht).2.1
        have hb := C.sub_mem hT (hL (z, w))
        simp at hb
        exact hB hb
      simp_rw [ite_eq_right (hm _ _), Finset.sum_const_zero, zero_pow (by decide : 2 ≠ 0)]
      apply mul_nonneg (sq_nonneg _)
      unfold twoCellCosetEnergy
      positivity
  have hsum := Finset.sum_le_sum (fun B (_ : B ∈ Finset.univ) => hpoint B)
  rw [← Finset.mul_sum] at hsum
  have he := tensorIndicator_twoCellGauge_fiveEnergy_le S i i' j j' hi hj u Delta hDelta
  change (∑ B : TensorSpace p q r, twoCellCosetEnergy (v B)) ≤
    5 * Delta * ∑ z, ∑ w, u (z, w) ^ 2 at he
  calc
    _ ≤ (529 : ℝ) ^ 2 * ∑ B : TensorSpace p q r, twoCellCosetEnergy (v B) := hsum
    _ ≤ (529 : ℝ) ^ 2 * (5 * Delta * ∑ z, ∑ w, u (z, w) ^ 2) :=
      mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = _ := by ring

end Grassmann.BilinearForms
