import Probability.Average.IndicatorHolder
import Grassmann.BilinearForms.Fiber.Gauge.TwoCellStripIntersection
import Grassmann.BilinearForms.Fiber.Gauge.TensorGaugeOperator

/-! The five fixed source-partition energies of the actual two-cell gauge. -/

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms Boolean Classical
open scoped BigOperators

/-- Partitioning the source coefficients independently of the outer frequency
preserves the actual Boolean two-cell gauge operator bound. -/
theorem tensorIndicator_twoCellGauge_partitionEnergy_le {p q r : ℕ}
    (S : TensorSpace p q r → Bool) (i i' : Fin p) (j j' : Fin q)
    (hi : i ≠ i') (hj : j ≠ j')
    (u : ((Fin r → F2) × (Fin r → F2)) → ℝ) (Delta : ℝ)
    (hDelta : ∀ x, tensorFiberDensity (twoCellTensorGaugeMap i i' j j').range
      (Probability.boolIndicator S) x ≤ Delta)
    {K : Type} [Fintype K] (tag : ((Fin r → F2) × (Fin r → F2)) → K) :
    let v := fun (B : TensorSpace p q r) (x : (Fin r → F2) × (Fin r → F2)) =>
      u x * tensorFourierCoeff (Probability.boolIndicator S) (B + twoCellTensorGaugeMap i i' j j' x)
    (∑ B : TensorSpace p q r, ∑ t : K,
      (∑ x : (Fin r → F2) × (Fin r → F2), if tag x = t then v B x else 0) ^ 2) ≤
      Delta * ∑ x : (Fin r → F2) × (Fin r → F2), u x ^ 2 := by
  classical
  let : DecidableEq (Fin r → F2) := Classical.decEq _
  let : DecidableEq ((Fin r → F2) × (Fin r → F2)) := Classical.decEq _
  let L := twoCellTensorGaugeMap (r := r) i i' j j'
  let H := L.range
  let e := LinearEquiv.ofInjective L (twoCellTensorGaugeMap_injective i i' j j' hi hj)
  let v := fun (B : TensorSpace p q r) (x : (Fin r → F2) × (Fin r → F2)) =>
    u x * tensorFourierCoeff (Probability.boolIndicator S) (B + L x)
  have hbase (a : ((Fin r → F2) × (Fin r → F2)) → ℝ) :
      (∑ B : TensorSpace p q r,
        (∑ x : (Fin r → F2) × (Fin r → F2),
          a x * tensorFourierCoeff (Probability.boolIndicator S) (B + L x)) ^ 2) ≤
        Delta * ∑ x : (Fin r → F2) × (Fin r → F2), a x ^ 2 := by
    have h := tensorIndicator_gaugeOperator_le_density S H
      (fun h => a (e.symm h)) Delta hDelta
    have heval (x : (Fin r → F2) × (Fin r → F2)) : (e x).1 = L x := rfl
    have hsum (B : TensorSpace p q r) := e.toEquiv.sum_comp
      (fun h : H => a (e.symm h) * tensorFourierCoeff (Probability.boolIndicator S) (B + h.1))
    simp only [LinearEquiv.coe_toEquiv,
      LinearEquiv.symm_apply_apply, heval] at hsum
    have hsq := e.toEquiv.sum_comp (fun h : H => a (e.symm h) ^ 2)
    simp only [LinearEquiv.coe_toEquiv,
      LinearEquiv.symm_apply_apply] at hsq
    calc
      _ = ∑ B : TensorSpace p q r,
          (∑ h : H, a (e.symm h) *
            tensorFourierCoeff (Probability.boolIndicator S) (B + h.1)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro B _
        exact congrArg (fun z : ℝ => z ^ 2) (hsum B)
      _ ≤ _ := h
      _ = _ := congrArg (fun z : ℝ => Delta * z) hsq.symm
  have ht (t : K) := hbase (fun x => if tag x = t then u x else 0)
  simp only [ite_mul, zero_mul] at ht
  have hsum := Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) => ht t)
  rw [← Finset.mul_sum, Finset.sum_comm] at hsum
  have he : (∑ t : K, ∑ x : (Fin r → F2) × (Fin r → F2),
      (if tag x = t then u x else 0) ^ 2) =
      ∑ x : (Fin r → F2) × (Fin r → F2), u x ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    simp
  rw [he] at hsum
  exact hsum

/-- The five literal parameter-coset energies of the original indicator's
coefficient function obey the Boolean gauge bound without a quotient-size loss.
Every partition used in this theorem is fixed independently of `B`. -/
theorem tensorIndicator_twoCellGauge_fiveEnergy_le {p q r : ℕ}
    (S : TensorSpace p q r → Bool) (i i' : Fin p) (j j' : Fin q)
    (hi : i ≠ i') (hj : j ≠ j')
    (u : ((Fin r → F2) × (Fin r → F2)) → ℝ) (Delta : ℝ)
    (hDelta : ∀ x, tensorFiberDensity (twoCellTensorGaugeMap i i' j j').range
      (Probability.boolIndicator S) x ≤ Delta) :
    let v := fun (B : TensorSpace p q r) (x : (Fin r → F2) × (Fin r → F2)) =>
      u x * tensorFourierCoeff (Probability.boolIndicator S) (B + twoCellTensorGaugeMap i i' j j' x)
    (∑ B : TensorSpace p q r,
      ((∑ z : Fin r → F2, ∑ w : Fin r → F2, v B (z, w)) ^ 2 +
        (∑ z : Fin r → F2, (∑ w : Fin r → F2, v B (z, w)) ^ 2) +
        (∑ w : Fin r → F2, (∑ z : Fin r → F2, v B (z, w)) ^ 2) +
        (∑ t : Fin r → F2, (∑ z : Fin r → F2, v B (z, t + z)) ^ 2) +
        (∑ z : Fin r → F2, ∑ w : Fin r → F2, v B (z, w) ^ 2))) ≤
      5 * Delta * ∑ z : Fin r → F2, ∑ w : Fin r → F2, u (z, w) ^ 2 := by
  classical
  let : DecidableEq (Fin r → F2) := Classical.decEq _
  let : DecidableEq ((Fin r → F2) × (Fin r → F2)) := Classical.decEq _
  let L := twoCellTensorGaugeMap (r := r) i i' j j'
  let v := fun (B : TensorSpace p q r) (x : (Fin r → F2) × (Fin r → F2)) =>
    u x * tensorFourierCoeff (Probability.boolIndicator S) (B + L x)
  have hpart {K : Type} [Fintype K] (tag : ((Fin r → F2) × (Fin r → F2)) → K) :=
    tensorIndicator_twoCellGauge_partitionEnergy_le S i i' j j' hi hj u Delta hDelta tag
  have hfull := hpart (K := PUnit) (fun _ => PUnit.unit)
  simp only [Fintype.sum_unique, ite_true, Fintype.sum_prod_type] at hfull
  have hfirst := hpart (K := Fin r → F2) (fun x => x.1)
  have hfirstsum (B : TensorSpace p q r) (t : Fin r → F2) :
      (∑ x : (Fin r → F2) × (Fin r → F2), if x.1 = t then v B x else 0) =
        ∑ w : Fin r → F2, v B (t, w) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp
  have hfirstBound : (∑ B : TensorSpace p q r,
      ∑ t : Fin r → F2, (∑ w : Fin r → F2, v B (t, w)) ^ 2) ≤
      Delta * ∑ z : Fin r → F2, ∑ w : Fin r → F2, u (z, w) ^ 2 := by
    convert hfirst using 1
    · dsimp only [v, L] at hfirstsum ⊢
      apply Finset.sum_congr rfl
      intro B _
      apply Finset.sum_congr rfl
      intro t _
      exact congrArg (fun z : ℝ => z ^ 2) (hfirstsum B t).symm
    · rw [Fintype.sum_prod_type]
  have hsecond := hpart (K := Fin r → F2) (fun x => x.2)
  simp only [Fintype.sum_prod_type] at hsecond
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsecond
  have hdiag := hpart (K := Fin r → F2) (fun x => x.1 + x.2)
  have hd (B : TensorSpace p q r) (t : Fin r → F2) :
      (∑ x : (Fin r → F2) × (Fin r → F2), if x.1 + x.2 = t then v B x else 0) =
        ∑ z : Fin r → F2, v B (z, t + z) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro z _
    have hzz : z + z = 0 := by ext k; exact f2_add_self _
    have hz : z + (t + z) = t := by
      calc
        _ = t + (z + z) := by abel
        _ = t := by rw [hzz, add_zero]
    rw [Finset.sum_eq_single (t + z)]
    · simp [hz]
    · intro w _ hw
      have hn : z + w ≠ t := by
        intro h
        apply hw
        calc
          w = z + (z + w) := by rw [← add_assoc, hzz, zero_add]
          _ = t + z := by rw [h, add_comm]
      simp [hn]
    · simp
  dsimp only [v, L] at hd
  simp only [hd] at hdiag
  simp only [Fintype.sum_prod_type] at hdiag
  have hpoints := hpart (K := (Fin r → F2) × (Fin r → F2)) (fun x => x)
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Fintype.sum_prod_type] at hpoints
  change (∑ B : TensorSpace p q r,
    ((∑ z, ∑ w, v B (z, w)) ^ 2 + (∑ z, (∑ w, v B (z, w)) ^ 2) +
      (∑ w, (∑ z, v B (z, w)) ^ 2) + (∑ t, (∑ z, v B (z, t + z)) ^ 2) +
      ∑ z, ∑ w, v B (z, w) ^ 2)) ≤ _
  simp only [Finset.sum_add_distrib]
  dsimp only [v, L] at hfirstBound ⊢
  linarith only [hfull, hfirstBound, hsecond, hdiag, hpoints]

end Grassmann.BilinearForms
