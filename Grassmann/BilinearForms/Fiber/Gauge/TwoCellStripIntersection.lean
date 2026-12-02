import Grassmann.BilinearForms.Fiber.Gauge.CoordinateGaugeMask

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms Boolean AffineStrips Classical

/-- A coordinate mixed strip consists exactly of the tensors supported on its
chosen row or column of vector-valued cells. -/
theorem mem_coordinateTensorStrip_iff {p q r : ℕ} (A : TensorSpace p q r)
    (i : Fin p) (j : Fin q) :
    A ∈ tensorStrip (Pi.single i 1) (Pi.single j 1) ↔
      ∀ a b, a ≠ i → b ≠ j → A a b = 0 := by
  constructor
  · rintro ⟨B, C, rfl⟩ a b ha hb
    funext k
    simp [tensorOfU, tensorOfV, ha, hb]
  · intro h
    refine ⟨(fun b k => A i b k),
      (fun a k => A a j k - (Pi.single i (1 : F2) : Fin p → F2) a * A i j k), ?_⟩
    ext a b k
    by_cases ha : a = i
    · subst a
      simp [tensorOfU, tensorOfV]
    · by_cases hb : b = j
      · subst b
        simp [tensorOfU, tensorOfV, ha]
      · have hz := congrFun (h a b ha hb) k
        simp [tensorOfU, tensorOfV, ha, hb, hz]

/-- The two surviving cells of the intersection of distinct coordinate strips. -/
def twoCellTensorGaugeMap {p q r : ℕ} (i i' : Fin p) (j j' : Fin q) :
    ((Fin r → F2) × (Fin r → F2)) →ₗ[F2] TensorSpace p q r where
  toFun x := coordinateTensorGaugeMap i j' x.1 + coordinateTensorGaugeMap i' j x.2
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' t x := by simp

/-- The actual two-cell coordinates are unique when both strip factors differ. -/
theorem twoCellTensorGaugeMap_injective {p q r : ℕ}
    (i i' : Fin p) (j j' : Fin q) (hi : i ≠ i') (hj : j ≠ j') :
    Function.Injective (twoCellTensorGaugeMap (r := r) i i' j j') := by
  intro x y h
  apply Prod.ext
  · funext k
    have hk := congrFun (congrFun (congrFun h i) j') k
    simp [twoCellTensorGaugeMap, coordinateTensorGaugeMap, pureTensor, hi, Ne.symm hj] at hk
    exact hk
  · funext k
    have hk := congrFun (congrFun (congrFun h i') j) k
    simp [twoCellTensorGaugeMap, coordinateTensorGaugeMap, pureTensor, hj, Ne.symm hi] at hk
    exact hk

/-- Equation (8.2): the actual intersection is exactly the two cross cells. -/
theorem twoCellTensorGaugeMap_range {p q r : ℕ}
    (i i' : Fin p) (j j' : Fin q) (hi : i ≠ i') (hj : j ≠ j') :
    (twoCellTensorGaugeMap (r := r) i i' j j').range =
      tensorStrip (Pi.single i 1) (Pi.single j 1) ⊓
        tensorStrip (Pi.single i' 1) (Pi.single j' 1) := by
  apply le_antisymm
  · rintro A ⟨x, rfl⟩
    constructor
    · apply (mem_coordinateTensorStrip_iff _ i j).mpr
      intro a b ha hb
      funext k
      simp [twoCellTensorGaugeMap, coordinateTensorGaugeMap, pureTensor, ha, hb]
    · apply (mem_coordinateTensorStrip_iff _ i' j').mpr
      intro a b ha hb
      funext k
      simp [twoCellTensorGaugeMap, coordinateTensorGaugeMap, pureTensor, ha, hb]
  · intro A hA
    have h0 := (mem_coordinateTensorStrip_iff A i j).mp hA.1
    have h1 := (mem_coordinateTensorStrip_iff A i' j').mp hA.2
    refine ⟨(A i j', A i' j), ?_⟩
    ext a b k
    by_cases ha : a = i
    · subst a
      by_cases hb : b = j'
      · subst b
        simp [twoCellTensorGaugeMap, coordinateTensorGaugeMap, pureTensor, hi, Ne.symm hj]
      · have hz := congrFun (h1 i b hi hb) k
        simp [twoCellTensorGaugeMap, coordinateTensorGaugeMap, pureTensor, hi, hb, hz]
    · by_cases ha' : a = i'
      · subst a
        by_cases hb : b = j
        · subst b
          simp [twoCellTensorGaugeMap, coordinateTensorGaugeMap, pureTensor, hj, Ne.symm hi]
        · have hz := congrFun (h0 i' b (Ne.symm hi) hb) k
          simp [twoCellTensorGaugeMap, coordinateTensorGaugeMap, pureTensor, ha, hb, hz]
      · have hz : A a b k = 0 := by
          by_cases hb : b = j
          · subst b
            exact congrFun (h1 a j ha' hj) k
          · exact congrFun (h0 a b ha hb) k
        simp [twoCellTensorGaugeMap, coordinateTensorGaugeMap, pureTensor, ha, ha', hz]

end Grassmann.BilinearForms
