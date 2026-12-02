import Grassmann.BilinearForms.Fiber.Cylinders
import Grassmann.BilinearForms.PartitionRank.PacketKernel
import Grassmann.BilinearForms.PartitionRank.RankTwoBias

/-!
# The direction and annihilator of a cross cylinder

Coordinate geometry for the Fourier formulas of cylinder indicators.
-/

noncomputable section

namespace Grassmann.BilinearForms.Cylinders

open Grassmann.BilinearForms Boolean
open scoped BigOperators

/-- The cylinder point whose free complement is zero. -/
def cylinderOrigin {n : ℕ} (i : Fin n) (t : Fin n → F2) : TensorSpace n n n :=
  fillCrossCylinder i t (fun _ => 0)

/-- The linear direction consists of tensors zero on row and column `i`. -/
def cylinderDirection {n : ℕ} (i : Fin n) : Submodule F2 (TensorSpace n n n) where
  carrier := {x | crossCylinder i 0 x}
  zero_mem' := by simp [crossCylinder]
  add_mem' := by
    rintro x y ⟨hxrow, hxcol⟩ ⟨hyrow, hycol⟩
    constructor
    · intro c
      simp [hxrow, hyrow]
    · intro r hr
      simp [hxcol r hr, hycol r hr]
  smul_mem' := by
    rintro s x ⟨hxrow, hxcol⟩
    constructor
    · intro c
      simp [hxrow]
    · intro r hr
      simp [hxcol r hr]

/-- The frequency strip consists of tensors supported on row or column `i`. -/
def crossStrip {n : ℕ} (i : Fin n) : Submodule F2 (TensorSpace n n n) where
  carrier := {A | ∀ r c, r ≠ i → c ≠ i → A r c = 0}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB r c hr hc
    simp [hA r c hr hc, hB r c hr hc]
  smul_mem' := by
    intro s A hA r c hr hc
    simp [hA r c hr hc]

/-- Equation (2.5): the cylinder direction's exact annihilator is the
row-or-column frequency strip. -/
theorem tensorPacketCommonKernel_cylinderDirection_iff {n : ℕ}
    (i : Fin n) (A : TensorSpace n n n) :
    tensorPacketCommonKernel (cylinderDirection i) A ↔ A ∈ crossStrip i := by
  classical
  have heval (T : TensorSpace n n n) :
      tensorEvaluationFunctional A T =
      ∑ r : Fin n, ∑ c : Fin n, ∑ k : Fin n, T r c k * A r c k := by
    rw [tensorEvaluationFunctional_apply]
    unfold frobeniusPairing
    change (∑ j : Fin (n * n), ∑ k : Fin n,
      T (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 k *
        A (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 k) = _
    rw [finProdFinEquiv.symm.sum_comp
      (fun rc : Fin n × Fin n => ∑ k : Fin n, T rc.1 rc.2 k * A rc.1 rc.2 k)]
    rw [Fintype.sum_prod_type]
  constructor
  · intro h
    change ∀ r c, r ≠ i → c ≠ i → A r c = 0
    intro r c hr hc
    funext k
    let T : TensorSpace n n n := Pi.single r (Pi.single c (Pi.single k 1))
    have hT : T ∈ cylinderDirection i := by
      change crossCylinder i 0 T
      constructor
      · intro j
        simp [T, Ne.symm hr]
      · intro j _
        simp [T, Pi.single_apply, ite_apply, Ne.symm hc]
    have hz := LinearMap.mem_ker.mp (h hT)
    rw [heval] at hz
    simp [T, Pi.single_apply, ite_apply, ite_mul] at hz
    exact hz
  · intro h T hT
    apply LinearMap.mem_ker.mpr
    rw [heval]
    apply Finset.sum_eq_zero
    intro r _
    apply Finset.sum_eq_zero
    intro c _
    apply Finset.sum_eq_zero
    intro k _
    change crossCylinder i 0 T at hT
    by_cases hr : r = i
    · subst r
      simp [hT.1 c]
    · by_cases hc : c = i
      · subst c
        simp [hT.2 r hr]
      · have hzero := h r c hr hc
        simp [hzero]

/-- A cylinder is exactly the affine translate of its zero-row, zero-column
direction by the specified origin. -/
theorem crossCylinder_iff_sub_origin_mem {n : ℕ}
    (i : Fin n) (t : Fin n → F2) (x : TensorSpace n n n) :
    crossCylinder i t x ↔ x - cylinderOrigin i t ∈ cylinderDirection i := by
  have ho : crossCylinder i t (cylinderOrigin i t) := fillCrossCylinder_mem i t _
  change crossCylinder i t x ↔ crossCylinder i 0 (x - cylinderOrigin i t)
  constructor
  · intro hx
    constructor
    · intro j
      change x i j - cylinderOrigin i t i j = 0
      rw [hx.1 j, ho.1 j]
      simp
    · intro j hj
      change x j i - cylinderOrigin i t j i = 0
      rw [hx.2 j hj, ho.2 j hj]
      simp
  · intro hx
    constructor
    · intro j
      exact (sub_eq_zero.mp (hx.1 j)).trans (ho.1 j)
    · intro j hj
      exact (sub_eq_zero.mp (hx.2 j hj)).trans (ho.2 j hj)

/-- Translation by the chosen origin is an exact finite parametrization
used in the signed affine-cylinder Fourier formula. -/
def cylinderDirectionEquivCrossCylinder {n : ℕ} (i : Fin n) (t : Fin n → F2) :
    cylinderDirection i ≃ {x : TensorSpace n n n // crossCylinder i t x} where
  toFun u := ⟨cylinderOrigin i t + u.1, by
    apply (crossCylinder_iff_sub_origin_mem i t _).mpr
    simp⟩
  invFun x := ⟨x.1 - cylinderOrigin i t,
    (crossCylinder_iff_sub_origin_mem i t x.1).mp x.2⟩
  left_inv u := by
    apply Subtype.ext
    simp
  right_inv x := by
    apply Subtype.ext
    simp

/-- Every cross-strip frequency is a sum of the actual row slice and the
remaining column slice, hence has partition rank at most two. -/
theorem isPartitionRankAtMostTwo_of_mem_crossStrip {n : ℕ}
    (i : Fin n) (A : TensorSpace n n n) (hA : A ∈ crossStrip i) :
    IsPartitionRankAtMostTwo A := by
  let e : Fin n → F2 := Pi.single i 1
  let R : MatrixSpace n n := A i
  let C : MatrixSpace n n := fun r k => if r = i then 0 else A r i k
  refine ⟨tensorOfU e R, tensorOfV e C, Or.inl ⟨e, R, rfl⟩,
    Or.inr (Or.inl ⟨e, C, rfl⟩), ?_⟩
  ext r c k
  by_cases hr : r = i
  · subst r
    simp [tensorOfU, tensorOfV, e, R, C]
  · by_cases hc : c = i
    · subst c
      simp [tensorOfU, tensorOfV, e, R, C, hr]
    · have hzero := congrFun (hA r c hr hc) k
      simp [tensorOfU, tensorOfV, e, R, C, hr, hc, hzero]

end Grassmann.BilinearForms.Cylinders
