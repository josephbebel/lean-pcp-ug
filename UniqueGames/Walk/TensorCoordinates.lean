import UniqueGames.Walk.Mixed

/-!
# Coordinate evaluation functionals on tensors

Basis tensors and evaluation at a coordinate, as linear functionals on the tensor space
`Tensor dims = Idx dims → F2`.
-/

namespace UniqueGames
section
open Boolean

/-- The basis tensor `e_q`: the indicator of the coordinate `q` in `Tensor dims`. -/
def basisTensor {dims : List ℕ} (q : Idx dims) : Tensor dims :=
  fun q' => if q' = q then 1 else 0

/-- Evaluation at the coordinate `q`, as an `F2`-linear functional on `Tensor dims`. -/
def evalCoord {dims : List ℕ} (q : Idx dims) :
    Tensor dims →ₗ[F2] F2 where
  toFun z := z q
  map_add' x y := by
    rfl
  map_smul' a x := by
    rfl

@[simp] theorem evalCoord_apply {dims : List ℕ} (q : Idx dims) (z : Tensor dims) :
    evalCoord q z = z q := rfl

@[simp] theorem basisTensor_apply {dims : List ℕ} (q q' : Idx dims) :
    basisTensor q q' = if q' = q then 1 else 0 := rfl

@[simp] theorem evalCoord_basisTensor_same {dims : List ℕ} (q : Idx dims) :
    evalCoord q (basisTensor q) = 1 := by
  change (if q = q then 1 else 0) = 1
  simp

@[simp] theorem evalCoord_basisTensor_ne {dims : List ℕ} {q q' : Idx dims} (h : q' ≠ q) :
    evalCoord q (basisTensor q') = 0 := by
  have h' : q ≠ q' := by
    intro hqq'
    exact h hqq'.symm
  change (if q = q' then 1 else 0) = 0
  simp [h']

end
end UniqueGames
