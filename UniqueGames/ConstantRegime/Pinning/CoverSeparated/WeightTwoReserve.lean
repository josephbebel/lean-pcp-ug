import UniqueGames.ConstantRegime.Pinning.CoverSeparated.ReserveDimension
import UniqueGames.Walk.TensorCoordinates

/-!
# Graph bounds for weight-two reserves
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4SeparatedWeightTwo (dims : List ℕ) :
    AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorD4SeparatedWeightTwo (dims : List ℕ) :
    Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

namespace TailNear1CoverCore

variable (C : TailNear1CoverCore 4)

theorem basisTensor_add_basisTensor_apply_of_ne
    {dims : List ℕ}
    {u v x : Idx dims} :
    (basisTensor u + basisTensor v) x =
      (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
  simp [basisTensor]

theorem weightTwoTail_eval_selfWitness
    {dims : List ℕ}
    {u v x : Idx dims}
    (huv : u ≠ v)
    (hx : x = u ∨ x = v) :
    (basisTensor u + basisTensor v) x = 1 := by
  rcases hx with rfl | rfl
  · simp [basisTensor, huv]
  · simp [basisTensor, huv.symm]

theorem weightTwoTail_eval_zero_of_not_endpoints
    {dims : List ℕ}
    {u v x : Idx dims}
    (hxu : x ≠ u)
    (hxv : x ≠ v) :
    (basisTensor u + basisTensor v) x = 0 := by
  simp [basisTensor, hxu, hxv]

/-- Endpoint witnesses bound the slice kernel for weight-two tail templates. -/

theorem finrank_inter_sliceKer_le_card_pairingKilled_add_card_reserve_of_tensorConcat_weightTwo_unitriangularWitness
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (u v : Fin C.K → Idx [n3, n4])
    (R : Finset (pairingRestIndex (C := C) head p))
    (x : pairingReserveComplementIndex (C := C) head p R → Idx [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i =
          tensorConcat [n2] [n3, n4] (head i) (basisTensor (u i) + basisTensor (v i)))
    (hCoreLI : LinearIndependent F2 (C.ysCore [n2, n3, n4]))
    (huv : ∀ i : Fin C.K, u i ≠ v i)
    (hDiagWitness :
      ∀ j : pairingReserveComplementIndex (C := C) head p R,
        x j = u j.1.1 ∨ x j = v j.1.1)
    (hTriWitness :
      ∀ j k : pairingReserveComplementIndex (C := C) head p R,
        k.1.1 < j.1.1 → x j ≠ u k.1.1 ∧ x j ≠ v k.1.1) :
    Module.finrank F2
      ↥(C.toTailForcingCore.Tcore [n2, n3, n4]
        ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
      ≤
    (pairingKilledFinset (C := C) head p).card + R.card := by
  let tail : Fin C.K → Tensor [n3, n4] := fun i => basisTensor (u i) + basisTensor (v i)
  have hDiag :
      ∀ j : pairingReserveComplementIndex (C := C) head p R,
        tail j.1.1 (x j) = 1 := by
    intro j
    exact weightTwoTail_eval_selfWitness (huv j.1.1) (hDiagWitness j)
  have hTri :
      ∀ j k : pairingReserveComplementIndex (C := C) head p R,
        k.1.1 < j.1.1 → tail k.1.1 (x j) = 0 := by
    intro j k hjk
    rcases hTriWitness j k hjk with ⟨hxu, hxv⟩
    exact weightTwoTail_eval_zero_of_not_endpoints hxu hxv
  exact
    finrank_inter_sliceKer_le_card_pairingKilled_add_card_reserve_of_tensorConcat_pairing_of_linearIndependent_of_unitriangularWitness
      (C := C)
      (n2 := n2) (n3 := n3) (n4 := n4)
      (p := p)
      (head := head)
      (tail := tail)
      (R := R)
      (x := x)
      (hys := by
        intro i
        simpa [tail] using hys i)
      (hCoreLI := hCoreLI)
      (hDiag := hDiag)
      (hTri := hTri)

end TailNear1CoverCore

end

end UniqueGames.ConstantRegime
