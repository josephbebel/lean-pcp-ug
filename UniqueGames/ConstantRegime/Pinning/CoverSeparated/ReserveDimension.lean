import ForMathlib.LinearAlgebra.RelationRestriction
import UniqueGames.ConstantRegime.Pinning.CoverSeparated.ReserveSet

/-!
# Dimension bounds from reserve witnesses

An invertible evaluation matrix makes the surviving tails outside the
reserve linearly independent. The relation space thus has dimension at
most the size of the reserve.
-/

namespace UniqueGames.ConstantRegime.TailNear1CoverCore

open Boolean

noncomputable section

local instance (dims : List ℕ) : AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance (dims : List ℕ) : Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

variable (C : TailNear1CoverCore 4)

/-- Evaluation at the witness coordinates detects all relations among the
non-reserve tails when the evaluation matrix is invertible. -/
theorem pairingReserveComplement_linearIndependent_of_evalMatrix_isUnit
    {n2 n3 n4 : ℕ} (head : Fin C.K → Tensor [n2]) (tail : Fin C.K → Tensor [n3, n4])
    (p : Tensor [n2]) (R : Finset (pairingRestIndex (C := C) head p))
    (x : pairingReserveComplementIndex (C := C) head p R → Idx [n3, n4])
    (hA : IsUnit (pairingReserveEvalMatrix (C := C) head tail p R x).det) :
    LinearIndependent F2 (fun j : pairingReserveComplementIndex (C := C) head p R =>
      tail j.1.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let A := pairingReserveEvalMatrix (C := C) head tail p R x
  have hmul : A.mulVec c = 0 := by
    ext j
    have h := congrFun hc (x j)
    simpa [A, pairingReserveEvalMatrix, Matrix.mulVec, dotProduct, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm] using h
  have hinj := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det A).mpr hA)
  have hc0 : c = 0 := hinj (hmul.trans (Matrix.mulVec_zero A).symm)
  exact fun j => congrFun hc0 j

/-- An invertible witness matrix bounds the dimension of the relation space
by the number of reserved indices. -/
theorem finrank_pairingTailRelationSubmodule_le_card_reserve_of_evalMatrix_isUnit
    {n2 n3 n4 : ℕ} (head : Fin C.K → Tensor [n2]) (tail : Fin C.K → Tensor [n3, n4])
    (p : Tensor [n2]) (R : Finset (pairingRestIndex (C := C) head p))
    (x : pairingReserveComplementIndex (C := C) head p R → Idx [n3, n4])
    (hA : IsUnit (pairingReserveEvalMatrix (C := C) head tail p R x).det) :
    Module.finrank F2 (pairingTailRelationSubmodule (C := C) head tail p) ≤ R.card := by
  exact ForMathlib.finrank_ker_linearCombination_le_card_of_compl_linearIndependent
    (fun j : pairingRestIndex (C := C) head p => tail j.1) R
    (pairingReserveComplement_linearIndependent_of_evalMatrix_isUnit C head tail p R x hA)

/-- Invertible coordinate witnesses bound the contribution of the
surviving relations to the slice kernel. -/
theorem finrank_inter_sliceKer_le_card_pairingKilled_add_card_reserve_of_tensorConcat_pairing_of_linearIndependent_of_evalMatrix_isUnit
    {n2 n3 n4 : ℕ} (p : Tensor [n2]) (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4]) (R : Finset (pairingRestIndex (C := C) head p))
    (x : pairingReserveComplementIndex (C := C) head p R → Idx [n3, n4])
    (hys : ∀ i : Fin C.K,
      C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (hCoreLI : LinearIndependent F2 (C.ysCore [n2, n3, n4]))
    (hA : IsUnit (pairingReserveEvalMatrix (C := C) head tail p R x).det) :
    Module.finrank F2
      ↥(C.toTailForcingCore.Tcore [n2, n3, n4]
        ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p) ≤
      (pairingKilledFinset (C := C) head p).card + R.card := by
  rw [finrank_inter_sliceKer_eq_card_pairingKilled_add_finrank_relations_of_tensorConcat_pairing_of_linearIndependent
    (C := C) (p := p) (head := head) (tail := tail) hys hCoreLI]
  exact Nat.add_le_add le_rfl
    (finrank_pairingTailRelationSubmodule_le_card_reserve_of_evalMatrix_isUnit C head tail p R x hA)

/-- An upper unitriangular matrix of coordinate witnesses gives the slice
kernel dimension bound for the separated core. -/
theorem finrank_inter_sliceKer_le_card_pairingKilled_add_card_reserve_of_tensorConcat_pairing_of_linearIndependent_of_unitriangularWitness
    {n2 n3 n4 : ℕ} (p : Tensor [n2]) (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4]) (R : Finset (pairingRestIndex (C := C) head p))
    (x : pairingReserveComplementIndex (C := C) head p R → Idx [n3, n4])
    (hys : ∀ i : Fin C.K,
      C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (hCoreLI : LinearIndependent F2 (C.ysCore [n2, n3, n4]))
    (hDiag : ∀ j, tail j.1.1 (x j) = 1)
    (hTri : ∀ j k : pairingReserveComplementIndex (C := C) head p R,
      k.1.1 < j.1.1 → tail k.1.1 (x j) = 0) :
    Module.finrank F2
      ↥(C.toTailForcingCore.Tcore [n2, n3, n4]
        ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p) ≤
      (pairingKilledFinset (C := C) head p).card + R.card := by
  have hA : IsUnit (pairingReserveEvalMatrix (C := C) head tail p R x).det := by
    rw [Matrix.det_of_isUpperTriangular
      (pairingReserveEvalMatrix_blockTriangular_of_unitriangularWitness C head tail p R x hTri)]
    simp [pairingReserveEvalMatrix, hDiag]
  exact
    finrank_inter_sliceKer_le_card_pairingKilled_add_card_reserve_of_tensorConcat_pairing_of_linearIndependent_of_evalMatrix_isUnit
      C p head tail R x hys hCoreLI hA

end

end UniqueGames.ConstantRegime.TailNear1CoverCore
