import ForMathlib.LinearAlgebra.QuotientRelations
import UniqueGames.ConstantRegime.Pinning.CoverSeparated.ReserveSet

/-!
# Exact slice-kernel dimension with quotient-independent tails

When tails outside the reserve are independent modulo its span, every
surviving relation is supported on the reserve. The dimension formula for
the slice kernel therefore counts only relations among the reserved tails.
-/

namespace UniqueGames.ConstantRegime.TailNear1CoverCore

open Boolean

noncomputable section

local instance instAddCommGroupTensorReserveQuotient (dims : List ℕ) :
    AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorReserveQuotient (dims : List ℕ) : Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

variable (C : TailNear1CoverCore 4)

/-- The rank correction in the slice kernel is exactly the nullity of
the family of reserved tails. -/
theorem finrank_inter_sliceKer_eq_card_pairingKilled_add_reserveNullity_of_quotientLinearIndependent
    {n2 n3 n4 : ℕ} (p : Tensor [n2]) (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4]) (R : Finset (pairingRestIndex (C := C) head p))
    (hys : ∀ i : Fin C.K,
      C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (hCoreLI : LinearIndependent F2 (C.ysCore [n2, n3, n4]))
    (hLI : LinearIndependent F2 (fun j : pairingReserveComplementIndex (C := C) head p R =>
      pairingReserveTailQuotientMap (C := C) head tail p R (tail j.1.1))) :
    Module.finrank F2
      ↥(C.toTailForcingCore.Tcore [n2, n3, n4]
        ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p) =
      (pairingKilledFinset (C := C) head p).card + Module.finrank F2
        (LinearMap.ker (Fintype.linearCombination F2 (fun j : R => tail j.1.1))) := by
  rw [finrank_inter_sliceKer_eq_card_pairingKilled_add_finrank_relations_of_tensorConcat_pairing_of_linearIndependent
    (C := C) (p := p) (head := head) (tail := tail) hys hCoreLI]
  congr 1
  exact (ForMathlib.linearCombinationKerEquivSubtypeOfQuotientIndependent
    (fun j : pairingRestIndex (C := C) head p => tail j.1) R hLI).finrank_eq

/-- The reserve's cardinality bounds its contribution to the kernel dimension. -/
theorem finrank_inter_sliceKer_le_card_pairingKilled_add_card_reserve_of_tensorConcat_pairing_of_linearIndependent_of_quotientLinearIndependent
    {n2 n3 n4 : ℕ} (p : Tensor [n2]) (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4]) (R : Finset (pairingRestIndex (C := C) head p))
    (hys : ∀ i : Fin C.K,
      C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (hCoreLI : LinearIndependent F2 (C.ysCore [n2, n3, n4]))
    (hLI : LinearIndependent F2 (fun j : pairingReserveComplementIndex (C := C) head p R =>
      pairingReserveTailQuotientMap (C := C) head tail p R (tail j.1.1))) :
    Module.finrank F2
      ↥(C.toTailForcingCore.Tcore [n2, n3, n4]
        ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p) ≤
      (pairingKilledFinset (C := C) head p).card + R.card := by
  rw [finrank_inter_sliceKer_eq_card_pairingKilled_add_reserveNullity_of_quotientLinearIndependent
    C p head tail R hys hCoreLI hLI]
  exact Nat.add_le_add le_rfl (by
    simpa only [Module.finrank_pi, Fintype.card_coe] using
      (Fintype.linearCombination F2 (fun j : R => tail j.1.1)).ker.finrank_le)

end

end UniqueGames.ConstantRegime.TailNear1CoverCore
