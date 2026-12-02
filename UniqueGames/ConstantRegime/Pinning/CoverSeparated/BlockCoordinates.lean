import ForMathlib.LinearAlgebra.FiberKernel
import UniqueGames.ConstantRegime.Pinning.CoverSeparated.BlockDeltas
import UniqueGames.ConstantRegime.Pinning.CoverSeparated.CoefficientSpace

/-!
# Free coordinates for slice kernels with repeated tensor tails

Each killed generator contributes a free coefficient. Among the surviving
generators, each active block has one dependent coefficient, determined
by the condition that its coefficients sum to zero.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorBlockCoordinates (dims : List ℕ) :
    AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorBlockCoordinates (dims : List ℕ) :
    Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

namespace TailNear1CoverCore

variable (C : TailNear1CoverCore 4)

/-- When the block values are independent, the tail relations have a free
coordinate at each surviving generator away from the chosen representatives. -/
noncomputable def pairingTailRelationEquivNonRepresentative
    {n2 n3 n4 : ℕ} {β : Type*} [DecidableEq β]
    (p : Tensor [n2]) (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4]) (blk : Fin C.K → β)
    (blockVal : β → Tensor [n3, n4])
    (rep : C.pairingActiveBlockIndex head p blk → C.pairingRestIndex head p)
    (hrep : ∀ a, blk (rep a).1 = a.1)
    (htail : ∀ i, tail i = blockVal (blk i))
    (hBlockLI : LinearIndependent F2 blockVal) :
    ↥(C.pairingTailRelationSubmodule head tail p) ≃ₗ[F2]
      ({j : C.pairingRestIndex head p // j ≠ rep (C.pairingActiveBlockOf head p blk j)} → F2) := by
  classical
  let active := C.pairingActiveBlockOf head p blk
  have hsection : Function.RightInverse rep active := fun a => Subtype.ext (hrep a)
  have hker : C.pairingTailRelationSubmodule head tail p =
      (ForMathlib.fiberSumLinearMap (R := F2) active).ker := by
    have hblock (j : C.pairingRestIndex head p) (a : C.pairingActiveBlockIndex head p blk) :
        C.pairingActiveBlockOf head p blk j = a ↔ blk j.1 = a.1 :=
      ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
    ext c
    rw [C.mem_pairingTailRelationSubmodule_iff_blockSums_zero_of_tail_factors
      p head tail blk blockVal htail hBlockLI, ForMathlib.mem_ker_fiberSumLinearMap]
    simp only [active, hblock]
  exact (LinearEquiv.ofEq _ _ hker).trans
    (ForMathlib.fiberSumKerEquivNonRepresentative active rep hsection)

/-- A slice kernel for independent core generators with repeated tails has
free coordinates at killed generators and nonrepresentative survivors. -/
noncomputable def pairingInterSliceKerEquivBlockCoordinates
    {n2 n3 n4 : ℕ} {β : Type*} [DecidableEq β]
    (p : Tensor [n2]) (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4]) (blk : Fin C.K → β)
    (blockVal : β → Tensor [n3, n4])
    (rep : C.pairingActiveBlockIndex head p blk → C.pairingRestIndex head p)
    (hrep : ∀ a, blk (rep a).1 = a.1)
    (hys : ∀ i, C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (htail : ∀ i, tail i = blockVal (blk i))
    (hLI : LinearIndependent F2 (C.ysCore [n2, n3, n4]))
    (hBlockLI : LinearIndependent F2 blockVal) :
    ↥(C.pairingInterSliceKer (n3 := n3) (n4 := n4) p) ≃ₗ[F2]
      (C.pairingKilledIndex head p → F2) ×
        ({j : C.pairingRestIndex head p // j ≠ rep (C.pairingActiveBlockOf head p blk j)} → F2) :=
  (C.interSliceKerLinearEquivPairingKilledCoeffProdRelations_of_tensorConcat_pairing_of_linearIndependent
    p head tail hys hLI).trans
      (LinearEquiv.prodCongr (LinearEquiv.refl F2 _)
        (C.pairingTailRelationEquivNonRepresentative p head tail blk blockVal rep hrep htail hBlockLI))

end TailNear1CoverCore
end
end UniqueGames.ConstantRegime
