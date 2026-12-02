import UniqueGames.ConstantRegime.Pinning.CoverSeparated.PairingExactDimension
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# ConstantRegime: separated `d = 4` core in rank/nullity form

For a separated core `ysCore i = q_i ⊗ t_i`, the local `d = 4` quantity

`|S_0(p)| + dim Rel_p`

has the intended rank-nullity expression

`|S_0(p)| + |J(p)| - rank(span of surviving tails)`.

The relation space is the kernel of the surviving tails' linear-combination map,
whose range is their span. Under linear independence of the core generators,
this gives the dimension formula for `Tcore ∩ sliceKer p`.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4SeparatedRank (dims : List ℕ) :
    AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorD4SeparatedRank (dims : List ℕ) :
    Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

namespace TailNear1CoverCore

variable (C : TailNear1CoverCore 4)

noncomputable def pairingRestTailSpan
    {n2 n3 n4 : ℕ}
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (p : Tensor [n2]) :
    Submodule F2 (Tensor [n3, n4]) :=
  Submodule.span F2
    (Set.range fun j : pairingRestIndex (C := C) head p => tail j.1)

theorem finrank_pairingTailRelationSubmodule_eq_restCard_sub_finrank_pairingRestTailSpan
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4]) :
    Module.finrank F2
      ↥(pairingTailRelationSubmodule
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p)
      =
    Fintype.card (pairingRestIndex (C := C) head p)
      -
    Module.finrank F2
      ↥(pairingRestTailSpan
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p) := by
  let v := fun j : pairingRestIndex (C := C) head p => tail j.1
  have h := (Fintype.linearCombination F2 v).finrank_range_add_finrank_ker
  rw [Fintype.range_linearCombination, Module.finrank_pi] at h
  change Module.finrank F2 ↥(LinearMap.ker (Fintype.linearCombination F2 v)) =
    Fintype.card (pairingRestIndex (C := C) head p) -
      Module.finrank F2 ↥(Submodule.span F2 (Set.range v))
  omega

theorem finrank_inter_sliceKer_eq_card_pairingKilled_add_restCard_sub_finrank_pairingRestTailSpan_of_tensorConcat_pairing_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (hCoreLI : LinearIndependent F2 (C.ysCore [n2, n3, n4])) :
    Module.finrank F2
      ↥(C.toTailForcingCore.Tcore [n2, n3, n4]
        ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
      =
    (pairingKilledFinset (C := C) head p).card
      +
    (Fintype.card (pairingRestIndex (C := C) head p)
      -
    Module.finrank F2
      ↥(pairingRestTailSpan
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p)) := by
  rw [finrank_inter_sliceKer_eq_card_pairingKilled_add_finrank_relations_of_tensorConcat_pairing_of_linearIndependent
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (p := p) (head := head) (tail := tail) hys hCoreLI]
  rw [finrank_pairingTailRelationSubmodule_eq_restCard_sub_finrank_pairingRestTailSpan
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (p := p) (head := head) (tail := tail)]

end TailNear1CoverCore

end

end UniqueGames.ConstantRegime
