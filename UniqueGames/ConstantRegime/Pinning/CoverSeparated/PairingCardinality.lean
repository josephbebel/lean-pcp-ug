import UniqueGames.ConstantRegime.Pinning.CoverSeparated.PairingRelations

/-!
# ConstantRegime: local cardinality bounds from separated pairing data

For separated generators `ysCore i = q_i ⊗ t_i`, the exact kernel decomposition gives a direct
point-count bound on the `d = 4` slice-kernel intersection:

* each zero-pairing generator contributes one dimension, and
* the surviving tail relation submodule contributes its nullity.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4SeparatedCard (dims : List ℕ) : AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorD4SeparatedCard (dims : List ℕ) : Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

local instance instFintypeTensorD4SeparatedCard (dims : List ℕ) : Fintype (Tensor dims) :=
  UniqueGames.instFintypeTensor (dims := dims)

namespace TailNear1CoverCore

variable (C : TailNear1CoverCore 4)

/-- For separated generators, the good-prefix slice-kernel intersection has at most
`2 ^ (|S_0(p)| + dim Rel_p)` points. -/
theorem card_inter_sliceKer_le_pow_card_pairingKilled_add_finrank_relations_of_tensorConcat_pairing
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i)) :
    Nat.card
        (↥(C.toTailForcingCore.Tcore [n2, n3, n4]
          ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p))
      ≤
    2 ^ ((pairingKilledFinset (C := C) head p).card
      +
      Module.finrank F2
        ↥(pairingTailRelationSubmodule
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p)) := by
  let U : Submodule F2 (Tensor [n2, n3, n4]) :=
    C.toTailForcingCore.Tcore [n2, n3, n4] ⊓
      sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p
  let : AddCommGroup ↥U := Submodule.addCommGroup U
  let : Module F2 ↥U := SubmoduleClass.module U
  let : Fintype ↥U := by
    classical
    exact inferInstance
  have hfin :
      Module.finrank F2 ↥U
        ≤
      (pairingKilledFinset (C := C) head p).card
        +
      Module.finrank F2
        ↥(pairingTailRelationSubmodule
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p) :=
    finrank_inter_sliceKer_le_card_pairingKilled_add_finrank_relations_of_tensorConcat_pairing
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (p := p) (head := head) (tail := tail) hys
  calc
    Nat.card ↥U = Nat.card F2 ^ Module.finrank F2 ↥U := by
      have hcard :
          Fintype.card ↥U = Fintype.card F2 ^ Module.finrank F2 ↥U := by
        exact
          @Module.card_eq_pow_finrank
            F2
            ↥U
            inferInstance
            (Submodule.addCommGroup U)
            (SubmoduleClass.module U)
            inferInstance
            inferInstance
      simpa [Nat.card_eq_fintype_card] using hcard
    _ ≤ Nat.card F2 ^
          ((pairingKilledFinset (C := C) head p).card
            +
            Module.finrank F2
              ↥(pairingTailRelationSubmodule
                (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p)) := by
      exact Nat.pow_le_pow_right (by simp) hfin
    _ = 2 ^ ((pairingKilledFinset (C := C) head p).card
          +
          Module.finrank F2
            ↥(pairingTailRelationSubmodule
              (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p)) := by
      simp [F2]

end TailNear1CoverCore

end

end UniqueGames.ConstantRegime
