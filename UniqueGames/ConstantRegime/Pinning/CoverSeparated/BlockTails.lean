import UniqueGames.ConstantRegime.Pinning.CoverSeparated.TailRank
import UniqueGames.ConstantRegime.Pinning.CoverCore.RelationNullityCover

/-!
# Rank-nullity and duplicate costs of repeated tails
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4SeparatedBlocks (dims : List ℕ) :
    AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorD4SeparatedBlocks (dims : List ℕ) :
    Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

namespace TailNear1CoverCore

variable (C : TailNear1CoverCore 4)

noncomputable def pairingActiveBlockFiberFinset
    {n2 : ℕ} {β : Type*} [DecidableEq β]
    (head : Fin C.K → Tensor [n2]) (p : Tensor [n2]) (blk : Fin C.K → β)
    (a : β) : Finset (pairingRestIndex (C := C) head p) :=
  Finset.univ.filter (fun j : pairingRestIndex (C := C) head p => blk j.1 = a)

noncomputable def pairingActiveBlockFinset
    {n2 : ℕ} {β : Type*} [DecidableEq β]
    (head : Fin C.K → Tensor [n2]) (p : Tensor [n2]) (blk : Fin C.K → β) : Finset β :=
  Finset.univ.image (fun j : pairingRestIndex (C := C) head p => blk j.1)

theorem finrank_pairingTailRelationSubmodule_eq_restCard_sub_activeBlocks_of_tail_factors
    {n2 n3 n4 : ℕ} {β : Type*} [DecidableEq β]
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (blk : Fin C.K → β)
    (blockVal : β → Tensor [n3, n4])
    (htail : ∀ i : Fin C.K, tail i = blockVal (blk i))
    (hBlockLI : LinearIndependent F2 blockVal) :
    Module.finrank F2
      ↥(pairingTailRelationSubmodule
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p)
      =
    Fintype.card (pairingRestIndex (C := C) head p)
      -
    (pairingActiveBlockFinset (C := C) (head := head) p blk).card := by
  let S := pairingActiveBlockFinset (C := C) head p blk
  let v : S → Tensor [n3, n4] := fun a => blockVal a
  have hv : LinearIndependent F2 v := hBlockLI.comp Subtype.val Subtype.val_injective
  have hrange : (Set.range fun j : pairingRestIndex (C := C) head p => tail j.1) =
      Set.range v := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨⟨blk j.1, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩, (htail j.1).symm⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp a.property
      exact ⟨j, (htail j.1).trans (congrArg blockVal hj)⟩
  rw [finrank_pairingTailRelationSubmodule_eq_restCard_sub_finrank_pairingRestTailSpan]
  have hspan : pairingRestTailSpan (C := C) head tail p = Submodule.span F2 (Set.range v) := by
    unfold pairingRestTailSpan
    exact congrArg (Submodule.span F2) hrange
  rw [hspan, finrank_span_eq_card hv, Fintype.card_coe]

theorem card_pairingActiveBlockFiberFinset_pos_of_mem_active
    {n2 : ℕ} {β : Type*} [DecidableEq β]
    (head : Fin C.K → Tensor [n2]) (p : Tensor [n2]) (blk : Fin C.K → β)
    {a : β}
    (ha : a ∈ pairingActiveBlockFinset (C := C) (head := head) p blk) :
    0 < (pairingActiveBlockFiberFinset (C := C) (head := head) p blk a).card := by
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ha
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩

theorem sum_card_pairingActiveBlockFiberFinset_eq_restCard
    {n2 : ℕ} {β : Type*} [DecidableEq β]
    (head : Fin C.K → Tensor [n2]) (p : Tensor [n2]) (blk : Fin C.K → β) :
    (∑ a ∈ pairingActiveBlockFinset (C := C) (head := head) p blk,
      (pairingActiveBlockFiberFinset (C := C) (head := head) p blk a).card)
      =
    Fintype.card (pairingRestIndex (C := C) head p) := by
  symm
  exact Finset.card_eq_sum_card_fiberwise
    (f := fun j : pairingRestIndex (C := C) head p => blk j.1)
    (fun j hj => Finset.mem_image.mpr ⟨j, hj, rfl⟩)

theorem finrank_pairingTailRelationSubmodule_eq_sum_blockDuplicateCost_of_tail_factors
    {n2 n3 n4 : ℕ} {β : Type*} [DecidableEq β]
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (blk : Fin C.K → β)
    (blockVal : β → Tensor [n3, n4])
    (htail : ∀ i : Fin C.K, tail i = blockVal (blk i))
    (hBlockLI : LinearIndependent F2 blockVal) :
    Module.finrank F2
      ↥(pairingTailRelationSubmodule
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p)
      =
    (∑ a ∈ pairingActiveBlockFinset (C := C) (head := head) p blk,
      ((pairingActiveBlockFiberFinset (C := C) (head := head) p blk a).card - 1)) := by
  rw [finrank_pairingTailRelationSubmodule_eq_restCard_sub_activeBlocks_of_tail_factors
    (C := C) p head tail blk blockVal htail hBlockLI]
  rw [Finset.sum_tsub_distrib (g := fun _ => 1)
    _ (fun _ ha => card_pairingActiveBlockFiberFinset_pos_of_mem_active (C := C) head p blk ha)]
  rw [sum_card_pairingActiveBlockFiberFinset_eq_restCard]
  simp

theorem finrank_inter_sliceKer_eq_card_pairingKilled_add_sum_blockDuplicateCost_of_tensorConcat_pairing_of_linearIndependent
    {n2 n3 n4 : ℕ} {β : Type*} [DecidableEq β]
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (blk : Fin C.K → β)
    (blockVal : β → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (htail : ∀ i : Fin C.K, tail i = blockVal (blk i))
    (hCoreLI : LinearIndependent F2 (C.ysCore [n2, n3, n4]))
    (hBlockLI : LinearIndependent F2 blockVal) :
    Module.finrank F2
      ↥(C.toTailForcingCore.Tcore [n2, n3, n4]
        ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
      =
    (pairingKilledFinset (C := C) head p).card
      +
    (∑ a ∈ pairingActiveBlockFinset (C := C) (head := head) p blk,
      ((pairingActiveBlockFiberFinset (C := C) (head := head) p blk a).card - 1)) := by
  rw [finrank_inter_sliceKer_eq_card_pairingKilled_add_finrank_relations_of_tensorConcat_pairing_of_linearIndependent
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (p := p) (head := head) (tail := tail) hys hCoreLI]
  rw [finrank_pairingTailRelationSubmodule_eq_sum_blockDuplicateCost_of_tail_factors
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
    (p := p) (head := head) (tail := tail) (blk := blk) (blockVal := blockVal) htail hBlockLI]

theorem finrank_inter_sliceKer_eq_card_pairingKilled_add_duplicateCost_of_tensorConcat_pairing_of_linearIndependent
    {n2 n3 n4 : ℕ} {β : Type*} [DecidableEq β]
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (blk : Fin C.K → β)
    (blockVal : β → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (htail : ∀ i : Fin C.K, tail i = blockVal (blk i))
    (hCoreLI : LinearIndependent F2 (C.ysCore [n2, n3, n4]))
    (hBlockLI : LinearIndependent F2 blockVal) :
    Module.finrank F2
      ↥(C.toTailForcingCore.Tcore [n2, n3, n4]
        ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
      =
    (pairingKilledFinset (C := C) head p).card
      +
    (Fintype.card (pairingRestIndex (C := C) head p)
      - (pairingActiveBlockFinset (C := C) (head := head) p blk).card) := by
  rw [finrank_inter_sliceKer_eq_card_pairingKilled_add_finrank_relations_of_tensorConcat_pairing_of_linearIndependent
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (p := p) (head := head) (tail := tail) hys hCoreLI]
  rw [finrank_pairingTailRelationSubmodule_eq_restCard_sub_activeBlocks_of_tail_factors
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
    (p := p) (head := head) (tail := tail) (blk := blk) (blockVal := blockVal) htail hBlockLI]

noncomputable def d4PrefixGeneratorFinsetChoiceData_of_tensorConcat_pairing_blockTailLinearIndependent
    {β : Type*} [DecidableEq β]
    (GoodPrefix : D4GoodPrefixFamily)
    (hGood : D4GoodPrefixWitness (C := C.toTailForcingCore) ((1 : ℝ) / 2) GoodPrefix)
    (Mkilled Mdup : ℕ × ℕ × ℕ → ℕ)
    (head : ∀ {n2 : ℕ}, Fin C.K → Tensor [n2])
    (tail : ∀ {n3 n4 : ℕ}, Fin C.K → Tensor [n3, n4])
    (blk : Fin C.K → β)
    (blockVal : ∀ {n3 n4 : ℕ}, β → Tensor [n3, n4])
    (hys :
      ∀ {n2 n3 n4 : ℕ} (i : Fin C.K),
        C.ysCore [n2, n3, n4] i =
          tensorConcat [n2] [n3, n4]
            (head (n2 := n2) i)
            (tail (n3 := n3) (n4 := n4) i))
    (htail :
      ∀ {n3 n4 : ℕ} (i : Fin C.K),
        tail (n3 := n3) (n4 := n4) i = blockVal (n3 := n3) (n4 := n4) (blk i))
    (hKilled :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
        (pairingKilledFinset (C := C) (head := head (n2 := n2)) p.1).card
          ≤ Mkilled (n2, n3, n4))
    (hDup :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
        Fintype.card (pairingRestIndex (C := C) (head := head (n2 := n2)) p.1)
          -
        (pairingActiveBlockFinset
          (C := C)
          (head := head (n2 := n2))
          p.1
          blk).card
          ≤ Mdup (n2, n3, n4))
    (hBlockLI :
      ∀ {n3 n4 : ℕ},
        LinearIndependent F2 (blockVal (n3 := n3) (n4 := n4))) :
    D4PrefixGeneratorFinsetChoiceData C.toTailForcingCore :=
  d4PrefixGeneratorFinsetChoiceData_of_tensorConcat_pairing_card_nullity
    (C := C)
    (GoodPrefix := GoodPrefix)
    (hGood := hGood)
    (Mkilled := Mkilled)
    (Mnullity := Mdup)
    (head := head)
    (tail := tail)
    (hys := hys)
    (hKilled := hKilled)
    (hNullity := by
      intro n2 n3 n4 p
      rw [finrank_pairingTailRelationSubmodule_eq_restCard_sub_activeBlocks_of_tail_factors
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (p := p.1)
        (head := head (n2 := n2))
        (tail := tail (n3 := n3) (n4 := n4))
        (blk := blk)
        (blockVal := blockVal (n3 := n3) (n4 := n4))]
      · exact hDup p
      · intro i
        exact htail (n3 := n3) (n4 := n4) i
      · exact hBlockLI (n3 := n3) (n4 := n4))

end TailNear1CoverCore

end

end UniqueGames.ConstantRegime
