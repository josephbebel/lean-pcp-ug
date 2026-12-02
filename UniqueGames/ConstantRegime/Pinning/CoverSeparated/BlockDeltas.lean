import ForMathlib.LinearAlgebra.FiberDifferences
import UniqueGames.ConstantRegime.Pinning.CoverSeparated.BlockRelationSpace

/-!
# ConstantRegime: explicit block-delta generators for the local `d = 4` relation space

Assume the surviving tails factor through block values `tail i = blockVal (blk i)`, and the block
values are linearly independent. After choosing one surviving representative in each active block,
each surviving relation is a sum of differences with the block representative.
Mapping these coefficient differences to generators gives a concrete spanning set for the slice kernel.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4SeparatedBlockDelta (dims : List ℕ) :
    AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorD4SeparatedBlockDelta (dims : List ℕ) :
    Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

namespace TailNear1CoverCore

variable (C : TailNear1CoverCore 4)

noncomputable def pairingActiveBlockOf
    {n2 : ℕ} {β : Type*} [DecidableEq β]
    (head : Fin C.K → Tensor [n2]) (p : Tensor [n2]) (blk : Fin C.K → β)
    (j : pairingRestIndex (C := C) head p) :
    pairingActiveBlockIndex (C := C) (head := head) p blk :=
  ⟨blk j.1, Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩⟩

theorem pairingActiveBlockOf_val
    {n2 : ℕ} {β : Type*} [DecidableEq β]
    (head : Fin C.K → Tensor [n2]) (p : Tensor [n2]) (blk : Fin C.K → β)
    (j : pairingRestIndex (C := C) head p) :
    (pairingActiveBlockOf (C := C) (head := head) p blk j).1 = blk j.1 := rfl

theorem pairingBlockRepresentative_injective
    {n2 : ℕ} {β : Type*} [DecidableEq β]
    (head : Fin C.K → Tensor [n2]) (p : Tensor [n2]) (blk : Fin C.K → β)
    (rep : pairingActiveBlockIndex (C := C) (head := head) p blk →
      pairingRestIndex (C := C) head p)
    (hrep : ∀ a, blk (rep a).1 = a.1) :
    Function.Injective rep := by
  intro a b hab
  apply Subtype.ext
  calc
    a.1 = blk (rep a).1 := by symm; exact hrep a
    _ = blk (rep b).1 := by rw [hab]
    _ = b.1 := hrep b

noncomputable def pairingBlockDeltaCoeff
    {n2 : ℕ} {β : Type*} [DecidableEq β]
    (head : Fin C.K → Tensor [n2]) (p : Tensor [n2]) (blk : Fin C.K → β)
    (rep : pairingActiveBlockIndex (C := C) (head := head) p blk →
      pairingRestIndex (C := C) head p)
    (j : pairingRestIndex (C := C) head p) :
    pairingRestIndex (C := C) head p → F2 :=
  Pi.single j 1 + Pi.single (rep (pairingActiveBlockOf (C := C) (head := head) p blk j)) 1

theorem pairingBlockDeltaCoeff_apply
    {n2 : ℕ} {β : Type*} [DecidableEq β]
    (head : Fin C.K → Tensor [n2]) (p : Tensor [n2]) (blk : Fin C.K → β)
    (rep : pairingActiveBlockIndex (C := C) (head := head) p blk →
      pairingRestIndex (C := C) head p)
    (j k : pairingRestIndex (C := C) head p) :
    pairingBlockDeltaCoeff (C := C) (head := head) p blk rep j k =
      (if k = j then 1 else 0)
        + (if k = rep (pairingActiveBlockOf (C := C) (head := head) p blk j) then 1 else 0) := by
  simp [pairingBlockDeltaCoeff, Pi.single_apply]

theorem blockDeltaCoeff_linearCombination_eq_self_of_blockSums_zero
    {n2 : ℕ} {β : Type*} [DecidableEq β]
    (head : Fin C.K → Tensor [n2]) (p : Tensor [n2]) (blk : Fin C.K → β)
    (rep : pairingActiveBlockIndex (C := C) (head := head) p blk →
      pairingRestIndex (C := C) head p)
    (hrep : ∀ a, blk (rep a).1 = a.1)
    (c : pairingRestIndex (C := C) head p → F2)
    (hzero :
      ∀ a : pairingActiveBlockIndex (C := C) (head := head) p blk,
        ∑ j : pairingRestIndex (C := C) head p,
          (if blk j.1 = a.1 then c j else (0 : F2)) = 0) :
    Fintype.linearCombination F2
      (pairingBlockDeltaCoeff (C := C) (head := head) p blk rep) c
      = c := by
  classical
  let f := pairingActiveBlockOf (C := C) (head := head) p blk
  have hs : ∀ a, f (rep a) = a := fun a => Subtype.ext (hrep a)
  have hz : ∀ a, (∑ j, if f j = a then c j else 0) = 0 := by
    intro a
    simpa only [f, Subtype.ext_iff, pairingActiveBlockOf_val] using hzero a
  have hcoeff : (fun j => Pi.single j 1 - Pi.single (rep (f j)) 1) =
      pairingBlockDeltaCoeff (C := C) (head := head) p blk rep := by
    funext j k
    simp only [pairingBlockDeltaCoeff, Pi.sub_apply, Pi.add_apply, CharTwo.sub_eq_add]
    rfl
  rw [← hcoeff]
  exact ForMathlib.linearCombination_single_sub_single_of_fiberSums_eq_zero f rep hs c hz

theorem pairingTailRelationSubmodule_le_span_blockDeltaCoeff_of_representatives
    {n2 n3 n4 : ℕ} {β : Type*} [DecidableEq β]
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (blk : Fin C.K → β)
    (blockVal : β → Tensor [n3, n4])
    (rep : pairingActiveBlockIndex (C := C) (head := head) p blk →
      pairingRestIndex (C := C) head p)
    (hrep : ∀ a, blk (rep a).1 = a.1)
    (htail : ∀ i : Fin C.K, tail i = blockVal (blk i))
    (hBlockLI : LinearIndependent F2 blockVal) :
    pairingTailRelationSubmodule
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p
      ≤
    Submodule.span F2
      (Set.range (pairingBlockDeltaCoeff (C := C) (head := head) p blk rep)) := by
  intro c hc
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨c, ?_⟩
  change
    Fintype.linearCombination F2
      (pairingBlockDeltaCoeff (C := C) (head := head) p blk rep) c
      = c
  exact blockDeltaCoeff_linearCombination_eq_self_of_blockSums_zero
    (C := C) (head := head) (p := p) (blk := blk) rep hrep c <|
      (mem_pairingTailRelationSubmodule_iff_blockSums_zero_of_tail_factors
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (p := p) (head := head) (tail := tail) (blk := blk)
        (blockVal := blockVal) htail hBlockLI c).1 hc

noncomputable def pairingBlockDeltaTensor
    {n2 n3 n4 : ℕ} {β : Type*} [DecidableEq β]
    (head : Fin C.K → Tensor [n2]) (p : Tensor [n2]) (blk : Fin C.K → β)
    (rep : pairingActiveBlockIndex (C := C) (head := head) p blk →
      pairingRestIndex (C := C) head p)
    (j : pairingRestIndex (C := C) head p) :
    Tensor [n2, n3, n4] :=
  C.ysCore [n2, n3, n4] j.1
    + C.ysCore [n2, n3, n4] (rep (pairingActiveBlockOf (C := C) (head := head) p blk j)).1

theorem restGeneratorLinearCombination_blockDeltaCoeff_eq_blockDeltaTensor
    {n2 n3 n4 : ℕ} {β : Type*} [DecidableEq β]
    (head : Fin C.K → Tensor [n2]) (p : Tensor [n2]) (blk : Fin C.K → β)
    (rep : pairingActiveBlockIndex (C := C) (head := head) p blk →
      pairingRestIndex (C := C) head p)
    (j : pairingRestIndex (C := C) head p) :
    (@GeneratorSplit.restGeneratorLinearCombination
        (Tensor [n2, n3, n4])
        (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
        (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
        (ys := C.ysCore [n2, n3, n4])
        (S := pairingKilledFinset (C := C) head p))
      (pairingBlockDeltaCoeff (C := C) (head := head) p blk rep j)
      =
    pairingBlockDeltaTensor (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (head := head) p blk rep j := by
  classical
  rw [pairingBlockDeltaCoeff, map_add]
  simp [GeneratorSplit.restGeneratorLinearCombination, pairingBlockDeltaTensor,
    Fintype.linearCombination_apply, Pi.single_apply, ite_smul]

/-- Each block difference is the lift of a relation among the surviving tails. -/
theorem pairingBlockDeltaTensor_mem_pairingLiftedRelationSubmodule_of_tail_factors
    {n2 n3 n4 : ℕ} {β : Type*} [DecidableEq β]
    (p : Tensor [n2]) (head : Fin C.K → Tensor [n2]) (tail : Fin C.K → Tensor [n3, n4])
    (blk : Fin C.K → β) (blockVal : β → Tensor [n3, n4])
    (rep : pairingActiveBlockIndex (C := C) (head := head) p blk →
      pairingRestIndex (C := C) head p)
    (hrep : ∀ a, blk (rep a).1 = a.1)
    (htail : ∀ i : Fin C.K, tail i = blockVal (blk i))
    (hBlockLI : LinearIndependent F2 blockVal)
    (j : pairingRestIndex (C := C) head p) :
    pairingBlockDeltaTensor (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head p blk rep j ∈
      pairingLiftedRelationSubmodule (C := C) head tail p := by
  classical
  let a := pairingActiveBlockOf (C := C) (head := head) p blk j
  let v := pairingBlockDeltaCoeff (C := C) (head := head) p blk rep j
  refine ⟨v, ?_, restGeneratorLinearCombination_blockDeltaCoeff_eq_blockDeltaTensor
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head p blk rep j⟩
  apply (mem_pairingTailRelationSubmodule_iff_blockSums_zero_of_tail_factors
    (C := C) (p := p) (head := head) (tail := tail) (blk := blk)
    (blockVal := blockVal) htail hBlockLI v).mpr
  intro b
  have hf : blk j.1 = blk (rep a).1 := (hrep a).symm
  have hv : v = Pi.single j 1 - Pi.single (rep a) 1 := by
    funext k
    exact (CharTwo.sub_eq_add _ _).symm
  rw [hv]
  simpa only [Pi.sub_apply] using
    ForMathlib.fiberSum_single_sub_single_eq_zero (R := F2)
      (fun k : pairingRestIndex (C := C) head p => blk k.1) hf b.1

theorem pairingLiftedRelationSubmodule_le_span_blockDeltaTensor_of_representatives
    {n2 n3 n4 : ℕ} {β : Type*} [DecidableEq β]
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (blk : Fin C.K → β)
    (blockVal : β → Tensor [n3, n4])
    (rep : pairingActiveBlockIndex (C := C) (head := head) p blk →
      pairingRestIndex (C := C) head p)
    (hrep : ∀ a, blk (rep a).1 = a.1)
    (htail : ∀ i : Fin C.K, tail i = blockVal (blk i))
    (hBlockLI : LinearIndependent F2 blockVal) :
    pairingLiftedRelationSubmodule
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p
      ≤
    Submodule.span F2
      (Set.range (pairingBlockDeltaTensor (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (head := head) p blk rep)) := by
  let L := @GeneratorSplit.restGeneratorLinearCombination
    (Tensor [n2, n3, n4])
    (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
    (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
    (ys := C.ysCore [n2, n3, n4])
    (S := pairingKilledFinset (C := C) head p)
  change (pairingTailRelationSubmodule (C := C) head tail p).map L ≤ _
  refine (Submodule.map_mono
    (pairingTailRelationSubmodule_le_span_blockDeltaCoeff_of_representatives
      C p head tail blk blockVal rep hrep htail hBlockLI)).trans ?_
  rw [Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  exact ⟨j, (restGeneratorLinearCombination_blockDeltaCoeff_eq_blockDeltaTensor
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head p blk rep j).symm⟩

noncomputable def pairingKilledAndBlockDeltaSet
    {n2 n3 n4 : ℕ} {β : Type*} [DecidableEq β]
    (head : Fin C.K → Tensor [n2])
    (p : Tensor [n2])
    (blk : Fin C.K → β)
    (rep : pairingActiveBlockIndex (C := C) (head := head) p blk →
      pairingRestIndex (C := C) head p) : Finset (Tensor [n2, n3, n4]) :=
  pairingKilledGeneratorSet (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head p
    ∪
  Finset.univ.image
    (pairingBlockDeltaTensor (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (head := head) p blk rep)

theorem inter_sliceKer_le_span_pairingKilledAndBlockDeltaSet_of_tensorConcat_pairing
    {n2 n3 n4 : ℕ} {β : Type*} [DecidableEq β]
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (blk : Fin C.K → β)
    (blockVal : β → Tensor [n3, n4])
    (rep : pairingActiveBlockIndex (C := C) (head := head) p blk →
      pairingRestIndex (C := C) head p)
    (hrep : ∀ a, blk (rep a).1 = a.1)
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (htail : ∀ i : Fin C.K, tail i = blockVal (blk i))
    (hBlockLI : LinearIndependent F2 blockVal) :
    (C.toTailForcingCore.Tcore [n2, n3, n4]
      ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
      ≤
    Submodule.span F2
      ((pairingKilledAndBlockDeltaSet
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (head := head) (p := p) (blk := blk) rep : Finset _) : Set _) := by
  rw [inter_sliceKer_eq_coreKilledSpan_sup_pairingLiftedRelationSubmodule_of_tensorConcat_pairing
    (C := C) (p := p) (head := head) (tail := tail) hys]
  refine sup_le ?_ ?_
  · refine Submodule.span_mono ?_
    rintro _ ⟨j, hj, rfl⟩
    exact Finset.mem_union.2 (Or.inl (Finset.mem_image.2 ⟨j, hj, rfl⟩))
  · refine (pairingLiftedRelationSubmodule_le_span_blockDeltaTensor_of_representatives
      C p head tail blk blockVal rep hrep htail hBlockLI).trans (Submodule.span_mono ?_)
    rintro _ ⟨j, rfl⟩
    exact Finset.mem_union.2 (Or.inr (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩))

end TailNear1CoverCore

end

end UniqueGames.ConstantRegime
