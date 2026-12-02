import UniqueGames.ConstantRegime.Pinning.CoverSeparated.BlockTails

/-!
# ConstantRegime: blockwise description of the surviving tail relation space

For separated generators with tails factoring through a block map `tail i = blockVal (blk i)`,
and linearly independent block values, the surviving tail relation submodule is exactly the
subspace of coefficient functions whose sum on each active block is zero.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4SeparatedBlockRel (dims : List ℕ) :
    AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorD4SeparatedBlockRel (dims : List ℕ) :
    Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

namespace TailNear1CoverCore

variable (C : TailNear1CoverCore 4)

abbrev pairingActiveBlockIndex
    {n2 : ℕ} {β : Type*} [DecidableEq β]
    (head : Fin C.K → Tensor [n2]) (p : Tensor [n2]) (blk : Fin C.K → β) :=
  {a : β // a ∈ pairingActiveBlockFinset (C := C) (head := head) p blk}

noncomputable def pairingBlockSumLinearMap
    {n2 : ℕ} {β : Type*} [DecidableEq β]
    (head : Fin C.K → Tensor [n2]) (p : Tensor [n2]) (blk : Fin C.K → β) :
    (pairingRestIndex (C := C) head p → F2) →ₗ[F2]
      (pairingActiveBlockIndex (C := C) (head := head) p blk → F2) where
  toFun c a := ∑ j : pairingRestIndex (C := C) head p, if blk j.1 = a.1 then c j else 0
  map_add' c d := by
    ext a
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _hj
    by_cases h : blk j.1 = a.1 <;> simp [h]
  map_smul' a c := by
    ext b
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _hj
    by_cases h : blk j.1 = b.1 <;> simp [h]

theorem slice_linearCombination_eq_block_linearCombination
    {n2 n3 n4 : ℕ} {β : Type*} [DecidableEq β]
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (blk : Fin C.K → β)
    (blockVal : β → Tensor [n3, n4])
    (htail : ∀ i : Fin C.K, tail i = blockVal (blk i)) :
    Fintype.linearCombination F2
        (fun j : pairingRestIndex (C := C) head p => tail j.1)
      =
    (Fintype.linearCombination F2
        (fun a : pairingActiveBlockIndex (C := C) (head := head) p blk => blockVal a.1)).comp
      (pairingBlockSumLinearMap (C := C) (head := head) p blk) := by
  apply LinearMap.ext
  intro c
  ext q
  simp only [LinearMap.comp_apply, Fintype.linearCombination_apply, pairingBlockSumLinearMap,
    Finset.sum_apply]
  symm
  calc
    ∑ a : pairingActiveBlockIndex (C := C) (head := head) p blk,
        (∑ j : pairingRestIndex (C := C) head p,
          if blk j.1 = a.1 then c j else 0) * (blockVal a.1) q
      =
    ∑ a : pairingActiveBlockIndex (C := C) (head := head) p blk,
        ∑ j : pairingRestIndex (C := C) head p,
          (if blk j.1 = a.1 then c j else 0) * (blockVal a.1) q := by
      refine Finset.sum_congr rfl ?_
      intro a _ha
      rw [Finset.sum_mul]
    _ =
    ∑ j : pairingRestIndex (C := C) head p,
        ∑ a : pairingActiveBlockIndex (C := C) (head := head) p blk,
          (if blk j.1 = a.1 then c j else 0) * (blockVal a.1) q := by
      rw [Finset.sum_comm]
    _ =
    ∑ j : pairingRestIndex (C := C) head p, c j * (blockVal (blk j.1)) q := by
      refine Finset.sum_congr rfl ?_
      intro j _hj
      have hmem :
          blk j.1 ∈ pairingActiveBlockFinset (C := C) (head := head) p blk := by
        exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
      let a0 : pairingActiveBlockIndex (C := C) (head := head) p blk := ⟨blk j.1, hmem⟩
      rw [Finset.sum_eq_single a0]
      · simp [a0]
      · intro a _ha hane
        have hne : blk j.1 ≠ a.1 := by
          intro hval
          apply hane
          exact Subtype.ext hval.symm
        simp [hne]
      · intro ha0
        exact False.elim (ha0 (Finset.mem_univ a0))
    _ =
    ∑ j : pairingRestIndex (C := C) head p, c j * (tail j.1) q := by
      refine Finset.sum_congr rfl ?_
      intro j _hj
      rw [htail j.1]

theorem mem_pairingTailRelationSubmodule_iff_blockSums_zero_of_tail_factors
    {n2 n3 n4 : ℕ} {β : Type*} [DecidableEq β]
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (blk : Fin C.K → β)
    (blockVal : β → Tensor [n3, n4])
    (htail : ∀ i : Fin C.K, tail i = blockVal (blk i))
    (hBlockLI : LinearIndependent F2 blockVal)
    (c : pairingRestIndex (C := C) head p → F2) :
    c ∈ pairingTailRelationSubmodule
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p
      ↔
    ∀ a : pairingActiveBlockIndex (C := C) (head := head) p blk,
      (∑ j : pairingRestIndex (C := C) head p,
        if blk j.1 = a.1 then c j else 0) = 0 := by
  let activeVal :
      pairingActiveBlockIndex (C := C) (head := head) p blk → Tensor [n3, n4] :=
    fun a => blockVal a.1
  have hActiveLI : LinearIndependent F2 activeVal := by
    change LinearIndependent F2
      (blockVal ∘
        fun a : pairingActiveBlockIndex (C := C) (head := head) p blk => (a : β))
    exact
      hBlockLI.comp
        (fun a : pairingActiveBlockIndex (C := C) (head := head) p blk => (a : β))
        Subtype.val_injective
  have hcomp :=
    slice_linearCombination_eq_block_linearCombination
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (p := p) (head := head) (tail := tail) (blk := blk) (blockVal := blockVal) htail
  constructor
  · intro hc
    rw [pairingTailRelationSubmodule, LinearMap.mem_ker] at hc
    have hcomp_apply :
        (Fintype.linearCombination F2
            (fun j : pairingRestIndex (C := C) head p => tail j.1)) c
          =
        (Fintype.linearCombination F2
            (fun a : pairingActiveBlockIndex (C := C) (head := head) p blk => blockVal a.1))
          ((pairingBlockSumLinearMap (C := C) (head := head) p blk) c) := by
      simpa [LinearMap.comp_apply] using congrArg (fun L => L c) hcomp
    have hzero :
        (Fintype.linearCombination F2 activeVal)
            ((pairingBlockSumLinearMap (C := C) (head := head) p blk) c) = 0 := by
      simpa [activeVal] using hcomp_apply.symm.trans hc
    have hcoeff :
        (pairingBlockSumLinearMap (C := C) (head := head) p blk) c = 0 := by
      exact hActiveLI.fintypeLinearCombination_injective (by simpa using hzero)
    intro a
    exact congrFun hcoeff a
  · intro hzero
    rw [pairingTailRelationSubmodule, LinearMap.mem_ker]
    have hcoeff :
        (pairingBlockSumLinearMap (C := C) (head := head) p blk) c = 0 := by
      ext a
      exact hzero a
    have hcomp_apply :
        (Fintype.linearCombination F2
            (fun j : pairingRestIndex (C := C) head p => tail j.1)) c
          =
        (Fintype.linearCombination F2
            (fun a : pairingActiveBlockIndex (C := C) (head := head) p blk => blockVal a.1))
          ((pairingBlockSumLinearMap (C := C) (head := head) p blk) c) := by
      simpa [LinearMap.comp_apply] using congrArg (fun L => L c) hcomp
    calc
      (Fintype.linearCombination F2
          (fun j : pairingRestIndex (C := C) head p => tail j.1)) c
        =
      (Fintype.linearCombination F2
          (fun a : pairingActiveBlockIndex (C := C) (head := head) p blk => blockVal a.1))
        ((pairingBlockSumLinearMap (C := C) (head := head) p blk) c) := hcomp_apply
      _ = 0 := by
        rw [hcoeff]
        simp

end TailNear1CoverCore

end

end UniqueGames.ConstantRegime
