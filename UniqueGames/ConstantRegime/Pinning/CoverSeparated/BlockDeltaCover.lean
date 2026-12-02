import UniqueGames.ConstantRegime.Pinning.CoverKilledSet.Cover
import UniqueGames.ConstantRegime.Pinning.CoverSeparated.BlockDeltas

/-!
# ConstantRegime: pruned block-delta witness sets for separated `d = 4` cores

When the surviving tails factor through repeated-tail blocks, the local slice-kernel intersection
is spanned by:

* the killed generators, and
* one tensor delta for each non-representative surviving index.

This removes the trivial zero deltas coming from block representatives and yields the exact local
"one witness per extra surviving copy" endpoint.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4SeparatedBlockDeltaCover (dims : List ℕ) :
    AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorD4SeparatedBlockDeltaCover (dims : List ℕ) :
    Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

local instance instDecidableEqTensorD4SeparatedBlockDeltaCover (dims : List ℕ) :
    DecidableEq (Tensor dims) :=
  UniqueGames.instDecidableEqTensor (dims := dims)

namespace TailNear1CoverCore

variable (C : TailNear1CoverCore 4)

noncomputable def pairingNonRepresentativeRestFinset
    {n2 : ℕ} {β : Type*} [DecidableEq β]
    (head : Fin C.K → Tensor [n2]) (p : Tensor [n2]) (blk : Fin C.K → β)
    (rep : pairingActiveBlockIndex (C := C) (head := head) p blk →
      pairingRestIndex (C := C) head p) :
    Finset (pairingRestIndex (C := C) head p) :=
  Finset.univ.filter
    (fun j => j ≠ rep (pairingActiveBlockOf (C := C) (head := head) p blk j))

theorem mem_pairingNonRepresentativeRestFinset
    {n2 : ℕ} {β : Type*} [DecidableEq β]
    (head : Fin C.K → Tensor [n2]) (p : Tensor [n2]) (blk : Fin C.K → β)
    (rep : pairingActiveBlockIndex (C := C) (head := head) p blk →
      pairingRestIndex (C := C) head p)
    (j : pairingRestIndex (C := C) head p) :
    j ∈ pairingNonRepresentativeRestFinset (C := C) (head := head) p blk rep ↔
      j ≠ rep (pairingActiveBlockOf (C := C) (head := head) p blk j) := by
  simp [pairingNonRepresentativeRestFinset]

theorem mem_image_pairingBlockRepresentative_iff
    {n2 : ℕ} {β : Type*} [DecidableEq β]
    (head : Fin C.K → Tensor [n2]) (p : Tensor [n2]) (blk : Fin C.K → β)
    (rep : pairingActiveBlockIndex (C := C) (head := head) p blk →
      pairingRestIndex (C := C) head p)
    (hrep : ∀ a, blk (rep a).1 = a.1)
    (j : pairingRestIndex (C := C) head p) :
    j ∈ Finset.univ.image rep ↔
      j = rep (pairingActiveBlockOf (C := C) (head := head) p blk j) := by
  constructor
  · intro hj
    rcases Finset.mem_image.1 hj with ⟨a, -, rfl⟩
    have hactive :
        pairingActiveBlockOf (C := C) (head := head) p blk (rep a) = a := by
      apply Subtype.ext
      simp [pairingActiveBlockOf_val, hrep]
    simp [hactive]
  · intro hj
    exact Finset.mem_image.2 ⟨pairingActiveBlockOf (C := C) (head := head) p blk j,
      Finset.mem_univ _, hj.symm⟩

theorem pairingNonRepresentativeRestFinset_eq_sdiff_image_representatives
    {n2 : ℕ} {β : Type*} [DecidableEq β]
    (head : Fin C.K → Tensor [n2]) (p : Tensor [n2]) (blk : Fin C.K → β)
    (rep : pairingActiveBlockIndex (C := C) (head := head) p blk →
      pairingRestIndex (C := C) head p)
    (hrep : ∀ a, blk (rep a).1 = a.1) :
    pairingNonRepresentativeRestFinset (C := C) (head := head) p blk rep =
      Finset.univ \ Finset.univ.image rep := by
  ext j
  rw [mem_pairingNonRepresentativeRestFinset]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
  rw [mem_image_pairingBlockRepresentative_iff
    (C := C) (head := head) (p := p) (blk := blk) (rep := rep) hrep j]

theorem card_pairingNonRepresentativeRestFinset_eq_restCard_sub_activeBlocks
    {n2 : ℕ} {β : Type*} [DecidableEq β]
    (head : Fin C.K → Tensor [n2]) (p : Tensor [n2]) (blk : Fin C.K → β)
    (rep : pairingActiveBlockIndex (C := C) (head := head) p blk →
      pairingRestIndex (C := C) head p)
    (hrep : ∀ a, blk (rep a).1 = a.1) :
    (pairingNonRepresentativeRestFinset (C := C) (head := head) p blk rep).card =
      Fintype.card (pairingRestIndex (C := C) head p)
        - (pairingActiveBlockFinset (C := C) (head := head) p blk).card := by
  rw [pairingNonRepresentativeRestFinset_eq_sdiff_image_representatives
    (C := C) (head := head) (p := p) (blk := blk) (rep := rep) hrep]
  rw [Finset.card_sdiff_of_subset]
  · have hcard_image :
        (Finset.image rep Finset.univ).card =
          Fintype.card (pairingActiveBlockIndex (C := C) (head := head) p blk) := by
      rw [Finset.card_image_of_injective
        (s := (Finset.univ :
          Finset (pairingActiveBlockIndex (C := C) (head := head) p blk)))
        (f := rep)
        (pairingBlockRepresentative_injective
          (C := C) (head := head) (p := p) (blk := blk) rep hrep)]
      simp
    have hcard_active :
        Fintype.card (pairingActiveBlockIndex (C := C) (head := head) p blk) =
          (pairingActiveBlockFinset (C := C) (head := head) p blk).card := by
      simp [pairingActiveBlockIndex]
    rw [hcard_image, hcard_active]
    simp
  · intro j hj
    simp

theorem pairingBlockDeltaTensor_eq_zero_of_eq_representative
    {n2 n3 n4 : ℕ} {β : Type*} [DecidableEq β]
    (head : Fin C.K → Tensor [n2]) (p : Tensor [n2]) (blk : Fin C.K → β)
    (rep : pairingActiveBlockIndex (C := C) (head := head) p blk →
      pairingRestIndex (C := C) head p)
    (j : pairingRestIndex (C := C) head p)
    (hj : j = rep (pairingActiveBlockOf (C := C) (head := head) p blk j)) :
    pairingBlockDeltaTensor (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (head := head) p blk rep j = 0 := by
  let r : pairingRestIndex (C := C) head p :=
    rep (pairingActiveBlockOf (C := C) (head := head) p blk j)
  have hfirst :
      C.ysCore [n2, n3, n4] j.1 = C.ysCore [n2, n3, n4] r.1 := by
    exact congrArg (fun t : pairingRestIndex (C := C) head p => C.ysCore [n2, n3, n4] t.1) hj
  calc
    pairingBlockDeltaTensor (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (head := head) p blk rep
        j
      =
        C.ysCore [n2, n3, n4] j.1
          +
        C.ysCore [n2, n3, n4] r.1 := by
          simp [pairingBlockDeltaTensor, r]
    _ = C.ysCore [n2, n3, n4] r.1 + C.ysCore [n2, n3, n4] r.1 := by
          rw [hfirst]
    _ = 0 := by
          ext idx
          exact CharTwo.add_self_eq_zero (C.ysCore [n2, n3, n4] r.1 idx)

noncomputable def pairingNonRepresentativeBlockDeltaSet
    {n2 n3 n4 : ℕ} {β : Type*} [DecidableEq β]
    (head : Fin C.K → Tensor [n2]) (p : Tensor [n2]) (blk : Fin C.K → β)
    (rep : pairingActiveBlockIndex (C := C) (head := head) p blk →
      pairingRestIndex (C := C) head p) :
    Finset (Tensor [n2, n3, n4]) :=
  (pairingNonRepresentativeRestFinset (C := C) (head := head) p blk rep).image
    (pairingBlockDeltaTensor (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (head := head) p blk rep)

theorem span_range_pairingBlockDeltaTensor_le_span_nonRepresentativeBlockDeltaSet
    {n2 n3 n4 : ℕ} {β : Type*} [DecidableEq β]
    (head : Fin C.K → Tensor [n2]) (p : Tensor [n2]) (blk : Fin C.K → β)
    (rep : pairingActiveBlockIndex (C := C) (head := head) p blk →
      pairingRestIndex (C := C) head p) :
    Submodule.span F2
      (Set.range (pairingBlockDeltaTensor (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (head := head) p blk rep))
      ≤
    Submodule.span F2
      ((pairingNonRepresentativeBlockDeltaSet
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (head := head) (p := p) (blk := blk) rep : Finset _) : Set _) := by
  refine Submodule.span_le.2 ?_
  intro x hx
  rcases hx with ⟨j, rfl⟩
  by_cases hj : j = rep (pairingActiveBlockOf (C := C) (head := head) p blk j)
  · have hz :=
      pairingBlockDeltaTensor_eq_zero_of_eq_representative
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (head := head) (p := p) (blk := blk) (rep := rep) j hj
    simp [hz]
  · apply Submodule.subset_span
    apply Finset.mem_coe.2
    exact Finset.mem_image.2 ⟨j, by
      simp [pairingNonRepresentativeRestFinset, hj], rfl⟩

theorem card_pairingNonRepresentativeBlockDeltaSet_le_restCard_sub_activeBlocks
    {n2 n3 n4 : ℕ} {β : Type*} [DecidableEq β]
    (head : Fin C.K → Tensor [n2]) (p : Tensor [n2]) (blk : Fin C.K → β)
    (rep : pairingActiveBlockIndex (C := C) (head := head) p blk →
      pairingRestIndex (C := C) head p)
    (hrep : ∀ a, blk (rep a).1 = a.1) :
    (pairingNonRepresentativeBlockDeltaSet
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (head := head) (p := p) (blk := blk) rep).card
      ≤
    Fintype.card (pairingRestIndex (C := C) head p)
      - (pairingActiveBlockFinset (C := C) (head := head) p blk).card := by
  exact
    (Finset.card_image_le).trans <|
      by
        rw [card_pairingNonRepresentativeRestFinset_eq_restCard_sub_activeBlocks
          (C := C) (head := head) (p := p) (blk := blk) (rep := rep) hrep]

noncomputable def pairingKilledAndPrunedBlockDeltaSet
    {n2 n3 n4 : ℕ} {β : Type*} [DecidableEq β]
    (head : Fin C.K → Tensor [n2])
    (p : Tensor [n2])
    (blk : Fin C.K → β)
    (rep : pairingActiveBlockIndex (C := C) (head := head) p blk →
      pairingRestIndex (C := C) head p) : Finset (Tensor [n2, n3, n4]) :=
  pairingKilledGeneratorSet (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head p
    ∪
  pairingNonRepresentativeBlockDeltaSet
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (head := head) (p := p) (blk := blk) rep

theorem inter_sliceKer_le_span_pairingKilledAndPrunedBlockDeltaSet_of_tensorConcat_pairing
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
      ((pairingKilledAndPrunedBlockDeltaSet
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (head := head) (p := p) (blk := blk) rep : Finset _) : Set _) := by
  refine
    (inter_sliceKer_le_span_pairingKilledAndBlockDeltaSet_of_tensorConcat_pairing
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (p := p) (head := head) (tail := tail) (blk := blk) (blockVal := blockVal)
      (rep := rep) hrep hys htail hBlockLI).trans ?_
  refine Submodule.span_le.2 ?_
  intro x hx
  rcases Finset.mem_union.1 hx with hx | hx
  · apply Submodule.subset_span
    exact Finset.mem_union.2 <| Or.inl hx
  · rcases Finset.mem_image.1 hx with ⟨j, -, rfl⟩
    by_cases hj : j = rep (pairingActiveBlockOf (C := C) (head := head) p blk j)
    · have hz :=
        pairingBlockDeltaTensor_eq_zero_of_eq_representative
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
          (head := head) (p := p) (blk := blk) (rep := rep) j hj
      simp [hz]
    · apply Submodule.subset_span
      exact Finset.mem_union.2 <| Or.inr <| Finset.mem_image.2 ⟨j, by
        simp [pairingNonRepresentativeRestFinset, hj], rfl⟩

/-- The killed and nonrepresentative generators span the entire slice
kernel intersection. -/
theorem inter_sliceKer_eq_span_pairingKilledAndPrunedBlockDeltaSet_of_tensorConcat_pairing
    {n2 n3 n4 : ℕ} {β : Type*} [DecidableEq β]
    (p : Tensor [n2]) (head : Fin C.K → Tensor [n2]) (tail : Fin C.K → Tensor [n3, n4])
    (blk : Fin C.K → β) (blockVal : β → Tensor [n3, n4])
    (rep : pairingActiveBlockIndex (C := C) (head := head) p blk →
      pairingRestIndex (C := C) head p)
    (hrep : ∀ a, blk (rep a).1 = a.1)
    (hys : ∀ i : Fin C.K,
      C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (htail : ∀ i : Fin C.K, tail i = blockVal (blk i))
    (hBlockLI : LinearIndependent F2 blockVal) :
    (C.toTailForcingCore.Tcore [n2, n3, n4]
      ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p) =
      Submodule.span F2
        (pairingKilledAndPrunedBlockDeltaSet (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
          (head := head) (p := p) (blk := blk) rep : Set _) := by
  refine le_antisymm
    (inter_sliceKer_le_span_pairingKilledAndPrunedBlockDeltaSet_of_tensorConcat_pairing
      C p head tail blk blockVal rep hrep hys htail hBlockLI) ?_
  rw [inter_sliceKer_eq_coreKilledSpan_sup_pairingLiftedRelationSubmodule_of_tensorConcat_pairing
    (C := C) (p := p) (head := head) (tail := tail) hys]
  refine Submodule.span_le.2 fun z hz => ?_
  rcases Finset.mem_union.1 hz with hz | hz
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
    exact Submodule.mem_sup.2
      ⟨_, Submodule.subset_span ⟨j, hj, rfl⟩, 0, zero_mem _, add_zero _⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hz
    exact Submodule.mem_sup.2 ⟨0, zero_mem _, _,
      pairingBlockDeltaTensor_mem_pairingLiftedRelationSubmodule_of_tail_factors
        C p head tail blk blockVal rep hrep htail hBlockLI j, zero_add _⟩

theorem card_pairingKilledAndPrunedBlockDeltaSet_le_card_pairingKilled_add_duplicateCost
    {n2 n3 n4 : ℕ} {β : Type*} [DecidableEq β]
    (head : Fin C.K → Tensor [n2])
    (p : Tensor [n2])
    (blk : Fin C.K → β)
    (rep : pairingActiveBlockIndex (C := C) (head := head) p blk →
      pairingRestIndex (C := C) head p)
    (hrep : ∀ a, blk (rep a).1 = a.1) :
    (pairingKilledAndPrunedBlockDeltaSet
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (head := head) (p := p) (blk := blk) rep).card
      ≤
    (pairingKilledFinset (C := C) head p).card
      +
    (Fintype.card (pairingRestIndex (C := C) head p)
      - (pairingActiveBlockFinset (C := C) (head := head) p blk).card) := by
  calc
    (pairingKilledAndPrunedBlockDeltaSet
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (head := head) (p := p) (blk := blk) rep).card
      ≤
    (pairingKilledGeneratorSet (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head p).card
      +
    (pairingNonRepresentativeBlockDeltaSet
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (head := head) (p := p) (blk := blk) rep).card := by
      exact Finset.card_union_le _ _
    _ ≤
    (pairingKilledFinset (C := C) head p).card
      +
    (Fintype.card (pairingRestIndex (C := C) head p)
      - (pairingActiveBlockFinset (C := C) (head := head) p blk).card) := by
      gcongr
      · exact Finset.card_image_le
      · exact card_pairingNonRepresentativeBlockDeltaSet_le_restCard_sub_activeBlocks
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
          (head := head) (p := p) (blk := blk) (rep := rep) hrep

noncomputable def d4PrefixGeneratorFinsetChoiceData_of_tensorConcat_pairing_blockDelta
    {β : Type*} [DecidableEq β]
    (GoodPrefix : D4GoodPrefixFamily)
    (hGood : D4GoodPrefixWitness (C := C.toTailForcingCore) ((1 : ℝ) / 2) GoodPrefix)
    (Mkilled Mdup : ℕ × ℕ × ℕ → ℕ)
    (head : ∀ {n2 : ℕ}, Fin C.K → Tensor [n2])
    (tail : ∀ {n3 n4 : ℕ}, Fin C.K → Tensor [n3, n4])
    (blk : Fin C.K → β)
    (blockVal : ∀ {n3 n4 : ℕ}, β → Tensor [n3, n4])
    (rep :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
        pairingActiveBlockIndex (C := C) (head := head (n2 := n2)) p.1 blk →
          pairingRestIndex (C := C) (head := head (n2 := n2)) p.1)
    (hrep :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)})
        (a : pairingActiveBlockIndex (C := C) (head := head (n2 := n2)) p.1 blk),
        blk ((rep p a).1) = a.1)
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
    D4PrefixGeneratorFinsetChoiceData C.toTailForcingCore := by
  classical
  refine
    { GoodPrefix := GoodPrefix
      hGood := hGood
      M := fun dims => Mkilled dims + Mdup dims
      chooseSet := ?_
      hCard := ?_
      hChoose := ?_ }
  · intro n2 n3 n4 p
    exact pairingKilledAndPrunedBlockDeltaSet
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (head := head (n2 := n2)) (p := p.1) (blk := blk) (rep := rep p)
  · intro n2 n3 n4 p
    calc
      (pairingKilledAndPrunedBlockDeltaSet
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (head := head (n2 := n2)) (p := p.1) (blk := blk) (rep := rep p)).card
        ≤
      (pairingKilledFinset (C := C) (head := head (n2 := n2)) p.1).card
        +
      (Fintype.card (pairingRestIndex (C := C) (head := head (n2 := n2)) p.1)
        - (pairingActiveBlockFinset
            (C := C) (head := head (n2 := n2)) p.1 blk).card) := by
          exact
            card_pairingKilledAndPrunedBlockDeltaSet_le_card_pairingKilled_add_duplicateCost
              (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
              (head := head (n2 := n2)) (p := p.1) (blk := blk) (rep := rep p) (hrep p)
      _ ≤ Mkilled (n2, n3, n4) + Mdup (n2, n3, n4) := by
          exact Nat.add_le_add (hKilled p) (hDup p)
  · intro n2 n3 n4 p
    exact inter_sliceKer_le_span_pairingKilledAndPrunedBlockDeltaSet_of_tensorConcat_pairing
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (p := p.1)
      (head := head (n2 := n2))
      (tail := tail (n3 := n3) (n4 := n4))
      (blk := blk)
      (blockVal := blockVal (n3 := n3) (n4 := n4))
      (rep := rep p)
      (hrep := hrep p)
      (hys := hys)
      (htail := htail)
      (hBlockLI := hBlockLI)

end TailNear1CoverCore

end

end UniqueGames.ConstantRegime
