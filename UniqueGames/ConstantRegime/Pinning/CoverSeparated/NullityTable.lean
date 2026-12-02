import UniqueGames.ConstantRegime.Pinning.CoverSeparated.PairingExactDimension

/-!
# ConstantRegime: the local `d = 4` problem as a finite nullity table

For a separated core with linearly independent generators, the local `d = 4` slice-kernel
dimension at a prefix `p` is exactly:

* the number of killed generators, plus
* the nullity of the surviving tail family.

So, on any fixed finite good-prefix set, the optimal uniform local dimension bound is the maximum
of that finite nullity cost table.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4SeparatedNullityTable (dims : List ℕ) :
    AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorD4SeparatedNullityTable (dims : List ℕ) :
    Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

local instance instFintypeTensorD4SeparatedNullityTable (dims : List ℕ) :
    Fintype (Tensor dims) :=
  UniqueGames.instFintypeTensor (dims := dims)

namespace TailNear1CoverCore

variable (C : TailNear1CoverCore 4)

abbrev goodPrefixIndex {n2 : ℕ} (Good : Set (Tensor [n2])) :=
  {p : Tensor [n2] // p ∈ Good}

local instance instFintypeGoodPrefixIndex {n2 : ℕ} (Good : Set (Tensor [n2])) :
    Fintype (goodPrefixIndex Good) := by
  classical
  infer_instance

noncomputable def goodPrefixNullityCost
    {n2 n3 n4 : ℕ}
    (Good : Set (Tensor [n2]))
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (p : goodPrefixIndex Good) : ℕ :=
  (pairingKilledFinset (C := C) head p.1).card
    +
  Module.finrank F2
    ↥(pairingTailRelationSubmodule
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p.1)

noncomputable def goodPrefixRestNullityCost
    {n2 n3 n4 : ℕ}
    (Good : Set (Tensor [n2]))
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (p : goodPrefixIndex Good) : ℕ :=
  C.K
    - Fintype.card (pairingRestIndex (C := C) head p.1)
    +
  Module.finrank F2
    ↥(pairingTailRelationSubmodule
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p.1)

theorem card_pairingKilled_add_card_pairingRestIndex_eq_K
    {n2 : ℕ}
    (head : Fin C.K → Tensor [n2])
    (p : Tensor [n2]) :
    (pairingKilledFinset (C := C) head p).card
      + Fintype.card (pairingRestIndex (C := C) head p) = C.K := by
  classical
  let S := pairingKilledFinset (C := C) head p
  have hsub : Fintype.card {i : Fin C.K // i ∈ S} = S.card := by
    exact Fintype.card_ofFinset S (fun _ => Iff.rfl)
  have hrest : Fintype.card (pairingRestIndex (C := C) head p) = C.K - S.card := by
    change Fintype.card {i : Fin C.K // i ∉ S} = C.K - S.card
    rw [Fintype.card_subtype_compl]
    rw [hsub]
    simp
  rw [hrest]
  have hle : S.card ≤ C.K := by
    simpa [S] using Finset.card_le_univ S
  exact Nat.add_sub_of_le hle

theorem goodPrefixNullityCost_eq_goodPrefixRestNullityCost
    {n2 n3 n4 : ℕ}
    (Good : Set (Tensor [n2]))
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (p : goodPrefixIndex Good) :
    goodPrefixNullityCost (C := C) (n2 := n2) (n3 := n3) (n4 := n4) Good head tail p
      =
    goodPrefixRestNullityCost (C := C) (n2 := n2) (n3 := n3) (n4 := n4) Good head tail p := by
  rw [goodPrefixNullityCost, goodPrefixRestNullityCost]
  have hcard :=
    card_pairingKilled_add_card_pairingRestIndex_eq_K
      (C := C) (head := head) (p := p.1)
  omega

theorem finrank_inter_sliceKer_eq_goodPrefixNullityCost_of_tensorConcat_pairing_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (Good : Set (Tensor [n2]))
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (hLI : LinearIndependent F2 (C.ysCore [n2, n3, n4]))
    (p : goodPrefixIndex Good) :
    Module.finrank F2
      ↥(C.toTailForcingCore.Tcore [n2, n3, n4]
        ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1)
      =
    goodPrefixNullityCost (C := C) (n2 := n2) (n3 := n3) (n4 := n4) Good head tail p := by
  simpa [goodPrefixNullityCost] using
    (finrank_inter_sliceKer_eq_card_pairingKilled_add_finrank_relations_of_tensorConcat_pairing_of_linearIndependent
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (p := p.1) (head := head) (tail := tail) hys hLI)

theorem finrank_inter_sliceKer_eq_goodPrefixRestNullityCost_of_tensorConcat_pairing_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (Good : Set (Tensor [n2]))
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (hLI : LinearIndependent F2 (C.ysCore [n2, n3, n4]))
    (p : goodPrefixIndex Good) :
    Module.finrank F2
      ↥(C.toTailForcingCore.Tcore [n2, n3, n4]
        ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1)
      =
    goodPrefixRestNullityCost (C := C) (n2 := n2) (n3 := n3) (n4 := n4) Good head tail p := by
  rw [finrank_inter_sliceKer_eq_goodPrefixNullityCost_of_tensorConcat_pairing_of_linearIndependent
    (C := C) (Good := Good) (head := head) (tail := tail) hys hLI p]
  rw [goodPrefixNullityCost_eq_goodPrefixRestNullityCost
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4) Good head tail p]

theorem sup_goodPrefixFinrank_eq_sup_goodPrefixNullityCost_of_tensorConcat_pairing_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (Good : Set (Tensor [n2]))
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (hLI : LinearIndependent F2 (C.ysCore [n2, n3, n4])) :
    (Finset.univ.sup fun p : goodPrefixIndex Good =>
      Module.finrank F2
        ↥(C.toTailForcingCore.Tcore [n2, n3, n4]
          ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1))
      =
    Finset.univ.sup
      (goodPrefixNullityCost (C := C) (n2 := n2) (n3 := n3) (n4 := n4) Good head tail) := by
  refine Finset.sup_congr rfl ?_
  intro p hp
  exact finrank_inter_sliceKer_eq_goodPrefixNullityCost_of_tensorConcat_pairing_of_linearIndependent
    (C := C) (Good := Good) (head := head) (tail := tail) hys hLI p

theorem sup_goodPrefixFinrank_eq_sup_goodPrefixRestNullityCost_of_tensorConcat_pairing_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (Good : Set (Tensor [n2]))
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (hLI : LinearIndependent F2 (C.ysCore [n2, n3, n4])) :
    (Finset.univ.sup fun p : goodPrefixIndex Good =>
      Module.finrank F2
        ↥(C.toTailForcingCore.Tcore [n2, n3, n4]
          ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1))
      =
    Finset.univ.sup
      (goodPrefixRestNullityCost (C := C) (n2 := n2) (n3 := n3) (n4 := n4) Good head tail) := by
  refine Finset.sup_congr rfl ?_
  intro p hp
  exact finrank_inter_sliceKer_eq_goodPrefixRestNullityCost_of_tensorConcat_pairing_of_linearIndependent
    (C := C) (Good := Good) (head := head) (tail := tail) hys hLI p

theorem forall_goodPrefix_finrank_le_iff_goodPrefixNullityCost_le_of_tensorConcat_pairing_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (Good : Set (Tensor [n2]))
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (hLI : LinearIndependent F2 (C.ysCore [n2, n3, n4]))
    (M : ℕ) :
    (∀ p : goodPrefixIndex Good,
      Module.finrank F2
        ↥(C.toTailForcingCore.Tcore [n2, n3, n4]
          ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1) ≤ M)
      ↔
    (∀ p : goodPrefixIndex Good,
      goodPrefixNullityCost (C := C) (n2 := n2) (n3 := n3) (n4 := n4) Good head tail p ≤ M) := by
  constructor <;> intro h p
  · exact (finrank_inter_sliceKer_eq_goodPrefixNullityCost_of_tensorConcat_pairing_of_linearIndependent
      (C := C) (Good := Good) (head := head) (tail := tail) hys hLI p) ▸ h p
  · exact (finrank_inter_sliceKer_eq_goodPrefixNullityCost_of_tensorConcat_pairing_of_linearIndependent
      (C := C) (Good := Good) (head := head) (tail := tail) hys hLI p).symm ▸ h p

theorem forall_goodPrefix_finrank_le_iff_sup_goodPrefixNullityCost_le_of_tensorConcat_pairing_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (Good : Set (Tensor [n2]))
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (hLI : LinearIndependent F2 (C.ysCore [n2, n3, n4]))
    (M : ℕ) :
    (∀ p : goodPrefixIndex Good,
      Module.finrank F2
        ↥(C.toTailForcingCore.Tcore [n2, n3, n4]
          ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1) ≤ M)
      ↔
    Finset.univ.sup
      (goodPrefixNullityCost (C := C) (n2 := n2) (n3 := n3) (n4 := n4) Good head tail) ≤ M := by
  rw [forall_goodPrefix_finrank_le_iff_goodPrefixNullityCost_le_of_tensorConcat_pairing_of_linearIndependent
    (C := C) (Good := Good) (head := head) (tail := tail) hys hLI M]
  constructor
  · intro h
    exact Finset.sup_le_iff.2 <| by
      intro p hp
      exact h p
  · intro h p
    have hp : p ∈ (Finset.univ : Finset (goodPrefixIndex Good)) := by simp
    exact (Finset.le_sup
      (f := goodPrefixNullityCost (C := C) (n2 := n2) (n3 := n3) (n4 := n4) Good head tail)
      hp).trans h

end TailNear1CoverCore

end

end UniqueGames.ConstantRegime
