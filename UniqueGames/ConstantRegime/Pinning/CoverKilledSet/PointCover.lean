import UniqueGames.ConstantRegime.Pinning.CoverKilledSet.Cover
import Mathlib.Data.Set.Finite.Basic

/-!
# ConstantRegime: finite point covers from bounded killed-set spans

This file turns the bounded local span-cover endpoint into an actual bounded finite point cover:
for each good prefix, the slice-kernel intersection is contained in an explicitly bounded finite
set of ambient tensors, obtained by enumerating the corresponding span.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4KilledPoint (dims : List ℕ) : AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorD4KilledPoint (dims : List ℕ) : Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

local instance instFintypeTensorD4KilledPoint (dims : List ℕ) : Fintype (Tensor dims) :=
  UniqueGames.instFintypeTensor (dims := dims)

local instance instDecidableEqTensorD4KilledPoint (dims : List ℕ) : DecidableEq (Tensor dims) :=
  UniqueGames.instDecidableEqTensor (dims := dims)

namespace TailNear1CoverCore

/-- A dimension-dependent local `d = 4` point-cover endpoint: for each good prefix, choose a
bounded finite set of tensors containing the entire slice-kernel intersection. -/
structure D4PrefixPointChoiceData (C : TailForcingCore 4) where
  GoodPrefix : D4GoodPrefixFamily
  hGood : D4GoodPrefixWitness (C := C) ((1 : ℝ) / 2) GoodPrefix
  L : ℕ × ℕ × ℕ → ℕ
  choosePoints :
    ∀ {n2 n3 n4 : ℕ},
      {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)} → Finset (Tensor [n2, n3, n4])
  hCard :
    ∀ {n2 n3 n4 : ℕ}
      (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
      (choosePoints p).card ≤ L (n2, n3, n4)
  hChoose :
    ∀ {n2 n3 n4 : ℕ}
      (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
      ((d4SliceIntersection (C := C) (n2 := n2) (n3 := n3) (n4 := n4) p.1 : Set _) ⊆
        (choosePoints p : Set (Tensor [n2, n3, n4])))

/-- A bounded local generator-span choice yields a bounded local point cover by enumerating the
entire span. The bound is `2 ^ M`, which is sharp enough for the current list-decoding endpoint. -/
noncomputable def d4PrefixPointChoiceData_of_prefixGeneratorFinsetChoiceData
    (C : TailForcingCore 4)
    (S : D4PrefixGeneratorFinsetChoiceData C) :
    D4PrefixPointChoiceData C := by
  classical
  refine
    { GoodPrefix := S.GoodPrefix
      hGood := S.hGood
      L := fun dims => 2 ^ S.M dims
      choosePoints := ?_
      hCard := ?_
      hChoose := ?_ }
  · intro n2 n3 n4 p
    exact (((Submodule.span F2 ((S.chooseSet p : Finset (Tensor [n2, n3, n4])) : Set _)) :
      Submodule F2 (Tensor [n2, n3, n4])) : Set _).toFinset
  · intro n2 n3 n4 p
    let Vspan : Submodule F2 (Tensor [n2, n3, n4]) :=
      Submodule.span F2 ((S.chooseSet p : Finset (Tensor [n2, n3, n4])) : Set _)
    have htoFin :
        (((Vspan : Set (Tensor [n2, n3, n4])).toFinset).card) = Nat.card ↥Vspan := by
      have hfin : ((↑Vspan : Set (Tensor [n2, n3, n4]))).Finite := by
        simpa using (Set.toFinite (↑Vspan : Set (Tensor [n2, n3, n4])))
      simp [Nat.card_eq_fintype_card]
    rw [htoFin]
    have hspan :
        Nat.card ↥Vspan ≤ 2 ^ (S.M (n2, n3, n4)) := by
      have h1 :
          Nat.card ↥Vspan ≤ 2 ^ (S.chooseSet p).card :=
        @card_span_finset_le_pow_card
          (Tensor [n2, n3, n4])
          (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
          (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
          (UniqueGames.instFintypeTensor (dims := [n2, n3, n4]))
          inferInstance
          (S.chooseSet p)
      exact le_trans h1 (Nat.pow_le_pow_right (by simp) (S.hCard p))
    exact hspan
  · intro n2 n3 n4 p x hx
    have hxspan :
        x ∈ Submodule.span F2 ((S.chooseSet p : Finset (Tensor [n2, n3, n4])) : Set _) :=
      S.hChoose p hx
    have hfin :
        ((((Submodule.span F2 ((S.chooseSet p : Finset (Tensor [n2, n3, n4])) : Set _)) :
            Submodule F2 (Tensor [n2, n3, n4])) : Set (Tensor [n2, n3, n4]))).Finite :=
      Set.toFinite _
    simpa using hfin.mem_toFinset.mpr hxspan

/-- The bounded point-cover data can be enumerated by a `Fin`-indexed family with the same
dimension-dependent cardinality bound. -/
theorem exists_finFamily_of_prefixPointChoiceData
    (C : TailForcingCore 4) (S : D4PrefixPointChoiceData C)
    {n2 n3 n4 : ℕ}
    (p : {p : Tensor [n2] // p ∈ S.GoodPrefix (n2, n3, n4)}) :
    ∃ zs : Fin (S.L (n2, n3, n4)) → Tensor [n2, n3, n4],
      (d4SliceIntersection (C := C) (n2 := n2) (n3 := n3) (n4 := n4) p.1 : Set _)
        ⊆ Set.range zs := by
  classical
  let P := S.choosePoints p
  have hm : Fintype.card P ≤ S.L (n2, n3, n4) := by
    simpa using S.hCard p
  let e : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  let zsSmall : Fin (Fintype.card P) → Tensor [n2, n3, n4] := fun i => (e i).1
  let zs : Fin (S.L (n2, n3, n4)) → Tensor [n2, n3, n4] :=
    fun i =>
      if h : i.val < Fintype.card P then
        zsSmall ⟨i.val, h⟩
      else
        0
  refine ⟨zs, ?_⟩
  intro x hx
  have hxP : x ∈ (P : Set (Tensor [n2, n3, n4])) := S.hChoose p hx
  have hxPf : x ∈ P := by simpa using hxP
  let a : P := ⟨x, hxPf⟩
  let iSmall : Fin (Fintype.card P) := e.symm a
  refine ⟨Fin.castLE hm iSmall, ?_⟩
  have hnot : ¬ P.card ≤ ↑iSmall := by
    simpa [Nat.not_le, Fintype.card_coe] using iSmall.is_lt
  have hz : zs (Fin.castLE hm iSmall) = zsSmall iSmall := by
    simp [zs, Fin.val_castLE, zsSmall, hnot, Fintype.card_coe]
  rw [hz]
  simp [zsSmall, iSmall, a, e]

end TailNear1CoverCore

end

end UniqueGames.ConstantRegime
