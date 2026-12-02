import UniqueGames.ConstantRegime.Pinning.CoverKilledSet.BasisImages
import UniqueGames.ConstantRegime.Pinning.CoverKilledSet.DisjointSupport
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# ConstantRegime: dimension-dependent local span cover from bounded killed sets

This file packages the finite killed-set local theorem into a dimension-dependent local endpoint:
for each good prefix, if the slice-kernel intersection is contained in the span of a bounded-size
set of core generators, then we obtain a bounded-size generator cover for that prefix.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4KilledCover (dims : List ℕ) : AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorD4KilledCover (dims : List ℕ) : Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

local instance instFintypeTensorD4KilledCover (dims : List ℕ) : Fintype (Tensor dims) :=
  UniqueGames.instFintypeTensor (dims := dims)

local instance instDecidableEqTensorD4KilledCover (dims : List ℕ) : DecidableEq (Tensor dims) :=
  UniqueGames.instDecidableEqTensor (dims := dims)

namespace TailNear1CoverCore

/-- The local `d = 4` slice-kernel intersection attached to a prefix. This duplicates the
axiom-status helper locally so this file does not need to import the heavier status module. -/
noncomputable abbrev d4SliceIntersection
    (C : TailForcingCore 4) {n2 n3 n4 : ℕ} (p : Tensor [n2]) :
    Submodule F2 (Tensor [n2, n3, n4]) :=
  C.toTailForcingFamily.T [n2, n3, n4] ⊓
    sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p

/-- A dimension-dependent local `d = 4` endpoint: for each good prefix, choose a bounded-size
finite set of generators whose span contains the slice-kernel intersection. -/
structure D4PrefixGeneratorFinsetChoiceData (C : TailForcingCore 4) where
  GoodPrefix : D4GoodPrefixFamily
  hGood : D4GoodPrefixWitness (C := C) ((1 : ℝ) / 2) GoodPrefix
  M : ℕ × ℕ × ℕ → ℕ
  chooseSet :
    ∀ {n2 n3 n4 : ℕ},
      {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)} → Finset (Tensor [n2, n3, n4])
  hCard :
    ∀ {n2 n3 n4 : ℕ}
      (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
      (chooseSet p).card ≤ M (n2, n3, n4)
  hChoose :
    ∀ {n2 n3 n4 : ℕ}
      (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
      (C.toTailForcingFamily.T [n2, n3, n4]
          ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1)
        ≤ Submodule.span F2 ((chooseSet p : Finset (Tensor [n2, n3, n4])) : Set _)

theorem card_span_finset_le_pow_card
    {V : Type*} [AddCommGroup V] [Module F2 V] [Fintype V] [FiniteDimensional F2 V]
    (s : Finset V) :
    Nat.card (↥(Submodule.span F2 ((s : Finset V) : Set V))) ≤ 2 ^ s.card := by
  have hfin :
      Module.finrank F2 (Submodule.span F2 ((s : Finset V) : Set V)) ≤ s.card := by
    simpa [Set.finrank] using finrank_span_finset_le_card (R := F2) (s := s)
  calc
    Nat.card (↥(Submodule.span F2 ((s : Finset V) : Set V))) =
        Nat.card F2 ^ Module.finrank F2 (Submodule.span F2 ((s : Finset V) : Set V)) := by
      exact Module.natCard_eq_pow_finrank
        (K := F2) (V := Submodule.span F2 ((s : Finset V) : Set V))
    _ ≤ Nat.card F2 ^ s.card := by
      exact Nat.pow_le_pow_right (by simp) hfin
    _ = 2 ^ s.card := by simp [F2]

/-- Basis-image data with a bounded killed set yields the dimension-dependent local span-cover
endpoint. -/
noncomputable def d4PrefixGeneratorFinsetChoiceData_of_killedSetBasisImages
    (C : TailNear1CoverCore 4)
    (GoodPrefix : D4GoodPrefixFamily)
    (hGood : D4GoodPrefixWitness (C := C.toTailForcingCore) ((1 : ℝ) / 2) GoodPrefix)
    (M : ℕ × ℕ × ℕ → ℕ)
    (chooseKilled :
      ∀ {n2 n3 n4 : ℕ},
        {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)} → Finset (Fin C.K))
    (hCard :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
        (chooseKilled p).card ≤ M (n2, n3, n4))
    (chooseCoord :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
        {j : Fin C.K // j ∉ chooseKilled p} → Idx [n3, n4])
    (hCoordInj :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
        Function.Injective (chooseCoord p))
    (hKill :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)})
        (i : Fin C.K),
        i ∈ chooseKilled p →
          sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1
            (C.ysCore [n2, n3, n4] i) = 0)
    (hBasis :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)})
        (j : {j : Fin C.K // j ∉ chooseKilled p}),
        sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1
            (C.ysCore [n2, n3, n4] j.1) =
          basisTensor (chooseCoord p j)) :
    D4PrefixGeneratorFinsetChoiceData C.toTailForcingCore := by
  classical
  refine
    { GoodPrefix := GoodPrefix
      hGood := hGood
      M := M
      chooseSet := ?_
      hCard := ?_
      hChoose := ?_ }
  · intro n2 n3 n4 p
    exact (chooseKilled p).image (C.ysCore [n2, n3, n4])
  · intro n2 n3 n4 p
    exact le_trans (Finset.card_image_le) (hCard p)
  · intro n2 n3 n4 p
    have hinter :
        (C.toTailForcingCore.Tcore [n2, n3, n4]
          ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1)
          ≤
        coreKilledSpan (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (chooseKilled p) :=
      inter_sliceKer_le_span_killed_of_coreGenerators_of_basisImages
        (C := C)
        (GoodPrefix := GoodPrefix)
        (p := p)
        (S := chooseKilled p)
        (hKill := hKill p)
        (q := chooseCoord p)
        (hq := hCoordInj p)
        (hBasis := hBasis p)
    convert hinter using 1
    · simp [TailNear1CoverCore.Tcore, TailNear1CoverCore.toTailForcingCore,
        TailForcingCore.toTailForcingFamily, TailForcingFamily.extendBaseCases]
    · simp [TailNear1CoverCore.coreKilledSpan, GeneratorSplit.killedSpan, Finset.coe_image]

/-- Disjoint-support data on the surviving slice images with a bounded killed set yields the same
dimension-dependent local span-cover endpoint. This is often easier to verify than literal
basis-image formulas. -/
noncomputable def d4PrefixGeneratorFinsetChoiceData_of_killedSetDisjointSupport
    (C : TailNear1CoverCore 4)
    (GoodPrefix : D4GoodPrefixFamily)
    (hGood : D4GoodPrefixWitness (C := C.toTailForcingCore) ((1 : ℝ) / 2) GoodPrefix)
    (M : ℕ × ℕ × ℕ → ℕ)
    (chooseKilled :
      ∀ {n2 n3 n4 : ℕ},
        {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)} → Finset (Fin C.K))
    (hCard :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
        (chooseKilled p).card ≤ M (n2, n3, n4))
    (hKill :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)})
        (i : Fin C.K),
        i ∈ chooseKilled p →
          sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1
            (C.ysCore [n2, n3, n4] i) = 0)
    (hnz :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)})
        (j : {j : Fin C.K // j ∉ chooseKilled p}),
        sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1
          (C.ysCore [n2, n3, n4] j.1) ≠ 0)
    (hDisj :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)})
        (j k : {j : Fin C.K // j ∉ chooseKilled p}),
        j ≠ k →
        Disjoint
          (tensorSupport
            (sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1
              (C.ysCore [n2, n3, n4] j.1)))
          (tensorSupport
            (sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1
              (C.ysCore [n2, n3, n4] k.1)))) :
    D4PrefixGeneratorFinsetChoiceData C.toTailForcingCore := by
  classical
  refine
    { GoodPrefix := GoodPrefix
      hGood := hGood
      M := M
      chooseSet := ?_
      hCard := ?_
      hChoose := ?_ }
  · intro n2 n3 n4 p
    exact (chooseKilled p).image (C.ysCore [n2, n3, n4])
  · intro n2 n3 n4 p
    exact le_trans (Finset.card_image_le) (hCard p)
  · intro n2 n3 n4 p
    have hinter :
        (C.toTailForcingCore.Tcore [n2, n3, n4]
          ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1)
          ≤
        coreKilledSpan (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (chooseKilled p) :=
      inter_sliceKer_le_span_killed_of_coreGenerators_of_disjointSupport
        (C := C)
        (GoodPrefix := GoodPrefix)
        (p := p)
        (S := chooseKilled p)
        (hKill := hKill p)
        (hnz := hnz p)
        (hDisj := hDisj p)
    convert hinter using 1
    · simp [TailNear1CoverCore.Tcore, TailNear1CoverCore.toTailForcingCore,
        TailForcingCore.toTailForcingFamily, TailForcingFamily.extendBaseCases]
    · simp [TailNear1CoverCore.coreKilledSpan, GeneratorSplit.killedSpan, Finset.coe_image]

/-- A bounded local generator-span choice gives an explicit cardinality bound on each good-prefix
slice-kernel intersection. -/
theorem card_d4SliceIntersection_le_pow_of_prefixGeneratorFinsetChoiceData
    (C : TailForcingCore 4) (S : D4PrefixGeneratorFinsetChoiceData C)
    {n2 n3 n4 : ℕ}
    (p : {p : Tensor [n2] // p ∈ S.GoodPrefix (n2, n3, n4)}) :
    Nat.card
      (↥(C.toTailForcingFamily.T [n2, n3, n4]
          ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1))
      ≤
    2 ^ S.M (n2, n3, n4) := by
  let U : Submodule F2 (Tensor [n2, n3, n4]) :=
    d4SliceIntersection (C := C) (n2 := n2) (n3 := n3) (n4 := n4) p.1
  let Vspan : Submodule F2 (Tensor [n2, n3, n4]) :=
    Submodule.span F2 ((S.chooseSet p : Finset (Tensor [n2, n3, n4])) : Set _)
  have hU :
      U ≤ Vspan :=
    S.hChoose p
  have hspan :
      Nat.card ↥Vspan ≤ 2 ^ (S.chooseSet p).card :=
    @card_span_finset_le_pow_card
      (Tensor [n2, n3, n4])
      (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
      (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
      (UniqueGames.instFintypeTensor (dims := [n2, n3, n4]))
      inferInstance
      (S.chooseSet p)
  have hmono : Nat.card ↥U ≤ Nat.card ↥Vspan :=
    Nat.card_le_card_of_injective
      (fun x : U => ⟨x.1, hU x.2⟩)
      (by
        intro x y hxy
        cases x
        cases y
        cases hxy
        rfl)
  calc
    Nat.card ↥U ≤ Nat.card ↥Vspan := hmono
    _ ≤ 2 ^ (S.chooseSet p).card := hspan
    _ ≤ 2 ^ S.M (n2, n3, n4) := by
      exact Nat.pow_le_pow_right (by simp) (S.hCard p)

end TailNear1CoverCore

end

end UniqueGames.ConstantRegime
