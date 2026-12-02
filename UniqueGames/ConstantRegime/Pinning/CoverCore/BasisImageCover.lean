import UniqueGames.LinearAlgebraF2.GeneratorSplit.Separators
import UniqueGames.ConstantRegime.Pinning.Near1.ConditionalD4
import UniqueGames.ConstantRegime.Pinning.CoverCore.BasisImages
import UniqueGames.ConstantRegime.Pinning.CoverCore.GeneratorSplit

/-!
# ConstantRegime: `d = 4` supported cover from basis-valued slice images

The supplied local `d = 4` criterion requires, at each good prefix, one core generator killed
by the slice map and distinct basis-tensor images for all other generators.  These hypotheses
imply the local one-line theorem and the supported dimension-dependent triangular cover.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4BasisCover (dims : List ℕ) : AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instFintypeTensorD4BasisCover (dims : List ℕ) : Fintype (Tensor dims) :=
  UniqueGames.instFintypeTensor (dims := dims)

local instance instDecidableEqTensorD4BasisCover (dims : List ℕ) : DecidableEq (Tensor dims) :=
  UniqueGames.instDecidableEqTensor (dims := dims)

local instance instModuleTensorD4BasisCover (dims : List ℕ) : Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

namespace TailNear1CoverCore

structure D4BasisImageData (C : TailNear1CoverCore 4) where
  GoodPrefix : D4GoodPrefixFamily
  hGood : D4GoodPrefixWitness (C := C.toTailForcingCore) ((1 : ℝ) / 2) GoodPrefix
  chooseIndex :
    ∀ {n2 n3 n4 : ℕ},
      {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)} → Fin C.K
  chooseCoord :
    ∀ {n2 n3 n4 : ℕ},
      (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}) →
        {j : Fin C.K // j ≠ chooseIndex p} → Idx [n3, n4]
  hCoordInj :
    ∀ {n2 n3 n4 : ℕ}
      (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
      Function.Injective (chooseCoord p)
  hKer :
    ∀ {n2 n3 n4 : ℕ}
      (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
      C.ysCore [n2, n3, n4] (chooseIndex p) ∈
        sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1
  hBasis :
    ∀ {n2 n3 n4 : ℕ}
      (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)})
      (j : {j : Fin C.K // j ≠ chooseIndex p}),
      sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1
          (C.ysCore [n2, n3, n4] j.1) =
        basisTensor (chooseCoord p j)

theorem separatorCondition_of_basisImageData
    (C : TailNear1CoverCore 4) (S : D4BasisImageData C)
    {n2 n3 n4 : ℕ}
    (p : {p : Tensor [n2] // p ∈ S.GoodPrefix (n2, n3, n4)})
    (j k : {j : Fin C.K // j ≠ S.chooseIndex p}) :
    evalCoord (S.chooseCoord p j)
      (sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1
        (C.ysCore [n2, n3, n4] k.1))
      =
    if j.1 = k.1 then 1 else 0 := by
  rw [S.hBasis p k]
  by_cases h : j = k
  · subst h
    simp
  · have hne : j.1 ≠ k.1 := by
      intro hval
      apply h
      exact Subtype.ext hval
    have hqne : S.chooseCoord p j ≠ S.chooseCoord p k := by
      intro hqeq
      apply h
      exact S.hCoordInj p hqeq
    simp [basisTensor, hne, hqne]

noncomputable def d4GeneratorSplitData_of_basisImageData
    (C : TailNear1CoverCore 4) (S : D4BasisImageData C) :
    D4GeneratorSplitData C := by
  refine
    { GoodPrefix := S.GoodPrefix
      hGood := S.hGood
      chooseIndex := S.chooseIndex
      chooseLeftInverse := ?_
      hKer := S.hKer
      hLeftInv := ?_ }
  · intro n2 n3 n4 p
    let : AddCommGroup (Tensor [n2, n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4])
    let : Module F2 (Tensor [n2, n3, n4]) := UniqueGames.instModuleTensor (dims := [n2, n3, n4])
    let : AddCommGroup (Tensor [n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n3, n4])
    let : Module F2 (Tensor [n3, n4]) := UniqueGames.instModuleTensor (dims := [n3, n4])
    exact
      @GeneratorSplit.separatorLeftInverse
        (Tensor [n2, n3, n4])
        (Tensor [n3, n4])
        (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
        (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
        (UniqueGames.instAddCommGroupTensor (dims := [n3, n4]))
        (UniqueGames.instModuleTensor (dims := [n3, n4]))
        C.K
        (C.ysCore [n2, n3, n4])
        (S.chooseIndex p)
        (fun j => evalCoord (S.chooseCoord p j))
  · intro n2 n3 n4 p j
    let : AddCommGroup (Tensor [n2, n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4])
    let : Module F2 (Tensor [n2, n3, n4]) := UniqueGames.instModuleTensor (dims := [n2, n3, n4])
    let : AddCommGroup (Tensor [n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n3, n4])
    let : Module F2 (Tensor [n3, n4]) := UniqueGames.instModuleTensor (dims := [n3, n4])
    exact
      @GeneratorSplit.separatorLeftInverse_apply_restGenerator
        (Tensor [n2, n3, n4])
        (Tensor [n3, n4])
        (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
        (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
        (UniqueGames.instAddCommGroupTensor (dims := [n3, n4]))
        (UniqueGames.instModuleTensor (dims := [n3, n4]))
        C.K
        (sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1)
        (C.ysCore [n2, n3, n4])
        (S.chooseIndex p)
        (fun j => evalCoord (S.chooseCoord p j))
        (separatorCondition_of_basisImageData (C := C) (S := S) (p := p))
        j

noncomputable def d4PrefixLineChoiceData_of_basisImageData
    (C : TailNear1CoverCore 4) (S : D4BasisImageData C) :
    D4PrefixLineChoiceData C.toTailForcingCore := by
  refine
    { GoodPrefix := S.GoodPrefix
      hGood := S.hGood
      chooseLine := ?_
      hChoose := ?_ }
  · intro n2 n3 n4 p
    exact C.ysCore [n2, n3, n4] (S.chooseIndex p)
  · intro n2 n3 n4 p
    exact inter_sliceKer_le_span_singleton_of_coreGeneratorSplit_of_basisImages
      (C := C)
      (GoodPrefix := S.GoodPrefix)
      (p := p)
      (i0 := S.chooseIndex p)
      (q := S.chooseCoord p)
      (S.hKer p)
      (S.hCoordInj p)
      (S.hBasis p)

noncomputable def d4SliceKerLineCoverDataDimDep_of_basisImageData
    (C : TailNear1CoverCore 4) (S : D4BasisImageData C) :
    D4SliceKerLineCoverDataDimDep C.toTailForcingCore :=
  d4SliceKerLineCoverDataDimDep_of_prefixLineChoiceData
    (d4PrefixLineChoiceData_of_basisImageData (C := C) S)

theorem triangularCoverParamsSupported_d4_of_basisImageData
    (C : TailNear1CoverCore 4) (S : D4BasisImageData C) :
    TriangularCoverParamsSupportedDimDep
      (F := C.toTailForcingCore.toTailForcingFamily)
      (GoodPrefix := liftD4GoodPrefix S.GoodPrefix)
      (τ := (1 : ℝ) / 2)
      (d4DimDepK
        (d4SliceKerLineCoverDataDimDep_of_basisImageData (C := C) S).K) := by
  exact triangularCoverParamsSupported_d4_of_generatorSplitData
    (C := C)
    (d4GeneratorSplitData_of_basisImageData (C := C) S)

end TailNear1CoverCore

end

end UniqueGames.ConstantRegime
