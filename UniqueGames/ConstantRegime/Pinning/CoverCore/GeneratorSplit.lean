import UniqueGames.ConstantRegime.Pinning.CoverCore.LocalCardinality

/-!
# ConstantRegime: `d = 4` local line data from a core generator split

For a `TailNear1CoverCore 4`, `D4GeneratorSplitData` requires a distinguished core generator
killed by the slice map at each good prefix and a linear map recovering every other generator
from its slice image.  Given these choices and identities, the generator-split theorem yields
a one-line slice-kernel cover and the supported triangular-cover statement at threshold `1/2`.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4Split (dims : List ℕ) : AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instFintypeTensorD4Split (dims : List ℕ) : Fintype (Tensor dims) :=
  UniqueGames.instFintypeTensor (dims := dims)

local instance instDecidableEqTensorD4Split (dims : List ℕ) : DecidableEq (Tensor dims) :=
  UniqueGames.instDecidableEqTensor (dims := dims)

local instance instModuleTensorD4Split (dims : List ℕ) : Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

namespace TailNear1CoverCore

structure D4GeneratorSplitData (C : TailNear1CoverCore 4) where
  GoodPrefix : D4GoodPrefixFamily
  hGood : D4GoodPrefixWitness (C := C.toTailForcingCore) ((1 : ℝ) / 2) GoodPrefix
  chooseIndex :
    ∀ {n2 n3 n4 : ℕ},
      {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)} → Fin C.K
  chooseLeftInverse :
    ∀ {n2 n3 n4 : ℕ},
      (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}) →
        Tensor [n3, n4] →ₗ[F2] Tensor [n2, n3, n4]
  hKer :
    ∀ {n2 n3 n4 : ℕ} (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
      C.ysCore [n2, n3, n4] (chooseIndex p) ∈
        sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1
  hLeftInv :
    ∀ {n2 n3 n4 : ℕ} (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)})
      (j : GeneratorSplit.restIndex (chooseIndex p)),
      chooseLeftInverse p
          (sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1
            (C.ysCore [n2, n3, n4] j.1)) =
        C.ysCore [n2, n3, n4] j.1

def d4GeneratorSplitK {C : TailNear1CoverCore 4} (S : D4GeneratorSplitData C) :
    ℕ × ℕ × ℕ → ℕ :=
  by
    classical
    exact fun dims => Fintype.card {p : Tensor [dims.1] // p ∈ S.GoodPrefix dims}

theorem triangularCoverParamsSupported_d4_of_generatorSplitData
    (C : TailNear1CoverCore 4) (S : D4GeneratorSplitData C) :
    TriangularCoverParamsSupportedDimDep
      (F := C.toTailForcingCore.toTailForcingFamily)
      (GoodPrefix := liftD4GoodPrefix S.GoodPrefix)
      (τ := (1 : ℝ) / 2)
      (d4DimDepK (d4GeneratorSplitK S)) := by
  classical
  refine triangularCoverParamsSupported_d4_of_sliceKer_lineCover_dimDep
    (C := C.toTailForcingCore)
    (τ := (1 : ℝ) / 2)
    (K := d4GeneratorSplitK S)
    (by norm_num)
    (by norm_num)
    S.GoodPrefix
    ?_
  intro n2 n3 n4
  let Prefix := {p : Tensor [n2] // p ∈ S.GoodPrefix (n2, n3, n4)}
  let equivFin : Prefix ≃ Fin (d4GeneratorSplitK S (n2, n3, n4)) := by
    simpa [d4GeneratorSplitK, Prefix] using Fintype.equivFin Prefix
  refine ⟨fun i => C.ysCore [n2, n3, n4] (S.chooseIndex (equivFin.symm i)), equivFin, ?_⟩
  intro p
  have hline :
      (C.toTailForcingCore.Tcore [n2, n3, n4] ⊓
          sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1) ≤
        Submodule.span F2
          ({C.ysCore [n2, n3, n4] (S.chooseIndex p)} : Set (Tensor [n2, n3, n4])) := by
    exact inter_sliceKer_le_span_singleton_of_coreGeneratorSplit_goodPrefix_of_leftInverse
      (C := C)
      (GoodPrefix := S.GoodPrefix)
      (p := p)
      (i0 := S.chooseIndex p)
      (R := S.chooseLeftInverse p)
      (S.hKer p)
      (S.hLeftInv p)
  have hp : equivFin.symm (equivFin p) = p := Equiv.symm_apply_apply equivFin p
  change
      (C.toTailForcingCore.toTailForcingFamily.T [n2, n3, n4] ⊓
          sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1) ≤
        Submodule.span F2
          ({C.ysCore [n2, n3, n4] (S.chooseIndex (equivFin.symm (equivFin p)))} :
            Set (Tensor [n2, n3, n4]))
  rw [hp]
  simpa [TailNear1CoverCore.Tcore, TailNear1CoverCore.toTailForcingCore,
    TailForcingCore.toTailForcingFamily, TailForcingFamily.extendBaseCases] using hline

end TailNear1CoverCore

end

end UniqueGames.ConstantRegime
