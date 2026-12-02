import UniqueGames.LinearAlgebraF2.GeneratorSplit.Injective
import UniqueGames.ConstantRegime.Pinning.CoverCore.LocalCardinality

/-!
# ConstantRegime: `d = 4` local line theorem from linear independence

This file specializes the generic linear-independence criterion for the rest-image family to the
actual `d = 4` slice map attached to a `TailNear1CoverCore 4`.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4LI (dims : List ℕ) : AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorD4LI (dims : List ℕ) : Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

namespace TailNear1CoverCore

variable (C : TailNear1CoverCore 4)

abbrev coreRestSliceImageFamily
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2]) (i0 : Fin C.K) :
    GeneratorSplit.restIndex i0 → Tensor [n3, n4] :=
  fun j => sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p (C.ysCore [n2, n3, n4] j.1)

theorem inter_sliceKer_le_span_singleton_of_coreGeneratorSplit_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (i0 : Fin C.K)
    (hy0 :
      C.ysCore [n2, n3, n4] i0 ∈
        sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
    (hLI :
      LinearIndependent F2 (coreRestSliceImageFamily (C := C) (n2 := n2) (n3 := n3) (n4 := n4) p i0)) :
    (C.toTailForcingCore.Tcore [n2, n3, n4]
      ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
      ≤
    Submodule.span F2 ({C.ysCore [n2, n3, n4] i0} : Set (Tensor [n2, n3, n4])) := by
  let : AddCommGroup (Tensor [n2, n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4])
  let : Module F2 (Tensor [n2, n3, n4]) := UniqueGames.instModuleTensor (dims := [n2, n3, n4])
  let : AddCommGroup (Tensor [n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n3, n4])
  let : Module F2 (Tensor [n3, n4]) := UniqueGames.instModuleTensor (dims := [n3, n4])
  exact inter_sliceKer_le_span_singleton_of_coreGeneratorSplit
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (p := p) (i0 := i0) hy0 <| by
      intro x y hxy
      apply @GeneratorSplit.injective_restrict_restSpan_of_linearIndependent
        (Tensor [n2, n3, n4])
        (Tensor [n3, n4])
        (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
        (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
        (UniqueGames.instAddCommGroupTensor (dims := [n3, n4]))
        (UniqueGames.instModuleTensor (dims := [n3, n4]))
        C.K
        (L := sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p)
        (ys := C.ysCore [n2, n3, n4]) (i0 := i0) hLI
      exact hxy

theorem inter_sliceKer_le_span_singleton_of_coreGeneratorSplit_goodPrefix_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (GoodPrefix : D4GoodPrefixFamily)
    (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)})
    (i0 : Fin C.K)
    (hy0 :
      C.ysCore [n2, n3, n4] i0 ∈
        sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1)
    (hLI :
      LinearIndependent F2
        (coreRestSliceImageFamily (C := C) (n2 := n2) (n3 := n3) (n4 := n4) p.1 i0)) :
    (C.toTailForcingCore.Tcore [n2, n3, n4]
      ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1)
      ≤
    Submodule.span F2 ({C.ysCore [n2, n3, n4] i0} : Set (Tensor [n2, n3, n4])) := by
  exact inter_sliceKer_le_span_singleton_of_coreGeneratorSplit_of_linearIndependent
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (p := p.1) (i0 := i0) hy0 hLI

end TailNear1CoverCore

end

end UniqueGames.ConstantRegime
