import UniqueGames.LinearAlgebraF2.GeneratorSplit.Separators
import UniqueGames.ConstantRegime.Pinning.CoverCore.LocalCardinality
import UniqueGames.Walk.TensorCoordinates

/-!
# ConstantRegime: `d = 4` local line theorem from unique witness coordinates

This file specializes the generic separator-functional theorem to the concrete tensor model by
using coordinate evaluations as separators.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4Witness (dims : List ℕ) : AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorD4Witness (dims : List ℕ) : Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

namespace TailNear1CoverCore

variable (C : TailNear1CoverCore 4)

theorem inter_sliceKer_le_span_singleton_of_coreGeneratorSplit_of_uniqueWitnessCoords
    {n2 n3 n4 : ℕ}
    (GoodPrefix : D4GoodPrefixFamily)
    (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)})
    (i0 : Fin C.K)
    (hy0 :
      C.ysCore [n2, n3, n4] i0 ∈
        sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1)
    (q :
      {j : Fin C.K // j ≠ i0} → Idx [n3, n4])
    (hSep :
      ∀ j k : {j : Fin C.K // j ≠ i0},
        sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1
            (C.ysCore [n2, n3, n4] k.1) (q j)
          =
          if j.1 = k.1 then 1 else 0) :
    (C.toTailForcingCore.Tcore [n2, n3, n4]
      ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1)
      ≤
    Submodule.span F2 ({C.ysCore [n2, n3, n4] i0} : Set (Tensor [n2, n3, n4])) := by
  let : AddCommGroup (Tensor [n2, n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4])
  let : Module F2 (Tensor [n2, n3, n4]) := UniqueGames.instModuleTensor (dims := [n2, n3, n4])
  let : AddCommGroup (Tensor [n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n3, n4])
  let : Module F2 (Tensor [n3, n4]) := UniqueGames.instModuleTensor (dims := [n3, n4])
  have hy0' :
      sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1 (C.ysCore [n2, n3, n4] i0) = 0 := by
    rw [sliceKer_eq_ker_sliceMap (n2 := n2) (n3 := n3) (n4 := n4) (p := p.1)] at hy0
    simpa [LinearMap.mem_ker] using hy0
  have hT :
      C.toTailForcingCore.Tcore [n2, n3, n4] ≤
        Submodule.span F2 (Set.range (C.ysCore [n2, n3, n4])) := by
    exact le_rfl
  let φ : {j : Fin C.K // j ≠ i0} → (Tensor [n3, n4] →ₗ[F2] F2) :=
    fun j => evalCoord (q j)
  have hSep' :
      ∀ j k : {j : Fin C.K // j ≠ i0},
        φ j
          (sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1
            (C.ysCore [n2, n3, n4] k.1))
          = if j.1 = k.1 then 1 else 0 := by
    intro j k
    simpa [φ, evalCoord_apply] using hSep j k
  have hinter :
      (C.toTailForcingCore.Tcore [n2, n3, n4]) ⊓
          LinearMap.ker (sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1) ≤
        Submodule.span F2 ({C.ysCore [n2, n3, n4] i0} : Set (Tensor [n2, n3, n4])) :=
    @GeneratorSplit.inter_ker_le_span_singleton_of_generator_split_of_separators
      (Tensor [n2, n3, n4]) (Tensor [n3, n4])
      (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
      (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
      (UniqueGames.instAddCommGroupTensor (dims := [n3, n4]))
      (UniqueGames.instModuleTensor (dims := [n3, n4]))
      (K := C.K)
      (T := C.toTailForcingCore.Tcore [n2, n3, n4])
      (L := sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1)
      (ys := C.ysCore [n2, n3, n4])
      (i0 := i0)
      hT hy0' φ hSep'
  rw [sliceKer_eq_ker_sliceMap (n2 := n2) (n3 := n3) (n4 := n4) (p := p.1)]
  exact hinter

end TailNear1CoverCore

end

end UniqueGames.ConstantRegime
