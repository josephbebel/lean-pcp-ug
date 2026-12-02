import UniqueGames.LinearAlgebraF2.GeneratorSplit.KilledSet
import UniqueGames.ConstantRegime.Pinning.CoverCore.WitnessCoords

/-!
# ConstantRegime: `d = 4` local kernel control from a finite killed set

This file specializes the finite killed-set generator-split theorem to the actual `d = 4`
slice map. The resulting local conclusion is that the slice-kernel intersection is contained in
the span of the killed generators.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4Killed (dims : List ℕ) : AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorD4Killed (dims : List ℕ) : Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

namespace TailNear1CoverCore

variable (C : TailNear1CoverCore 4)

abbrev coreKilledSpan {n2 n3 n4 : ℕ} (S : Finset (Fin C.K)) : Submodule F2 (Tensor [n2, n3, n4]) :=
  @GeneratorSplit.killedSpan
    (Tensor [n2, n3, n4])
    (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
    (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
    C.K
    (C.ysCore [n2, n3, n4])
    S

theorem inter_sliceKer_le_span_killed_of_coreGenerators_of_uniqueWitnessCoords
    {n2 n3 n4 : ℕ}
    (GoodPrefix : D4GoodPrefixFamily)
    (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)})
    (S : Finset (Fin C.K))
    (hKill :
      ∀ i : Fin C.K, i ∈ S →
        sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1
          (C.ysCore [n2, n3, n4] i) = 0)
    (q : {j : Fin C.K // j ∉ S} → Idx [n3, n4])
    (hSep :
      ∀ j k : {j : Fin C.K // j ∉ S},
        sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1
          (C.ysCore [n2, n3, n4] k.1) (q j)
            = if j.1 = k.1 then 1 else 0) :
    (C.toTailForcingCore.Tcore [n2, n3, n4]
      ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1)
      ≤
    coreKilledSpan (C := C) (n2 := n2) (n3 := n3) (n4 := n4) S := by
  let : AddCommGroup (Tensor [n2, n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4])
  let : Module F2 (Tensor [n2, n3, n4]) := UniqueGames.instModuleTensor (dims := [n2, n3, n4])
  let : AddCommGroup (Tensor [n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n3, n4])
  let : Module F2 (Tensor [n3, n4]) := UniqueGames.instModuleTensor (dims := [n3, n4])
  have hT :
      C.toTailForcingCore.Tcore [n2, n3, n4] ≤
        Submodule.span F2 (Set.range (C.ysCore [n2, n3, n4])) := by
    exact le_rfl
  let φ : {j : Fin C.K // j ∉ S} → (Tensor [n3, n4] →ₗ[F2] F2) :=
    fun j => evalCoord (q j)
  have hSep' :
      ∀ j k : {j : Fin C.K // j ∉ S},
        φ j
          (sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1
            (C.ysCore [n2, n3, n4] k.1))
          = if j.1 = k.1 then 1 else 0 := by
    intro j k
    simpa [φ, evalCoord_apply] using hSep j k
  have hinter :
      (C.toTailForcingCore.Tcore [n2, n3, n4]) ⊓
          LinearMap.ker (sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1) ≤
        coreKilledSpan (C := C) (n2 := n2) (n3 := n3) (n4 := n4) S :=
    @GeneratorSplit.inter_ker_le_span_killed_of_generator_split_of_separators
      (Tensor [n2, n3, n4]) (Tensor [n3, n4])
      (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
      (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
      (UniqueGames.instAddCommGroupTensor (dims := [n3, n4]))
      (UniqueGames.instModuleTensor (dims := [n3, n4]))
      (K := C.K)
      (T := C.toTailForcingCore.Tcore [n2, n3, n4])
      (L := sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1)
      (ys := C.ysCore [n2, n3, n4])
      (S := S)
      hT hKill φ hSep'
  rw [sliceKer_eq_ker_sliceMap (n2 := n2) (n3 := n3) (n4 := n4) (p := p.1)]
  exact hinter

end TailNear1CoverCore

end

end UniqueGames.ConstantRegime
