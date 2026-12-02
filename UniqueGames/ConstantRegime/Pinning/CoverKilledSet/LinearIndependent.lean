import UniqueGames.LinearAlgebraF2.GeneratorSplit.KilledSetInjective
import UniqueGames.ConstantRegime.Pinning.CoverKilledSet.Basic

/-!
# ConstantRegime: `d = 4` local killed-set theorem from linear independence

Linear independence of the slice images outside a supplied finite killed set implies that
the slice-kernel intersection is contained in the span of the killed generators.  This criterion
requires no choice of basis images or unique support witnesses.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4KilledLI (dims : List ℕ) : AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorD4KilledLI (dims : List ℕ) : Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

namespace TailNear1CoverCore

variable (C : TailNear1CoverCore 4)

abbrev coreRestFinsetSliceImageFamily
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2]) (S : Finset (Fin C.K)) :
    GeneratorSplit.restFinsetIndex S → Tensor [n3, n4] :=
  fun j => sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p (C.ysCore [n2, n3, n4] j.1)

theorem inter_sliceKer_le_span_killed_of_coreGenerators_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (S : Finset (Fin C.K))
    (hKill :
      ∀ i : Fin C.K, i ∈ S →
        sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p
          (C.ysCore [n2, n3, n4] i) = 0)
    (hLI :
      LinearIndependent F2
        (coreRestFinsetSliceImageFamily (C := C) (n2 := n2) (n3 := n3) (n4 := n4) p S)) :
    (C.toTailForcingCore.Tcore [n2, n3, n4]
      ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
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
  have hinter :
      (C.toTailForcingCore.Tcore [n2, n3, n4]) ⊓
          LinearMap.ker (sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p) ≤
        coreKilledSpan (C := C) (n2 := n2) (n3 := n3) (n4 := n4) S :=
      @GeneratorSplit.inter_ker_le_span_killed_of_generator_split_of_linearIndependent
        (Tensor [n2, n3, n4]) (Tensor [n3, n4])
        (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
        (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
        (UniqueGames.instAddCommGroupTensor (dims := [n3, n4]))
        (UniqueGames.instModuleTensor (dims := [n3, n4]))
        (K := C.K)
        (T := C.toTailForcingCore.Tcore [n2, n3, n4])
        (L := sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p)
        (ys := C.ysCore [n2, n3, n4])
        (S := S)
        hT hKill <| by
          change LinearIndependent F2
            (coreRestFinsetSliceImageFamily
              (C := C) (n2 := n2) (n3 := n3) (n4 := n4) p S)
          exact hLI
  rw [sliceKer_eq_ker_sliceMap (n2 := n2) (n3 := n3) (n4 := n4) (p := p)]
  exact hinter

theorem inter_sliceKer_le_span_killed_of_coreGenerators_goodPrefix_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (GoodPrefix : D4GoodPrefixFamily)
    (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)})
    (S : Finset (Fin C.K))
    (hKill :
      ∀ i : Fin C.K, i ∈ S →
        sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1
          (C.ysCore [n2, n3, n4] i) = 0)
    (hLI :
      LinearIndependent F2
        (coreRestFinsetSliceImageFamily
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4) p.1 S)) :
    (C.toTailForcingCore.Tcore [n2, n3, n4]
      ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1)
      ≤
    coreKilledSpan (C := C) (n2 := n2) (n3 := n3) (n4 := n4) S := by
  exact inter_sliceKer_le_span_killed_of_coreGenerators_of_linearIndependent
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (p := p.1) (S := S) hKill hLI

end TailNear1CoverCore

end

end UniqueGames.ConstantRegime
