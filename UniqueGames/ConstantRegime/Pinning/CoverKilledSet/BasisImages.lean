import UniqueGames.ConstantRegime.Pinning.CoverKilledSet.Basic

/-!
# ConstantRegime: `d = 4` killed-set theorem from basis-valued slice images

This file is the finite killed-set analogue of the singleton basis-image theorem: if the slice map
kills every generator in a chosen finite set and sends every remaining generator to a distinct
basis tensor, then the slice-kernel intersection is contained in the span of the killed set.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4KilledBasis (dims : List ℕ) : AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorD4KilledBasis (dims : List ℕ) : Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

namespace TailNear1CoverCore

variable (C : TailNear1CoverCore 4)

theorem inter_sliceKer_le_span_killed_of_coreGenerators_of_basisImages
    {n2 n3 n4 : ℕ}
    (GoodPrefix : D4GoodPrefixFamily)
    (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)})
    (S : Finset (Fin C.K))
    (hKill :
      ∀ i : Fin C.K, i ∈ S →
        sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1
          (C.ysCore [n2, n3, n4] i) = 0)
    (q : {j : Fin C.K // j ∉ S} → Idx [n3, n4])
    (hq : Function.Injective q)
    (hBasis :
      ∀ j : {j : Fin C.K // j ∉ S},
        sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1
            (C.ysCore [n2, n3, n4] j.1) =
          basisTensor (q j)) :
    (C.toTailForcingCore.Tcore [n2, n3, n4]
      ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1)
      ≤
    coreKilledSpan (C := C) (n2 := n2) (n3 := n3) (n4 := n4) S := by
  apply inter_sliceKer_le_span_killed_of_coreGenerators_of_uniqueWitnessCoords
    (C := C) (GoodPrefix := GoodPrefix) (p := p) (S := S) hKill (q := q)
  intro j k
  rw [hBasis k]
  by_cases h : j = k
  · subst h
    simp
  · have hne : j.1 ≠ k.1 := by
      intro hval
      apply h
      exact Subtype.ext hval
    have hqne : q j ≠ q k := by
      intro hqeq
      apply h
      exact hq hqeq
    simp [basisTensor, hne, hqne]

end TailNear1CoverCore

end

end UniqueGames.ConstantRegime
