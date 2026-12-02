import UniqueGames.ConstantRegime.Pinning.CoverCore.WitnessCoords

/-!
# ConstantRegime: `d = 4` local line theorem from basis-valued slice images

This file records the easiest concrete corollary of the unique-witness-coordinate theorem:
if every non-distinguished slice image is literally a distinct basis tensor, then the local
slice-kernel intersection is contained in a single line.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4Basis (dims : List ℕ) : AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorD4Basis (dims : List ℕ) : Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

namespace TailNear1CoverCore

variable (C : TailNear1CoverCore 4)

theorem inter_sliceKer_le_span_singleton_of_coreGeneratorSplit_of_basisImages
    {n2 n3 n4 : ℕ}
    (GoodPrefix : D4GoodPrefixFamily)
    (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)})
    (i0 : Fin C.K)
    (hy0 :
      C.ysCore [n2, n3, n4] i0 ∈
        sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1)
    (q :
      {j : Fin C.K // j ≠ i0} → Idx [n3, n4])
    (hq : Function.Injective q)
    (hBasis :
      ∀ j : {j : Fin C.K // j ≠ i0},
        sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1
            (C.ysCore [n2, n3, n4] j.1)
          =
          basisTensor (q j)) :
    (C.toTailForcingCore.Tcore [n2, n3, n4]
      ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1)
      ≤
    Submodule.span F2 ({C.ysCore [n2, n3, n4] i0} : Set (Tensor [n2, n3, n4])) := by
  apply inter_sliceKer_le_span_singleton_of_coreGeneratorSplit_of_uniqueWitnessCoords
    (C := C) (GoodPrefix := GoodPrefix) (p := p) (i0 := i0) hy0 (q := q)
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
