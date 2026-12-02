import UniqueGames.ConstantRegime.Pinning.CoverKilledSet.Basic
import UniqueGames.ConstantRegime.Pinning.CoverCore.DisjointSupport

/-!
# ConstantRegime: `d = 4` killed-set theorem from disjoint supports

This file is the finite killed-set analogue of the singleton disjoint-support theorem: if the
slice map kills every generator in a chosen finite set and the surviving slice images are nonzero
with pairwise disjoint supports, then the slice-kernel intersection is contained in the span of
the killed generators.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4KilledSupp (dims : List ℕ) : AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorD4KilledSupp (dims : List ℕ) : Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

namespace TailNear1CoverCore

variable (C : TailNear1CoverCore 4)

theorem inter_sliceKer_le_span_killed_of_coreGenerators_of_disjointSupport
    {n2 n3 n4 : ℕ}
    (GoodPrefix : D4GoodPrefixFamily)
    (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)})
    (S : Finset (Fin C.K))
    (hKill :
      ∀ i : Fin C.K, i ∈ S →
        sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1
          (C.ysCore [n2, n3, n4] i) = 0)
    (hnz :
      ∀ j : {j : Fin C.K // j ∉ S},
        sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1
          (C.ysCore [n2, n3, n4] j.1) ≠ 0)
    (hDisj :
      ∀ j k : {j : Fin C.K // j ∉ S},
        j ≠ k →
        Disjoint
          (tensorSupport
            (sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1
              (C.ysCore [n2, n3, n4] j.1)))
          (tensorSupport
            (sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1
              (C.ysCore [n2, n3, n4] k.1)))) :
    (C.toTailForcingCore.Tcore [n2, n3, n4]
      ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1)
      ≤
    coreKilledSpan (C := C) (n2 := n2) (n3 := n3) (n4 := n4) S := by
  classical
  let z : {j : Fin C.K // j ∉ S} → Tensor [n3, n4] :=
    fun j => sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1 (C.ysCore [n2, n3, n4] j.1)
  have hSuppNonempty : ∀ j : {j : Fin C.K // j ∉ S}, (tensorSupport (z j)).Nonempty := by
    intro j
    by_contra hEmpty
    apply hnz j
    ext q
    by_cases hq : z j q = 0
    · exact hq
    · exfalso
      exact hEmpty ⟨q, hq⟩
  choose q hq using hSuppNonempty
  apply inter_sliceKer_le_span_killed_of_coreGenerators_of_uniqueWitnessCoords
    (C := C) (GoodPrefix := GoodPrefix) (p := p) (S := S) (hKill := hKill) (q := q)
  intro j k
  by_cases h : j = k
  · subst h
    simpa [z] using F2_eq_one_of_ne_zero (z j (q j)) (hq j)
  · have hdisj := Set.disjoint_left.mp (hDisj j k h)
    have hnotmem : z k (q j) = 0 := by
      by_contra hneq
      exact hdisj (hq j) hneq
    have hne : j.1 ≠ k.1 := by
      intro hval
      apply h
      exact Subtype.ext hval
    simp [z, hnotmem, hne]

end TailNear1CoverCore

end

end UniqueGames.ConstantRegime
