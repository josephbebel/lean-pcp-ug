import UniqueGames.ConstantRegime.Pinning.CoverCore.WitnessCoords

/-!
# ConstantRegime: `d = 4` local line theorem from disjoint supports

This file records a concrete sufficient condition for the unique-witness-coordinate theorem:
if the nonzero slice images of the remaining generators have pairwise disjoint supports, then one
can choose a witness coordinate from each support and obtain the one-line conclusion.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4Supp (dims : List ℕ) : AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorD4Supp (dims : List ℕ) : Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

/-- Support of a tensor in the concrete function model. -/
def tensorSupport {dims : List ℕ} (z : Tensor dims) : Set (Idx dims) :=
  {q | z q ≠ 0}

theorem F2_eq_one_of_ne_zero (a : F2) (ha : a ≠ 0) : a = 1 := by
  rcases zmod2_eq_zero_or_one a with h0 | h1
  · exact (ha h0).elim
  · exact h1

namespace TailNear1CoverCore

variable (C : TailNear1CoverCore 4)

theorem inter_sliceKer_le_span_singleton_of_coreGeneratorSplit_of_disjointSupport
    {n2 n3 n4 : ℕ}
    (GoodPrefix : D4GoodPrefixFamily)
    (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)})
    (i0 : Fin C.K)
    (hy0 :
      sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1
        (C.ysCore [n2, n3, n4] i0) = 0)
    (hnz :
      ∀ j : {j : Fin C.K // j ≠ i0},
        sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1
          (C.ysCore [n2, n3, n4] j.1) ≠ 0)
    (hDisj :
      ∀ j k : {j : Fin C.K // j ≠ i0},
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
    Submodule.span F2 ({C.ysCore [n2, n3, n4] i0} : Set (Tensor [n2, n3, n4])) := by
  classical
  let z : {j : Fin C.K // j ≠ i0} → Tensor [n3, n4] :=
    fun j => sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1 (C.ysCore [n2, n3, n4] j.1)
  have hSuppNonempty : ∀ j : {j : Fin C.K // j ≠ i0}, (tensorSupport (z j)).Nonempty := by
    intro j
    by_contra hEmpty
    apply hnz j
    ext q
    by_cases hq : z j q = 0
    · exact hq
    · exfalso
      exact hEmpty ⟨q, hq⟩
  choose q hq using hSuppNonempty
  have hy0mem :
      C.ysCore [n2, n3, n4] i0 ∈
        sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1 := by
    rw [sliceKer_eq_ker_sliceMap (n2 := n2) (n3 := n3) (n4 := n4) (p := p.1)]
    simpa [LinearMap.mem_ker] using hy0
  apply inter_sliceKer_le_span_singleton_of_coreGeneratorSplit_of_uniqueWitnessCoords
    (C := C) (GoodPrefix := GoodPrefix) (p := p) (i0 := i0) hy0mem (q := q)
  intro j k
  by_cases h : j = k
  · subst h
    simpa [z] using F2_eq_one_of_ne_zero (z j (q j)) (hq j)
  · have hdisj := Set.disjoint_left.mp (hDisj j k h)
    have hnotmem :
        z k (q j) = 0 := by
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
