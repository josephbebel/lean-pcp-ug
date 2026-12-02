import UniqueGames.ConstantRegime.Pinning.Near1.D4SliceCover
import UniqueGames.LinearAlgebraF2.GeneratorSplit.LeftInverse
import UniqueGames.LinearAlgebraF2.SubmoduleLineIntersection
import UniqueGames.ConstantRegime.Pinning.CoverCore.Basic

/-!
# ConstantRegime: local `d = 4` cardinality reduction from a split generating family

This file specializes the generic kernel/splitting lemmas from
`UniqueGames/LinearAlgebraF2/SubmoduleLineIntersection.lean` to the actual `d = 4` slice-kernel objects coming
from `TailNear1CoverCore`.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorLocalCard (dims : List ℕ) : AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instFintypeTensorLocalCard (dims : List ℕ) : Fintype (Tensor dims) :=
  UniqueGames.instFintypeTensor (dims := dims)

local instance instDecidableEqTensorLocalCard (dims : List ℕ) : DecidableEq (Tensor dims) :=
  UniqueGames.instDecidableEqTensor (dims := dims)

local instance instModuleTensorLocalCard (dims : List ℕ) : Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

namespace TailNear1CoverCore

variable (C : TailNear1CoverCore 4)

@[simp] theorem toTailForcingCore_Tcore_eq_span_range (dims : List ℕ) :
    C.toTailForcingCore.Tcore dims = Submodule.span F2 (Set.range (C.ysCore dims)) := by
  rfl

theorem inter_sliceKer_le_span_singleton_of_coreGeneratorSplit
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (i0 : Fin C.K)
    (hy0 :
      C.ysCore [n2, n3, n4] i0 ∈ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
    (hInj :
      Function.Injective
        (fun x :
          Submodule.span F2
            (Set.range fun j : {j : Fin C.K // j ≠ i0} => C.ysCore [n2, n3, n4] j.1) =>
            sliceMap (n3 := n3) (n4 := n4) (p := p) x)) :
    (C.toTailForcingCore.Tcore [n2, n3, n4]) ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p ≤
      Submodule.span F2 ({C.ysCore [n2, n3, n4] i0} : Set (Tensor [n2, n3, n4])) := by
  let : AddCommGroup (Tensor [n2, n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4])
  let : Module F2 (Tensor [n2, n3, n4]) := UniqueGames.instModuleTensor (dims := [n2, n3, n4])
  let : AddCommGroup (Tensor [n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n3, n4])
  let : Module F2 (Tensor [n3, n4]) := UniqueGames.instModuleTensor (dims := [n3, n4])
  have hy0' : sliceMap (n3 := n3) (n4 := n4) (p := p) (C.ysCore [n2, n3, n4] i0) = 0 := by
    rw [sliceKer_eq_ker_sliceMap (n3 := n3) (n4 := n4) (p := p)] at hy0
    simpa [LinearMap.mem_ker] using hy0
  have hT :
      C.toTailForcingCore.Tcore [n2, n3, n4] ≤
        Submodule.span F2 (Set.range (C.ysCore [n2, n3, n4])) := by
    exact le_rfl
  have hinter :
      (C.toTailForcingCore.Tcore [n2, n3, n4]) ⊓
          LinearMap.ker (sliceMap (n3 := n3) (n4 := n4) (p := p)) ≤
        Submodule.span F2 ({C.ysCore [n2, n3, n4] i0} : Set (Tensor [n2, n3, n4])) :=
    @inter_ker_le_span_singleton_of_generator_split
      (Tensor [n2, n3, n4]) (Tensor [n3, n4])
      (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
      (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
      (UniqueGames.instAddCommGroupTensor (dims := [n3, n4]))
      (UniqueGames.instModuleTensor (dims := [n3, n4]))
      (K := C.K)
      (T := C.toTailForcingCore.Tcore [n2, n3, n4])
      (L := sliceMap (n3 := n3) (n4 := n4) (p := p))
      (ys := C.ysCore [n2, n3, n4]) (i0 := i0) hT hy0' hInj
  change
    Submodule.span F2 (Set.range (C.ysCore [n2, n3, n4])) ⊓
        LinearMap.ker (sliceMap (n3 := n3) (n4 := n4) (p := p)) ≤
      Submodule.span F2 ({C.ysCore [n2, n3, n4] i0} : Set (Tensor [n2, n3, n4]))
  exact hinter

theorem inter_sliceKer_le_span_singleton_of_coreGeneratorSplit_goodPrefix
    {n2 n3 n4 : ℕ}
    (GoodPrefix : D4GoodPrefixFamily)
    (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)})
    (i0 : Fin C.K)
    (hy0 :
      C.ysCore [n2, n3, n4] i0 ∈ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1)
    (hInj :
      Function.Injective
        (fun x :
          Submodule.span F2
            (Set.range fun j : {j : Fin C.K // j ≠ i0} => C.ysCore [n2, n3, n4] j.1) =>
            sliceMap (n3 := n3) (n4 := n4) (p := p.1) x)) :
    (C.toTailForcingCore.Tcore [n2, n3, n4] ⊓
        sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1) ≤
      Submodule.span F2 ({C.ysCore [n2, n3, n4] i0} : Set (Tensor [n2, n3, n4])) := by
  exact inter_sliceKer_le_span_singleton_of_coreGeneratorSplit
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (p := p.1) (i0 := i0) hy0 hInj

theorem inter_sliceKer_le_span_singleton_of_coreGeneratorSplit_of_leftInverse
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (i0 : Fin C.K)
    (R : Tensor [n3, n4] →ₗ[F2] Tensor [n2, n3, n4])
    (hy0 :
      C.ysCore [n2, n3, n4] i0 ∈ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
    (hgen :
      ∀ j : GeneratorSplit.restIndex i0,
        R
            (sliceMap (n3 := n3) (n4 := n4) (p := p)
              (C.ysCore [n2, n3, n4] j.1)) =
          C.ysCore [n2, n3, n4] j.1) :
    (C.toTailForcingCore.Tcore [n2, n3, n4]) ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p ≤
      Submodule.span F2 ({C.ysCore [n2, n3, n4] i0} : Set (Tensor [n2, n3, n4])) := by
  let : AddCommGroup (Tensor [n2, n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4])
  let : Module F2 (Tensor [n2, n3, n4]) := UniqueGames.instModuleTensor (dims := [n2, n3, n4])
  let : AddCommGroup (Tensor [n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n3, n4])
  let : Module F2 (Tensor [n3, n4]) := UniqueGames.instModuleTensor (dims := [n3, n4])
  have hy0' : sliceMap (n3 := n3) (n4 := n4) (p := p) (C.ysCore [n2, n3, n4] i0) = 0 := by
    rw [sliceKer_eq_ker_sliceMap (n3 := n3) (n4 := n4) (p := p)] at hy0
    simp [LinearMap.mem_ker] at hy0
    exact hy0
  have hT :
      C.toTailForcingCore.Tcore [n2, n3, n4] ≤
        Submodule.span F2 (Set.range (C.ysCore [n2, n3, n4])) := by
    exact le_rfl
  have hinter :
      (C.toTailForcingCore.Tcore [n2, n3, n4]) ⊓
          LinearMap.ker (sliceMap (n3 := n3) (n4 := n4) (p := p)) ≤
        Submodule.span F2 ({C.ysCore [n2, n3, n4] i0} : Set (Tensor [n2, n3, n4])) :=
    @GeneratorSplit.inter_ker_le_span_singleton_of_generator_split_of_leftInverse
      (Tensor [n2, n3, n4]) (Tensor [n3, n4])
      (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
      (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
      (UniqueGames.instAddCommGroupTensor (dims := [n3, n4]))
      (UniqueGames.instModuleTensor (dims := [n3, n4]))
      (K := C.K)
      (T := C.toTailForcingCore.Tcore [n2, n3, n4])
      (L := sliceMap (n3 := n3) (n4 := n4) (p := p))
      (R := R)
      (ys := C.ysCore [n2, n3, n4]) (i0 := i0) hT hy0' hgen
  change
    Submodule.span F2 (Set.range (C.ysCore [n2, n3, n4])) ⊓
        LinearMap.ker (sliceMap (n3 := n3) (n4 := n4) (p := p)) ≤
      Submodule.span F2 ({C.ysCore [n2, n3, n4] i0} : Set (Tensor [n2, n3, n4]))
  exact hinter

theorem inter_sliceKer_le_span_singleton_of_coreGeneratorSplit_goodPrefix_of_leftInverse
    {n2 n3 n4 : ℕ}
    (GoodPrefix : D4GoodPrefixFamily)
    (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)})
    (i0 : Fin C.K)
    (R : Tensor [n3, n4] →ₗ[F2] Tensor [n2, n3, n4])
    (hy0 :
      C.ysCore [n2, n3, n4] i0 ∈ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1)
    (hgen :
      ∀ j : GeneratorSplit.restIndex i0,
        R
            (sliceMap (n3 := n3) (n4 := n4) (p := p.1)
              (C.ysCore [n2, n3, n4] j.1)) =
          C.ysCore [n2, n3, n4] j.1) :
    (C.toTailForcingCore.Tcore [n2, n3, n4] ⊓
        sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1) ≤
      Submodule.span F2 ({C.ysCore [n2, n3, n4] i0} : Set (Tensor [n2, n3, n4])) := by
  exact inter_sliceKer_le_span_singleton_of_coreGeneratorSplit_of_leftInverse
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (p := p.1) (i0 := i0) (R := R) hy0 hgen

theorem card_inter_sliceKer_le_two_of_coreGeneratorSplit
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (i0 : Fin C.K)
    (hy0 :
      C.ysCore [n2, n3, n4] i0 ∈ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
    (hInj :
      Function.Injective
        (fun x :
          Submodule.span F2
            (Set.range fun j : {j : Fin C.K // j ≠ i0} => C.ysCore [n2, n3, n4] j.1) =>
            sliceMap (n3 := n3) (n4 := n4) (p := p) x)) :
    Nat.card
      (↥((C.toTailForcingCore.Tcore [n2, n3, n4])
          ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)) ≤ 2 := by
  let : AddCommGroup (Tensor [n2, n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4])
  let : Module F2 (Tensor [n2, n3, n4]) := UniqueGames.instModuleTensor (dims := [n2, n3, n4])
  let : Fintype (Tensor [n2, n3, n4]) := UniqueGames.instFintypeTensor (dims := [n2, n3, n4])
  let : AddCommGroup (Tensor [n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n3, n4])
  let : Module F2 (Tensor [n3, n4]) := UniqueGames.instModuleTensor (dims := [n3, n4])
  have hy0' : sliceMap (n3 := n3) (n4 := n4) (p := p) (C.ysCore [n2, n3, n4] i0) = 0 := by
    rw [sliceKer_eq_ker_sliceMap (n3 := n3) (n4 := n4) (p := p)] at hy0
    simpa [LinearMap.mem_ker] using hy0
  have hT :
      C.toTailForcingCore.Tcore [n2, n3, n4] ≤
        Submodule.span F2 (Set.range (C.ysCore [n2, n3, n4])) := by
    exact le_rfl
  have hcard :
      Nat.card
        (↥((C.toTailForcingCore.Tcore [n2, n3, n4]) ⊓
          LinearMap.ker (sliceMap (n3 := n3) (n4 := n4) (p := p)))) ≤ 2 :=
    @card_inter_ker_le_two_of_generator_split
      (Tensor [n2, n3, n4]) (Tensor [n3, n4])
      (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
      (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
      (UniqueGames.instFintypeTensor (dims := [n2, n3, n4]))
      (UniqueGames.instAddCommGroupTensor (dims := [n3, n4]))
      (UniqueGames.instModuleTensor (dims := [n3, n4]))
      (K := C.K)
      (T := C.toTailForcingCore.Tcore [n2, n3, n4])
      (L := sliceMap (n3 := n3) (n4 := n4) (p := p))
      (ys := C.ysCore [n2, n3, n4]) (i0 := i0) hT hy0' hInj
  change
    Nat.card
        { x : Tensor [n2, n3, n4] //
          x ∈ Submodule.span F2 (Set.range (C.ysCore [n2, n3, n4])) ∧
            (sliceMap (n3 := n3) (n4 := n4) (p := p)) x = 0 } ≤ 2
  exact hcard

end TailNear1CoverCore

end

end UniqueGames.ConstantRegime
