import UniqueGames.LinearAlgebraF2.GeneratorSplit.KilledSetRelations
import UniqueGames.ConstantRegime.Pinning.CoverSeparated.PairingLinearIndependent
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# ConstantRegime: exact `d = 4` kernel decomposition for separated generators

For a separated core `ysCore i = q_i ⊗ t_i`, the slice-kernel intersection splits into:

* the span of the zero-pairing generators, and
* the lifted relation space among the surviving tails.

This isolates the actual local invariant: the size of the killed set together with the dimension
of the surviving tail relation space.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4SeparatedRel (dims : List ℕ) :
    AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorD4SeparatedRel (dims : List ℕ) :
    Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

local instance instAddCommGroupTensorTripleD4SeparatedRel (n2 n3 n4 : ℕ) :
    AddCommGroup (Tensor [n2, n3, n4]) :=
  UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4])

local instance instModuleTensorTripleD4SeparatedRel (n2 n3 n4 : ℕ) :
    Module F2 (Tensor [n2, n3, n4]) :=
  UniqueGames.instModuleTensor (dims := [n2, n3, n4])

local instance instAddCommGroupTensorTailD4SeparatedRel (n3 n4 : ℕ) :
    AddCommGroup (Tensor [n3, n4]) :=
  UniqueGames.instAddCommGroupTensor (dims := [n3, n4])

local instance instModuleTensorTailD4SeparatedRel (n3 n4 : ℕ) :
    Module F2 (Tensor [n3, n4]) :=
  UniqueGames.instModuleTensor (dims := [n3, n4])

namespace TailNear1CoverCore

variable (C : TailNear1CoverCore 4)

noncomputable abbrev pairingRestIndex
    {n2 : ℕ} (head : Fin C.K → Tensor [n2]) (p : Tensor [n2]) :=
  GeneratorSplit.restFinsetIndex (pairingKilledFinset (C := C) head p)

noncomputable def pairingTailRelationSubmodule
    {n2 n3 n4 : ℕ}
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (p : Tensor [n2]) :
    Submodule F2 (pairingRestIndex (C := C) head p → F2) :=
  LinearMap.ker (Fintype.linearCombination F2
    (fun j : pairingRestIndex (C := C) head p => tail j.1))

noncomputable def pairingLiftedRelationSubmodule
    {n2 n3 n4 : ℕ}
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (p : Tensor [n2]) :
    Submodule F2 (Tensor [n2, n3, n4]) := by
  let : AddCommGroup (Tensor [n2, n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4])
  let : Module F2 (Tensor [n2, n3, n4]) := UniqueGames.instModuleTensor (dims := [n2, n3, n4])
  exact
    (pairingTailRelationSubmodule (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p).map
      (@GeneratorSplit.restGeneratorLinearCombination
        (Tensor [n2, n3, n4])
        (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
        (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
        (ys := C.ysCore [n2, n3, n4])
        (S := pairingKilledFinset (C := C) head p))

theorem comp_linearCombination_eq_linearCombination_image
    {α V W : Type*}
    [Fintype α]
    [AddCommGroup V] [Module F2 V]
    [AddCommGroup W] [Module F2 W]
    (L : V →ₗ[F2] W)
    (v : α → V) :
    L.comp (Fintype.linearCombination F2 v) =
      Fintype.linearCombination F2 (fun a => L (v a)) := by
  apply LinearMap.ext
  intro c
  change L ((Fintype.linearCombination F2 v) c) =
    (Fintype.linearCombination F2 (fun a => L (v a))) c
  rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply]
  simp [map_sum]

theorem sliceMap_comp_restGeneratorLinearCombination_eq_tailLinearCombination
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i)) :
    (sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p).comp
        (@GeneratorSplit.restGeneratorLinearCombination
          (Tensor [n2, n3, n4])
          (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
          (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
          (ys := C.ysCore [n2, n3, n4])
          (S := pairingKilledFinset (C := C) head p))
      =
    Fintype.linearCombination F2
      (fun j : pairingRestIndex (C := C) head p => tail j.1) := by
  let : AddCommGroup (Tensor [n2, n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4])
  let : Module F2 (Tensor [n2, n3, n4]) := UniqueGames.instModuleTensor (dims := [n2, n3, n4])
  let : AddCommGroup (Tensor [n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n3, n4])
  let : Module F2 (Tensor [n3, n4]) := UniqueGames.instModuleTensor (dims := [n3, n4])
  have hpair1 :
      ∀ j : pairingRestIndex (C := C) head p,
        tensorPairingDims [n2] (head j.1) p = 1 := by
    intro j
    rcases zmod2_eq_zero_or_one (tensorPairingDims [n2] (head j.1) p) with h0 | h1
    · exfalso
      exact j.2 ((mem_pairingKilledFinset (C := C) (head := head) (p := p) (i := j.1)).2 h0)
    · exact h1
  calc
    (sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p).comp
        (@GeneratorSplit.restGeneratorLinearCombination
          (Tensor [n2, n3, n4])
          (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
          (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
          (ys := C.ysCore [n2, n3, n4])
          (S := pairingKilledFinset (C := C) head p))
      =
      Fintype.linearCombination F2
        (fun j : pairingRestIndex (C := C) head p =>
          sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p (C.ysCore [n2, n3, n4] j.1)) := by
          exact
            @comp_linearCombination_eq_linearCombination_image
              (GeneratorSplit.restFinsetIndex (C.pairingKilledFinset head p))
              (Tensor [n2, n3, n4])
              (Tensor [n3, n4])
              inferInstance
              (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
              (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
              (UniqueGames.instAddCommGroupTensor (dims := [n3, n4]))
              (UniqueGames.instModuleTensor (dims := [n3, n4]))
              (sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p)
              (fun j => C.ysCore [n2, n3, n4] j.1)
    _ =
      Fintype.linearCombination F2
        (fun j : pairingRestIndex (C := C) head p => tail j.1) := by
          congr 1
          funext j
          rw [hys j.1]
          exact
            sliceMap_tensorConcat_eq_tail_of_pairing_one
              (n2 := n2) (n3 := n3) (n4 := n4) p (head j.1) (tail j.1) (hpair1 j)

theorem coreKilledSpan_le_inter_sliceKer_of_tensorConcat_pairing
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i)) :
    coreKilledSpan
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (pairingKilledFinset (C := C) head p)
      ≤
    (C.toTailForcingCore.Tcore [n2, n3, n4]
      ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p) := by
  let : AddCommGroup (Tensor [n2, n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4])
  let : Module F2 (Tensor [n2, n3, n4]) := UniqueGames.instModuleTensor (dims := [n2, n3, n4])
  let : AddCommGroup (Tensor [n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n3, n4])
  let : Module F2 (Tensor [n3, n4]) := UniqueGames.instModuleTensor (dims := [n3, n4])
  let S := pairingKilledFinset (C := C) head p
  refine le_inf ?_ ?_
  · show
      @GeneratorSplit.killedSpan
          (Tensor [n2, n3, n4])
          (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
          (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
          C.K
          (C.ysCore [n2, n3, n4])
          S
        ≤ C.toTailForcingCore.Tcore [n2, n3, n4]
    convert
      (@GeneratorSplit.killedSpan_le_span_range
        (Tensor [n2, n3, n4])
        (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
        (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
        C.K
        (C.ysCore [n2, n3, n4])
        S)
      using 1
    · simp [TailNear1CoverCore.Tcore, TailNear1CoverCore.toTailForcingCore]
  · rw [sliceKer_eq_ker_sliceMap]
    show
      @GeneratorSplit.killedSpan
          (Tensor [n2, n3, n4])
          (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
          (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
          C.K
          (C.ysCore [n2, n3, n4])
          S
        ≤ LinearMap.ker (sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p)
    exact
      (@GeneratorSplit.killedSpan_le_ker_of_forall
        (Tensor [n2, n3, n4]) (Tensor [n3, n4])
        (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
        (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
        (UniqueGames.instAddCommGroupTensor (dims := [n3, n4]))
        (UniqueGames.instModuleTensor (dims := [n3, n4]))
        C.K
        (sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p)
        (C.ysCore [n2, n3, n4])
        S
        (by
          intro i hi
          rw [hys i]
          exact sliceMap_tensorConcat_eq_zero_of_pairing_zero
            (n2 := n2) (n3 := n3) (n4 := n4) p (head i) (tail i)
            ((mem_pairingKilledFinset (C := C) (head := head) (p := p) (i := i)).1 hi)))

theorem pairingLiftedRelationSubmodule_le_inter_sliceKer_of_tensorConcat_pairing
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i)) :
    pairingLiftedRelationSubmodule
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p
      ≤
    (C.toTailForcingCore.Tcore [n2, n3, n4]
      ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p) := by
  let : AddCommGroup (Tensor [n2, n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4])
  let : Module F2 (Tensor [n2, n3, n4]) := UniqueGames.instModuleTensor (dims := [n2, n3, n4])
  let : AddCommGroup (Tensor [n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n3, n4])
  let : Module F2 (Tensor [n3, n4]) := UniqueGames.instModuleTensor (dims := [n3, n4])
  let S := pairingKilledFinset (C := C) head p
  let ys := C.ysCore [n2, n3, n4]
  let restGen : (pairingRestIndex (C := C) head p → F2) →ₗ[F2] Tensor [n2, n3, n4] :=
    @GeneratorSplit.restGeneratorLinearCombination
      (Tensor [n2, n3, n4])
      (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
      (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
      (ys := ys) (S := S)
  let restSpan : Submodule F2 (Tensor [n2, n3, n4]) :=
    @GeneratorSplit.restSpanFinset
      (Tensor [n2, n3, n4])
      (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
      (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
      C.K ys S
  intro x hx
  rcases hx with ⟨c, hc, rfl⟩
  refine ⟨?_, ?_⟩
  · change restGen c ∈ C.toTailForcingCore.Tcore [n2, n3, n4]
    have hmemRange : restGen c ∈ LinearMap.range restGen := ⟨c, rfl⟩
    have hrange : LinearMap.range restGen = restSpan := by
      unfold restGen restSpan
      exact
        @GeneratorSplit.range_restGeneratorLinearCombination
          (Tensor [n2, n3, n4])
          (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
          (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
          C.K ys S
    have hmemRest :
        restGen c ∈ restSpan := by
      rwa [← hrange]
    have hrestLe :
        restSpan ≤ Submodule.span F2 (Set.range ys) :=
      by
        unfold restSpan
        exact
          @GeneratorSplit.restSpanFinset_le_span_range
            (Tensor [n2, n3, n4])
            (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
            (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
            C.K ys S
    have hmemSpan : restGen c ∈ Submodule.span F2 (Set.range ys) :=
      hrestLe hmemRest
    simpa [ys, TailNear1CoverCore.Tcore, TailNear1CoverCore.toTailForcingCore] using hmemSpan
  · rw [sliceKer_eq_ker_sliceMap]
    change sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p (restGen c) = 0
    have hcomp :
        Fintype.linearCombination F2
            (fun j : pairingRestIndex (C := C) head p => tail j.1)
          =
        (sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p).comp restGen :=
      (sliceMap_comp_restGeneratorLinearCombination_eq_tailLinearCombination
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (p := p) (head := head) (tail := tail) hys).symm
    have hc0 :
        Fintype.linearCombination F2
          (fun j : pairingRestIndex (C := C) head p => tail j.1) c = 0 := by
      simpa [pairingTailRelationSubmodule, LinearMap.mem_ker] using hc
    change ((sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p).comp restGen) c = 0
    exact hcomp ▸ hc0

theorem coreKilledSpan_sup_pairingLiftedRelationSubmodule_le_inter_sliceKer_of_tensorConcat_pairing
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i)) :
    coreKilledSpan
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (pairingKilledFinset (C := C) head p)
      ⊔
    pairingLiftedRelationSubmodule
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p
      ≤
    (C.toTailForcingCore.Tcore [n2, n3, n4]
      ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p) := by
  rw [sup_le_iff]
  exact ⟨coreKilledSpan_le_inter_sliceKer_of_tensorConcat_pairing
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (p := p) (head := head) (tail := tail) hys,
    pairingLiftedRelationSubmodule_le_inter_sliceKer_of_tensorConcat_pairing
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (p := p) (head := head) (tail := tail) hys⟩

theorem pairingLiftedRelationSubmodule_eq_restSpan_inf_sliceKer_of_tensorConcat_pairing
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i)) :
    pairingLiftedRelationSubmodule
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p
      =
    (@GeneratorSplit.restSpanFinset
      (Tensor [n2, n3, n4])
      (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
      (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
      C.K
      (C.ysCore [n2, n3, n4])
      (pairingKilledFinset (C := C) head p))
      ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p := by
  let : AddCommGroup (Tensor [n2, n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4])
  let : Module F2 (Tensor [n2, n3, n4]) := UniqueGames.instModuleTensor (dims := [n2, n3, n4])
  let : AddCommGroup (Tensor [n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n3, n4])
  let : Module F2 (Tensor [n3, n4]) := UniqueGames.instModuleTensor (dims := [n3, n4])
  let S := pairingKilledFinset (C := C) head p
  let ys := C.ysCore [n2, n3, n4]
  let restGen : (pairingRestIndex (C := C) head p → F2) →ₗ[F2] Tensor [n2, n3, n4] :=
    @GeneratorSplit.restGeneratorLinearCombination
      (Tensor [n2, n3, n4])
      (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
      (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
      (ys := ys) (S := S)
  let restSpan : Submodule F2 (Tensor [n2, n3, n4]) :=
    @GeneratorSplit.restSpanFinset
      (Tensor [n2, n3, n4])
      (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
      (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
      C.K ys S
  have hcomp :
      Fintype.linearCombination F2
          (fun j : pairingRestIndex (C := C) head p => tail j.1)
        =
      (sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p).comp restGen :=
    (sliceMap_comp_restGeneratorLinearCombination_eq_tailLinearCombination
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (p := p) (head := head) (tail := tail) hys).symm
  have hrange : LinearMap.range restGen = restSpan := by
    unfold restGen restSpan
    exact
      @GeneratorSplit.range_restGeneratorLinearCombination
        (Tensor [n2, n3, n4])
        (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
        (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
        C.K ys S
  apply le_antisymm
  · intro x hx
    rcases hx with ⟨c, hc, rfl⟩
    refine ⟨?_, ?_⟩
    · have hrangeMem : restGen c ∈ LinearMap.range restGen := ⟨c, rfl⟩
      have hrestMem : restGen c ∈ restSpan := by
        rw [← hrange]
        exact hrangeMem
      change restGen c ∈ restSpan
      exact hrestMem
    · change restGen c ∈ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p
      rw [sliceKer_eq_ker_sliceMap, LinearMap.mem_ker]
      have hc0 :
          Fintype.linearCombination F2
            (fun j : pairingRestIndex (C := C) head p => tail j.1) c = 0 := by
        simpa [pairingTailRelationSubmodule, LinearMap.mem_ker] using hc
      change ((sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p).comp restGen) c = 0
      exact hcomp ▸ hc0
  · intro x hx
    rcases hx with ⟨hxRest, hxKer⟩
    have hxRest' : x ∈ restSpan := by
      exact hxRest
    rw [← hrange] at hxRest'
    rcases hxRest' with ⟨c, rfl⟩
    change ((sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p).comp restGen) c = 0 at hxKer
    have hc : c ∈ pairingTailRelationSubmodule
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p := by
      rw [pairingTailRelationSubmodule, LinearMap.mem_ker]
      exact hcomp.symm ▸ hxKer
    exact ⟨c, hc, rfl⟩

theorem inter_sliceKer_le_coreKilledSpan_sup_pairingLiftedRelationSubmodule_of_tensorConcat_pairing
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i)) :
    (C.toTailForcingCore.Tcore [n2, n3, n4]
      ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
      ≤
    coreKilledSpan
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (pairingKilledFinset (C := C) head p)
      ⊔
    pairingLiftedRelationSubmodule
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p := by
  let : AddCommGroup (Tensor [n2, n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4])
  let : Module F2 (Tensor [n2, n3, n4]) := UniqueGames.instModuleTensor (dims := [n2, n3, n4])
  let : AddCommGroup (Tensor [n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n3, n4])
  let : Module F2 (Tensor [n3, n4]) := UniqueGames.instModuleTensor (dims := [n3, n4])
  let S := pairingKilledFinset (C := C) head p
  let ys := C.ysCore [n2, n3, n4]
  let restSpan : Submodule F2 (Tensor [n2, n3, n4]) :=
    @GeneratorSplit.restSpanFinset
      (Tensor [n2, n3, n4])
      (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
      (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
      C.K ys S
  have hsplit :
      C.toTailForcingCore.Tcore [n2, n3, n4] =
        coreKilledSpan (C := C) (n2 := n2) (n3 := n3) (n4 := n4) S ⊔ restSpan := by
    change
      Submodule.span F2 (Set.range ys) =
        @GeneratorSplit.killedSpan
          (Tensor [n2, n3, n4])
          (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
          (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
          C.K ys S ⊔ restSpan
    unfold restSpan
    exact
      @GeneratorSplit.span_range_eq_sup_span_killed_span_rest
        (Tensor [n2, n3, n4])
        (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
        (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
        C.K ys S
  intro x hx
  have hxSup :
      x ∈ coreKilledSpan (C := C) (n2 := n2) (n3 := n3) (n4 := n4) S ⊔ restSpan := by
    rw [← hsplit]
    exact hx.1
  rcases Submodule.mem_sup.mp hxSup with ⟨u, hu, v, hv, rfl⟩
  have huKer :
      u ∈ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p := by
    exact
      (coreKilledSpan_le_inter_sliceKer_of_tensorConcat_pairing
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (p := p) (head := head) (tail := tail) hys hu).2
  have huvKer :
      u + v ∈ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p := hx.2
  have hvKer :
      v ∈ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p := by
    rw [sliceKer_eq_ker_sliceMap, LinearMap.mem_ker] at huvKer huKer ⊢
    have hsum : sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p u +
          sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p v = 0 := by
      simpa [LinearMap.map_add] using huvKer
    simpa [huKer] using hsum
  have hvLift :
      v ∈ pairingLiftedRelationSubmodule
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p := by
    have hvInf : v ∈ restSpan ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p :=
      ⟨hv, hvKer⟩
    have hEqLift :=
      pairingLiftedRelationSubmodule_eq_restSpan_inf_sliceKer_of_tensorConcat_pairing
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (p := p) (head := head) (tail := tail) hys
    change
      v ∈
        (@GeneratorSplit.restSpanFinset
          (Tensor [n2, n3, n4])
          (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
          (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
          C.K ys S)
          ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p at hvInf
    rw [← hEqLift] at hvInf
    exact hvInf
  exact Submodule.mem_sup.mpr ⟨u, hu, v, hvLift, rfl⟩

theorem inter_sliceKer_eq_coreKilledSpan_sup_pairingLiftedRelationSubmodule_of_tensorConcat_pairing
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i)) :
    (C.toTailForcingCore.Tcore [n2, n3, n4]
      ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
      =
    coreKilledSpan
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (pairingKilledFinset (C := C) head p)
      ⊔
    pairingLiftedRelationSubmodule
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p := by
  apply le_antisymm
  · exact
      inter_sliceKer_le_coreKilledSpan_sup_pairingLiftedRelationSubmodule_of_tensorConcat_pairing
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (p := p) (head := head) (tail := tail) hys
  · exact
      coreKilledSpan_sup_pairingLiftedRelationSubmodule_le_inter_sliceKer_of_tensorConcat_pairing
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (p := p) (head := head) (tail := tail) hys

theorem finrank_inter_sliceKer_le_card_pairingKilled_add_finrank_relations_of_tensorConcat_pairing
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i)) :
    Module.finrank F2
        ↥(C.toTailForcingCore.Tcore [n2, n3, n4]
          ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
      ≤
    (pairingKilledFinset (C := C) head p).card
      +
    Module.finrank F2
      ↥(pairingTailRelationSubmodule
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p) := by
  let : AddCommGroup (Tensor [n2, n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4])
  let : Module F2 (Tensor [n2, n3, n4]) := UniqueGames.instModuleTensor (dims := [n2, n3, n4])
  let : AddCommGroup (Tensor [n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n3, n4])
  let : Module F2 (Tensor [n3, n4]) := UniqueGames.instModuleTensor (dims := [n3, n4])
  let S := pairingKilledFinset (C := C) head p
  let ys := C.ysCore [n2, n3, n4]
  let rel :=
    pairingTailRelationSubmodule
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p
  let relLift :=
    pairingLiftedRelationSubmodule
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p
  let killSpan : Submodule F2 (Tensor [n2, n3, n4]) :=
    coreKilledSpan (C := C) (n2 := n2) (n3 := n3) (n4 := n4) S
  let restGen : (pairingRestIndex (C := C) head p → F2) →ₗ[F2] Tensor [n2, n3, n4] :=
    @GeneratorSplit.restGeneratorLinearCombination
      (Tensor [n2, n3, n4])
      (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
      (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
      (ys := ys) (S := S)
  have hEq :
      (C.toTailForcingCore.Tcore [n2, n3, n4]
        ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
        =
      killSpan ⊔ relLift := by
    change
      (C.toTailForcingCore.Tcore [n2, n3, n4]
        ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
        =
      coreKilledSpan (C := C) (n2 := n2) (n3 := n3) (n4 := n4) S
        ⊔
      pairingLiftedRelationSubmodule
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p
    exact
      inter_sliceKer_eq_coreKilledSpan_sup_pairingLiftedRelationSubmodule_of_tensorConcat_pairing
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (p := p) (head := head) (tail := tail) hys
  have hKilled :
      Module.finrank F2 ↥killSpan
        ≤ S.card := by
    have hImage : ((↑(S.image ys) : Set (Tensor [n2, n3, n4]))).finrank F2 ≤ (S.image ys).card := by
      simpa using (finrank_span_finset_le_card (R := F2) (s := S.image ys))
    have hImage' :
        Module.finrank F2 ↥(coreKilledSpan (C := C) (n2 := n2) (n3 := n3) (n4 := n4) S)
          ≤ (S.image ys).card := by
      have hset :
          (↑(S.image ys) : Set (Tensor [n2, n3, n4])) = ys '' (↑S : Set (Fin C.K)) := by
        ext x
        simp
      have hspan :
          Submodule.span F2 ((↑(S.image ys) : Set (Tensor [n2, n3, n4]))) =
            Submodule.span F2 (ys '' (↑S : Set (Fin C.K))) := by
        rw [hset]
      have hImageSet :
          Module.finrank F2 ↥(Submodule.span F2 (ys '' (↑S : Set (Fin C.K))))
            ≤ (S.image ys).card := by
        rw [← hspan]
        exact hImage
      change
        Module.finrank F2 ↥(Submodule.span F2 (ys '' (↑S : Set (Fin C.K))))
          ≤ (S.image ys).card
      exact hImageSet
    have hCard : (S.image ys).card ≤ S.card := Finset.card_image_le
    exact hImage'.trans hCard
  have hRelLift :
      Module.finrank F2 ↥relLift ≤ Module.finrank F2 ↥rel := by
    change Module.finrank F2 ↥(Submodule.map restGen rel) ≤ Module.finrank F2 ↥rel
    exact Submodule.finrank_map_le (f := restGen) (p := rel)
  calc
    Module.finrank F2
        ↥(C.toTailForcingCore.Tcore [n2, n3, n4]
          ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
      = Module.finrank F2 ↥(killSpan ⊔ relLift) := by
        simpa using congrArg (fun U : Submodule F2 (Tensor [n2, n3, n4]) => Module.finrank F2 ↥U) hEq
    _ ≤ Module.finrank F2 ↥killSpan
          + Module.finrank F2 ↥relLift := by
        have hsum :
            Module.finrank F2 ↥(killSpan ⊔ relLift)
              + Module.finrank F2 ↥(killSpan ⊓ relLift)
              =
            Module.finrank F2 ↥killSpan + Module.finrank F2 ↥relLift :=
          @Submodule.finrank_sup_add_finrank_inf_eq
            F2
            (Tensor [n2, n3, n4])
            (inferInstance : DivisionRing F2)
            (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
            (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
            killSpan
            relLift
            _
            _
        calc
          Module.finrank F2 ↥(killSpan ⊔ relLift)
            ≤ Module.finrank F2 ↥(killSpan ⊔ relLift)
              + Module.finrank F2 ↥(killSpan ⊓ relLift) := Nat.le_add_right _ _
          _ = Module.finrank F2 ↥killSpan + Module.finrank F2 ↥relLift := hsum
    _ ≤ S.card + Module.finrank F2 ↥rel := by
        gcongr

end TailNear1CoverCore

end

end UniqueGames.ConstantRegime
