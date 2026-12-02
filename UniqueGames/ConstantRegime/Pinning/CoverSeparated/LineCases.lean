import UniqueGames.ConstantRegime.Pinning.CoverSeparated.PairingExactDimension
import Mathlib.FieldTheory.Finiteness

/-!
# ConstantRegime: explicit one-line cases for separated `d = 4` cores

For separated generators with a linearly independent core family, the one-dimensional slice-kernel
cases split into two concrete regimes:

* one killed generator and no surviving relation;
* no killed generators and a one-dimensional lifted relation space.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

open scoped BigOperators

local instance instAddCommGroupTensorLineCases (dims : List ℕ) :
    AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorLineCases (dims : List ℕ) :
    Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

local instance instFintypeTensorLineCases (dims : List ℕ) :
    Fintype (Tensor dims) :=
  UniqueGames.instFintypeTensor (dims := dims)

local instance instDecidableEqTensorLineCases (dims : List ℕ) :
    DecidableEq (Tensor dims) :=
  UniqueGames.instDecidableEqTensor (dims := dims)

theorem exists_eq_span_singleton_of_finrank_eq_one
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (U : Submodule F2 V) [Module.Finite F2 U]
    (hU : Module.finrank F2 U = 1) :
    ∃ y : V, y ∈ U ∧ y ≠ 0 ∧ U = F2 ∙ y := by
  have hbot : U ≠ ⊥ := by
    intro hUbot
    have hzero :
        Module.finrank F2 U = 0 := by
      rw [hUbot]
      simp
    omega
  obtain ⟨y, hyU, hyne⟩ := U.ne_bot_iff.mp hbot
  have hy_sub_ne : (⟨y, hyU⟩ : U) ≠ 0 := by
    intro hy0
    exact hyne (congrArg Subtype.val hy0)
  have hle : U ≤ Submodule.span F2 ({y} : Set V) := by
    intro x hx
    obtain ⟨c, hc⟩ :=
      exists_smul_eq_of_finrank_eq_one (K := F2) (V := U) hU hy_sub_ne ⟨x, hx⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨c, ?_⟩
    exact congrArg Subtype.val hc
  have hge : Submodule.span F2 ({y} : Set V) ≤ U := by
    exact Submodule.span_le.mpr (by intro z hz; rcases hz with rfl; exact hyU)
  exact ⟨y, hyU, hyne, le_antisymm hle hge⟩

namespace TailNear1CoverCore

variable (C : TailNear1CoverCore 4)

theorem inter_sliceKer_eq_span_unique_killed_of_tensorConcat_pairing_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (i : Fin C.K)
    (hys :
      ∀ j : Fin C.K,
        C.ysCore [n2, n3, n4] j = tensorConcat [n2] [n3, n4] (head j) (tail j))
    (hLI : LinearIndependent F2 (C.ysCore [n2, n3, n4]))
    (hkill : pairingKilledFinset (C := C) head p = {i})
    (hrel :
      Module.finrank F2
        ↥(pairingTailRelationSubmodule
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p) = 0) :
    C.toTailForcingCore.Tcore [n2, n3, n4]
      ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p
      =
    F2 ∙ C.ysCore [n2, n3, n4] i := by
  let : AddCommGroup (Tensor [n2, n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4])
  let : Module F2 (Tensor [n2, n3, n4]) := UniqueGames.instModuleTensor (dims := [n2, n3, n4])
  let :
      Module.Finite F2
        ↥(pairingLiftedRelationSubmodule
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p) := by
    infer_instance
  have hrelLift :
      Module.finrank F2
        ↥(pairingLiftedRelationSubmodule
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p) = 0 := by
    rw [finrank_pairingLiftedRelationSubmodule_eq_finrank_relations_of_tensorConcat_pairing_of_linearIndependent
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (p := p) (head := head) (tail := tail) hLI]
    exact hrel
  let U :=
    pairingLiftedRelationSubmodule
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p
  let : Module.Finite F2 ↥U := by infer_instance
  have hrelLiftU : Module.finrank F2 ↥U = 0 := by
    simpa [U] using hrelLift
  have hrelBot : U = ⊥ := by
    exact
      (@Submodule.finrank_eq_zero
        F2
        (Tensor [n2, n3, n4])
        inferInstance
        (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
        (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
        inferInstance
        inferInstance
        inferInstance
        U
        inferInstance).mp hrelLiftU
  have hkillSpan :
      coreKilledSpan (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (pairingKilledFinset (C := C) head p)
        =
      F2 ∙ C.ysCore [n2, n3, n4] i := by
    rw [hkill]
    simp [TailNear1CoverCore.coreKilledSpan, GeneratorSplit.killedSpan]
  rw [inter_sliceKer_eq_coreKilledSpan_sup_pairingLiftedRelationSubmodule_of_tensorConcat_pairing
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (p := p) (head := head) (tail := tail) hys]
  change coreKilledSpan (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (pairingKilledFinset (C := C) head p) ⊔ U = F2 ∙ C.ysCore [n2, n3, n4] i
  rw [hkillSpan, hrelBot]
  exact sup_bot_eq _

theorem exists_unique_killed_line_eq_inter_sliceKer_of_tensorConcat_pairing_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ j : Fin C.K,
        C.ysCore [n2, n3, n4] j = tensorConcat [n2] [n3, n4] (head j) (tail j))
    (hLI : LinearIndependent F2 (C.ysCore [n2, n3, n4]))
    (hkill :
      (pairingKilledFinset (C := C) head p).card = 1)
    (hrel :
      Module.finrank F2
        ↥(pairingTailRelationSubmodule
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p) = 0) :
    ∃ i : Fin C.K,
      pairingKilledFinset (C := C) head p = {i} ∧
      C.toTailForcingCore.Tcore [n2, n3, n4]
        ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p
        =
      F2 ∙ C.ysCore [n2, n3, n4] i := by
  rcases Finset.card_eq_one.mp hkill with ⟨i, hi⟩
  refine ⟨i, hi, ?_⟩
  exact inter_sliceKer_eq_span_unique_killed_of_tensorConcat_pairing_of_linearIndependent
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (p := p) (head := head) (tail := tail)
    (i := i) hys hLI hi hrel

theorem exists_relation_line_eq_inter_sliceKer_of_tensorConcat_pairing_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ j : Fin C.K,
        C.ysCore [n2, n3, n4] j = tensorConcat [n2] [n3, n4] (head j) (tail j))
    (hLI : LinearIndependent F2 (C.ysCore [n2, n3, n4]))
    (hkill :
      (pairingKilledFinset (C := C) head p).card = 0)
    (hrel :
      Module.finrank F2
        ↥(pairingTailRelationSubmodule
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p) = 1) :
    ∃ ρ : Tensor [n2, n3, n4],
      ρ ∈ pairingLiftedRelationSubmodule
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p
      ∧ ρ ≠ 0
      ∧ C.toTailForcingCore.Tcore [n2, n3, n4]
          ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p
          =
        F2 ∙ ρ := by
  let : AddCommGroup (Tensor [n2, n3, n4]) := UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4])
  let : Module F2 (Tensor [n2, n3, n4]) := UniqueGames.instModuleTensor (dims := [n2, n3, n4])
  have hkill0 : pairingKilledFinset (C := C) head p = ∅ := Finset.card_eq_zero.mp hkill
  have hrelLift :
      Module.finrank F2
        ↥(pairingLiftedRelationSubmodule
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p) = 1 := by
    rw [finrank_pairingLiftedRelationSubmodule_eq_finrank_relations_of_tensorConcat_pairing_of_linearIndependent
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (p := p) (head := head) (tail := tail) hLI]
    exact hrel
  let U :=
    pairingLiftedRelationSubmodule
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p
  have hrelLiftU : Module.finrank F2 ↥U = 1 := by
    simpa [U] using hrelLift
  let : Module.Finite F2 ↥U := by infer_instance
  have hbot : U ≠ ⊥ := by
    intro hU
    rw [hU] at hrelLiftU
    simp at hrelLiftU
  obtain ⟨ρ, hρU, hρne, hUeq⟩ :=
    @exists_eq_span_singleton_of_finrank_eq_one
      (Tensor [n2, n3, n4])
      (instAddCommGroupTensorLineCases [n2, n3, n4])
      (instModuleTensorLineCases [n2, n3, n4])
      U
      inferInstance
      hrelLiftU
  refine ⟨ρ, hρU, hρne, ?_⟩
  rw [inter_sliceKer_eq_coreKilledSpan_sup_pairingLiftedRelationSubmodule_of_tensorConcat_pairing
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (p := p) (head := head) (tail := tail) hys]
  change coreKilledSpan (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (pairingKilledFinset (C := C) head p) ⊔ U = F2 ∙ ρ
  rw [hUeq]
  simp [TailNear1CoverCore.coreKilledSpan, GeneratorSplit.killedSpan, hkill0]

end TailNear1CoverCore

end
