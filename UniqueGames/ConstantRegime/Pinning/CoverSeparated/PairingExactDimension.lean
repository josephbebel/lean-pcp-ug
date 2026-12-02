import UniqueGames.ConstantRegime.Pinning.CoverSeparated.PairingRelations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# ConstantRegime: exact `d = 4` dimension formulas under independent core generators

For separated generators `ysCore i = q_i ⊗ t_i`, once the core generator family itself is
linearly independent, the exact kernel decomposition becomes a direct sum. This gives an exact
dimension formula for the local slice-kernel intersection in terms of:

* the number of zero-pairing generators, and
* the nullity of the surviving tail relation submodule.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4SeparatedExact (dims : List ℕ) :
    AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorD4SeparatedExact (dims : List ℕ) :
    Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

local instance instAddCommGroupTensorTripleD4SeparatedExact (n2 n3 n4 : ℕ) :
    AddCommGroup (Tensor [n2, n3, n4]) :=
  UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4])

local instance instModuleTensorTripleD4SeparatedExact (n2 n3 n4 : ℕ) :
    Module F2 (Tensor [n2, n3, n4]) :=
  UniqueGames.instModuleTensor (dims := [n2, n3, n4])

local instance instAddCommGroupTensorTailD4SeparatedExact (n3 n4 : ℕ) :
    AddCommGroup (Tensor [n3, n4]) :=
  UniqueGames.instAddCommGroupTensor (dims := [n3, n4])

local instance instModuleTensorTailD4SeparatedExact (n3 n4 : ℕ) :
    Module F2 (Tensor [n3, n4]) :=
  UniqueGames.instModuleTensor (dims := [n3, n4])

namespace TailNear1CoverCore

variable (C : TailNear1CoverCore 4)

lemma two_pow_le_two_iff {m : ℕ} : 2 ^ m ≤ 2 ↔ m ≤ 1 := by
  constructor
  · intro hm
    by_cases hge : 2 ≤ m
    · have hlt : 2 ^ 1 < 2 ^ m := Nat.pow_lt_pow_right (by decide) hge
      have : 2 < 2 ^ m := by simpa using hlt
      exact (False.elim ((not_lt_of_ge hm) this))
    · omega
  · intro hm
    exact pow_le_pow_right' (by decide : 1 ≤ (2 : ℕ)) hm

lemma two_pow_le_two_pow_iff {m n : ℕ} : 2 ^ m ≤ 2 ^ n ↔ m ≤ n := by
  constructor
  · intro hmn
    by_cases h : m ≤ n
    · exact h
    · have hgt : n < m := lt_of_not_ge h
      have hlt : 2 ^ n < 2 ^ m := Nat.pow_lt_pow_right (by decide) hgt
      exact False.elim ((not_lt_of_ge hmn) hlt)
  · intro hmn
    exact pow_le_pow_right' (by decide : 1 ≤ (2 : ℕ)) hmn

theorem coreKilledSpan_disjoint_pairingLiftedRelationSubmodule_of_tensorConcat_pairing_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (hLI : LinearIndependent F2 (C.ysCore [n2, n3, n4])) :
    Disjoint
      (coreKilledSpan
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (pairingKilledFinset (C := C) head p))
      (pairingLiftedRelationSubmodule
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p) := by
  let : AddCommGroup (Tensor [n2, n3, n4]) :=
    UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4])
  let : Module F2 (Tensor [n2, n3, n4]) :=
    UniqueGames.instModuleTensor (dims := [n2, n3, n4])
  let S := pairingKilledFinset (C := C) head p
  let ys := C.ysCore [n2, n3, n4]
  let restSpan : Submodule F2 (Tensor [n2, n3, n4]) :=
    @GeneratorSplit.restSpanFinset
      (Tensor [n2, n3, n4])
      (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
      (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
      C.K ys S
  have hrestEq :
      restSpan =
        Submodule.span F2 (ys '' {i : Fin C.K | i ∉ S}) := by
    have hset :
        Set.range (fun j : pairingRestIndex (C := C) head p => ys j.1) =
          ys '' {i : Fin C.K | i ∉ S} := by
      ext x
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨j.1, j.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    change
      Submodule.span F2 (Set.range (fun j : pairingRestIndex (C := C) head p => ys j.1)) =
        Submodule.span F2 (ys '' {i : Fin C.K | i ∉ S})
    exact congrArg (Submodule.span F2) hset
  have hdisjRest :
      Disjoint
        (@GeneratorSplit.killedSpan
          (Tensor [n2, n3, n4])
          (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
          (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
          C.K ys S)
        restSpan := by
    rw [hrestEq]
    change
      Disjoint
        (Submodule.span F2 (ys '' (↑S : Set (Fin C.K))))
        (Submodule.span F2 (ys '' {i : Fin C.K | i ∉ S}))
    exact
      hLI.disjoint_span_image
        (s := (↑S : Set (Fin C.K)))
        (t := {i : Fin C.K | i ∉ S})
        (by
          refine Set.disjoint_left.2 ?_
          intro i hiS hiRest
          exact hiRest hiS)
  have hLiftLe :
      pairingLiftedRelationSubmodule
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p
        ≤ restSpan := by
    intro x hx
    have hEqInf :
        pairingLiftedRelationSubmodule
            (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p
          =
        restSpan ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p := by
      change
        pairingLiftedRelationSubmodule
            (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p
          =
        (@GeneratorSplit.restSpanFinset
          (Tensor [n2, n3, n4])
          (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
          (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
          C.K ys S)
          ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p
      exact
        pairingLiftedRelationSubmodule_eq_restSpan_inf_sliceKer_of_tensorConcat_pairing
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
          (p := p) (head := head) (tail := tail) hys
    have hx' : x ∈ restSpan ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p := by
      rw [← hEqInf]
      exact hx
    exact hx'.1
  exact hdisjRest.mono_right hLiftLe

theorem finrank_coreKilledSpan_eq_card_pairingKilled_of_tensorConcat_pairing_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (hLI : LinearIndependent F2 (C.ysCore [n2, n3, n4])) :
    Module.finrank F2
      ↥(coreKilledSpan
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (pairingKilledFinset (C := C) head p))
      =
    (pairingKilledFinset (C := C) head p).card := by
  let : AddCommGroup (Tensor [n2, n3, n4]) :=
    UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4])
  let : Module F2 (Tensor [n2, n3, n4]) :=
    UniqueGames.instModuleTensor (dims := [n2, n3, n4])
  let S := pairingKilledFinset (C := C) head p
  let ys := C.ysCore [n2, n3, n4]
  let ysKilled : ↥S → Tensor [n2, n3, n4] := fun i => ys i
  have hKilledLI : LinearIndependent F2 ysKilled := by
    change LinearIndependent F2 (C.ysCore [n2, n3, n4] ∘ fun i : ↥S => (i : Fin C.K))
    exact hLI.comp (fun i : ↥S => (i : Fin C.K)) Subtype.val_injective
  have hset :
      Set.range ysKilled = ((↑S : Set (Fin C.K)).image ys) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  have hspan :
      Submodule.span F2 (Set.range ysKilled) =
        coreKilledSpan (C := C) (n2 := n2) (n3 := n3) (n4 := n4) S := by
    change
      Submodule.span F2 (Set.range ysKilled) =
        Submodule.span F2 (ys '' (↑S : Set (Fin C.K)))
    exact congrArg (Submodule.span F2) hset
  rw [← hspan]
  change Module.finrank F2 ↥(Submodule.span F2 (Set.range ysKilled)) = S.card
  simpa [Finset.card_attach] using finrank_span_eq_card hKilledLI

theorem finrank_pairingLiftedRelationSubmodule_eq_finrank_relations_of_tensorConcat_pairing_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hLI : LinearIndependent F2 (C.ysCore [n2, n3, n4])) :
    Module.finrank F2
      ↥(pairingLiftedRelationSubmodule
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p)
      =
    Module.finrank F2
      ↥(pairingTailRelationSubmodule
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p) := by
  let : AddCommGroup (Tensor [n2, n3, n4]) :=
    UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4])
  let : Module F2 (Tensor [n2, n3, n4]) :=
    UniqueGames.instModuleTensor (dims := [n2, n3, n4])
  let S := pairingKilledFinset (C := C) head p
  let ys := C.ysCore [n2, n3, n4]
  let restFamily : pairingRestIndex (C := C) head p → Tensor [n2, n3, n4] := fun j => ys j.1
  have hRestLI : LinearIndependent F2 restFamily := by
    change
      LinearIndependent F2
        (C.ysCore [n2, n3, n4] ∘ fun j : pairingRestIndex (C := C) head p => (j : Fin C.K))
    exact hLI.comp (fun j : pairingRestIndex (C := C) head p => (j : Fin C.K))
      Subtype.val_injective
  let restGen : (pairingRestIndex (C := C) head p → F2) →ₗ[F2] Tensor [n2, n3, n4] :=
    @GeneratorSplit.restGeneratorLinearCombination
      (Tensor [n2, n3, n4])
      (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
      (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
      C.K ys S
  have hInj : Function.Injective restGen := by
    change Function.Injective (Fintype.linearCombination F2 restFamily)
    exact hRestLI.fintypeLinearCombination_injective
  let rel :=
    pairingTailRelationSubmodule
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p
  let f : rel →ₗ[F2] Tensor [n2, n3, n4] := restGen.comp rel.subtype
  have hfin :
      Module.finrank F2 ↥(LinearMap.range f) = Module.finrank F2 ↥rel :=
    LinearMap.finrank_range_of_inj (by
      intro x y hxy
      apply Subtype.ext
      exact hInj hxy)
  have hrange : LinearMap.range f =
      pairingLiftedRelationSubmodule
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p := by
    ext x
    constructor
    · intro hx
      rcases hx with ⟨c, rfl⟩
      exact ⟨c, c.2, rfl⟩
    · intro hx
      rcases hx with ⟨c, hc, rfl⟩
      exact ⟨⟨c, hc⟩, rfl⟩
  simpa [f, rel] using hrange ▸ hfin

theorem finrank_inter_sliceKer_eq_card_pairingKilled_add_finrank_relations_of_tensorConcat_pairing_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (hLI : LinearIndependent F2 (C.ysCore [n2, n3, n4])) :
    Module.finrank F2
      ↥(C.toTailForcingCore.Tcore [n2, n3, n4]
        ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
      =
    (pairingKilledFinset (C := C) head p).card
      +
    Module.finrank F2
      ↥(pairingTailRelationSubmodule
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p) := by
  let : AddCommGroup (Tensor [n2, n3, n4]) :=
    UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4])
  let : Module F2 (Tensor [n2, n3, n4]) :=
    UniqueGames.instModuleTensor (dims := [n2, n3, n4])
  let killSpan : Submodule F2 (Tensor [n2, n3, n4]) :=
    coreKilledSpan
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (pairingKilledFinset (C := C) head p)
  let relLift : Submodule F2 (Tensor [n2, n3, n4]) :=
    pairingLiftedRelationSubmodule
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p
  have hEq :
      (C.toTailForcingCore.Tcore [n2, n3, n4]
        ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
        =
      killSpan ⊔ relLift := by
    change
      (C.toTailForcingCore.Tcore [n2, n3, n4]
        ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
        =
      coreKilledSpan
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (pairingKilledFinset (C := C) head p)
        ⊔
      pairingLiftedRelationSubmodule
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p
    exact
      inter_sliceKer_eq_coreKilledSpan_sup_pairingLiftedRelationSubmodule_of_tensorConcat_pairing
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (p := p) (head := head) (tail := tail) hys
  have hDisj : Disjoint killSpan relLift := by
    change
      Disjoint
        (coreKilledSpan
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
          (pairingKilledFinset (C := C) head p))
        (pairingLiftedRelationSubmodule
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p)
    exact
      coreKilledSpan_disjoint_pairingLiftedRelationSubmodule_of_tensorConcat_pairing_of_linearIndependent
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (p := p) (head := head) (tail := tail) hys hLI
  calc
    Module.finrank F2
      ↥(C.toTailForcingCore.Tcore [n2, n3, n4]
        ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
      = Module.finrank F2 ↥(killSpan ⊔ relLift) := by
          simpa using congrArg (fun U : Submodule F2 (Tensor [n2, n3, n4]) => Module.finrank F2 ↥U) hEq
    _ = Module.finrank F2 ↥killSpan + Module.finrank F2 ↥relLift := by
          have hsum :
              Module.finrank F2 ↥(killSpan ⊔ relLift) + Module.finrank F2 ↥(killSpan ⊓ relLift) =
                Module.finrank F2 ↥killSpan + Module.finrank F2 ↥relLift :=
            @Submodule.finrank_sup_add_finrank_inf_eq
              F2
              (Tensor [n2, n3, n4])
              inferInstance
              (UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4]))
              (UniqueGames.instModuleTensor (dims := [n2, n3, n4]))
              killSpan
              relLift
              _
              _
          rw [hDisj.eq_bot, finrank_bot] at hsum
          simpa using hsum
    _ = (pairingKilledFinset (C := C) head p).card
          + Module.finrank F2 ↥relLift := by
          have hkill :
              Module.finrank F2 ↥killSpan = (pairingKilledFinset (C := C) head p).card := by
            change
              Module.finrank F2
                  ↥(coreKilledSpan
                    (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
                    (pairingKilledFinset (C := C) head p))
                =
              (pairingKilledFinset (C := C) head p).card
            exact
              finrank_coreKilledSpan_eq_card_pairingKilled_of_tensorConcat_pairing_of_linearIndependent
                (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (p := p) (head := head) hLI
          rw [hkill]
    _ = (pairingKilledFinset (C := C) head p).card
          +
        Module.finrank F2
          ↥(pairingTailRelationSubmodule
            (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p) := by
          simpa [relLift] using
            congrArg (fun n => (pairingKilledFinset (C := C) head p).card + n)
              (finrank_pairingLiftedRelationSubmodule_eq_finrank_relations_of_tensorConcat_pairing_of_linearIndependent
                (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (p := p) (head := head) (tail := tail) hLI)

theorem card_inter_sliceKer_eq_pow_card_pairingKilled_add_finrank_relations_of_tensorConcat_pairing_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (hLI : LinearIndependent F2 (C.ysCore [n2, n3, n4])) :
    Nat.card
      ↥(C.toTailForcingCore.Tcore [n2, n3, n4]
        ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
      =
    2 ^
      ((pairingKilledFinset (C := C) head p).card
        +
      Module.finrank F2
        ↥(pairingTailRelationSubmodule
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p)) := by
  let U : Submodule F2 (Tensor [n2, n3, n4]) :=
    C.toTailForcingCore.Tcore [n2, n3, n4]
      ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p
  let : AddCommGroup ↥U := Submodule.addCommGroup U
  let : Module F2 ↥U := SubmoduleClass.module U
  let : Finite ↥U := by infer_instance
  let : Fintype ↥U := Fintype.ofFinite ↥U
  calc
    Nat.card ↥U = Nat.card F2 ^ Module.finrank F2 ↥U := by
      have hcard :
          Fintype.card ↥U = Fintype.card F2 ^ Module.finrank F2 ↥U := by
        exact
          @Module.card_eq_pow_finrank
            F2
            ↥U
            inferInstance
            (Submodule.addCommGroup U)
            (SubmoduleClass.module U)
            inferInstance
            inferInstance
      simpa [Nat.card_eq_fintype_card] using hcard
    _ =
        Nat.card F2 ^
          ((pairingKilledFinset (C := C) head p).card
            +
          Module.finrank F2
            ↥(pairingTailRelationSubmodule
              (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p)) := by
      congr 1
      simpa [U] using
        finrank_inter_sliceKer_eq_card_pairingKilled_add_finrank_relations_of_tensorConcat_pairing_of_linearIndependent
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
          (p := p) (head := head) (tail := tail) hys hLI
    _ =
        2 ^
          ((pairingKilledFinset (C := C) head p).card
            +
          Module.finrank F2
            ↥(pairingTailRelationSubmodule
              (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p)) := by
      simp [F2]

theorem card_inter_sliceKer_le_two_iff_card_pairingKilled_add_finrank_relations_le_one_of_tensorConcat_pairing_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (hLI : LinearIndependent F2 (C.ysCore [n2, n3, n4])) :
    Nat.card
      ↥(C.toTailForcingCore.Tcore [n2, n3, n4]
        ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
      ≤ 2
      ↔
    (pairingKilledFinset (C := C) head p).card
      +
    Module.finrank F2
      ↥(pairingTailRelationSubmodule
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p)
      ≤ 1 := by
  rw [card_inter_sliceKer_eq_pow_card_pairingKilled_add_finrank_relations_of_tensorConcat_pairing_of_linearIndependent
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (p := p) (head := head) (tail := tail) hys hLI]
  exact two_pow_le_two_iff

theorem card_inter_sliceKer_le_pow_iff_card_pairingKilled_add_finrank_relations_le_of_tensorConcat_pairing_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (m : ℕ)
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (hLI : LinearIndependent F2 (C.ysCore [n2, n3, n4])) :
    Nat.card
      ↥(C.toTailForcingCore.Tcore [n2, n3, n4]
        ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
      ≤ 2 ^ m
      ↔
    (pairingKilledFinset (C := C) head p).card
      +
    Module.finrank F2
      ↥(pairingTailRelationSubmodule
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p)
      ≤ m := by
  rw [card_inter_sliceKer_eq_pow_card_pairingKilled_add_finrank_relations_of_tensorConcat_pairing_of_linearIndependent
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (p := p) (head := head) (tail := tail) hys hLI]
  exact two_pow_le_two_pow_iff

lemma add_eq_one_iff_eq_one_zero_or_eq_zero_one {a b : ℕ} :
    a + b = 1 ↔ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
  omega

theorem finrank_inter_sliceKer_eq_one_iff_card_pairingKilled_add_finrank_relations_eq_one_of_tensorConcat_pairing_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (hLI : LinearIndependent F2 (C.ysCore [n2, n3, n4])) :
    Module.finrank F2
      ↥(C.toTailForcingCore.Tcore [n2, n3, n4]
        ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
      = 1
      ↔
    (pairingKilledFinset (C := C) head p).card
      +
    Module.finrank F2
      ↥(pairingTailRelationSubmodule
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p)
      = 1 := by
  rw [finrank_inter_sliceKer_eq_card_pairingKilled_add_finrank_relations_of_tensorConcat_pairing_of_linearIndependent
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (p := p) (head := head) (tail := tail) hys hLI]

theorem finrank_inter_sliceKer_eq_one_iff_one_killed_or_one_relation_of_tensorConcat_pairing_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (hLI : LinearIndependent F2 (C.ysCore [n2, n3, n4])) :
    Module.finrank F2
      ↥(C.toTailForcingCore.Tcore [n2, n3, n4]
        ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
      = 1
      ↔
    ((pairingKilledFinset (C := C) head p).card = 1
        ∧
      Module.finrank F2
        ↥(pairingTailRelationSubmodule
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p)
        = 0)
      ∨
    ((pairingKilledFinset (C := C) head p).card = 0
        ∧
      Module.finrank F2
        ↥(pairingTailRelationSubmodule
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p)
        = 1) := by
  rw [finrank_inter_sliceKer_eq_one_iff_card_pairingKilled_add_finrank_relations_eq_one_of_tensorConcat_pairing_of_linearIndependent
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (p := p) (head := head) (tail := tail) hys hLI]
  exact add_eq_one_iff_eq_one_zero_or_eq_zero_one

end TailNear1CoverCore

end

end UniqueGames.ConstantRegime
