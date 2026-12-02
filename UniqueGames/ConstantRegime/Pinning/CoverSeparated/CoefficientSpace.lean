import ForMathlib.LinearAlgebra.DisjointSum
import UniqueGames.ConstantRegime.Pinning.CoverSeparated.PairingExactDimension

/-!
# ConstantRegime: exact coefficient-space model for separated `d = 4` slice kernels

For a separated core `ysCore i = q_i ⊗ t_i`, once the core generators themselves are linearly
independent, the coefficient-space model for the local slice-kernel intersection is:

* free coefficients on the zero-pairing indices, and
* the tail-relation submodule on the surviving indices.

-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4SeparatedCoeff (dims : List ℕ) :
    AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorD4SeparatedCoeff (dims : List ℕ) :
    Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

local instance instAddCommGroupTensorTripleD4SeparatedCoeff (n2 n3 n4 : ℕ) :
    AddCommGroup (Tensor [n2, n3, n4]) :=
  UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4])

local instance instModuleTensorTripleD4SeparatedCoeff (n2 n3 n4 : ℕ) :
    Module F2 (Tensor [n2, n3, n4]) :=
  UniqueGames.instModuleTensor (dims := [n2, n3, n4])

local instance instAddCommGroupTensorTailD4SeparatedCoeff (n3 n4 : ℕ) :
    AddCommGroup (Tensor [n3, n4]) :=
  UniqueGames.instAddCommGroupTensor (dims := [n3, n4])

local instance instModuleTensorTailD4SeparatedCoeff (n3 n4 : ℕ) :
    Module F2 (Tensor [n3, n4]) :=
  UniqueGames.instModuleTensor (dims := [n3, n4])

namespace TailNear1CoverCore

variable (C : TailNear1CoverCore 4)

abbrev pairingKilledIndex
    {n2 : ℕ} (head : Fin C.K → Tensor [n2]) (p : Tensor [n2]) :=
  {i : Fin C.K // i ∈ pairingKilledFinset (C := C) head p}

abbrev pairingInterSliceKer
    {n2 n3 n4 : ℕ} (p : Tensor [n2]) : Submodule F2 (Tensor [n2, n3, n4]) :=
  C.toTailForcingCore.Tcore [n2, n3, n4]
    ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p

abbrev pairingCoeffRelationModel
    {n2 n3 n4 : ℕ}
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (p : Tensor [n2]) :=
  (pairingKilledIndex (C := C) head p → F2)
    ×
    ↥(pairingTailRelationSubmodule
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p)

noncomputable def pairingKilledLinearCombination
    {n2 n3 n4 : ℕ}
    (head : Fin C.K → Tensor [n2])
    (p : Tensor [n2]) :
    (pairingKilledIndex (C := C) head p → F2) →ₗ[F2] Tensor [n2, n3, n4] :=
  Fintype.linearCombination F2
    (fun i : pairingKilledIndex (C := C) head p => C.ysCore [n2, n3, n4] i.1)

theorem range_pairingKilledLinearCombination_eq_coreKilledSpan
    {n2 n3 n4 : ℕ}
    (head : Fin C.K → Tensor [n2])
    (p : Tensor [n2]) :
    LinearMap.range
        (pairingKilledLinearCombination
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head p)
      =
    coreKilledSpan
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (pairingKilledFinset (C := C) head p) := by
  let ys := C.ysCore [n2, n3, n4]
  let S := pairingKilledFinset (C := C) head p
  have hset :
      Set.range (fun i : pairingKilledIndex (C := C) head p => ys i.1) =
        ys '' (↑S : Set (Fin C.K)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.1, i.2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  rw [pairingKilledLinearCombination, Fintype.range_linearCombination]
  change Submodule.span F2 (Set.range (fun i : pairingKilledIndex (C := C) head p => ys i.1)) =
    Submodule.span F2 (ys '' (↑S : Set (Fin C.K)))
  exact congrArg (Submodule.span F2) hset

theorem pairingKilledLinearCombination_injective_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (head : Fin C.K → Tensor [n2])
    (p : Tensor [n2])
    (hLI : LinearIndependent F2 (C.ysCore [n2, n3, n4])) :
    Function.Injective
      (pairingKilledLinearCombination
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head p) := by
  have hKilledLI :
      LinearIndependent F2
        (fun i : pairingKilledIndex (C := C) head p => C.ysCore [n2, n3, n4] i.1) := by
    change LinearIndependent F2
      (C.ysCore [n2, n3, n4] ∘
        fun i : pairingKilledIndex (C := C) head p => (i : Fin C.K))
    exact
      hLI.comp
        (fun i : pairingKilledIndex (C := C) head p => (i : Fin C.K))
        Subtype.val_injective
  simpa [pairingKilledLinearCombination] using hKilledLI.fintypeLinearCombination_injective

noncomputable def pairingKilledCoeffLinearEquivCoreKilledSpan_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (head : Fin C.K → Tensor [n2])
    (p : Tensor [n2])
    (hLI : LinearIndependent F2 (C.ysCore [n2, n3, n4])) :
    (pairingKilledIndex (C := C) head p → F2) ≃ₗ[F2]
      coreKilledSpan
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (pairingKilledFinset (C := C) head p) := by
  let f₀ :=
    pairingKilledLinearCombination
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head p
  let f :
      (pairingKilledIndex (C := C) head p → F2) →ₗ[F2]
        coreKilledSpan
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
          (pairingKilledFinset (C := C) head p) :=
    LinearMap.codRestrict _ f₀ (by
      intro c
      rw [← range_pairingKilledLinearCombination_eq_coreKilledSpan
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (head := head) (p := p)]
      exact ⟨c, rfl⟩)
  refine LinearEquiv.ofBijective f ?_
  constructor
  · intro c d hcd
    apply pairingKilledLinearCombination_injective_of_linearIndependent
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (head := head) (p := p) hLI
    exact congrArg Subtype.val hcd
  · intro x
    have hx :
        ((x : Tensor [n2, n3, n4]) ∈
          LinearMap.range
            (pairingKilledLinearCombination
              (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head p)) := by
      rw [range_pairingKilledLinearCombination_eq_coreKilledSpan
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (head := head) (p := p)]
      exact x.2
    rcases hx with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    apply Subtype.ext
    exact hc

noncomputable def pairingRelationLinearEquivLiftedRelation_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (p : Tensor [n2])
    (hLI : LinearIndependent F2 (C.ysCore [n2, n3, n4])) :
    ↥(pairingTailRelationSubmodule
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p
      ) ≃ₗ[F2]
    ↥(pairingLiftedRelationSubmodule
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p) := by
  let S := pairingKilledFinset (C := C) head p
  let ys := C.ysCore [n2, n3, n4]
  let restFamily : pairingRestIndex (C := C) head p → Tensor [n2, n3, n4] :=
    fun j => ys j.1
  have hRestLI : LinearIndependent F2 restFamily := by
    change LinearIndependent F2
      (ys ∘ fun j : pairingRestIndex (C := C) head p => (j : Fin C.K))
    exact
      hLI.comp
        (fun j : pairingRestIndex (C := C) head p => (j : Fin C.K))
        Subtype.val_injective
  let restGen :
      (pairingRestIndex (C := C) head p → F2) →ₗ[F2] Tensor [n2, n3, n4] :=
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
  let f :
      rel →ₗ[F2]
        pairingLiftedRelationSubmodule
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p :=
    LinearMap.codRestrict _ (restGen.comp rel.subtype) (by
      intro c
      exact ⟨c.1, c.2, rfl⟩)
  refine LinearEquiv.ofBijective f ?_
  constructor
  · intro x y hxy
    apply Subtype.ext
    exact hInj (congrArg Subtype.val hxy)
  · intro x
    rcases x.2 with ⟨c, hc, hcx⟩
    refine ⟨⟨c, hc⟩, ?_⟩
    apply Subtype.ext
    exact hcx

noncomputable def coreKilledProdRelationLinearEquivInterSliceKer_of_tensorConcat_pairing_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (hLI : LinearIndependent F2 (C.ysCore [n2, n3, n4])) :
    (↥(coreKilledSpan
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (pairingKilledFinset (C := C) head p)
      ) ×
      ↥(pairingLiftedRelationSubmodule
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p))
      ≃ₗ[F2]
    ↥(pairingInterSliceKer (C := C) (n2 := n2) (n3 := n3) (n4 := n4) p) := by
  let S := coreKilledSpan (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
    (pairingKilledFinset (C := C) head p)
  let T := pairingLiftedRelationSubmodule (C := C) head tail p
  have hdis : Disjoint S T :=
    coreKilledSpan_disjoint_pairingLiftedRelationSubmodule_of_tensorConcat_pairing_of_linearIndependent
      (C := C) (p := p) (head := head) (tail := tail) hys hLI
  have hEq : S ⊔ T = pairingInterSliceKer (C := C) p :=
    (inter_sliceKer_eq_coreKilledSpan_sup_pairingLiftedRelationSubmodule_of_tensorConcat_pairing
      (C := C) (p := p) (head := head) (tail := tail) hys).symm
  exact (ForMathlib.prodEquivSupOfDisjoint S T hdis).trans (LinearEquiv.ofEq _ _ hEq)

noncomputable def interSliceKerLinearEquivPairingKilledCoeffProdRelations_of_tensorConcat_pairing_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (hLI : LinearIndependent F2 (C.ysCore [n2, n3, n4])) :
    ↥(pairingInterSliceKer (C := C) (n2 := n2) (n3 := n3) (n4 := n4) p)
      ≃ₗ[F2]
    pairingCoeffRelationModel (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p :=
  (coreKilledProdRelationLinearEquivInterSliceKer_of_tensorConcat_pairing_of_linearIndependent
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (p := p) (head := head) (tail := tail) hys hLI).symm.trans
    (LinearEquiv.prodCongr
      (pairingKilledCoeffLinearEquivCoreKilledSpan_of_linearIndependent
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (head := head) (p := p) hLI).symm
      (pairingRelationLinearEquivLiftedRelation_of_linearIndependent
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (head := head) (tail := tail) (p := p) hLI).symm)

theorem finrank_inter_sliceKer_eq_card_pairingKilled_add_finrank_relations_via_linearEquiv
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
  change Module.finrank F2
      ↥(pairingInterSliceKer (C := C) (n2 := n2) (n3 := n3) (n4 := n4) p)
      =
    (pairingKilledFinset (C := C) head p).card
      +
    Module.finrank F2
      ↥(pairingTailRelationSubmodule
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p)
  simpa [Module.finrank_pi] using
    (interSliceKerLinearEquivPairingKilledCoeffProdRelations_of_tensorConcat_pairing_of_linearIndependent
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (p := p) (head := head) (tail := tail) hys hLI).finrank_eq

end TailNear1CoverCore

end

end UniqueGames.ConstantRegime
