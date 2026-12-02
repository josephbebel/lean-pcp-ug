import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Extending an independent family to a basis with prescribed index

Two linear-algebra facts used in the proof of Lemma A.3 of Khot–Minzer–Safra
(ECCC TR18-006): a linearly independent family whose span is disjoint from a subspace `S` has at
most `finrank R - finrank S` members (`privateFamily_card_add_finrank_le`), and a finite
independent family indexed by `activeIdx` extends to a basis indexed by `activeIdx ⊕ restIdx`,
keeping the given vectors on `activeIdx`, whenever the two index types have total cardinality
`finrank Q` (`exists_basis_extending_active`).
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace FinePartition

open Module

universe u v x y

variable {K : Type u} {Q : Type v}
variable [DivisionRing K] [AddCommGroup Q] [Module K Q]

/-- A linearly independent family whose span is disjoint from `S` satisfies
`card + finrank S ≤ finrank R`. -/
theorem privateFamily_card_add_finrank_le
    {R : Type x} [AddCommGroup R] [Module K R] [FiniteDimensional K R]
    {privateIdx : Type y} {S : Submodule K R}
    {privateFamily : privateIdx → R}
    (hli : LinearIndependent K privateFamily)
    (hdis : Disjoint (Submodule.span K (Set.range privateFamily)) S) :
    Nat.card privateIdx + finrank K ↥S ≤ finrank K R := by
  classical
  have : Finite privateIdx := hli.finite
  have : Fintype privateIdx := Fintype.ofFinite privateIdx
  have hcard : finrank K ↥(Submodule.span K (Set.range privateFamily)) =
      Nat.card privateIdx := by
    rw [finrank_span_eq_card hli, Nat.card_eq_fintype_card]
  have hsup : finrank K ↥(Submodule.span K (Set.range privateFamily) ⊔ S) +
      finrank K ↥(Submodule.span K (Set.range privateFamily) ⊓ S) =
      finrank K ↥(Submodule.span K (Set.range privateFamily)) + finrank K ↥S :=
    Submodule.finrank_sup_add_finrank_inf_eq _ _
  rw [hdis.eq_bot, finrank_bot, Nat.add_zero, hcard] at hsup
  have hle : finrank K ↥(Submodule.span K (Set.range privateFamily) ⊔ S) ≤
      finrank K R :=
    Submodule.finrank_le _
  omega

/-- A finite independent active family extends to a basis indexed by
`activeIdx ⊕ restIdx` whenever those indices have the ambient dimension.  The
basis agrees pointwise with the original family on every active index. -/
theorem exists_basis_extending_active
    [FiniteDimensional K Q]
    {activeIdx : Type x} {restIdx : Type y}
    [Fintype activeIdx] [Fintype restIdx]
    (active : activeIdx → Q)
    (hactive : LinearIndependent K active)
    (hcard : Fintype.card activeIdx + Fintype.card restIdx =
      Module.finrank K Q) :
    ∃ basis : Module.Basis (activeIdx ⊕ restIdx) K Q,
      ∀ i : activeIdx, basis (Sum.inl i) = active i := by
  let activeSpan := Submodule.span K (Set.range active)
  obtain ⟨complement, hcomplement⟩ := Submodule.exists_isCompl activeSpan
  let complementBasis := Module.Basis.ofVectorSpace K complement
  have : Fintype (Module.Basis.ofVectorSpaceIndex K complement) :=
    FiniteDimensional.fintypeBasisIndex complementBasis
  let complementFamily : Module.Basis.ofVectorSpaceIndex K complement → Q :=
    fun j => ((complementBasis j : complement) : Q)
  have hcomplementIndependent : LinearIndependent K complementFamily :=
    complementBasis.linearIndependent.map' complement.subtype (Submodule.ker_subtype _)
  have hcomplementSpan :
      Submodule.span K (Set.range complementFamily) = complement := by
    have hrange : Set.range complementFamily =
        complement.subtype '' Set.range complementBasis := by
      rw [← Set.range_comp]
      rfl
    rw [hrange, ← Submodule.map_span, complementBasis.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  let fullFamily : (activeIdx ⊕ Module.Basis.ofVectorSpaceIndex K complement) → Q :=
    Sum.elim active complementFamily
  have hfullIndependent : LinearIndependent K fullFamily := by
    apply LinearIndependent.sum_type hactive hcomplementIndependent
    rw [show Submodule.span K (Set.range active) = activeSpan from rfl,
      hcomplementSpan]
    exact hcomplement.disjoint
  have hfullSpan : Submodule.span K (Set.range fullFamily) = ⊤ := by
    rw [Set.Sum.elim_range, Submodule.span_union,
      show Submodule.span K (Set.range active) = activeSpan from rfl,
      hcomplementSpan]
    exact hcomplement.sup_eq_top
  let basis0 : Module.Basis
      (activeIdx ⊕ Module.Basis.ofVectorSpaceIndex K complement) K Q :=
    Module.Basis.mk hfullIndependent (by rw [hfullSpan])
  have hcard0 : Fintype.card
      (activeIdx ⊕ Module.Basis.ofVectorSpaceIndex K complement) =
      Module.finrank K Q :=
    (Module.finrank_eq_card_basis basis0).symm
  have hcardRest : Fintype.card restIdx =
      Fintype.card (Module.Basis.ofVectorSpaceIndex K complement) := by
    simp only [Fintype.card_sum] at hcard0
    omega
  let eRest : restIdx ≃ Module.Basis.ofVectorSpaceIndex K complement :=
    Fintype.equivOfCardEq hcardRest
  let eIndex : (activeIdx ⊕ restIdx) ≃
      (activeIdx ⊕ Module.Basis.ofVectorSpaceIndex K complement) :=
    Equiv.sumCongr (Equiv.refl activeIdx) eRest
  let basis : Module.Basis (activeIdx ⊕ restIdx) K Q :=
    basis0.reindex eIndex.symm
  refine ⟨basis, ?_⟩
  intro i
  simp only [basis, Module.Basis.reindex_apply, Equiv.symm_symm, eIndex, basis0,
    Module.Basis.mk_apply, fullFamily]
  rfl

end FinePartition
end Grassmann.Pseudorandom
