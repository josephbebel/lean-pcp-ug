import Grassmann.Pseudorandom.FinePartition.Descent.BasisCompletion
import Grassmann.Pseudorandom.FinePartition.Partition

/-!
# Matched basis extension for the Lemma A.3 `q`-tail

In the second iterative process of the proof of Lemma A.3 (Appendix A of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion*, ECCC TR18-006), each round
adds a block `B_k = {q_j + σ(p_{Δ[k+1:m]}) | j ∈ Δ_k}` of new `q` pivots that are not in the
`q`-projection of the remaining space. This file proves the ambient-basis step for such a block,
the `Q`-private block. It retains all residual `Δ_{[2:m]}` (`deltaTail`), `Ω₁` and `Ω₂`
coordinates, adjoins the new independent `Q`-private pivots, and completes that family to a
basis without changing any of those coordinates (`exists_semanticTailBasis`).
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace FinePartition

open Module

universe u v w

variable {K : Type u} {P : Type v} {Q : Type w}
variable [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]

/-- The span of `p`-coordinates available to correct an earlier Lemma A.3 `q`-tail pivot: the
later tail blocks `Δ_{[2:m]}` followed by the two terminal blocks `Ω₁, Ω₂`. -/
def laterPSpan
    [FiniteDimensional K (P × Q)]
    {hPQ : finrank K P = finrank K Q} {W : Submodule K (P × Q)}
    (H : TriangularPartition hPQ W) : Submodule K P :=
  Submodule.span K (Set.range
    (fun s : H.deltaTail ⊕ (H.omega1 ⊕ H.omega2) =>
      H.pBasis (H.partition.symm
        (Sum.elim
          (fun j => Sum.inl (Sum.inl (Sum.inr j)))
          (Sum.elim
            (fun o => Sum.inl (Sum.inr o))
            (fun o => Sum.inr o)) s))))

/-- The proposition that `laterPSpan H` covers the `Q`-projection of `W` under `e`: every `p`
with `e p` in the `Q`-projection of `W` lies in `laterPSpan H`, so it can be used to correct an
earlier `q`-tail pivot. -/
def laterPCoversQProjection
    [FiniteDimensional K (P × Q)]
    {hPQ : finrank K P = finrank K Q} {W : Submodule K (P × Q)}
    (e : P ≃ₗ[K] Q) (H : TriangularPartition hPQ W) : Prop :=
  ∀ p, e p ∈ W.map (LinearMap.snd K P Q) → p ∈ laterPSpan H

/-- The five Lemma A.3 blocks `Δ₀, Δ₁, Δ_{[2:m]}, Ω₁, Ω₂` partition one ambient basis. -/
theorem TriangularPartition.card_partition
    [FiniteDimensional K (P × Q)]
    {hPQ : finrank K P = finrank K Q} {W : Submodule K (P × Q)}
    (H : TriangularPartition hPQ W) :
    finrank K P = Nat.card H.delta0 + Nat.card H.delta1 +
      Nat.card H.deltaTail + Nat.card H.omega1 + Nat.card H.omega2 := by
  classical
  have : FiniteDimensional K P :=
    FiniteDimensional.of_injective
      (LinearMap.inl K P Q) LinearMap.inl_injective
  have : Fintype
      (((((H.delta0 ⊕ H.delta1) ⊕ H.deltaTail) ⊕ H.omega1) ⊕
        H.omega2)) := Fintype.ofEquiv _ H.partition
  have : Fintype H.delta0 :=
    Fintype.ofInjective
      (fun i => H.partition.symm
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  have : Fintype H.delta1 :=
    Fintype.ofInjective
      (fun i => H.partition.symm
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  have : Fintype H.deltaTail :=
    Fintype.ofInjective
      (fun i => H.partition.symm (Sum.inl (Sum.inl (Sum.inr i))))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  have : Fintype H.omega1 :=
    Fintype.ofInjective
      (fun o => H.partition.symm (Sum.inl (Sum.inr o)))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  have : Fintype H.omega2 :=
    Fintype.ofInjective (fun o => H.partition.symm (Sum.inr o))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  have hcard : finrank K P = Fintype.card H.ι :=
    finrank_eq_card_basis H.pBasis
  have hpart : Nat.card H.ι = Nat.card
      (((((H.delta0 ⊕ H.delta1) ⊕ H.deltaTail) ⊕ H.omega1) ⊕
        H.omega2)) := Nat.card_congr H.partition
  rw [hcard, ← Nat.card_eq_fintype_card, hpart, Nat.card_sum,
    Nat.card_sum, Nat.card_sum, Nat.card_sum]

/-- A retained family inside the residual `Q`-projection remains independent
after adjoining a `Q`-private family whose span is disjoint from that projection. -/
theorem retainedPrivate_linearIndependent
    {retainedIdx privateIdx : Type*} (S : Submodule K Q)
    (retained : retainedIdx → Q) (privateFamily : privateIdx → Q)
    (hretained : LinearIndependent K retained)
    (hprivate : LinearIndependent K privateFamily)
    (hretainedMem : ∀ i, retained i ∈ S)
    (hdisjoint : Disjoint (Submodule.span K (Set.range privateFamily)) S) :
    LinearIndependent K (Sum.elim retained privateFamily) := by
  have hretainedSpan : Submodule.span K (Set.range retained) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hretainedMem i
  apply LinearIndependent.sum_type hretained hprivate
  exact Disjoint.mono_left hretainedSpan hdisjoint.symm

/-- Complete the `q`-tail coordinates to one ambient basis.  The output
basis agrees with the residual basis on the residual tail block and both terminal blocks,
and agrees with the new `Q`-private family on the new tail block. -/
theorem exists_semanticTailBasis
    [FiniteDimensional K (P × Q)]
    {hPQ : finrank K P = finrank K Q} {W' : Submodule K (P × Q)}
    (H : TriangularPartition hPQ W') (hsemantic : terminalQSemantic H)
    {privateIdx delta0New : Type (max v w)} [Fintype delta0New]
    (privateFamily : privateIdx → Q)
    (hprivate : LinearIndependent K privateFamily)
    (hdisjoint :
      Disjoint (Submodule.span K (Set.range privateFamily))
        (W'.map (LinearMap.snd K P Q)))
    (partition : H.ι ≃
      ((((delta0New ⊕ H.delta1) ⊕ (H.deltaTail ⊕ privateIdx)) ⊕ H.omega1) ⊕
        H.omega2)) :
    ∃ qBasis : Module.Basis H.ι K Q,
      (∀ j : H.deltaTail,
        qBasis (partition.symm
            (Sum.inl (Sum.inl (Sum.inr (Sum.inl j))))) =
          H.qBasis (H.partition.symm
            (Sum.inl (Sum.inl (Sum.inr j))))) ∧
      (∀ i : privateIdx,
        qBasis (partition.symm
            (Sum.inl (Sum.inl (Sum.inr (Sum.inr i))))) =
          privateFamily i) ∧
      (∀ o : H.omega1,
        qBasis (partition.symm (Sum.inl (Sum.inr o))) =
          H.qBasis (H.partition.symm (Sum.inl (Sum.inr o)))) ∧
      (∀ o : H.omega2,
        qBasis (partition.symm (Sum.inr o)) =
          H.qBasis (H.partition.symm (Sum.inr o))) := by
  classical
  have : FiniteDimensional K P :=
    FiniteDimensional.of_injective (LinearMap.inl K P Q) LinearMap.inl_injective
  have : FiniteDimensional K Q :=
    FiniteDimensional.of_injective (LinearMap.inr K P Q) LinearMap.inr_injective
  have : Finite privateIdx := hprivate.finite
  have : Fintype privateIdx := Fintype.ofFinite privateIdx
  have : Fintype H.delta1 :=
    Fintype.ofInjective
      (fun i => H.partition.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  have : Fintype H.deltaTail :=
    Fintype.ofInjective
      (fun i => H.partition.symm (Sum.inl (Sum.inl (Sum.inr i))))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  have : Fintype H.omega1 :=
    Fintype.ofInjective (fun o => H.partition.symm (Sum.inl (Sum.inr o)))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  have : Fintype H.omega2 :=
    Fintype.ofInjective (fun o => H.partition.symm (Sum.inr o))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  let retainedIdx : Type (max v w) :=
    (H.deltaTail ⊕ H.omega1) ⊕ H.omega2
  let retained : retainedIdx → Q := fun s =>
    H.qBasis (H.partition.symm (match s with
      | Sum.inl (Sum.inl j) => Sum.inl (Sum.inl (Sum.inr j))
      | Sum.inl (Sum.inr o) => Sum.inl (Sum.inr o)
      | Sum.inr o => Sum.inr o))
  have hretainedIndependent : LinearIndependent K retained := by
    apply H.qBasis.linearIndependent.comp
    intro a b hab
    have hab' := H.partition.symm.injective hab
    rcases a with (j | o) | o <;> rcases b with (j' | o') | o' <;>
      cases hab' <;> rfl
  have hretainedMem : ∀ s, retained s ∈ W'.map (LinearMap.snd K P Q) := by
    intro s
    rcases s with (j | o) | o
    · refine ⟨(H.wBasis (Sum.inl (Sum.inl (Sum.inr j))) : ↥W'),
        (H.wBasis _).2, ?_⟩
      exact H.a9_snd j
    · exact hsemantic.1 o
    · refine ⟨(H.wBasis (Sum.inr o) : ↥W'), (H.wBasis _).2, ?_⟩
      exact H.a11_snd o
  have hsumIndependent :
      LinearIndependent K (Sum.elim retained privateFamily) :=
    retainedPrivate_linearIndependent
      (W'.map (LinearMap.snd K P Q)) retained privateFamily
        hretainedIndependent hprivate hretainedMem hdisjoint
  let activeIdx : Type (max v w) :=
    ((H.deltaTail ⊕ privateIdx) ⊕ H.omega1) ⊕ H.omega2
  let activeReindex : activeIdx ≃ retainedIdx ⊕ privateIdx :=
  { toFun := fun s => match s with
      | Sum.inl (Sum.inl (Sum.inl j)) => Sum.inl (Sum.inl (Sum.inl j))
      | Sum.inl (Sum.inl (Sum.inr i)) => Sum.inr i
      | Sum.inl (Sum.inr o) => Sum.inl (Sum.inl (Sum.inr o))
      | Sum.inr o => Sum.inl (Sum.inr o)
    invFun := fun s => match s with
      | Sum.inl (Sum.inl (Sum.inl j)) => Sum.inl (Sum.inl (Sum.inl j))
      | Sum.inl (Sum.inl (Sum.inr o)) => Sum.inl (Sum.inr o)
      | Sum.inl (Sum.inr o) => Sum.inr o
      | Sum.inr i => Sum.inl (Sum.inl (Sum.inr i))
    left_inv := by rintro (((_ | _) | _) | _) <;> rfl
    right_inv := by rintro ((((_ | _) | _) | _)) <;> rfl }
  let active : activeIdx → Q :=
    Sum.elim retained privateFamily ∘ activeReindex
  have hactive : LinearIndependent K active :=
    hsumIndependent.comp activeReindex activeReindex.injective
  let restIdx : Type (max v w) := delta0New ⊕ H.delta1
  let split :
      ((((delta0New ⊕ H.delta1) ⊕ (H.deltaTail ⊕ privateIdx)) ⊕ H.omega1) ⊕
          H.omega2) ≃ activeIdx ⊕ restIdx :=
  { toFun := fun s => match s with
      | Sum.inl (Sum.inl (Sum.inl r)) => Sum.inr r
      | Sum.inl (Sum.inl (Sum.inr j)) => Sum.inl (Sum.inl (Sum.inl j))
      | Sum.inl (Sum.inr o) => Sum.inl (Sum.inl (Sum.inr o))
      | Sum.inr o => Sum.inl (Sum.inr o)
    invFun := fun s => match s with
      | Sum.inl (Sum.inl (Sum.inl j)) => Sum.inl (Sum.inl (Sum.inr j))
      | Sum.inl (Sum.inl (Sum.inr o)) => Sum.inl (Sum.inr o)
      | Sum.inl (Sum.inr o) => Sum.inr o
      | Sum.inr r => Sum.inl (Sum.inl (Sum.inl r))
    left_inv := by rintro ((((_ | _) | _) | _)) <;> rfl
    right_inv := by rintro ((((_ | _) | _) | _)) <;> rfl }
  have : Fintype retainedIdx := inferInstance
  have : Fintype activeIdx := inferInstance
  have : Fintype restIdx := inferInstance
  have hcard : Fintype.card activeIdx + Fintype.card restIdx = finrank K Q := by
    have hsplit := Fintype.card_congr (partition.trans split)
    rw [Fintype.card_sum] at hsplit
    exact hsplit.symm.trans (finrank_eq_card_basis H.qBasis).symm
  obtain ⟨basisSplit, hbasisSplit⟩ :=
    exists_basis_extending_active active hactive hcard
  let indexEquiv : H.ι ≃ activeIdx ⊕ restIdx := partition.trans split
  let qBasis : Module.Basis H.ι K Q := basisSplit.reindex indexEquiv.symm
  have hindex : ∀ X, indexEquiv (partition.symm X) = split X := by
    intro X
    simp [indexEquiv]
  refine ⟨qBasis, ?_, ?_, ?_, ?_⟩
  · intro j
    simp only [qBasis, Module.Basis.reindex_apply, Equiv.symm_symm, hindex]
    change basisSplit (Sum.inl (Sum.inl (Sum.inl (Sum.inl j)))) = _
    rw [hbasisSplit]
    rfl
  · intro i
    simp only [qBasis, Module.Basis.reindex_apply, Equiv.symm_symm, hindex]
    change basisSplit (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) = _
    rw [hbasisSplit]
    rfl
  · intro o
    simp only [qBasis, Module.Basis.reindex_apply, Equiv.symm_symm, hindex]
    change basisSplit (Sum.inl (Sum.inl (Sum.inr o))) = _
    rw [hbasisSplit]
    rfl
  · intro o
    simp only [qBasis, Module.Basis.reindex_apply, Equiv.symm_symm, hindex]
    change basisSplit (Sum.inl (Sum.inr o)) = _
    rw [hbasisSplit]
    rfl

end FinePartition
end Grassmann.Pseudorandom
