import Grassmann.Pseudorandom.FinePartition.Matched.TailBasis
import Grassmann.Pseudorandom.FinePartition.Matched.PairBasis

/-!
# Active coordinates of a Lemma A.3 partition

For a triangular partition (Lemma A.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion*, ECCC TR18-006) of a subspace `W ⊆ P × Q`, the matched
`P`-coordinates outside the unused block `Δ₀` are the active ones. This file shows that they lie
in the sum of the `P`-projection of `W` and the pullback, along the matching `e : P ≃ Q`, of its
`Q`-projection (`activePSpan_le_projection_sup_pullback`). As a consequence, a linearly
independent family in `P` disjoint from that sum (a `P`-private family) has at most `|Δ₀|`
members (`privatePFamily_card_le_delta0`), and it can be added to the `Δ₁` block by changing only
`Δ₀`, keeping every other matched `P`-basis vector (`exists_pBasis_inserting_private`). This is
the step of the proof of Lemma A.3 that adds a new block to `A₈` (`splicePPrivateBlock`).
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace FinePartition

open Module

universe u v w x

variable {K : Type u} {P : Type v} {Q : Type w}
variable [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]

/-- The indices of the matched `P`-coordinates outside the unused block `Δ₀`. -/
abbrev activePIndex
    [FiniteDimensional K (P × Q)]
    {hPQ : finrank K P = finrank K Q} {W : Submodule K (P × Q)}
    (H : TriangularPartition hPQ W) :=
  ((H.delta1 ⊕ H.deltaTail) ⊕ H.omega1) ⊕ H.omega2

/-- The vectors of the matched basis `H.pBasis` at the active indices (all blocks except `Δ₀`). -/
def activePBasisFamily
    [FiniteDimensional K (P × Q)]
    {hPQ : finrank K P = finrank K Q} {W : Submodule K (P × Q)}
    (H : TriangularPartition hPQ W) : activePIndex H → P :=
  fun s => H.pBasis (H.partition.symm
    (Sum.elim
      (Sum.elim
        (Sum.elim
          (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
          (fun j => Sum.inl (Sum.inl (Sum.inr j))))
        (fun o => Sum.inl (Sum.inr o)))
      (fun o => Sum.inr o) s))

/-- The active vectors `activePBasisFamily H` are linearly independent, as a subfamily of
`H.pBasis`. -/
theorem activePBasisFamily_linearIndependent
    [FiniteDimensional K (P × Q)]
    {hPQ : finrank K P = finrank K Q} {W : Submodule K (P × Q)}
    (H : TriangularPartition hPQ W) :
    LinearIndependent K (activePBasisFamily H) := by
  unfold activePBasisFamily
  apply H.pBasis.linearIndependent.comp
  intro a b hab
  have hab' := congrArg H.partition hab
  simp only [Equiv.apply_symm_apply] at hab'
  rcases a with ((i | j) | o) | o <;>
    rcases b with ((i' | j') | o') | o' <;>
    cases hab' <;> rfl

/-- The span of the active vectors `activePBasisFamily H`. -/
def activePSpan
    [FiniteDimensional K (P × Q)]
    {hPQ : finrank K P = finrank K Q} {W : Submodule K (P × Q)}
    (H : TriangularPartition hPQ W) : Submodule K P :=
  Submodule.span K (Set.range (activePBasisFamily H))

/--
If `H.qBasis` is the image of `H.pBasis` under `e` and the terminal `q` invariants
`terminalQSemantic H` hold, the active `P`-coordinates lie in
`W.map fst ⊔ matchedPullbackRightSubspace e (W.map snd)`. The `Δ₁` coordinates are first
coordinates of `A₈` rows (the vectors `p_i + σ(q)`, `i ∈ Δ₁`); the `Δtail`, `Ω₁` and `Ω₂`
coordinates correspond under `e` to second coordinates in the `Q`-projection.
-/
theorem activePSpan_le_projection_sup_pullback
    [FiniteDimensional K (P × Q)]
    {hPQ : finrank K P = finrank K Q} {W : Submodule K (P × Q)}
    (e : P ≃ₗ[K] Q) (H : TriangularPartition hPQ W)
    (hbasis : H.qBasis = H.pBasis.map e)
    (hsemantic : terminalQSemantic H) :
    activePSpan H ≤
      W.map (LinearMap.fst K P Q) ⊔
        matchedPullbackRightSubspace e (W.map (LinearMap.snd K P Q)) := by
  rw [activePSpan, Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  have hmatched : ∀ i, H.qBasis i = e (H.pBasis i) := by
    intro i
    rw [hbasis]
    rfl
  rcases s with ((i | j) | o) | o
  · have hp : H.pBasis
        (H.partition.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))) ∈
        W.map (LinearMap.fst K P Q) := by
      refine ⟨((H.wBasis (Sum.inl (Sum.inl (Sum.inl i))) : ↥W) : P × Q),
        (H.wBasis _).2, ?_⟩
      exact H.a8_fst i
    exact (show W.map (LinearMap.fst K P Q) ≤ _ from le_sup_left) hp
  · have hp : H.pBasis
        (H.partition.symm (Sum.inl (Sum.inl (Sum.inr j)))) ∈
        matchedPullbackRightSubspace e (W.map (LinearMap.snd K P Q)) := by
      change e (H.pBasis (H.partition.symm (Sum.inl (Sum.inl (Sum.inr j))))) ∈
        W.map (LinearMap.snd K P Q)
      rw [← hmatched]
      refine ⟨((H.wBasis (Sum.inl (Sum.inl (Sum.inr j))) : ↥W) : P × Q),
        (H.wBasis _).2, ?_⟩
      exact H.a9_snd j
    exact (show matchedPullbackRightSubspace e (W.map (LinearMap.snd K P Q)) ≤ _
      from le_sup_right) hp
  · have hp : H.pBasis (H.partition.symm (Sum.inl (Sum.inr o))) ∈
        matchedPullbackRightSubspace e (W.map (LinearMap.snd K P Q)) := by
      change e (H.pBasis (H.partition.symm (Sum.inl (Sum.inr o)))) ∈
        W.map (LinearMap.snd K P Q)
      rw [← hmatched]
      exact hsemantic.1 o
    exact (show matchedPullbackRightSubspace e (W.map (LinearMap.snd K P Q)) ≤ _
      from le_sup_right) hp
  · have hp : H.pBasis (H.partition.symm (Sum.inr o)) ∈
        matchedPullbackRightSubspace e (W.map (LinearMap.snd K P Q)) := by
      change e (H.pBasis (H.partition.symm (Sum.inr o))) ∈
        W.map (LinearMap.snd K P Q)
      rw [← hmatched]
      refine ⟨((H.wBasis (Sum.inr o) : ↥W) : P × Q), (H.wBasis _).2, ?_⟩
      exact H.a11_snd o
    exact (show matchedPullbackRightSubspace e (W.map (LinearMap.snd K P Q)) ≤ _
      from le_sup_right) hp

/--
Under the hypotheses of `activePSpan_le_projection_sup_pullback`, a linearly independent family
in `P` whose span is disjoint from `W.map fst ⊔ matchedPullbackRightSubspace e (W.map snd)` has
at most `|Δ₀|` members. By
`activePSpan_le_projection_sup_pullback` such a family is disjoint from every active coordinate.
-/
theorem privatePFamily_card_le_delta0
    [FiniteDimensional K (P × Q)]
    {hPQ : finrank K P = finrank K Q} {W : Submodule K (P × Q)}
    (e : P ≃ₗ[K] Q) (H : TriangularPartition hPQ W)
    (hbasis : H.qBasis = H.pBasis.map e)
    (hsemantic : terminalQSemantic H)
    {privateIdx : Type x} (privateFamily : privateIdx → P)
    (hprivate : LinearIndependent K privateFamily)
    (hdisjoint : Disjoint (Submodule.span K (Set.range privateFamily))
      (W.map (LinearMap.fst K P Q) ⊔
        matchedPullbackRightSubspace e (W.map (LinearMap.snd K P Q)))) :
    Nat.card privateIdx ≤ Nat.card H.delta0 := by
  classical
  have : FiniteDimensional K P :=
    FiniteDimensional.of_injective
      (LinearMap.inl K P Q) LinearMap.inl_injective
  have : Fintype H.delta1 :=
    Fintype.ofInjective
      (fun i => H.partition.symm
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  have : Fintype H.deltaTail :=
    Fintype.ofInjective
      (fun j => H.partition.symm (Sum.inl (Sum.inl (Sum.inr j))))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  have : Fintype H.omega1 :=
    Fintype.ofInjective
      (fun o => H.partition.symm (Sum.inl (Sum.inr o)))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  have : Fintype H.omega2 :=
    Fintype.ofInjective
      (fun o => H.partition.symm (Sum.inr o))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  have hactiveIndependent := activePBasisFamily_linearIndependent H
  have hactiveDisjoint : Disjoint
      (Submodule.span K (Set.range privateFamily)) (activePSpan H) :=
    hdisjoint.mono_right
      (activePSpan_le_projection_sup_pullback e H hbasis hsemantic)
  have hdimension :=
    privateFamily_card_add_finrank_le hprivate hactiveDisjoint
  have hactiveRank : finrank K ↥(activePSpan H) = Nat.card (activePIndex H) := by
    rw [activePSpan, finrank_span_eq_card hactiveIndependent,
      Nat.card_eq_fintype_card]
  rw [hactiveRank] at hdimension
  have hactiveCard : Nat.card (activePIndex H) =
      Nat.card H.delta1 + Nat.card H.deltaTail +
        Nat.card H.omega1 + Nat.card H.omega2 := by
    rw [Nat.card_sum, Nat.card_sum, Nat.card_sum]
  rw [hactiveCard] at hdimension
  have hpartition := H.card_partition
  omega

/--
Under the hypotheses of `activePSpan_le_projection_sup_pullback`, a linearly independent family
in `P` whose span is disjoint from `W.map fst ⊔ matchedPullbackRightSubspace e (W.map snd)` can
be added to the `Δ₁` block: there are a new unused block `delta0New` and a new matched
`P`-basis, indexed by `delta0New ⊕ (Δ₁ ⊕ private) ⊕ Δtail ⊕ Ω₁ ⊕ Ω₂`, whose private vectors are
the family and whose `Δ₁`, `Δtail`, `Ω₁` and `Ω₂` vectors are those of `H.pBasis`. Only `Δ₀`
changes: unused indices are split off for the private vectors and the rest is completed to a
basis.
-/
theorem exists_pBasis_inserting_private
    [FiniteDimensional K (P × Q)]
    {hPQ : finrank K P = finrank K Q} {W : Submodule K (P × Q)}
    (e : P ≃ₗ[K] Q) (H : TriangularPartition hPQ W)
    (hbasis : H.qBasis = H.pBasis.map e)
    (hsemantic : terminalQSemantic H)
    {privateIdx : Type (max v w)} (privateFamily : privateIdx → P)
    (hprivate : LinearIndependent K privateFamily)
    (hdisjoint : Disjoint (Submodule.span K (Set.range privateFamily))
      (W.map (LinearMap.fst K P Q) ⊔
        matchedPullbackRightSubspace e (W.map (LinearMap.snd K P Q)))) :
    ∃ (delta0New : Type (max v w)) (_ : Fintype delta0New)
      (partition : H.ι ≃
        ((((delta0New ⊕ (H.delta1 ⊕ privateIdx)) ⊕ H.deltaTail) ⊕ H.omega1) ⊕
          H.omega2))
      (pBasis : Module.Basis H.ι K P),
      (∀ i : H.delta1,
        pBasis (partition.symm
            (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl i)))))) =
          H.pBasis (H.partition.symm
            (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))) ∧
      (∀ i : privateIdx,
        pBasis (partition.symm
            (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr i)))))) =
          privateFamily i) ∧
      (∀ j : H.deltaTail,
        pBasis (partition.symm (Sum.inl (Sum.inl (Sum.inr j)))) =
          H.pBasis (H.partition.symm (Sum.inl (Sum.inl (Sum.inr j))))) ∧
      (∀ o : H.omega1,
        pBasis (partition.symm (Sum.inl (Sum.inr o))) =
          H.pBasis (H.partition.symm (Sum.inl (Sum.inr o)))) ∧
      (∀ o : H.omega2,
        pBasis (partition.symm (Sum.inr o)) =
          H.pBasis (H.partition.symm (Sum.inr o))) := by
  classical
  have : FiniteDimensional K P :=
    FiniteDimensional.of_injective
      (LinearMap.inl K P Q) LinearMap.inl_injective
  have : Fintype H.delta0 :=
    Fintype.ofInjective
      (fun d => H.partition.symm
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl d)))))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  have : Fintype H.delta1 :=
    Fintype.ofInjective
      (fun i => H.partition.symm
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  have : Fintype H.deltaTail :=
    Fintype.ofInjective
      (fun j => H.partition.symm (Sum.inl (Sum.inl (Sum.inr j))))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  have : Fintype H.omega1 :=
    Fintype.ofInjective
      (fun o => H.partition.symm (Sum.inl (Sum.inr o)))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  have : Fintype H.omega2 :=
    Fintype.ofInjective
      (fun o => H.partition.symm (Sum.inr o))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  have : Finite privateIdx := hprivate.finite
  have : Fintype privateIdx := Fintype.ofFinite privateIdx
  have hfree := privatePFamily_card_le_delta0
    e H hbasis hsemantic privateFamily hprivate hdisjoint
  have hcardle : Fintype.card privateIdx ≤ Fintype.card H.delta0 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact hfree
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcardle
  let delta0New : Type (max v w) := {d : H.delta0 // d ∉ Set.range g}
  have : Fintype delta0New := Subtype.fintype _
  let eDelta0 : H.delta0 ≃ delta0New ⊕ privateIdx :=
    (Equiv.sumCompl (· ∈ Set.range g)).symm.trans
      ((Equiv.sumCongr (Equiv.ofInjective g g.injective).symm
        (Equiv.refl delta0New)).trans (Equiv.sumComm privateIdx delta0New))
  let eInner : (((delta0New ⊕ privateIdx) ⊕ H.delta1) ⊕ H.deltaTail) ≃
      ((delta0New ⊕ (H.delta1 ⊕ privateIdx)) ⊕ H.deltaTail) :=
  { toFun := fun s => match s with
      | Sum.inl (Sum.inl (Sum.inl d)) => Sum.inl (Sum.inl d)
      | Sum.inl (Sum.inl (Sum.inr i)) => Sum.inl (Sum.inr (Sum.inr i))
      | Sum.inl (Sum.inr i) => Sum.inl (Sum.inr (Sum.inl i))
      | Sum.inr j => Sum.inr j
    invFun := fun s => match s with
      | Sum.inl (Sum.inl d) => Sum.inl (Sum.inl (Sum.inl d))
      | Sum.inl (Sum.inr (Sum.inl i)) => Sum.inl (Sum.inr i)
      | Sum.inl (Sum.inr (Sum.inr i)) => Sum.inl (Sum.inl (Sum.inr i))
      | Sum.inr j => Sum.inr j
    left_inv := by rintro (((_ | _) | _) | _) <;> rfl
    right_inv := by rintro ((_ | (_ | _)) | _) <;> rfl }
  let reshuffle :
      ((((H.delta0 ⊕ H.delta1) ⊕ H.deltaTail) ⊕ H.omega1) ⊕ H.omega2) ≃
        ((((delta0New ⊕ (H.delta1 ⊕ privateIdx)) ⊕ H.deltaTail) ⊕ H.omega1) ⊕
          H.omega2) :=
    (Equiv.sumCongr (Equiv.sumCongr (Equiv.sumCongr
      (Equiv.sumCongr eDelta0 (Equiv.refl H.delta1)) (Equiv.refl H.deltaTail))
      (Equiv.refl H.omega1)) (Equiv.refl H.omega2)).trans
      (Equiv.sumCongr (Equiv.sumCongr eInner (Equiv.refl H.omega1))
        (Equiv.refl H.omega2))
  let partition := H.partition.trans reshuffle
  let activeIdx : Type (max v w) :=
    (((H.delta1 ⊕ privateIdx) ⊕ H.deltaTail) ⊕ H.omega1) ⊕ H.omega2
  let activeReindex : activeIdx ≃ activePIndex H ⊕ privateIdx :=
  { toFun := fun s => match s with
      | Sum.inl (Sum.inl (Sum.inl (Sum.inl i))) =>
          Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))
      | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) => Sum.inr i
      | Sum.inl (Sum.inl (Sum.inr j)) => Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))
      | Sum.inl (Sum.inr o) => Sum.inl (Sum.inl (Sum.inr o))
      | Sum.inr o => Sum.inl (Sum.inr o)
    invFun := fun s => match s with
      | Sum.inl (Sum.inl (Sum.inl (Sum.inl i))) =>
          Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))
      | Sum.inl (Sum.inl (Sum.inl (Sum.inr j))) => Sum.inl (Sum.inl (Sum.inr j))
      | Sum.inl (Sum.inl (Sum.inr o)) => Sum.inl (Sum.inr o)
      | Sum.inl (Sum.inr o) => Sum.inr o
      | Sum.inr i => Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))
    left_inv := by rintro ((((_ | _) | _) | _) | _) <;> rfl
    right_inv := by rintro (((((_ | _) | _) | _) | _)) <;> rfl }
  have hactiveDisjoint : Disjoint
      (Submodule.span K (Set.range privateFamily)) (activePSpan H) :=
    hdisjoint.mono_right
      (activePSpan_le_projection_sup_pullback e H hbasis hsemantic)
  have hcombined : LinearIndependent K
      (Sum.elim (activePBasisFamily H) privateFamily) := by
    apply LinearIndependent.sum_type
      (activePBasisFamily_linearIndependent H) hprivate
    change Disjoint (activePSpan H) (Submodule.span K (Set.range privateFamily))
    exact hactiveDisjoint.symm
  let active : activeIdx → P :=
    Sum.elim (activePBasisFamily H) privateFamily ∘ activeReindex
  have hactive : LinearIndependent K active :=
    hcombined.comp activeReindex activeReindex.injective
  let split :
      ((((delta0New ⊕ (H.delta1 ⊕ privateIdx)) ⊕ H.deltaTail) ⊕ H.omega1) ⊕
        H.omega2) ≃ activeIdx ⊕ delta0New :=
  { toFun := fun s => match s with
      | Sum.inl (Sum.inl (Sum.inl (Sum.inl d))) => Sum.inr d
      | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) =>
          Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))
      | Sum.inl (Sum.inl (Sum.inr j)) => Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))
      | Sum.inl (Sum.inr o) => Sum.inl (Sum.inl (Sum.inr o))
      | Sum.inr o => Sum.inl (Sum.inr o)
    invFun := fun s => match s with
      | Sum.inl (Sum.inl (Sum.inl (Sum.inl i))) =>
          Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))
      | Sum.inl (Sum.inl (Sum.inl (Sum.inr j))) => Sum.inl (Sum.inl (Sum.inr j))
      | Sum.inl (Sum.inl (Sum.inr o)) => Sum.inl (Sum.inr o)
      | Sum.inl (Sum.inr o) => Sum.inr o
      | Sum.inr d => Sum.inl (Sum.inl (Sum.inl (Sum.inl d)))
    left_inv := by rintro ((((_ | _) | _) | _) | _) <;> rfl
    right_inv := by rintro (((((_ | _) | _) | _) | _)) <;> rfl }
  have hcard : Fintype.card activeIdx + Fintype.card delta0New = finrank K P := by
    have hsplit := Fintype.card_congr (partition.trans split)
    rw [Fintype.card_sum] at hsplit
    exact hsplit.symm.trans (finrank_eq_card_basis H.pBasis).symm
  obtain ⟨basisSplit, hbasisSplit⟩ :=
    exists_basis_extending_active active hactive hcard
  let indexEquiv : H.ι ≃ activeIdx ⊕ delta0New := partition.trans split
  let pBasis : Module.Basis H.ι K P := basisSplit.reindex indexEquiv.symm
  have hindex : ∀ X, indexEquiv (partition.symm X) = split X := by
    intro X
    simp [indexEquiv]
  refine ⟨delta0New, inferInstance, partition, pBasis, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [pBasis, Module.Basis.reindex_apply, Equiv.symm_symm, hindex]
    change basisSplit (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))) = _
    rw [hbasisSplit]
    rfl
  · intro i
    simp only [pBasis, Module.Basis.reindex_apply, Equiv.symm_symm, hindex]
    change basisSplit (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))) = _
    rw [hbasisSplit]
    rfl
  · intro j
    simp only [pBasis, Module.Basis.reindex_apply, Equiv.symm_symm, hindex]
    change basisSplit (Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))) = _
    rw [hbasisSplit]
    rfl
  · intro o
    simp only [pBasis, Module.Basis.reindex_apply, Equiv.symm_symm, hindex]
    change basisSplit (Sum.inl (Sum.inl (Sum.inr o))) = _
    rw [hbasisSplit]
    rfl
  · intro o
    simp only [pBasis, Module.Basis.reindex_apply, Equiv.symm_symm, hindex]
    change basisSplit (Sum.inl (Sum.inr o)) = _
    rw [hbasisSplit]
    rfl

end FinePartition
end Grassmann.Pseudorandom
