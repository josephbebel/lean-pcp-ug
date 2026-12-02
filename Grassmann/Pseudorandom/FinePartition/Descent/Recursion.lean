import Grassmann.Pseudorandom.FinePartition.Descent.PPrivateSplice
import Grassmann.Pseudorandom.FinePartition.Descent.QTailRecursion

/-!
# General fine-partition recursion

The construction of Lemma A.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006, Appendix A), for a fixed matching `e : P ≃ₗ[K] Q`: every
`W ≤ P × Q` has a `TriangularPartition` (the "fine partition" `Δ₀ ∪ Δ₁ ∪ Δ_{[2:m]} ∪ Ω₁ ∪ Ω₂`
with the families A₈ … A₁₁ of basis (19)).  The proof applies one matrix to the two matched
bases, so the matching is preserved throughout the recursion.  `P`-private blocks are peeled
(`exists_pPrivatePeel`) until the `P`-projection is contained in the pullback of the
`Q`-projection; the ordered `Q`-tail recursion `exists_qTailPartition` then finishes the
partition (`exists_matchedTriangularPartition`).
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace FinePartition

open Module

universe u v

variable {K : Type u} {P Q : Type v}
variable [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]

/-- Lemma A.3 for a fixed matching `e : P ≃ₗ[K] Q`: every subspace `W ≤ P × Q` (with
`finrank P = finrank Q`) has a `TriangularPartition` satisfying `terminalQSemantic` whose matched
bases satisfy `qBasis = e ∘ pBasis`. -/
theorem exists_matchedTriangularPartition
    [FiniteDimensional K (P × Q)]
    (hPQ : finrank K P = finrank K Q) (e : P ≃ₗ[K] Q)
    (W : Submodule K (P × Q)) :
    ∃ H : TriangularPartition (K := K) (P := P) (Q := Q) hPQ W,
      terminalQSemantic H ∧ H.qBasis = H.pBasis.map e := by
  classical
  have : FiniteDimensional K P :=
    FiniteDimensional.of_injective
      (LinearMap.inl K P Q) LinearMap.inl_injective
  have : FiniteDimensional K Q :=
    FiniteDimensional.of_injective
      (LinearMap.inr K P Q) LinearMap.inr_injective
  induction hn : finrank K ↥W using Nat.strong_induction_on generalizing W with
  | _ n ih =>
    subst hn
    let WP := W.map (LinearMap.fst K P Q)
    let WQ := W.map (LinearMap.snd K P Q)
    let pulledQ := matchedPullbackRightSubspace e WQ
    by_cases hcontained : WP ≤ pulledQ
    · have himage : WP.map (e : P →ₗ[K] Q) ≤ WQ := by
        rintro _ ⟨p, hp, rfl⟩
        exact hcontained hp
      obtain ⟨H, _hNoDeltaOne, hsemantic, hbasis, _hcoverage⟩ :=
        exists_qTailPartition hPQ e W himage
      exact ⟨H, hsemantic, hbasis⟩
    · obtain ⟨privateIdx, gv, W', _hne, _hgvW, hgvfst,
          hprivateDisjoint, hprivateSup, hW'eq, hdisjoint, hjoin,
          hmapFst, hfinrank⟩ :=
        exists_pPrivatePeel e W hcontained
      have hW'le : W' ≤ W := by
        rw [hW'eq]
        exact inf_le_left
      have hprivateLe :
          Submodule.span K (Set.range (fun i => (gv i).1)) ≤ WP := by
        change Submodule.span K (Set.range (fun i => (gv i).1)) ≤
          W.map (LinearMap.fst K P Q)
        rw [← hprivateSup]
        exact le_sup_left
      have hprivatePulledQ :
          Disjoint (Submodule.span K (Set.range (fun i => (gv i).1))) pulledQ := by
        rw [disjoint_iff_inf_le]
        intro p hp
        rw [disjoint_iff_inf_le] at hprivateDisjoint
        apply hprivateDisjoint
        refine ⟨hp.1, ?_⟩
        change p ∈ matchedLeftProjectionCore e W
        exact ⟨hprivateLe hp.1, hp.2⟩
      have hpullbackMono :
          matchedPullbackRightSubspace e (W'.map (LinearMap.snd K P Q)) ≤ pulledQ :=
        Submodule.comap_mono (Submodule.map_mono hW'le)
      have hsupportLe :
          W'.map (LinearMap.fst K P Q) ⊔
              matchedPullbackRightSubspace e (W'.map (LinearMap.snd K P Q)) ≤
            pulledQ := by
        apply sup_le
        · rw [hmapFst]
          exact inf_le_right
        · exact hpullbackMono
      have hactiveDisjoint :
          Disjoint (Submodule.span K (Set.range (fun i => (gv i).1)))
            (W'.map (LinearMap.fst K P Q) ⊔
              matchedPullbackRightSubspace e (W'.map (LinearMap.snd K P Q))) :=
        hprivatePulledQ.mono_right hsupportLe
      obtain ⟨H', hsemantic, hbasis⟩ :=
        ih (finrank K ↥W') hfinrank W' rfl
      obtain ⟨H, hbasisResult, hsemanticResult⟩ :=
        splicePPrivateBlock hPQ e W hgvfst hactiveDisjoint hdisjoint hjoin
          H' hbasis hsemantic
      exact ⟨H, hsemanticResult, hbasisResult⟩

end FinePartition
end Grassmann.Pseudorandom
