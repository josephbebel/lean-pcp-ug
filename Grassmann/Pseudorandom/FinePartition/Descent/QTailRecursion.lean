import Grassmann.Pseudorandom.FinePartition.Matched.Terminal
import Grassmann.Pseudorandom.FinePartition.Descent.PrivatePeel
import Grassmann.Pseudorandom.FinePartition.Descent.SpliceDeltaTail

/-!
# Ordered `Q`-tail recursion for Lemma A.3

Part of the proof of Lemma A.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006, Appendix A).  The *`Q`-tail* is the family A₉ of basis
(19): the blocks `B_k = {q_j + σ(p_{Δ[k+1:m]}) : j ∈ Δ_k}`, `k = 2, …, m`, indexed by
`Δ_{[2:m]}` (`deltaTail`).  When the matched image `e(W_P)` of the `P`-projection lies in the
`Q`-projection, the proof repeatedly removes the `Q`-private part (`exists_qPrivatePeel`).  The
recursion is applied to the residual first, so that every `P`-correction of the current block
lies in the later tail coordinates; `spliceQTail` then prepends the current block
(`exists_qTailPartition`).
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace FinePartition

open Module

universe u v

variable {K : Type u} {P Q : Type v}
variable [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]

/-- The `Q`-tail part of Lemma A.3 for a fixed matching `e : P ≃ₗ[K] Q`: if
`e(W_P) ≤ W_Q`, then `W` has a `TriangularPartition` with empty `Δ₁` block (no A₈ vectors),
satisfying `terminalQSemantic`, with `qBasis = e ∘ pBasis`, and such that every `p` with
`e p ∈ W_Q` lies in `laterPSpan` (`laterPCoversQProjection`). -/
theorem exists_qTailPartition
    [FiniteDimensional K (P × Q)]
    (hPQ : finrank K P = finrank K Q) (e : P ≃ₗ[K] Q)
    (W : Submodule K (P × Q))
    (hcontained :
      (W.map (LinearMap.fst K P Q)).map (e : P →ₗ[K] Q) ≤
        W.map (LinearMap.snd K P Q)) :
    ∃ H : TriangularPartition (K := K) (P := P) (Q := Q) hPQ W,
      IsEmpty H.delta1 ∧ terminalQSemantic H ∧
        H.qBasis = H.pBasis.map e ∧ laterPCoversQProjection e H := by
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
    by_cases hterminal : W.map (LinearMap.snd K P Q) ≤
        (W.map (LinearMap.fst K P Q)).map (e : P →ₗ[K] Q)
    · have hmatch :
          (W.map (LinearMap.fst K P Q)).map (e : P →ₗ[K] Q) =
            W.map (LinearMap.snd K P Q) :=
        le_antisymm hcontained hterminal
      obtain ⟨H, hNoDeltaOne, _hNoTail, hsemantic, hbasis⟩ :=
        exists_matchedTerminalPartition hPQ e W hmatch
      have hactiveToLater :
          Submodule.span K (Set.range
            (fun s : ((H.delta1 ⊕ H.deltaTail) ⊕ H.omega1) ⊕ H.omega2 =>
              H.pBasis (H.partition.symm
                (Sum.elim
                  (Sum.elim
                    (Sum.elim
                      (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
                      (fun j => Sum.inl (Sum.inl (Sum.inr j))))
                    (fun o => Sum.inl (Sum.inr o)))
                  (fun o => Sum.inr o) s)))) ≤ laterPSpan H := by
        apply Submodule.span_mono
        rintro _ ⟨s, rfl⟩
        rcases s with ((i | j) | o1) | o2
        · exact isEmptyElim i
        · exact ⟨Sum.inl j, rfl⟩
        · exact ⟨Sum.inr (Sum.inl o1), rfl⟩
        · exact ⟨Sum.inr (Sum.inr o2), rfl⟩
      have hcoverage : laterPCoversQProjection e H := by
        intro p hp
        have hpWP : p ∈ W.map (LinearMap.fst K P Q) := by
          rw [← hmatch] at hp
          rcases hp with ⟨p', hp', heq⟩
          exact e.injective heq ▸ hp'
        exact hactiveToLater (H.hWP_le hpWP)
      exact ⟨H, hNoDeltaOne, hsemantic, hbasis, hcoverage⟩
    · obtain ⟨privateIdx, gv, W', _hne, hgvW, hgvsndIndependent,
          hprivateDisjoint, _hprivateSup, hW'eq, hdisW', hjoinW',
          hmapSnd, hfinrank⟩ :=
        exists_qPrivatePeel e W hterminal
      have hW'le : W' ≤ W := by
        rw [hW'eq]
        exact inf_le_left
      have hfstImage :
          (W'.map (LinearMap.fst K P Q)).map (e : P →ₗ[K] Q) ≤
            (W.map (LinearMap.fst K P Q)).map (e : P →ₗ[K] Q) :=
        Submodule.map_mono (Submodule.map_mono hW'le)
      have hcontained' :
          (W'.map (LinearMap.fst K P Q)).map (e : P →ₗ[K] Q) ≤
            W'.map (LinearMap.snd K P Q) := by
        rw [hmapSnd]
        exact le_inf (hfstImage.trans hcontained) hfstImage
      obtain ⟨H', hNoDeltaOne, hsemantic, hbasis, hcoverage⟩ :=
        ih (finrank K ↥W') hfinrank W' hcontained' rfl
      have hfree : Nat.card privateIdx ≤ Nat.card H'.delta0 :=
        privateQFamily_card_le_delta0 H' hNoDeltaOne hsemantic
          (fun i => (gv i).2) hgvsndIndependent (by
            rw [hmapSnd]
            exact hprivateDisjoint)
      have hgvfstLater : ∀ i, (gv i).1 ∈ laterPSpan H' := by
        intro i
        apply hcoverage
        rw [hmapSnd]
        constructor
        · exact hcontained ⟨(gv i).1, ⟨gv i, hgvW i, rfl⟩, rfl⟩
        · exact ⟨(gv i).1, ⟨gv i, hgvW i, rfl⟩, rfl⟩
      exact spliceQTail hPQ e W hgvsndIndependent hprivateDisjoint hdisW'
        hjoinW' hmapSnd H' hNoDeltaOne hfree hgvfstLater hbasis hsemantic
        hcoverage

end FinePartition
end Grassmann.Pseudorandom
