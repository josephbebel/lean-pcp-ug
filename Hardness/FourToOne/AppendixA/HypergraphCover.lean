import Hardness.FourToOne.AppendixA.HypergraphProjection

/-!
# Disjointness and cover tests for the Appendix A hyperedges

Digit forms of the last conditions of a hyperedge `{(v, S₁), (v, S₂), (v', S₃)}` of `H`
(`IsHEdge`): `S₁` and `S₂` are disjoint, and every label of the layer alphabet outside `S₁ ∪ S₂`
projects into `S₃`. Both tests are polynomial-time and agree with the set-level conditions.
-/

noncomputable section

namespace Hardness.FourToOne.HypergraphEncoder

open RepeatedEncoder
open AppendixA AppendixA.Layered

theorem disjointAccept_iff (a b d : ℕ) (s t : Finset (Fin d → Fin a ⊕ Fin b)) :
    disjointAccept a b d (Numbering.sumVecFinsetEquiv a b d s)
      (Numbering.sumVecFinsetEquiv a b d t) ↔ Disjoint s t := by
  classical
  unfold disjointAccept
  rw [← (Numbering.sumVecEquiv a b d).forall_congr_right]
  simpa only [ne_eq, subsetBit_iff, Equiv.symm_apply_apply] using
    (Finset.disjoint_left : Disjoint s t ↔ ∀ x ∈ s, x ∉ t).symm

/-- On an encoded projection game and a layered edge `(v, w)`, `coverAccept` holds exactly when
every label of `Rᵢ` outside `s ∪ t` is projected by `layerProj` into `r`. -/
theorem coverAccept_iff (G : UniqueGames.DKKMS.BundledGame) (hsB : 0 < G.sB)
    (hproj : IsProjectionGame G.game) (ℓ i j : ℕ)
    (v w : Vec (Fin G.nA) (Fin G.nB) ℓ)
    (hedge : LayerEdge (toProjLabelCover G hsB) ℓ i j v w)
    (s t r : Finset (LabelVec (Fin G.sA) (Fin G.sB) ℓ)) :
    coverAccept G.sA G.sB (ℓ - 1) G.encode G.nA G.nB i j
      (Numbering.sumVecEquiv G.nA G.nB (ℓ - 1) v)
      (Numbering.sumVecEquiv G.nA G.nB (ℓ - 1) w)
      (Numbering.sumVecFinsetEquiv G.sA G.sB (ℓ - 1) s)
      (Numbering.sumVecFinsetEquiv G.sA G.sB (ℓ - 1) t)
      (Numbering.sumVecFinsetEquiv G.sA G.sB (ℓ - 1) r) ↔
      ∀ σ ∈ layerLabels (Fin G.sA) (Fin G.sB) ℓ i, σ ∉ s → σ ∉ t →
        layerProj (toProjLabelCover G hsB) ℓ i j v w σ ∈ r := by
  classical
  unfold coverAccept
  rw [← (Numbering.sumVecEquiv G.sA G.sB (ℓ - 1)).forall_congr_right]
  simp only [ne_eq, inLayerAccept_iff, subsetBit_iff, Equiv.symm_apply_apply,
    layerLabels, Finset.mem_filter, Finset.mem_univ, true_and]
  apply forall_congr'
  intro σ
  apply imp_congr_right
  intro hσ
  apply imp_congr_right
  intro _
  apply imp_congr_right
  intro _
  rw [← (Numbering.sumVecEquiv G.sA G.sB (ℓ - 1)).exists_congr_right]
  simp only [subsetBit_iff, Equiv.symm_apply_apply,
    projectAccept_iff G hsB hproj ℓ i j v w hedge σ _ hσ]
  constructor
  · rintro ⟨τ, hτ, heq⟩
    rwa [heq]
  · intro h
    exact ⟨_, h, rfl⟩

end Hardness.FourToOne.HypergraphEncoder
