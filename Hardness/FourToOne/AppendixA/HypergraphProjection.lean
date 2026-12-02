import Hardness.FourToOne.AppendixA.HypergraphEdges

/-!
# The layered projection as a digit test

`projectAccept` decides `layerProj Ψ ℓ i j v w σ = τ` from the codes of `v`, `w`, `σ`, `τ`, reading
the constraints from the encoded game; `projectAccept_iff` proves the equivalence on encoded
projection games.
-/

noncomputable section

namespace Hardness.FourToOne.HypergraphEncoder

open RepeatedEncoder
open AppendixA AppendixA.Layered

/-- On an encoded projection game and a layered edge `(v, w)`, for a label `σ` in layer `i`,
`projectAccept` holds exactly when `layerProj` maps `σ` to `τ`. -/
theorem projectAccept_iff (G : UniqueGames.DKKMS.BundledGame) (hsB : 0 < G.sB)
    (hproj : IsProjectionGame G.game) (ℓ i j : ℕ)
    (v w : Vec (Fin G.nA) (Fin G.nB) ℓ)
    (hedge : LayerEdge (toProjLabelCover G hsB) ℓ i j v w)
    (σ τ : LabelVec (Fin G.sA) (Fin G.sB) ℓ) (hσ : InLayer ℓ i σ) :
    projectAccept G.sA G.sB (ℓ - 1) G.encode G.nA G.nB i j
      (Numbering.sumVecEquiv G.nA G.nB (ℓ - 1) v)
      (Numbering.sumVecEquiv G.nA G.nB (ℓ - 1) w)
      (Numbering.sumVecEquiv G.sA G.sB (ℓ - 1) σ)
      (Numbering.sumVecEquiv G.sA G.sB (ℓ - 1) τ) ↔
      layerProj (toProjLabelCover G hsB) ℓ i j v w σ = τ := by
  unfold projectAccept
  rw [funext_iff]
  apply forall_congr'
  intro k
  by_cases hwin : i ≤ k.val + 1 ∧ k.val + 1 < j
  · have hvLeft : (v k).isLeft = true := by
      have hv := hedge.1 k
      rwa [if_neg (by omega : ¬ k.val + 1 < i)] at hv
    have hwRight : (w k).isRight = true := by
      have hw := hedge.2.1 k
      rwa [if_pos hwin.2] at hw
    have hσLeft : (σ k).isLeft = true := by
      have hs := hσ k
      rwa [if_neg (by omega : ¬ k.val + 1 < i)] at hs
    obtain ⟨x, hx⟩ := Sum.isLeft_iff.mp hvLeft
    obtain ⟨y, hy⟩ := Sum.isRight_iff.mp hwRight
    obtain ⟨α, hα⟩ := Sum.isLeft_iff.mp hσLeft
    have hxy : (x, y) ∈ G.game.edges := hedge.2.2.2 k hwin.1 hwin.2 x y hx hy
    have hdv := Numbering.sumVecEquiv_apply_digit G.nA G.nB (ℓ - 1) v k
    have hdw := Numbering.sumVecEquiv_apply_digit G.nA G.nB (ℓ - 1) w k
    have hds := Numbering.sumVecEquiv_apply_digit G.sA G.sB (ℓ - 1) σ k
    have hdt := Numbering.sumVecEquiv_apply_digit G.sA G.sB (ℓ - 1) τ k
    change digit _ _ _ = _ at hdv hdw hds hdt
    rw [if_pos hwin, hdv, hdw, hds, hdt]
    cases ht : τ k with
    | inl β =>
      simp [hx, hy, hα, ht, layerProj, hwin, not_le_of_gt β.isLt]
    | inr β =>
      simp only [hx, hy, hα, ht, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.coe_castAdd, Fin.coe_natAdd, Nat.add_sub_cancel_left, Nat.le_add_right,
        true_and, constraintAt_encode]
      simp only [layerProj, if_pos hwin, hx, hy, hα, toProjLabelCover, Sum.inr.injEq, ht]
      exact projOf_spec hsB (hproj (x, y) hxy) α β
  · rw [if_neg hwin]
    have h := Numbering.sumVecEquiv_symm_coord_eq G.sA G.sB (ℓ - 1)
      (Numbering.sumVecEquiv G.sA G.sB (ℓ - 1) σ)
      (Numbering.sumVecEquiv G.sA G.sB (ℓ - 1) τ) k
    simpa only [Equiv.symm_apply_apply, layerProj, if_neg hwin, TableFill.digit, digit] using h.symm

end Hardness.FourToOne.HypergraphEncoder
