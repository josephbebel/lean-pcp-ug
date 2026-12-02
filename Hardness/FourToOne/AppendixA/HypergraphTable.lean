import Hardness.FourToOne.AppendixA.HypergraphCover

/-!
# The ordered hyperedge test

`orderedAccept` is the arithmetic form of `IsHEdge` on vertex codes, assembled from the tests of
`HypergraphCells`, `HypergraphEdges`, `HypergraphProjection` and `HypergraphCover`;
`orderedAccept_iff` proves the equivalence on encoded projection games.
-/

noncomputable section

namespace Hardness.FourToOne.HypergraphEncoder

open RepeatedEncoder
open AppendixA AppendixA.Layered

/-- On an encoded projection game, `orderedAccept` on the codes of `x`, `y`, `z` holds exactly when
`IsHEdge (toProjLabelCover G hsB) c ℓ x y z`. -/
theorem orderedAccept_iff (G : UniqueGames.DKKMS.BundledGame) (hsB : 0 < G.sB)
    (hproj : IsProjectionGame G.game) (c ℓ : ℕ)
    (x y z : HVertex (Fin G.nA) (Fin G.nB) (Fin G.sA) (Fin G.sB) ℓ) :
    orderedAccept c G.sA G.sB ℓ G.encode
      (hVertexNumbering G.nA G.nB G.sA G.sB ℓ x)
      (hVertexNumbering G.nA G.nB G.sA G.sB ℓ y)
      (hVertexNumbering G.nA G.nB G.sA G.sB ℓ z) ↔
      IsHEdge (toProjLabelCover G hsB) c ℓ x y z := by
  simp only [orderedAccept, header_zero_encode, header_one_encode, vertexAccept_iff,
    layerField_numbering, vectorField_numbering, subsetField_numbering,
    agreeAccept_iff, windowAccept_iff, disjointAccept_iff]
  constructor
  · rintro ⟨hx, hy, hz, hl, hlt, hv, ha, hw, hd, hs, hcover⟩
    have hedge : LayerEdge (toProjLabelCover G hsB) ℓ x.layer z.layer x.2.1 z.2.1 :=
      ⟨hx.1, hz.1, ha, hw⟩
    refine ⟨hx, hy, hz, ?_, ?_, ?_, hedge, hd, ?_, ?_⟩
    · apply Fin.ext
      exact Nat.add_right_cancel hl
    · exact Nat.lt_of_add_lt_add_right hlt
    · apply (Numbering.sumVecEquiv G.nA G.nB (ℓ - 1)).injective
      exact Fin.ext hv
    · intro heq
      exact hs (congrArg (fun s => (Numbering.sumVecFinsetEquiv G.sA G.sB (ℓ - 1) s : ℕ)) heq)
    · exact (coverAccept_iff G hsB hproj ℓ x.layer z.layer x.2.1 z.2.1 hedge
        x.2.2 y.2.2 z.2.2).mp hcover
  · rintro ⟨hx, hy, hz, hl, hlt, hv, hedge, hd, hs, hcover⟩
    refine ⟨hx, hy, hz, ?_, ?_, ?_, hedge.2.2.1, hedge.2.2.2, hd, ?_, ?_⟩
    · exact congrArg (fun k : Fin ℓ => k.val + 1) hl
    · exact Nat.add_lt_add_right hlt 1
    · exact congrArg (fun v => (Numbering.sumVecEquiv G.nA G.nB (ℓ - 1) v : ℕ)) hv
    · intro heq
      apply hs
      apply (Numbering.sumVecFinsetEquiv G.sA G.sB (ℓ - 1)).injective
      exact Fin.ext heq
    · exact (coverAccept_iff G hsB hproj ℓ x.layer z.layer x.2.1 z.2.1 hedge
        x.2.2 y.2.2 z.2.2).mpr hcover

end Hardness.FourToOne.HypergraphEncoder
