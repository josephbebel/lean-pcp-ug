import PCP.BGHSV04.Routing.EdgePath
import PCP.BGHSV04.Routing.DeBruijn.Bridge

/-!
# Injective transport of wrapped de Bruijn edges (§6.1)

The routing proof for ordinary de Bruijn networks uses layer-indexed vertices whose bit strings
are functions on `ZMod N`. This file sends a wrapped de Bruijn edge to its layer, the layer
coordinates `deBruijnLayerCoordinate` of its source node, and its edge label, and proves that this
map is injective (`wrappedEdgeToLayeredDeBruijn_injective`), so distinct wrapped edges stay
distinct. It also computes the image of an edge's target away from the last layer
(`wrappedVertexToLayeredDeBruijn_neighbor`), using the neighbor identity of
`deBruijnLayerCoordinate_wrappedNeighbor`.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- A directed edge of the layered ordinary de Bruijn network: a layer, a bit string indexed by
`ZMod N`, and the edge label. -/
abbrev LayeredDeBruijnEdge (N l : ℕ) :=
  (Fin l × (ZMod N → ZMod 2)) × Bool

/-- A wrapped de Bruijn vertex `(i, v)`, sent to its layer `i` and its layer-`i` coordinates. -/
def wrappedVertexToLayeredDeBruijn {N l : ℕ} (hN : 0 < N)
    (v : WrappedDeBruijnVertex N l) : Fin l × (ZMod N → ZMod 2) :=
  (v.1, deBruijnLayerCoordinate hN v.1.1 v.2)

/-- A wrapped de Bruijn edge, sent to the layered image of its source vertex with the same label.
-/
def wrappedEdgeToLayeredDeBruijn {N l : ℕ} (hN : 0 < N)
    (e : WrappedDeBruijnEdge N l) : LayeredDeBruijnEdge N l :=
  (wrappedVertexToLayeredDeBruijn hN e.1, e.2)

theorem deBruijnLayerCoordinate_injective {N : ℕ} (hN : 0 < N) (i : ℕ) :
    Function.Injective (deBruijnLayerCoordinate hN i) := by
  intro v w h
  have hbits : finToDeBruijnBits hN v = finToDeBruijnBits hN w := by
    funext q
    have hq := congrFun h (q - (i : ZMod N))
    dsimp [deBruijnLayerCoordinate] at hq
    rw [sub_add_cancel] at hq
    exact hq
  have hfin := congrArg (deBruijnBitsToFin) hbits
  simpa only [deBruijnBitsToFin_finToDeBruijnBits] using hfin

/-- Distinct wrapped de Bruijn edges have distinct layered images. -/
theorem wrappedEdgeToLayeredDeBruijn_injective {N l : ℕ} (hN : 0 < N) :
    Function.Injective (wrappedEdgeToLayeredDeBruijn (l := l) hN) := by
  intro e f h
  have hlayer : e.1.1 = f.1.1 :=
    congrArg (fun z : LayeredDeBruijnEdge N l => z.1.1) h
  have hbranch : e.2 = f.2 :=
    congrArg (fun z : LayeredDeBruijnEdge N l => z.2) h
  apply Prod.ext
  · apply Prod.ext
    · exact hlayer
    · have hcoord := congrArg (fun z : LayeredDeBruijnEdge N l => z.1.2) h
      change deBruijnLayerCoordinate hN e.1.1.1 e.1.2 =
        deBruijnLayerCoordinate hN f.1.1.1 f.1.2 at hcoord
      rw [hlayer] at hcoord
      exact deBruijnLayerCoordinate_injective hN f.1.1.1 hcoord
  · exact hbranch

/-- Away from the last layer (`i + 1 < l`), the target of a wrapped edge out of layer `i` maps to
the next layer and the ordinary de Bruijn neighbor, along the same label, of the source's layer
coordinates. -/
theorem wrappedVertexToLayeredDeBruijn_neighbor
    {N l : ℕ} (hN : 0 < N) (hl : 0 < l)
    (e : WrappedDeBruijnEdge N l)
    (hi : e.1.1.1 + 1 < l) :
    wrappedVertexToLayeredDeBruijn hN
        (wrappedDeBruijnEdgeTarget hN hl e) =
      (wrappedDeBruijnLayerSuccessor hl e.1.1,
        ordinaryDeBruijnNeighbor e.2
          (deBruijnLayerCoordinate hN e.1.1.1 e.1.2)) := by
  have hsuc :
      (wrappedDeBruijnLayerSuccessor hl e.1.1).1 = e.1.1.1 + 1 := by
    simp only [wrappedDeBruijnLayerSuccessor]
    exact Nat.mod_eq_of_lt hi
  apply Prod.ext
  · rfl
  · cases hb : e.2 with
    | false =>
        funext q
        simp only [wrappedDeBruijnEdgeTarget, wrappedDeBruijnNeighbor,
          hb, Bool.false_eq_true, ↓reduceIte, wrappedVertexToLayeredDeBruijn,
          ordinaryDeBruijnNeighbor]
        rw [hsuc]
        exact deBruijnLayerCoordinate_wrappedNeighborZero hN e.1.1.1 e.1.2 q
    | true =>
        funext q
        simp only [wrappedDeBruijnEdgeTarget, wrappedDeBruijnNeighbor,
          hb, ↓reduceIte, wrappedVertexToLayeredDeBruijn,
          ordinaryDeBruijnNeighbor]
        rw [hsuc]
        exact deBruijnLayerCoordinate_wrappedNeighborOne hN e.1.1.1 e.1.2 q

end

end
end PCP.BGHSV04
