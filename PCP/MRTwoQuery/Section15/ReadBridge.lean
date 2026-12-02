import PCP.MRTwoQuery.Section18

/-!
# The §15 read law, reduced to reading soundness

`Section18ReadBridge` (the curried form of `Section18MessageReadIdentity`, the message-read
identity of Proposition 18.2 of Moshkovitz–Raz, "Two Query PCP with Sub-Constant Error")
says that on every composed edge the composed evaluation agrees with the message transport of
the outer message read there.  This file splits it into two halves.

* `section18_readBridge_innerHalf`: the composed evaluation at a vertex slot equals
  `composedValueEquiv` of the list-decoded inner message `fin` at the inner reader's queried
  point.  It follows directly from the hypothesis that the inner edge reads `fin`.
* `section18_readBridge_of_readingSoundness`: the full `Section18ReadBridge`, assuming the
  proposition `Section18ReadingSoundness`, the soundness counterpart of
  `Section18Geometry.reading_consistency`.  For the §15 RM ◇ Had construction this is the
  value identity between the Hadamard symbol of the inner message and the transport of the
  outer message.
-/

namespace PCP.MRTwoQuery
section

noncomputable section



/-- Reading soundness, the soundness counterpart of `Section18Geometry.reading_consistency`:
the proposition that, whenever the outer right reader reads `fout` with target
`innerMsgToOuterTarget fin`, the `𝕃`-symbol of the list-decoded inner message `fin` at the
vertex queried point `⟨p_q, y⟩` is carried by `composedValueEquiv` to the value of
`messageTransport fout` at the composed tuple point.  For the §15/§17 RM ◇ Had construction
this is the value identity relating the Hadamard encoding of the inner message to the outer
Reed-Muller codeword.  It constrains only the maps `messageTransport`,
`innerMsgToOuterTarget` and `composedValueEquiv` of `geom`; it is the hypothesis of
`section18_readBridge_of_readingSoundness`. -/
def Section18ReadingSoundness (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point) :
    Prop :=
  ∀ (e : section18ComposedEdge input geom tupleD)
    (fin : input.inner.sourceDomain.Decoded)
    (fout : input.outer.sourceDomain.Decoded)
    (CAout : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A →
      (input.outer.instanceOf (geom.outerTuple input tupleD)).SigmaA.Decoded),
    (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
        CAout (fun _b_out => geom.innerMsgToOuterTarget fin) e.1 fout →
    ∀ q : Fin input.outer.tupleArity,
      geom.composedValueEquiv
        (fin.1
          (geom.innerPointEquiv.symm
            (geom.targetEvalPoints (geom.outerTuple input tupleD)
                ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e.1) q,
              (geom.composedPointEquiv (tupleD
                ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.tupleIndex
                  ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e.1))
                q)).2)))
        = (geom.messageTransport fout).1
            (tupleD (section18ComposedTupleIndex input geom tupleD e) q)

/-- The inner half of the read law: if the inner edge `e.2` reads `fin`, the composed
evaluation at a vertex slot `q` equals `composedValueEquiv` of `fin`'s value at the inner
reader's queried point. -/
theorem section18_readBridge_innerHalf (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)
    (e : section18ComposedEdge input geom tupleD)
    (fin : input.inner.sourceDomain.Decoded)
    (hInner :
      (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
        (section18InducedInnerCA input geom tupleD e.1 CA)
        (section18InducedInnerCB input geom tupleD e.1 CB) e.2 fin)
    (q : Fin input.outer.tupleArity) :
    section18ComposedEval input geom tupleD e
        (CA ((section18ComposedGraph input geom tupleD).left e)) q
      = geom.composedValueEquiv
          (fin.1
            (geom.innerPointEquiv.symm
              (geom.targetEvalPoints (geom.outerTuple input tupleD)
                  ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e.1) q,
                (geom.composedPointEquiv (tupleD
                  ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.tupleIndex
                    ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e.1))
                  q)).2))) := by
  -- The inner-reads hypothesis is, by definition, a per-slot evaluation identity.
  have hInner' :
      ∀ j : Fin input.inner.tupleArity,
        (input.inner.instanceOf (section18FiberTuple input geom tupleD e.1)).eval
            ((section18InnerInstance input geom tupleD e.1).left e.2)
            (section18InducedInnerCA input geom tupleD e.1 CA
              ((section18InnerInstance input geom tupleD e.1).left e.2)) j
          = fin.1 (section18FiberTuple input geom tupleD e.1
              (input.inner.uniformStructure.tupleIndex
                ((section18InnerInstance input geom tupleD e.1).left e.2)) j) := hInner
  -- The composed eval, unfolded, is `composedValueEquiv` of the inner eval at the vertex slot.
  rw [section18ComposedEval]
  refine congrArg geom.composedValueEquiv ?_
  -- At the vertex slot, the read hypothesis supplies the evaluation value.
  refine (hInner' (section18VertexSlot input
      ((geom.outEdges (geom.outerTuple input tupleD)
        ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e.1)).symm
        ⟨e.1, rfl⟩) q)).trans ?_
  -- The vertex queried point, with the edge recovered from the `outEdges` round trip, is
  -- the point `fin` is evaluated at.
  refine congrArg fin.1 ?_
  simp only [section18FiberTuple, section18QueriedPoints, section18VertexSlot,
    Equiv.apply_symm_apply]

/-- `Section18ReadBridge` holds whenever `Section18ReadingSoundness` does: the inner half
`section18_readBridge_innerHalf` combined with the outer read. -/
theorem section18_readBridge_of_readingSoundness (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)
    (HRS : Section18ReadingSoundness input geom tupleD) :
    Section18ReadBridge input geom tupleD CA CB := by
  intro e fin fout CAout hInner hOuter q
  rw [section18_readBridge_innerHalf input geom tupleD CA CB e fin hInner q]
  exact HRS e fin fout CAout hOuter q

end

end
end PCP.MRTwoQuery

