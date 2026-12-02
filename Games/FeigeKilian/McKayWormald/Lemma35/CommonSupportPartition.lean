import Games.FeigeKilian.McKayWormald.Lemma35.GraphClassPartition

/-!
# McKay--Wormald: common-support partition for Lemma 3.5

The two residual completions in Lemma 3.5 are presented with opposite orders of the
candidate edges.  This file transports both optional-edge partitions to the same support
graph, so their four class cardinalities can be combined without hiding an equality transport.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The two exact `N[R + e] = C₀ + C₁` equations in one common support. -/
theorem mckayWormaldLemma35_commonSupport_partition
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (R : SimpleGraph (Fin n)) (v w x x' : Fin n)
    (hvw : v ≠ w) (hxx : x ≠ x')
    (hD1xx : ¬ (R ⊔ SimpleGraph.edge v w).Adj x x')
    (hD2vw : ¬ (R ⊔ SimpleGraph.edge x x').Adj v w)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble1 : (i.2.1.1 : ℕ) =
      (R ⊔ SimpleGraph.edge v w).edgeFinset.card)
    (hidouble2 : (i.2.1.1 : ℕ) =
      (R ⊔ SimpleGraph.edge x x').edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0) :
    Fintype.card
        (mckayWormaldDoubleLinkFiber i
          (R ⊔ SimpleGraph.edge v w)) =
      Fintype.card
          (mckayWormaldGraphClass
            (mckayWormaldLoopedSimpleGraphSupport
              ((R ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge x x'))
            (mckayWormaldDoubleProfileMultigraph
              (R ⊔ SimpleGraph.edge v w))
            (fun _ : Fin n => d)) +
        Fintype.card
          (mckayWormaldGraphClass
            (mckayWormaldLoopedSimpleGraphSupport
              ((R ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge x x'))
            (mckayWormaldMultigraphAdd
              (mckayWormaldDoubleProfileMultigraph
                (R ⊔ SimpleGraph.edge v w))
              (mckayWormaldSimpleGraphMultigraph
                (SimpleGraph.edge x x')))
            (fun _ : Fin n => d))
    ∧
    Fintype.card
        (mckayWormaldDoubleLinkFiber i
          (R ⊔ SimpleGraph.edge x x')) =
      Fintype.card
          (mckayWormaldGraphClass
            (mckayWormaldLoopedSimpleGraphSupport
              ((R ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge x x'))
            (mckayWormaldDoubleProfileMultigraph
              (R ⊔ SimpleGraph.edge x x'))
            (fun _ : Fin n => d)) +
        Fintype.card
          (mckayWormaldGraphClass
            (mckayWormaldLoopedSimpleGraphSupport
              ((R ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge x x'))
            (mckayWormaldMultigraphAdd
              (mckayWormaldDoubleProfileMultigraph
                (R ⊔ SimpleGraph.edge x x'))
              (mckayWormaldSimpleGraphMultigraph
                (SimpleGraph.edge v w)))
            (fun _ : Fin n => d)) := by
  let D1 := R ⊔ SimpleGraph.edge v w
  let D2 := R ⊔ SimpleGraph.edge x x'
  let G1 := D1 ⊔ SimpleGraph.edge x x'
  let G2 := D2 ⊔ SimpleGraph.edge v w
  let L := mckayWormaldLoopedSimpleGraphSupport G1
  have hG : G1 = G2 := by
    ext u z
    simp [G1, G2, D1, D2, SimpleGraph.sup_adj, or_assoc, or_left_comm, or_comm]
  have hL : mckayWormaldLoopedSimpleGraphSupport G2 = L := by
    dsimp [L]
    exact congrArg mckayWormaldLoopedSimpleGraphSupport hG.symm
  have hpart1 := mckayWormaldDoubleLinkFiber_card_eq_graphClass_optionalEdge_add
    i D1 x x' hxx hD1xx hiell (by simpa [D1] using hidouble1) hit
  have hpart2 := mckayWormaldDoubleLinkFiber_card_eq_graphClass_optionalEdge_add
    i D2 v w hvw hD2vw hiell (by simpa [D2] using hidouble2) hit
  rw [hL] at hpart2
  constructor
  · simpa [D1, G1, L] using hpart1
  · simpa [D2, G1, L] using hpart2

end
end
end Games.FeigeKilian
