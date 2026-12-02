import Games.FeigeKilian.McKayWormald.Lemma35.Reindex
import Games.FeigeKilian.McKayWormald.Lemma34.PrescribedGraph

/-!
# McKay–Wormald: the optional-edge partition in Lemma 3.5

For a fixed double-link graph `D` and a pair `x ≠ x'` that is not an edge of `D`, McKay–Wormald
enlarge the support by the edge `xx'`. The pairings with double-link graph `D` (in the class with
no loops, no triple links and `|E(D)|` double links) then split according to whether `xx'` has
multiplicity zero or one, giving an exact identity between their number and the sum of two graph
class sizes. The asymptotic graph-class ratio is applied to this identity.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- For `x ≠ x'` not adjacent in `D` and a class `i` with no loops, no triple links and `|E(D)|`
double links, the number of pairings of the class with double-link graph `D` is the number of
graphs on the support `D ⊔ xx'` with profile `2D` plus the number with profile `2D + xx'`. -/
theorem mckayWormaldDoubleLinkFiber_card_eq_graphClass_optionalEdge_add
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (D : SimpleGraph (Fin n))
    (x x' : Fin n) (hne : x ≠ x') (hDx : ¬ D.Adj x x')
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0) :
    Fintype.card (mckayWormaldDoubleLinkFiber i D) =
      Fintype.card
          (mckayWormaldGraphClass
            (mckayWormaldLoopedSimpleGraphSupport
              (D ⊔ SimpleGraph.edge x x'))
            (mckayWormaldDoubleProfileMultigraph D)
            (fun _ : Fin n => d)) +
        Fintype.card
          (mckayWormaldGraphClass
            (mckayWormaldLoopedSimpleGraphSupport
              (D ⊔ SimpleGraph.edge x x'))
            (mckayWormaldMultigraphAdd
              (mckayWormaldDoubleProfileMultigraph D)
              (mckayWormaldSimpleGraphMultigraph
                (SimpleGraph.edge x x')))
            (fun _ : Fin n => d)) := by
  let k : Fin n → ℕ := fun _ => d
  let C := mckayWormaldGraphClass
    (mckayWormaldLoopedSimpleGraphSupport D)
    (mckayWormaldDoubleProfileMultigraph D) k
  let C0 := mckayWormaldGraphClass
    (mckayWormaldLoopedSimpleGraphSupport (D ⊔ SimpleGraph.edge x x'))
    (mckayWormaldDoubleProfileMultigraph D) k
  let C1 := mckayWormaldGraphClass
    (mckayWormaldLoopedSimpleGraphSupport (D ⊔ SimpleGraph.edge x x'))
    (mckayWormaldMultigraphAdd
      (mckayWormaldDoubleProfileMultigraph D)
      (mckayWormaldSimpleGraphMultigraph (SimpleGraph.edge x x'))) k
  have hdisjoint : Disjoint D (SimpleGraph.edge x x') :=
    (SimpleGraph.disjoint_edge D).2 hDx
  have hnotDsupport :
      ¬ (mckayWormaldLoopedSimpleGraphSupport D).Adj x x' := by
    simp [mckayWormaldLoopedSimpleGraphSupport, hne, hDx]
  have hEdgeAdj (u v : Fin n) :
      (SimpleGraph.edge x x').Adj u v ↔
        ((u = x ∧ v = x') ∨ (u = x' ∧ v = x)) ∧ u ≠ v := by
    exact SimpleGraph.edge_adj x x' u v
  have hEdgeAtEndpoints : (SimpleGraph.edge x x').Adj x x' := by
    rw [hEdgeAdj]
    exact ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
  have hcell_le (p : C) :
      mckayWormaldCellMultiplicity k p.1 x x' ≤ 1 := by
    exact p.2.2 x x' hnotDsupport
  have hcell_zero (p : C) :
      mckayWormaldCellMultiplicity k p.1 x x' = 0 ∨
        mckayWormaldCellMultiplicity k p.1 x x' = 1 := by
    have h := Nat.eq_zero_or_pos (mckayWormaldCellMultiplicity k p.1 x x')
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Nat.le_antisymm (hcell_le p) (Nat.one_le_iff_ne_zero.mpr
        (Nat.ne_of_gt h)))
  let hC0_of_C : ∀ (p : C),
      mckayWormaldCellMultiplicity k p.1 x x' = 0 → C0 :=
    fun p hz => by
      refine ⟨p.1, ?_⟩
      constructor
      · intro u v huv
        change u = v ∨ (D ⊔ SimpleGraph.edge x x').Adj u v at huv
        rcases huv with huv | huv
        · subst v
          have hold := p.2.1 u u (by
            change u = u ∨ D.Adj u u
            exact Or.inl rfl)
          simpa [mckayWormaldRequiredCellMultiplicity,
            mckayWormaldDoubleProfileMultigraph] using hold
        · rw [SimpleGraph.sup_adj] at huv
          rcases huv with hD | hE
          · have hD' := p.2.1 u v (by
              change u = v ∨ D.Adj u v
              exact Or.inr hD)
            simpa [mckayWormaldRequiredCellMultiplicity,
              mckayWormaldDoubleProfileMultigraph] using hD'
          · have hE' := (hEdgeAdj u v).mp hE
            have hDnot : ¬ D.Adj u v := by
              intro hD
              rcases hE'.1 with hE' | hE'
              · exact hDx (by simpa [hE'.1, hE'.2] using hD)
              · have hDx' : D.Adj x' x := by
                  simpa [hE'.1, hE'.2] using hD
                exact hDx ((D.adj_comm x x').mpr hDx')
            have hzero :
                mckayWormaldCellMultiplicity k p.1 u v = 0 := by
              rcases hE' with hE' | hE'
              · simpa [hE'.1, hE'.2] using hz
              · rw [mckayWormaldCellMultiplicity_comm k p.1 u v]
                simpa [hE'.1, hE'.2] using hz
            have hreq :
                mckayWormaldRequiredCellMultiplicity
                  (mckayWormaldDoubleProfileMultigraph D) u v = 0 := by
              simp [mckayWormaldRequiredCellMultiplicity,
                mckayWormaldDoubleProfileMultigraph, hDnot, hE'.2]
            exact hzero.trans hreq.symm
      · intro u v huv
        have hnotD : ¬ (mckayWormaldLoopedSimpleGraphSupport D).Adj u v := by
          intro hD
          apply huv
          change u = v ∨ (D ⊔ SimpleGraph.edge x x').Adj u v
          change u = v ∨ D.Adj u v at hD
          rcases hD with hEq | hD
          · exact Or.inl hEq
          · rw [SimpleGraph.sup_adj]
            exact Or.inr (Or.inl hD)
        exact p.2.2 u v hnotD
  let hC1_of_C : ∀ (p : C),
      mckayWormaldCellMultiplicity k p.1 x x' = 1 → C1 :=
    fun p hone => by
      refine ⟨p.1, ?_⟩
      constructor
      · intro u v huv
        change u = v ∨ (D ⊔ SimpleGraph.edge x x').Adj u v at huv
        rcases huv with huv | huv
        · subst v
          have hold := p.2.1 u u (by
            change u = u ∨ D.Adj u u
            exact Or.inl rfl)
          simpa [mckayWormaldRequiredCellMultiplicity,
            mckayWormaldDoubleProfileMultigraph,
            mckayWormaldMultigraphAdd,
            mckayWormaldSimpleGraphMultigraph] using hold
        · rw [SimpleGraph.sup_adj] at huv
          rcases huv with hD | hE
          · have hD' := p.2.1 u v (by
              change u = v ∨ D.Adj u v
              exact Or.inr hD)
            have hEzero : ¬ (SimpleGraph.edge x x').Adj u v := by
              intro hE'
              exact (hDx (by
                have hpair := (hEdgeAdj u v).mp hE'
                rcases hpair.1 with hpair | hpair
                · simpa [hpair.1, hpair.2] using hD
                · have hDx' : D.Adj x' x := by
                    simpa [hpair.1, hpair.2] using hD
                  exact (D.adj_comm x x').mpr hDx')).elim
            have hneuv : u ≠ v := SimpleGraph.ne_of_adj D hD
            have htarget :
                mckayWormaldRequiredCellMultiplicity
                  (mckayWormaldMultigraphAdd
                    (mckayWormaldDoubleProfileMultigraph D)
                    (mckayWormaldSimpleGraphMultigraph
                      (SimpleGraph.edge x x'))) u v =
                  mckayWormaldRequiredCellMultiplicity
                    (mckayWormaldDoubleProfileMultigraph D) u v := by
              simp [mckayWormaldRequiredCellMultiplicity,
                mckayWormaldMultigraphAdd,
                mckayWormaldDoubleProfileMultigraph,
                mckayWormaldSimpleGraphMultigraph, hD, hEzero, hneuv]
            exact hD'.trans htarget.symm
          · have hE' := (hEdgeAdj u v).mp hE
            have hD' : ¬ D.Adj u v := by
              intro hDuv
              rcases hE'.1 with hE' | hE'
              · exact hDx (by simpa [hE'.1, hE'.2] using hDuv)
              · have hDx' : D.Adj x' x := by
                  simpa [hE'.1, hE'.2] using hDuv
                exact hDx ((D.adj_comm x x').mpr hDx')
            have hone' :
                mckayWormaldCellMultiplicity k p.1 u v = 1 := by
              rcases hE' with hE' | hE'
              · simpa [hE'.1, hE'.2] using hone
              · rw [mckayWormaldCellMultiplicity_comm k p.1 u v]
                simpa [hE'.1, hE'.2] using hone
            have htarget :
                mckayWormaldRequiredCellMultiplicity
                  (mckayWormaldMultigraphAdd
                    (mckayWormaldDoubleProfileMultigraph D)
                    (mckayWormaldSimpleGraphMultigraph
                      (SimpleGraph.edge x x'))) u v = 1 := by
              simp [mckayWormaldRequiredCellMultiplicity,
                mckayWormaldMultigraphAdd,
                mckayWormaldDoubleProfileMultigraph,
                mckayWormaldSimpleGraphMultigraph, hD', hE'.2, hE]
            rw [htarget]
            exact hone'
      · intro u v huv
        have hnotD : ¬ (mckayWormaldLoopedSimpleGraphSupport D).Adj u v := by
          intro hD
          apply huv
          change u = v ∨ (D ⊔ SimpleGraph.edge x x').Adj u v
          change u = v ∨ D.Adj u v at hD
          rcases hD with hEq | hD
          · exact Or.inl hEq
          · rw [SimpleGraph.sup_adj]
            exact Or.inr (Or.inl hD)
        exact p.2.2 u v hnotD
  let hC_of_C0 : C0 → C := fun p => by
    refine ⟨p.1, ?_⟩
    constructor
    · intro u v huv
      change u = v ∨ D.Adj u v at huv
      apply p.2.1 u v
      change u = v ∨ (D ⊔ SimpleGraph.edge x x').Adj u v
      rcases huv with hEq | hD
      · exact Or.inl hEq
      · rw [SimpleGraph.sup_adj]
        exact Or.inr (Or.inl hD)
    · intro u v huv
      change ¬ (u = v ∨ D.Adj u v) at huv
      have hneuv : u ≠ v := by
        intro hEq
        exact huv (Or.inl hEq)
      have hnonD : ¬ D.Adj u v := by
        intro hD
        exact huv (Or.inr hD)
      by_cases htarget : (D ⊔ SimpleGraph.edge x x').Adj u v
      · have hzero := p.2.1 u v (by
          change u = v ∨ (D ⊔ SimpleGraph.edge x x').Adj u v
          exact Or.inr htarget)
        have hreq :
            mckayWormaldRequiredCellMultiplicity
              (mckayWormaldDoubleProfileMultigraph D) u v = 0 := by
          simp [mckayWormaldRequiredCellMultiplicity,
            mckayWormaldDoubleProfileMultigraph, hneuv, hnonD]
        rw [hreq] at hzero
        exact hzero.le.trans (Nat.zero_le 1)
      · apply p.2.2 u v
        intro hL
        change u = v ∨ (D ⊔ SimpleGraph.edge x x').Adj u v at hL
        rcases hL with hEq | hG
        · exact huv (Or.inl hEq)
        · exact htarget hG
  let hC_of_C1 : C1 → C := fun p => by
    refine ⟨p.1, ?_⟩
    constructor
    · intro u v huv
      change u = v ∨ D.Adj u v at huv
      rcases huv with hEq | hD
      · subst v
        have hval := p.2.1 u u (by
          change u = u ∨ (D ⊔ SimpleGraph.edge x x').Adj u u
          exact Or.inl rfl)
        simpa [mckayWormaldRequiredCellMultiplicity,
          mckayWormaldMultigraphAdd,
          mckayWormaldDoubleProfileMultigraph,
          mckayWormaldSimpleGraphMultigraph] using hval
      · have hEzero : ¬ (SimpleGraph.edge x x').Adj u v := by
          intro hE
          rcases (hEdgeAdj u v).mp hE with ⟨hE, _⟩
          rcases hE with hE | hE
          · exact hDx (by simpa [hE.1, hE.2] using hD)
          · have hDx' : D.Adj x' x := by
              simpa [hE.1, hE.2] using hD
            exact hDx ((D.adj_comm x x').mpr hDx')
        have hneuv : u ≠ v := SimpleGraph.ne_of_adj D hD
        have hval := p.2.1 u v (by
          change u = v ∨ (D ⊔ SimpleGraph.edge x x').Adj u v
          exact Or.inr (by
            rw [SimpleGraph.sup_adj]
            exact Or.inl hD))
        have htarget :
            mckayWormaldRequiredCellMultiplicity
              (mckayWormaldMultigraphAdd
                (mckayWormaldDoubleProfileMultigraph D)
                (mckayWormaldSimpleGraphMultigraph
                  (SimpleGraph.edge x x'))) u v =
              mckayWormaldRequiredCellMultiplicity
                (mckayWormaldDoubleProfileMultigraph D) u v := by
          simp [mckayWormaldRequiredCellMultiplicity,
            mckayWormaldMultigraphAdd,
            mckayWormaldDoubleProfileMultigraph,
            mckayWormaldSimpleGraphMultigraph, hD, hEzero, hneuv]
        exact hval.trans htarget
    · intro u v huv
      change ¬ (u = v ∨ D.Adj u v) at huv
      by_cases htarget : (D ⊔ SimpleGraph.edge x x').Adj u v
      · have hval := p.2.1 u v (by
          change u = v ∨ (D ⊔ SimpleGraph.edge x x').Adj u v
          exact Or.inr htarget)
        have hnonD : ¬ D.Adj u v := by
          intro hD
          exact huv (Or.inr hD)
        have hneuv : u ≠ v := by
          intro huv'
          exact huv (Or.inl huv')
        have hle :
            mckayWormaldRequiredCellMultiplicity
            (mckayWormaldMultigraphAdd
              (mckayWormaldDoubleProfileMultigraph D)
              (mckayWormaldSimpleGraphMultigraph
                (SimpleGraph.edge x x'))) u v ≤ 1 := by
          by_cases hE : (SimpleGraph.edge x x').Adj u v
          · have hE' := (hEdgeAdj u v).mp hE
            simp [mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd,
              mckayWormaldDoubleProfileMultigraph,
              mckayWormaldSimpleGraphMultigraph, hnonD, hneuv, hE]
          · simp [mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd,
              mckayWormaldDoubleProfileMultigraph,
              mckayWormaldSimpleGraphMultigraph, hnonD, hneuv, hE]
        exact hval.le.trans hle
      · apply p.2.2 u v
        intro hL
        change u = v ∨ (D ⊔ SimpleGraph.edge x x').Adj u v at hL
        rcases hL with hEq | hG
        · exact huv (Or.inl hEq)
        · exact htarget hG
  have hC0_of_C_val (p : C) (hz :
      mckayWormaldCellMultiplicity k p.1 x x' = 0) :
      (hC0_of_C p hz).1 = p.1 := by
    simp only [hC0_of_C]
  have hC1_of_C_val (p : C) (hone :
      mckayWormaldCellMultiplicity k p.1 x x' = 1) :
      (hC1_of_C p hone).1 = p.1 := by
    simp only [hC1_of_C]
  have hC_of_C0_val (p : C0) : (hC_of_C0 p).1 = p.1 := by
    simp only [hC_of_C0]
  have hC_of_C1_val (p : C1) : (hC_of_C1 p).1 = p.1 := by
    simp only [hC_of_C1]
  let e : C ≃ C0 ⊕ C1 :=
    { toFun := fun p =>
        if h : mckayWormaldCellMultiplicity k p.1 x x' = 0 then
          Sum.inl (hC0_of_C p h)
        else
          Sum.inr (hC1_of_C p (by
            have hcases := hcell_zero p
            omega))
      invFun := fun p =>
        match p with
        | Sum.inl p => hC_of_C0 p
        | Sum.inr p => hC_of_C1 p
      left_inv := by
        intro p
        apply Subtype.ext
        by_cases hzero : mckayWormaldCellMultiplicity k p.1 x x' = 0
        · have hzero' :
              mckayWormaldCellMultiplicity k
                (hC_of_C0 (hC0_of_C p hzero)).1 x x' = 0 := by
            rw [hC_of_C0_val (hC0_of_C p hzero)]
            rw [hC0_of_C_val p hzero]
            exact hzero
          dsimp
          rw [dite_eq_left hzero']
        · have hone : mckayWormaldCellMultiplicity k p.1 x x' = 1 := by
            rcases hcell_zero p with h | h
            · exact (hzero h).elim
            · exact h
          have hone' :
              mckayWormaldCellMultiplicity k
                (hC_of_C1 (hC1_of_C p hone)).1 x x' = 1 := by
            rw [hC_of_C1_val (hC1_of_C p hone)]
            rw [hC1_of_C_val p hone]
            exact hone
          have hnotzero :
              ¬mckayWormaldCellMultiplicity k
                (hC_of_C1 (hC1_of_C p hone)).1 x x' = 0 := by
            intro hzero
            omega
          dsimp
          rw [dite_eq_right hnotzero]
      right_inv := by
        intro p
        rcases p with p | p
        · have hzero : mckayWormaldCellMultiplicity k p.1 x x' = 0 := by
            have h := p.2.1 x x' (by
              change x = x' ∨ (D ⊔ SimpleGraph.edge x x').Adj x x'
              exact Or.inr (by
                rw [SimpleGraph.sup_adj]
                exact Or.inr hEdgeAtEndpoints) )
            simp [mckayWormaldRequiredCellMultiplicity,
              mckayWormaldDoubleProfileMultigraph, hne, hDx] at h
            simpa using h
          have hzero' :
              mckayWormaldCellMultiplicity k (hC_of_C0 p).1 x x' = 0 := by
            rw [hC_of_C0_val p]
            exact hzero
          dsimp
          rw [dite_eq_left hzero']
          apply congrArg Sum.inl
          apply Subtype.ext
          exact (hC0_of_C_val (hC_of_C0 p) hzero').trans (hC_of_C0_val p)
        · have hone : mckayWormaldCellMultiplicity k p.1 x x' = 1 := by
            have h := p.2.1 x x' (by
              change x = x' ∨ (D ⊔ SimpleGraph.edge x x').Adj x x'
              exact Or.inr (by
                rw [SimpleGraph.sup_adj]
                exact Or.inr hEdgeAtEndpoints) )
            simp [mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd,
              mckayWormaldDoubleProfileMultigraph,
              mckayWormaldSimpleGraphMultigraph, hne, hDx,
              hEdgeAtEndpoints] at h
            simpa using h
          have hone' :
              mckayWormaldCellMultiplicity k (hC_of_C1 p).1 x x' = 1 := by
            rw [hC_of_C1_val p]
            exact hone
          have hnotzero :
              ¬mckayWormaldCellMultiplicity k (hC_of_C1 p).1 x x' = 0 := by
            intro hzero
            omega
          dsimp
          rw [dite_eq_right hnotzero]
          apply congrArg Sum.inr
          apply Subtype.ext
          exact (hC1_of_C_val (hC_of_C1 p) hone').trans (hC_of_C1_val p) }
  have hcard : Fintype.card C = Fintype.card C0 + Fintype.card C1 := by
    rw [Fintype.card_congr e, Fintype.card_sum]
  change Fintype.card (mckayWormaldDoubleLinkFiber i D) =
    Fintype.card C0 + Fintype.card C1
  rw [← hcard]
  exact (mckayWormaldGraphClass_doubleProfile_card_eq_doubleLinkFiber_card
    i D hiell hidouble hit).symm

end
end
end Games.FeigeKilian
