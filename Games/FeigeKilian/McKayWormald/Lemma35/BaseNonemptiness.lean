import Games.FeigeKilian.McKayWormald.Lemma35.GraphClassPartition
import Games.FeigeKilian.McKayWormald.Lemma34.SourceNonemptiness

/-!
# McKay--Wormald: Lemma 3.5 source nonemptiness

The fixed-residual ratio in Lemma 3.5 uses the graph class with doubled profile `2D` as the common
base.  The first theorem below supplies the optional-edge base needed for a `C₁ / C₀` correction.
The second shows that the common base class is nonempty, by applying the one-edge reverse-switching
source theorem twice.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- A positive fixed double-link fibre supplies the graph-class source for an absent optional
edge.  This is the nonemptiness fact needed before applying the optional-edge ratio. -/
theorem mckayWormaldLemma35_optionalEdge_base_card_pos_of_fiber_card_pos
    {n d M : ℕ}
    (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hne : x ≠ x') (hDx : ¬ D.Adj x x')
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hglobal :
      mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph D) +
        mckayWormaldCloseSwitchingDeltaPrime
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ SimpleGraph.edge x x'))
          (fun _ : Fin n => d) < M)
    (hfiber : 0 < Fintype.card (mckayWormaldDoubleLinkFiber i D)) :
    0 < Fintype.card
      (mckayWormaldGraphClass
        (mckayWormaldLoopedSimpleGraphSupport
          (D ⊔ SimpleGraph.edge x x'))
        (mckayWormaldDoubleProfileMultigraph D)
        (fun _ : Fin n => d)) := by
  have hfull : 0 < Fintype.card
      (mckayWormaldGraphClass
        (mckayWormaldLoopedSimpleGraphSupport D)
        (mckayWormaldDoubleProfileMultigraph D)
        (fun _ : Fin n => d)) := by
    rw [mckayWormaldGraphClass_doubleProfile_card_eq_doubleLinkFiber_card
      i D hiell hidouble hit]
    exact hfiber
  have hclean : 0 < Fintype.card
      (mckayWormaldCleanResidualGraph (d := d) D) :=
    mckayWormaldFixedD_clean_carrier_card_pos_of_fullGraphClass
      i D hiell hidouble hit hfull
  exact mckayWormaldFixedD_source_card_pos_of_clean_carrier
    i D x x' hiell hidouble hit hne hDx hport hg hglobal hclean

/-- Nonemptiness of the common base class: if the class with doubled profile `2 (R ⊔ xx')` is
nonempty and the global scale condition holds, then the class with doubled profile `2R` is
nonempty.  The proof removes the doubled edge `xx'` (the multiplicity-two profile) by two
reverse switchings. -/
theorem mckayWormaldLemma35_commonBase_card_pos_of_doubleProfile_target
    {n M : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (R : SimpleGraph (Fin n)) (x x' : Fin n)
    (k : Fin n → ℕ)
    (hord : x < x') (hne : x ≠ x') (hRx : ¬ R.Adj x x')
    (hRsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldDoubleProfileMultigraph R) L)
    (hLedge : L.Adj x x')
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hell : 3 ≤ mckayWormaldSupportDegreeMaximum L)
    (hglobal : mckayWormaldMultigraphEdgeCount
        (mckayWormaldDoubleProfileMultigraph R) + 2 +
        mckayWormaldCloseSwitchingDeltaPrime L k < M)
    (htarget : 0 < Fintype.card
      (mckayWormaldGraphClass L
        (mckayWormaldDoubleProfileMultigraph
          (R ⊔ SimpleGraph.edge x x')) k)) :
    0 < Fintype.card
      (mckayWormaldGraphClass L
        (mckayWormaldDoubleProfileMultigraph R) k) := by
  let H := mckayWormaldDoubleProfileMultigraph R
  let S := closeSwitchingSingleEdge x x'
  let H1 := mckayWormaldMultigraphAdd H S
  let H2 := mckayWormaldMultigraphAdd H1 S
  have haddSupport :
      ∀ {A B : MckayWormaldMultigraph (Fin n)},
        mckayWormaldMultigraphSupportedBy A L →
        mckayWormaldMultigraphSupportedBy B L →
        mckayWormaldMultigraphSupportedBy
          (mckayWormaldMultigraphAdd A B) L := by
    intro A B hA hB u v huv
    by_contra hL
    have hA0 : A.multiplicity u v = 0 := by
      by_contra hA0
      exact hL (hA hA0)
    have hB0 : B.multiplicity u v = 0 := by
      by_contra hB0
      exact hL (hB hB0)
    apply huv
    change A.multiplicity u v + B.multiplicity u v = 0
    omega
  have hEsupport : mckayWormaldMultigraphSupportedBy S L := by
    intro u v huv
    have hE : (u = x ∧ v = x') ∨ (u = x' ∧ v = x) := by
      by_contra hE
      apply huv
      simp [S, closeSwitchingSingleEdge, hE]
    rcases hE with hE | hE
    · simpa [hE.1, hE.2] using hLedge
    · simpa [hE.1, hE.2] using (L.adj_comm x x').mp hLedge
  have hH1support : mckayWormaldMultigraphSupportedBy H1 L :=
    haddSupport (by simpa [H] using hRsupport) (by simpa [S] using hEsupport)
  have hH2support : mckayWormaldMultigraphSupportedBy H2 L :=
    haddSupport (by simpa [H1] using hH1support) (by simpa [S] using hEsupport)
  have hSedge : mckayWormaldMultigraphEdgeCount S = 1 :=
    mckayWormaldMultigraphEdgeCount_closeSwitchingSingleEdge_of_lt hord
  have hglobal0 : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldCloseSwitchingDeltaPrime L k < M := by
    have h := hglobal
    dsimp [H] at h ⊢
    omega
  have hglobal1 : mckayWormaldMultigraphEdgeCount H1 +
      mckayWormaldCloseSwitchingDeltaPrime L k < M := by
    have h := hglobal
    dsimp [H, H1, S] at h ⊢
    rw [mckayWormaldMultigraphEdgeCount_add, hSedge]
    omega
  have hden0 : 0 < mckayWormaldCloseSwitchingSafeChoiceCount L H k x x' :=
    mckayWormaldCloseSwitchingSafeChoiceCount_pos_of_global_scale
      L H k M x x' hord hport hg hell hglobal0
  have hden1 : 0 <
      mckayWormaldCloseSwitchingSafeChoiceCount L H1 k x x' :=
    mckayWormaldCloseSwitchingSafeChoiceCount_pos_of_global_scale
      L H1 k M x x' hord hport hg hell hglobal1
  have hreq : ∀ u v : Fin n,
      mckayWormaldRequiredCellMultiplicity H2 u v =
        mckayWormaldRequiredCellMultiplicity
          (mckayWormaldDoubleProfileMultigraph
            (R ⊔ SimpleGraph.edge x x')) u v := by
    intro u v
    calc
      mckayWormaldRequiredCellMultiplicity H2 u v =
          mckayWormaldRequiredCellMultiplicity
            (mckayWormaldMultigraphAdd H
              (mckayWormaldDoubleEdgeMultigraph x x')) u v := by
        dsimp [H, H1, H2, S]
        by_cases huv : u = v
        · subst v
          by_cases hE : (u = x ∧ u = x') ∨ (u = x' ∧ u = x)
          · simp [mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd, closeSwitchingSingleEdge,
              mckayWormaldDoubleEdgeMultigraph, hE]
          · simp [mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd, closeSwitchingSingleEdge,
              mckayWormaldDoubleEdgeMultigraph, hE]
        · by_cases hE : (u = x ∧ v = x') ∨ (u = x' ∧ v = x)
          · simp [mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd, closeSwitchingSingleEdge,
              mckayWormaldDoubleEdgeMultigraph, hE]
          · simp [mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd, closeSwitchingSingleEdge,
              mckayWormaldDoubleEdgeMultigraph, hE]
      _ = mckayWormaldRequiredCellMultiplicity
          (mckayWormaldDoubleProfileMultigraph
            (R ⊔ SimpleGraph.edge x x')) u v :=
        mckayWormaldDoubleProfile_add_doubleEdge_required_eq
          R x x' hne hRx u v
  have htarget2 : 0 < Fintype.card (mckayWormaldGraphClass L H2 k) := by
    let e : mckayWormaldGraphClass L H2 k ≃
        mckayWormaldGraphClass L
          (mckayWormaldDoubleProfileMultigraph
            (R ⊔ SimpleGraph.edge x x')) k :=
      { toFun := fun z => (⟨z.1, by
          constructor
          · intro u v huv
            calc
              mckayWormaldCellMultiplicity k z.1 u v =
                  mckayWormaldRequiredCellMultiplicity H2 u v :=
                z.2.1 u v huv
              _ = mckayWormaldRequiredCellMultiplicity
                  (mckayWormaldDoubleProfileMultigraph
                    (R ⊔ SimpleGraph.edge x x')) u v := hreq u v
          · exact z.2.2⟩ :
          mckayWormaldGraphClass L
            (mckayWormaldDoubleProfileMultigraph
              (R ⊔ SimpleGraph.edge x x')) k)
        invFun := fun z => (⟨z.1, by
          constructor
          · intro u v huv
            calc
              mckayWormaldCellMultiplicity k z.1 u v =
                  mckayWormaldRequiredCellMultiplicity
                    (mckayWormaldDoubleProfileMultigraph
                      (R ⊔ SimpleGraph.edge x x')) u v := z.2.1 u v huv
              _ = mckayWormaldRequiredCellMultiplicity H2 u v := (hreq u v).symm
          · exact z.2.2⟩ :
          mckayWormaldGraphClass L H2 k)
        left_inv := fun z => by
          apply Subtype.ext
          rfl
        right_inv := fun z => by
          apply Subtype.ext
          rfl }
    rw [Fintype.card_congr e]
    exact htarget
  have hmid : 0 < Fintype.card (mckayWormaldGraphClass L H1 k) :=
    mckayWormaldGraphClass_add_singleEdge_base_nonempty_of_target_nonempty
      hord (by simpa [H1] using hH1support) (by simpa [H1, H2] using hH2support)
      (by simpa [H1] using hden1) htarget2
  exact mckayWormaldGraphClass_add_singleEdge_base_nonempty_of_target_nonempty
    hord (by simpa [H] using hRsupport) (by simpa [H1] using hH1support) hden0
    (by simpa [H] using hmid)

end
end
end Games.FeigeKilian
