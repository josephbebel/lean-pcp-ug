import Games.FeigeKilian.McKayWormald.Lemma34.ResidualProbability
import Games.FeigeKilian.McKayWormald.Iteration.ProductNormalization

/-!
# McKay--Wormald: source-class nonemptiness

This file supplies the finite reverse-switching argument needed before the fixed-`D` prescribed-edge
probability can be applied.  Positivity of the clean residual carrier first gives a pairing in the
full fixed-`D` class.  For a missing prescribed edge, that pairing either already avoids the edge,
or is pulled back from the class with the edge added by McKay's reverse switching count.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The exact completion factor turns a positive clean residual carrier into a positive full class. -/
theorem mckayWormaldFixedD_fullGraphClass_card_pos_of_clean_carrier
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hclean : 0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D)) :
    0 < Fintype.card
      (mckayWormaldGraphClass
        (mckayWormaldLoopedSimpleGraphSupport D)
        (mckayWormaldDoubleProfileMultigraph D)
        (fun _ : Fin n => d)) := by
  have hfactor :=
    mckayWormaldDoubleLinkFiber_card_mul_colorFactor_eq_residualGraph_card_mul_factorial_pow
      i D hiell hidouble hit
  have hprod : 0 < Fintype.card (mckayWormaldDoubleLinkFiber i D) *
      2 ^ D.edgeFinset.card := by
    rw [hfactor]
    exact Nat.mul_pos hclean (by positivity)
  have hfiber : 0 < Fintype.card (mckayWormaldDoubleLinkFiber i D) :=
    Nat.pos_of_mul_pos_right hprod
  rw [mckayWormaldGraphClass_doubleProfile_card_eq_doubleLinkFiber_card
    i D hiell hidouble hit]
  exact hfiber

/-- The same exact completion factor reflects positivity back to the clean residual carrier:
a nonempty full fixed-`D` class gives a nonempty clean residual carrier.  The asymptotic
hypotheses supply nonemptiness of the full class in this form. -/
theorem mckayWormaldFixedD_clean_carrier_card_pos_of_fullGraphClass
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hfull : 0 < Fintype.card
      (mckayWormaldGraphClass
        (mckayWormaldLoopedSimpleGraphSupport D)
        (mckayWormaldDoubleProfileMultigraph D)
        (fun _ : Fin n => d))) :
    0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) := by
  have hfiber : 0 < Fintype.card (mckayWormaldDoubleLinkFiber i D) := by
    rw [← mckayWormaldGraphClass_doubleProfile_card_eq_doubleLinkFiber_card
      i D hiell hidouble hit]
    exact hfull
  have hprod : 0 < Fintype.card (mckayWormaldDoubleLinkFiber i D) *
      2 ^ D.edgeFinset.card := by
    exact Nat.mul_pos hfiber (by positivity)
  rw [mckayWormaldDoubleLinkFiber_card_mul_colorFactor_eq_residualGraph_card_mul_factorial_pow
    i D hiell hidouble hit] at hprod
  exact Nat.pos_of_mul_pos_right hprod

/-- McKay's global scale inequality makes the reverse one-edge denominator positive. -/
theorem mckayWormaldCloseSwitchingSafeChoiceCount_pos_of_global_scale
    {n : ℕ} (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ) (M : ℕ)
    (i j : Fin n) (hij : i < j)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hell : 3 ≤ mckayWormaldSupportDegreeMaximum L)
    (hglobal :
      mckayWormaldMultigraphEdgeCount H +
        mckayWormaldCloseSwitchingDeltaPrime L k < M) :
    0 < mckayWormaldCloseSwitchingSafeChoiceCount L H k i j := by
  have hsub :
      mckayWormaldDegreeMaximum k + mckayWormaldSupportDegreeMaximum L - 3 ≤
        mckayWormaldDegreeMaximum k + mckayWormaldSupportDegreeMaximum L - 1 := by
    omega
  have hmul := Nat.mul_le_mul_left (mckayWormaldDegreeMaximum k) hsub
  have hglobal' := hglobal
  unfold mckayWormaldCloseSwitchingDeltaPrime at hglobal'
  have hbound :
      mckayWormaldMultigraphEdgeCount H +
          mckayWormaldDegreeMaximum k *
            (mckayWormaldDegreeMaximum k +
              mckayWormaldSupportDegreeMaximum L - 3) ≤ M := by
    omega
  have hsafe := mckayWormaldCloseSwitchingSafeChoiceCount_eq_of_range
    L H k i j M hij hport hg hell hbound
  have hremaining : 0 <
      M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldDegreeMaximum k *
          (mckayWormaldDegreeMaximum k +
            mckayWormaldSupportDegreeMaximum L - 3) := by
    omega
  rw [hsafe]
  omega

/-- A looped support containing a non-loop edge has support maximum at least three. -/
theorem mckayWormaldLoopedSupEdge_supportDegreeMaximum_ge_three
    {n : ℕ} (D : SimpleGraph (Fin n)) (x x' : Fin n) (hne : x ≠ x') :
    3 ≤ mckayWormaldSupportDegreeMaximum
      (mckayWormaldLoopedSimpleGraphSupport (D ⊔ SimpleGraph.edge x x')) := by
  let G := D ⊔ SimpleGraph.edge x x'
  let L := mckayWormaldLoopedSimpleGraphSupport G
  let f : Fin 2 → {w : Fin n // L.Adj x w} := fun t =>
    if t = 0 then
      ⟨x, L.loop x⟩
    else
      ⟨x', by
        change x = x' ∨ G.Adj x x'
        exact Or.inr (by
          rw [SimpleGraph.sup_adj]
          exact Or.inr ((SimpleGraph.edge_adj x x' x x').mpr
            ⟨Or.inl ⟨rfl, rfl⟩, hne⟩))⟩
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f, hne.symm]
  have hcard : 2 ≤ Fintype.card {w : Fin n // L.Adj x w} := by
    have hle := Fintype.card_le_of_injective f hf
    simpa using hle
  have hdeg : 3 ≤ mckayWormaldSupportDegree L x := by
    simp only [mckayWormaldSupportDegree]
    omega
  have hmax := hdeg.trans (mckayWormaldSupportDegree_le_maximum L x)
  simpa [G, L] using hmax

/-- Positivity of the edge-avoiding source class in McKay's sparse regime. -/
theorem mckayWormaldFixedD_source_card_pos_of_clean_carrier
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
    (hclean : 0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D)) :
    0 < Fintype.card
      (mckayWormaldGraphClass
        (mckayWormaldLoopedSimpleGraphSupport
          (D ⊔ SimpleGraph.edge x x'))
        (mckayWormaldDoubleProfileMultigraph D)
        (fun _ : Fin n => d)) := by
  let G := D ⊔ SimpleGraph.edge x x'
  let L := mckayWormaldLoopedSimpleGraphSupport G
  let H := mckayWormaldDoubleProfileMultigraph D
  let k : Fin n → ℕ := fun _ => d
  have hfull : 0 < Fintype.card (mckayWormaldGraphClass
      (mckayWormaldLoopedSimpleGraphSupport D) H k) := by
    simpa [H, k] using
      (mckayWormaldFixedD_fullGraphClass_card_pos_of_clean_carrier
        i D hiell hidouble hit hclean)
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp hfull
  have hD' : ¬ D.Adj x' x := by
    intro h
    exact hDx ((D.adj_comm x x').mpr h)
  have hL0not : ¬ (mckayWormaldLoopedSimpleGraphSupport D).Adj x x' := by
    intro h
    change x = x' ∨ D.Adj x x' at h
    exact h.elim hne hDx
  have hcell_le : mckayWormaldCellMultiplicity k p.1 x x' ≤ 1 :=
    p.2.2 x x' hL0not
  have hHsupport : mckayWormaldMultigraphSupportedBy H L := by
    simpa [H, G, L] using
      (mckayWormaldDoubleProfileMultigraph_supportedBy_loopedSimpleGraphSupport
        D G (by intro u v huv; exact Or.inl huv))
  have hclosezero_of_old {u v : Fin n}
      (hold : u = v ∨ D.Adj u v) :
      (closeSwitchingSingleEdge x x').multiplicity u v = 0 := by
    rcases hold with rfl | hDuv
    · have hnot : ¬ ((u = x ∧ u = x') ∨ (u = x' ∧ u = x)) := by
        intro h
        rcases h with h | h
        · exact hne (h.1.symm.trans h.2)
        · exact hne (h.2.symm.trans h.1)
      simp [closeSwitchingSingleEdge, hnot]
    · have huv : u ≠ v := SimpleGraph.ne_of_adj D hDuv
      have hnot : ¬ ((u = x ∧ v = x') ∨ (u = x' ∧ v = x)) := by
        intro h
        rcases h with h | h
        · exact hDx (h.1 ▸ h.2 ▸ hDuv)
        · exact hDx ((D.adj_comm x x').mpr (h.2 ▸ h.1 ▸ hDuv))
      simp [closeSwitchingSingleEdge, hnot]
  have hreq_old {u v : Fin n} (hold : u = v ∨ D.Adj u v) :
      mckayWormaldRequiredCellMultiplicity
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge x x')) u v =
        mckayWormaldRequiredCellMultiplicity H u v := by
    have hclose := hclosezero_of_old hold
    rcases hold with rfl | hDuv
    · simp [mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
        hclose]
    · have huv : u ≠ v := SimpleGraph.ne_of_adj D hDuv
      simp [mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
        hclose, huv]
  have hreq_zero :
      mckayWormaldRequiredCellMultiplicity H x x' = 0 := by
    rw [mckayWormaldDoubleProfileMultigraph_required_eq_multiplicity]
    simp [mckayWormaldDoubleProfileMultigraph, hDx]
  have hreq_zero' :
      mckayWormaldRequiredCellMultiplicity H x' x = 0 := by
    rw [mckayWormaldDoubleProfileMultigraph_required_eq_multiplicity]
    simp [mckayWormaldDoubleProfileMultigraph, hD']
  have hHzero : H.multiplicity x x' = 0 := by
    change (mckayWormaldDoubleProfileMultigraph D).multiplicity x x' = 0
    simp [mckayWormaldDoubleProfileMultigraph, hDx]
  have hHzero' : H.multiplicity x' x = 0 := by
    change (mckayWormaldDoubleProfileMultigraph D).multiplicity x' x = 0
    simp [mckayWormaldDoubleProfileMultigraph, hD']
  have hreq_one :
      mckayWormaldRequiredCellMultiplicity
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge x x')) x x' = 1 := by
    simp [mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
      closeSwitchingSingleEdge, hHzero, hne]
  have hreq_one' :
      mckayWormaldRequiredCellMultiplicity
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge x x')) x' x = 1 := by
    simp [mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
      closeSwitchingSingleEdge, hHzero', hne.symm]
  have hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge x x')) L := by
    intro u v huv
    by_cases hHzero : H.multiplicity u v = 0
    · have hCnonzero : (closeSwitchingSingleEdge x x').multiplicity u v ≠ 0 := by
        intro hCzero
        apply huv
        simp [mckayWormaldMultigraphAdd, hHzero, hCzero]
      have hEdge : (u = x ∧ v = x') ∨ (u = x' ∧ v = x) := by
        by_contra hnot
        apply hCnonzero
        simp [closeSwitchingSingleEdge, hnot]
      change u = v ∨ G.Adj u v
      exact Or.inr (by
        rw [SimpleGraph.sup_adj]
        rcases hEdge with hEdge | hEdge
        · exact Or.inr ((SimpleGraph.edge_adj x x' u v).mpr
            ⟨Or.inl hEdge, hEdge.1 ▸ hEdge.2 ▸ hne⟩)
        · exact Or.inr ((SimpleGraph.edge_adj x x' u v).mpr
            ⟨Or.inr hEdge, hEdge.2 ▸ hEdge.1 ▸ hne.symm⟩))
    · exact hHsupport hHzero
  have hsource_of_zero :
      mckayWormaldCellMultiplicity k p.1 x x' = 0 →
        0 < Fintype.card (mckayWormaldGraphClass L H k) := by
    intro hzero
    have hp : mckayWormaldGraphClass L H k := by
      refine ⟨p.1, ?_⟩
      constructor
      · intro u v huv
        change u = v ∨ G.Adj u v at huv
        rcases huv with huv | huv
        · exact p.2.1 u v (by
            change u = v ∨ D.Adj u v
            exact Or.inl huv)
        · rw [SimpleGraph.sup_adj] at huv
          rcases huv with hDuv | hedge
          · exact p.2.1 u v (by
              change u = v ∨ D.Adj u v
              exact Or.inr hDuv)
          · have hedge' := (SimpleGraph.edge_adj x x' u v).mp hedge
            rcases hedge' with hedge' | hedge'
            · rcases hedge' with ⟨hu, hv⟩
              subst u
              subst v
              exact hzero.trans hreq_zero.symm
            · rcases hedge' with ⟨hu, hv⟩
              subst u
              subst v
              exact (mckayWormaldCellMultiplicity_comm k p.1 x' x).trans
                (hzero.trans hreq_zero'.symm)
      · intro u v huv
        apply p.2.2 u v
        intro hL0
        apply huv
        change u = v ∨ G.Adj u v
        rcases (show u = v ∨ D.Adj u v from hL0) with huv | hDuv
        · exact Or.inl huv
        · exact Or.inr (by
            rw [SimpleGraph.sup_adj]
            exact Or.inl hDuv)
    exact Fintype.card_pos_iff.mpr ⟨hp⟩
  have hsource_of_one :
      mckayWormaldCellMultiplicity k p.1 x x' = 1 →
        0 < Fintype.card
          (mckayWormaldGraphClass L
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge x x')) k) := by
    intro hone
    have hp : mckayWormaldGraphClass L
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge x x')) k := by
      refine ⟨p.1, ?_⟩
      constructor
      · intro u v huv
        change u = v ∨ G.Adj u v at huv
        rcases huv with huv | huv
        · have hold : u = v ∨ D.Adj u v := Or.inl huv
          exact (p.2.1 u v (by
            change u = v ∨ D.Adj u v
            exact hold)).trans (hreq_old hold).symm
        · rw [SimpleGraph.sup_adj] at huv
          rcases huv with hDuv | hedge
          · have hold : u = v ∨ D.Adj u v := Or.inr hDuv
            exact (p.2.1 u v (by
              change u = v ∨ D.Adj u v
              exact hold)).trans (hreq_old hold).symm
          · have hedge' := (SimpleGraph.edge_adj x x' u v).mp hedge
            rcases hedge' with hedge' | hedge'
            · rcases hedge' with ⟨hu, hv⟩
              subst u
              subst v
              exact hone.trans hreq_one.symm
            · rcases hedge' with ⟨hu, hv⟩
              subst u
              subst v
              exact (mckayWormaldCellMultiplicity_comm k p.1 x' x).trans
                (hone.trans hreq_one'.symm)
      · intro u v huv
        apply p.2.2 u v
        intro hL0
        apply huv
        change u = v ∨ G.Adj u v
        rcases (show u = v ∨ D.Adj u v from hL0) with huv | hDuv
        · exact Or.inl huv
        · exact Or.inr (by
            rw [SimpleGraph.sup_adj]
            exact Or.inl hDuv)
    exact Fintype.card_pos_iff.mpr ⟨hp⟩
  have hhell : 3 ≤ mckayWormaldSupportDegreeMaximum L := by
    simpa [G, L] using
      (mckayWormaldLoopedSupEdge_supportDegreeMaximum_ge_three D x x' hne)
  have hglobal' :
      mckayWormaldMultigraphEdgeCount H +
        mckayWormaldCloseSwitchingDeltaPrime L k < M := by
    simpa [G, H, L, k] using hglobal
  have hden_of_lt : ∀ {a b : Fin n}, a < b →
      0 < mckayWormaldCloseSwitchingSafeChoiceCount L H k a b := by
    intro a b hab
    exact mckayWormaldCloseSwitchingSafeChoiceCount_pos_of_global_scale
      L H k M a b hab hport hg hhell hglobal'
  by_cases hzero : mckayWormaldCellMultiplicity k p.1 x x' = 0
  · have hsource := hsource_of_zero hzero
    simpa [G, L, H, k] using hsource
  · have hone : mckayWormaldCellMultiplicity k p.1 x x' = 1 := by
      omega
    have htarget := hsource_of_one hone
    have hedge_comm : closeSwitchingSingleEdge x' x =
        closeSwitchingSingleEdge x x' := by
      have hmult (u v : Fin n) :
          (closeSwitchingSingleEdge x' x).multiplicity u v =
            (closeSwitchingSingleEdge x x').multiplicity u v := by
        simp [closeSwitchingSingleEdge, or_comm]
      cases hA : closeSwitchingSingleEdge x' x with
      | mk m hm =>
        cases hB : closeSwitchingSingleEdge x x' with
        | mk m' hm' =>
          simp only [hA, hB] at hmult ⊢
          have hm_eq : m = m' := by
            funext u v
            exact hmult u v
          subst m'
          rfl
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact mckayWormaldGraphClass_add_singleEdge_base_nonempty_of_target_nonempty
        hlt hHsupport hKsupport (hden_of_lt hlt) htarget
    · have hKsupport' : mckayWormaldMultigraphSupportedBy
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge x' x)) L := by
        rw [hedge_comm]
        exact hKsupport
      have htarget' : 0 < Fintype.card
          (mckayWormaldGraphClass L
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge x' x)) k) := by
        rw [hedge_comm]
        exact htarget
      have hden' : 0 <
          mckayWormaldCloseSwitchingSafeChoiceCount L H k x' x := by
        exact hden_of_lt hgt
      exact mckayWormaldGraphClass_add_singleEdge_base_nonempty_of_target_nonempty
        hgt hHsupport hKsupport' hden' htarget'

end
end
end Games.FeigeKilian
