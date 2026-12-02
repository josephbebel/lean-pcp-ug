import Games.FeigeKilian.McKayWormald.Lemma34.SourceNonemptiness

/-!
# McKay--Wormald: fixed-`D` probability scale normalization

The conditional prescribed-edge probability uses the reverse-switching scale
`DeltaPrime`, while the finite probability theorem receives McKay's mass bound in terms of the
loop collision scale.  This file proves that exact implication and feeds it to the source-class
nonemptiness theorem.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- Adding one simple edge increases the looped support degree maximum by at most one. -/
theorem mckayWormaldLoopedSupEdge_supportDegreeMaximum_le_add_one
    {n : ℕ} (D : SimpleGraph (Fin n)) (x x' : Fin n) :
    mckayWormaldSupportDegreeMaximum
        (mckayWormaldLoopedSimpleGraphSupport
          (D ⊔ SimpleGraph.edge x x')) ≤
      mckayWormaldSupportDegreeMaximum
        (mckayWormaldLoopedSimpleGraphSupport D) + 1 := by
  let : DecidableRel (D ⊔ SimpleGraph.edge x x').Adj :=
    fun u v => Classical.propDecidable _
  have hdegree (v : Fin n) :
      (D ⊔ SimpleGraph.edge x x').degree v ≤ D.degree v + 1 := by
    let e :
        {w : Fin n // (D ⊔ SimpleGraph.edge x x').Adj v w} ≃
          (↑(D.neighborFinset v ∪
            (SimpleGraph.edge x x').neighborFinset v) : Type) :=
      { toFun := fun z =>
          ⟨z.1, by
            rw [Finset.mem_union]
            have hz : D.Adj v z.1 ∨
                (SimpleGraph.edge x x').Adj v z.1 :=
              (SimpleGraph.sup_adj D (SimpleGraph.edge x x') v z.1).mp z.2
            rcases hz with hD | hE
            · exact Or.inl ((SimpleGraph.mem_neighborFinset D v z.1).mpr hD)
            · exact Or.inr ((SimpleGraph.mem_neighborFinset
                (SimpleGraph.edge x x') v z.1).mpr hE)⟩
        invFun := fun z =>
          ⟨z.1, by
            rw [SimpleGraph.sup_adj]
            have hz := Finset.mem_union.mp z.2
            rcases hz with hD | hE
            · exact Or.inl ((SimpleGraph.mem_neighborFinset D v z.1).mp hD)
            · exact Or.inr ((SimpleGraph.mem_neighborFinset
                (SimpleGraph.edge x x') v z.1).mp hE)⟩
        left_inv := by
          intro z
          rfl
        right_inv := by
          intro z
          rfl }
    have hcard :
        Fintype.card {w : Fin n // (D ⊔ SimpleGraph.edge x x').Adj v w} =
          (D.neighborFinset v ∪
            (SimpleGraph.edge x x').neighborFinset v).card := by
      rw [Fintype.card_congr e, Fintype.card_coe]
    have hcard' :
        ((D ⊔ SimpleGraph.edge x x').neighborFinset v).card =
          (D.neighborFinset v ∪
            (SimpleGraph.edge x x').neighborFinset v).card := by
      simp
    have hedgecard :
        ((SimpleGraph.edge x x').neighborFinset v).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      have ha' := (SimpleGraph.mem_neighborFinset
        (SimpleGraph.edge x x') v a).mp ha
      have hb' := (SimpleGraph.mem_neighborFinset
        (SimpleGraph.edge x x') v b).mp hb
      simp [SimpleGraph.edge_adj] at ha' hb'
      rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;>
        simp_all
    have hunion :
        (D.neighborFinset v ∪
            (SimpleGraph.edge x x').neighborFinset v).card ≤
          (D.neighborFinset v).card + 1 := by
      calc
        (D.neighborFinset v ∪
            (SimpleGraph.edge x x').neighborFinset v).card ≤
            (D.neighborFinset v).card +
              ((SimpleGraph.edge x x').neighborFinset v).card :=
          Finset.card_union_le _ _
        _ ≤ (D.neighborFinset v).card + 1 := by omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    rw [hcard']
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hunion
  refine Finset.sup_le ?_
  intro v hv
  rw [mckayWormaldLoopedSimpleGraphSupport_degree_eq]
  have hmax := mckayWormaldSupportDegree_le_maximum
    (mckayWormaldLoopedSimpleGraphSupport D) v
  rw [mckayWormaldLoopedSimpleGraphSupport_degree_eq] at hmax
  have hvdeg := hdegree v
  have hstep :
      (D ⊔ SimpleGraph.edge x x').degree v + 2 ≤ D.degree v + 1 + 2 := by
    exact Nat.add_le_add_right hvdeg 2
  have hmax' : D.degree v + 1 + 2 ≤
      mckayWormaldSupportDegreeMaximum
        (mckayWormaldLoopedSimpleGraphSupport D) + 1 := by
    omega
  simpa using hstep.trans hmax'

/-- The one-edge support comparison raises the loop collision scale by at most `k_max`. -/
theorem mckayWormaldLoopUpperCollisionScale_loopedSupEdge_le_add_degreeMaximum
    {n : ℕ} (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (k : Fin n → ℕ) :
    mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport
          (D ⊔ SimpleGraph.edge x x')) k ≤
      mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport D) k +
        mckayWormaldDegreeMaximum k := by
  have hs := mckayWormaldLoopedSupEdge_supportDegreeMaximum_le_add_one D x x'
  unfold mckayWormaldLoopUpperCollisionScale
  have hmul := Nat.mul_le_mul_left
    (mckayWormaldDegreeMaximum k) hs
  have hmul' :
      mckayWormaldDegreeMaximum k *
          mckayWormaldSupportDegreeMaximum
            (mckayWormaldLoopedSimpleGraphSupport
              (D ⊔ SimpleGraph.edge x x')) ≤
        mckayWormaldDegreeMaximum k *
            mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport D) +
          mckayWormaldDegreeMaximum k := by
    calc
      _ ≤ mckayWormaldDegreeMaximum k *
          (mckayWormaldSupportDegreeMaximum
            (mckayWormaldLoopedSimpleGraphSupport D) + 1) := hmul
      _ = _ := by ring
  omega

theorem mckayWormaldCloseSwitchingDeltaPrime_le_loopUpperCollisionScale_add_one
    {n : ℕ} (L : MckayWormaldSupportGraph (Fin n)) (k : Fin n → ℕ) :
    mckayWormaldCloseSwitchingDeltaPrime L k ≤
      mckayWormaldLoopUpperCollisionScale L k + 1 := by
  unfold mckayWormaldCloseSwitchingDeltaPrime mckayWormaldLoopUpperCollisionScale
  have hq :
      mckayWormaldDegreeMaximum k +
          mckayWormaldSupportDegreeMaximum L - 1 ≤
        mckayWormaldDegreeMaximum k +
          mckayWormaldSupportDegreeMaximum L := Nat.sub_le _ _
  have hm := Nat.mul_le_mul_left (mckayWormaldDegreeMaximum k) hq
  have hrewrite :
      mckayWormaldDegreeMaximum k *
          (mckayWormaldDegreeMaximum k +
            mckayWormaldSupportDegreeMaximum L) =
        mckayWormaldDegreeMaximum k ^ 2 +
          mckayWormaldDegreeMaximum k *
            mckayWormaldSupportDegreeMaximum L := by
    ring
  rw [hrewrite] at hm
  omega

/-- The source-class positivity needed by the fixed-`D` probability theorem follows from the
finite mass condition, rather than being assumed separately for each endpoint pair. -/
theorem mckayWormaldFixedD_source_card_pos_of_clean_carrier_mass_scale
    {n d M : ℕ}
    (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hne : x ≠ x') (hDx : ¬ D.Adj x x')
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hmass : 2 * (mckayWormaldMultigraphEdgeCount
        (mckayWormaldDoubleProfileMultigraph D) +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ SimpleGraph.edge x x')) (fun _ : Fin n => d) +
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldSingleEdgeMultigraph x x')) ≤ M)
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
  have hsingle :
      mckayWormaldMultigraphEdgeCount
          (mckayWormaldSingleEdgeMultigraph x x') = 1 :=
    mckayWormaldSingleEdgeMultigraph_edgeCount_eq_one x x' hne
  have hmass' :
      2 * (mckayWormaldMultigraphEdgeCount H +
        mckayWormaldLoopUpperCollisionScale L k + 1) ≤ M := by
    simpa [G, L, H, k, hsingle] using hmass
  have hdelta :
      mckayWormaldCloseSwitchingDeltaPrime L k ≤
        mckayWormaldLoopUpperCollisionScale L k + 1 :=
    mckayWormaldCloseSwitchingDeltaPrime_le_loopUpperCollisionScale_add_one L k
  have hglobal :
      mckayWormaldMultigraphEdgeCount H +
        mckayWormaldCloseSwitchingDeltaPrime L k < M := by
    have hstrict :
        mckayWormaldMultigraphEdgeCount H +
            mckayWormaldCloseSwitchingDeltaPrime L k <
          2 * (mckayWormaldMultigraphEdgeCount H +
            mckayWormaldLoopUpperCollisionScale L k + 1) := by
      omega
    exact lt_of_lt_of_le hstrict hmass'
  simpa [G, L, H, k] using
    (mckayWormaldFixedD_source_card_pos_of_clean_carrier
      i D x x' hiell hidouble hit hne hDx hport hg hglobal hclean)

end
end
end Games.FeigeKilian
