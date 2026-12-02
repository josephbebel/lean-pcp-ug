import Games.FeigeKilian.McKayWormald.P1.WeightedIncidence

/-!
# McKay–Wormald: from fixed double-link graphs to the class sum of `P₁`

Part of the estimate of `P₁` in Lemma 4.4 of McKay–Wormald. Suppose that for every double-link
graph `D` with the right number of edges and a nonempty set of compatible residual graphs, the
average of the four `P₁` event counts over the pairings with double-link graph `D` is given by an
explicit main term with relative error `R_D`, `|R_D| ≤ B`. Then the class sum of the four event
counts is the sum over `D` of the fibre size times that main term, with an error `r D` for each
`D` satisfying `|r D| ≤ B`. Graphs `D` with an empty fibre contribute zero.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

set_option linter.constructorNameAsVariable false in
/-- Let `i` be a class with no loops and no triple links and `δ` its double-link count, and write
`λ_{xx'}` for the main term `mckayWormaldGraphClassRatioMainTerm` of adding the edge `xx'` to
the doubled profile of `D`. Suppose that for each `D` with `δ` edges and some compatible residual
graph, the fixed-`D` average of the four `P₁` event counts equals
`8 (nd - 4δ) ∑_{(x, x')} deg_D x · (d - 2 deg_D x') · λ_{xx'} (1 + R)` with `|R| ≤ B`, the sum
running over ordered pairs `x ≠ x'` not adjacent in `D`. Then there are errors `r D` with
`|r D| ≤ B` for all `D` such that the class sum of the four event counts equals
`∑_D |fiber(i, D)| · 8 (nd - 4δ) ∑_{(x, x')} deg_D x · (d - 2 deg_D x') · λ_{xx'} (1 + r D)`. -/
theorem mckayWormaldDSwitchingForwardP1_classAggregate_eq_weightedFixedD_conditionalAverage
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (B : ℝ)
    (hB : 0 ≤ B)
    (hfixed :
      ∀ D : SimpleGraph (Fin n),
        (i.2.1.1 : ℕ) = D.edgeFinset.card →
        0 < Fintype.card
          (mckayWormaldCleanResidualGraph (d := d) D) →
        ∃ R : ℝ,
          ((∑ S : SimpleGraph (Fin n),
            mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberAggregate
              i D S : ℕ) : ℝ) /
              (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) =
            (8 : ℝ) * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
              (∑ e ∈ Finset.univ.filter
                (fun e : Fin n × Fin n =>
                  e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2),
                (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
                  (mckayWormaldGraphClassRatioMainTerm
                    (mckayWormaldDoubleProfileMultigraph D)
                    (mckayWormaldSingleEdgeMultigraph e.1 e.2)
                    (fun _ : Fin n => d) * (1 + R)))) ∧
          |R| ≤ B) :
    ∃ r : SimpleGraph (Fin n) → ℝ,
      ((mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i : ℕ) : ℝ) =
        ∑ D : SimpleGraph (Fin n),
          (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
            ((8 : ℝ) * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
              (∑ e ∈ Finset.univ.filter
                (fun e : Fin n × Fin n =>
                  e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2),
                (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
                  (mckayWormaldGraphClassRatioMainTerm
                    (mckayWormaldDoubleProfileMultigraph D)
                    (mckayWormaldSingleEdgeMultigraph e.1 e.2)
                    (fun _ : Fin n => d) * (1 + r D))))) ∧
      ∀ D : SimpleGraph (Fin n),
        |r D| ≤ B := by
  let F : SimpleGraph (Fin n) → ℕ := fun D =>
    ∑ S : SimpleGraph (Fin n),
      mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberAggregate i D S
  let r : SimpleGraph (Fin n) → ℝ := fun D =>
    if hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card then
      if hclean : 0 < Fintype.card
          (mckayWormaldCleanResidualGraph (d := d) D) then
        Classical.choose (hfixed D hmatch hclean)
      else 0
    else 0
  let H : SimpleGraph (Fin n) → ℝ := fun D =>
    (8 : ℝ) * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
      (∑ e ∈ Finset.univ.filter
        (fun e : Fin n × Fin n => e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2),
        (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
          (mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSingleEdgeMultigraph e.1 e.2)
            (fun _ : Fin n => d) * (1 + r D))))
  have hrSpec (D : SimpleGraph (Fin n))
      (hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card)
      (hclean : 0 < Fintype.card
        (mckayWormaldCleanResidualGraph (d := d) D)) :
      (F D : ℝ) /
          (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) = H D ∧
        |r D| ≤ B := by
    have hrD : r D = Classical.choose (hfixed D hmatch hclean) := by
      dsimp [r]
      rw [dite_eq_left hmatch, dite_eq_left hclean]
    simpa only [F, H, hrD] using Classical.choose_spec (hfixed D hmatch hclean)
  have hFzero_of_fiber_zero (D : SimpleGraph (Fin n))
      (hzero : Fintype.card (mckayWormaldDoubleLinkFiber i D) = 0) :
      F D = 0 := by
    have hEmpty : IsEmpty (mckayWormaldDoubleLinkFiber i D) :=
      Fintype.card_eq_zero_iff.mp hzero
    dsimp [F, mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberAggregate]
    apply Finset.sum_eq_zero
    intro S _
    apply Finset.sum_eq_zero
    intro p _
    exact (hEmpty.false p.1).elim
  have hFiberZero_of_not_match (D : SimpleGraph (Fin n))
      (hmatch : ¬ (i.2.1.1 : ℕ) = D.edgeFinset.card) :
      Fintype.card (mckayWormaldDoubleLinkFiber i D) = 0 := by
    refine Fintype.card_eq_zero_iff.mpr ⟨?_⟩
    intro p
    have hcountGraph :
        D.edgeFinset.card = mckayWormaldDoubleLinkCount p.1.1.1 := by
      rw [← mckayWormaldDoubleLinkGraph_edgeFinset_card_eq_count]
      rw [p.2]
    have hcountClass :
        mckayWormaldDoubleLinkCount p.1.1.1 = i.2.1.1 :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq i p.1
    exact hmatch (hcountClass.symm.trans hcountGraph.symm)
  have hFiberZero_of_clean_zero (D : SimpleGraph (Fin n))
      (hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card)
      (hzero : Fintype.card
        (mckayWormaldCleanResidualGraph (d := d) D) = 0) :
      Fintype.card (mckayWormaldDoubleLinkFiber i D) = 0 := by
    have hfactor :=
      mckayWormaldDoubleLinkFiber_card_mul_colorFactor_eq_residualGraph_card_mul_factorial_pow
        i D hiell hmatch hit
    have hprod : Fintype.card (mckayWormaldDoubleLinkFiber i D) *
        2 ^ D.edgeFinset.card = 0 := by
      rw [hfactor, hzero]
      simp
    rcases Nat.mul_eq_zero.mp hprod with h | h
    · exact h
    · have hpow : 0 < 2 ^ D.edgeFinset.card := by
        positivity
      omega
  have hpoint (D : SimpleGraph (Fin n)) :
      (F D : ℝ) =
        (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * H D := by
    by_cases hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card
    · by_cases hclean : 0 < Fintype.card
          (mckayWormaldCleanResidualGraph (d := d) D)
      · have hfiber : 0 < Fintype.card (mckayWormaldDoubleLinkFiber i D) := by
          have hfactor :=
            mckayWormaldDoubleLinkFiber_card_mul_colorFactor_eq_residualGraph_card_mul_factorial_pow
              i D hiell hmatch hit
          have hprod : 0 < Fintype.card (mckayWormaldDoubleLinkFiber i D) *
              2 ^ D.edgeFinset.card := by
            rw [hfactor]
            exact Nat.mul_pos hclean (by positivity)
          exact Nat.pos_of_mul_pos_right hprod
        have hfiberR :
            (0 : ℝ) < Fintype.card (mckayWormaldDoubleLinkFiber i D) := by
          exact_mod_cast hfiber
        have hEq := (hrSpec D hmatch hclean).1
        have hEq' := (div_eq_iff (ne_of_gt hfiberR)).mp hEq
        calc
          (F D : ℝ) = H D * (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) := hEq'
          _ = (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * H D := by ring
      · have hfiber := hFiberZero_of_clean_zero D hmatch (Nat.eq_zero_of_not_pos hclean)
        rw [hFzero_of_fiber_zero D hfiber, hfiber]
        simp
    · have hfiber := hFiberZero_of_not_match D hmatch
      rw [hFzero_of_fiber_zero D hfiber, hfiber]
      simp
  have hFdef (D : SimpleGraph (Fin n)) :
      F D =
        ∑ S : SimpleGraph (Fin n),
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            4 *
                mckayWormaldDSwitchingForwardP1_p1p2PairCarrierCard p.1.1.1.1 *
              Fintype.card (mckayWormaldSingleLinkEndpoint p.1.1.1.1) := by
    dsimp [F, mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberAggregate]
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro p _
    rw [mckayWormaldDSwitchingForwardP1_fourBranchPairCarrierCard_eq_four_mul_p1p2]
  have hclassNatF :
      mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i =
        ∑ D : SimpleGraph (Fin n), F D := by
    calc
      mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i =
          4 * (∑ D : SimpleGraph (Fin n),
            ∑ S : SimpleGraph (Fin n),
              ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
                mckayWormaldDSwitchingForwardP1_p1p2PairCarrierCard p.1.1.1.1 *
                  Fintype.card (mckayWormaldSingleLinkEndpoint p.1.1.1.1)) :=
        mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate_eq_four_mul_fixedDResidualFiberSum
          i
      _ = ∑ D : SimpleGraph (Fin n),
          ∑ S : SimpleGraph (Fin n),
            ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
              4 *
                  mckayWormaldDSwitchingForwardP1_p1p2PairCarrierCard p.1.1.1.1 *
                Fintype.card (mckayWormaldSingleLinkEndpoint p.1.1.1.1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro D _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ = ∑ D : SimpleGraph (Fin n), F D := by
        apply Finset.sum_congr rfl
        intro D _
        exact (hFdef D).symm
  have hclassReal :
      ((mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i : ℕ) : ℝ) =
        ∑ D : SimpleGraph (Fin n), (F D : ℝ) := by
    exact_mod_cast hclassNatF
  have hsum :
      ((mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i : ℕ) : ℝ) =
        ∑ D : SimpleGraph (Fin n),
          (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * H D := by
    calc
      ((mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i : ℕ) : ℝ) =
          ∑ D : SimpleGraph (Fin n), (F D : ℝ) := hclassReal
      _ = ∑ D : SimpleGraph (Fin n),
          (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * H D := by
        apply Finset.sum_congr rfl
        intro D _
        exact hpoint D
  refine ⟨r, ?_, ?_⟩
  · simpa only [H] using hsum
  · intro D
    by_cases hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card
    · by_cases hclean : 0 < Fintype.card
          (mckayWormaldCleanResidualGraph (d := d) D)
      · exact (hrSpec D hmatch hclean).2
      · dsimp [r]
        simp [hclean, hB]
    · dsimp [r]
      simp [hmatch, hB]

end
end
end Games.FeigeKilian
