import Games.FeigeKilian.McKayWormald.P1.NonsharedCellBound

/-!
# McKay--Wormald: the signed `P₁` lower bound on bad initial choices

In Lemma 4.4 of McKay--Wormald, the number of bad initial choices of the forward d-switching is
bounded below by the four `P₁` source events minus their pairwise intersections. This file
replaces the pairwise intersections by their upper bound, the shared aggregate plus
`|class| · 16 δ d⁴` (`δ` the number of double links), for classes with no loops and no triple
links. The bound is a truncated subtraction of natural numbers.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

set_option linter.constructorNameAsVariable false in
/-- For a class `i` with no loops and no triple links and `δ = i.2.1` double links, the number of
bad forward initial choices summed over the class is at least the aggregate of the four `P₁`
events (`mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate`) minus (the shared pairwise
aggregate plus `|class| · 16 δ d⁴`), in truncated `ℕ` subtraction. -/
theorem mckayWormaldDSwitchingForwardBadChoice_classAggregate_ge_p1Branches_sub_shared_add_twoStepScale
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hiell : (i.1 : ℕ) = 0) (hit : (i.2.2.1 : ℕ) = 0) :
    mckayWormaldDSwitchingForwardBadChoiceClassAggregate i ≥
      mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i -
        (mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate i +
          Fintype.card (mckayWormaldConfigurationClass i) *
            (16 * (i.2.1.1 : ℕ) * ((d * d) * (d * d)))) := by
  have hbad :=
    mckayWormaldDSwitchingForwardBadChoice_classAggregate_ge_p1Branches_sub_pairwise i
  have hpair :=
    mckayWormaldDSwitchingForwardP1_pairwiseIntersectionClassAggregate_le_shared_add_twoStepScale
      i hiell hit
  have hsub :
      mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i -
          (mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate i +
            Fintype.card (mckayWormaldConfigurationClass i) *
              (16 * (i.2.1.1 : ℕ) * ((d * d) * (d * d)))) ≤
        mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i -
          mckayWormaldDSwitchingForwardP1_pairwiseIntersectionClassAggregate i := by
    exact Nat.sub_le_sub_left hpair _
  exact hsub.trans hbad

end
end
end Games.FeigeKilian
