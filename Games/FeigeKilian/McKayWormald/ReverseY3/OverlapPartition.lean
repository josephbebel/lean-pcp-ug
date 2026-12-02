import Games.FeigeKilian.McKayWormald.Reverse.Y2Reindex

/-!
# McKay--Wormald: removing the `Y₁` part of the reverse `Y₃` overlap

In the exact inclusion--exclusion identity for the two raw reverse `Y₃` conditions
(`mckayWormaldDSwitchingReverseY3P1P5Raw` and `mckayWormaldDSwitchingReverseY3P4P8Raw`), their
overlap is counted without the `¬Y₁` guard.  This file splits that overlap: the part that lies
in `Y₁` is contained in the `Y₁` union slice, which is bounded separately, and the remaining
part is the clean overlap, to which the fixed-`D` carrier argument applies.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The clean reverse `Y₃` overlap: `z` is not in `Y₁` and satisfies both raw `Y₃` conditions. -/
def mckayWormaldDSwitchingReverseY3CleanOverlap
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) : Prop :=
  ¬ mckayWormaldDSwitchingReverseY1 q z ∧
    mckayWormaldDSwitchingReverseY3P1P5Raw q z ∧
      mckayWormaldDSwitchingReverseY3P4P8Raw q z

/-- On the clean overlap, the eight points of the reverse label lie in six pairwise distinct cells
(`mckayWormaldDSwitchingSixCellsDistinct`), as required by the fixed-`D` carrier argument. -/
theorem mckayWormaldDSwitchingReverseY3CleanOverlap_label_sixCellsDistinct
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    {z : mckayWormaldDSwitchingReverseInitialChoice n d}
    (hclean : mckayWormaldDSwitchingReverseY3CleanOverlap q z) :
    mckayWormaldDSwitchingSixCellsDistinct
      (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p1
      (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p2
      (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p3
      (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p4
      (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p5
      (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p6
      (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p7
      (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z).p8 := by
  have hY1 : ¬ mckayWormaldDSwitchingReverseY1 q z := hclean.1
  have hcell : ¬ mckayWormaldDSwitchingReverseCellBadChoice q z := by
    intro h
    apply hY1
    exact Or.inr h
  exact mckayWormaldDSwitching_reverseInitialChoice_not_cellBadChoice q z hcell

/-- The raw overlap count is at most the `Y₁` union slice count plus the clean overlap count. -/
theorem mckayWormaldDSwitchingReverseY3Overlap_card_le_y1Union_add_clean
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3P1P5Raw q z ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw q z} ≤
      Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY1 q z ∧
              (mckayWormaldDSwitchingReverseY3P1P5Raw q z ∨
                mckayWormaldDSwitchingReverseY3P4P8Raw q z)} +
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY3CleanOverlap q z} := by
  let α := mckayWormaldDSwitchingReverseInitialChoice n d
  let P : α → Prop := fun z =>
    mckayWormaldDSwitchingReverseY1 q z ∧
      (mckayWormaldDSwitchingReverseY3P1P5Raw q z ∨
        mckayWormaldDSwitchingReverseY3P4P8Raw q z)
  let Q : α → Prop := fun z =>
    mckayWormaldDSwitchingReverseY3CleanOverlap q z
  let f : {z : α //
      mckayWormaldDSwitchingReverseY3P1P5Raw q z ∧
        mckayWormaldDSwitchingReverseY3P4P8Raw q z} →
      {z : α // P z ∨ Q z} := fun z =>
    ⟨z.1, by
      by_cases hY1 : mckayWormaldDSwitchingReverseY1 q z.1
      · exact Or.inl ⟨hY1, Or.inl z.2.1⟩
      · exact Or.inr ⟨hY1, z.2.1, z.2.2⟩⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : {z : α // P z ∨ Q z} => z.1) hxy
  have hcard := Fintype.card_le_of_injective f hf
  have hor := Fintype.card_subtype_or P Q
  simpa [α, P, Q, mckayWormaldDSwitchingReverseY3CleanOverlap] using hcard.trans hor

/-- The same partition bound, summed over the configurations of a class. -/
theorem mckayWormaldDSwitchingReverseY3Overlap_classAggregate_le_y1Union_add_clean
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z}) ≤
      (∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY1 q.1.1 z ∧
              (mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∨
                mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z)}) +
        (∑ q : mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i),
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY3CleanOverlap q.1.1 z}) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q hq
  exact mckayWormaldDSwitchingReverseY3Overlap_card_le_y1Union_add_clean q.1.1

end
end
end Games.FeigeKilian
