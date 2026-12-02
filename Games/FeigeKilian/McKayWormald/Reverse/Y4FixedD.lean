import Games.FeigeKilian.McKayWormald.FixedD.Fiber

/-!
# McKay--Wormald: the reverse `Y₄` bound for a fixed double-link graph

This file bounds the reverse `Y₄` choices of the double-link switching (McKay--Wormald
Lemma 4.4) for the pairings whose double-link graph is a fixed graph `D`.  The `Y₄` disjunction is
split into its four cases before summing over the fiber, and each case is counted by injecting
it into choices with a prescribed double-link endpoint.  For a pairing with no triple links whose
double-link graph is `D`, there are at most `16 |E(D)| (d-2) nd(d-1)` such choices.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- Union bound: the `Y₄` choices of `q` number at most the sum of the counts of its four cases. -/
theorem mckayWormaldDSwitching_reverseY4_card_le_sum_branches
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4 q z} ≤
      Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P1P2 q z} +
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P2P4 q z} +
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P5P6 q z} +
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P6P8 q z} := by
  let α := mckayWormaldDSwitchingReverseInitialChoice n d
  let f :
      {z : α // mckayWormaldDSwitchingReverseY4 q z} →
        {z : α //
          mckayWormaldDSwitchingReverseY4P1P2 q z ∨
            mckayWormaldDSwitchingReverseY4P2P4 q z ∨
            mckayWormaldDSwitchingReverseY4P5P6 q z ∨
            mckayWormaldDSwitchingReverseY4P6P8 q z} :=
    fun z =>
      ⟨z.1, by
        have hz := z.2
        change
          ¬ mckayWormaldDSwitchingReverseY1 q z.1 ∧
            mckayWormaldDSwitchingReverseY4Raw q z.1 at hz
        rcases hz with ⟨hY1, hraw⟩
        change
          pairingCellMultiplicity q
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1).p1.1
              (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1).p2.1 ≠ 1 ∨
            pairingCellMultiplicity q
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1).p2.1
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1).p4.1 ≠ 1 ∨
            pairingCellMultiplicity q
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1).p5.1
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1).p6.1 ≠ 1 ∨
            pairingCellMultiplicity q
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1).p6.1
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1).p8.1 ≠ 1 at hraw
        rcases hraw with h | h | h | h
        · exact Or.inl ⟨hY1, h⟩
        · exact Or.inr (Or.inl ⟨hY1, h⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hY1, h⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hY1, h⟩))⟩
  have hcard :
      Fintype.card
          {z : α // mckayWormaldDSwitchingReverseY4 q z} ≤
        Fintype.card
          {z : α //
            mckayWormaldDSwitchingReverseY4P1P2 q z ∨
              mckayWormaldDSwitchingReverseY4P2P4 q z ∨
              mckayWormaldDSwitchingReverseY4P5P6 q z ∨
              mckayWormaldDSwitchingReverseY4P6P8 q z} :=
    Fintype.card_le_of_injective f (by
      intro x y hxy
      apply Subtype.ext
      exact congrArg (fun z => z.1) hxy)
  have h56 :
      Fintype.card
          {z : α //
            mckayWormaldDSwitchingReverseY4P5P6 q z ∨
              mckayWormaldDSwitchingReverseY4P6P8 q z} ≤
        Fintype.card
            {z : α // mckayWormaldDSwitchingReverseY4P5P6 q z} +
          Fintype.card
            {z : α // mckayWormaldDSwitchingReverseY4P6P8 q z} :=
    Fintype.card_subtype_or _ _
  have h256 :
      Fintype.card
          {z : α //
            mckayWormaldDSwitchingReverseY4P2P4 q z ∨
              mckayWormaldDSwitchingReverseY4P5P6 q z ∨
              mckayWormaldDSwitchingReverseY4P6P8 q z} ≤
        Fintype.card
            {z : α // mckayWormaldDSwitchingReverseY4P2P4 q z} +
          Fintype.card
            {z : α // mckayWormaldDSwitchingReverseY4P5P6 q z} +
          Fintype.card
            {z : α // mckayWormaldDSwitchingReverseY4P6P8 q z} := by
    calc
      _ ≤ Fintype.card
            {z : α // mckayWormaldDSwitchingReverseY4P2P4 q z} +
          Fintype.card
            {z : α //
              mckayWormaldDSwitchingReverseY4P5P6 q z ∨
                mckayWormaldDSwitchingReverseY4P6P8 q z} :=
        Fintype.card_subtype_or _ _
      _ ≤ _ := by
        simpa only [Nat.add_assoc] using Nat.add_le_add_left h56 _
  calc
    _ ≤ Fintype.card
          {z : α //
            mckayWormaldDSwitchingReverseY4P1P2 q z ∨
              mckayWormaldDSwitchingReverseY4P2P4 q z ∨
              mckayWormaldDSwitchingReverseY4P5P6 q z ∨
              mckayWormaldDSwitchingReverseY4P6P8 q z} := hcard
    _ ≤ Fintype.card
          {z : α // mckayWormaldDSwitchingReverseY4P1P2 q z} +
        Fintype.card
          {z : α //
            mckayWormaldDSwitchingReverseY4P2P4 q z ∨
              mckayWormaldDSwitchingReverseY4P5P6 q z ∨
              mckayWormaldDSwitchingReverseY4P6P8 q z} :=
      Fintype.card_subtype_or _ _
    _ ≤ _ := by
      simpa only [Nat.add_assoc] using Nat.add_le_add_left h256 _

/-- For a pairing in the class with one fewer double link than `i`, without triple links and
with double-link graph `D`, there are at most `16 |E(D)| (d-2) nd(d-1)` reverse `Y₄` choices. -/
theorem mckayWormaldDSwitching_reverseY4_fixedDoubleLinkFiber_term_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0)
    (D : SimpleGraph (Fin n))
    (p : mckayWormaldDoubleLinkFiber
      (mckayWormaldClassIndexDoublePred i) D) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4 p.1.1.1 z} ≤
      16 * D.edgeFinset.card * (d - 2) * (n * d * (d - 1)) := by
  let K : ℕ := 4 * D.edgeFinset.card * (d - 2) * (n * d * (d - 1))
  have htr : mckayWormaldTripleLinkCount p.1.1.1 = 0 := by
    have htrPred := mckayWormaldConfigurationClass_tripleLinkCount_eq
      (mckayWormaldClassIndexDoublePred i) p.1
    simpa [mckayWormaldClassIndexDoublePred, hzero] using htrPred
  have hendpoint :
      Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1.1) =
        4 * D.edgeFinset.card := by
    calc
      Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1.1) =
          4 * mckayWormaldDoubleLinkCount p.1.1.1 :=
        mckayWormaldDoubleLinkEndpoint_card _
      _ = 4 * (mckayWormaldDoubleLinkGraph p.1.1.1).edgeFinset.card := by
        rw [mckayWormaldDoubleLinkGraph_edgeFinset_card_eq_count]
      _ = 4 * D.edgeFinset.card := by
        rw [p.2]
  have hbranch₁ :
      Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P1P2 p.1.1.1 z} ≤ K := by
    have hbranch := mckayWormaldDSwitching_reverseY4P1P2_card_le
      (q := p.1.1.1) p.1.1.2 htr
    rw [mckayWormaldDSwitchingReverseY4Target_card,
      hendpoint, mckayWormaldDSwitchingOrderedSameCellPair_card] at hbranch
    simpa [K] using hbranch
  have hbranch₂ :
      Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P2P4 p.1.1.1 z} ≤ K := by
    have hbranch := mckayWormaldDSwitching_reverseY4P2P4_card_le
      (q := p.1.1.1) p.1.1.2 htr
    rw [mckayWormaldDSwitchingReverseY4Target_card,
      hendpoint, mckayWormaldDSwitchingOrderedSameCellPair_card] at hbranch
    simpa [K] using hbranch
  have hbranch₃ :
      Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P5P6 p.1.1.1 z} ≤ K := by
    have hbranch := mckayWormaldDSwitching_reverseY4P5P6_card_le
      (q := p.1.1.1) p.1.1.2 htr
    rw [mckayWormaldDSwitchingReverseY4Target_card,
      hendpoint, mckayWormaldDSwitchingOrderedSameCellPair_card] at hbranch
    simpa [K] using hbranch
  have hbranch₄ :
      Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P6P8 p.1.1.1 z} ≤ K := by
    have hbranch := mckayWormaldDSwitching_reverseY4P6P8_card_le
      (q := p.1.1.1) p.1.1.2 htr
    rw [mckayWormaldDSwitchingReverseY4Target_card,
      hendpoint, mckayWormaldDSwitchingOrderedSameCellPair_card] at hbranch
    simpa [K] using hbranch
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4 p.1.1.1 z} ≤
      Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P1P2 p.1.1.1 z} +
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P2P4 p.1.1.1 z} +
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P5P6 p.1.1.1 z} +
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P6P8 p.1.1.1 z} :=
      mckayWormaldDSwitching_reverseY4_card_le_sum_branches p.1.1.1
    _ ≤ K + K + K + K := by
      omega
    _ = 16 * D.edgeFinset.card * (d - 2) * (n * d * (d - 1)) := by
      dsimp [K]
      ring

set_option linter.constructorNameAsVariable false in
/-- Summed over the fiber of pairings with double-link graph `D`, the reverse `Y₄` choices number at
most the fiber size times `16 |E(D)| (d-2) nd(d-1)`. -/
theorem mckayWormaldDSwitching_reverseY4_fixedDoubleLinkFiber_card_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0)
    (D : SimpleGraph (Fin n)) :
    (∑ p : mckayWormaldDoubleLinkFiber
        (mckayWormaldClassIndexDoublePred i) D,
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4 p.1.1.1 z}) ≤
      Fintype.card (mckayWormaldDoubleLinkFiber
        (mckayWormaldClassIndexDoublePred i) D) *
        (16 * D.edgeFinset.card * (d - 2) * (n * d * (d - 1))) := by
  calc
    (∑ p : mckayWormaldDoubleLinkFiber
        (mckayWormaldClassIndexDoublePred i) D,
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4 p.1.1.1 z}) ≤
        ∑ p : mckayWormaldDoubleLinkFiber
          (mckayWormaldClassIndexDoublePred i) D,
          16 * D.edgeFinset.card * (d - 2) * (n * d * (d - 1)) := by
      apply Finset.sum_le_sum
      intro p hp
      exact mckayWormaldDSwitching_reverseY4_fixedDoubleLinkFiber_term_le
        i hzero D p
    _ = Fintype.card (mckayWormaldDoubleLinkFiber
          (mckayWormaldClassIndexDoublePred i) D) *
        (16 * D.edgeFinset.card * (d - 2) * (n * d * (d - 1))) := by
      simp

end
end
end Games.FeigeKilian
