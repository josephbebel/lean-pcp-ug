import Games.FeigeKilian.McKayWormald.ReverseY3.Guarded

/-!
# McKay–Wormald: inclusion–exclusion for the guarded reverse `Y₃` count

Case `Y₃` of Lemma 4.4 of McKay–Wormald counts inverse-switching choices that satisfy one of two
alternatives and are not in case `Y₁`. This file bounds its class sum over the predecessor class
from below by inclusion–exclusion: the raw main term, minus two `Y₁` corrections, minus the clean
overlap of the two alternatives. Normalization and the comparison with the paper's main term are
in `Games.FeigeKilian.McKayWormald.ReverseY3.GuardedScale`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The class sum of the choices that are in case `Y₁` and satisfy at least one raw `Y₃`
alternative is at most the class size times the `Y₁` bound
`n d (d - 1) · d (d - 1) + 8 n d (d - 1) d² + 8 (δ - 1) n d (d - 1)`, where `δ` is the number of
double links of `i`. -/
theorem mckayWormaldDSwitchingReverseY3Y1Union_classAggregate_le_paperScale
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY1 q.1.1 z ∧
            (mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∨
              mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z)}) ≤
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          8 * (i.2.1.1 - 1) * (n * d * (d - 1))) := by
  calc
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY1 q.1.1 z ∧
            (mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∨
              mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z)}) ≤
        ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY1 q.1.1 z} := by
      apply Finset.sum_le_sum
      intro q hq
      exact Fintype.card_le_of_injective
        (fun z => ⟨z.1, z.2.1⟩)
        (by
          intro x y hxy
          apply Subtype.ext
          exact congrArg (fun z => z.1) hxy)
    _ ≤ Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          8 * (i.2.1.1 - 1) * (n * d * (d - 1))) := by
      exact mckayWormaldDSwitching_reverseY1_classAggregate_le_paperScale
        i hloop htriple

/-- Lower bound for the class sum `S` of the guarded reverse-`Y₃` count:
`C · R - 2 C · B₁ - K ≤ S`, where `C` is the size of the predecessor class, `R` the raw main term,
`B₁` the `Y₁` bound and `K` the class sum of the clean overlap. -/
theorem mckayWormaldDSwitchingReverseY3_classAggregate_ge_rawMinus_y1Twice_clean
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    let C : ℕ := Fintype.card (mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i))
    let R : ℕ :=
      2 * (n * d * (d - 1) * d -
        d * (d - 1) * (2 * (i.2.1.1 - 1))) * (d * (d - 1))
    let B1 : ℕ :=
      n * d * (d - 1) * (d * (d - 1)) +
        8 * (n * d * (d - 1)) * d ^ 2 +
        8 * (i.2.1.1 - 1) * (n * d * (d - 1))
    let K : ℕ :=
      ∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY3CleanOverlap q.1.1 z}
    let S : ℕ :=
      ∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY3 q.1.1 z}
    C * R - (C * B1 + C * B1) - K ≤ S := by
  have hbase :=
    mckayWormaldDSwitching_reverseY3_classAggregate_ge_paperScale_sub_y1_overlap
      i hloop htriple
  have hunion :=
    mckayWormaldDSwitchingReverseY3Overlap_classAggregate_le_y1Union_add_clean i
  have hY1 :=
    mckayWormaldDSwitchingReverseY3Y1Union_classAggregate_le_paperScale
      i hloop htriple
  let C : ℕ := Fintype.card (mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i))
  let R : ℕ :=
    2 * (n * d * (d - 1) * d -
      d * (d - 1) * (2 * (i.2.1.1 - 1))) * (d * (d - 1))
  let B1 : ℕ :=
    n * d * (d - 1) * (d * (d - 1)) +
      8 * (n * d * (d - 1)) * d ^ 2 +
      8 * (i.2.1.1 - 1) * (n * d * (d - 1))
  let I : ℕ :=
    ∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY1 q.1.1 z ∧
            (mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∨
              mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z)}
  let O : ℕ :=
    ∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z}
  let K : ℕ :=
    ∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3CleanOverlap q.1.1 z}
  let S : ℕ :=
    ∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3 q.1.1 z}
  have hbase' : C * R - C * B1 - O ≤ S := by
    simpa [C, R, B1, O, S] using hbase
  have hpartition : O ≤ I + K := by
    simpa [O, I, K] using hunion
  have hI : I ≤ C * B1 := by
    simpa [I, C, B1] using hY1
  have hcomb : ∀ (J G I O K S : ℕ),
      J - G - O ≤ S → O ≤ I + K → I ≤ G →
        J - (G + G) - K ≤ S := by
    intro J G I O K S hbase hpartition hI
    omega
  change C * R - (C * B1 + C * B1) - K ≤ S
  exact hcomb (C * R) (C * B1) I O K S hbase' hpartition hI

end
end
end Games.FeigeKilian
