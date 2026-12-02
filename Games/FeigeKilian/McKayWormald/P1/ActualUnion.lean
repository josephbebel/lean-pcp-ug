import Games.FeigeKilian.McKayWormald.P1.FixedD
import Games.FeigeKilian.McKayWormald.Forward.X2Inclusion

/-!
# McKay–Wormald: the union of the four `P₁` events

In Lemma 4.4 of McKay–Wormald, `P₁` collects the bad initial choices of a forward `d`-switching in
which one of the new cell pairs already carries a single link. The four events `p1p2`, `p2p4`,
`p5p6`, `p6p8` are defined on the initial choices `mckayWormaldDSwitchingForwardInitialChoice`
themselves. This file shows that each of them implies `mckayWormaldDSwitchingForwardBadChoice`,
and by inclusion–exclusion that the number of bad choices, summed over a configuration class, is
at least the sum of the four event counts minus the six pairwise intersection counts.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The sum over the pairings of class `i` of the sizes of the six pairwise intersections of the
four `P₁` events. -/
def mckayWormaldDSwitchingForwardP1_pairwiseIntersectionClassAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ p : mckayWormaldConfigurationClass i,
    (Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
          mckayWormaldDSwitchingForwardP1_p1p2 p.1.1 z ∧
            mckayWormaldDSwitchingForwardP1_p2p4 p.1.1 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
          mckayWormaldDSwitchingForwardP1_p1p2 p.1.1 z ∧
            mckayWormaldDSwitchingForwardP1_p5p6 p.1.1 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
          mckayWormaldDSwitchingForwardP1_p1p2 p.1.1 z ∧
            mckayWormaldDSwitchingForwardP1_p6p8 p.1.1 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
          mckayWormaldDSwitchingForwardP1_p2p4 p.1.1 z ∧
            mckayWormaldDSwitchingForwardP1_p5p6 p.1.1 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
          mckayWormaldDSwitchingForwardP1_p2p4 p.1.1 z ∧
            mckayWormaldDSwitchingForwardP1_p6p8 p.1.1 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
          mckayWormaldDSwitchingForwardP1_p5p6 p.1.1 z ∧
            mckayWormaldDSwitchingForwardP1_p6p8 p.1.1 z})

/-- The sum over the pairings of class `i` of the number of bad forward initial choices. -/
def mckayWormaldDSwitchingForwardBadChoiceClassAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ p : mckayWormaldConfigurationClass i,
    Fintype.card
      {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
        mckayWormaldDSwitchingForwardBadChoice p.1.1 z}

/-- Each of the four `P₁` events implies that the initial choice is bad: it makes one of the new
cell pairs carry a link. -/
theorem mckayWormaldDSwitchingForwardP1_union_subset_badChoice
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingForwardInitialChoice p) :
    mckayWormaldDSwitchingForwardP1_p1p2 p z ∨
        mckayWormaldDSwitchingForwardP1_p2p4 p z ∨
        mckayWormaldDSwitchingForwardP1_p5p6 p z ∨
        mckayWormaldDSwitchingForwardP1_p6p8 p z →
      mckayWormaldDSwitchingForwardBadChoice p z := by
  intro hz
  rcases hz with h | h | h | h
  · right
    left
    have h' : pairingCellMultiplicity p z.2.1.1.1 z.1.1.1 = 1 := by
      simpa [mckayWormaldDSwitchingForwardP1_p1p2,
        mckayWormaldDSwitchingForwardP1_p1p2Carrier] using h
    intro hzero
    omega
  · right
    right
    left
    have h' : pairingCellMultiplicity p z.1.1.1 z.2.2.1.1 = 1 := by
      simpa [mckayWormaldDSwitchingForwardP1_p2p4,
        mckayWormaldDSwitchingForwardP1_p2p4Carrier] using h
    intro hzero
    omega
  · right
    right
    right
    left
    have h' : pairingCellMultiplicity p (p.1 z.2.1.1).1
        (p.1 z.1.1).1 = 1 := by
      simpa [mckayWormaldDSwitchingForwardP1_p5p6,
        mckayWormaldDSwitchingForwardP1_p5p6Carrier] using h
    intro hzero
    omega
  · right
    right
    right
    right
    have h' : pairingCellMultiplicity p (p.1 z.1.1).1
        (p.1 z.2.2.1).1 = 1 := by
      simpa [mckayWormaldDSwitchingForwardP1_p6p8,
        mckayWormaldDSwitchingForwardP1_p6p8Carrier] using h
    intro hzero
    omega

/-- Inclusion–exclusion for one pairing: the number of bad initial choices is at least the sum of
the four `P₁` event counts minus the sizes of their six pairwise intersections. -/
theorem mckayWormaldDSwitchingForwardBadChoice_card_ge_p1Branches_sub_pairwise
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          mckayWormaldDSwitchingForwardBadChoice p z} ≥
      (Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice p //
            mckayWormaldDSwitchingForwardP1_p1p2 p z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice p //
            mckayWormaldDSwitchingForwardP1_p2p4 p z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice p //
            mckayWormaldDSwitchingForwardP1_p5p6 p z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice p //
            mckayWormaldDSwitchingForwardP1_p6p8 p z}) -
      (Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice p //
            mckayWormaldDSwitchingForwardP1_p1p2 p z ∧
              mckayWormaldDSwitchingForwardP1_p2p4 p z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice p //
            mckayWormaldDSwitchingForwardP1_p1p2 p z ∧
              mckayWormaldDSwitchingForwardP1_p5p6 p z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice p //
            mckayWormaldDSwitchingForwardP1_p1p2 p z ∧
              mckayWormaldDSwitchingForwardP1_p6p8 p z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice p //
            mckayWormaldDSwitchingForwardP1_p2p4 p z ∧
              mckayWormaldDSwitchingForwardP1_p5p6 p z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice p //
            mckayWormaldDSwitchingForwardP1_p2p4 p z ∧
              mckayWormaldDSwitchingForwardP1_p6p8 p z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice p //
            mckayWormaldDSwitchingForwardP1_p5p6 p z ∧
              mckayWormaldDSwitchingForwardP1_p6p8 p z}) := by
  have hunion := finite_card_union_four_ge_branch_sum_sub_pairwise
    (mckayWormaldDSwitchingForwardP1_p1p2 p)
    (mckayWormaldDSwitchingForwardP1_p2p4 p)
    (mckayWormaldDSwitchingForwardP1_p5p6 p)
    (mckayWormaldDSwitchingForwardP1_p6p8 p)
  have hbadUnion :
      Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice p //
            mckayWormaldDSwitchingForwardP1_p1p2 p z ∨
              mckayWormaldDSwitchingForwardP1_p2p4 p z ∨
              mckayWormaldDSwitchingForwardP1_p5p6 p z ∨
              mckayWormaldDSwitchingForwardP1_p6p8 p z} ≤
        Fintype.card
          {z : mckayWormaldDSwitchingForwardInitialChoice p //
            mckayWormaldDSwitchingForwardBadChoice p z} := by
    let f :
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          mckayWormaldDSwitchingForwardP1_p1p2 p z ∨
            mckayWormaldDSwitchingForwardP1_p2p4 p z ∨
            mckayWormaldDSwitchingForwardP1_p5p6 p z ∨
            mckayWormaldDSwitchingForwardP1_p6p8 p z} →
        {z : mckayWormaldDSwitchingForwardInitialChoice p //
          mckayWormaldDSwitchingForwardBadChoice p z} :=
      fun z => ⟨z.1, mckayWormaldDSwitchingForwardP1_union_subset_badChoice p z.1 z.2⟩
    exact Fintype.card_le_of_injective f (by
      intro x y hxy
      apply Subtype.ext
      exact congrArg (fun q => q.1) hxy)
  have hsub := (Nat.sub_le_iff_le_add).mp hunion
  have hterm := hsub.trans (Nat.add_le_add_right hbadUnion _)
  exact (Nat.sub_le_iff_le_add).2 hterm

/-- Summed over the class `i`: the number of bad initial choices is at least
`mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i` minus
`mckayWormaldDSwitchingForwardP1_pairwiseIntersectionClassAggregate i`. -/
theorem mckayWormaldDSwitchingForwardBadChoice_classAggregate_ge_p1Branches_sub_pairwise
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    mckayWormaldDSwitchingForwardBadChoiceClassAggregate i ≥
      mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i -
        mckayWormaldDSwitchingForwardP1_pairwiseIntersectionClassAggregate i := by
  let branchSum : mckayWormaldConfigurationClass i → ℕ := fun p =>
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
          mckayWormaldDSwitchingForwardP1_p1p2 p.1.1 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
          mckayWormaldDSwitchingForwardP1_p2p4 p.1.1 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
          mckayWormaldDSwitchingForwardP1_p5p6 p.1.1 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
          mckayWormaldDSwitchingForwardP1_p6p8 p.1.1 z}
  let badSum : mckayWormaldConfigurationClass i → ℕ := fun p =>
    Fintype.card
      {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
        mckayWormaldDSwitchingForwardBadChoice p.1.1 z}
  let pairwiseSum : mckayWormaldConfigurationClass i → ℕ := fun p =>
    Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
          mckayWormaldDSwitchingForwardP1_p1p2 p.1.1 z ∧
            mckayWormaldDSwitchingForwardP1_p2p4 p.1.1 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
          mckayWormaldDSwitchingForwardP1_p1p2 p.1.1 z ∧
            mckayWormaldDSwitchingForwardP1_p5p6 p.1.1 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
          mckayWormaldDSwitchingForwardP1_p1p2 p.1.1 z ∧
            mckayWormaldDSwitchingForwardP1_p6p8 p.1.1 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
          mckayWormaldDSwitchingForwardP1_p2p4 p.1.1 z ∧
            mckayWormaldDSwitchingForwardP1_p5p6 p.1.1 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
          mckayWormaldDSwitchingForwardP1_p2p4 p.1.1 z ∧
            mckayWormaldDSwitchingForwardP1_p6p8 p.1.1 z} +
      Fintype.card
        {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
          mckayWormaldDSwitchingForwardP1_p5p6 p.1.1 z ∧
            mckayWormaldDSwitchingForwardP1_p6p8 p.1.1 z}
  have hsum :
      (∑ p : mckayWormaldConfigurationClass i, branchSum p) ≤
        (∑ p : mckayWormaldConfigurationClass i,
          (badSum p + pairwiseSum p)) := by
    exact Finset.sum_le_sum (fun p hp => by
      have hfixed :=
        mckayWormaldDSwitchingForwardBadChoice_card_ge_p1Branches_sub_pairwise p.1.1
      have hfixed' := (Nat.sub_le_iff_le_add).mp hfixed
      simpa [branchSum, badSum, pairwiseSum, Nat.add_assoc] using hfixed')
  apply (Nat.sub_le_iff_le_add).2
  change (∑ p : mckayWormaldConfigurationClass i, branchSum p) ≤
    (∑ p : mckayWormaldConfigurationClass i, badSum p) +
      ∑ p : mckayWormaldConfigurationClass i, pairwiseSum p
  rw [← Finset.sum_add_distrib]
  exact hsum

end
end
end Games.FeigeKilian
