import Games.FeigeKilian.McKayWormald.DoubleLinks.SwitchingAverage

/-!
# McKay--Wormald: classification of invalid raw forward `d`-switchings

This file belongs to Lemma 4.4 of McKay and Wormald, "Asymptotic enumeration by degree sequence
of graphs with degrees `o(n^(1/2))`". For a fixed pairing, selected double-link endpoint and two
external points, it characterizes when the raw candidate gives a valid forward `d`-switching and
shows that every invalid candidate lies in one of the illegal families `X₁`, `X₂`, `X₃`
(`mckayWormaldDSwitchingForwardRawBadChoice`). Averaging over a configuration class then gives
a lower bound for the number of valid forward switchings, its comparison with the reverse
switchings, the resulting class-size ratio bound, and a sufficient condition for the lower bound
to be positive.
-/

namespace Games.FeigeKilian
section

open Classical

/-- A raw candidate gives a valid forward `d`-switching exactly when its six cells are distinct,
none of the four new cell pairs `p1p2`, `p2p4`, `p5p6`, `p6p8` is linked in `p`, and the two
external links `p1p5` and `p4p8` are single links. -/
theorem mckayWormaldDSwitchingForwardRaw_validity_iff
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) :
    let x := mckayWormaldDSwitchingForwardRawLabel z
    mckayWormaldDSwitchingForwardPredicate p x ↔
      mckayWormaldDSwitchingSixCellsDistinct
        x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 ∧
      (pairingCellMultiplicity p x.p1.1 x.p2.1 = 0 ∧
       pairingCellMultiplicity p x.p2.1 x.p4.1 = 0 ∧
       pairingCellMultiplicity p x.p5.1 x.p6.1 = 0 ∧
       pairingCellMultiplicity p x.p6.1 x.p8.1 = 0) ∧
      (pairingCellMultiplicity p x.p1.1 x.p5.1 = 1 ∧
       pairingCellMultiplicity p x.p4.1 x.p8.1 = 1) := by
  let x := mckayWormaldDSwitchingForwardRawLabel z
  constructor
  · rintro ⟨_, _, _, _, _, _, _, hc, h15, _, h48, h12, h24, h56, h68⟩
    exact ⟨hc, ⟨h12, h24, h56, h68⟩, h15, h48⟩
  · rintro ⟨hc, ⟨h12, h24, h56, h68⟩, h15, h48⟩
    have hne := fun {i j : Fin 6} (h : i ≠ j) =>
      mckayWormaldDSwitchingSixCellsDistinct_ne hc h
    have h15ne : x.p1.1 ≠ x.p5.1 :=
      hne (i := 0) (j := 3) (by decide)
    have h48ne : x.p4.1 ≠ x.p8.1 :=
      hne (i := 2) (j := 5) (by decide)
    let w : mckayWormaldDSwitchingForwardInitialChoice p :=
      ⟨z.1, ⟨⟨z.2.1.1, h15ne, h15⟩, ⟨z.2.1.2, h48ne, h48⟩⟩⟩
    have hbad : ¬ mckayWormaldDSwitchingForwardBadChoice p w := by
      change ¬ ((x.p1.1 = x.p2.1 ∨ x.p1.1 = x.p6.1 ∨
        x.p1.1 = x.p4.1 ∨ x.p1.1 = x.p8.1 ∨
        x.p2.1 = x.p4.1 ∨ x.p2.1 = x.p8.1 ∨
        x.p6.1 = x.p4.1 ∨ x.p6.1 = x.p8.1 ∨
        x.p5.1 = x.p4.1 ∨ x.p5.1 = x.p8.1 ∨ x.p5.1 = x.p6.1) ∨
        (pairingCellMultiplicity p x.p1.1 x.p2.1 ≠ 0 ∨
         pairingCellMultiplicity p x.p2.1 x.p4.1 ≠ 0 ∨
         pairingCellMultiplicity p x.p5.1 x.p6.1 ≠ 0 ∨
         pairingCellMultiplicity p x.p6.1 x.p8.1 ≠ 0))
      rintro (h | h)
      · rcases h with h | h | h | h | h | h | h | h | h | h | h
        · exact hne (i := 0) (j := 1) (by decide) h
        · exact hne (i := 0) (j := 4) (by decide) h
        · exact hne (i := 0) (j := 2) (by decide) h
        · exact hne (i := 0) (j := 5) (by decide) h
        · exact hne (i := 1) (j := 2) (by decide) h
        · exact hne (i := 1) (j := 5) (by decide) h
        · exact hne (i := 4) (j := 2) (by decide) h
        · exact hne (i := 4) (j := 5) (by decide) h
        · exact hne (i := 3) (j := 2) (by decide) h
        · exact hne (i := 3) (j := 5) (by decide) h
        · exact hne (i := 3) (j := 4) (by decide) h
      · simp [x, h12, h24, h56, h68] at h
    exact mckayWormaldDSwitching_forwardInitialChoice_valid w hbad

/-- For a truncated pairing with no triple links, a raw candidate is invalid exactly when its six
cells are not distinct, or they are distinct and the candidate is in `X₂`, or they are distinct
and one of the external links `p1p5`, `p4p8` is a double link. -/
theorem mckayWormaldDSwitchingForwardRaw_illegalPartition
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated p)
    (htr : mckayWormaldTripleLinkCount p = 0)
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) :
    let x := mckayWormaldDSwitchingForwardRawLabel z
    let C := mckayWormaldDSwitchingSixCellsDistinct
      x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
    ¬ mckayWormaldDSwitchingForwardPredicate p x ↔
      ¬ C ∨ (C ∧ mckayWormaldDSwitchingForwardRawX2 z) ∨
      (C ∧ (pairingCellMultiplicity p x.p1.1 x.p5.1 = 2 ∨
            pairingCellMultiplicity p x.p4.1 x.p8.1 = 2)) := by
  let x := mckayWormaldDSwitchingForwardRawLabel z
  dsimp only
  have hv := mckayWormaldDSwitchingForwardRaw_validity_iff z
  dsimp only at hv
  rw [hv]
  by_cases hc : mckayWormaldDSwitchingSixCellsDistinct
      x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
  · have h15ne : x.p1.1 ≠ x.p5.1 :=
      mckayWormaldDSwitchingSixCellsDistinct_ne hc
        (i := 0) (j := 3) (by decide)
    have h48ne : x.p4.1 ≠ x.p8.1 :=
      mckayWormaldDSwitchingSixCellsDistinct_ne hc
        (i := 2) (j := 5) (by decide)
    have h15 : pairingCellMultiplicity p x.p1.1 x.p5.1 ≠ 1 ↔
        pairingCellMultiplicity p x.p1.1 x.p5.1 = 2 := by
      constructor
      · exact mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
          ht htr x.p1 h15ne
      · intro h
        omega
    have h48 : pairingCellMultiplicity p x.p4.1 x.p8.1 ≠ 1 ↔
        pairingCellMultiplicity p x.p4.1 x.p8.1 = 2 := by
      constructor
      · exact mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
          ht htr x.p4 h48ne
      · intro h
        omega
    dsimp [x] at hc h15 h48
    simp only [hc, true_and, not_true_eq_false, false_or,
      not_and_or, h15, h48, mckayWormaldDSwitchingForwardRawX2]
  · simp [x] at hc
    simp [hc]

/-- In a loop-free pairing, a raw candidate whose six cells are not distinct lies in `X₁` or
`X₂`. -/
theorem mckayWormaldDSwitchingForwardRaw_cellCollision_implies_X1_or_X2
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (hloop : mckayWormaldLoopPairCount p = 0)
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) :
    ¬ mckayWormaldDSwitchingSixCellsDistinct
        (mckayWormaldDSwitchingForwardRawLabel z).p1
        (mckayWormaldDSwitchingForwardRawLabel z).p2
        (mckayWormaldDSwitchingForwardRawLabel z).p3
        (mckayWormaldDSwitchingForwardRawLabel z).p4
        (mckayWormaldDSwitchingForwardRawLabel z).p5
        (mckayWormaldDSwitchingForwardRawLabel z).p6
        (mckayWormaldDSwitchingForwardRawLabel z).p7
        (mckayWormaldDSwitchingForwardRawLabel z).p8 →
      mckayWormaldDSwitchingForwardRawX1 z ∨
        mckayWormaldDSwitchingForwardRawX2 z := by
  intro hbad
  by_contra hnot
  have hnotX1 : ¬ mckayWormaldDSwitchingForwardRawX1 z := by
    intro hz
    exact hnot (Or.inl hz)
  have hnotX2 : ¬ mckayWormaldDSwitchingForwardRawX2 z := by
    intro hz
    exact hnot (Or.inr hz)
  let x := mckayWormaldDSwitchingForwardRawLabel z
  have hp1p5 : x.p1.1 ≠ x.p5.1 := by
    intro heq
    have hmem : pairingCellFiber p x.p1.1 x.p1.1 := by
      refine ⟨x.p1.2, ?_⟩
      change (p.1 x.p1).1 = x.p1.1
      simpa [x, mckayWormaldDSwitchingForwardRawLabel] using heq.symm
    have hpos : 0 < pairingCellMultiplicity p x.p1.1 x.p1.1 :=
      Fintype.card_pos_iff.mpr ⟨hmem⟩
    rw [mckayWormald_loopCellMultiplicity_eq_zero_of_loopPairCount_eq_zero
      hloop x.p1.1] at hpos
    omega
  have hp2p6 : x.p2.1 ≠ x.p6.1 := by
    intro heq
    apply z.1.2.1
    simpa [x, mckayWormaldDSwitchingForwardRawLabel] using heq
  have hp2p5 : x.p2.1 ≠ x.p5.1 := by
    intro heq
    apply hnotX2
    change pairingCellMultiplicity p x.p1.1 x.p2.1 ≠ 0 ∨ _
    left
    have hmem : pairingCellFiber p x.p1.1 x.p2.1 := by
      refine ⟨x.p1.2, ?_⟩
      change (p.1 x.p1).1 = x.p2.1
      simpa [x, mckayWormaldDSwitchingForwardRawLabel] using heq.symm
    have hpos : 0 < pairingCellMultiplicity p x.p1.1 x.p2.1 :=
      Fintype.card_pos_iff.mpr ⟨hmem⟩
    exact Nat.pos_iff_ne_zero.mp hpos
  have hp4p8 : x.p4.1 ≠ x.p8.1 := by
    intro heq
    have hmem : pairingCellFiber p x.p4.1 x.p4.1 := by
      refine ⟨x.p4.2, ?_⟩
      change (p.1 x.p4).1 = x.p4.1
      simpa [x, mckayWormaldDSwitchingForwardRawLabel] using heq.symm
    have hpos : 0 < pairingCellMultiplicity p x.p4.1 x.p4.1 :=
      Fintype.card_pos_iff.mpr ⟨hmem⟩
    rw [mckayWormald_loopCellMultiplicity_eq_zero_of_loopPairCount_eq_zero
      hloop x.p4.1] at hpos
    omega
  change ¬ (x.p1.1 = x.p2.1 ∨ x.p1.1 = x.p6.1 ∨
    x.p1.1 = x.p4.1 ∨ x.p1.1 = x.p8.1 ∨
    x.p2.1 = x.p4.1 ∨ x.p2.1 = x.p8.1 ∨
    x.p6.1 = x.p4.1 ∨ x.p6.1 = x.p8.1 ∨
    x.p5.1 = x.p4.1 ∨ x.p5.1 = x.p8.1 ∨
    x.p5.1 = x.p6.1) at hnotX1
  change ¬ (pairingCellMultiplicity p x.p1.1 x.p2.1 ≠ 0 ∨
    pairingCellMultiplicity p x.p2.1 x.p4.1 ≠ 0 ∨
    pairingCellMultiplicity p x.p5.1 x.p6.1 ≠ 0 ∨
    pairingCellMultiplicity p x.p6.1 x.p8.1 ≠ 0) at hnotX2
  simp only [not_or] at hnotX1 hnotX2
  have hC : mckayWormaldDSwitchingSixCellsDistinct
      x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [mckayWormaldDSwitchingCellMap]
  exact hbad hC

/-- In a truncated loop-free pairing with no triple links, every invalid raw candidate is in the
illegal union `mckayWormaldDSwitchingForwardRawBadChoice`. -/
theorem mckayWormaldDSwitchingForwardRaw_invalid_implies_badChoice
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated p)
    (htr : mckayWormaldTripleLinkCount p = 0)
    (hloop : mckayWormaldLoopPairCount p = 0)
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) :
    ¬ mckayWormaldDSwitchingForwardPredicate p
        (mckayWormaldDSwitchingForwardRawLabel z) →
      mckayWormaldDSwitchingForwardRawBadChoice z := by
  intro hbad
  have hpart := mckayWormaldDSwitchingForwardRaw_illegalPartition ht htr z
  dsimp only at hpart
  rcases hpart.mp hbad with hC | hC2 | hC3
  · rcases mckayWormaldDSwitchingForwardRaw_cellCollision_implies_X1_or_X2
        hloop z hC with hX1 | hX2
    · exact Or.inl hX1
    · exact Or.inr (Or.inl hX2)
  · exact Or.inr (Or.inl hC2.2)
  · exact Or.inr (Or.inr (by
      simpa [mckayWormaldDSwitchingForwardRawX3] using hC3))

theorem mckayWormaldDSwitchingForwardRaw_invalid_card_le_badChoice
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated p)
    (htr : mckayWormaldTripleLinkCount p = 0)
    (hloop : mckayWormaldLoopPairCount p = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          ¬ mckayWormaldDSwitchingForwardPredicate p
            (mckayWormaldDSwitchingForwardRawLabel z)} ≤
      Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawBadChoice z} := by
  let f :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          ¬ mckayWormaldDSwitchingForwardPredicate p
            (mckayWormaldDSwitchingForwardRawLabel z)} →
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardRawBadChoice z} :=
    fun z => ⟨z.1,
      mckayWormaldDSwitchingForwardRaw_invalid_implies_badChoice
        ht htr hloop z.1 z.2⟩
  exact Fintype.card_le_of_injective f (by
    intro z w h
    apply Subtype.ext
    exact congrArg (fun q => q.1) h)

/-- For a loop-free class with no triple links, the invalid raw candidates of the class number at
most `C * (11 * (4 * delta) * d * (n * d))` for `X₁`, plus the degree-square bound for `X₂`, plus
`C * (32 * delta^2 * (n * d))` for `X₃`, where `C` is the class size. -/
theorem mckayWormaldDSwitchingForwardRawInvalid_classAggregate_le_averaged
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
          ¬ mckayWormaldDSwitchingForwardPredicate p.1.1
            (mckayWormaldDSwitchingForwardRawLabel z)}) ≤
      Fintype.card (mckayWormaldConfigurationClass i) *
          (11 * (4 * i.2.1.1) * d * (n * d)) +
        (∑ p : mckayWormaldConfigurationClass i,
          4 * ((4 * i.2.1.1 * d -
            2 * ∑ v : Fin n,
              (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
            (n * d))) +
        Fintype.card (mckayWormaldConfigurationClass i) *
          (32 * i.2.1.1 ^ 2 * (n * d)) := by
  have hpointwise : ∀ p : mckayWormaldConfigurationClass i,
      Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            ¬ mckayWormaldDSwitchingForwardPredicate p.1.1
              (mckayWormaldDSwitchingForwardRawLabel z)} ≤
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawBadChoice z} := by
    intro p
    have hloop' : mckayWormaldLoopPairCount p.1.1 = 0 := by
      rw [mckayWormaldConfigurationClass_loopCount_eq i p]
      exact hloop
    have htriple' : mckayWormaldTripleLinkCount p.1.1 = 0 := by
      rw [mckayWormaldConfigurationClass_tripleLinkCount_eq i p]
      exact htriple
    exact mckayWormaldDSwitchingForwardRaw_invalid_card_le_badChoice
      p.1.2 htriple' hloop'
  calc
    (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            ¬ mckayWormaldDSwitchingForwardPredicate p.1.1
              (mckayWormaldDSwitchingForwardRawLabel z)}) ≤
        ∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardRawBadChoice z} := by
      apply Finset.sum_le_sum
      intro p hp
      exact hpointwise p
    _ ≤ _ := mckayWormaldDSwitchingForwardRawBadChoice_classAggregate_le_averaged
      i hloop htriple

/-- The valid and invalid raw candidates of a class add up to all raw candidates. -/
theorem mckayWormaldDSwitchingForwardRaw_valid_add_invalid_classAggregate_eq_candidate
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d) :
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
          mckayWormaldDSwitchingForwardPredicate p.1.1
            (mckayWormaldDSwitchingForwardRawLabel z)}) +
        (∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              ¬ mckayWormaldDSwitchingForwardPredicate p.1.1
                (mckayWormaldDSwitchingForwardRawLabel z)}) =
      ∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          (mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1) := by
  calc
    (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardPredicate p.1.1
              (mckayWormaldDSwitchingForwardRawLabel z)}) +
        ∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              ¬ mckayWormaldDSwitchingForwardPredicate p.1.1
                (mckayWormaldDSwitchingForwardRawLabel z)} =
      ∑ p : mckayWormaldConfigurationClass i,
        (Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardPredicate p.1.1
                (mckayWormaldDSwitchingForwardRawLabel z)} +
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              ¬ mckayWormaldDSwitchingForwardPredicate p.1.1
                (mckayWormaldDSwitchingForwardRawLabel z)}) := by
      rw [Finset.sum_add_distrib]
    _ = ∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            (mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hcomp := Fintype.card_subtype_compl
        (fun z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 =>
          mckayWormaldDSwitchingForwardPredicate p.1.1
            (mckayWormaldDSwitchingForwardRawLabel z))
      have hle := Fintype.card_subtype_le
        (fun z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 =>
          mckayWormaldDSwitchingForwardPredicate p.1.1
            (mckayWormaldDSwitchingForwardRawLabel z))
      rw [hcomp]
      exact Nat.add_sub_of_le hle

/-- For a loop-free class with no triple links, the raw candidate aggregate
`C * (4 * delta * ((n * d - 4) * (n * d - 5)))` minus the three illegal-family bounds is a lower
bound for the valid raw candidates of the class. -/
theorem mckayWormaldDSwitchingForwardRaw_valid_classAggregate_ge_endpoint
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    Fintype.card (mckayWormaldConfigurationClass i) *
          (4 * i.2.1.1 * ((n * d - 4) * (n * d - 5))) -
        (Fintype.card (mckayWormaldConfigurationClass i) *
            (11 * (4 * i.2.1.1) * d * (n * d)) +
          (∑ p : mckayWormaldConfigurationClass i,
            4 * ((4 * i.2.1.1 * d -
              2 * ∑ v : Fin n,
                (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
              (n * d))) +
          Fintype.card (mckayWormaldConfigurationClass i) *
            (32 * i.2.1.1 ^ 2 * (n * d))) ≤
      ∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardPredicate p.1.1
              (mckayWormaldDSwitchingForwardRawLabel z)} := by
  have hbad :=
    mckayWormaldDSwitchingForwardRawInvalid_classAggregate_le_averaged
      i hloop htriple
  have htotal := mckayWormaldDSwitching_rawCandidateAggregate i
  have hsub := Nat.sub_le_sub_left hbad
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card
        (mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1))
  have hpartition :=
    mckayWormaldDSwitchingForwardRaw_valid_add_invalid_classAggregate_eq_candidate i
  calc
    Fintype.card (mckayWormaldConfigurationClass i) *
          (4 * i.2.1.1 * ((n * d - 4) * (n * d - 5))) -
        (Fintype.card (mckayWormaldConfigurationClass i) *
            (11 * (4 * i.2.1.1) * d * (n * d)) +
          (∑ p : mckayWormaldConfigurationClass i,
            4 * ((4 * i.2.1.1 * d -
              2 * ∑ v : Fin n,
                (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
              (n * d))) +
          Fintype.card (mckayWormaldConfigurationClass i) *
            (32 * i.2.1.1 ^ 2 * (n * d))) ≤
        (∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            (mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1)) -
          (Fintype.card (mckayWormaldConfigurationClass i) *
              (11 * (4 * i.2.1.1) * d * (n * d)) +
            (∑ p : mckayWormaldConfigurationClass i,
              4 * ((4 * i.2.1.1 * d -
                2 * ∑ v : Fin n,
                  (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
                (n * d))) +
            Fintype.card (mckayWormaldConfigurationClass i) *
              (32 * i.2.1.1 ^ 2 * (n * d))) := by
      rw [htotal]
    _ ≤ (∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            (mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1)) -
          (∑ p : mckayWormaldConfigurationClass i,
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                ¬ mckayWormaldDSwitchingForwardPredicate p.1.1
                  (mckayWormaldDSwitchingForwardRawLabel z)}) := hsub
    _ = ∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardPredicate p.1.1
                (mckayWormaldDSwitchingForwardRawLabel z)} := by
      rw [← hpartition]
      omega

/-- Valid raw candidates inject into the valid forward switching labels, since the label of a
raw candidate determines the candidate. -/
theorem mckayWormaldDSwitchingForwardRaw_valid_to_forwardLabel_card_le
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)} :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardPredicate p
            (mckayWormaldDSwitchingForwardRawLabel z)} ≤
      Fintype.card
        {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingForwardPredicate p x} := by
  let f :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          mckayWormaldDSwitchingForwardPredicate p
            (mckayWormaldDSwitchingForwardRawLabel z)} →
        {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingForwardPredicate p x} :=
    fun z => ⟨mckayWormaldDSwitchingForwardRawLabel z.1, z.2⟩
  have hf : Function.Injective f := by
    intro u v huv
    have hp2 : u.1.1.1 = v.1.1.1 := by
      have h := congrArg
        (fun q : {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingForwardPredicate p x} => q.1.p2) huv
      simpa [f, mckayWormaldDSwitchingForwardRawLabel] using h
    have hp1 : u.1.2.1.1 = v.1.2.1.1 := by
      have h := congrArg
        (fun q : {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingForwardPredicate p x} => q.1.p1) huv
      simpa [f, mckayWormaldDSwitchingForwardRawLabel] using h
    have hp4 : u.1.2.1.2 = v.1.2.1.2 := by
      have h := congrArg
        (fun q : {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingForwardPredicate p x} => q.1.p4) huv
      simpa [f, mckayWormaldDSwitchingForwardRawLabel] using h
    have ha : u.1.1 = v.1.1 := by
      apply Subtype.ext
      exact hp2
    have hpair : u.1.2.1 = v.1.2.1 := Prod.ext hp1 hp4
    apply Subtype.ext
    apply Sigma.ext ha
    apply (Subtype.heq_iff_coe_eq (fun w => by rw [ha])).2
    exact hpair
  exact Fintype.card_le_of_injective f hf

/-- The lower bound of `mckayWormaldDSwitchingForwardRaw_valid_classAggregate_ge_endpoint` holds
for the number of valid forward switching labels out of the class. -/
theorem mckayWormaldDSwitchingForwardRaw_valid_to_forwardLabel_classAggregate_ge_endpoint
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    Fintype.card (mckayWormaldConfigurationClass i) *
          (4 * i.2.1.1 * ((n * d - 4) * (n * d - 5))) -
        (Fintype.card (mckayWormaldConfigurationClass i) *
            (11 * (4 * i.2.1.1) * d * (n * d)) +
          (∑ p : mckayWormaldConfigurationClass i,
            4 * ((4 * i.2.1.1 * d -
              2 * ∑ v : Fin n,
                (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
              (n * d))) +
          Fintype.card (mckayWormaldConfigurationClass i) *
            (32 * i.2.1.1 ^ 2 * (n * d))) ≤
      ∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {x : mckayWormaldDSwitchingLabel n d //
            mckayWormaldDSwitchingForwardPredicate p.1.1 x} := by
  calc
    Fintype.card (mckayWormaldConfigurationClass i) *
          (4 * i.2.1.1 * ((n * d - 4) * (n * d - 5))) -
        (Fintype.card (mckayWormaldConfigurationClass i) *
            (11 * (4 * i.2.1.1) * d * (n * d)) +
          (∑ p : mckayWormaldConfigurationClass i,
            4 * ((4 * i.2.1.1 * d -
              2 * ∑ v : Fin n,
                (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
              (n * d))) +
          Fintype.card (mckayWormaldConfigurationClass i) *
            (32 * i.2.1.1 ^ 2 * (n * d))) ≤
        ∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              mckayWormaldDSwitchingForwardPredicate p.1.1
                (mckayWormaldDSwitchingForwardRawLabel z)} :=
      mckayWormaldDSwitchingForwardRaw_valid_classAggregate_ge_endpoint
        i hloop htriple
    _ ≤ ∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {x : mckayWormaldDSwitchingLabel n d //
              mckayWormaldDSwitchingForwardPredicate p.1.1 x} := by
      apply Finset.sum_le_sum
      intro p hp
      exact mckayWormaldDSwitchingForwardRaw_valid_to_forwardLabel_card_le

/-- For a loop-free class with `delta > 0` double links and no triple links, the lower bound on
forward switchings is at most the size of the class with `delta - 1` double links times
`(n * d * (d - 1))^2`. This combines the forward/reverse correspondence of switchings between the
two classes with the bound on reverse switchings into a single pairing. -/
theorem mckayWormaldDSwitchingForwardRaw_valid_endpoint_le_reverseClassCarrier
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.1.1)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    Fintype.card (mckayWormaldConfigurationClass i) *
          (4 * i.2.1.1 * ((n * d - 4) * (n * d - 5))) -
        (Fintype.card (mckayWormaldConfigurationClass i) *
            (11 * (4 * i.2.1.1) * d * (n * d)) +
          (∑ p : mckayWormaldConfigurationClass i,
            4 * ((4 * i.2.1.1 * d -
              2 * ∑ v : Fin n,
                (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
              (n * d))) +
          Fintype.card (mckayWormaldConfigurationClass i) *
            (32 * i.2.1.1 ^ 2 * (n * d))) ≤
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (n * d * (d - 1)) ^ 2 := by
  calc
    Fintype.card (mckayWormaldConfigurationClass i) *
          (4 * i.2.1.1 * ((n * d - 4) * (n * d - 5))) -
        (Fintype.card (mckayWormaldConfigurationClass i) *
            (11 * (4 * i.2.1.1) * d * (n * d)) +
          (∑ p : mckayWormaldConfigurationClass i,
            4 * ((4 * i.2.1.1 * d -
              2 * ∑ v : Fin n,
                (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
              (n * d))) +
          Fintype.card (mckayWormaldConfigurationClass i) *
            (32 * i.2.1.1 ^ 2 * (n * d))) ≤
        ∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {x : mckayWormaldDSwitchingLabel n d //
              mckayWormaldDSwitchingForwardPredicate p.1.1 x} :=
      mckayWormaldDSwitchingForwardRaw_valid_to_forwardLabel_classAggregate_ge_endpoint
        i hloop htriple
    _ = ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {x : mckayWormaldDSwitchingLabel n d //
            mckayWormaldDSwitchingReversePredicate q.1.1 x} :=
      mckayWormaldDSwitching_classFiber_card_eq_sum i hi
    _ ≤ Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) *
        (n * d * (d - 1)) ^ 2 :=
      mckayWormaldDSwitching_reverseClassFiber_card_le_initialChoices i

/-- If `0 < A ≤ P * K^2` and `0 < P`, then `C / P ≤ C * K^2 / A`. -/
theorem mckayWormald_nat_endpoint_ratio_le
    {A P K C : ℕ}
    (hA : 0 < A)
    (hP : 0 < P)
    (hinc : A ≤ P * K ^ 2) :
    ((C : ℝ) / (P : ℝ)) ≤
      ((C : ℝ) * (((K ^ 2 : ℕ) : ℝ))) / (A : ℝ) := by
  have hincR : (A : ℝ) ≤ (P : ℝ) * (((K ^ 2 : ℕ) : ℝ)) := by
    exact_mod_cast hinc
  have hAreal : (0 : ℝ) < (A : ℝ) := by
    exact_mod_cast hA
  have hPreal : (0 : ℝ) < (P : ℝ) := by
    exact_mod_cast hP
  have hC : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg _
  apply (le_div_iff₀ hAreal).2
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hPreal).2
  have hscaled := mul_le_mul_of_nonneg_left hincR hC
  nlinarith

/-- Class-size ratio bound: for a loop-free class `i` with `delta > 0` double links and no triple
links, if the forward lower bound `A` is positive, then
`|C_i| / |C_{i'}| ≤ |C_i| * (n * d * (d - 1))^2 / A`, where `i'` is the class with one fewer
double link. -/
theorem mckayWormaldDSwitchingForwardRaw_valid_endpoint_ratio_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.1.1)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0)
    (hA :
      0 < Fintype.card (mckayWormaldConfigurationClass i) *
            (4 * i.2.1.1 * ((n * d - 4) * (n * d - 5))) -
          (Fintype.card (mckayWormaldConfigurationClass i) *
              (11 * (4 * i.2.1.1) * d * (n * d)) +
            (∑ p : mckayWormaldConfigurationClass i,
              4 * ((4 * i.2.1.1 * d -
                2 * ∑ v : Fin n,
                  (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
                (n * d))) +
            Fintype.card (mckayWormaldConfigurationClass i) *
              (32 * i.2.1.1 ^ 2 * (n * d)))) :
    ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ)) ≤
      ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
        (((n * d * (d - 1)) ^ 2 : ℕ) : ℝ)) /
        (((Fintype.card (mckayWormaldConfigurationClass i) *
            (4 * i.2.1.1 * ((n * d - 4) * (n * d - 5))) -
          (Fintype.card (mckayWormaldConfigurationClass i) *
              (11 * (4 * i.2.1.1) * d * (n * d)) +
            (∑ p : mckayWormaldConfigurationClass i,
              4 * ((4 * i.2.1.1 * d -
                2 * ∑ v : Fin n,
                  (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
                (n * d))) +
            Fintype.card (mckayWormaldConfigurationClass i) *
            (32 * i.2.1.1 ^ 2 * (n * d)))) : ℕ) : ℝ) := by
  have hinc :=
    mckayWormaldDSwitchingForwardRaw_valid_endpoint_le_reverseClassCarrier
      i hi hloop htriple
  have hprod : 0 <
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (n * d * (d - 1)) ^ 2 :=
    lt_of_lt_of_le hA hinc
  have hP : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) :=
    Nat.pos_of_mul_pos_right hprod
  exact mckayWormald_nat_endpoint_ratio_le hA hP hinc

/-- The degree-square bound for the `X₂` aggregate of a class: the sum over the class of
`4 * (4 * delta * d - 2 * ∑ v, deg v ^ 2) * d * (n * d)`, where `deg v` is
`mckayWormaldDoubleLinkCellDegree`. Despite its name this is the bound, not the aggregate. -/
noncomputable def mckayWormaldDSwitchingForwardRawX2ClassAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ p : mckayWormaldConfigurationClass i,
    4 * ((4 * i.2.1.1 * d -
      2 * ∑ v : Fin n,
        (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
      (n * d))

/-- The lower bound for the valid forward switchings out of class `i`: the raw candidate
aggregate `C * (4 * delta * ((n * d - 4) * (n * d - 5)))` minus the `X₁`, `X₂` and `X₃` bounds. -/
noncomputable def mckayWormaldDSwitchingForwardRaw_validEndpoint
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  Fintype.card (mckayWormaldConfigurationClass i) *
        (4 * i.2.1.1 * ((n * d - 4) * (n * d - 5))) -
      (Fintype.card (mckayWormaldConfigurationClass i) *
          (11 * (4 * i.2.1.1) * d * (n * d)) +
        mckayWormaldDSwitchingForwardRawX2ClassAggregate i +
        Fintype.card (mckayWormaldConfigurationClass i) *
          (32 * i.2.1.1 ^ 2 * (n * d)))

/-- Dropping the degree-square correction, the `X₂` bound is at most
`C * (4 * (4 * delta * d) * d * (n * d))`. -/
theorem mckayWormaldDSwitchingForwardRaw_X2_classAggregate_le_crude
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d) :
    mckayWormaldDSwitchingForwardRawX2ClassAggregate i ≤
      Fintype.card (mckayWormaldConfigurationClass i) *
        (4 * (4 * i.2.1.1 * d) * d * (n * d)) := by
  unfold mckayWormaldDSwitchingForwardRawX2ClassAggregate
  calc
    (∑ p : mckayWormaldConfigurationClass i,
        4 * ((4 * i.2.1.1 * d -
          2 * ∑ v : Fin n,
            (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
          (n * d))) ≤
        ∑ p : mckayWormaldConfigurationClass i,
          4 * ((4 * i.2.1.1 * d) * d * (n * d)) := by
      apply Finset.sum_le_sum
      intro p hp
      apply Nat.mul_le_mul_left
      simpa [Nat.mul_assoc] using
        (Nat.mul_le_mul_right (d * (n * d))
          (Nat.sub_le
            (4 * i.2.1.1 * d)
            (2 * ∑ v : Fin n,
              (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2)))
    _ = Fintype.card (mckayWormaldConfigurationClass i) *
        (4 * (4 * i.2.1.1 * d) * d * (n * d)) := by
      rw [Finset.sum_const]
      change Fintype.card (mckayWormaldConfigurationClass i) *
            (4 * ((4 * i.2.1.1 * d) * d * (n * d))) =
          Fintype.card (mckayWormaldConfigurationClass i) *
            (4 * (4 * i.2.1.1 * d) * d * (n * d))
      ring

/-- Arithmetic positivity of the lower bound: if `C, delta > 0`, `N ≤ 2 * (N - 4)`,
`2 * (11 * d + 4 * d^2 + 8 * delta) < N - 5` and `E ≤ C * (4 * (4 * delta * d) * d * N)`, then
`C * (4 * delta) * ((N - 4) * (N - 5))` exceeds the sum of the three error terms. -/
theorem mckayWormald_raw_endpoint_pos_of_error_bound
    {C delta N d E : ℕ}
    (hC : 0 < C)
    (hdelta : 0 < delta)
    (hN : N ≤ 2 * (N - 4))
    (hcap : 2 * (11 * d + 4 * d ^ 2 + 8 * delta) < N - 5)
    (hE : E ≤ C * (4 * (4 * delta * d) * d * N)) :
    0 <
      C * (4 * delta) * ((N - 4) * (N - 5)) -
        (C * (11 * (4 * delta) * d * N) + E +
          C * (32 * delta ^ 2 * N)) := by
  have hN4 : 0 < N - 4 := by omega
  have hbase : N * (11 * d + 4 * d ^ 2 + 8 * delta) <
      (N - 4) * (N - 5) := by
    have hfirst :
        N * (11 * d + 4 * d ^ 2 + 8 * delta) ≤
          2 * (N - 4) * (11 * d + 4 * d ^ 2 + 8 * delta) := by
      exact Nat.mul_le_mul_right _ hN
    have hsecond :
        2 * (N - 4) * (11 * d + 4 * d ^ 2 + 8 * delta) <
          (N - 4) * (N - 5) := by
      have hmul := Nat.mul_lt_mul_of_pos_left hcap hN4
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hmul
    exact lt_of_le_of_lt hfirst hsecond
  have herror :
      C * (11 * (4 * delta) * d * N) + E +
          C * (32 * delta ^ 2 * N) ≤
        C * (4 * delta) * N *
          (11 * d + 4 * d ^ 2 + 8 * delta) := by
    calc
      C * (11 * (4 * delta) * d * N) + E +
            C * (32 * delta ^ 2 * N) ≤
          C * (11 * (4 * delta) * d * N) +
              C * (4 * (4 * delta * d) * d * N) +
            C * (32 * delta ^ 2 * N) := by
        exact Nat.add_le_add_right
          (Nat.add_le_add_left hE
            (C * (11 * (4 * delta) * d * N))) _
      _ = C * (4 * delta) * N *
          (11 * d + 4 * d ^ 2 + 8 * delta) := by ring
  have hfactor : 0 < C * (4 * delta) :=
    Nat.mul_pos hC (Nat.mul_pos (by decide) hdelta)
  have hscaled :
      C * (4 * delta) * N *
          (11 * d + 4 * d ^ 2 + 8 * delta) <
        C * (4 * delta) * ((N - 4) * (N - 5)) := by
    have hmul := Nat.mul_lt_mul_of_pos_left hbase hfactor
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hmul
  have htotal :
      C * (11 * (4 * delta) * d * N) + E +
          C * (32 * delta ^ 2 * N) <
        C * (4 * delta) * ((N - 4) * (N - 5)) :=
    lt_of_le_of_lt herror hscaled
  exact Nat.sub_pos_of_lt htotal

/-- The forward lower bound `mckayWormaldDSwitchingForwardRaw_validEndpoint` is positive for a
nonempty class with `delta > 0` double links once `n * d ≤ 2 * (n * d - 4)` and
`2 * (11 * d + 4 * d^2 + 8 * delta) < n * d - 5`. -/
theorem mckayWormaldDSwitchingForwardRaw_valid_endpoint_pos_of_residual_large
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.1.1)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hN : n * d ≤ 2 * (n * d - 4))
    (hcap : 2 * (11 * d + 4 * d ^ 2 + 8 * i.2.1.1) < n * d - 5) :
    0 < Fintype.card (mckayWormaldConfigurationClass i) *
          (4 * i.2.1.1 * ((n * d - 4) * (n * d - 5))) -
        (Fintype.card (mckayWormaldConfigurationClass i) *
            (11 * (4 * i.2.1.1) * d * (n * d)) +
          mckayWormaldDSwitchingForwardRawX2ClassAggregate i +
          Fintype.card (mckayWormaldConfigurationClass i) *
            (32 * i.2.1.1 ^ 2 * (n * d))) := by
  let C : ℕ := Fintype.card (mckayWormaldConfigurationClass i)
  let delta : ℕ := i.2.1.1
  let N : ℕ := n * d
  let E : ℕ := mckayWormaldDSwitchingForwardRawX2ClassAggregate i
  have hE : E ≤ C * (4 * (4 * delta * d) * d * N) := by
    dsimp [E, C, delta, N]
    exact mckayWormaldDSwitchingForwardRaw_X2_classAggregate_le_crude i
  have h :=
    mckayWormald_raw_endpoint_pos_of_error_bound
      (C := C) (delta := delta) (N := N) (d := d) (E := E)
      hcard hi hN hcap hE
  dsimp [C, delta, N, E] at h
  simpa [Nat.mul_assoc] using h

end
end Games.FeigeKilian
