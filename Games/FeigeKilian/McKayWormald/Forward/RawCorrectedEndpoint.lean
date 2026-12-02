import Games.FeigeKilian.McKayWormald.DoubleLinks.SwitchingAverage

/-!
# McKay--Wormald: a lower bound for valid forward `d`-switchings from raw candidates

This file belongs to Lemma 4.4 of McKay and Wormald, "Asymptotic enumeration by degree sequence
of graphs with degrees `o(n^(1/2))`". A raw forward candidate is a selected double-link endpoint
together with two distinct further points avoiding its four forbidden points. The file
characterizes when a raw candidate gives a valid forward `d`-switching, splits the invalid
candidates into the `X₁` (cell collision), `X₂` (a new cell pair is already linked) and
external-double (`X₃`) families, and bounds their class aggregates. This gives the lower bound
`correctedRawEndpoint_draft` on the number of valid forward switchings out of a class. Since at
most `(n * d * (d - 1))^2` reverse switchings start at each pairing of the class with one fewer
double link, the bound yields the class-size ratio estimate `correctedRawEndpoint_ratio_le_draft`.
-/

namespace Games.FeigeKilian
section
open Classical
/-- A raw candidate gives a valid forward `d`-switching exactly when its six cells are distinct,
none of the four new cell pairs `p1p2`, `p2p4`, `p5p6`, `p6p8` is linked in `p`, and the two
external links `p1p5` and `p4p8` are single links. -/
theorem rawForwardValidity_draft {n d : ℕ}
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
theorem rawIllegalPartition_draft {n d : ℕ}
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
  have hv := rawForwardValidity_draft z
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

/-- The six cells of the labelled configuration of a raw candidate are distinct. -/
def rawForwardCellDistinct_draft
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) : Prop :=
  let x := mckayWormaldDSwitchingForwardRawLabel z
  mckayWormaldDSwitchingSixCellsDistinct
    x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8
/-- The first external link of a raw candidate, between the cells of `p1` and `p5`, is a double
link. -/
def rawExternalDoubleFirst_draft
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) : Prop :=
  let x := mckayWormaldDSwitchingForwardRawLabel z
  pairingCellMultiplicity p x.p1.1 x.p5.1 = 2
/-- The second external link of a raw candidate, between the cells of `p4` and `p8`, is a double
link. -/
def rawExternalDoubleSecond_draft
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) : Prop :=
  let x := mckayWormaldDSwitchingForwardRawLabel z
  pairingCellMultiplicity p x.p4.1 x.p8.1 = 2
/-- In a loop-free pairing, a raw candidate whose six cells are not distinct lies in `X₁` or
`X₂`. -/
theorem rawCellCollision_implies_rawX1_or_rawX2_draft
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (hloop : mckayWormaldLoopPairCount p = 0)
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) :
    ¬ rawForwardCellDistinct_draft z →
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

/-- In a truncated loop-free pairing with no triple links, every invalid raw candidate lies in
`X₁`, in `X₂`, or has six distinct cells and an external double link. -/
theorem rawInvalid_implies_correctedPartition_draft
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated p)
    (htr : mckayWormaldTripleLinkCount p = 0)
    (hloop : mckayWormaldLoopPairCount p = 0)
    (z : mckayWormaldDSwitchingForwardRawCandidateChoice p) :
    ¬ mckayWormaldDSwitchingForwardPredicate p
        (mckayWormaldDSwitchingForwardRawLabel z) →
      mckayWormaldDSwitchingForwardRawX1 z ∨
        mckayWormaldDSwitchingForwardRawX2 z ∨
          (rawForwardCellDistinct_draft z ∧
            (rawExternalDoubleFirst_draft z ∨
              rawExternalDoubleSecond_draft z)) := by
  intro hbad
  have hpart := rawIllegalPartition_draft ht htr z
  dsimp only at hpart
  rcases hpart.mp hbad with hC | hC2 | hC3
  · rcases rawCellCollision_implies_rawX1_or_rawX2_draft hloop z hC with hX1 | hX2
    · exact Or.inl hX1
    · exact Or.inr (Or.inl hX2)
  · exact Or.inr (Or.inl hC2.2)
  · exact Or.inr (Or.inr ⟨hC3.1, by
      simpa [rawExternalDoubleFirst_draft, rawExternalDoubleSecond_draft] using hC3.2⟩)

/-- The number of invalid raw candidates is at most the sum of the sizes of the three families
of `rawInvalid_implies_correctedPartition_draft`. -/
theorem rawInvalid_card_le_correctedPartition_draft
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated p)
    (htr : mckayWormaldTripleLinkCount p = 0)
    (hloop : mckayWormaldLoopPairCount p = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          ¬ mckayWormaldDSwitchingForwardPredicate p
              (mckayWormaldDSwitchingForwardRawLabel z)} ≤
      Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1 z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX2 z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            rawForwardCellDistinct_draft z ∧
              (rawExternalDoubleFirst_draft z ∨
                rawExternalDoubleSecond_draft z)} := by
  let f :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        ¬ mckayWormaldDSwitchingForwardPredicate p
            (mckayWormaldDSwitchingForwardRawLabel z)} →
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
        mckayWormaldDSwitchingForwardRawX1 z ∨
          mckayWormaldDSwitchingForwardRawX2 z ∨
            (rawForwardCellDistinct_draft z ∧
              (rawExternalDoubleFirst_draft z ∨
                rawExternalDoubleSecond_draft z))} :=
    fun z => ⟨z.1,
      rawInvalid_implies_correctedPartition_draft ht htr hloop z.1 z.2⟩
  have hf : Function.Injective f := by
    intro z w h
    apply Subtype.ext
    exact congrArg (fun q => q.1) h
  have hcard := Fintype.card_le_of_injective f hf
  calc
    Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            ¬ mckayWormaldDSwitchingForwardPredicate p
                (mckayWormaldDSwitchingForwardRawLabel z)} ≤
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1 z ∨
              mckayWormaldDSwitchingForwardRawX2 z ∨
                (rawForwardCellDistinct_draft z ∧
                  (rawExternalDoubleFirst_draft z ∨
                    rawExternalDoubleSecond_draft z))} := hcard
    _ ≤ Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1 z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX2 z ∨
              (rawForwardCellDistinct_draft z ∧
                (rawExternalDoubleFirst_draft z ∨
                  rawExternalDoubleSecond_draft z))} :=
      Fintype.card_subtype_or _ _
    _ ≤ Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1 z} +
        (Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              mckayWormaldDSwitchingForwardRawX2 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
              rawForwardCellDistinct_draft z ∧
                (rawExternalDoubleFirst_draft z ∨
                  rawExternalDoubleSecond_draft z)}) := by
      exact Nat.add_le_add_left (Fintype.card_subtype_or _ _) _
    _ = Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX1 z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            mckayWormaldDSwitchingForwardRawX2 z} +
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            rawForwardCellDistinct_draft z ∧
              (rawExternalDoubleFirst_draft z ∨
                rawExternalDoubleSecond_draft z)} := by
      simp [Nat.add_assoc]

/-- The cell-distinct candidates whose first external link is double number at most `E * (E * M)`,
where `E` is the number of double-link endpoints and `M = n * d`. -/
theorem rawExternalDoubleFirst_card_le_draft
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          rawForwardCellDistinct_draft z ∧ rawExternalDoubleFirst_draft z} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
        (Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
          Fintype.card (Fin n × Fin d)) := by
  let f :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          rawForwardCellDistinct_draft z ∧ rawExternalDoubleFirst_draft z} →
        mckayWormaldDoubleLinkEndpoint p ×
          (mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d)) :=
    fun z =>
      let x := mckayWormaldDSwitchingForwardRawLabel z.1
      let hcell := mckayWormaldDSwitchingSixCellsDistinct_ne
        z.2.1 (i := 0) (j := 3) (by decide)
      let hcell' : x.p1.1 ≠ (p.1 x.p1).1 := by
        simpa [x, mckayWormaldDSwitchingForwardRawLabel, mckayWormaldDSwitchingCellMap] using hcell
      let hmult : pairingCellMultiplicity p x.p1.1 (p.1 x.p1).1 = 2 := by
        simpa [x, mckayWormaldDSwitchingForwardRawLabel,
          rawExternalDoubleFirst_draft] using z.2.2
      (z.1.1,
        (⟨x.p1, hcell', hmult⟩, x.p4))
  have hf : Function.Injective f := by
    intro z w h
    have ha : z.1.1 = w.1.1 := congrArg Prod.fst h
    have he :
        (mckayWormaldDSwitchingForwardRawLabel z.1).p1 =
          (mckayWormaldDSwitchingForwardRawLabel w.1).p1 := by
      have hh := congrArg (fun q => q.2.1) h
      exact congrArg Subtype.val hh
    have hy :
        (mckayWormaldDSwitchingForwardRawLabel z.1).p4 =
          (mckayWormaldDSwitchingForwardRawLabel w.1).p4 := by
      have hh := congrArg (fun q => q.2.2) h
      exact hh
    apply Subtype.ext
    apply Sigma.ext ha
    apply (Subtype.heq_iff_coe_eq (fun v => by rw [ha])).2
    apply Prod.ext
    · exact he
    · exact hy
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          rawForwardCellDistinct_draft z ∧ rawExternalDoubleFirst_draft z} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d))) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
          (Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
            Fintype.card (Fin n × Fin d)) := by
      simp

/-- The analogue of `rawExternalDoubleFirst_card_le_draft` for the second external link. -/
theorem rawExternalDoubleSecond_card_le_draft
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          rawForwardCellDistinct_draft z ∧ rawExternalDoubleSecond_draft z} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
        (Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
          Fintype.card (Fin n × Fin d)) := by
  let f :
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          rawForwardCellDistinct_draft z ∧ rawExternalDoubleSecond_draft z} →
        mckayWormaldDoubleLinkEndpoint p ×
          (mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d)) :=
    fun z =>
      let x := mckayWormaldDSwitchingForwardRawLabel z.1
      let hcell := mckayWormaldDSwitchingSixCellsDistinct_ne
        z.2.1 (i := 2) (j := 5) (by decide)
      let hcell' : x.p4.1 ≠ (p.1 x.p4).1 := by
        simpa [x, mckayWormaldDSwitchingForwardRawLabel,
          mckayWormaldDSwitchingCellMap] using hcell
      let hmult : pairingCellMultiplicity p x.p4.1 (p.1 x.p4).1 = 2 := by
        simpa [x, mckayWormaldDSwitchingForwardRawLabel,
          rawExternalDoubleSecond_draft] using z.2.2
      (z.1.1,
        (⟨x.p4, hcell', hmult⟩, x.p1))
  have hf : Function.Injective f := by
    intro z w h
    have ha : z.1.1 = w.1.1 := congrArg Prod.fst h
    have he :
        (mckayWormaldDSwitchingForwardRawLabel z.1).p4 =
          (mckayWormaldDSwitchingForwardRawLabel w.1).p4 := by
      have hh := congrArg (fun q => q.2.1) h
      exact congrArg Subtype.val hh
    have hy :
        (mckayWormaldDSwitchingForwardRawLabel z.1).p1 =
          (mckayWormaldDSwitchingForwardRawLabel w.1).p1 := by
      have hh := congrArg (fun q => q.2.2) h
      exact hh
    apply Subtype.ext
    apply Sigma.ext ha
    apply (Subtype.heq_iff_coe_eq (fun v => by rw [ha])).2
    apply Prod.ext
    · exact hy
    · exact he
  calc
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          rawForwardCellDistinct_draft z ∧ rawExternalDoubleSecond_draft z} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint p ×
            (mckayWormaldDoubleLinkEndpoint p × (Fin n × Fin d))) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
          (Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
            Fintype.card (Fin n × Fin d)) := by
      simp

/-- The cell-distinct candidates with an external double link number at most `2 * E * (E * M)`. -/
theorem rawExternalDouble_card_le_draft
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
          rawForwardCellDistinct_draft z ∧
            (rawExternalDoubleFirst_draft z ∨
              rawExternalDoubleSecond_draft z)} ≤
      2 * (Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
        (Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
          Fintype.card (Fin n × Fin d))) := by
  have hcard := Fintype.card_subtype_or
    (fun z : mckayWormaldDSwitchingForwardRawCandidateChoice p =>
      rawForwardCellDistinct_draft z ∧ rawExternalDoubleFirst_draft z)
    (fun z : mckayWormaldDSwitchingForwardRawCandidateChoice p =>
      rawForwardCellDistinct_draft z ∧ rawExternalDoubleSecond_draft z)
  have hfirst := rawExternalDoubleFirst_card_le_draft p
  have hsecond := rawExternalDoubleSecond_card_le_draft p
  have hor :
      Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            (rawForwardCellDistinct_draft z ∧ rawExternalDoubleFirst_draft z) ∨
              (rawForwardCellDistinct_draft z ∧ rawExternalDoubleSecond_draft z)} ≤
        2 * (Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
          (Fintype.card (mckayWormaldDoubleLinkEndpoint p) *
            Fintype.card (Fin n × Fin d))) := by
    calc
      _ ≤ Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            rawForwardCellDistinct_draft z ∧ rawExternalDoubleFirst_draft z} +
          Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p //
            rawForwardCellDistinct_draft z ∧ rawExternalDoubleSecond_draft z} := hcard
      _ ≤ _ := by omega
  simpa [and_or_left] using hor


/-- Over a class with `delta` double links, the cell-distinct external-double candidates number
at most `32 * delta^2 * (n * d)` per pairing. -/
theorem rawExternalDouble_classAggregate_le_draft
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d) :
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
          rawForwardCellDistinct_draft z ∧
            (rawExternalDoubleFirst_draft z ∨
              rawExternalDoubleSecond_draft z)}) ≤
      Fintype.card (mckayWormaldConfigurationClass i) *
        (32 * i.2.1.1 ^ 2 * (n * d)) := by
  have hterm : ∀ p : mckayWormaldConfigurationClass i,
      Fintype.card
        {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
          rawForwardCellDistinct_draft z ∧
            (rawExternalDoubleFirst_draft z ∨
              rawExternalDoubleSecond_draft z)} ≤
        32 * i.2.1.1 ^ 2 * (n * d) := by
    intro p
    have hendpoint :
        Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) =
          4 * i.2.1.1 := by
      calc
        Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) =
            4 * mckayWormaldDoubleLinkCount p.1.1 :=
          mckayWormaldDoubleLinkEndpoint_card p.1.1
        _ = 4 * i.2.1.1 := by
          rw [mckayWormaldConfigurationClass_doubleLinkCount_eq i p]
    have hraw := rawExternalDouble_card_le_draft p.1.1
    rw [hendpoint] at hraw
    have hraw' :
        Fintype.card
            {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
              rawForwardCellDistinct_draft z ∧
                (rawExternalDoubleFirst_draft z ∨
                  rawExternalDoubleSecond_draft z)} ≤
          2 * ((4 * i.2.1.1) * ((4 * i.2.1.1) * (n * d))) := by
      simpa only [Fintype.card_prod, Fintype.card_fin] using hraw
    calc
      Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            rawForwardCellDistinct_draft z ∧
              (rawExternalDoubleFirst_draft z ∨
                rawExternalDoubleSecond_draft z)} ≤
          2 * ((4 * i.2.1.1) * ((4 * i.2.1.1) * (n * d))) := hraw'
      _ = 32 * i.2.1.1 ^ 2 * (n * d) := by ring
  calc
    (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            rawForwardCellDistinct_draft z ∧
              (rawExternalDoubleFirst_draft z ∨
                rawExternalDoubleSecond_draft z)}) ≤
        ∑ _p : mckayWormaldConfigurationClass i,
          32 * i.2.1.1 ^ 2 * (n * d) := by
      apply Finset.sum_le_sum
      intro p hp
      exact hterm p
    _ = Fintype.card (mckayWormaldConfigurationClass i) *
        (32 * i.2.1.1 ^ 2 * (n * d)) := by simp
/-- The number of invalid raw forward candidates, summed over the configuration class `i`. -/
noncomputable def rawInvalidClassAggregate_draft
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ p : mckayWormaldConfigurationClass i,
    Fintype.card
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
        ¬ mckayWormaldDSwitchingForwardPredicate p.1.1
            (mckayWormaldDSwitchingForwardRawLabel z)}

/-- The number of raw forward candidates in `X₁`, summed over the configuration class `i`. -/
noncomputable def rawX1ClassAggregate_draft
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ p : mckayWormaldConfigurationClass i,
    Fintype.card
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
        mckayWormaldDSwitchingForwardRawX1 z}

/-- The number of cell-distinct raw forward candidates with an external double link, summed over
the configuration class `i`. -/
noncomputable def rawCorrectedExternalDoubleClassAggregate_draft
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ p : mckayWormaldConfigurationClass i,
    Fintype.card
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
        rawForwardCellDistinct_draft z ∧
            (rawExternalDoubleFirst_draft z ∨
              rawExternalDoubleSecond_draft z)}

/-- The upper bound for the `X₂` class aggregate in terms of double-link cell degrees: the sum
over the class of `4 * (4 * delta * d - 2 * ∑ v, deg v ^ 2) * d * (n * d)`, where `deg v` is
`mckayWormaldDoubleLinkCellDegree`. -/
noncomputable def rawX2DegreeSquareAggregate_draft
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ p : mckayWormaldConfigurationClass i,
    4 * ((4 * i.2.1.1 * d -
      2 * ∑ v : Fin n,
        (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d * (n * d))

/-- The number of raw forward candidates, summed over the configuration class `i`. -/
noncomputable def rawCandidateClassAggregate_draft
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ p : mckayWormaldConfigurationClass i,
    Fintype.card (mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1)

/-- The number of raw forward candidates giving a valid forward `d`-switching, summed over the
configuration class `i`. -/
noncomputable def rawValidClassAggregate_draft
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ p : mckayWormaldConfigurationClass i,
    Fintype.card
      {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
        mckayWormaldDSwitchingForwardPredicate p.1.1
          (mckayWormaldDSwitchingForwardRawLabel z)}

/-- The lower bound for the valid raw candidates of class `i`: the candidate aggregate minus the
`X₁` bound `C * (11 * (4 * delta) * d * (n * d))`, the `X₂` bound
`rawX2DegreeSquareAggregate_draft`, and the external-double bound
`C * (32 * delta^2 * (n * d))`, where `C` is the class size. -/
noncomputable def correctedRawEndpoint_draft
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  rawCandidateClassAggregate_draft i -
    (Fintype.card (mckayWormaldConfigurationClass i) *
        (11 * (4 * i.2.1.1) * d * (n * d)) +
      rawX2DegreeSquareAggregate_draft i +
      Fintype.card (mckayWormaldConfigurationClass i) *
        (32 * i.2.1.1 ^ 2 * (n * d)))

/-- Valid raw candidates inject into the valid forward labels of `p`. -/
theorem rawValid_to_forwardLabel_card_le_draft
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

theorem rawValidClassAggregate_le_forwardLabelAggregate_draft
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    rawValidClassAggregate_draft i ≤
      ∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {x : mckayWormaldDSwitchingLabel n d //
            mckayWormaldDSwitchingForwardPredicate p.1.1 x} := by
  unfold rawValidClassAggregate_draft
  apply Finset.sum_le_sum
  intro p hp
  exact rawValid_to_forwardLabel_card_le_draft

/-- Valid and invalid raw candidates together make up all raw candidates of the class. -/
theorem rawValid_add_invalid_eq_candidate_draft
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    rawValidClassAggregate_draft i + rawInvalidClassAggregate_draft i =
      rawCandidateClassAggregate_draft i := by
  unfold rawValidClassAggregate_draft rawInvalidClassAggregate_draft
    rawCandidateClassAggregate_draft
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

/-- For a loop-free class with no triple links, the invalid aggregate is at most the sum of the
`X₁`, `X₂` and external-double aggregates. -/
theorem rawInvalid_classAggregate_components_le_draft
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    rawInvalidClassAggregate_draft i ≤
      rawX1ClassAggregate_draft i +
        mckayWormaldDSwitchingForwardRawX2_classAggregate i +
        rawCorrectedExternalDoubleClassAggregate_draft i := by
  unfold rawInvalidClassAggregate_draft rawX1ClassAggregate_draft
    rawCorrectedExternalDoubleClassAggregate_draft
    mckayWormaldDSwitchingForwardRawX2_classAggregate
  calc
    (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            ¬ mckayWormaldDSwitchingForwardPredicate p.1.1
                (mckayWormaldDSwitchingForwardRawLabel z)}) ≤
        ∑ p : mckayWormaldConfigurationClass i,
          (Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX1 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                mckayWormaldDSwitchingForwardRawX2 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
                rawForwardCellDistinct_draft z ∧
                  (rawExternalDoubleFirst_draft z ∨
                    rawExternalDoubleSecond_draft z)}) := by
      apply Finset.sum_le_sum
      intro p hp
      have hloop' : mckayWormaldLoopPairCount p.1.1 = 0 := by
        rw [mckayWormaldConfigurationClass_loopCount_eq i p]
        exact hloop
      have htriple' : mckayWormaldTripleLinkCount p.1.1 = 0 := by
        rw [mckayWormaldConfigurationClass_tripleLinkCount_eq i p]
        exact htriple
      exact rawInvalid_card_le_correctedPartition_draft
        p.1.2 htriple' hloop'
    _ = _ := by simp only [Finset.sum_add_distrib]

/-- For a loop-free class with no triple links, the `X₂` class aggregate is at most
`rawX2DegreeSquareAggregate_draft`. -/
theorem rawX2_classAggregate_le_degreeSquare_draft
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    mckayWormaldDSwitchingForwardRawX2_classAggregate i ≤
      rawX2DegreeSquareAggregate_draft i := by
  unfold mckayWormaldDSwitchingForwardRawX2_classAggregate
  unfold rawX2DegreeSquareAggregate_draft
  have hX2le :
      (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {z : mckayWormaldDSwitchingForwardRawCandidateChoice p.1.1 //
            mckayWormaldDSwitchingForwardRawX2 z}) ≤
        mckayWormaldDSwitchingForwardRawX2_p1p2_classAggregate i +
          mckayWormaldDSwitchingForwardRawX2_p2p4_classAggregate i +
          mckayWormaldDSwitchingForwardRawX2_p5p6_classAggregate i +
          mckayWormaldDSwitchingForwardRawX2_p6p8_classAggregate i := by
    simpa [mckayWormaldDSwitchingForwardRawX2_classAggregate] using
      (mckayWormaldDSwitchingForwardRawX2_classAggregate_card_le i)
  have hX2branch :=
    mckayWormaldDSwitchingForwardRawX2_branchAggregate_eq_fourfold_endpointCard_degreeSquare
      i hloop htriple
  have hX2norm :
      mckayWormaldDSwitchingForwardRawX2_p1p2_classAggregate i +
          mckayWormaldDSwitchingForwardRawX2_p2p4_classAggregate i +
          mckayWormaldDSwitchingForwardRawX2_p5p6_classAggregate i +
          mckayWormaldDSwitchingForwardRawX2_p6p8_classAggregate i =
        ∑ p : mckayWormaldConfigurationClass i,
          4 * ((4 * i.2.1.1 * d -
            2 * ∑ v : Fin n,
              (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
            (n * d)) := by
    calc
      _ = ∑ p : mckayWormaldConfigurationClass i,
          4 * ((Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) * d -
            2 * ∑ v : Fin n,
              (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
            Fintype.card (Fin n × Fin d)) := hX2branch
      _ = ∑ p : mckayWormaldConfigurationClass i,
          4 * ((4 * i.2.1.1 * d -
            2 * ∑ v : Fin n,
              (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
            (n * d)) := by
        apply Finset.sum_congr rfl
        intro p hp
        have hendpoint :
            Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) =
              4 * i.2.1.1 := by
          calc
            Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) =
                4 * mckayWormaldDoubleLinkCount p.1.1 :=
              mckayWormaldDoubleLinkEndpoint_card p.1.1
            _ = 4 * i.2.1.1 := by
              rw [mckayWormaldConfigurationClass_doubleLinkCount_eq i p]
        simp only [Fintype.card_prod, Fintype.card_fin, hendpoint]
  exact hX2le.trans_eq hX2norm

/-- For a loop-free class with no triple links, the invalid aggregate is at most the sum of the
three bounds subtracted in `correctedRawEndpoint_draft`. -/
theorem rawInvalid_classAggregate_le_corrected_draft
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    rawInvalidClassAggregate_draft i ≤
      Fintype.card (mckayWormaldConfigurationClass i) *
          (11 * (4 * i.2.1.1) * d * (n * d)) +
        rawX2DegreeSquareAggregate_draft i +
        Fintype.card (mckayWormaldConfigurationClass i) *
          (32 * i.2.1.1 ^ 2 * (n * d)) := by
  have hcomponents :=
    rawInvalid_classAggregate_components_le_draft i hloop htriple
  have hX1 :
      rawX1ClassAggregate_draft i ≤
        Fintype.card (mckayWormaldConfigurationClass i) *
          (11 * (4 * i.2.1.1) * d * (n * d)) := by
    simpa [rawX1ClassAggregate_draft] using
      (mckayWormaldDSwitchingForwardRawX1_classAggregate_card_le i)
  have hX2 := rawX2_classAggregate_le_degreeSquare_draft i hloop htriple
  have hX3 :
      rawCorrectedExternalDoubleClassAggregate_draft i ≤
        Fintype.card (mckayWormaldConfigurationClass i) *
          (32 * i.2.1.1 ^ 2 * (n * d)) := by
    simpa [rawCorrectedExternalDoubleClassAggregate_draft] using
      (rawExternalDouble_classAggregate_le_draft i)
  calc
    _ ≤ _ := hcomponents
    _ ≤
        Fintype.card (mckayWormaldConfigurationClass i) *
            (11 * (4 * i.2.1.1) * d * (n * d)) +
          mckayWormaldDSwitchingForwardRawX2_classAggregate i +
          rawCorrectedExternalDoubleClassAggregate_draft i := by
      exact Nat.add_le_add_right (Nat.add_le_add_right hX1 _) _
    _ ≤
        Fintype.card (mckayWormaldConfigurationClass i) *
            (11 * (4 * i.2.1.1) * d * (n * d)) +
          rawX2DegreeSquareAggregate_draft i +
          rawCorrectedExternalDoubleClassAggregate_draft i := by
      exact Nat.add_le_add_right (Nat.add_le_add_left hX2 _) _
    _ ≤ _ := Nat.add_le_add_left hX3 _

/-- For a loop-free class with no triple links, `correctedRawEndpoint_draft` is a lower bound for
the valid raw candidate aggregate. -/
theorem rawValidClassAggregate_ge_correctedEndpoint_draft
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    correctedRawEndpoint_draft i ≤
      rawValidClassAggregate_draft i := by
  unfold correctedRawEndpoint_draft
  have hbad := rawInvalid_classAggregate_le_corrected_draft i hloop htriple
  have hsub := Nat.sub_le_sub_left hbad (rawCandidateClassAggregate_draft i)
  have hidentity := rawValid_add_invalid_eq_candidate_draft i
  calc
    rawCandidateClassAggregate_draft i -
          (Fintype.card (mckayWormaldConfigurationClass i) *
              (11 * (4 * i.2.1.1) * d * (n * d)) +
            rawX2DegreeSquareAggregate_draft i +
            Fintype.card (mckayWormaldConfigurationClass i) *
              (32 * i.2.1.1 ^ 2 * (n * d))) ≤
        rawCandidateClassAggregate_draft i -
          rawInvalidClassAggregate_draft i := hsub
    _ = rawValidClassAggregate_draft i := by
      rw [← hidentity]
      omega

/-- For a loop-free class with no triple links, `correctedRawEndpoint_draft` is a lower bound for
the number of valid forward `d`-switchings out of the class. -/
theorem forwardLabelAggregate_ge_correctedRawEndpoint_draft
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    correctedRawEndpoint_draft i ≤
      ∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {x : mckayWormaldDSwitchingLabel n d //
            mckayWormaldDSwitchingForwardPredicate p.1.1 x} := by
  unfold correctedRawEndpoint_draft
  calc
    rawCandidateClassAggregate_draft i -
          (Fintype.card (mckayWormaldConfigurationClass i) *
              (11 * (4 * i.2.1.1) * d * (n * d)) +
            rawX2DegreeSquareAggregate_draft i +
            Fintype.card (mckayWormaldConfigurationClass i) *
              (32 * i.2.1.1 ^ 2 * (n * d))) ≤
        rawValidClassAggregate_draft i :=
      rawValidClassAggregate_ge_correctedEndpoint_draft i hloop htriple
    _ ≤ ∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {x : mckayWormaldDSwitchingLabel n d //
              mckayWormaldDSwitchingForwardPredicate p.1.1 x} :=
      rawValidClassAggregate_le_forwardLabelAggregate_draft i

/-- For a loop-free class with `delta > 0` double links and no triple links,
`correctedRawEndpoint_draft` is at most the size of the class with `delta - 1` double links times
`(n * d * (d - 1))^2`, the bound on reverse switchings out of each of its pairings. -/
theorem correctedRawEndpoint_le_reverseClassCarrier_draft
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.1.1)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    correctedRawEndpoint_draft i ≤
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (n * d * (d - 1)) ^ 2 := by
  unfold correctedRawEndpoint_draft
  calc
    rawCandidateClassAggregate_draft i -
          (Fintype.card (mckayWormaldConfigurationClass i) *
              (11 * (4 * i.2.1.1) * d * (n * d)) +
            rawX2DegreeSquareAggregate_draft i +
            Fintype.card (mckayWormaldConfigurationClass i) *
              (32 * i.2.1.1 ^ 2 * (n * d))) ≤
        ∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {x : mckayWormaldDSwitchingLabel n d //
              mckayWormaldDSwitchingForwardPredicate p.1.1 x} :=
      forwardLabelAggregate_ge_correctedRawEndpoint_draft i hloop htriple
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
theorem ratio_le_of_nat_endpoint_draft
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

/-- Class-size ratio bound from the forward switching count: for a loop-free class `i` with
`delta > 0` double links and no triple links, if `A = correctedRawEndpoint_draft i` is positive,
then `|C_i| / |C_{i'}| ≤ |C_i| * (n * d * (d - 1))^2 / A`, where `i'` is the class with one
fewer double link. -/
theorem correctedRawEndpoint_ratio_le_draft
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.1.1)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0)
    (hA : 0 < correctedRawEndpoint_draft i) :
    ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ)) ≤
      ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
        (((n * d * (d - 1)) ^ 2 : ℕ) : ℝ)) /
        (correctedRawEndpoint_draft i : ℝ) := by
  have hinc := correctedRawEndpoint_le_reverseClassCarrier_draft
    i hi hloop htriple
  have hprod :
      0 < Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) *
        (n * d * (d - 1)) ^ 2 :=
    lt_of_lt_of_le hA hinc
  have hP :
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) :=
    Nat.pos_of_mul_pos_right hprod
  exact ratio_le_of_nat_endpoint_draft hA hP hinc

end
end Games.FeigeKilian
