import Games.FeigeKilian.McKayWormald.Reverse.Y4FixedD
import Games.FeigeKilian.McKayWormald.Reverse.Y2Reindex
import Games.FeigeKilian.McKayWormald.Lemma35.FactorialMoment
import Games.FeigeKilian.McKayWormald.Selectors.AverageAdmissibility
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# McKay--Wormald: the reverse `Y₄` lower bound and the adjacent class ratio bracket

The reverse `Y₄` case of the double-link switching (McKay--Wormald Lemma 4.4) splits into four
cases according to which old link (`{p1,p2}`, `{p3,p4}`, `{p5,p6}`, `{p7,p8}`) lies on a cell
pair of multiplicity other than one.  Each case injects into a target of choices with a
prescribed double-link endpoint (`mckayWormaldDSwitchingReverseY4Target`).  This file proves the
converse bound: inverting a target choice and discarding the choices in `Y₁` gives a lower bound
for each case, so the error term is the number of `Y₁` choices, with no surjectivity assumed.

The four cases are then combined by inclusion-exclusion.  The two adjacent overlaps are bounded
by the factorial degree moment of the double-link graph (as in McKay--Wormald Lemma 3.5), the
four non-adjacent overlaps by products of endpoint fibers, and the `Y₂ ∩ Y₄` overlaps are
bounded as well.  The resulting signed lower bound for `Y₄` gives an upper bound on the class
average of valid reverse labels, and hence on the ratio of the sizes of adjacent configuration
classes.  Together with the forward lower bound this yields the two-sided ratio bracket of
Lemma 4.4, first for fixed `n` and then for all large `n` when `d(n) = o(√n)`.

## Main results
* `mckayWormaldDSwitching_reverseY4_classAggregate_ge_target_sub_y1_sub_intersection_normalized_signed`:
  the signed lower bound for the normalized `Y₄` aggregate.
* `mckayWormaldDSwitching_cleanAdjacentClass_ratio_bracket_sharpY4_signed`: the two-sided
  bracket on the adjacent class ratio for fixed `n`.
* `mckayWormaldSelectors_eventually_cleanAdjacentClass_ratio_le_sharpY4_signed_of_factorial` and
  `mckayWormaldSelectors_eventually_cleanAdjacentClass_ratio_ge_sharpY4_signed`: the upper and
  lower bounds for all large `n`.
-/

namespace Games.FeigeKilian
section

open Classical

/-- The overlap of `Y₂` with the `{p1,p2}` case of `Y₄` has at most
`|DoubleLinkEndpoint| · d⁴` elements: the choice is determined by the double-link endpoint, the
matching pair witnessing the `p₂--p₆` link, and three further ports, which fix the two ordered
same-cell pairs. -/
theorem mckayWormaldDSwitching_reverseY2_Y4P1P2_intersection_card_le
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q z ∧
            mckayWormaldDSwitchingReverseY4P1P2 q z} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d ^ 4 := by
  let α := mckayWormaldDSwitchingReverseInitialChoice n d
  let I := {z : α //
    mckayWormaldDSwitchingReverseY2 q z ∧
      mckayWormaldDSwitchingReverseY4P1P2 q z}
  have hfiber :
      ∀ z : I,
        Nonempty (pairingCellFiber q z.1.1.1 z.1.2.1) := by
    intro z
    have hpos :
        0 < Fintype.card (pairingCellFiber q z.1.1.1 z.1.2.1) := by
      apply Nat.pos_of_ne_zero
      change pairingCellMultiplicity q z.1.1.1 z.1.2.1 ≠ 0
      simpa [α, mckayWormaldDSwitchingReverseY2,
        mckayWormaldDSwitchingReverseY2Raw,
        mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.1.2
    exact Fintype.card_pos_iff.mp hpos
  let choose :
      ∀ z : I, pairingCellFiber q z.1.1.1 z.1.2.1 :=
    fun z => Classical.choice (hfiber z)
  let endpoint : ∀ z : I, mckayWormaldDoubleLinkEndpoint q := fun z => by
    let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1
    let p2 : Fin n × Fin d := (z.1.1.1, z.1.1.2.1.1)
    have hdiag : ¬ mckayWormaldDSwitchingReverseDiagonalBadChoice q z.1 := by
      intro h
      exact z.2.2.1 (Or.inl h)
    have hdiag' :=
      mckayWormaldDSwitching_reverseInitialChoice_not_diagonalBadChoice
        q z.1 hdiag
    have hAB : p2.1 ≠ (q.1 p2).1 := by
      simpa [p2, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
        hdiag'.1.symm
    have hznotone :
        pairingCellMultiplicity q (q.1 p2).1 p2.1 ≠ 1 := by
      simpa [mckayWormaldDSwitchingReverseY4P1P2, x, p2,
        mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.2.2
    have hnotone : pairingCellMultiplicity q p2.1 (q.1 p2).1 ≠ 1 := by
      intro h
      exact hznotone (by
        rw [mckayWormald_pairingCellMultiplicity_comm q]
        exact h)
    have htwo :=
      mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
        ht htr p2 hAB hnotone
    exact ⟨p2, ⟨hAB, htwo⟩⟩
  let f : I →
      mckayWormaldDoubleLinkEndpoint q ×
        (Fin d × (Fin d × (Fin d × Fin d))) := fun z =>
    (endpoint z,
      (z.1.1.2.1.2,
        ((choose z).1, (z.1.2.2.1.1, z.1.2.2.1.2))))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hendpoint :
        endpoint x = endpoint y :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × (Fin d × (Fin d × Fin d))) => r.1) h
    have he :
        (endpoint x).1 = (endpoint y).1 :=
      congrArg Subtype.val hendpoint
    have he' :
        (x.1.1.1, x.1.1.2.1.1) =
          (y.1.1.1, y.1.1.2.1.1) := by
      simpa [endpoint] using he
    have hpoint :
        x.1.1.1 = y.1.1.1 ∧
          x.1.1.2.1.1 = y.1.1.2.1.1 :=
      ⟨congrArg (fun z : Fin n × Fin d => z.1) he',
        congrArg (fun z : Fin n × Fin d => z.2) he'⟩
    have hport3 :
        x.1.1.2.1.2 = y.1.1.2.1.2 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × (Fin d × (Fin d × Fin d))) => r.2.1) h
    have hfirst : x.1.1 = y.1.1 := by
      exact Prod.ext hpoint.1 (by
        apply Subtype.ext
        exact Prod.ext hpoint.2 hport3)
    have hchoose :
        (choose x).1 = (choose y).1 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × (Fin d × (Fin d × Fin d))) => r.2.2.1) h
    have hsecondFirstPort :
        x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × (Fin d × (Fin d × Fin d))) => r.2.2.2.1) h
    have hsecondOtherPort :
        x.1.2.2.1.2 = y.1.2.2.1.2 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × (Fin d × (Fin d × Fin d))) => r.2.2.2.2) h
    have hchosenPoint :
        (x.1.1.1, (choose x).1) =
          (y.1.1.1, (choose y).1) :=
      Prod.ext hpoint.1 hchoose
    have hsecondCell : x.1.2.1 = y.1.2.1 := by
      calc
        x.1.2.1 = (q.1 (x.1.1.1, (choose x).1)).1 :=
          (choose x).2.symm
        _ = (q.1 (y.1.1.1, (choose y).1)).1 :=
          congrArg (fun r : Fin n × Fin d => (q.1 r).1) hchosenPoint
        _ = y.1.2.1 :=
          (choose y).2
    have hsecondPair : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hsecondFirstPort hsecondOtherPort
    have hsecond : x.1.2 = y.1.2 :=
      Prod.ext hsecondCell hsecondPair
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  change Fintype.card I ≤ _
  calc
    Fintype.card I ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint q ×
            (Fin d × (Fin d × (Fin d × Fin d)))) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d ^ 4 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_reverseY2_Y4P1P2_intersection_classAggregate_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z}) ≤
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (4 * (i.2.1.1 - 1) * d ^ 4) := by
  have hterm : ∀ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z} ≤
        4 * (i.2.1.1 - 1) * d ^ 4 := by
    intro q
    have htrPred :=
      mckayWormaldConfigurationClass_tripleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    have htr : mckayWormaldTripleLinkCount q.1.1 = 0 := by
      simpa [mckayWormaldClassIndexDoublePred, hzero] using htrPred
    have hdoubleCount :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    have hdoubleEndpoint :
        Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
          4 * (i.2.1.1 - 1) := by
      calc
        Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
            4 * mckayWormaldDoubleLinkCount q.1.1 :=
          mckayWormaldDoubleLinkEndpoint_card q.1.1
        _ = 4 * (i.2.1.1 - 1) := by
          simpa [mckayWormaldClassIndexDoublePred] using
            congrArg (fun x : ℕ => 4 * x) hdoubleCount
    have h :=
      mckayWormaldDSwitching_reverseY2_Y4P1P2_intersection_card_le
        (q := q.1.1) q.1.2 htr
    rw [hdoubleEndpoint] at h
    exact h
  calc
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z}) ≤
        ∑ _q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
          4 * (i.2.1.1 - 1) * d ^ 4 := by
      apply Finset.sum_le_sum
      intro q hq
      exact hterm q
    _ = Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) *
        (4 * (i.2.1.1 - 1) * d ^ 4) := by
      simp

/-- The overlap of `Y₂` with the `{p3,p4}` case of `Y₄`, the other orientation on the first
same-cell pair: the injection keeps the complementary port of that pair. -/
theorem mckayWormaldDSwitching_reverseY2_Y4P2P4_intersection_card_le
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q z ∧
            mckayWormaldDSwitchingReverseY4P2P4 q z} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d ^ 4 := by
  let α := mckayWormaldDSwitchingReverseInitialChoice n d
  let I := {z : α //
    mckayWormaldDSwitchingReverseY2 q z ∧
      mckayWormaldDSwitchingReverseY4P2P4 q z}
  have hfiber :
      ∀ z : I,
        Nonempty (pairingCellFiber q z.1.1.1 z.1.2.1) := by
    intro z
    have hpos :
        0 < Fintype.card (pairingCellFiber q z.1.1.1 z.1.2.1) := by
      apply Nat.pos_of_ne_zero
      change pairingCellMultiplicity q z.1.1.1 z.1.2.1 ≠ 0
      simpa [α, mckayWormaldDSwitchingReverseY2,
        mckayWormaldDSwitchingReverseY2Raw,
        mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.1.2
    exact Fintype.card_pos_iff.mp hpos
  let choose :
      ∀ z : I, pairingCellFiber q z.1.1.1 z.1.2.1 :=
    fun z => Classical.choice (hfiber z)
  let endpoint : ∀ z : I, mckayWormaldDoubleLinkEndpoint q := fun z => by
    let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1
    let p3 : Fin n × Fin d := (z.1.1.1, z.1.1.2.1.2)
    have hdist :=
      mckayWormaldDSwitching_reverseY1_not_relevant q z.1 z.2.2.1
    have hAC : p3.1 ≠ (q.1 p3).1 := by
      simpa [p3, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
        hdist.2.1
    have hnotone :
        pairingCellMultiplicity q p3.1 (q.1 p3).1 ≠ 1 := by
      simpa [mckayWormaldDSwitchingReverseY4P2P4, x, p3,
        mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.2.2
    have htwo :=
      mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
        ht htr p3 hAC hnotone
    exact ⟨p3, ⟨hAC, htwo⟩⟩
  let f : I →
      mckayWormaldDoubleLinkEndpoint q ×
        (Fin d × (Fin d × (Fin d × Fin d))) := fun z =>
    (endpoint z,
      (z.1.1.2.1.1,
        ((choose z).1, (z.1.2.2.1.1, z.1.2.2.1.2))))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hendpoint :
        endpoint x = endpoint y :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × (Fin d × (Fin d × Fin d))) => r.1) h
    have he :
        (endpoint x).1 = (endpoint y).1 :=
      congrArg Subtype.val hendpoint
    have he' :
        (x.1.1.1, x.1.1.2.1.2) =
          (y.1.1.1, y.1.1.2.1.2) := by
      simpa [endpoint] using he
    have hpoint :
        x.1.1.1 = y.1.1.1 ∧
          x.1.1.2.1.2 = y.1.1.2.1.2 :=
      ⟨congrArg (fun z : Fin n × Fin d => z.1) he',
        congrArg (fun z : Fin n × Fin d => z.2) he'⟩
    have hport2 :
        x.1.1.2.1.1 = y.1.1.2.1.1 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × (Fin d × (Fin d × Fin d))) => r.2.1) h
    have hfirst : x.1.1 = y.1.1 := by
      exact Prod.ext hpoint.1 (by
        apply Subtype.ext
        exact Prod.ext hport2 hpoint.2)
    have hchoose :
        (choose x).1 = (choose y).1 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × (Fin d × (Fin d × Fin d))) => r.2.2.1) h
    have hsecondFirstPort :
        x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × (Fin d × (Fin d × Fin d))) => r.2.2.2.1) h
    have hsecondOtherPort :
        x.1.2.2.1.2 = y.1.2.2.1.2 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × (Fin d × (Fin d × Fin d))) => r.2.2.2.2) h
    have hchosenPoint :
        (x.1.1.1, (choose x).1) =
          (y.1.1.1, (choose y).1) :=
      Prod.ext hpoint.1 hchoose
    have hsecondCell : x.1.2.1 = y.1.2.1 := by
      calc
        x.1.2.1 = (q.1 (x.1.1.1, (choose x).1)).1 :=
          (choose x).2.symm
        _ = (q.1 (y.1.1.1, (choose y).1)).1 :=
          congrArg (fun r : Fin n × Fin d => (q.1 r).1) hchosenPoint
        _ = y.1.2.1 :=
          (choose y).2
    have hsecondPair : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hsecondFirstPort hsecondOtherPort
    have hsecond : x.1.2 = y.1.2 :=
      Prod.ext hsecondCell hsecondPair
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  change Fintype.card I ≤ _
  calc
    Fintype.card I ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint q ×
            (Fin d × (Fin d × (Fin d × Fin d)))) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d ^ 4 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_reverseY2_Y4P2P4_intersection_classAggregate_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z}) ≤
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (4 * (i.2.1.1 - 1) * d ^ 4) := by
  have hterm : ∀ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z} ≤
        4 * (i.2.1.1 - 1) * d ^ 4 := by
    intro q
    have htrPred :=
      mckayWormaldConfigurationClass_tripleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    have htr : mckayWormaldTripleLinkCount q.1.1 = 0 := by
      simpa [mckayWormaldClassIndexDoublePred, hzero] using htrPred
    have hdoubleCount :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    have hdoubleEndpoint :
        Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
          4 * (i.2.1.1 - 1) := by
      calc
        Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
            4 * mckayWormaldDoubleLinkCount q.1.1 :=
          mckayWormaldDoubleLinkEndpoint_card q.1.1
        _ = 4 * (i.2.1.1 - 1) := by
          simpa [mckayWormaldClassIndexDoublePred] using
            congrArg (fun x : ℕ => 4 * x) hdoubleCount
    have h :=
      mckayWormaldDSwitching_reverseY2_Y4P2P4_intersection_card_le
        (q := q.1.1) q.1.2 htr
    rw [hdoubleEndpoint] at h
    exact h
  calc
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z}) ≤
        ∑ _q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
          4 * (i.2.1.1 - 1) * d ^ 4 := by
      apply Finset.sum_le_sum
      intro q hq
      exact hterm q
    _ = Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) *
        (4 * (i.2.1.1 - 1) * d ^ 4) := by
      simp

/-- The overlap of `Y₂` with the `{p5,p6}` case of `Y₄`: the injection keeps the `p₆` endpoint and
the matching witness in its cell, which recovers the first same-cell pair. -/
theorem mckayWormaldDSwitching_reverseY2_Y4P5P6_intersection_card_le
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q z ∧
            mckayWormaldDSwitchingReverseY4P5P6 q z} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d ^ 4 := by
  let α := mckayWormaldDSwitchingReverseInitialChoice n d
  let I := {z : α //
    mckayWormaldDSwitchingReverseY2 q z ∧
      mckayWormaldDSwitchingReverseY4P5P6 q z}
  have hfiber :
      ∀ z : I,
        Nonempty (pairingCellFiber q z.1.2.1 z.1.1.1) := by
    intro z
    have hpos :
        0 < Fintype.card (pairingCellFiber q z.1.2.1 z.1.1.1) := by
      apply Nat.pos_of_ne_zero
      change pairingCellMultiplicity q z.1.2.1 z.1.1.1 ≠ 0
      have hmul : pairingCellMultiplicity q z.1.1.1 z.1.2.1 ≠ 0 := by
        simpa [α, mckayWormaldDSwitchingReverseY2,
          mckayWormaldDSwitchingReverseY2Raw,
          mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.1.2
      intro h
      apply hmul
      rw [mckayWormald_pairingCellMultiplicity_comm q]
      exact h
    exact Fintype.card_pos_iff.mp hpos
  let choose :
      ∀ z : I, pairingCellFiber q z.1.2.1 z.1.1.1 :=
    fun z => Classical.choice (hfiber z)
  let endpoint : ∀ z : I, mckayWormaldDoubleLinkEndpoint q := fun z => by
    let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1
    let p6 : Fin n × Fin d := (z.1.2.1, z.1.2.2.1.1)
    have hdist :=
      mckayWormaldDSwitching_reverseY1_not_relevant q z.1 z.2.2.1
    have hAC : p6.1 ≠ (q.1 p6).1 := by
      simpa [p6, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
        hdist.2.2.1
    have hznotone :
        pairingCellMultiplicity q (q.1 p6).1 p6.1 ≠ 1 := by
      simpa [mckayWormaldDSwitchingReverseY4P5P6, x, p6,
        mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.2.2
    have hnotone : pairingCellMultiplicity q p6.1 (q.1 p6).1 ≠ 1 := by
      intro h
      exact hznotone (by
        rw [mckayWormald_pairingCellMultiplicity_comm q]
        exact h)
    have htwo :=
      mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
        ht htr p6 hAC hnotone
    exact ⟨p6, ⟨hAC, htwo⟩⟩
  let f : I →
      mckayWormaldDoubleLinkEndpoint q ×
        (Fin d × (Fin d × (Fin d × Fin d))) := fun z =>
    (endpoint z,
      (z.1.2.2.1.2,
        ((choose z).1, (z.1.1.2.1.1, z.1.1.2.1.2))))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hendpoint :
        endpoint x = endpoint y :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × (Fin d × (Fin d × Fin d))) => r.1) h
    have he :
        (endpoint x).1 = (endpoint y).1 :=
      congrArg Subtype.val hendpoint
    have he' :
        (x.1.2.1, x.1.2.2.1.1) =
          (y.1.2.1, y.1.2.2.1.1) := by
      simpa [endpoint] using he
    have hpoint :
        x.1.2.1 = y.1.2.1 ∧
          x.1.2.2.1.1 = y.1.2.2.1.1 :=
      ⟨congrArg (fun z : Fin n × Fin d => z.1) he',
        congrArg (fun z : Fin n × Fin d => z.2) he'⟩
    have hsecondOtherPort :
        x.1.2.2.1.2 = y.1.2.2.1.2 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × (Fin d × (Fin d × Fin d))) => r.2.1) h
    have hchoose :
        (choose x).1 = (choose y).1 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × (Fin d × (Fin d × Fin d))) => r.2.2.1) h
    have hfirstFirstPort :
        x.1.1.2.1.1 = y.1.1.2.1.1 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × (Fin d × (Fin d × Fin d))) => r.2.2.2.1) h
    have hfirstOtherPort :
        x.1.1.2.1.2 = y.1.1.2.1.2 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × (Fin d × (Fin d × Fin d))) => r.2.2.2.2) h
    have hchosenPoint :
        (x.1.2.1, (choose x).1) =
          (y.1.2.1, (choose y).1) :=
      Prod.ext hpoint.1 hchoose
    have hfirstCell : x.1.1.1 = y.1.1.1 := by
      calc
        x.1.1.1 = (q.1 (x.1.2.1, (choose x).1)).1 :=
          (choose x).2.symm
        _ = (q.1 (y.1.2.1, (choose y).1)).1 :=
          congrArg (fun r : Fin n × Fin d => (q.1 r).1) hchosenPoint
        _ = y.1.1.1 :=
          (choose y).2
    have hfirstPair : x.1.1.2 = y.1.1.2 := by
      apply Subtype.ext
      exact Prod.ext hfirstFirstPort hfirstOtherPort
    have hfirst : x.1.1 = y.1.1 :=
      Prod.ext hfirstCell hfirstPair
    have hsecondPair : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hpoint.2 hsecondOtherPort
    have hsecond : x.1.2 = y.1.2 :=
      Prod.ext hpoint.1 hsecondPair
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  change Fintype.card I ≤ _
  calc
    Fintype.card I ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint q ×
            (Fin d × (Fin d × (Fin d × Fin d)))) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d ^ 4 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_reverseY2_Y4P5P6_intersection_classAggregate_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z}) ≤
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (4 * (i.2.1.1 - 1) * d ^ 4) := by
  have hterm : ∀ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} ≤
        4 * (i.2.1.1 - 1) * d ^ 4 := by
    intro q
    have htrPred :=
      mckayWormaldConfigurationClass_tripleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    have htr : mckayWormaldTripleLinkCount q.1.1 = 0 := by
      simpa [mckayWormaldClassIndexDoublePred, hzero] using htrPred
    have hdoubleCount :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    have hdoubleEndpoint :
        Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
          4 * (i.2.1.1 - 1) := by
      calc
        Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
            4 * mckayWormaldDoubleLinkCount q.1.1 :=
          mckayWormaldDoubleLinkEndpoint_card q.1.1
        _ = 4 * (i.2.1.1 - 1) := by
          simpa [mckayWormaldClassIndexDoublePred] using
            congrArg (fun x : ℕ => 4 * x) hdoubleCount
    have h :=
      mckayWormaldDSwitching_reverseY2_Y4P5P6_intersection_card_le
        (q := q.1.1) q.1.2 htr
    rw [hdoubleEndpoint] at h
    exact h
  calc
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z}) ≤
        ∑ _q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
          4 * (i.2.1.1 - 1) * d ^ 4 := by
      apply Finset.sum_le_sum
      intro q hq
      exact hterm q
    _ = Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) *
        (4 * (i.2.1.1 - 1) * d ^ 4) := by
      simp

/-- The overlap of `Y₂` with the `{p7,p8}` case of `Y₄`: the injection keeps the `p₇` endpoint and
the matching witness in its cell. -/
theorem mckayWormaldDSwitching_reverseY2_Y4P6P8_intersection_card_le
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q z ∧
            mckayWormaldDSwitchingReverseY4P6P8 q z} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d ^ 4 := by
  let α := mckayWormaldDSwitchingReverseInitialChoice n d
  let I := {z : α //
    mckayWormaldDSwitchingReverseY2 q z ∧
      mckayWormaldDSwitchingReverseY4P6P8 q z}
  have hfiber :
      ∀ z : I,
        Nonempty (pairingCellFiber q z.1.2.1 z.1.1.1) := by
    intro z
    have hpos :
        0 < Fintype.card (pairingCellFiber q z.1.2.1 z.1.1.1) := by
      apply Nat.pos_of_ne_zero
      change pairingCellMultiplicity q z.1.2.1 z.1.1.1 ≠ 0
      have hmul : pairingCellMultiplicity q z.1.1.1 z.1.2.1 ≠ 0 := by
        simpa [α, mckayWormaldDSwitchingReverseY2,
          mckayWormaldDSwitchingReverseY2Raw,
          mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.1.2
      intro h
      apply hmul
      rw [mckayWormald_pairingCellMultiplicity_comm q]
      exact h
    exact Fintype.card_pos_iff.mp hpos
  let choose :
      ∀ z : I, pairingCellFiber q z.1.2.1 z.1.1.1 :=
    fun z => Classical.choice (hfiber z)
  let endpoint : ∀ z : I, mckayWormaldDoubleLinkEndpoint q := fun z => by
    let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1
    let p7 : Fin n × Fin d := (z.1.2.1, z.1.2.2.1.2)
    have hdist :=
      mckayWormaldDSwitching_reverseY1_not_relevant q z.1 z.2.2.1
    have hAC : p7.1 ≠ (q.1 p7).1 := by
      simpa [p7, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
        hdist.2.2.2
    have hnotone :
        pairingCellMultiplicity q p7.1 (q.1 p7).1 ≠ 1 := by
      simpa [mckayWormaldDSwitchingReverseY4P6P8, x, p7,
        mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.2.2
    have htwo :=
      mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
        ht htr p7 hAC hnotone
    exact ⟨p7, ⟨hAC, htwo⟩⟩
  let f : I →
      mckayWormaldDoubleLinkEndpoint q ×
        (Fin d × (Fin d × (Fin d × Fin d))) := fun z =>
    (endpoint z,
      (z.1.2.2.1.1,
        ((choose z).1, (z.1.1.2.1.1, z.1.1.2.1.2))))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hendpoint :
        endpoint x = endpoint y :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × (Fin d × (Fin d × Fin d))) => r.1) h
    have he :
        (endpoint x).1 = (endpoint y).1 :=
      congrArg Subtype.val hendpoint
    have he' :
        (x.1.2.1, x.1.2.2.1.2) =
          (y.1.2.1, y.1.2.2.1.2) := by
      simpa [endpoint] using he
    have hpoint :
        x.1.2.1 = y.1.2.1 ∧
          x.1.2.2.1.2 = y.1.2.2.1.2 :=
      ⟨congrArg (fun z : Fin n × Fin d => z.1) he',
        congrArg (fun z : Fin n × Fin d => z.2) he'⟩
    have hsecondOtherPort :
        x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × (Fin d × (Fin d × Fin d))) => r.2.1) h
    have hchoose :
        (choose x).1 = (choose y).1 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × (Fin d × (Fin d × Fin d))) => r.2.2.1) h
    have hfirstFirstPort :
        x.1.1.2.1.1 = y.1.1.2.1.1 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × (Fin d × (Fin d × Fin d))) => r.2.2.2.1) h
    have hfirstOtherPort :
        x.1.1.2.1.2 = y.1.1.2.1.2 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × (Fin d × (Fin d × Fin d))) => r.2.2.2.2) h
    have hchosenPoint :
        (x.1.2.1, (choose x).1) =
          (y.1.2.1, (choose y).1) :=
      Prod.ext hpoint.1 hchoose
    have hfirstCell : x.1.1.1 = y.1.1.1 := by
      calc
        x.1.1.1 = (q.1 (x.1.2.1, (choose x).1)).1 :=
          (choose x).2.symm
        _ = (q.1 (y.1.2.1, (choose y).1)).1 :=
          congrArg (fun r : Fin n × Fin d => (q.1 r).1) hchosenPoint
        _ = y.1.1.1 :=
          (choose y).2
    have hfirstPair : x.1.1.2 = y.1.1.2 := by
      apply Subtype.ext
      exact Prod.ext hfirstFirstPort hfirstOtherPort
    have hfirst : x.1.1 = y.1.1 :=
      Prod.ext hfirstCell hfirstPair
    have hsecondPair : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hsecondOtherPort hpoint.2
    have hsecond : x.1.2 = y.1.2 :=
      Prod.ext hpoint.1 hsecondPair
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  change Fintype.card I ≤ _
  calc
    Fintype.card I ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint q ×
            (Fin d × (Fin d × (Fin d × Fin d)))) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d ^ 4 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldDSwitching_reverseY2_Y4P6P8_intersection_classAggregate_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}) ≤
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (4 * (i.2.1.1 - 1) * d ^ 4) := by
  have hterm : ∀ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} ≤
        4 * (i.2.1.1 - 1) * d ^ 4 := by
    intro q
    have htrPred :=
      mckayWormaldConfigurationClass_tripleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    have htr : mckayWormaldTripleLinkCount q.1.1 = 0 := by
      simpa [mckayWormaldClassIndexDoublePred, hzero] using htrPred
    have hdoubleCount :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    have hdoubleEndpoint :
        Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
          4 * (i.2.1.1 - 1) := by
      calc
        Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
            4 * mckayWormaldDoubleLinkCount q.1.1 :=
          mckayWormaldDoubleLinkEndpoint_card q.1.1
        _ = 4 * (i.2.1.1 - 1) := by
          simpa [mckayWormaldClassIndexDoublePred] using
            congrArg (fun x : ℕ => 4 * x) hdoubleCount
    have h :=
      mckayWormaldDSwitching_reverseY2_Y4P6P8_intersection_card_le
        (q := q.1.1) q.1.2 htr
    rw [hdoubleEndpoint] at h
    exact h
  calc
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}) ≤
        ∑ _q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
          4 * (i.2.1.1 - 1) * d ^ 4 := by
      apply Finset.sum_le_sum
      intro q hq
      exact hterm q
    _ = Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) *
        (4 * (i.2.1.1 - 1) * d ^ 4) := by
      simp

/-- The overlap of the `{p3,p4}` and `{p7,p8}` cases of `Y₄` (a non-adjacent pair of cases) is
bounded by a product of endpoint fibers, using the second port of the second same-cell pair as
the double-link endpoint. -/
theorem mckayWormaldDSwitching_reverseY4P2P4_P6P8_intersection_card_le_product
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P2P4 q z ∧
            mckayWormaldDSwitchingReverseY4P6P8 q z} ≤
      (Fintype.card (mckayWormaldDoubleLinkEndpoint q) * (d - 2)) ^ 2 := by
  let B : mckayWormaldDoubleLinkEndpoint q → Type := fun e =>
    {b : Fin d // b ≠ e.1.2 ∧
      b ≠ (mckayWormaldDSwitchingSecondDoublePort e).1}
  let T₀ := Σ e : mckayWormaldDoubleLinkEndpoint q, B e
  let T := T₀ × T₀
  have hport : ∀ (e : mckayWormaldDoubleLinkEndpoint q),
      Fintype.card (B e) = d - 2 := by
    intro e
    dsimp [B]
    have hports : e.1.2 ≠ (mckayWormaldDSwitchingSecondDoublePort e).1 := by
      intro h
      apply mckayWormaldDSwitchingSecondDoublePort_ne e
      apply Subtype.ext
      exact h.symm
    have h := Fintype.card_subtype_compl (α := Fin d)
      (fun b : Fin d => b = e.1.2 ∨
        b = (mckayWormaldDSwitchingSecondDoublePort e).1)
    rw [Fintype.card_subtype_eq_or_eq_of_ne hports] at h
    simpa only [Fintype.card_fin, not_or] using h
  have hT₀ :
      Fintype.card T₀ =
        Fintype.card (mckayWormaldDoubleLinkEndpoint q) * (d - 2) := by
    dsimp [T₀]
    rw [Fintype.card_sigma]
    simp_rw [hport]
    simp
  have hT :
      Fintype.card T =
        (Fintype.card (mckayWormaldDoubleLinkEndpoint q) * (d - 2)) ^ 2 := by
    dsimp [T]
    rw [Fintype.card_prod, hT₀]
    simp [pow_two]
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY4P2P4 q z ∧
          mckayWormaldDSwitchingReverseY4P6P8 q z} → T :=
    fun z =>
      let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1
      let hY1 : ¬ mckayWormaldDSwitchingReverseY1 q z.1 := z.2.1.1
      let hcell : ¬ mckayWormaldDSwitchingReverseCellBadChoice q z.1 := by
        intro h
        exact hY1 (Or.inr h)
      let hcells :=
        mckayWormaldDSwitching_reverseInitialChoice_not_cellBadChoice q z.1 hcell
      let hne14 : x.p1.1 ≠ x.p4.1 := by
        simpa [x, mckayWormaldDSwitchingCellMap] using
          (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
            (i := (0 : Fin 6)) (j := (2 : Fin 6)) (by decide))
      let hne58 : x.p5.1 ≠ x.p8.1 := by
        simpa [x, mckayWormaldDSwitchingCellMap] using
          (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
            (i := (3 : Fin 6)) (j := (5 : Fin 6)) (by decide))
      let e1 : mckayWormaldDoubleLinkEndpoint q := by
        have hne : x.p2.1 ≠ x.p4.1 := by
          simpa [x, mckayWormaldDSwitchingCellMap] using
            (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
              (i := (1 : Fin 6)) (j := (2 : Fin 6)) (by decide))
        have hnotone :
            pairingCellMultiplicity q x.p2.1 x.p4.1 ≠ 1 := by
          simpa [x, mckayWormaldDSwitchingReverseY4P2P4,
            mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.1.2
        have htwo :=
          mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
            ht htr x.p3 hne hnotone
        exact ⟨x.p3, ⟨hne, htwo⟩⟩
      let e2 : mckayWormaldDoubleLinkEndpoint q := by
        have hdist :=
          mckayWormaldDSwitching_reverseY1_not_relevant q z.1 hY1
        have hne : x.p7.1 ≠ x.p8.1 := by
          simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
            hdist.2.2.2
        have hnotone :
            pairingCellMultiplicity q x.p7.1 x.p8.1 ≠ 1 := by
          simpa [mckayWormaldDSwitchingReverseY4P6P8, x,
            mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.2.2
        have htwo :=
          mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
            ht htr x.p7 hne hnotone
        exact ⟨x.p7, ⟨hne, htwo⟩⟩
      let hep1 : e1.1 = x.p3 := by
        rfl
      let hep2 : e2.1 = x.p7 := by
        rfl
      let hsecond1 : x.p2.2 ≠
          (mckayWormaldDSwitchingSecondDoublePort e1).1 := by
        intro h
        apply hne14
        symm
        have hpoint :
            x.p2 = (e1.1.1, (mckayWormaldDSwitchingSecondDoublePort e1).1) := by
          apply Prod.ext
          · simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
              congrArg Prod.fst hep1.symm
          · simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using h
        calc
          x.p4.1 = (q.1 e1.1).1 := by
            simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
              congrArg (fun u : Fin n × Fin d => (q.1 u).1) hep1.symm
          _ = (q.1 (e1.1.1,
              (mckayWormaldDSwitchingSecondDoublePort e1).1)).1 :=
            (mckayWormaldDSwitchingSecondDoublePort e1).2.symm
          _ = (q.1 x.p2).1 := by rw [hpoint]
          _ = x.p1.1 := by rfl
      let hsecond2 : x.p6.2 ≠
          (mckayWormaldDSwitchingSecondDoublePort e2).1 := by
        intro h
        apply hne58
        have hpoint :
            x.p6 = (e2.1.1, (mckayWormaldDSwitchingSecondDoublePort e2).1) := by
          apply Prod.ext
          · calc
              x.p6.1 = x.p7.1 := by rfl
              _ = e2.1.1 := by
                simpa using congrArg Prod.fst hep2.symm
          · simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using h
        calc
          x.p5.1 = (q.1 x.p6).1 := by rfl
          _ = (q.1 (e2.1.1,
              (mckayWormaldDSwitchingSecondDoublePort e2).1)).1 := by
            rw [hpoint]
          _ = (q.1 e2.1).1 :=
            (mckayWormaldDSwitchingSecondDoublePort e2).2
          _ = x.p8.1 := by
            simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
              congrArg (fun u : Fin n × Fin d => (q.1 u).1) hep2
      let b1 : B e1 :=
        ⟨x.p2.2, ⟨by
            simpa [e1, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
              z.1.1.2.2, hsecond1⟩⟩
      let b2 : B e2 :=
        ⟨x.p6.2, ⟨by
            simpa [e2, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
              z.1.2.2.2, hsecond2⟩⟩
      ⟨⟨e1, b1⟩, ⟨e2, b2⟩⟩
  have hf : Function.Injective f := by
    intro x y hxy
    dsimp [f] at hxy
    have hpoint1 :
        (x.1.1.1, x.1.1.2.1.2) =
          (y.1.1.1, y.1.1.2.1.2) := by
      have h := congrArg (fun r : T => r.1.1.1) hxy
      exact h
    have hport1 : x.1.1.2.1.1 = y.1.1.2.1.1 := by
      have h := congrArg (fun r : T => r.1.2.1) hxy
      exact h
    have hcell1 : x.1.1.1 = y.1.1.1 :=
      congrArg (fun u : Fin n × Fin d => u.1) hpoint1
    have hselected1 : x.1.1.2.1.2 = y.1.1.2.1.2 :=
      congrArg (fun u : Fin n × Fin d => u.2) hpoint1
    have hpair1 : x.1.1.2 = y.1.1.2 := by
      apply Subtype.ext
      exact Prod.ext hport1 hselected1
    have hfirst : x.1.1 = y.1.1 := by
      exact Prod.ext hcell1 hpair1
    have hpoint2 :
        (x.1.2.1, x.1.2.2.1.2) =
          (y.1.2.1, y.1.2.2.1.2) := by
      have h := congrArg (fun r : T => r.2.1.1) hxy
      exact h
    have hport2 : x.1.2.2.1.1 = y.1.2.2.1.1 := by
      have h := congrArg (fun r : T => r.2.2.1) hxy
      exact h
    have hcell2 : x.1.2.1 = y.1.2.1 :=
      congrArg (fun u : Fin n × Fin d => u.1) hpoint2
    have hselected2 : x.1.2.2.1.2 = y.1.2.2.1.2 :=
      congrArg (fun u : Fin n × Fin d => u.2) hpoint2
    have hpair2 : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hport2 hselected2
    have hsecond : x.1.2 = y.1.2 := by
      exact Prod.ext hcell2 hpair2
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  rw [← hT]
  exact Fintype.card_le_of_injective f hf

noncomputable section

open Classical
open Filter
open scoped BigOperators

theorem mckayWormaldDSwitching_reverseY4P2P4_P6P8_intersection_classAggregate_le_product
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}) ≤
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (4 * (i.2.1.1 - 1) * (d - 2)) ^ 2 := by
  have hterm : ∀ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} ≤
        (4 * (i.2.1.1 - 1) * (d - 2)) ^ 2 := by
    intro q
    have htrPred :=
      mckayWormaldConfigurationClass_tripleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    have htr : mckayWormaldTripleLinkCount q.1.1 = 0 := by
      simpa [mckayWormaldClassIndexDoublePred, hzero] using htrPred
    have hdoubleCount :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    have hdoubleEndpoint :
        Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
          4 * (i.2.1.1 - 1) := by
      calc
        Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
            4 * mckayWormaldDoubleLinkCount q.1.1 :=
          mckayWormaldDoubleLinkEndpoint_card q.1.1
        _ = 4 * (i.2.1.1 - 1) := by
          simpa [mckayWormaldClassIndexDoublePred] using
            congrArg (fun x : ℕ => 4 * x) hdoubleCount
    have h := mckayWormaldDSwitching_reverseY4P2P4_P6P8_intersection_card_le_product
      q.1.1 q.1.2 htr
    rw [hdoubleEndpoint] at h
    exact h
  calc
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}) ≤
        ∑ _q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
          (4 * (i.2.1.1 - 1) * (d - 2)) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      exact hterm q
    _ = Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) *
        (4 * (i.2.1.1 - 1) * (d - 2)) ^ 2 := by
      simp

/-- Truncated subtraction: `∑ f - ∑ g ≤ ∑ (f - g)` in `ℕ`.  This direction is the one needed for
lower bounds when an individual exclusion can exceed its target. -/
theorem mckayWormaldDSwitching_sum_tsub_ge_tsub_sum
    {ι : Type} [Fintype ι] (f g : ι → ℕ) :
    (∑ x, f x) - ∑ x, g x ≤ ∑ x, (f x - g x) := by
  rw [Nat.sub_le_iff_le_add, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  omega

/-- If `inv` is an injection from a target `T` into `S`, then `|T|` minus the number of targets
whose image is bad is at most the number of good elements of `S`.  This is the partition step
shared by the four `Y₄` cases. -/
theorem mckayWormaldDSwitching_card_ge_target_sub_bad_of_injective_inverse
    {T S : Type} [Fintype T] [Fintype S]
    (inv : T → S) (hinv : Function.Injective inv)
    (bad branch : S → Prop)
    (hgood : ∀ t : T, ¬ bad (inv t) → branch (inv t)) :
    Fintype.card T - Fintype.card {s : S // bad s} ≤
      Fintype.card {s : S // branch s} := by
  have hsplit :
      Fintype.card {t : T // ¬ bad (inv t)} =
        Fintype.card T - Fintype.card {t : T // bad (inv t)} :=
    Fintype.card_subtype_compl (fun t : T => bad (inv t))
  have hbad :
      Fintype.card {t : T // bad (inv t)} ≤
        Fintype.card {s : S // bad s} := by
    let f :
        {t : T // bad (inv t)} → {s : S // bad s} :=
      fun t => ⟨inv t.1, t.2⟩
    exact Fintype.card_le_of_injective f (by
      intro x y hxy
      apply Subtype.ext
      exact hinv (congrArg Subtype.val hxy))
  have hgood' :
      Fintype.card {t : T // ¬ bad (inv t)} ≤
        Fintype.card {s : S // branch s} := by
    let f :
        {t : T // ¬ bad (inv t)} → {s : S // branch s} :=
      fun t => ⟨inv t.1, hgood t.1 t.2⟩
    exact Fintype.card_le_of_injective f (by
      intro x y hxy
      apply Subtype.ext
      exact hinv (congrArg Subtype.val hxy))
  calc
    Fintype.card T - Fintype.card {s : S // bad s} ≤
        Fintype.card T - Fintype.card {t : T // bad (inv t)} :=
      Nat.sub_le_sub_left hbad _
    _ = Fintype.card {t : T // ¬ bad (inv t)} := hsplit.symm
    _ ≤ _ := hgood'

/-- Inclusion-exclusion lower bound for four predicates on a finite type: the sum of the four
counts minus the six pairwise intersections is at most the count of the union. -/
theorem mckayWormaldDSwitching_card_four_union_ge_sum_sub_pairwise
    {α : Type} [Fintype α]
    (p1 p2 p3 p4 : α → Prop)
    [DecidablePred p1] [DecidablePred p2]
    [DecidablePred p3] [DecidablePred p4] :
    Fintype.card {x : α // p1 x} +
        Fintype.card {x : α // p2 x} +
        Fintype.card {x : α // p3 x} +
        Fintype.card {x : α // p4 x} -
      (Fintype.card {x : α // p1 x ∧ p2 x} +
        Fintype.card {x : α // p1 x ∧ p3 x} +
        Fintype.card {x : α // p1 x ∧ p4 x} +
        Fintype.card {x : α // p2 x ∧ p3 x} +
        Fintype.card {x : α // p2 x ∧ p4 x} +
        Fintype.card {x : α // p3 x ∧ p4 x}) ≤
      Fintype.card {x : α // p1 x ∨ p2 x ∨ p3 x ∨ p4 x} := by
  have hcard : ∀ (p : α → Prop) [DecidablePred p],
      Fintype.card {x : α // p x} = ∑ x : α, if p x then 1 else 0 := by
    intro p inst
    rw [Fintype.card_subtype]
    simp
  rw [hcard p1, hcard p2, hcard p3, hcard p4,
    hcard (fun x => p1 x ∧ p2 x),
    hcard (fun x => p1 x ∧ p3 x),
    hcard (fun x => p1 x ∧ p4 x),
    hcard (fun x => p2 x ∧ p3 x),
    hcard (fun x => p2 x ∧ p4 x),
    hcard (fun x => p3 x ∧ p4 x),
    hcard (fun x => p1 x ∨ p2 x ∨ p3 x ∨ p4 x)]
  rw [Nat.sub_le_iff_le_add]
  repeat' first | rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  by_cases h1 : p1 x <;> by_cases h2 : p2 x <;>
    by_cases h3 : p3 x <;> by_cases h4 : p4 x <;>
      simp [h1, h2, h3, h4]

/-- The `{p1,p2}` case of `Y₄` has at least `|Y₄ target| - |Y₁|` elements: a target choice
inverts to an initial choice, and only the choices in `Y₁` are lost.  The selected endpoint
gives multiplicity two for the old `p₁--p₂` pair. -/
theorem mckayWormaldDSwitching_reverseY4P1P2_card_ge_target_sub_y1
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card (mckayWormaldDSwitchingReverseY4Target q) -
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY1 q z} ≤
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P1P2 q z} := by
  let inv :
      mckayWormaldDSwitchingReverseY4Target q →
        mckayWormaldDSwitchingReverseInitialChoice n d :=
    fun t =>
      ⟨⟨t.1.1.1, ⟨⟨t.1.1.2, t.2.1.1⟩, by
          intro h
          exact t.2.1.2.1 h.symm⟩⟩, t.2.2⟩
  have hinv : Function.Injective inv := by
    intro x y h
    have he :
        (x.1.1.1, x.1.1.2) =
          (y.1.1.1, y.1.1.2) := by
      simpa [inv] using congrArg
        (fun z : mckayWormaldDSwitchingReverseInitialChoice n d =>
          (z.1.1, z.1.2.1.1)) h
    have hb : x.2.1.1 = y.2.1.1 := by
      simpa [inv] using congrArg
        (fun z : mckayWormaldDSwitchingReverseInitialChoice n d =>
          z.1.2.1.2) h
    have hp : x.2.2 = y.2.2 := by
      simpa [inv] using congrArg
        (fun z : mckayWormaldDSwitchingReverseInitialChoice n d =>
          z.2) h
    cases x with
    | mk xe xs =>
      cases y with
      | mk ye ys =>
        dsimp at he hb hp ⊢
        have hxe : xe = ye := Subtype.ext he
        cases hxe
        let β :
            mckayWormaldDoubleLinkEndpoint q → Type :=
          fun e =>
            {b : Fin d // b ≠ e.1.2 ∧
              b ≠ (mckayWormaldDSwitchingSecondDoublePort e).1} ×
              mckayWormaldDSwitchingOrderedSameCellPair n d
        change (⟨xe, xs⟩ : Sigma β) = ⟨xe, ys⟩
        have hs : HEq xs ys :=
          heq_of_eq (Prod.ext (Subtype.ext hb) hp)
        exact Sigma.ext rfl hs
  have hinv_branch :
      ∀ (t : mckayWormaldDSwitchingReverseY4Target q),
        ¬ mckayWormaldDSwitchingReverseY1 q (inv t) →
          mckayWormaldDSwitchingReverseY4P1P2 q (inv t) := by
    intro t hgood
    refine ⟨hgood, ?_⟩
    intro hone
    have htwo :
        pairingCellMultiplicity q t.1.1.1
            (q.1 t.1.1).1 = 2 :=
      t.1.2.2
    have htwo' :
        pairingCellMultiplicity q (q.1 t.1.1).1 t.1.1.1 = 2 := by
      rw [mckayWormald_pairingCellMultiplicity_comm]
      exact htwo
    have hone' :
        pairingCellMultiplicity q (q.1 t.1.1).1 t.1.1.1 = 1 := by
      simpa [inv, mckayWormaldDSwitchingReverseY4P1P2,
        mckayWormaldDSwitchingReverseLabelOfInitialChoice] using hone
    omega
  let bad :
      mckayWormaldDSwitchingReverseY4Target q → Prop :=
    fun t => mckayWormaldDSwitchingReverseY1 q (inv t)
  have hsplit :
      Fintype.card
          {t : mckayWormaldDSwitchingReverseY4Target q // ¬ bad t} =
        Fintype.card (mckayWormaldDSwitchingReverseY4Target q) -
          Fintype.card
            {t : mckayWormaldDSwitchingReverseY4Target q // bad t} :=
    Fintype.card_subtype_compl bad
  have hbad :
      Fintype.card
          {t : mckayWormaldDSwitchingReverseY4Target q // bad t} ≤
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY1 q z} := by
    let f :
        {t : mckayWormaldDSwitchingReverseY4Target q // bad t} →
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY1 q z} :=
      fun t => ⟨inv t.1, t.2⟩
    exact Fintype.card_le_of_injective f (by
      intro x y hxy
      apply Subtype.ext
      exact hinv (congrArg Subtype.val hxy))
  have hgood :
      Fintype.card
          {t : mckayWormaldDSwitchingReverseY4Target q // ¬ bad t} ≤
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P1P2 q z} := by
    let f :
        {t : mckayWormaldDSwitchingReverseY4Target q // ¬ bad t} →
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P1P2 q z} :=
      fun t => ⟨inv t.1, hinv_branch t.1 t.2⟩
    exact Fintype.card_le_of_injective f (by
      intro x y hxy
      apply Subtype.ext
      exact hinv (congrArg Subtype.val hxy))
  calc
    Fintype.card (mckayWormaldDSwitchingReverseY4Target q) -
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY1 q z} ≤
        Fintype.card (mckayWormaldDSwitchingReverseY4Target q) -
          Fintype.card
            {t : mckayWormaldDSwitchingReverseY4Target q // bad t} :=
      Nat.sub_le_sub_left hbad _
    _ = Fintype.card
          {t : mckayWormaldDSwitchingReverseY4Target q // ¬ bad t} :=
      hsplit.symm
    _ ≤ _ := hgood

/-- The `{p3,p4}` case of `Y₄` has at least `|Y₄ target| - |Y₁|` elements.  The other three cases
use the same target; only the chosen old-link endpoint changes. -/
theorem mckayWormaldDSwitching_reverseY4P2P4_card_ge_target_sub_y1
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card (mckayWormaldDSwitchingReverseY4Target q) -
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY1 q z} ≤
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P2P4 q z} := by
  let inv :
      mckayWormaldDSwitchingReverseY4Target q →
        mckayWormaldDSwitchingReverseInitialChoice n d :=
    fun t =>
      ⟨⟨t.1.1.1, ⟨⟨t.2.1.1, t.1.1.2⟩, by
          intro h
          exact t.2.1.2.1 h⟩⟩, t.2.2⟩
  have hinv : Function.Injective inv := by
    intro x y h
    have hcell : x.1.1.1 = y.1.1.1 := by
      simpa [inv] using congrArg
        (fun z : mckayWormaldDSwitchingReverseInitialChoice n d =>
          z.1.1) h
    have hb : x.2.1.1 = y.2.1.1 := by
      simpa [inv] using congrArg
        (fun z : mckayWormaldDSwitchingReverseInitialChoice n d =>
          z.1.2.1.1) h
    have heport : x.1.1.2 = y.1.1.2 := by
      simpa [inv] using congrArg
        (fun z : mckayWormaldDSwitchingReverseInitialChoice n d =>
          z.1.2.1.2) h
    have hp : x.2.2 = y.2.2 := by
      simpa [inv] using congrArg
        (fun z : mckayWormaldDSwitchingReverseInitialChoice n d => z.2) h
    cases x with
    | mk xe xs =>
      cases y with
      | mk ye ys =>
        dsimp at hcell hb heport hp ⊢
        have hxe : xe = ye := Subtype.ext (Prod.ext hcell heport)
        cases hxe
        let β :
            mckayWormaldDoubleLinkEndpoint q → Type :=
          fun e =>
            {b : Fin d // b ≠ e.1.2 ∧
              b ≠ (mckayWormaldDSwitchingSecondDoublePort e).1} ×
              mckayWormaldDSwitchingOrderedSameCellPair n d
        change (⟨xe, xs⟩ : Sigma β) = ⟨xe, ys⟩
        have hs : HEq xs ys :=
          heq_of_eq (Prod.ext (Subtype.ext hb) hp)
        exact Sigma.ext rfl hs
  have hgood :
      ∀ (t : mckayWormaldDSwitchingReverseY4Target q),
        ¬ mckayWormaldDSwitchingReverseY1 q (inv t) →
          mckayWormaldDSwitchingReverseY4P2P4 q (inv t) := by
    intro t hgood
    refine ⟨hgood, ?_⟩
    have htwo :
        pairingCellMultiplicity q t.1.1.1
            (q.1 t.1.1).1 = 2 :=
      t.1.2.2
    have hnotone :
        pairingCellMultiplicity q t.1.1.1
            (q.1 t.1.1).1 ≠ 1 := by
      omega
    simpa [inv, mckayWormaldDSwitchingReverseY4P2P4,
      mckayWormaldDSwitchingReverseLabelOfInitialChoice] using hnotone
  exact mckayWormaldDSwitching_card_ge_target_sub_bad_of_injective_inverse
    inv hinv (mckayWormaldDSwitchingReverseY1 q)
      (mckayWormaldDSwitchingReverseY4P2P4 q) hgood

theorem mckayWormaldDSwitching_reverseY4P5P6_card_ge_target_sub_y1
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card (mckayWormaldDSwitchingReverseY4Target q) -
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY1 q z} ≤
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P5P6 q z} := by
  let inv :
      mckayWormaldDSwitchingReverseY4Target q →
        mckayWormaldDSwitchingReverseInitialChoice n d :=
    fun t =>
      ⟨t.2.2, ⟨t.1.1.1, ⟨⟨t.1.1.2, t.2.1.1⟩, by
          intro h
          exact t.2.1.2.1 h.symm⟩⟩⟩
  have hinv : Function.Injective inv := by
    intro x y h
    have hfirst : x.2.2 = y.2.2 := by
      simpa [inv] using congrArg
        (fun z : mckayWormaldDSwitchingReverseInitialChoice n d => z.1) h
    have hcell : x.1.1.1 = y.1.1.1 := by
      simpa [inv] using congrArg
        (fun z : mckayWormaldDSwitchingReverseInitialChoice n d => z.2.1) h
    have hb : x.2.1.1 = y.2.1.1 := by
      simpa [inv] using congrArg
        (fun z : mckayWormaldDSwitchingReverseInitialChoice n d =>
          z.2.2.1.2) h
    have heport : x.1.1.2 = y.1.1.2 := by
      simpa [inv] using congrArg
        (fun z : mckayWormaldDSwitchingReverseInitialChoice n d =>
          z.2.2.1.1) h
    cases x with
    | mk xe xs =>
      cases y with
      | mk ye ys =>
        dsimp at hfirst hcell hb heport ⊢
        have hxe : xe = ye := Subtype.ext (Prod.ext hcell heport)
        cases hxe
        let β :
            mckayWormaldDoubleLinkEndpoint q → Type :=
          fun e =>
            {b : Fin d // b ≠ e.1.2 ∧
              b ≠ (mckayWormaldDSwitchingSecondDoublePort e).1} ×
              mckayWormaldDSwitchingOrderedSameCellPair n d
        change (⟨xe, xs⟩ : Sigma β) = ⟨xe, ys⟩
        have hs : HEq xs ys :=
          heq_of_eq (Prod.ext (Subtype.ext hb) hfirst)
        exact Sigma.ext rfl hs
  have hgood :
      ∀ (t : mckayWormaldDSwitchingReverseY4Target q),
        ¬ mckayWormaldDSwitchingReverseY1 q (inv t) →
          mckayWormaldDSwitchingReverseY4P5P6 q (inv t) := by
    intro t hgood
    refine ⟨hgood, ?_⟩
    have htwo :
        pairingCellMultiplicity q t.1.1.1
            (q.1 t.1.1).1 = 2 :=
      t.1.2.2
    have hnotone :
        pairingCellMultiplicity q t.1.1.1
            (q.1 t.1.1).1 ≠ 1 := by
      omega
    have hnotone' :
        pairingCellMultiplicity q (q.1 t.1.1).1
            t.1.1.1 ≠ 1 := by
      intro h
      apply hnotone
      rw [mckayWormald_pairingCellMultiplicity_comm]
      exact h
    simpa [inv, mckayWormaldDSwitchingReverseY4P5P6,
      mckayWormaldDSwitchingReverseLabelOfInitialChoice] using hnotone'
  exact mckayWormaldDSwitching_card_ge_target_sub_bad_of_injective_inverse
    inv hinv (mckayWormaldDSwitchingReverseY1 q)
      (mckayWormaldDSwitchingReverseY4P5P6 q) hgood

theorem mckayWormaldDSwitching_reverseY4P6P8_card_ge_target_sub_y1
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card (mckayWormaldDSwitchingReverseY4Target q) -
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY1 q z} ≤
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P6P8 q z} := by
  let inv :
      mckayWormaldDSwitchingReverseY4Target q →
        mckayWormaldDSwitchingReverseInitialChoice n d :=
    fun t =>
      ⟨t.2.2, ⟨t.1.1.1, ⟨⟨t.2.1.1, t.1.1.2⟩, by
          intro h
          exact t.2.1.2.1 h⟩⟩⟩
  have hinv : Function.Injective inv := by
    intro x y h
    have hfirst : x.2.2 = y.2.2 := by
      simpa [inv] using congrArg
        (fun z : mckayWormaldDSwitchingReverseInitialChoice n d => z.1) h
    have hcell : x.1.1.1 = y.1.1.1 := by
      simpa [inv] using congrArg
        (fun z : mckayWormaldDSwitchingReverseInitialChoice n d => z.2.1) h
    have hb : x.2.1.1 = y.2.1.1 := by
      simpa [inv] using congrArg
        (fun z : mckayWormaldDSwitchingReverseInitialChoice n d =>
          z.2.2.1.1) h
    have heport : x.1.1.2 = y.1.1.2 := by
      simpa [inv] using congrArg
        (fun z : mckayWormaldDSwitchingReverseInitialChoice n d =>
          z.2.2.1.2) h
    cases x with
    | mk xe xs =>
      cases y with
      | mk ye ys =>
        dsimp at hfirst hcell hb heport ⊢
        have hxe : xe = ye := Subtype.ext (Prod.ext hcell heport)
        cases hxe
        let β :
            mckayWormaldDoubleLinkEndpoint q → Type :=
          fun e =>
            {b : Fin d // b ≠ e.1.2 ∧
              b ≠ (mckayWormaldDSwitchingSecondDoublePort e).1} ×
              mckayWormaldDSwitchingOrderedSameCellPair n d
        change (⟨xe, xs⟩ : Sigma β) = ⟨xe, ys⟩
        have hs : HEq xs ys :=
          heq_of_eq (Prod.ext (Subtype.ext hb) hfirst)
        exact Sigma.ext rfl hs
  have hgood :
      ∀ (t : mckayWormaldDSwitchingReverseY4Target q),
        ¬ mckayWormaldDSwitchingReverseY1 q (inv t) →
          mckayWormaldDSwitchingReverseY4P6P8 q (inv t) := by
    intro t hgood
    refine ⟨hgood, ?_⟩
    have htwo :
        pairingCellMultiplicity q t.1.1.1
            (q.1 t.1.1).1 = 2 :=
      t.1.2.2
    have hnotone :
        pairingCellMultiplicity q t.1.1.1
            (q.1 t.1.1).1 ≠ 1 := by
      omega
    simpa [inv, mckayWormaldDSwitchingReverseY4P6P8,
      mckayWormaldDSwitchingReverseLabelOfInitialChoice] using hnotone
  exact mckayWormaldDSwitching_card_ge_target_sub_bad_of_injective_inverse
    inv hinv (mckayWormaldDSwitchingReverseY1 q)
      (mckayWormaldDSwitchingReverseY4P6P8 q) hgood

/-- Summing a pointwise bound `|target| - |Y₁| ≤ |case|` over the class with one fewer double
link gives the class-aggregate lower bound, using the class bound on `Y₁`. -/
theorem mckayWormaldDSwitching_reverseY4_classAggregate_ge_target_sub_y1_of_pointwise
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (hzero : i.2.2.1 = 0)
    {branch :
      mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i) →
        mckayWormaldDSwitchingReverseInitialChoice n d → Prop}
    (hbranch :
      ∀ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1)) -
            Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY1 q.1.1 z} ≤
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            branch q z}) :
    Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))) -
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          2 * (2 * i.1.1) * (d * (d - 1)) *
            (n * d * (d - 1)) +
          6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
          8 * (i.2.1.1 - 1) *
            (n * d * (d - 1))) ≤
      ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          branch q z} := by
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let A : ℕ := n * d * (d - 1)
  let C : ℕ := Fintype.card P
  let T : ℕ := 4 * (i.2.1.1 - 1) * (d - 2) * A
  let B : ℕ :=
    A * (d * (d - 1)) +
      8 * A * d ^ 2 +
      2 * (2 * i.1.1) * (d * (d - 1)) * A +
      6 * (2 * i.1.1) * d * A +
      8 * (i.2.1.1 - 1) * A
  have hsum_tsub :
      C * T -
          ∑ q : P, Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY1 q.1.1 z} ≤
        ∑ q : P,
          (T - Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY1 q.1.1 z}) := by
    simpa [C] using
      (mckayWormaldDSwitching_sum_tsub_ge_tsub_sum
        (ι := P) (fun _q => T) (fun q =>
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY1 q.1.1 z}))
  have hsum_branch :
      (∑ q : P,
          (T - Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY1 q.1.1 z})) ≤
        ∑ q : P,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            branch q z} := by
    apply Finset.sum_le_sum
    intro q hq
    exact hbranch q
  have hy1 :
      (∑ q : P,
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY1 q.1.1 z}) ≤
        C * B := by
    simpa [P, C, A, B, hloop] using
      (mckayWormaldDSwitching_reverseY1_classAggregate_le_paperScale i hloop hzero)
  calc
    C * T - C * B ≤
        C * T -
          ∑ q : P, Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY1 q.1.1 z} :=
      Nat.sub_le_sub_left hy1 _
    _ ≤ ∑ q : P,
          (T - Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY1 q.1.1 z}) := hsum_tsub
    _ ≤ ∑ q : P,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            branch q z} := hsum_branch
    _ = ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            branch q z} := by
      rfl

/-- The four cases of `Y₄` recover `Y₄` up to the six pairwise overlaps: the sum of the four counts
minus the six overlap counts is at most `|Y₄|`. -/
theorem mckayWormaldDSwitching_reverseY4_card_ge_sum_branches_sub_pairwise
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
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
            mckayWormaldDSwitchingReverseY4P6P8 q z} -
      (Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P1P2 q z ∧
              mckayWormaldDSwitchingReverseY4P2P4 q z} +
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P1P2 q z ∧
              mckayWormaldDSwitchingReverseY4P5P6 q z} +
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P1P2 q z ∧
              mckayWormaldDSwitchingReverseY4P6P8 q z} +
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P2P4 q z ∧
              mckayWormaldDSwitchingReverseY4P5P6 q z} +
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P2P4 q z ∧
              mckayWormaldDSwitchingReverseY4P6P8 q z} +
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P5P6 q z ∧
              mckayWormaldDSwitchingReverseY4P6P8 q z}) ≤
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4 q z} := by
  have hunion :
      Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P1P2 q z ∨
              mckayWormaldDSwitchingReverseY4P2P4 q z ∨
              mckayWormaldDSwitchingReverseY4P5P6 q z ∨
              mckayWormaldDSwitchingReverseY4P6P8 q z} ≤
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4 q z} := by
    let f :
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P1P2 q z ∨
            mckayWormaldDSwitchingReverseY4P2P4 q z ∨
            mckayWormaldDSwitchingReverseY4P5P6 q z ∨
            mckayWormaldDSwitchingReverseY4P6P8 q z} →
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4 q z} :=
      fun z =>
        ⟨z.1, by
          change ¬ mckayWormaldDSwitchingReverseY1 q z.1 ∧
            mckayWormaldDSwitchingReverseY4Raw q z.1
          rcases z.2 with h | h | h | h
          · exact ⟨h.1, Or.inl h.2⟩
          · exact ⟨h.1, Or.inr (Or.inl h.2)⟩
          · exact ⟨h.1, Or.inr (Or.inr (Or.inl h.2))⟩
          · exact ⟨h.1, Or.inr (Or.inr (Or.inr h.2))⟩⟩
    exact Fintype.card_le_of_injective f (by
      intro x y hxy
      apply Subtype.ext
      exact congrArg (fun z => z.1) hxy)
  calc
    _ ≤ Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P1P2 q z ∨
              mckayWormaldDSwitchingReverseY4P2P4 q z ∨
              mckayWormaldDSwitchingReverseY4P5P6 q z ∨
              mckayWormaldDSwitchingReverseY4P6P8 q z} :=
      mckayWormaldDSwitching_card_four_union_ge_sum_sub_pairwise
        (mckayWormaldDSwitchingReverseY4P1P2 q)
        (mckayWormaldDSwitchingReverseY4P2P4 q)
        (mckayWormaldDSwitchingReverseY4P5P6 q)
        (mckayWormaldDSwitchingReverseY4P6P8 q)
    _ ≤ _ := hunion

/-- The same inclusion-exclusion bound for `Y₄`, summed over the class with one fewer double
link, with all six overlap aggregates explicit. -/
theorem mckayWormaldDSwitching_reverseY4_classAggregate_ge_sum_branches_sub_pairwise
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      (Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z} +
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z} +
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} +
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z})) -
      ∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
        (Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}) ≤
      ∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4 q.1.1 z} := by
  have hpoint : ∀ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z} +
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z} +
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} +
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} -
      (Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}) ≤
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4 q.1.1 z} := by
    intro q
    exact mckayWormaldDSwitching_reverseY4_card_ge_sum_branches_sub_pairwise q.1.1
  calc
    _ ≤ ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
          ((Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}) -
          (Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
                  mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
                  mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
                  mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z ∧
                  mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z ∧
                  mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} +
            Fintype.card
              {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z ∧
                  mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z})) := by
      exact mckayWormaldDSwitching_sum_tsub_ge_tsub_sum _ _
    _ ≤ ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4 q.1.1 z} := by
      apply Finset.sum_le_sum
      intro q hq
      exact hpoint q

/-- The class aggregate of the `{p1,p2}` case of `Y₄` is at least the target aggregate minus the
`Y₁` class bound. -/
theorem mckayWormaldDSwitching_reverseY4P1P2_classAggregate_ge_target_sub_y1
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (hzero : i.2.2.1 = 0) :
    Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))) -
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          2 * (2 * i.1.1) * (d * (d - 1)) *
            (n * d * (d - 1)) +
          6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
          8 * (i.2.1.1 - 1) *
            (n * d * (d - 1))) ≤
      ∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z} := by
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let A : ℕ := n * d * (d - 1)
  let C : ℕ := Fintype.card P
  let T : ℕ := 4 * (i.2.1.1 - 1) * (d - 2) * A
  let B : ℕ :=
    A * (d * (d - 1)) +
      8 * A * d ^ 2 +
      2 * (2 * i.1.1) * (d * (d - 1)) * A +
      6 * (2 * i.1.1) * d * A +
      8 * (i.2.1.1 - 1) * A
  have hterm : ∀ q : P,
      T - Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY1 q.1.1 z} ≤
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z} := by
    intro q
    have hdoubleCount :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    have hdoubleEndpoint :
        Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
          4 * (i.2.1.1 - 1) := by
      calc
        Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
            4 * mckayWormaldDoubleLinkCount q.1.1 :=
          mckayWormaldDoubleLinkEndpoint_card q.1.1
        _ = 4 * (i.2.1.1 - 1) := by
          simpa [mckayWormaldClassIndexDoublePred] using
            congrArg (fun x : ℕ => 4 * x) hdoubleCount
    have h :=
      mckayWormaldDSwitching_reverseY4P1P2_card_ge_target_sub_y1 q.1.1
    rw [mckayWormaldDSwitchingReverseY4Target_card,
      hdoubleEndpoint,
      mckayWormaldDSwitchingOrderedSameCellPair_card] at h
    simpa [T, A] using h
  have hsum_tsub :
      C * T -
          ∑ q : P, Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY1 q.1.1 z} ≤
        ∑ q : P,
          (T - Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY1 q.1.1 z}) := by
    simpa [C] using
      (mckayWormaldDSwitching_sum_tsub_ge_tsub_sum
        (ι := P) (fun _q => T) (fun q =>
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY1 q.1.1 z}))
  have hsum_branch :
      (∑ q : P,
          (T - Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY1 q.1.1 z})) ≤
        ∑ q : P,
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z} := by
    apply Finset.sum_le_sum
    intro q hq
    exact hterm q
  have hy1 :
      (∑ q : P,
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY1 q.1.1 z}) ≤
        C * B := by
    simpa [P, C, A, B, hloop] using
      (mckayWormaldDSwitching_reverseY1_classAggregate_le_paperScale i hloop hzero)
  calc
    C * T - C * B ≤
        C * T -
          ∑ q : P, Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY1 q.1.1 z} :=
      Nat.sub_le_sub_left hy1 _
    _ ≤ ∑ q : P,
          (T - Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY1 q.1.1 z}) := hsum_tsub
    _ ≤ ∑ q : P,
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z} := hsum_branch
    _ = ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z} := by
      rfl
  

end
/-- The class aggregate of the `{p3,p4}` case of `Y₄` is at least the target aggregate minus the
`Y₁` class bound; the `{p5,p6}` and `{p7,p8}` cases follow. -/
theorem mckayWormaldDSwitching_reverseY4P2P4_classAggregate_ge_target_sub_y1
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (hzero : i.2.2.1 = 0) :
    Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))) -
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          2 * (2 * i.1.1) * (d * (d - 1)) *
            (n * d * (d - 1)) +
          6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
          8 * (i.2.1.1 - 1) *
            (n * d * (d - 1))) ≤
      ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z} := by
  apply mckayWormaldDSwitching_reverseY4_classAggregate_ge_target_sub_y1_of_pointwise
    i hloop hzero
  intro q
  have hdoubleCount :=
    mckayWormaldConfigurationClass_doubleLinkCount_eq
      (mckayWormaldClassIndexDoublePred i) q
  have hdoubleEndpoint :
      Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
        4 * (i.2.1.1 - 1) := by
    calc
      Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
          4 * mckayWormaldDoubleLinkCount q.1.1 :=
        mckayWormaldDoubleLinkEndpoint_card q.1.1
      _ = 4 * (i.2.1.1 - 1) := by
        simpa [mckayWormaldClassIndexDoublePred] using
          congrArg (fun x : ℕ => 4 * x) hdoubleCount
  have h :=
    mckayWormaldDSwitching_reverseY4P2P4_card_ge_target_sub_y1 q.1.1
  rw [mckayWormaldDSwitchingReverseY4Target_card,
    hdoubleEndpoint,
    mckayWormaldDSwitchingOrderedSameCellPair_card] at h
  exact h

theorem mckayWormaldDSwitching_reverseY4P5P6_classAggregate_ge_target_sub_y1
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (hzero : i.2.2.1 = 0) :
    Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))) -
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          2 * (2 * i.1.1) * (d * (d - 1)) *
            (n * d * (d - 1)) +
          6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
          8 * (i.2.1.1 - 1) *
            (n * d * (d - 1))) ≤
      ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} := by
  apply mckayWormaldDSwitching_reverseY4_classAggregate_ge_target_sub_y1_of_pointwise
    i hloop hzero
  intro q
  have hdoubleCount :=
    mckayWormaldConfigurationClass_doubleLinkCount_eq
      (mckayWormaldClassIndexDoublePred i) q
  have hdoubleEndpoint :
      Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
        4 * (i.2.1.1 - 1) := by
    calc
      Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
          4 * mckayWormaldDoubleLinkCount q.1.1 :=
        mckayWormaldDoubleLinkEndpoint_card q.1.1
      _ = 4 * (i.2.1.1 - 1) := by
        simpa [mckayWormaldClassIndexDoublePred] using
          congrArg (fun x : ℕ => 4 * x) hdoubleCount
  have h :=
    mckayWormaldDSwitching_reverseY4P5P6_card_ge_target_sub_y1 q.1.1
  rw [mckayWormaldDSwitchingReverseY4Target_card,
    hdoubleEndpoint,
    mckayWormaldDSwitchingOrderedSameCellPair_card] at h
  exact h

theorem mckayWormaldDSwitching_reverseY4P6P8_classAggregate_ge_target_sub_y1
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (hzero : i.2.2.1 = 0) :
    Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))) -
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          2 * (2 * i.1.1) * (d * (d - 1)) *
            (n * d * (d - 1)) +
          6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
          8 * (i.2.1.1 - 1) *
            (n * d * (d - 1))) ≤
      ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} := by
  apply mckayWormaldDSwitching_reverseY4_classAggregate_ge_target_sub_y1_of_pointwise
    i hloop hzero
  intro q
  have hdoubleCount :=
    mckayWormaldConfigurationClass_doubleLinkCount_eq
      (mckayWormaldClassIndexDoublePred i) q
  have hdoubleEndpoint :
      Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
        4 * (i.2.1.1 - 1) := by
    calc
      Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
          4 * mckayWormaldDoubleLinkCount q.1.1 :=
        mckayWormaldDoubleLinkEndpoint_card q.1.1
      _ = 4 * (i.2.1.1 - 1) := by
        simpa [mckayWormaldClassIndexDoublePred] using
          congrArg (fun x : ℕ => 4 * x) hdoubleCount
  have h :=
    mckayWormaldDSwitching_reverseY4P6P8_card_ge_target_sub_y1 q.1.1
  rw [mckayWormaldDSwitchingReverseY4Target_card,
    hdoubleEndpoint,
    mckayWormaldDSwitchingOrderedSameCellPair_card] at h
  exact h

/-- The overlap of the adjacent `{p1,p2}` and `{p3,p4}` cases of `Y₄` is controlled by the
adjacent double links at the first selected cell.  Keeping the two multiplicity fibers in the
target preserves the factor `2 · 2`, and the remaining same-cell pair is free. -/
theorem mckayWormaldDSwitching_reverseY4P1P2_intersection_card_le_adjacent
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P1P2 q z ∧
            mckayWormaldDSwitchingReverseY4P2P4 q z} ≤
      4 * Fintype.card (mckayWormaldAdjacentDoubleLinkWitness q) *
        Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
  let T :=
    Σ u : mckayWormaldAdjacentDoubleLinkWitness q,
      pairingCellFiber q u.1 u.2.1.1 ×
        pairingCellFiber q u.1 u.2.2.1.1 ×
          mckayWormaldDSwitchingOrderedSameCellPair n d
  have hcard1 : ∀ (u : mckayWormaldAdjacentDoubleLinkWitness q),
      Fintype.card (pairingCellFiber q u.1 u.2.1.1) = 2 := by
    intro u
    change pairingCellMultiplicity q u.1 u.2.1.1 = 2
    rw [mckayWormald_pairingCellMultiplicity_comm q]
    exact u.2.1.2.2
  have hcard2 : ∀ (u : mckayWormaldAdjacentDoubleLinkWitness q),
      Fintype.card (pairingCellFiber q u.1 u.2.2.1.1) = 2 := by
    intro u
    change pairingCellMultiplicity q u.1 u.2.2.1.1 = 2
    rw [mckayWormald_pairingCellMultiplicity_comm q]
    exact u.2.2.1.2.2
  have hT :
      Fintype.card T =
        4 * Fintype.card (mckayWormaldAdjacentDoubleLinkWitness q) *
          Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
    dsimp [T]
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_prod, hcard1, hcard2]
    simp
    ring
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY4P1P2 q z ∧
          mckayWormaldDSwitchingReverseY4P2P4 q z} → T :=
    fun z =>
      let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1
      let hY1 : ¬ mckayWormaldDSwitchingReverseY1 q z.1 := z.2.1.1
      let hcell : ¬ mckayWormaldDSwitchingReverseCellBadChoice q z.1 := by
        intro h
        exact hY1 (Or.inr h)
      let hcells :=
        mckayWormaldDSwitching_reverseInitialChoice_not_cellBadChoice q z.1 hcell
      let hneVW : x.p2.1 ≠ x.p1.1 := by
        simpa [x, mckayWormaldDSwitchingCellMap] using
          (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
            (i := (1 : Fin 6)) (j := (0 : Fin 6)) (by decide))
      let hneVY : x.p2.1 ≠ x.p4.1 := by
        simpa [x, mckayWormaldDSwitchingCellMap] using
          (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
            (i := (1 : Fin 6)) (j := (2 : Fin 6)) (by decide))
      let hneWY : x.p1.1 ≠ x.p4.1 := by
        simpa [x, mckayWormaldDSwitchingCellMap] using
          (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
            (i := (0 : Fin 6)) (j := (2 : Fin 6)) (by decide))
      let hnotoneW' :
          pairingCellMultiplicity q x.p1.1 x.p2.1 ≠ 1 := by
        simpa [x, mckayWormaldDSwitchingReverseY4P1P2,
          mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.1.2
      let hnotoneW :
          pairingCellMultiplicity q x.p2.1 x.p1.1 ≠ 1 := by
        intro h
        exact hnotoneW' (by
          rw [mckayWormald_pairingCellMultiplicity_comm q]
          exact h)
      let hnotoneY :
          pairingCellMultiplicity q x.p2.1 x.p4.1 ≠ 1 := by
        simpa [x, mckayWormaldDSwitchingReverseY4P2P4,
          mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.2.2
      let htwoW :
          pairingCellMultiplicity q x.p2.1 x.p1.1 = 2 := by
        exact
          mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
            ht htr x.p2 hneVW hnotoneW
      let htwoY :
          pairingCellMultiplicity q x.p2.1 x.p4.1 = 2 := by
        exact
          mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
            ht htr x.p3 hneVY hnotoneY
      let u : mckayWormaldAdjacentDoubleLinkWitness q :=
        ⟨x.p2.1,
          ⟨⟨x.p1.1, ⟨hneVW, by
              rw [mckayWormald_pairingCellMultiplicity_comm q]
              exact htwoW⟩⟩,
            ⟨⟨x.p4.1, ⟨hneVY, by
                rw [mckayWormald_pairingCellMultiplicity_comm q]
                exact htwoY⟩⟩, by
              intro h
              exact hneWY (congrArg Subtype.val h).symm⟩⟩⟩
      let a : pairingCellFiber q u.1 u.2.1.1 :=
        ⟨x.p2.2, by rfl⟩
      let b : pairingCellFiber q u.1 u.2.2.1.1 :=
        ⟨x.p3.2, by rfl⟩
      ⟨u, ⟨a, ⟨b, z.1.2⟩⟩⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have hcell :
        x.1.1.1 = y.1.1.1 := by
      have h := congrArg (fun r : T => r.1.1) hxy
      exact h
    have hport1 :
        x.1.1.2.1.1 = y.1.1.2.1.1 := by
      have h := congrArg (fun r : T => r.2.1.1) hxy
      exact h
    have hport2 :
        x.1.1.2.1.2 = y.1.1.2.1.2 := by
      have h := congrArg (fun r : T => r.2.2.1.1) hxy
      exact h
    have hsecond : x.1.2 = y.1.2 := by
      have h := congrArg (fun r : T => r.2.2.2) hxy
      exact h
    apply Subtype.ext
    apply Prod.ext
    · apply Prod.ext
      · exact hcell
      · apply Subtype.ext
        exact Prod.ext hport1 hport2
    · exact hsecond
  rw [← hT]
  exact Fintype.card_le_of_injective f hf

/-- The overlap of the adjacent `{p5,p6}` and `{p7,p8}` cases of `Y₄`, controlled by the second
selected cell; the first ordered same-cell pair is free. -/
theorem mckayWormaldDSwitching_reverseY4P5P6_intersection_card_le_adjacent
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P5P6 q z ∧
            mckayWormaldDSwitchingReverseY4P6P8 q z} ≤
      4 * Fintype.card (mckayWormaldAdjacentDoubleLinkWitness q) *
        Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
  let T :=
    Σ u : mckayWormaldAdjacentDoubleLinkWitness q,
      pairingCellFiber q u.1 u.2.1.1 ×
        pairingCellFiber q u.1 u.2.2.1.1 ×
          mckayWormaldDSwitchingOrderedSameCellPair n d
  have hcard1 : ∀ (u : mckayWormaldAdjacentDoubleLinkWitness q),
      Fintype.card (pairingCellFiber q u.1 u.2.1.1) = 2 := by
    intro u
    change pairingCellMultiplicity q u.1 u.2.1.1 = 2
    rw [mckayWormald_pairingCellMultiplicity_comm q]
    exact u.2.1.2.2
  have hcard2 : ∀ (u : mckayWormaldAdjacentDoubleLinkWitness q),
      Fintype.card (pairingCellFiber q u.1 u.2.2.1.1) = 2 := by
    intro u
    change pairingCellMultiplicity q u.1 u.2.2.1.1 = 2
    rw [mckayWormald_pairingCellMultiplicity_comm q]
    exact u.2.2.1.2.2
  have hT :
      Fintype.card T =
        4 * Fintype.card (mckayWormaldAdjacentDoubleLinkWitness q) *
          Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := by
    dsimp [T]
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_prod, hcard1, hcard2]
    simp
    ring
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY4P5P6 q z ∧
          mckayWormaldDSwitchingReverseY4P6P8 q z} → T :=
    fun z =>
      let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1
      let hY1 : ¬ mckayWormaldDSwitchingReverseY1 q z.1 := z.2.1.1
      let hcell : ¬ mckayWormaldDSwitchingReverseCellBadChoice q z.1 := by
        intro h
        exact hY1 (Or.inr h)
      let hcells :=
        mckayWormaldDSwitching_reverseInitialChoice_not_cellBadChoice q z.1 hcell
      let hneVW : x.p6.1 ≠ x.p5.1 := by
        simpa [x, mckayWormaldDSwitchingCellMap] using
          (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
            (i := (4 : Fin 6)) (j := (3 : Fin 6)) (by decide))
      let hneVY : x.p6.1 ≠ x.p8.1 := by
        simpa [x, mckayWormaldDSwitchingCellMap] using
          (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
            (i := (4 : Fin 6)) (j := (5 : Fin 6)) (by decide))
      let hneWY : x.p5.1 ≠ x.p8.1 := by
        simpa [x, mckayWormaldDSwitchingCellMap] using
          (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
            (i := (3 : Fin 6)) (j := (5 : Fin 6)) (by decide))
      let hnotoneW' :
          pairingCellMultiplicity q x.p5.1 x.p6.1 ≠ 1 := by
        simpa [x, mckayWormaldDSwitchingReverseY4P5P6,
          mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.1.2
      let hnotoneW :
          pairingCellMultiplicity q x.p6.1 x.p5.1 ≠ 1 := by
        intro h
        exact hnotoneW' (by
          rw [mckayWormald_pairingCellMultiplicity_comm q]
          exact h)
      let hnotoneY :
          pairingCellMultiplicity q x.p6.1 x.p8.1 ≠ 1 := by
        simpa [x, mckayWormaldDSwitchingReverseY4P6P8,
          mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.2.2
      let htwoW :
          pairingCellMultiplicity q x.p6.1 x.p5.1 = 2 := by
        exact
          mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
            ht htr x.p6 hneVW hnotoneW
      let htwoY :
          pairingCellMultiplicity q x.p6.1 x.p8.1 = 2 := by
        exact
          mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
            ht htr x.p7 hneVY hnotoneY
      let u : mckayWormaldAdjacentDoubleLinkWitness q :=
        ⟨x.p6.1,
          ⟨⟨x.p5.1, ⟨hneVW, by
              rw [mckayWormald_pairingCellMultiplicity_comm q]
              exact htwoW⟩⟩,
            ⟨⟨x.p8.1, ⟨hneVY, by
                rw [mckayWormald_pairingCellMultiplicity_comm q]
                exact htwoY⟩⟩, by
              intro h
              exact hneWY (congrArg Subtype.val h).symm⟩⟩⟩
      let a : pairingCellFiber q u.1 u.2.1.1 :=
        ⟨x.p6.2, by rfl⟩
      let b : pairingCellFiber q u.1 u.2.2.1.1 :=
        ⟨x.p7.2, by rfl⟩
      ⟨u, ⟨a, ⟨b, z.1.1⟩⟩⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have hcell :
        x.1.2.1 = y.1.2.1 := by
      have h := congrArg (fun r : T => r.1.1) hxy
      exact h
    have hport1 : x.1.2.2.1.1 = y.1.2.2.1.1 := by
      have h := congrArg (fun r : T => r.2.1.1) hxy
      exact h
    have hport2 : x.1.2.2.1.2 = y.1.2.2.1.2 := by
      have h := congrArg (fun r : T => r.2.2.1.1) hxy
      exact h
    have hfirst : x.1.1 = y.1.1 := by
      have h := congrArg (fun r : T => r.2.2.2) hxy
      exact h
    apply Subtype.ext
    apply Prod.ext
    · exact hfirst
    · apply Prod.ext
      · exact hcell
      · apply Subtype.ext
        exact Prod.ext hport1 hport2
  rw [← hT]
  exact Fintype.card_le_of_injective f hf

/-- The overlap of the non-adjacent `{p1,p2}` and `{p5,p6}` cases of `Y₄` is bounded by a product
of endpoint fibers, keeping one double-link endpoint and the remaining port on each selected
cell. -/
theorem mckayWormaldDSwitching_reverseY4P1P2_P5P6_intersection_card_le_product
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P1P2 q z ∧
            mckayWormaldDSwitchingReverseY4P5P6 q z} ≤
      (Fintype.card (mckayWormaldDoubleLinkEndpoint q) * (d - 2)) ^ 2 := by
  let B : mckayWormaldDoubleLinkEndpoint q → Type := fun e =>
    {b : Fin d // b ≠ e.1.2 ∧
      b ≠ (mckayWormaldDSwitchingSecondDoublePort e).1}
  let T₀ := Σ e : mckayWormaldDoubleLinkEndpoint q, B e
  let T := T₀ × T₀
  have hport : ∀ (e : mckayWormaldDoubleLinkEndpoint q),
      Fintype.card (B e) = d - 2 := by
    intro e
    dsimp [B]
    have hports : e.1.2 ≠ (mckayWormaldDSwitchingSecondDoublePort e).1 := by
      intro h
      apply mckayWormaldDSwitchingSecondDoublePort_ne e
      apply Subtype.ext
      exact h.symm
    have h := Fintype.card_subtype_compl (α := Fin d)
      (fun b : Fin d => b = e.1.2 ∨
        b = (mckayWormaldDSwitchingSecondDoublePort e).1)
    rw [Fintype.card_subtype_eq_or_eq_of_ne hports] at h
    simpa only [Fintype.card_fin, not_or] using h
  have hT₀ :
      Fintype.card T₀ =
        Fintype.card (mckayWormaldDoubleLinkEndpoint q) * (d - 2) := by
    dsimp [T₀]
    rw [Fintype.card_sigma]
    simp_rw [hport]
    simp
  have hT :
      Fintype.card T =
        (Fintype.card (mckayWormaldDoubleLinkEndpoint q) * (d - 2)) ^ 2 := by
    dsimp [T]
    rw [Fintype.card_prod, hT₀]
    simp [pow_two]
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY4P1P2 q z ∧
          mckayWormaldDSwitchingReverseY4P5P6 q z} → T :=
    fun z =>
      let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1
      let hY1 : ¬ mckayWormaldDSwitchingReverseY1 q z.1 := z.2.1.1
      let hcell : ¬ mckayWormaldDSwitchingReverseCellBadChoice q z.1 := by
        intro h
        exact hY1 (Or.inr h)
      let hcells :=
        mckayWormaldDSwitching_reverseInitialChoice_not_cellBadChoice q z.1 hcell
      let hne14 : x.p1.1 ≠ x.p4.1 := by
        simpa [x, mckayWormaldDSwitchingCellMap] using
          (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
            (i := (0 : Fin 6)) (j := (2 : Fin 6)) (by decide))
      let hne58 : x.p5.1 ≠ x.p8.1 := by
        simpa [x, mckayWormaldDSwitchingCellMap] using
          (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
            (i := (3 : Fin 6)) (j := (5 : Fin 6)) (by decide))
      let e1 : mckayWormaldDoubleLinkEndpoint q := by
        have hne : x.p2.1 ≠ x.p1.1 := by
          simpa [x, mckayWormaldDSwitchingCellMap] using
            (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
              (i := (1 : Fin 6)) (j := (0 : Fin 6)) (by decide))
        have hnotone' :
            pairingCellMultiplicity q x.p1.1 x.p2.1 ≠ 1 := by
          simpa [x, mckayWormaldDSwitchingReverseY4P1P2,
            mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.1.2
        have hnotone :
            pairingCellMultiplicity q x.p2.1 x.p1.1 ≠ 1 := by
          intro h
          exact hnotone' (by
            rw [mckayWormald_pairingCellMultiplicity_comm q]
            exact h)
        have htwo :=
          mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
            ht htr x.p2 hne hnotone
        exact ⟨x.p2, ⟨hne, htwo⟩⟩
      let e2 : mckayWormaldDoubleLinkEndpoint q := by
        have hne : x.p6.1 ≠ x.p5.1 := by
          simpa [x, mckayWormaldDSwitchingCellMap] using
            (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
              (i := (4 : Fin 6)) (j := (3 : Fin 6)) (by decide))
        have hnotone' :
            pairingCellMultiplicity q x.p5.1 x.p6.1 ≠ 1 := by
          simpa [x, mckayWormaldDSwitchingReverseY4P5P6,
            mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.2.2
        have hnotone :
            pairingCellMultiplicity q x.p6.1 x.p5.1 ≠ 1 := by
          intro h
          exact hnotone' (by
            rw [mckayWormald_pairingCellMultiplicity_comm q]
            exact h)
        have htwo :=
          mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
            ht htr x.p6 hne hnotone
        exact ⟨x.p6, ⟨hne, htwo⟩⟩
      let hep1 : e1.1 = x.p2 := by
        rfl
      let hep2 : e2.1 = x.p6 := by
        rfl
      let hsecond1 : x.p3.2 ≠
          (mckayWormaldDSwitchingSecondDoublePort e1).1 := by
        intro h
        apply hne14
        symm
        have hpoint :
            x.p3 = (e1.1.1, (mckayWormaldDSwitchingSecondDoublePort e1).1) := by
          apply Prod.ext
          · simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
              congrArg Prod.fst hep1.symm
          · simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using h
        calc
          x.p4.1 = (q.1 x.p3).1 := by rfl
          _ = (q.1 (e1.1.1,
              (mckayWormaldDSwitchingSecondDoublePort e1).1)).1 := by
            rw [hpoint]
          _ = (q.1 e1.1).1 :=
            (mckayWormaldDSwitchingSecondDoublePort e1).2
          _ = x.p1.1 := by
            simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
              congrArg (fun u : Fin n × Fin d => (q.1 u).1) hep1
      let hsecond2 : x.p7.2 ≠
          (mckayWormaldDSwitchingSecondDoublePort e2).1 := by
        intro h
        apply hne58
        have hpoint :
            x.p7 = (e2.1.1, (mckayWormaldDSwitchingSecondDoublePort e2).1) := by
          apply Prod.ext
          · simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
              congrArg Prod.fst hep2.symm
          · simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using h
        calc
          x.p5.1 = (q.1 x.p6).1 := by rfl
          _ = (q.1 e2.1).1 := by
            simpa using congrArg (fun u : Fin n × Fin d => (q.1 u).1) hep2.symm
          _ = (q.1 (e2.1.1,
              (mckayWormaldDSwitchingSecondDoublePort e2).1)).1 := by
            rw [(mckayWormaldDSwitchingSecondDoublePort e2).2]
          _ = (q.1 x.p7).1 := by rw [hpoint]
          _ = x.p8.1 := by rfl
      let b1 : B e1 :=
        ⟨x.p3.2, ⟨by
            simpa [e1, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
              z.1.1.2.2.symm, hsecond1⟩⟩
      let b2 : B e2 :=
        ⟨x.p7.2, ⟨by
            simpa [e2, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
              z.1.2.2.2.symm, hsecond2⟩⟩
      ⟨⟨e1, b1⟩, ⟨e2, b2⟩⟩
  have hf : Function.Injective f := by
    intro x y hxy
    dsimp [f] at hxy
    have hpoint1 :
        (x.1.1.1, x.1.1.2.1.1) =
          (y.1.1.1, y.1.1.2.1.1) := by
      have h := congrArg (fun r : T => r.1.1.1) hxy
      exact h
    have hport1 : x.1.1.2.1.2 = y.1.1.2.1.2 := by
      have h := congrArg (fun r : T => r.1.2.1) hxy
      exact h
    have hcell1 : x.1.1.1 = y.1.1.1 :=
      congrArg (fun u : Fin n × Fin d => u.1) hpoint1
    have hselected1 : x.1.1.2.1.1 = y.1.1.2.1.1 :=
      congrArg (fun u : Fin n × Fin d => u.2) hpoint1
    have hpair1 : x.1.1.2 = y.1.1.2 := by
      apply Subtype.ext
      exact Prod.ext hselected1 hport1
    have hfirst : x.1.1 = y.1.1 := by
      exact Prod.ext hcell1 hpair1
    have hpoint2 :
        (x.1.2.1, x.1.2.2.1.1) =
          (y.1.2.1, y.1.2.2.1.1) := by
      have h := congrArg (fun r : T => r.2.1.1) hxy
      exact h
    have hport2 : x.1.2.2.1.2 = y.1.2.2.1.2 := by
      have h := congrArg (fun r : T => r.2.2.1) hxy
      exact h
    have hcell2 : x.1.2.1 = y.1.2.1 :=
      congrArg (fun u : Fin n × Fin d => u.1) hpoint2
    have hselected2 : x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg (fun u : Fin n × Fin d => u.2) hpoint2
    have hpair2 : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hselected2 hport2
    have hsecond : x.1.2 = y.1.2 := by
      exact Prod.ext hcell2 hpair2
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  rw [← hT]
  exact Fintype.card_le_of_injective f hf

theorem mckayWormaldDSwitching_reverseY4P1P2_P5P6_intersection_classAggregate_le_product
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z}) ≤
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (4 * (i.2.1.1 - 1) * (d - 2)) ^ 2 := by
  have hterm : ∀ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} ≤
        (4 * (i.2.1.1 - 1) * (d - 2)) ^ 2 := by
    intro q
    have htrPred :=
      mckayWormaldConfigurationClass_tripleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    have htr : mckayWormaldTripleLinkCount q.1.1 = 0 := by
      simpa [mckayWormaldClassIndexDoublePred, hzero] using htrPred
    have hdoubleCount :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    have hdoubleEndpoint :
        Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
          4 * (i.2.1.1 - 1) := by
      calc
        Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
            4 * mckayWormaldDoubleLinkCount q.1.1 :=
          mckayWormaldDoubleLinkEndpoint_card q.1.1
        _ = 4 * (i.2.1.1 - 1) := by
          simpa [mckayWormaldClassIndexDoublePred] using
            congrArg (fun x : ℕ => 4 * x) hdoubleCount
    have h := mckayWormaldDSwitching_reverseY4P1P2_P5P6_intersection_card_le_product
      q.1.1 q.1.2 htr
    rw [hdoubleEndpoint] at h
    exact h
  calc
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z}) ≤
        ∑ _q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
          (4 * (i.2.1.1 - 1) * (d - 2)) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      exact hterm q
    _ = Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) *
        (4 * (i.2.1.1 - 1) * (d - 2)) ^ 2 := by
      simp

/-- The overlap of the non-adjacent `{p1,p2}` and `{p7,p8}` cases of `Y₄`, using the second port of
the second same-cell pair as the double-link endpoint. -/
theorem mckayWormaldDSwitching_reverseY4P1P2_P6P8_intersection_card_le_product
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P1P2 q z ∧
            mckayWormaldDSwitchingReverseY4P6P8 q z} ≤
      (Fintype.card (mckayWormaldDoubleLinkEndpoint q) * (d - 2)) ^ 2 := by
  let B : mckayWormaldDoubleLinkEndpoint q → Type := fun e =>
    {b : Fin d // b ≠ e.1.2 ∧
      b ≠ (mckayWormaldDSwitchingSecondDoublePort e).1}
  let T₀ := Σ e : mckayWormaldDoubleLinkEndpoint q, B e
  let T := T₀ × T₀
  have hport : ∀ (e : mckayWormaldDoubleLinkEndpoint q),
      Fintype.card (B e) = d - 2 := by
    intro e
    dsimp [B]
    have hports : e.1.2 ≠ (mckayWormaldDSwitchingSecondDoublePort e).1 := by
      intro h
      apply mckayWormaldDSwitchingSecondDoublePort_ne e
      apply Subtype.ext
      exact h.symm
    have h := Fintype.card_subtype_compl (α := Fin d)
      (fun b : Fin d => b = e.1.2 ∨
        b = (mckayWormaldDSwitchingSecondDoublePort e).1)
    rw [Fintype.card_subtype_eq_or_eq_of_ne hports] at h
    simpa only [Fintype.card_fin, not_or] using h
  have hT₀ :
      Fintype.card T₀ =
        Fintype.card (mckayWormaldDoubleLinkEndpoint q) * (d - 2) := by
    dsimp [T₀]
    rw [Fintype.card_sigma]
    simp_rw [hport]
    simp
  have hT :
      Fintype.card T =
        (Fintype.card (mckayWormaldDoubleLinkEndpoint q) * (d - 2)) ^ 2 := by
    dsimp [T]
    rw [Fintype.card_prod, hT₀]
    simp [pow_two]
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY4P1P2 q z ∧
          mckayWormaldDSwitchingReverseY4P6P8 q z} → T :=
    fun z =>
      let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1
      let hY1 : ¬ mckayWormaldDSwitchingReverseY1 q z.1 := z.2.1.1
      let hcell : ¬ mckayWormaldDSwitchingReverseCellBadChoice q z.1 := by
        intro h
        exact hY1 (Or.inr h)
      let hcells :=
        mckayWormaldDSwitching_reverseInitialChoice_not_cellBadChoice q z.1 hcell
      let hne14 : x.p1.1 ≠ x.p4.1 := by
        simpa [x, mckayWormaldDSwitchingCellMap] using
          (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
            (i := (0 : Fin 6)) (j := (2 : Fin 6)) (by decide))
      let hne58 : x.p5.1 ≠ x.p8.1 := by
        simpa [x, mckayWormaldDSwitchingCellMap] using
          (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
            (i := (3 : Fin 6)) (j := (5 : Fin 6)) (by decide))
      let e1 : mckayWormaldDoubleLinkEndpoint q := by
        have hne : x.p2.1 ≠ x.p1.1 := by
          simpa [x, mckayWormaldDSwitchingCellMap] using
            (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
              (i := (1 : Fin 6)) (j := (0 : Fin 6)) (by decide))
        have hnotone' :
            pairingCellMultiplicity q x.p1.1 x.p2.1 ≠ 1 := by
          simpa [x, mckayWormaldDSwitchingReverseY4P1P2,
            mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.1.2
        have hnotone :
            pairingCellMultiplicity q x.p2.1 x.p1.1 ≠ 1 := by
          intro h
          exact hnotone' (by
            rw [mckayWormald_pairingCellMultiplicity_comm q]
            exact h)
        have htwo :=
          mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
            ht htr x.p2 hne hnotone
        exact ⟨x.p2, ⟨hne, htwo⟩⟩
      let e2 : mckayWormaldDoubleLinkEndpoint q := by
        have hdist :=
          mckayWormaldDSwitching_reverseY1_not_relevant q z.1 hY1
        have hne : x.p7.1 ≠ x.p8.1 := by
          simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
            hdist.2.2.2
        have hnotone :
            pairingCellMultiplicity q x.p7.1 x.p8.1 ≠ 1 := by
          simpa [mckayWormaldDSwitchingReverseY4P6P8, x,
            mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.2.2
        have htwo :=
          mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
            ht htr x.p7 hne hnotone
        exact ⟨x.p7, ⟨hne, htwo⟩⟩
      let hep1 : e1.1 = x.p2 := by
        rfl
      let hep2 : e2.1 = x.p7 := by
        rfl
      let hsecond1 : x.p3.2 ≠
          (mckayWormaldDSwitchingSecondDoublePort e1).1 := by
        intro h
        apply hne14
        symm
        have hpoint :
            x.p3 = (e1.1.1, (mckayWormaldDSwitchingSecondDoublePort e1).1) := by
          apply Prod.ext
          · simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
              congrArg Prod.fst hep1.symm
          · simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using h
        calc
          x.p4.1 = (q.1 x.p3).1 := by rfl
          _ = (q.1 (e1.1.1,
              (mckayWormaldDSwitchingSecondDoublePort e1).1)).1 := by
            rw [hpoint]
          _ = (q.1 e1.1).1 :=
            (mckayWormaldDSwitchingSecondDoublePort e1).2
          _ = x.p1.1 := by
            simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
              congrArg (fun u : Fin n × Fin d => (q.1 u).1) hep1
      let hsecond2 : x.p6.2 ≠
          (mckayWormaldDSwitchingSecondDoublePort e2).1 := by
        intro h
        apply hne58
        have hpoint :
            x.p6 = (e2.1.1, (mckayWormaldDSwitchingSecondDoublePort e2).1) := by
          apply Prod.ext
          · calc
              x.p6.1 = x.p7.1 := by rfl
              _ = e2.1.1 := by
                simpa using congrArg Prod.fst hep2.symm
          · simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using h
        calc
          x.p5.1 = (q.1 x.p6).1 := by rfl
          _ = (q.1 (e2.1.1,
              (mckayWormaldDSwitchingSecondDoublePort e2).1)).1 := by
            rw [hpoint]
          _ = (q.1 e2.1).1 :=
            (mckayWormaldDSwitchingSecondDoublePort e2).2
          _ = x.p8.1 := by
            simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
              congrArg (fun u : Fin n × Fin d => (q.1 u).1) hep2
      let b1 : B e1 :=
        ⟨x.p3.2, ⟨by
            simpa [e1, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
              z.1.1.2.2.symm, hsecond1⟩⟩
      let b2 : B e2 :=
        ⟨x.p6.2, ⟨by
            simpa [e2, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
              z.1.2.2.2, hsecond2⟩⟩
      ⟨⟨e1, b1⟩, ⟨e2, b2⟩⟩
  have hf : Function.Injective f := by
    intro x y hxy
    dsimp [f] at hxy
    have hpoint1 :
        (x.1.1.1, x.1.1.2.1.1) =
          (y.1.1.1, y.1.1.2.1.1) := by
      have h := congrArg (fun r : T => r.1.1.1) hxy
      exact h
    have hport1 : x.1.1.2.1.2 = y.1.1.2.1.2 := by
      have h := congrArg (fun r : T => r.1.2.1) hxy
      exact h
    have hcell1 : x.1.1.1 = y.1.1.1 :=
      congrArg (fun u : Fin n × Fin d => u.1) hpoint1
    have hselected1 : x.1.1.2.1.1 = y.1.1.2.1.1 :=
      congrArg (fun u : Fin n × Fin d => u.2) hpoint1
    have hpair1 : x.1.1.2 = y.1.1.2 := by
      apply Subtype.ext
      exact Prod.ext hselected1 hport1
    have hfirst : x.1.1 = y.1.1 := by
      exact Prod.ext hcell1 hpair1
    have hpoint2 :
        (x.1.2.1, x.1.2.2.1.2) =
          (y.1.2.1, y.1.2.2.1.2) := by
      have h := congrArg (fun r : T => r.2.1.1) hxy
      exact h
    have hport2 : x.1.2.2.1.1 = y.1.2.2.1.1 := by
      have h := congrArg (fun r : T => r.2.2.1) hxy
      exact h
    have hcell2 : x.1.2.1 = y.1.2.1 :=
      congrArg (fun u : Fin n × Fin d => u.1) hpoint2
    have hselected2 : x.1.2.2.1.2 = y.1.2.2.1.2 :=
      congrArg (fun u : Fin n × Fin d => u.2) hpoint2
    have hpair2 : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hport2 hselected2
    have hsecond : x.1.2 = y.1.2 := by
      exact Prod.ext hcell2 hpair2
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  rw [← hT]
  exact Fintype.card_le_of_injective f hf

theorem mckayWormaldDSwitching_reverseY4P2P4_P5P6_intersection_card_le_product
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P2P4 q z ∧
            mckayWormaldDSwitchingReverseY4P5P6 q z} ≤
      (Fintype.card (mckayWormaldDoubleLinkEndpoint q) * (d - 2)) ^ 2 := by
  let B : mckayWormaldDoubleLinkEndpoint q → Type := fun e =>
    {b : Fin d // b ≠ e.1.2 ∧
      b ≠ (mckayWormaldDSwitchingSecondDoublePort e).1}
  let T₀ := Σ e : mckayWormaldDoubleLinkEndpoint q, B e
  let T := T₀ × T₀
  have hport : ∀ (e : mckayWormaldDoubleLinkEndpoint q),
      Fintype.card (B e) = d - 2 := by
    intro e
    dsimp [B]
    have hports : e.1.2 ≠ (mckayWormaldDSwitchingSecondDoublePort e).1 := by
      intro h
      apply mckayWormaldDSwitchingSecondDoublePort_ne e
      apply Subtype.ext
      exact h.symm
    have h := Fintype.card_subtype_compl (α := Fin d)
      (fun b : Fin d => b = e.1.2 ∨
        b = (mckayWormaldDSwitchingSecondDoublePort e).1)
    rw [Fintype.card_subtype_eq_or_eq_of_ne hports] at h
    simpa only [Fintype.card_fin, not_or] using h
  have hT₀ :
      Fintype.card T₀ =
        Fintype.card (mckayWormaldDoubleLinkEndpoint q) * (d - 2) := by
    dsimp [T₀]
    rw [Fintype.card_sigma]
    simp_rw [hport]
    simp
  have hT :
      Fintype.card T =
        (Fintype.card (mckayWormaldDoubleLinkEndpoint q) * (d - 2)) ^ 2 := by
    dsimp [T]
    rw [Fintype.card_prod, hT₀]
    simp [pow_two]
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY4P2P4 q z ∧
          mckayWormaldDSwitchingReverseY4P5P6 q z} → T :=
    fun z =>
      let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1
      let hY1 : ¬ mckayWormaldDSwitchingReverseY1 q z.1 := z.2.1.1
      let hcell : ¬ mckayWormaldDSwitchingReverseCellBadChoice q z.1 := by
        intro h
        exact hY1 (Or.inr h)
      let hcells :=
        mckayWormaldDSwitching_reverseInitialChoice_not_cellBadChoice q z.1 hcell
      let hne14 : x.p1.1 ≠ x.p4.1 := by
        simpa [x, mckayWormaldDSwitchingCellMap] using
          (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
            (i := (0 : Fin 6)) (j := (2 : Fin 6)) (by decide))
      let hne58 : x.p5.1 ≠ x.p8.1 := by
        simpa [x, mckayWormaldDSwitchingCellMap] using
          (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
            (i := (3 : Fin 6)) (j := (5 : Fin 6)) (by decide))
      let e1 : mckayWormaldDoubleLinkEndpoint q := by
        have hne : x.p2.1 ≠ x.p4.1 := by
          simpa [x, mckayWormaldDSwitchingCellMap] using
            (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
              (i := (1 : Fin 6)) (j := (2 : Fin 6)) (by decide))
        have hnotone :
            pairingCellMultiplicity q x.p2.1 x.p4.1 ≠ 1 := by
          simpa [x, mckayWormaldDSwitchingReverseY4P2P4,
            mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.1.2
        have htwo :=
          mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
            ht htr x.p3 hne hnotone
        exact ⟨x.p3, ⟨hne, htwo⟩⟩
      let e2 : mckayWormaldDoubleLinkEndpoint q := by
        have hne : x.p6.1 ≠ x.p5.1 := by
          simpa [x, mckayWormaldDSwitchingCellMap] using
            (mckayWormaldDSwitchingSixCellsDistinct_ne hcells
              (i := (4 : Fin 6)) (j := (3 : Fin 6)) (by decide))
        have hnotone' :
            pairingCellMultiplicity q x.p5.1 x.p6.1 ≠ 1 := by
          simpa [x, mckayWormaldDSwitchingReverseY4P5P6,
            mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.2.2
        have hnotone :
            pairingCellMultiplicity q x.p6.1 x.p5.1 ≠ 1 := by
          intro h
          exact hnotone' (by
            rw [mckayWormald_pairingCellMultiplicity_comm q]
            exact h)
        have htwo :=
          mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
            ht htr x.p6 hne hnotone
        exact ⟨x.p6, ⟨hne, htwo⟩⟩
      let hep1 : e1.1 = x.p3 := by
        rfl
      let hep2 : e2.1 = x.p6 := by
        rfl
      let hsecond1 : x.p2.2 ≠
          (mckayWormaldDSwitchingSecondDoublePort e1).1 := by
        intro h
        apply hne14
        symm
        have hpoint :
            x.p2 = (e1.1.1, (mckayWormaldDSwitchingSecondDoublePort e1).1) := by
          apply Prod.ext
          · simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
              congrArg Prod.fst hep1.symm
          · simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using h
        calc
          x.p4.1 = (q.1 e1.1).1 := by
            simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
              congrArg (fun u : Fin n × Fin d => (q.1 u).1) hep1.symm
          _ = (q.1 (e1.1.1,
              (mckayWormaldDSwitchingSecondDoublePort e1).1)).1 :=
            (mckayWormaldDSwitchingSecondDoublePort e1).2.symm
          _ = (q.1 x.p2).1 := by rw [hpoint]
          _ = x.p1.1 := by rfl
      let hsecond2 : x.p7.2 ≠
          (mckayWormaldDSwitchingSecondDoublePort e2).1 := by
        intro h
        apply hne58
        have hpoint :
            x.p7 = (e2.1.1, (mckayWormaldDSwitchingSecondDoublePort e2).1) := by
          apply Prod.ext
          · simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
              congrArg Prod.fst hep2.symm
          · simpa [x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using h
        calc
          x.p5.1 = (q.1 x.p6).1 := by rfl
          _ = (q.1 e2.1).1 := by
            simpa using congrArg (fun u : Fin n × Fin d => (q.1 u).1) hep2.symm
          _ = (q.1 (e2.1.1,
              (mckayWormaldDSwitchingSecondDoublePort e2).1)).1 := by
            rw [(mckayWormaldDSwitchingSecondDoublePort e2).2]
          _ = (q.1 x.p7).1 := by rw [hpoint]
          _ = x.p8.1 := by rfl
      let b1 : B e1 :=
        ⟨x.p2.2, ⟨by
            simpa [e1, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
              z.1.1.2.2, hsecond1⟩⟩
      let b2 : B e2 :=
        ⟨x.p7.2, ⟨by
            simpa [e2, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
              z.1.2.2.2.symm, hsecond2⟩⟩
      ⟨⟨e1, b1⟩, ⟨e2, b2⟩⟩
  have hf : Function.Injective f := by
    intro x y hxy
    dsimp [f] at hxy
    have hpoint1 :
        (x.1.1.1, x.1.1.2.1.2) =
          (y.1.1.1, y.1.1.2.1.2) := by
      have h := congrArg (fun r : T => r.1.1.1) hxy
      exact h
    have hport1 : x.1.1.2.1.1 = y.1.1.2.1.1 := by
      have h := congrArg (fun r : T => r.1.2.1) hxy
      exact h
    have hcell1 : x.1.1.1 = y.1.1.1 :=
      congrArg (fun u : Fin n × Fin d => u.1) hpoint1
    have hselected1 : x.1.1.2.1.2 = y.1.1.2.1.2 :=
      congrArg (fun u : Fin n × Fin d => u.2) hpoint1
    have hpair1 : x.1.1.2 = y.1.1.2 := by
      apply Subtype.ext
      exact Prod.ext hport1 hselected1
    have hfirst : x.1.1 = y.1.1 := by
      exact Prod.ext hcell1 hpair1
    have hpoint2 :
        (x.1.2.1, x.1.2.2.1.1) =
          (y.1.2.1, y.1.2.2.1.1) := by
      have h := congrArg (fun r : T => r.2.1.1) hxy
      exact h
    have hport2 : x.1.2.2.1.2 = y.1.2.2.1.2 := by
      have h := congrArg (fun r : T => r.2.2.1) hxy
      exact h
    have hcell2 : x.1.2.1 = y.1.2.1 :=
      congrArg (fun u : Fin n × Fin d => u.1) hpoint2
    have hselected2 : x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg (fun u : Fin n × Fin d => u.2) hpoint2
    have hpair2 : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hselected2 hport2
    have hsecond : x.1.2 = y.1.2 := by
      exact Prod.ext hcell2 hpair2
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  rw [← hT]
  exact Fintype.card_le_of_injective f hf

theorem mckayWormaldDSwitching_reverseY4P2P4_P5P6_intersection_classAggregate_le_product
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z}) ≤
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (4 * (i.2.1.1 - 1) * (d - 2)) ^ 2 := by
  have hterm : ∀ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} ≤
        (4 * (i.2.1.1 - 1) * (d - 2)) ^ 2 := by
    intro q
    have htrPred :=
      mckayWormaldConfigurationClass_tripleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    have htr : mckayWormaldTripleLinkCount q.1.1 = 0 := by
      simpa [mckayWormaldClassIndexDoublePred, hzero] using htrPred
    have hdoubleCount :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    have hdoubleEndpoint :
        Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
          4 * (i.2.1.1 - 1) := by
      calc
        Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
            4 * mckayWormaldDoubleLinkCount q.1.1 :=
          mckayWormaldDoubleLinkEndpoint_card q.1.1
        _ = 4 * (i.2.1.1 - 1) := by
          simpa [mckayWormaldClassIndexDoublePred] using
            congrArg (fun x : ℕ => 4 * x) hdoubleCount
    have h := mckayWormaldDSwitching_reverseY4P2P4_P5P6_intersection_card_le_product
      q.1.1 q.1.2 htr
    rw [hdoubleEndpoint] at h
    exact h
  calc
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z}) ≤
        ∑ _q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
          (4 * (i.2.1.1 - 1) * (d - 2)) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      exact hterm q
    _ = Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) *
        (4 * (i.2.1.1 - 1) * (d - 2)) ^ 2 := by
      simp

theorem mckayWormaldDSwitching_reverseY4P1P2_P6P8_intersection_classAggregate_le_product
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}) ≤
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (4 * (i.2.1.1 - 1) * (d - 2)) ^ 2 := by
  have hterm : ∀ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} ≤
        (4 * (i.2.1.1 - 1) * (d - 2)) ^ 2 := by
    intro q
    have htrPred :=
      mckayWormaldConfigurationClass_tripleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    have htr : mckayWormaldTripleLinkCount q.1.1 = 0 := by
      simpa [mckayWormaldClassIndexDoublePred, hzero] using htrPred
    have hdoubleCount :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    have hdoubleEndpoint :
        Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
          4 * (i.2.1.1 - 1) := by
      calc
        Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
            4 * mckayWormaldDoubleLinkCount q.1.1 :=
          mckayWormaldDoubleLinkEndpoint_card q.1.1
        _ = 4 * (i.2.1.1 - 1) := by
          simpa [mckayWormaldClassIndexDoublePred] using
            congrArg (fun x : ℕ => 4 * x) hdoubleCount
    have h := mckayWormaldDSwitching_reverseY4P1P2_P6P8_intersection_card_le_product
      q.1.1 q.1.2 htr
    rw [hdoubleEndpoint] at h
    exact h
  calc
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}) ≤
        ∑ _q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
          (4 * (i.2.1.1 - 1) * (d - 2)) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      exact hterm q
    _ = Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) *
        (4 * (i.2.1.1 - 1) * (d - 2)) ^ 2 := by
      simp

noncomputable section

open Classical
open Filter

/-- Summed over the class with one fewer double link, the adjacent overlap of the `{p1,p2}` and
`{p3,p4}` cases is bounded by the factorial degree moment `∑_D |fiber(D)| ∑_v deg_D v (deg_D v - 1)`
of the double-link graph, the moment estimated in McKay--Wormald Lemma 3.5. -/
theorem mckayWormaldDSwitching_reverseY4P1P2_intersection_classAggregate_le_adjacent_fixedD
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z}) ≤
      4 * Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) *
        ∑ D : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDoubleLinkFiber
            (mckayWormaldClassIndexDoublePred i) D) *
            ∑ v : Fin n, D.degree v * (D.degree v - 1) := by
  let A := Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d)
  have hterm : ∀ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z} ≤
        4 * A * Fintype.card (mckayWormaldAdjacentDoubleLinkWitness q.1.1) := by
    intro q
    have htrPred :=
      mckayWormaldConfigurationClass_tripleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    have htr : mckayWormaldTripleLinkCount q.1.1 = 0 := by
      simpa [mckayWormaldClassIndexDoublePred, hzero] using htrPred
    have h := mckayWormaldDSwitching_reverseY4P1P2_intersection_card_le_adjacent
      q.1.1 q.1.2 htr
    dsimp [A]
    calc
      Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z} ≤
          4 * Fintype.card (mckayWormaldAdjacentDoubleLinkWitness q.1.1) *
            Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := h
      _ = 4 * A * Fintype.card (mckayWormaldAdjacentDoubleLinkWitness q.1.1) := by
        ring
  calc
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z}) ≤
        ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
          4 * A * Fintype.card
            (mckayWormaldAdjacentDoubleLinkWitness q.1.1) := by
      apply Finset.sum_le_sum
      intro q hq
      exact hterm q
    _ = 4 * A *
        ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
          Fintype.card (mckayWormaldAdjacentDoubleLinkWitness q.1.1) := by
      rw [← Finset.mul_sum]
    _ = 4 * A *
        ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
          ∑ v : Fin n,
            mckayWormaldDoubleLinkCellDegree q.1.1 v *
              (mckayWormaldDoubleLinkCellDegree q.1.1 v - 1) := by
      apply congrArg (fun x => 4 * A * x)
      apply Finset.sum_congr rfl
      intro q hq
      exact mckayWormaldAdjacentDoubleLinkWitness_card q.1.1
    _ = 4 * A *
        ∑ D : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDoubleLinkFiber
            (mckayWormaldClassIndexDoublePred i) D) *
            ∑ v : Fin n, D.degree v * (D.degree v - 1) := by
      rw [mckayWormaldConfigurationClass_doubleLinkDegreeFactorial_sum_eq_fiber_sum]

theorem mckayWormaldDSwitching_reverseY4P5P6_intersection_classAggregate_le_adjacent_fixedD
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}) ≤
      4 * Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) *
        ∑ D : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDoubleLinkFiber
            (mckayWormaldClassIndexDoublePred i) D) *
            ∑ v : Fin n, D.degree v * (D.degree v - 1) := by
  let A := Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d)
  have hterm : ∀ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} ≤
        4 * A * Fintype.card (mckayWormaldAdjacentDoubleLinkWitness q.1.1) := by
    intro q
    have htrPred :=
      mckayWormaldConfigurationClass_tripleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    have htr : mckayWormaldTripleLinkCount q.1.1 = 0 := by
      simpa [mckayWormaldClassIndexDoublePred, hzero] using htrPred
    have h := mckayWormaldDSwitching_reverseY4P5P6_intersection_card_le_adjacent
      q.1.1 q.1.2 htr
    dsimp [A]
    calc
      Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} ≤
          4 * Fintype.card (mckayWormaldAdjacentDoubleLinkWitness q.1.1) *
            Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) := h
      _ = 4 * A * Fintype.card (mckayWormaldAdjacentDoubleLinkWitness q.1.1) := by
        ring
  calc
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}) ≤
        ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
          4 * A * Fintype.card
            (mckayWormaldAdjacentDoubleLinkWitness q.1.1) := by
      apply Finset.sum_le_sum
      intro q hq
      exact hterm q
    _ = 4 * A *
        ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
          Fintype.card (mckayWormaldAdjacentDoubleLinkWitness q.1.1) := by
      rw [← Finset.mul_sum]
    _ = 4 * A *
        ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
          ∑ v : Fin n,
            mckayWormaldDoubleLinkCellDegree q.1.1 v *
              (mckayWormaldDoubleLinkCellDegree q.1.1 v - 1) := by
      apply congrArg (fun x => 4 * A * x)
      apply Finset.sum_congr rfl
      intro q hq
      exact mckayWormaldAdjacentDoubleLinkWitness_card q.1.1
    _ = 4 * A *
        ∑ D : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDoubleLinkFiber
            (mckayWormaldClassIndexDoublePred i) D) *
            ∑ v : Fin n, D.degree v * (D.degree v - 1) := by
      rw [mckayWormaldConfigurationClass_doubleLinkDegreeFactorial_sum_eq_fiber_sum]

/-- The six pairwise overlaps of the `Y₄` cases, at the class-aggregate level: the two adjacent
overlaps are bounded by the factorial degree moment and the four non-adjacent ones by
endpoint-fiber products. -/
theorem mckayWormaldDSwitching_reverseY4_intersection_classAggregate_le_factorial_plus_product
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0) :
    ((∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z}) +
      (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z}) +
      (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}) +
      (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z}) +
      (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}) +
      (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z})) ≤
      8 * Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) *
          (∑ D : SimpleGraph (Fin n),
            Fintype.card (mckayWormaldDoubleLinkFiber
              (mckayWormaldClassIndexDoublePred i) D) *
              ∑ v : Fin n, D.degree v * (D.degree v - 1)) +
        4 * Fintype.card (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) *
          (4 * (i.2.1.1 - 1) * (d - 2)) ^ 2 := by
  have h12 :=
    mckayWormaldDSwitching_reverseY4P1P2_intersection_classAggregate_le_adjacent_fixedD
      i hzero
  have h13 :=
    mckayWormaldDSwitching_reverseY4P1P2_P5P6_intersection_classAggregate_le_product
      i hzero
  have h14 :=
    mckayWormaldDSwitching_reverseY4P1P2_P6P8_intersection_classAggregate_le_product
      i hzero
  have h23 :=
    mckayWormaldDSwitching_reverseY4P2P4_P5P6_intersection_classAggregate_le_product
      i hzero
  have h24 :=
    mckayWormaldDSwitching_reverseY4P2P4_P6P8_intersection_classAggregate_le_product
      i hzero
  have h34 :=
    mckayWormaldDSwitching_reverseY4P5P6_intersection_classAggregate_le_adjacent_fixedD
      i hzero
  calc
    _ ≤
        (4 * Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) *
            (∑ D : SimpleGraph (Fin n),
              Fintype.card (mckayWormaldDoubleLinkFiber
                (mckayWormaldClassIndexDoublePred i) D) *
                ∑ v : Fin n, D.degree v * (D.degree v - 1))) +
          (Fintype.card (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) *
            (4 * (i.2.1.1 - 1) * (d - 2)) ^ 2) +
          (Fintype.card (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) *
            (4 * (i.2.1.1 - 1) * (d - 2)) ^ 2) +
          (Fintype.card (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) *
            (4 * (i.2.1.1 - 1) * (d - 2)) ^ 2) +
          (Fintype.card (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) *
            (4 * (i.2.1.1 - 1) * (d - 2)) ^ 2) +
          (4 * Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) *
            (∑ D : SimpleGraph (Fin n),
              Fintype.card (mckayWormaldDoubleLinkFiber
                (mckayWormaldClassIndexDoublePred i) D) *
                ∑ v : Fin n, D.degree v * (D.degree v - 1))) := by
      exact Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add
              (Nat.add_le_add h12 h13) h14) h23) h24) h34
    _ = _ := by ring

/-- Lower bound for the class aggregate of `Y₄`: four times the target aggregate minus the `Y₁`
bounds, minus the overlap bounds (factorial moment and products).  The truncated subtraction is
kept explicit. -/
theorem mckayWormaldDSwitching_reverseY4_classAggregate_ge_target_sub_y1_sub_intersection
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (hzero : i.2.2.1 = 0) :
    4 * (
        Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) *
            (4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))) -
          Fintype.card (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) *
            (n * d * (d - 1) * (d * (d - 1)) +
              8 * (n * d * (d - 1)) * d ^ 2 +
              2 * (2 * i.1.1) * (d * (d - 1)) *
                (n * d * (d - 1)) +
              6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
              8 * (i.2.1.1 - 1) *
                (n * d * (d - 1)))) -
      (8 * Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) *
          (∑ D : SimpleGraph (Fin n),
            Fintype.card (mckayWormaldDoubleLinkFiber
              (mckayWormaldClassIndexDoublePred i) D) *
              ∑ v : Fin n, D.degree v * (D.degree v - 1)) +
        4 * Fintype.card (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) *
          (4 * (i.2.1.1 - 1) * (d - 2)) ^ 2) ≤
      ∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4 q.1.1 z} := by
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let N : ℕ := n * d * (d - 1)
  let A : ℕ := Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d)
  let C : ℕ := Fintype.card P
  let T : ℕ := 4 * (i.2.1.1 - 1) * (d - 2) * N
  let B : ℕ :=
    N * (d * (d - 1)) +
      8 * N * d ^ 2 +
      2 * (2 * i.1.1) * (d * (d - 1)) * N +
      6 * (2 * i.1.1) * d * N +
      8 * (i.2.1.1 - 1) * N
  let M : ℕ :=
    ∑ D : SimpleGraph (Fin n),
      Fintype.card (mckayWormaldDoubleLinkFiber
        (mckayWormaldClassIndexDoublePred i) D) *
        ∑ v : Fin n, D.degree v * (D.degree v - 1)
  let R : ℕ := 4 * (i.2.1.1 - 1) * (d - 2)
  let S1 : P → ℕ := fun q =>
    Fintype.card
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z}
  let S2 : P → ℕ := fun q =>
    Fintype.card
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z}
  let S3 : P → ℕ := fun q =>
    Fintype.card
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z}
  let S4 : P → ℕ := fun q =>
    Fintype.card
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}
  let O12 : P → ℕ := fun q =>
    Fintype.card
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
          mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z}
  let O13 : P → ℕ := fun q =>
    Fintype.card
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
          mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z}
  let O14 : P → ℕ := fun q =>
    Fintype.card
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
          mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}
  let O23 : P → ℕ := fun q =>
    Fintype.card
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z ∧
          mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z}
  let O24 : P → ℕ := fun q =>
    Fintype.card
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z ∧
          mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}
  let O34 : P → ℕ := fun q =>
    Fintype.card
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z ∧
          mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}
  let Y : P → ℕ := fun q =>
    Fintype.card
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY4 q.1.1 z}
  have h1 : C * T - C * B ≤ ∑ q : P, S1 q := by
    simpa [P, C, T, B, N, S1] using
      (mckayWormaldDSwitching_reverseY4P1P2_classAggregate_ge_target_sub_y1
        i hloop hzero)
  have h2 : C * T - C * B ≤ ∑ q : P, S2 q := by
    simpa [P, C, T, B, N, S2] using
      (mckayWormaldDSwitching_reverseY4P2P4_classAggregate_ge_target_sub_y1
        i hloop hzero)
  have h3 : C * T - C * B ≤ ∑ q : P, S3 q := by
    simpa [P, C, T, B, N, S3] using
      (mckayWormaldDSwitching_reverseY4P5P6_classAggregate_ge_target_sub_y1
        i hloop hzero)
  have h4 : C * T - C * B ≤ ∑ q : P, S4 q := by
    simpa [P, C, T, B, N, S4] using
      (mckayWormaldDSwitching_reverseY4P6P8_classAggregate_ge_target_sub_y1
        i hloop hzero)
  have hbranches :
      (C * T - C * B) + (C * T - C * B) +
          (C * T - C * B) + (C * T - C * B) ≤
        (∑ q : P, S1 q) + (∑ q : P, S2 q) +
          (∑ q : P, S3 q) + (∑ q : P, S4 q) := by
    exact Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add h1 h2) h3) h4
  have hsum :
      4 * (C * T - C * B) ≤
        ∑ q : P, (S1 q + S2 q + S3 q + S4 q) := by
    calc
      4 * (C * T - C * B) =
          (C * T - C * B) + (C * T - C * B) +
            (C * T - C * B) + (C * T - C * B) := by ring
      _ ≤ (∑ q : P, S1 q) + (∑ q : P, S2 q) +
          (∑ q : P, S3 q) + (∑ q : P, S4 q) := hbranches
      _ = ∑ q : P, (S1 q + S2 q + S3 q + S4 q) := by
        simp only [Finset.sum_add_distrib]
  have hoverlap :
      (∑ q : P,
        (Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z})) ≤
        8 * A * M + 4 * C * R ^ 2 := by
    change
      (∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        (Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} +
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z})) ≤
        8 * Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) *
            (∑ D : SimpleGraph (Fin n),
              Fintype.card (mckayWormaldDoubleLinkFiber
                (mckayWormaldClassIndexDoublePred i) D) *
                ∑ v : Fin n, D.degree v * (D.degree v - 1)) +
          4 * Fintype.card (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexDoublePred i)) *
            (4 * (i.2.1.1 - 1) * (d - 2)) ^ 2
    have hbase :=
      @mckayWormaldDSwitching_reverseY4_intersection_classAggregate_le_factorial_plus_product
        n d i hzero
    simpa only [Finset.sum_add_distrib] using hbase
  have hinclusion :
      (∑ q : P, (S1 q + S2 q + S3 q + S4 q)) -
          (∑ q : P, (O12 q + O13 q + O14 q + O23 q + O24 q + O34 q)) ≤
        ∑ q : P, Y q := by
    simpa [P, S1, S2, S3, S4, O12, O13, O14, O23, O24, O34, Y] using
      (mckayWormaldDSwitching_reverseY4_classAggregate_ge_sum_branches_sub_pairwise
        i)
  have hcombined :
      4 * (C * T - C * B) - (8 * A * M + 4 * C * R ^ 2) ≤
        (∑ q : P, (S1 q + S2 q + S3 q + S4 q)) -
          (∑ q : P, (O12 q + O13 q + O14 q + O23 q + O24 q + O34 q)) := by
    calc
      4 * (C * T - C * B) - (8 * A * M + 4 * C * R ^ 2) ≤
          (∑ q : P, (S1 q + S2 q + S3 q + S4 q)) -
            (8 * A * M + 4 * C * R ^ 2) :=
        Nat.sub_le_sub_right hsum _
      _ ≤ (∑ q : P, (S1 q + S2 q + S3 q + S4 q)) -
          (∑ q : P, (O12 q + O13 q + O14 q + O23 q + O24 q + O34 q)) :=
        Nat.sub_le_sub_left hoverlap _
  have hresult : 4 * (C * T - C * B) - (8 * A * M + 4 * C * R ^ 2) ≤
      ∑ q : P, Y q :=
    le_trans hcombined hinclusion
  simpa [P, C, T, B, N, A, M, R, Y] using hresult

/-- The lower bound for the `Y₄` aggregate divided by the size `C` of the class. -/
theorem mckayWormaldDSwitching_reverseY4_classAggregate_ge_target_sub_y1_sub_intersection_normalized
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (hzero : i.2.2.1 = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i))) :
    (((
        4 * (
            Fintype.card (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexDoublePred i)) *
                (4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))) -
              Fintype.card (mckayWormaldConfigurationClass
                (mckayWormaldClassIndexDoublePred i)) *
                (n * d * (d - 1) * (d * (d - 1)) +
                  8 * (n * d * (d - 1)) * d ^ 2 +
                  2 * (2 * i.1.1) * (d * (d - 1)) *
                    (n * d * (d - 1)) +
                  6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
                  8 * (i.2.1.1 - 1) *
                    (n * d * (d - 1)))) -
          (8 * Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d) *
              (∑ D : SimpleGraph (Fin n),
                Fintype.card (mckayWormaldDoubleLinkFiber
                  (mckayWormaldClassIndexDoublePred i) D) *
                  ∑ v : Fin n, D.degree v * (D.degree v - 1)) +
            4 * Fintype.card (mckayWormaldConfigurationClass
                (mckayWormaldClassIndexDoublePred i)) *
              (4 * (i.2.1.1 - 1) * (d - 2)) ^ 2)
        : ℕ) : ℝ) /
      (Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) : ℝ)) ≤
      (((∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4 q.1.1 z}) : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) : ℝ) := by
  have hnat :=
    @mckayWormaldDSwitching_reverseY4_classAggregate_ge_target_sub_y1_sub_intersection
      n d i hloop hzero
  have hcardR :
      (0 : ℝ) <
        (Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) : ℝ) := by
    exact_mod_cast hcard
  apply (div_le_div_iff_of_pos_right hcardR).2
  exact_mod_cast hnat

/-- Signed lower bound for the normalized `Y₄` aggregate:
`4T - 4B - 8 (A / C) M₄ - 4R² ≤ Y / C`.  Truncated subtraction in `ℕ` dominates real subtraction
after casting, so no non-underflow hypothesis is needed. -/
theorem mckayWormaldDSwitching_reverseY4_classAggregate_ge_target_sub_y1_sub_intersection_normalized_signed
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (hzero : i.2.2.1 = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i))) :
    let C : ℕ := Fintype.card (mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i))
    let T : ℕ := 4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))
    let B : ℕ :=
      n * d * (d - 1) * (d * (d - 1)) +
        8 * (n * d * (d - 1)) * d ^ 2 +
        2 * (2 * i.1.1) * (d * (d - 1)) * (n * d * (d - 1)) +
        6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
        8 * (i.2.1.1 - 1) * (n * d * (d - 1))
    let A : ℕ := Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d)
    let M : ℕ :=
      ∑ D : SimpleGraph (Fin n),
        Fintype.card (mckayWormaldDoubleLinkFiber
          (mckayWormaldClassIndexDoublePred i) D) *
          ∑ v : Fin n, D.degree v * (D.degree v - 1)
    let R : ℕ := 4 * (i.2.1.1 - 1) * (d - 2)
    let Y : ℕ :=
      ∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY4 q.1.1 z}
    4 * (T : ℝ) - 4 * (B : ℝ) -
          8 * ((A : ℝ) / (C : ℝ)) * (M : ℝ) -
          4 * (R : ℝ) ^ 2 ≤ (Y : ℝ) / (C : ℝ) := by
  dsimp only
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let C : ℕ := Fintype.card P
  let T : ℕ := 4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))
  let B : ℕ :=
    n * d * (d - 1) * (d * (d - 1)) +
      8 * (n * d * (d - 1)) * d ^ 2 +
      2 * (2 * i.1.1) * (d * (d - 1)) * (n * d * (d - 1)) +
      6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
      8 * (i.2.1.1 - 1) * (n * d * (d - 1))
  let A : ℕ := Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d)
  let M : ℕ :=
    ∑ D : SimpleGraph (Fin n),
      Fintype.card (mckayWormaldDoubleLinkFiber
        (mckayWormaldClassIndexDoublePred i) D) *
        ∑ v : Fin n, D.degree v * (D.degree v - 1)
  let R : ℕ := 4 * (i.2.1.1 - 1) * (d - 2)
  let Y : ℕ := ∑ q : P, Fintype.card
    {z : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY4 q.1.1 z}
  change 4 * (T : ℝ) - 4 * (B : ℝ) -
      8 * ((A : ℝ) / (C : ℝ)) * (M : ℝ) -
        4 * (R : ℝ) ^ 2 ≤ (Y : ℝ) / (C : ℝ)
  have hnorm :=
    @mckayWormaldDSwitching_reverseY4_classAggregate_ge_target_sub_y1_sub_intersection_normalized
      n d i hloop hzero hcard
  change
    (((4 * (C * T - C * B) - (8 * A * M + 4 * C * R ^ 2) : ℕ) : ℝ) /
        (C : ℝ)) ≤ (Y : ℝ) / (C : ℝ) at hnorm
  have hcast (a b : ℕ) :
      (a : ℝ) - (b : ℝ) ≤ ((a - b : ℕ) : ℝ) := by
    by_cases h : b ≤ a
    · rw [Nat.cast_sub h]
    · have hab : a ≤ b := Nat.le_of_not_ge h
      have habR : (a : ℝ) ≤ (b : ℝ) := by
        exact_mod_cast hab
      rw [Nat.sub_eq_zero_of_le hab]
      simpa using sub_nonpos.mpr habR
  have hinner :
      (C : ℝ) * (T : ℝ) - (C : ℝ) * (B : ℝ) ≤
        ((C * T - C * B : ℕ) : ℝ) := by
    have h := hcast (C * T) (C * B)
    simpa only [Nat.cast_mul] using h
  have hmul :
      (4 : ℝ) * ((C : ℝ) * (T : ℝ) - (C : ℝ) * (B : ℝ)) ≤
        (4 : ℝ) * ((C * T - C * B : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hinner (by norm_num)
  have houter :
      ((4 : ℝ) * ((C * T - C * B : ℕ) : ℝ) -
          ((8 * A * M + 4 * C * R ^ 2 : ℕ) : ℝ)) ≤
        ((4 * (C * T - C * B) -
          (8 * A * M + 4 * C * R ^ 2) : ℕ) : ℝ) := by
    have h := hcast (4 * (C * T - C * B))
      (8 * A * M + 4 * C * R ^ 2)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  have htrunc :
      (((4 : ℝ) * ((C : ℝ) * (T : ℝ) - (C : ℝ) * (B : ℝ)) -
          ((8 * A * M + 4 * C * R ^ 2 : ℕ) : ℝ)) / (C : ℝ)) ≤
        (((4 * (C * T - C * B) -
          (8 * A * M + 4 * C * R ^ 2) : ℕ) : ℝ) / (C : ℝ)) := by
    have hnum :
        ((4 : ℝ) * ((C : ℝ) * (T : ℝ) - (C : ℝ) * (B : ℝ)) -
            ((8 * A * M + 4 * C * R ^ 2 : ℕ) : ℝ)) ≤
          ((4 * (C * T - C * B) -
            (8 * A * M + 4 * C * R ^ 2) : ℕ) : ℝ) := by
      exact le_trans
        (sub_le_sub_right hmul
          ((8 * A * M + 4 * C * R ^ 2 : ℕ) : ℝ))
        houter
    have hCR : (0 : ℝ) < (C : ℝ) := by
      exact_mod_cast hcard
    exact (div_le_div_iff_of_pos_right hCR).2 hnum
  have hCR : (0 : ℝ) < (C : ℝ) := by
    exact_mod_cast hcard
  have hrewrite :
      4 * (T : ℝ) - 4 * (B : ℝ) -
          8 * ((A : ℝ) / (C : ℝ)) * (M : ℝ) -
          4 * (R : ℝ) ^ 2 =
        ((4 : ℝ) * ((C : ℝ) * (T : ℝ) - (C : ℝ) * (B : ℝ)) -
          ((8 * A * M + 4 * C * R ^ 2 : ℕ) : ℝ)) / (C : ℝ) := by
    field_simp [ne_of_gt hCR]
    push_cast
    ring
  rw [hrewrite]
  exact htrunc.trans hnorm

/-- A valid reverse label maps back to an initial choice outside `Y₄`.  Only the four old-link
equalities in the reverse predicate are used. -/
lemma mckayWormaldDSwitching_reverseInitialChoiceMap_not_Y4
    {n d : ℕ} {q : FinitePairingOn (Fin n × Fin d)}
    (x : mckayWormaldDSwitchingLabel n d)
    (hx : mckayWormaldDSwitchingReversePredicate q x) :
    ¬ mckayWormaldDSwitchingReverseY4 q
      (mckayWormaldDSwitchingReverseInitialChoiceMap ⟨x, hx⟩) := by
  rcases hx with ⟨hpoint, hp1, hp3, hp5, hp7, h23, h67, hcells,
    h15, h26, h48, h12, h24, h56, h68⟩
  have hlabel :
      mckayWormaldDSwitchingReverseLabelOfInitialChoice q
          (mckayWormaldDSwitchingReverseInitialChoiceMap
            ⟨x, ⟨hpoint, hp1, hp3, hp5, hp7, h23, h67, hcells,
              h15, h26, h48, h12, h24, h56, h68⟩⟩) = x := by
    have hp1' : q.1 x.p2 = x.p1 := by
      simpa [hp1] using q.property.1 x.p1
    have hp3' : (x.p2.1, x.p3.2) = x.p3 := by
      exact Prod.ext h23 rfl
    have hp4' : q.1 (x.p2.1, x.p3.2) = x.p4 := by
      rw [hp3']
      exact hp3
    have hp5' : q.1 x.p6 = x.p5 := by
      simpa [hp5] using q.property.1 x.p5
    have hp7' : (x.p6.1, x.p7.2) = x.p7 := by
      exact Prod.ext h67 rfl
    have hp8' : q.1 (x.p6.1, x.p7.2) = x.p8 := by
      rw [hp7']
      exact hp7
    cases x
    simp only [mckayWormaldDSwitchingReverseLabelOfInitialChoice,
      mckayWormaldDSwitchingReverseInitialChoiceMap]
    congr 1
  intro hy
  rcases hy with ⟨_, hy⟩
  simp only [mckayWormaldDSwitchingReverseY4Raw] at hy
  rw [hlabel] at hy
  rcases hy with h12' | h24' | h56' | h68'
  · exact h12' h12
  · exact h24' h24
  · exact h56' h56
  · exact h68' h68

/-- A valid reverse label maps back to an initial choice outside `Y₂ ∪ Y₃ ∪ Y₄`.  The `Y₂` and `Y₃`
cases use the zero multiplicities in the reverse predicate, and `Y₄` uses
`mckayWormaldDSwitching_reverseInitialChoiceMap_not_Y4`. -/
lemma mckayWormaldDSwitching_reverseInitialChoiceMap_not_Y234
    {n d : ℕ} {q : FinitePairingOn (Fin n × Fin d)}
    (x : mckayWormaldDSwitchingLabel n d)
    (hx : mckayWormaldDSwitchingReversePredicate q x) :
    ¬ (mckayWormaldDSwitchingReverseY2 q
          (mckayWormaldDSwitchingReverseInitialChoiceMap ⟨x, hx⟩) ∨
      mckayWormaldDSwitchingReverseY3 q
          (mckayWormaldDSwitchingReverseInitialChoiceMap ⟨x, hx⟩) ∨
      mckayWormaldDSwitchingReverseY4 q
          (mckayWormaldDSwitchingReverseInitialChoiceMap ⟨x, hx⟩)) := by
  rcases hx with ⟨hpoint, hp1, hp3, hp5, hp7, h23, h67, hcells,
    h15, h26, h48, h12, h24, h56, h68⟩
  have hlabel :
      mckayWormaldDSwitchingReverseLabelOfInitialChoice q
          (mckayWormaldDSwitchingReverseInitialChoiceMap
            ⟨x, ⟨hpoint, hp1, hp3, hp5, hp7, h23, h67, hcells,
              h15, h26, h48, h12, h24, h56, h68⟩⟩) = x := by
    have hp1' : q.1 x.p2 = x.p1 := by
      simpa [hp1] using q.property.1 x.p1
    have hp3' : (x.p2.1, x.p3.2) = x.p3 := by
      exact Prod.ext h23 rfl
    have hp4' : q.1 (x.p2.1, x.p3.2) = x.p4 := by
      rw [hp3']
      exact hp3
    have hp5' : q.1 x.p6 = x.p5 := by
      simpa [hp5] using q.property.1 x.p5
    have hp7' : (x.p6.1, x.p7.2) = x.p7 := by
      exact Prod.ext h67 rfl
    have hp8' : q.1 (x.p6.1, x.p7.2) = x.p8 := by
      rw [hp7']
      exact hp7
    cases x
    simp only [mckayWormaldDSwitchingReverseLabelOfInitialChoice,
      mckayWormaldDSwitchingReverseInitialChoiceMap]
    congr 1
  intro hy
  rcases hy with hy2 | hy3 | hy4
  · rcases hy2 with ⟨_, hy2⟩
    simp only [mckayWormaldDSwitchingReverseY2Raw] at hy2
    rw [hlabel] at hy2
    exact hy2 h26
  · rcases hy3 with ⟨_, hy3⟩
    simp only [mckayWormaldDSwitchingReverseY3Raw] at hy3
    rw [hlabel] at hy3
    rcases hy3 with hy15 | hy48
    · exact hy15 h15
    · exact hy48 h48
  · exact mckayWormaldDSwitching_reverseInitialChoiceMap_not_Y4
      x ⟨hpoint, hp1, hp3, hp5, hp7, h23, h67, hcells,
        h15, h26, h48, h12, h24, h56, h68⟩ hy4

/-- The class aggregate of valid reverse labels is at most `C M₂²` minus the class aggregate of
`Y₄`.  The subtraction is done on aggregates in `ℕ`, so it is valid even when an individual
correction underflows. -/
theorem mckayWormaldDSwitching_reverseClassFiber_card_le_initialChoices_sub_Y4
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card {x : mckayWormaldDSwitchingLabel n d //
        mckayWormaldDSwitchingReversePredicate q.1.1 x}) ≤
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
          (n * d * (d - 1)) ^ 2 -
        ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4 q.1.1 z} := by
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let M : ℕ := (n * d * (d - 1)) ^ 2
  let y : P → ℕ := fun q =>
    Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY4 q.1.1 z}
  have hterm : ∀ q : P,
      Fintype.card {x : mckayWormaldDSwitchingLabel n d //
        mckayWormaldDSwitchingReversePredicate q.1.1 x} ≤
      M - y q := by
    intro q
    let f :
        {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingReversePredicate q.1.1 x} →
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          ¬ mckayWormaldDSwitchingReverseY4 q.1.1 z} :=
      fun x => ⟨mckayWormaldDSwitchingReverseInitialChoiceMap x,
        mckayWormaldDSwitching_reverseInitialChoiceMap_not_Y4 x.1 x.2⟩
    have hf : Function.Injective f := by
      intro x₁ x₂ h
      apply Subtype.ext
      exact congrArg Subtype.val
        (mckayWormaldDSwitchingReverseInitialChoiceMap_injective
          (congrArg Subtype.val h))
    calc
      Fintype.card {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingReversePredicate q.1.1 x} ≤
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            ¬ mckayWormaldDSwitchingReverseY4 q.1.1 z} :=
        Fintype.card_le_of_injective f hf
      _ = M - y q := by
        rw [Fintype.card_subtype_compl,
          mckayWormaldDSwitchingReverseInitialChoice_card]
  have hy : ∀ q : P, y q ≤ M := by
    intro q
    dsimp [y, M]
    calc
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4 q.1.1 z} ≤
          Fintype.card (mckayWormaldDSwitchingReverseInitialChoice n d) :=
        Fintype.card_subtype_le _
      _ = (n * d * (d - 1)) ^ 2 :=
        mckayWormaldDSwitchingReverseInitialChoice_card n d
  have hsum :
      (∑ q : P, Fintype.card {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingReversePredicate q.1.1 x}) ≤
        ∑ q : P, (M - y q) := by
    apply Finset.sum_le_sum
    intro q hq
    exact hterm q
  have hcancel :
      (∑ q : P, (M - y q)) + ∑ q : P, y q =
        Fintype.card P * M := by
    rw [← Finset.sum_add_distrib]
    calc
      (∑ q : P, ((M - y q) + y q)) = ∑ q : P, M := by
        apply Finset.sum_congr rfl
        intro q hq
        exact Nat.sub_add_cancel (hy q)
      _ = Fintype.card P * M := by simp
  have htotal :
      (∑ q : P, Fintype.card {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingReversePredicate q.1.1 x}) +
        ∑ q : P, y q ≤ Fintype.card P * M := by
    exact (Nat.add_le_add_right hsum _).trans_eq hcancel
  have hfinal :
      (∑ q : P, Fintype.card {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingReversePredicate q.1.1 x}) ≤
        Fintype.card P * M - ∑ q : P, y q :=
    Nat.le_sub_of_add_le htotal
  simpa [P, M, y] using hfinal

/-- The class aggregate of valid reverse labels is at most `C M₂²` minus the class aggregate of
`Y₂ ∪ Y₃ ∪ Y₄`. -/
theorem mckayWormaldDSwitching_reverseClassFiber_card_le_initialChoices_sub_Y234
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card {x : mckayWormaldDSwitchingLabel n d //
        mckayWormaldDSwitchingReversePredicate q.1.1 x}) ≤
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
          (n * d * (d - 1)) ^ 2 -
        ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∨
            mckayWormaldDSwitchingReverseY3 q.1.1 z ∨
            mckayWormaldDSwitchingReverseY4 q.1.1 z} := by
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let M : ℕ := (n * d * (d - 1)) ^ 2
  let y : P → ℕ := fun q =>
    Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY2 q.1.1 z ∨
        mckayWormaldDSwitchingReverseY3 q.1.1 z ∨
        mckayWormaldDSwitchingReverseY4 q.1.1 z}
  have hterm : ∀ q : P,
      Fintype.card {x : mckayWormaldDSwitchingLabel n d //
        mckayWormaldDSwitchingReversePredicate q.1.1 x} ≤
      M - y q := by
    intro q
    let f :
        {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingReversePredicate q.1.1 x} →
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          ¬ (mckayWormaldDSwitchingReverseY2 q.1.1 z ∨
            mckayWormaldDSwitchingReverseY3 q.1.1 z ∨
            mckayWormaldDSwitchingReverseY4 q.1.1 z)} :=
      fun x => ⟨mckayWormaldDSwitchingReverseInitialChoiceMap x,
        mckayWormaldDSwitching_reverseInitialChoiceMap_not_Y234 x.1 x.2⟩
    have hf : Function.Injective f := by
      intro x₁ x₂ h
      apply Subtype.ext
      exact congrArg Subtype.val
        (mckayWormaldDSwitchingReverseInitialChoiceMap_injective
          (congrArg Subtype.val h))
    calc
      Fintype.card {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingReversePredicate q.1.1 x} ≤
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            ¬ (mckayWormaldDSwitchingReverseY2 q.1.1 z ∨
              mckayWormaldDSwitchingReverseY3 q.1.1 z ∨
              mckayWormaldDSwitchingReverseY4 q.1.1 z)} :=
        Fintype.card_le_of_injective f hf
      _ = M - y q := by
        rw [Fintype.card_subtype_compl,
          mckayWormaldDSwitchingReverseInitialChoice_card]
  have hy : ∀ q : P, y q ≤ M := by
    intro q
    dsimp [y, M]
    calc
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∨
            mckayWormaldDSwitchingReverseY3 q.1.1 z ∨
            mckayWormaldDSwitchingReverseY4 q.1.1 z} ≤
          Fintype.card (mckayWormaldDSwitchingReverseInitialChoice n d) :=
        Fintype.card_subtype_le _
      _ = (n * d * (d - 1)) ^ 2 :=
        mckayWormaldDSwitchingReverseInitialChoice_card n d
  have hsum :
      (∑ q : P, Fintype.card {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingReversePredicate q.1.1 x}) ≤
        ∑ q : P, (M - y q) := by
    apply Finset.sum_le_sum
    intro q hq
    exact hterm q
  have hcancel :
      (∑ q : P, (M - y q)) + ∑ q : P, y q =
        Fintype.card P * M := by
    rw [← Finset.sum_add_distrib]
    calc
      (∑ q : P, ((M - y q) + y q)) = ∑ q : P, M := by
        apply Finset.sum_congr rfl
        intro q hq
        exact Nat.sub_add_cancel (hy q)
      _ = Fintype.card P * M := by simp
  have htotal :
      (∑ q : P, Fintype.card {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingReversePredicate q.1.1 x}) +
        ∑ q : P, y q ≤ Fintype.card P * M := by
    exact (Nat.add_le_add_right hsum _).trans_eq hcancel
  have hfinal :
      (∑ q : P, Fintype.card {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingReversePredicate q.1.1 x}) ≤
        Fintype.card P * M - ∑ q : P, y q :=
    Nat.le_sub_of_add_le htotal
  simpa [P, M, y] using hfinal

/-- The bound of `mckayWormaldDSwitching_reverseClassFiber_card_le_initialChoices_sub_Y234`
divided by the size of the class. -/
theorem mckayWormaldDSwitching_reverseClassFiber_card_le_initialChoices_sub_Y234_normalized
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i))) :
    let C : ℕ := Fintype.card (mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i))
    let M₀ : ℕ := (n * d * (d - 1)) ^ 2
    let V : ℕ :=
      ∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
        Fintype.card {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingReversePredicate q.1.1 x}
    let U : ℕ :=
      ∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∨
            mckayWormaldDSwitchingReverseY3 q.1.1 z ∨
            mckayWormaldDSwitchingReverseY4 q.1.1 z}
    (V : ℝ) / (C : ℝ) ≤
      (M₀ : ℝ) - (U : ℝ) / (C : ℝ) := by
  dsimp only
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let C : ℕ := Fintype.card P
  let M₀ : ℕ := (n * d * (d - 1)) ^ 2
  let V : ℕ := ∑ q : P,
    Fintype.card {x : mckayWormaldDSwitchingLabel n d //
      mckayWormaldDSwitchingReversePredicate q.1.1 x}
  let U : ℕ := ∑ q : P,
    Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY2 q.1.1 z ∨
        mckayWormaldDSwitchingReverseY3 q.1.1 z ∨
        mckayWormaldDSwitchingReverseY4 q.1.1 z}
  change (V : ℝ) / (C : ℝ) ≤ (M₀ : ℝ) - (U : ℝ) / (C : ℝ)
  have hC : (0 : ℝ) < (C : ℝ) := by
    exact_mod_cast hcard
  have hcompRaw :=
    mckayWormaldDSwitching_reverseClassFiber_card_le_initialChoices_sub_Y234 i
  have hcomp : V ≤ C * M₀ - U := by
    change V ≤ C * M₀ - U at hcompRaw
    exact hcompRaw
  have hU : U ≤ C * M₀ := by
    change (∑ q : P, Fintype.card
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2 q.1.1 z ∨
          mckayWormaldDSwitchingReverseY3 q.1.1 z ∨
          mckayWormaldDSwitchingReverseY4 q.1.1 z}) ≤ Fintype.card P * M₀
    have hterm : ∀ q : P,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 q.1.1 z ∨
              mckayWormaldDSwitchingReverseY3 q.1.1 z ∨
              mckayWormaldDSwitchingReverseY4 q.1.1 z} ≤ M₀ := by
      intro q
      dsimp [M₀]
      exact (Fintype.card_subtype_le _).trans_eq
        (mckayWormaldDSwitchingReverseInitialChoice_card n d)
    exact (Finset.sum_le_sum (fun q hq => hterm q)).trans_eq (by simp)
  have hcompR :
      (V : ℝ) / (C : ℝ) ≤
        ((C * M₀ - U : ℕ) : ℝ) / (C : ℝ) := by
    apply (div_le_div_iff_of_pos_right hC).2
    exact_mod_cast hcomp
  rw [Nat.cast_sub hU] at hcompR
  have hrewrite :
      (((C * M₀ : ℕ) : ℝ) - (U : ℝ)) / (C : ℝ) =
        (M₀ : ℝ) - (U : ℝ) / (C : ℝ) := by
    rw [Nat.cast_mul, sub_div, mul_div_cancel_left₀ _ hC.ne']
  rw [hrewrite] at hcompR
  exact hcompR

/-- Upper bound on the class average of valid reverse labels from the `Y₄` lower bound:
`V / C ≤ M₂² - (4T - 4B - 8 (A / C) M₄ - 4R²)`. -/
theorem mckayWormaldDSwitching_reverseClassFiber_card_le_initialChoices_sub_Y4_normalized_signed
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (hzero : i.2.2.1 = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i))) :
    let C : ℕ := Fintype.card (mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i))
    let T : ℕ := 4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))
    let B : ℕ :=
      n * d * (d - 1) * (d * (d - 1)) +
        8 * (n * d * (d - 1)) * d ^ 2 +
        2 * (2 * i.1.1) * (d * (d - 1)) * (n * d * (d - 1)) +
        6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
        8 * (i.2.1.1 - 1) * (n * d * (d - 1))
    let A : ℕ := Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d)
    let M₄ : ℕ :=
      ∑ D : SimpleGraph (Fin n),
        Fintype.card (mckayWormaldDoubleLinkFiber
          (mckayWormaldClassIndexDoublePred i) D) *
          ∑ v : Fin n, D.degree v * (D.degree v - 1)
    let R : ℕ := 4 * (i.2.1.1 - 1) * (d - 2)
    let M₀ : ℕ := (n * d * (d - 1)) ^ 2
    let V : ℕ :=
      ∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
        Fintype.card {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingReversePredicate q.1.1 x}
    (V : ℝ) / (C : ℝ) ≤
      (M₀ : ℝ) -
        (4 * (T : ℝ) - 4 * (B : ℝ) -
          8 * ((A : ℝ) / (C : ℝ)) * (M₄ : ℝ) -
          4 * (R : ℝ) ^ 2) := by
  dsimp only
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let C : ℕ := Fintype.card P
  let T : ℕ := 4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))
  let B : ℕ :=
    n * d * (d - 1) * (d * (d - 1)) +
      8 * (n * d * (d - 1)) * d ^ 2 +
      2 * (2 * i.1.1) * (d * (d - 1)) * (n * d * (d - 1)) +
      6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
      8 * (i.2.1.1 - 1) * (n * d * (d - 1))
  let A : ℕ := Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d)
  let M₄ : ℕ :=
    ∑ D : SimpleGraph (Fin n),
      Fintype.card (mckayWormaldDoubleLinkFiber
        (mckayWormaldClassIndexDoublePred i) D) *
        ∑ v : Fin n, D.degree v * (D.degree v - 1)
  let R : ℕ := 4 * (i.2.1.1 - 1) * (d - 2)
  let M₀ : ℕ := (n * d * (d - 1)) ^ 2
  let V : ℕ := ∑ q : P,
    Fintype.card {x : mckayWormaldDSwitchingLabel n d //
      mckayWormaldDSwitchingReversePredicate q.1.1 x}
  let S : ℕ := ∑ q : P,
    Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY4 q.1.1 z}
  change (V : ℝ) / (C : ℝ) ≤
    (M₀ : ℝ) -
      (4 * (T : ℝ) - 4 * (B : ℝ) -
        8 * ((A : ℝ) / (C : ℝ)) * (M₄ : ℝ) -
        4 * (R : ℝ) ^ 2)
  have hC : (0 : ℝ) < (C : ℝ) := by
    exact_mod_cast hcard
  have hcompRaw :=
    mckayWormaldDSwitching_reverseClassFiber_card_le_initialChoices_sub_Y4 i
  have hcomp : V ≤ C * M₀ - S := by
    change V ≤ C * M₀ - S at hcompRaw
    exact hcompRaw
  have hYterm : ∀ q : P,
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY4 q.1.1 z} ≤ M₀ := by
    intro q
    dsimp [M₀]
    calc
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY4 q.1.1 z} ≤
          Fintype.card (mckayWormaldDSwitchingReverseInitialChoice n d) :=
        Fintype.card_subtype_le _
      _ = (n * d * (d - 1)) ^ 2 :=
        mckayWormaldDSwitchingReverseInitialChoice_card n d
  have hS : S ≤ C * M₀ := by
    change (∑ q : P, Fintype.card
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY4 q.1.1 z}) ≤ Fintype.card P * M₀
    apply (Finset.sum_le_sum (fun q hq => hYterm q)).trans
    simp
  have hcompR :
      (V : ℝ) / (C : ℝ) ≤
        ((C * M₀ - S : ℕ) : ℝ) / (C : ℝ) := by
    apply (div_le_div_iff_of_pos_right hC).2
    exact_mod_cast hcomp
  rw [Nat.cast_sub hS] at hcompR
  have hrewrite :
      (((C * M₀ : ℕ) : ℝ) - (S : ℝ)) / (C : ℝ) =
        (M₀ : ℝ) - (S : ℝ) / (C : ℝ) := by
    rw [Nat.cast_mul, sub_div, mul_div_cancel_left₀ _ hC.ne']
  rw [hrewrite] at hcompR
  have hsignedRaw :=
    mckayWormaldDSwitching_reverseY4_classAggregate_ge_target_sub_y1_sub_intersection_normalized_signed
      i hloop hzero hcard
  have hsigned :
      4 * (T : ℝ) - 4 * (B : ℝ) -
          8 * ((A : ℝ) / (C : ℝ)) * (M₄ : ℝ) -
          4 * (R : ℝ) ^ 2 ≤ (S : ℝ) / (C : ℝ) := by
    dsimp only at hsignedRaw
    change 4 * (T : ℝ) - 4 * (B : ℝ) -
        8 * ((A : ℝ) / (C : ℝ)) * (M₄ : ℝ) -
        4 * (R : ℝ) ^ 2 ≤ (S : ℝ) / (C : ℝ) at hsignedRaw
    exact hsignedRaw
  have hsub :
      (M₀ : ℝ) - (S : ℝ) / (C : ℝ) ≤
        (M₀ : ℝ) -
          (4 * (T : ℝ) - 4 * (B : ℝ) -
            8 * ((A : ℝ) / (C : ℝ)) * (M₄ : ℝ) -
            4 * (R : ℝ) ^ 2) := by
    exact sub_le_sub_left hsigned _
  exact hcompR.trans hsub

/-- A bound on the factorial moment controls the ordered-pair correction `8 (A / C) M₄` in the
signed `Y₄` bound. -/
theorem mckayWormaldDSwitching_reverseY4_factorial_correction_le_of_endpoint
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hn : 0 < n) (hd : 4 ≤ d)
    (hM₄ :
      (∑ D : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDoubleLinkFiber
            (mckayWormaldClassIndexDoublePred i) D) *
            ∑ v : Fin n, D.degree v * (D.degree v - 1) : ℕ) /
          (Fintype.card (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ) ≤
        192 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) *
            ((d : ℝ) - 2) * ((d : ℝ) - 3)) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ 2) :
    8 * ((Fintype.card
        (mckayWormaldDSwitchingOrderedSameCellPair n d) : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) : ℝ) *
        (∑ D : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDoubleLinkFiber
            (mckayWormaldClassIndexDoublePred i) D) *
            ∑ v : Fin n, D.degree v * (D.degree v - 1) : ℕ) ≤
      1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
        ((d : ℝ) - 2) * ((d : ℝ) - 3) := by
  have h :=
    mckayWormaldLemma35_factorial_correction_le_of_normalized_endpoint
      (n := n) (d := d) (δ := i.2.1.1 - 1)
      (C := Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)))
      (M₄ := ∑ D : SimpleGraph (Fin n),
        Fintype.card (mckayWormaldDoubleLinkFiber
          (mckayWormaldClassIndexDoublePred i) D) *
          ∑ v : Fin n, D.degree v * (D.degree v - 1))
      hn hd hM₄
  rw [mckayWormaldDSwitchingOrderedSameCellPair_card]
  exact h

/-- For `d(n) = o(√n)` and all large `n`, the correction `8 (A / C) M₄` is at most
`1536 (δ-1)² (d-2)(d-3)` for every class index with no loops, no triple links and
`δ ≤ mckayWormaldN2 n (d n)`.  The weighted fixed-`D` moment bound is transported back through the
partition of the class into double-link fibers. -/
theorem mckayWormaldSelectors_eventually_reverseY4_factorial_correction_le
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        let C : ℕ := Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i))
        let A : ℕ := Fintype.card
          (mckayWormaldDSwitchingOrderedSameCellPair n (d n))
        let M₄ : ℕ :=
          ∑ D : SimpleGraph (Fin n),
            Fintype.card (mckayWormaldDoubleLinkFiber
              (mckayWormaldClassIndexDoublePred i) D) *
              ∑ v : Fin n, D.degree v * (D.degree v - 1)
        8 * ((A : ℝ) / (C : ℝ)) * (M₄ : ℝ) ≤
          1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
            ((d n : ℝ) - 2) * ((d n : ℝ) - 3) := by
  have hfactor :=
    mckayWormaldSelectors_eventually_normalizedDoubleLinkDegreeFactorial_sum_le_of_adjacentRatio
      d hd hpar hdegree
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  filter_upwards [hfactor, hrect, hd, eventually_gt_atTop (0 : ℕ)] with
    n hfactor hrect hdn hn
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  intro i hi hiell hit
  dsimp only
  have hpred :
      ((mckayWormaldClassIndexDoublePred i).2.1.1 : ℕ) ≤
        mckayWormaldN2 n (d n) := by
    simp only [mckayWormaldClassIndexDoublePred]
    omega
  have hpredell :
      ((mckayWormaldClassIndexDoublePred i).1.1 : ℕ) = 0 := by
    simpa [mckayWormaldClassIndexDoublePred] using hiell
  have hpredtriple :
      ((mckayWormaldClassIndexDoublePred i).2.2.1 : ℕ) = 0 := by
    simpa [mckayWormaldClassIndexDoublePred] using hit
  have hclassFixed :
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT 0
            (i.2.1.1 - 1) 0)) := by
    exact hclasses 0 (by omega) (i.2.1.1 - 1) (by omega) 0 (by omega)
  have hindex :
      mckayWormaldFixedRectangleClassIndex hL hD hT 0
          (i.2.1.1 - 1) 0 =
        mckayWormaldClassIndexDoublePred i := by
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldFixedRectangleClassIndex,
        mckayWormaldClassIndexDoublePred, hiell]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex,
          mckayWormaldClassIndexDoublePred,
          Nat.min_eq_left
            (show i.2.1.1 - 1 ≤ mckayWormaldN2 n (d n) by omega)]
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex,
          mckayWormaldClassIndexDoublePred, hit]
  have hclass :
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) := by
    rw [← hindex]
    exact hclassFixed
  have hMweighted := hfactor (mckayWormaldClassIndexDoublePred i)
    hpred hpredell hpredtriple
  dsimp only at hMweighted
  have hmoment :=
    mckayWormaldConfigurationClass_doubleLinkDegreeFactorial_sum_eq_fiber_sum
      (mckayWormaldClassIndexDoublePred i)
  have hmomentR := congrArg (fun x : ℕ => (x : ℝ)) hmoment
  have hnorm :=
    mckayWormaldConfigurationClass_normalizedDoubleLinkDegreeFactorial_sum_eq_fiber_weighted
      (mckayWormaldClassIndexDoublePred i) hclass
  have hM₄ :
      (((∑ D : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDoubleLinkFiber
            (mckayWormaldClassIndexDoublePred i) D) *
            ∑ v : Fin n, D.degree v * (D.degree v - 1) : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ)) ≤
        192 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
          ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) *
            ((d n : ℝ) - 2) * ((d n : ℝ) - 3)) /
          ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)) ^ 2 := by
    calc
      (((∑ D : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDoubleLinkFiber
            (mckayWormaldClassIndexDoublePred i) D) *
            ∑ v : Fin n, D.degree v * (D.degree v - 1) : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ)) =
          (((∑ p : mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i),
            ∑ v : Fin n,
              mckayWormaldDoubleLinkCellDegree p.1.1 v *
                (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1) : ℕ) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexDoublePred i)) : ℝ)) := by
        rw [hmomentR]
      _ = ∑ D : SimpleGraph (Fin n),
          ((Fintype.card (mckayWormaldDoubleLinkFiber
            (mckayWormaldClassIndexDoublePred i) D) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexDoublePred i)) : ℝ)) *
            ((∑ v : Fin n, D.degree v * (D.degree v - 1) : ℕ) : ℝ) := hnorm
      _ ≤ _ := hMweighted
  have hcorrection :=
    mckayWormaldDSwitching_reverseY4_factorial_correction_le_of_endpoint
      i (by exact_mod_cast hn) hdn hM₄
  calc
    8 * (((Fintype.card
        (mckayWormaldDSwitchingOrderedSameCellPair n (d n)) : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) : ℝ)) *
        (∑ D : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDoubleLinkFiber
            (mckayWormaldClassIndexDoublePred i) D) *
            ∑ v : Fin n, D.degree v * (D.degree v - 1) : ℕ) =
      8 * ((Fintype.card
        (mckayWormaldDSwitchingOrderedSameCellPair n (d n)) : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) : ℝ) *
        (∑ D : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDoubleLinkFiber
            (mckayWormaldClassIndexDoublePred i) D) *
            ∑ v : Fin n, D.degree v * (D.degree v - 1) : ℕ) := by ring
    _ ≤ 1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
        ((d n : ℝ) - 2) * ((d n : ℝ) - 3) := hcorrection

/-- For `d(n) = o(√n)` and all large `n`, the upper bound on the class average of valid reverse
labels with the factorial correction replaced by `1536 (δ-1)² (d-2)(d-3)`. -/
theorem mckayWormaldSelectors_eventually_reverseClassFiber_card_le_initialChoices_sub_Y4_normalized_signed_of_factorial
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        let C : ℕ := Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i))
        let T : ℕ := 4 * (i.2.1.1 - 1) * (d n - 2) *
          (n * d n * (d n - 1))
        let B : ℕ :=
          n * d n * (d n - 1) * (d n * (d n - 1)) +
            8 * (n * d n * (d n - 1)) * (d n) ^ 2 +
            2 * (2 * i.1.1) * (d n * (d n - 1)) *
              (n * d n * (d n - 1)) +
            6 * (2 * i.1.1) * (d n) * (n * d n * (d n - 1)) +
            8 * (i.2.1.1 - 1) *
              (n * d n * (d n - 1))
        let R : ℕ := 4 * (i.2.1.1 - 1) * (d n - 2)
        let M₀ : ℕ := (n * d n * (d n - 1)) ^ 2
        let V : ℕ :=
          ∑ q : mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i),
            Fintype.card {x : mckayWormaldDSwitchingLabel n (d n) //
              mckayWormaldDSwitchingReversePredicate q.1.1 x}
        (V : ℝ) / (C : ℝ) ≤
          (M₀ : ℝ) -
            (4 * (T : ℝ) - 4 * (B : ℝ) -
              1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
                ((d n : ℝ) - 2) * ((d n : ℝ) - 3) -
              4 * (R : ℝ) ^ 2) := by
  have hcorrection :=
    mckayWormaldSelectors_eventually_reverseY4_factorial_correction_le
      d hd hpar hdegree
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  filter_upwards [hcorrection, hrect] with n hcorrection hrect
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  intro i hi hiell hit
  dsimp only
  let C : ℕ := Fintype.card (mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i))
  let T : ℕ := 4 * (i.2.1.1 - 1) * (d n - 2) *
    (n * d n * (d n - 1))
  let B : ℕ :=
    n * d n * (d n - 1) * (d n * (d n - 1)) +
      8 * (n * d n * (d n - 1)) * (d n) ^ 2 +
      2 * (2 * i.1.1) * (d n * (d n - 1)) *
        (n * d n * (d n - 1)) +
      6 * (2 * i.1.1) * (d n) * (n * d n * (d n - 1)) +
      8 * (i.2.1.1 - 1) *
        (n * d n * (d n - 1))
  let A : ℕ := Fintype.card
    (mckayWormaldDSwitchingOrderedSameCellPair n (d n))
  let M₄ : ℕ :=
    ∑ D : SimpleGraph (Fin n),
      Fintype.card (mckayWormaldDoubleLinkFiber
        (mckayWormaldClassIndexDoublePred i) D) *
        ∑ v : Fin n, D.degree v * (D.degree v - 1)
  let R : ℕ := 4 * (i.2.1.1 - 1) * (d n - 2)
  let M₀ : ℕ := (n * d n * (d n - 1)) ^ 2
  let V : ℕ :=
    ∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
      Fintype.card {x : mckayWormaldDSwitchingLabel n (d n) //
        mckayWormaldDSwitchingReversePredicate q.1.1 x}
  have hpred :
      ((mckayWormaldClassIndexDoublePred i).2.1.1 : ℕ) ≤
        mckayWormaldN2 n (d n) := by
    simp only [mckayWormaldClassIndexDoublePred]
    omega
  have hpredell :
      ((mckayWormaldClassIndexDoublePred i).1.1 : ℕ) = 0 := by
    simpa [mckayWormaldClassIndexDoublePred] using hiell
  have hpredtriple :
      ((mckayWormaldClassIndexDoublePred i).2.2.1 : ℕ) = 0 := by
    simpa [mckayWormaldClassIndexDoublePred] using hit
  have hclassFixed :
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT 0
            (i.2.1.1 - 1) 0)) := by
    exact hclasses 0 (by omega) (i.2.1.1 - 1) (by omega) 0 (by omega)
  have hindex :
      mckayWormaldFixedRectangleClassIndex hL hD hT 0
          (i.2.1.1 - 1) 0 =
        mckayWormaldClassIndexDoublePred i := by
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldFixedRectangleClassIndex,
        mckayWormaldClassIndexDoublePred, hiell]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex,
          mckayWormaldClassIndexDoublePred,
          Nat.min_eq_left
            (show i.2.1.1 - 1 ≤ mckayWormaldN2 n (d n) by omega)]
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex,
          mckayWormaldClassIndexDoublePred, hit]
  have hclass :
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) := by
    rw [← hindex]
    exact hclassFixed
  have hupper :=
    mckayWormaldDSwitching_reverseClassFiber_card_le_initialChoices_sub_Y4_normalized_signed
      i hiell hit hclass
  dsimp only at hupper
  change (V : ℝ) / (C : ℝ) ≤
    (M₀ : ℝ) -
      (4 * (T : ℝ) - 4 * (B : ℝ) -
        8 * ((A : ℝ) / (C : ℝ)) * (M₄ : ℝ) -
        4 * (R : ℝ) ^ 2) at hupper
  have hcorr := hcorrection i hi hiell hit
  dsimp only at hcorr
  change 8 * ((A : ℝ) / (C : ℝ)) * (M₄ : ℝ) ≤
    1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
      ((d n : ℝ) - 2) * ((d n : ℝ) - 3) at hcorr
  change (V : ℝ) / (C : ℝ) ≤
    (M₀ : ℝ) -
      (4 * (T : ℝ) - 4 * (B : ℝ) -
        1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
          ((d n : ℝ) - 2) * ((d n : ℝ) - 3) -
        4 * (R : ℝ) ^ 2)
  linarith

/-- For `d(n) = o(√n)` and all large `n`, the averaged forward endpoint is positive on every
nonempty class with no loops, no triple links and `0 < δ ≤ mckayWormaldN2 n (d n)`.  This is the
positive denominator needed for the class-ratio identity. -/
theorem mckayWormaldSelectors_eventually_cleanAveragedForwardEndpoint_pos_of_simpleRegularGraph
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        0 < (i.2.1.1 : ℕ) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        0 < mckayWormaldDSwitching_cleanAveragedForwardEndpoint i := by
  have hAevent :=
    mckayWormaldSelectors_eventually_cleanAveragedForwardEndpoint_pos
      d hd hpar hdegree
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  filter_upwards [hAevent, hrect] with n hAevent hrect
  rcases hAevent with ⟨hLA, hDA, hTA, hAclasses⟩
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  intro i hi hpos hiell hit
  have hclassFixed :
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT 0
            i.2.1.1 0)) := by
    exact hclasses 0 (by omega) i.2.1.1 hi 0 (by omega)
  have hproofL : hLA = hL := Subsingleton.elim _ _
  have hproofD : hDA = hD := Subsingleton.elim _ _
  have hproofT : hTA = hT := Subsingleton.elim _ _
  have hfixedEq :
      mckayWormaldFixedRectangleClassIndex hLA hDA hTA 0 i.2.1.1 0 =
        mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0 := by
    rw [hproofL, hproofD, hproofT]
  have hclassA :
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hLA hDA hTA 0
            i.2.1.1 0)) := by
    rw [hfixedEq]
    exact hclassFixed
  have hAfix := hAclasses i.2.1.1 hi hpos hclassA
  have hindexA :
      mckayWormaldFixedRectangleClassIndex hLA hDA hTA 0 i.2.1.1 0 = i := by
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldFixedRectangleClassIndex, hiell]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hi]
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, hit]
  rw [← hindexA]
  exact hAfix

/-- Upper bound on the adjacent class ratio for fixed `n`: the upper bound on valid reverse labels,
divided by the averaged forward endpoint per class member, through the exact forward/reverse
class-ratio identity. -/
theorem mckayWormaldDSwitching_cleanAdjacentClass_ratio_le_sharpY4_signed
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.1.1)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hpred : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)))
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0)
    (hA : 0 < mckayWormaldDSwitching_cleanAveragedForwardEndpoint i) :
    let C : ℕ := Fintype.card (mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i))
    let T : ℕ := 4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))
    let B : ℕ :=
      n * d * (d - 1) * (d * (d - 1)) +
        8 * (n * d * (d - 1)) * d ^ 2 +
        2 * (2 * i.1.1) * (d * (d - 1)) * (n * d * (d - 1)) +
        6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
        8 * (i.2.1.1 - 1) * (n * d * (d - 1))
    let A : ℕ := Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d)
    let M₄ : ℕ :=
      ∑ D : SimpleGraph (Fin n),
        Fintype.card (mckayWormaldDoubleLinkFiber
          (mckayWormaldClassIndexDoublePred i) D) *
          ∑ v : Fin n, D.degree v * (D.degree v - 1)
    let R : ℕ := 4 * (i.2.1.1 - 1) * (d - 2)
    let M₀ : ℕ := (n * d * (d - 1)) ^ 2
    ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) : ℝ)) ≤
      ((M₀ : ℝ) -
        (4 * (T : ℝ) - 4 * (B : ℝ) -
          8 * ((A : ℝ) / (C : ℝ)) * (M₄ : ℝ) -
          4 * (R : ℝ) ^ 2)) /
        ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) := by
  dsimp only
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let C : ℕ := Fintype.card P
  let T : ℕ := 4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))
  let B : ℕ :=
    n * d * (d - 1) * (d * (d - 1)) +
      8 * (n * d * (d - 1)) * d ^ 2 +
      2 * (2 * i.1.1) * (d * (d - 1)) * (n * d * (d - 1)) +
      6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
      8 * (i.2.1.1 - 1) * (n * d * (d - 1))
  let A : ℕ := Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d)
  let M₄ : ℕ :=
    ∑ D : SimpleGraph (Fin n),
      Fintype.card (mckayWormaldDoubleLinkFiber
        (mckayWormaldClassIndexDoublePred i) D) *
        ∑ v : Fin n, D.degree v * (D.degree v - 1)
  let R : ℕ := 4 * (i.2.1.1 - 1) * (d - 2)
  let M₀ : ℕ := (n * d * (d - 1)) ^ 2
  let V : ℕ := ∑ q : P,
    Fintype.card {x : mckayWormaldDSwitchingLabel n d //
      mckayWormaldDSwitchingReversePredicate q.1.1 x}
  let F : ℕ := ∑ p : mckayWormaldConfigurationClass i,
    Fintype.card {x : mckayWormaldDSwitchingLabel n d //
      mckayWormaldDSwitchingForwardPredicate p.1.1 x}
  let A₀ : ℕ := mckayWormaldDSwitching_cleanAveragedForwardEndpoint i
  let U : ℝ :=
    (M₀ : ℝ) -
      (4 * (T : ℝ) - 4 * (B : ℝ) -
        8 * ((A : ℝ) / (C : ℝ)) * (M₄ : ℝ) -
        4 * (R : ℝ) ^ 2)
  change ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
      (C : ℝ)) ≤ U /
        ((A₀ : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ))
  have hCi : (0 : ℝ) <
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    exact_mod_cast hcard
  have hCp : (0 : ℝ) < (C : ℝ) := by
    exact_mod_cast hpred
  have hA₀ : 0 < A₀ := by
    simpa [A₀] using hA
  have hforward : A₀ ≤ F := by
    simpa [A₀, F, mckayWormaldDSwitching_cleanAveragedForwardEndpoint] using
      (mckayWormaldDSwitching_cleanForwardValidLabelAggregate_ge_averaged
        i hloop htriple)
  have hFnat : 0 < F := lt_of_lt_of_le hA₀ hforward
  have hFpos : (0 : ℝ) <
      (F : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    exact div_pos (by exact_mod_cast hFnat) hCi
  have hApos : (0 : ℝ) <
      (A₀ : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    exact div_pos (by exact_mod_cast hA₀) hCi
  have hforwardR :
      (A₀ : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤
        (F : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    apply (div_le_div_iff_of_pos_right hCi).2
    exact_mod_cast hforward
  have hupperRaw :=
    mckayWormaldDSwitching_reverseClassFiber_card_le_initialChoices_sub_Y4_normalized_signed
      i hloop htriple hpred
  have hupper : (V : ℝ) / (C : ℝ) ≤ U := by
    dsimp only at hupperRaw
    change (V : ℝ) / (C : ℝ) ≤ U at hupperRaw
    exact hupperRaw
  have hU : 0 ≤ U := by
    have hV : (0 : ℝ) ≤ (V : ℝ) / (C : ℝ) :=
      div_nonneg (by exact_mod_cast (Nat.zero_le V)) (le_of_lt hCp)
    exact hV.trans hupper
  have hstep1 :
      ((V : ℝ) / (C : ℝ)) /
          ((F : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) ≤
        U /
          ((F : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) := by
    exact (div_le_div_iff_of_pos_right hFpos).2 hupper
  have hstep2 :
      U /
          ((F : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) ≤
        U /
          ((A₀ : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) :=
    div_le_div_of_nonneg_left hU hApos hforwardR
  have hratio := mckayWormaldDSwitching_classRatio_eq_reverseAverage_div_forwardAverage
    i hi hcard hpred hFnat
  rw [hratio]
  exact hstep1.trans hstep2

/-- The proposition that the class average `V / C` of valid reverse labels is at most
`M₂² - (4T - 4B - 1536 (δ-1)² (d-2)(d-3) - 4R²)`: the upper reverse-average bound of Lemma 4.4
with the factorial correction already estimated. -/
def mckayWormaldSelectorSharpY4ReverseAverageUpperBound
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : Prop :=
  let C : ℕ := Fintype.card (mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i))
  let T : ℕ := 4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))
  let B : ℕ :=
    n * d * (d - 1) * (d * (d - 1)) +
      8 * (n * d * (d - 1)) * d ^ 2 +
      2 * (2 * i.1.1) * (d * (d - 1)) * (n * d * (d - 1)) +
      6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
      8 * (i.2.1.1 - 1) * (n * d * (d - 1))
  let R : ℕ := 4 * (i.2.1.1 - 1) * (d - 2)
  let M₀ : ℕ := (n * d * (d - 1)) ^ 2
  let V : ℕ := ∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
    Fintype.card {x : mckayWormaldDSwitchingLabel n d //
      mckayWormaldDSwitchingReversePredicate q.1.1 x}
  (V : ℝ) / (C : ℝ) ≤
    (M₀ : ℝ) -
      (4 * (T : ℝ) - 4 * (B : ℝ) -
        1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
          ((d : ℝ) - 2) * ((d : ℝ) - 3) -
        4 * (R : ℝ) ^ 2)

/-- The proposition that the adjacent class ratio `|C_i| / C` is at most
`(M₂² - (4T - 4B - 1536 (δ-1)² (d-2)(d-3) - 4R²)) / (F / |C_i|)`, where `F` is the averaged forward
endpoint.  It is stated as a definition so that the finite step
`mckayWormaldDSwitching_cleanAdjacentClass_ratio_le_sharpY4_signed_of_reverseAverageUpperBound`
can be proved separately from the eventual statement. -/
def mckayWormaldSelectorSharpY4RatioUpperBound
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : Prop :=
  let C : ℕ := Fintype.card (mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i))
  let T : ℕ := 4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))
  let B : ℕ :=
    n * d * (d - 1) * (d * (d - 1)) +
      8 * (n * d * (d - 1)) * d ^ 2 +
      2 * (2 * i.1.1) * (d * (d - 1)) * (n * d * (d - 1)) +
      6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
      8 * (i.2.1.1 - 1) * (n * d * (d - 1))
  let R : ℕ := 4 * (i.2.1.1 - 1) * (d - 2)
  let M₀ : ℕ := (n * d * (d - 1)) ^ 2
  ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) / (C : ℝ)) ≤
    ((M₀ : ℝ) -
      (4 * (T : ℝ) - 4 * (B : ℝ) -
        1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
          ((d : ℝ) - 2) * ((d : ℝ) - 3) -
        4 * (R : ℝ) ^ 2)) /
      ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ))

/-- For fixed `n`, `mckayWormaldSelectorSharpY4ReverseAverageUpperBound` implies
`mckayWormaldSelectorSharpY4RatioUpperBound`, by the exact class-ratio identity. -/
theorem mckayWormaldDSwitching_cleanAdjacentClass_ratio_le_sharpY4_signed_of_reverseAverageUpperBound
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.1.1)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hpred : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)))
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0)
    (hA : 0 < mckayWormaldDSwitching_cleanAveragedForwardEndpoint i)
    (hupper : @mckayWormaldSelectorSharpY4ReverseAverageUpperBound n d i) :
    @mckayWormaldSelectorSharpY4RatioUpperBound n d i := by
  dsimp [mckayWormaldSelectorSharpY4RatioUpperBound]
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let C : ℕ := Fintype.card P
  let T : ℕ := 4 * (i.2.1.1 - 1) * (d - 2) *
    (n * d * (d - 1))
  let B : ℕ :=
    n * d * (d - 1) * (d * (d - 1)) +
      8 * (n * d * (d - 1)) * d ^ 2 +
      2 * (2 * i.1.1) * (d * (d - 1)) *
        (n * d * (d - 1)) +
      6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
      8 * (i.2.1.1 - 1) *
        (n * d * (d - 1))
  let R : ℕ := 4 * (i.2.1.1 - 1) * (d - 2)
  let M₀ : ℕ := (n * d * (d - 1)) ^ 2
  let V : ℕ := ∑ q : P,
    Fintype.card {x : mckayWormaldDSwitchingLabel n d //
      mckayWormaldDSwitchingReversePredicate q.1.1 x}
  let F : ℕ := ∑ p : mckayWormaldConfigurationClass i,
    Fintype.card {x : mckayWormaldDSwitchingLabel n d //
      mckayWormaldDSwitchingForwardPredicate p.1.1 x}
  let A₀ : ℕ := mckayWormaldDSwitching_cleanAveragedForwardEndpoint i
  let U : ℝ :=
    (M₀ : ℝ) -
      (4 * (T : ℝ) - 4 * (B : ℝ) -
        1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
          ((d : ℝ) - 2) * ((d : ℝ) - 3) -
        4 * (R : ℝ) ^ 2)
  change ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
      (C : ℝ)) ≤ U /
        ((A₀ : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ))
  have hCi : (0 : ℝ) <
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    exact_mod_cast hcard
  have hCp : (0 : ℝ) < (C : ℝ) := by
    exact_mod_cast hpred
  have hA₀ : 0 < A₀ := by
    simpa [A₀] using hA
  have hforward : A₀ ≤ F := by
    simpa [A₀, F, mckayWormaldDSwitching_cleanAveragedForwardEndpoint] using
      (mckayWormaldDSwitching_cleanForwardValidLabelAggregate_ge_averaged
        i hloop htriple)
  have hFnat : 0 < F := lt_of_lt_of_le hA₀ hforward
  have hFpos : (0 : ℝ) <
      (F : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    exact div_pos (by exact_mod_cast hFnat) hCi
  have hApos : (0 : ℝ) <
      (A₀ : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    exact div_pos (by exact_mod_cast hA₀) hCi
  have hforwardR :
      (A₀ : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤
        (F : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    apply (div_le_div_iff_of_pos_right hCi).2
    exact_mod_cast hforward
  dsimp [mckayWormaldSelectorSharpY4ReverseAverageUpperBound] at hupper
  change (V : ℝ) / (C : ℝ) ≤ U at hupper
  have hU : 0 ≤ U := by
    have hV : (0 : ℝ) ≤ (V : ℝ) / (C : ℝ) :=
      div_nonneg (by exact_mod_cast (Nat.zero_le V)) (le_of_lt hCp)
    exact hV.trans hupper
  have hstep1 :
      ((V : ℝ) / (C : ℝ)) /
          ((F : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) ≤
        U /
          ((F : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) := by
    exact (div_le_div_iff_of_pos_right hFpos).2 hupper
  have hstep2 :
      U /
          ((F : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) ≤
        U /
          ((A₀ : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) :=
    div_le_div_of_nonneg_left hU hApos hforwardR
  have hratio := mckayWormaldDSwitching_classRatio_eq_reverseAverage_div_forwardAverage
    i hi hcard hpred hFnat
  rw [hratio]
  exact hstep1.trans hstep2

/-- Upper bound on the adjacent class ratio for all large `n`: when `d(n) ≥ 4`, `n d(n)` is even
and `d(n) = o(√n)`, `mckayWormaldSelectorSharpY4RatioUpperBound` holds for every class index with
no loops, no triple links and `0 < δ ≤ mckayWormaldN2 n (d n)`. -/
theorem mckayWormaldSelectors_eventually_cleanAdjacentClass_ratio_le_sharpY4_signed_of_factorial
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        0 < (i.2.1.1 : ℕ) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        @mckayWormaldSelectorSharpY4RatioUpperBound n (d n) i := by
  have hupperEvent :=
    mckayWormaldSelectors_eventually_reverseClassFiber_card_le_initialChoices_sub_Y4_normalized_signed_of_factorial
      d hd hpar hdegree
  have hforwardEvent :=
    mckayWormaldSelectors_eventually_cleanAveragedForwardEndpoint_pos_of_simpleRegularGraph
      d hd hpar hdegree
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  filter_upwards [hupperEvent, hforwardEvent, hrect] with
    n hupperEvent hforwardEvent hrect
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  intro i hi hpos hiell hit
  have hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i) := by
    have hclassFixed :
        0 < Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0
              i.2.1.1 0)) := by
      exact hclasses 0 (by omega) i.2.1.1 hi 0 (by omega)
    have hindex :
        mckayWormaldFixedRectangleClassIndex hL hD hT 0
            i.2.1.1 0 = i := by
      apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, hiell]
      · apply Prod.ext
        · apply Fin.ext
          simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hi]
        · apply Fin.ext
          simp [mckayWormaldFixedRectangleClassIndex, hit]
    rw [← hindex]
    exact hclassFixed
  have hpred :
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) := by
    have hpredBound :
        ((mckayWormaldClassIndexDoublePred i).2.1.1 : ℕ) ≤
          mckayWormaldN2 n (d n) := by
      simp only [mckayWormaldClassIndexDoublePred]
      omega
    have hpredell :
        ((mckayWormaldClassIndexDoublePred i).1.1 : ℕ) = 0 := by
      simpa [mckayWormaldClassIndexDoublePred] using hiell
    have hpredtriple :
        ((mckayWormaldClassIndexDoublePred i).2.2.1 : ℕ) = 0 := by
      simpa [mckayWormaldClassIndexDoublePred] using hit
    have hclassFixed :
        0 < Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0
              (i.2.1.1 - 1) 0)) := by
      exact hclasses 0 (by omega) (i.2.1.1 - 1) (by omega) 0 (by omega)
    have hindex :
        mckayWormaldFixedRectangleClassIndex hL hD hT 0
            (i.2.1.1 - 1) 0 =
          mckayWormaldClassIndexDoublePred i := by
      apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex,
          mckayWormaldClassIndexDoublePred, hiell]
      · apply Prod.ext
        · apply Fin.ext
          simp [mckayWormaldFixedRectangleClassIndex,
            mckayWormaldClassIndexDoublePred,
            Nat.min_eq_left
              (show i.2.1.1 - 1 ≤ mckayWormaldN2 n (d n) by omega)]
        · apply Fin.ext
          simp [mckayWormaldFixedRectangleClassIndex,
            mckayWormaldClassIndexDoublePred, hit]
    rw [← hindex]
    exact hclassFixed
  have hA : 0 < mckayWormaldDSwitching_cleanAveragedForwardEndpoint i :=
    hforwardEvent i hi hpos hiell hit
  have hupper : @mckayWormaldSelectorSharpY4ReverseAverageUpperBound n (d n) i :=
    hupperEvent i hi hiell hit
  exact mckayWormaldDSwitching_cleanAdjacentClass_ratio_le_sharpY4_signed_of_reverseAverageUpperBound
    i hpos hcard hpred hiell hit hA hupper

/-- In a class with no loops and no triple links, every pairing satisfies
`2 (∑_v c_v (c_v - 1) + 2δ) ≤ 4δd`, where `c_v` is the double-link degree of cell `v`.  This lets
the factorial correction be treated as a signed real correction. -/
theorem mckayWormaldDSwitching_cleanAveragedFactorial_sub_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    ∀ p : mckayWormaldConfigurationClass i,
      2 * ((∑ v : Fin n,
          mckayWormaldDoubleLinkCellDegree p.1.1 v *
            (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1)) +
          2 * i.2.1.1) ≤
        4 * i.2.1.1 * d := by
  intro p
  have hlp : mckayWormaldLoopPairCount p.1.1 = 0 := by
    calc
      mckayWormaldLoopPairCount p.1.1 = i.1.1 :=
        mckayWormaldConfigurationClass_loopCount_eq i p
      _ = 0 := hloop
  have htp : mckayWormaldTripleLinkCount p.1.1 = 0 := by
    calc
      mckayWormaldTripleLinkCount p.1.1 = i.2.2.1 :=
        mckayWormaldConfigurationClass_tripleLinkCount_eq i p
      _ = 0 := htriple
  have hdegree : ∀ v : Fin n,
      2 * mckayWormaldDoubleLinkCellDegree p.1.1 v ≤ d := by
    intro v
    have hclean :=
      mckayWormald_cleanSingleLinkCellDegree_add_two_mul_doubleLinkCellDegree_eq
        p.1.2 hlp htp v
    omega
  have hsum :
      ∑ v : Fin n, mckayWormaldDoubleLinkCellDegree p.1.1 v =
        2 * i.2.1.1 := by
    rw [mckayWormaldDoubleLinkCellDegree_sum_eq_two_mul_count,
      mckayWormaldConfigurationClass_doubleLinkCount_eq i p]
  have hfact :
      (∑ v : Fin n,
        mckayWormaldDoubleLinkCellDegree p.1.1 v *
          (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1)) ≤
        2 * i.2.1.1 * (d - 1) := by
    calc
      (∑ v : Fin n,
          mckayWormaldDoubleLinkCellDegree p.1.1 v *
            (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1)) ≤
          ∑ v : Fin n,
            mckayWormaldDoubleLinkCellDegree p.1.1 v * (d - 1) := by
        apply Finset.sum_le_sum
        intro v hv
        apply Nat.mul_le_mul_left
        have hdeg_le :
            mckayWormaldDoubleLinkCellDegree p.1.1 v ≤ d := by
          exact le_trans
            (Nat.le_mul_of_pos_left
              (mckayWormaldDoubleLinkCellDegree p.1.1 v)
              (by decide : 0 < 2))
            (hdegree v)
        exact Nat.sub_le_sub_right hdeg_le 1
      _ = (∑ v : Fin n,
            mckayWormaldDoubleLinkCellDegree p.1.1 v) * (d - 1) := by
        rw [Finset.sum_mul]
      _ = 2 * i.2.1.1 * (d - 1) := by rw [hsum]
  by_cases hδ : i.2.1.1 = 0
  · simp [hδ] at hfact ⊢
    omega
  · have hdpos : 0 < d := by
      by_contra hd0
      have hd0' : d = 0 := Nat.eq_zero_of_not_pos hd0
      have hdegzero : ∀ v : Fin n,
          mckayWormaldDoubleLinkCellDegree p.1.1 v = 0 := by
        intro v
        have := hdegree v
        omega
      have hsumzero : ∑ v : Fin n,
          mckayWormaldDoubleLinkCellDegree p.1.1 v = 0 := by
        simp [hdegzero]
      omega
    calc
      2 * ((∑ v : Fin n,
          mckayWormaldDoubleLinkCellDegree p.1.1 v *
            (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1)) +
          2 * i.2.1.1) ≤
          2 * (2 * i.2.1.1 * (d - 1) + 2 * i.2.1.1) := by
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hfact _)
      _ = 4 * i.2.1.1 * (d - 1) + 4 * i.2.1.1 := by ring
      _ = 4 * i.2.1.1 * ((d - 1) + 1) := by ring
      _ = 4 * i.2.1.1 * d := by
        rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hdpos))]

/-- The averaged forward endpoint per class member equals the signed factorial-moment expression
used on the forward side of Lemma 4.4. -/
theorem mckayWormaldDSwitching_cleanAveragedForwardEndpoint_div_card_eq_factorialMoment
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hA : 0 < mckayWormaldDSwitching_cleanAveragedForwardEndpoint i) :
    (((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℕ) : ℝ) /
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) =
      4 * (i.2.1.1 : ℝ) *
          (((n * d - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) -
        11 * (4 * (i.2.1.1 : ℝ)) * (d : ℝ) *
          (((n * d - 4 * i.2.1.1 : ℕ) : ℕ) : ℝ) -
        4 * (d : ℝ) * (n * d : ℝ) *
          (4 * (i.2.1.1 : ℝ) * (d : ℝ) -
            2 * ((↑(∑ p : mckayWormaldConfigurationClass i,
              ∑ v : Fin n,
                mckayWormaldDoubleLinkCellDegree p.1.1 v *
                  (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1)) : ℝ) /
                (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) +
              2 * (i.2.1.1 : ℝ))) := by
  have hnonneg :=
    mckayWormaldDSwitching_cleanAveragedFactorial_sub_le i hloop htriple
  have hC : (0 : ℝ) <
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    exact_mod_cast hcard
  have hCne :
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≠ 0 :=
    ne_of_gt hC
  have hA' := hA
  rw [mckayWormaldDSwitching_cleanAveragedForwardEndpoint_eq_factorialMoment i] at hA'
  have hle := Nat.le_of_lt (Nat.sub_pos_iff_lt.mp hA')
  have hcastEq := congrArg (fun x : ℕ => (x : ℝ))
    (mckayWormaldDSwitching_cleanAveragedForwardEndpoint_eq_factorialMoment i)
  rw [Nat.cast_sub hle, Nat.cast_add] at hcastEq
  have hsum_cast :
      ∀ {α : Type} [Fintype α] (a b e q : ℕ) (F : α → ℕ),
        (∀ p, 2 * (F p + q) ≤ a) →
        (↑(∑ p : α, (4 * ((a - 2 * (F p + q)) * b * e) : ℕ)) : ℝ) =
          4 * (b : ℝ) * (e : ℝ) *
            ((a : ℝ) * (Fintype.card α : ℝ) -
              2 * (↑(∑ p : α, F p) : ℝ) -
              (Fintype.card α : ℝ) * (2 * (q : ℝ))) := by
    intro α inst a b e q F h
    have hcast :
        (↑(∑ p : α, (4 * ((a - 2 * (F p + q)) * b * e) : ℕ)) : ℝ) =
          ∑ p : α, (4 : ℝ) *
            ((a : ℝ) - 2 * ((F p + q : ℕ) : ℝ)) *
            (b : ℝ) * (e : ℝ) := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (h p)]
      push_cast
      ring
    calc
      (↑(∑ p : α, (4 * ((a - 2 * (F p + q)) * b * e) : ℕ)) : ℝ) =
          ∑ p : α, (4 : ℝ) *
            ((a : ℝ) - 2 * ((F p + q : ℕ) : ℝ)) *
            (b : ℝ) * (e : ℝ) := hcast
      _ = ∑ p : α, (4 * (b : ℝ) * (e : ℝ)) *
            ((a : ℝ) - 2 * ((F p + q : ℕ) : ℝ)) := by
        apply Finset.sum_congr rfl
        intro p hp
        ring
      _ = 4 * (b : ℝ) * (e : ℝ) *
          (∑ p : α, ((a : ℝ) - 2 * ((F p + q : ℕ) : ℝ))) := by
        rw [Finset.mul_sum]
      _ = 4 * (b : ℝ) * (e : ℝ) *
          ((a : ℝ) * (Fintype.card α : ℝ) -
            2 * (↑(∑ p : α, F p) : ℝ) -
            (Fintype.card α : ℝ) * (2 * (q : ℝ))) := by
        rw [Finset.sum_sub_distrib]
        rw [Finset.sum_const]
        rw [← Finset.mul_sum]
        simp_rw [Nat.cast_add]
        rw [Finset.sum_add_distrib]
        rw [Finset.sum_const]
        simp only [nsmul_eq_mul, Nat.cast_sum]
        have hcard : (Finset.univ : Finset α).card = Fintype.card α := rfl
        rw [hcard]
        ring
  have hfactor :=
    hsum_cast
      (α := mckayWormaldConfigurationClass i)
      (a := 4 * i.2.1.1 * d)
      (b := d)
      (e := n * d)
      (q := 2 * i.2.1.1)
      (F := fun p : mckayWormaldConfigurationClass i =>
        ∑ v : Fin n,
          mckayWormaldDoubleLinkCellDegree p.1.1 v *
            (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1))
      hnonneg
  apply (div_eq_iff hCne).2
  rw [hcastEq, hfactor]
  push_cast
  field_simp [hCne]
  ring

/-- The two-sided bracket of Lemma 4.4 on the adjacent class ratio for fixed `n`: the signed
lower bound `mckayWormaldDSwitching_cleanReverseEndpointSigned` and the upper bound from the
reverse `Y₄` estimate. -/
theorem mckayWormaldDSwitching_cleanAdjacentClass_ratio_bracket_sharpY4_signed
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.1.1)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hpred : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)))
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0)
    (hforward : 0 < 4 * i.2.1.1 *
      (n * d - 4 * i.2.1.1) ^ 2)
    (hA : 0 < mckayWormaldDSwitching_cleanAveragedForwardEndpoint i)
    (hres : 4 * i.2.1.1 < n * d)
    (hnum :
      (n * d * (d - 1) : ℕ) ^ 2 ≥
        n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          3 * (n * d * (d - 1)) * d ^ 3 +
          2 * (4 * (i.2.1.1 - 1)) * d * (n * d * (d - 1)) +
          16 * (i.2.1.1 - 1) * (d - 2) *
            (n * d * (d - 1))) :
    mckayWormaldDSwitching_cleanReverseEndpointSigned n d i.2.1.1 ≤
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ) ∧
      let C : ℕ := Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i))
      let T : ℕ := 4 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))
      let B : ℕ :=
        n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          2 * (2 * i.1.1) * (d * (d - 1)) * (n * d * (d - 1)) +
          6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
          8 * (i.2.1.1 - 1) * (n * d * (d - 1))
      let A : ℕ := Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d)
      let M₄ : ℕ :=
        ∑ D : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDoubleLinkFiber
            (mckayWormaldClassIndexDoublePred i) D) *
            ∑ v : Fin n, D.degree v * (D.degree v - 1)
      let R : ℕ := 4 * (i.2.1.1 - 1) * (d - 2)
      let M₀ : ℕ := (n * d * (d - 1)) ^ 2
      ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ)) ≤
        ((M₀ : ℝ) -
          (4 * (T : ℝ) - 4 * (B : ℝ) -
            8 * ((A : ℝ) / (C : ℝ)) * (M₄ : ℝ) -
            4 * (R : ℝ) ^ 2)) /
          ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) := by
  constructor
  · exact mckayWormaldDSwitching_cleanAdjacentClass_ratio_ge_sharpY4_signed
      i hi hloop htriple hpred hforward hres hnum
  · exact mckayWormaldDSwitching_cleanAdjacentClass_ratio_le_sharpY4_signed
      i hi hcard hpred hloop htriple hA

/-- If `d ≥ 4`, `δ ≤ N₂` and `n ≥ 10240 (N₂ + d + 2)`, the numerator hypothesis `hnum` of
`mckayWormaldDSwitching_cleanAdjacentClass_ratio_bracket_sharpY4_signed` holds.  Each term is
bounded against the common scale before multiplying by the class size. -/
theorem mckayWormald_cleanAdjacentClass_ratio_hnum_of_selector_budget
    {n d delta N2 : ℕ}
    (hd : 4 ≤ d)
    (hscale : 10240 * (N2 + d + 2) ≤ n)
    (hdelta : delta ≤ N2) :
    (n * d * (d - 1) : ℕ) ^ 2 ≥
      n * d * (d - 1) * (d * (d - 1)) +
        8 * (n * d * (d - 1)) * d ^ 2 +
        3 * (n * d * (d - 1)) * d ^ 3 +
        2 * (4 * (delta - 1)) * d * (n * d * (d - 1)) +
        16 * (delta - 1) * (d - 2) * (n * d * (d - 1)) := by
  let S : ℕ := N2 + d + 2
  let base : ℕ := S * d * (d - 1)
  have hSpos : 1 ≤ S := by
    dsimp [S]
    omega
  have hSdelta : delta - 1 ≤ S := by
    dsimp [S]
    omega
  have hdm1 : 1 ≤ d - 1 := by omega
  have hdm2 : d - 2 ≤ d := by omega
  have hterm1 : d * (d - 1) ≤ base := by
    dsimp [base]
    have h := Nat.mul_le_mul_right (d * (d - 1)) hSpos
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  have hterm2 : d ^ 2 ≤ base := by
    dsimp [base]
    have h1 : d * d ≤ S * d := Nat.mul_le_mul_right d
      (by dsimp [S]; omega)
    have h2 : S * d ≤ S * d * (d - 1) := by
      simpa using Nat.mul_le_mul_left (S * d) hdm1
    simpa [pow_two] using h1.trans h2
  have hterm3 : d ^ 3 ≤ base := by
    dsimp [base]
    let x : ℕ := d - 2
    have hd_eq : d = x + 2 := by
      dsimp [x]
      omega
    have hd1_eq : d - 1 = x + 1 := by
      dsimp [x]
      omega
    have hleft : d + 2 = x + 4 := by omega
    have hpoly_eq : (d + 2) * (d - 1) = d * d + (d - 2) := by
      calc
        (d + 2) * (d - 1) = (x + 4) * (x + 1) := by rw [hleft, hd1_eq]
        _ = (x + 2) * (x + 2) + x := by ring
        _ = d * d + x := by rw [hd_eq]
        _ = d * d + (d - 2) := by rfl
    have hpoly : d * d ≤ (d + 2) * (d - 1) := by
      rw [hpoly_eq]
      omega
    have hS : d + 2 ≤ S := by dsimp [S]; omega
    have hprod : d * d ≤ S * (d - 1) :=
      hpoly.trans (Nat.mul_le_mul_right (d - 1) hS)
    have hprod' : d * d * d ≤ S * (d - 1) * d :=
      Nat.mul_le_mul_right d hprod
    simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hprod'
  have hterm4 : (delta - 1) * d ≤ base := by
    have h1 : (delta - 1) * d ≤ S * d :=
      Nat.mul_le_mul_right d hSdelta
    have h2 : S * d ≤ base := by
      dsimp [base]
      simpa using Nat.mul_le_mul_left (S * d) hdm1
    exact h1.trans h2
  have hterm5 : (delta - 1) * (d - 2) ≤ base := by
    have hprod : (delta - 1) * (d - 2) ≤ S * d :=
      Nat.mul_le_mul hSdelta hdm2
    have h2 : S * d ≤ base := by
      dsimp [base]
      simpa using Nat.mul_le_mul_left (S * d) hdm1
    exact hprod.trans h2
  have hinner :
      d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
          2 * (4 * (delta - 1)) * d +
          16 * (delta - 1) * (d - 2) ≤
        36 * base := by
    calc
      d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
            2 * (4 * (delta - 1)) * d +
            16 * (delta - 1) * (d - 2) =
          d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
            8 * ((delta - 1) * d) +
            16 * ((delta - 1) * (d - 2)) := by ring
      _ ≤ base + 8 * base + 3 * base +
            8 * base + 16 * base := by
        exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.add_le_add hterm1 (Nat.mul_le_mul_left 8 hterm2))
          (Nat.mul_le_mul_left 3 hterm3))
          (Nat.mul_le_mul_left 8 hterm4))
          (Nat.mul_le_mul_left 16 hterm5)
      _ = 36 * base := by ring
  have hscale' :
      10240 * base ≤ n * d * (d - 1) := by
    dsimp [base, S]
    have hmul := Nat.mul_le_mul_right (d * (d - 1)) hscale
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hmul
  have hB :
      d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
          2 * (4 * (delta - 1)) * d +
          16 * (delta - 1) * (d - 2) ≤
        n * d * (d - 1) :=
    hinner.trans ((Nat.mul_le_mul_right base (by omega)).trans hscale')
  let A : ℕ := n * d * (d - 1)
  have hmul := Nat.mul_le_mul_left A hB
  change A ^ 2 ≥
    A * (d * (d - 1)) + 8 * A * d ^ 2 + 3 * A * d ^ 3 +
      2 * (4 * (delta - 1)) * d * A +
      16 * (delta - 1) * (d - 2) * A
  calc
    A * (d * (d - 1)) + 8 * A * d ^ 2 + 3 * A * d ^ 3 +
          2 * (4 * (delta - 1)) * d * A +
          16 * (delta - 1) * (d - 2) * A =
        A * (d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
          2 * (4 * (delta - 1)) * d +
          16 * (delta - 1) * (d - 2)) := by ring
    _ ≤ A * A := hmul
    _ = A ^ 2 := by ring

set_option maxHeartbeats 2400000 in
/-- Lower bound on the adjacent class ratio for all large `n`: when `d(n) ≥ 4`, `n d(n)` is even
and `d(n) = o(√n)`, every class index with no loops, no triple links and
`0 < δ ≤ mckayWormaldN2 n (d n)` satisfies
`mckayWormaldDSwitching_cleanReverseEndpointSigned n (d n) δ ≤ |C_i| / |C_{i'}|`.  The proof
supplies the class positivity and size hypotheses of the finite bracket. -/
theorem mckayWormaldSelectors_eventually_cleanAdjacentClass_ratio_ge_sharpY4_signed
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        0 < (i.2.1.1 : ℕ) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        mckayWormaldDSwitching_cleanReverseEndpointSigned n (d n) i.2.1.1 ≤
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldClassIndexDoublePred i)) : ℝ) := by
  have hscale :=
    mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  have hforward :=
    mckayWormaldSelectors_eventually_cleanAveragedForwardEndpoint_pos_of_simpleRegularGraph
      d hd hpar hdegree
  filter_upwards [hscale, hrect, hforward, hd] with
    n hscale hrect hforward hdn
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  intro i hi hpos hiell hit
  have hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i) := by
    have hclassFixed :
        0 < Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0
              i.2.1.1 0)) := by
      exact hclasses 0 (by omega) i.2.1.1 hi 0 (by omega)
    have hindex :
        mckayWormaldFixedRectangleClassIndex hL hD hT 0
            i.2.1.1 0 = i := by
      apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, hiell]
      · apply Prod.ext
        · apply Fin.ext
          simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hi]
        · apply Fin.ext
          simp [mckayWormaldFixedRectangleClassIndex, hit]
    rw [← hindex]
    exact hclassFixed
  have hpred :
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) := by
    have hpredBound :
        ((mckayWormaldClassIndexDoublePred i).2.1.1 : ℕ) ≤
          mckayWormaldN2 n (d n) := by
      simp only [mckayWormaldClassIndexDoublePred]
      omega
    have hpredell :
        ((mckayWormaldClassIndexDoublePred i).1.1 : ℕ) = 0 := by
      simpa [mckayWormaldClassIndexDoublePred] using hiell
    have hpredtriple :
        ((mckayWormaldClassIndexDoublePred i).2.2.1 : ℕ) = 0 := by
      simpa [mckayWormaldClassIndexDoublePred] using hit
    have hclassFixed :
        0 < Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0
              (i.2.1.1 - 1) 0)) := by
      exact hclasses 0 (by omega) (i.2.1.1 - 1) (by omega) 0 (by omega)
    have hindex :
        mckayWormaldFixedRectangleClassIndex hL hD hT 0
            (i.2.1.1 - 1) 0 =
          mckayWormaldClassIndexDoublePred i := by
      apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex,
          mckayWormaldClassIndexDoublePred, hiell]
      · apply Prod.ext
        · apply Fin.ext
          simp [mckayWormaldFixedRectangleClassIndex,
            mckayWormaldClassIndexDoublePred,
            Nat.min_eq_left
              (show i.2.1.1 - 1 ≤ mckayWormaldN2 n (d n) by omega)]
        · apply Fin.ext
          simp [mckayWormaldFixedRectangleClassIndex,
            mckayWormaldClassIndexDoublePred, hit]
    rw [← hindex]
    exact hclassFixed
  have hA : 0 < mckayWormaldDSwitching_cleanAveragedForwardEndpoint i :=
    hforward i hi hpos hiell hit
  have hres : 4 * i.2.1.1 < n * d n := by
    have hdelta_n : 4 * i.2.1.1 < n := by omega
    have hnd : n ≤ n * d n := by
      calc
        n = n * 1 := by omega
        _ ≤ n * d n := Nat.mul_le_mul_left n (by omega)
    exact lt_of_lt_of_le hdelta_n hnd
  have hforwardPos : 0 < 4 * i.2.1.1 *
      (n * d n - 4 * i.2.1.1) ^ 2 := by
    have hdiff : 0 < n * d n - 4 * i.2.1.1 := by omega
    positivity
  have hnum :=
    mckayWormald_cleanAdjacentClass_ratio_hnum_of_selector_budget
      hdn hscale hi
  exact mckayWormaldDSwitching_cleanAdjacentClass_ratio_ge_sharpY4_signed
    i hpos hiell hit hpred hforwardPos hres hnum

end

end
end Games.FeigeKilian
