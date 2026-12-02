import Games.FeigeKilian.McKayWormald.Truncation.Rectangle
import Games.FeigeKilian.McKayWormald.DoubleLinks.Probability

/-!
# McKay--Wormald: the double-link tail on the truncated configurations

On the truncated configuration set `mckayWormaldTruncatedCarrier n d`, more than `D` double links
give an ordered family of `D + 1` double-link blocks (`rDoubleLinksInDistinctCells`). This bounds
the double-link tail on the truncated set by `doubleLinkFamilyPairingProbability n d (D + 1)`, with
no restriction on the number of triple links, and hence, when `n d` is even, `16 ≤ n d` and
`8 (D + 1) ≤ n d`, by `(4 d²)^(D+1) / (D+1)!`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- On a truncated configuration, more than `D` double links give an ordered family of `D + 1`
double-link blocks. -/
theorem mckayWormaldTruncatedDoubleLinkTail_implies_rDoubleLinksInDistinctCells
    {n d D : ℕ}
    {p : mckayWormaldTruncatedCarrier n d}
    (hD : mckayWormaldDoubleLinkCount p.1 > D) :
    rDoubleLinksInDistinctCells (r := D + 1) p.1 := by
  have hcard : D + 1 ≤ (mckayWormaldDoubleLinkFinset p.1).card := by
    unfold mckayWormaldDoubleLinkCount at hD
    omega
  have hevent : rDoubleCellPairs (r := D + 1) p.1 :=
    (rDoubleCellPairs_iff_card_le p.1).mpr hcard
  exact rDoubleCellPairs_implies_rDoubleLinksInDistinctCells hevent

set_option maxHeartbeats 800000 in
/-- The fraction of all pairings that are truncated configurations with more than `D` double
links is at most `doubleLinkFamilyPairingProbability n d (D + 1)`. -/
theorem mckayWormaldTruncatedDoubleLinkTailProbability_le_doubleLinkFamilyPairingProbability
    {n d D : ℕ} :
    (Fintype.card
        {p : mckayWormaldTruncatedCarrier n d //
          mckayWormaldTruncatedDoubleLinkTailEvent (D := D) p} : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
      doubleLinkFamilyPairingProbability n d (D + 1) := by
  let f :
      {p : mckayWormaldTruncatedCarrier n d //
        mckayWormaldTruncatedDoubleLinkTailEvent (D := D) p} →
      {p : FinitePairingOn (Fin n × Fin d) //
        rDoubleLinksInDistinctCells (r := D + 1) p} := fun p =>
    ⟨p.1.1, by
      apply mckayWormaldTruncatedDoubleLinkTail_implies_rDoubleLinksInDistinctCells
      simpa [mckayWormaldTruncatedDoubleLinkTailEvent] using p.2⟩
  have hf : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    apply Subtype.ext
    simpa [f] using congrArg Subtype.val hpq
  have hcard := Fintype.card_le_of_injective f hf
  have hcardR :
      (Fintype.card
          {p : mckayWormaldTruncatedCarrier n d //
            mckayWormaldTruncatedDoubleLinkTailEvent (D := D) p} : ℝ) ≤
        (Fintype.card
            {p : FinitePairingOn (Fin n × Fin d) //
              rDoubleLinksInDistinctCells (r := D + 1) p} : ℝ) := by
    exact_mod_cast hcard
  exact div_le_div_of_nonneg_right hcardR (Nat.cast_nonneg _)

/-- The fraction of all pairings that are truncated configurations with more than `D` double
links is at most `(4 d²)^(D+1) / (D+1)!`, when `n d` is even, `16 ≤ n d` and
`8 (D + 1) ≤ n d`. -/
theorem mckayWormaldTruncatedDoubleLinkTailProbability_le_regular_scale
    {n d D : ℕ} (hparity : 2 ∣ n * d) (hn : 0 < n)
    (hlarge : 16 ≤ n * d) (hcount : 8 * (D + 1) ≤ n * d) :
    (Fintype.card
        {p : mckayWormaldTruncatedCarrier n d //
          mckayWormaldTruncatedDoubleLinkTailEvent (D := D) p} : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
      (4 * (d : ℝ) ^ 2) ^ (D + 1) / ((D + 1).factorial : ℝ) := by
  exact
    (mckayWormaldTruncatedDoubleLinkTailProbability_le_doubleLinkFamilyPairingProbability
      (n := n) (d := d) (D := D)).trans
      (doubleLinkFamilyPairingProbability_le_factorial_regular_scale
        hparity hn hlarge hcount)

end
end
end Games.FeigeKilian
