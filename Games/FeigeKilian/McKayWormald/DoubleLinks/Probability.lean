import Games.FeigeKilian.McKayWormald.DoubleLinks.Factorial

/-!
# McKay–Wormald: the double-link tail probability

The probability that a pairing without triple links has more than `D` double links is at most the
probability `doubleLinkFamilyPairingProbability n d (D + 1)` that a uniformly random pairing
contains an ordered family of `D + 1` double links, since the first event is contained in the
second. Combined with the factorial bound for the second probability, this gives the bound
`(4 d²)^(D+1) / (D+1)!` for regular degree `d`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The fraction of pairings that have no triple link and more than `D` double links is at most
the probability that a random pairing contains an ordered family of `D + 1` double links. -/
theorem mckayWormaldNoTripleDoubleLinkTailProbability_le_doubleLinkFamilyPairingProbability
    {n d D : ℕ} :
    (Fintype.card
        {p : mckayWormaldNoTripleCarrier n d //
          mckayWormaldNoTripleDoubleLinkTailEvent (D := D) p} : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)
      ≤ doubleLinkFamilyPairingProbability n d (D + 1) := by
  let f :
      {p : mckayWormaldNoTripleCarrier n d //
        mckayWormaldNoTripleDoubleLinkTailEvent (D := D) p} →
      {p : FinitePairingOn (Fin n × Fin d) //
        rDoubleLinksInDistinctCells (r := D + 1) p} :=
    fun p =>
      ⟨p.1.1.1, by
        apply mckayWormaldNoTripleDoubleLinkTail_implies_rDoubleLinksInDistinctCells
        simpa [mckayWormaldNoTripleDoubleLinkTailEvent] using p.2⟩
  have hf : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    simpa [f] using congrArg Subtype.val hpq
  have hcard := Fintype.card_le_of_injective f hf
  have hcardR :
      (Fintype.card
          {p : mckayWormaldNoTripleCarrier n d //
            mckayWormaldNoTripleDoubleLinkTailEvent (D := D) p} : ℝ) ≤
        (Fintype.card
          {p : FinitePairingOn (Fin n × Fin d) //
            rDoubleLinksInDistinctCells (r := D + 1) p} : ℝ) := by
    exact_mod_cast hcard
  exact div_le_div_of_nonneg_right hcardR (Nat.cast_nonneg _)

/-- If `n d` is even, `0 < n`, `16 ≤ n d` and `8 (D + 1) ≤ n d`, the fraction of pairings that
have no triple link and more than `D` double links is at most `(4 d²)^(D+1) / (D+1)!`. -/
theorem mckayWormaldNoTripleDoubleLinkTailProbability_le_regular_scale
    {n d D : ℕ} (hparity : 2 ∣ n * d) (hn : 0 < n)
    (hlarge : 16 ≤ n * d) (hcount : 8 * (D + 1) ≤ n * d) :
    (Fintype.card
        {p : mckayWormaldNoTripleCarrier n d //
          mckayWormaldNoTripleDoubleLinkTailEvent (D := D) p} : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)
      ≤ (4 * (d : ℝ) ^ 2) ^ (D + 1) / ((D + 1).factorial : ℝ) := by
  exact (mckayWormaldNoTripleDoubleLinkTailProbability_le_doubleLinkFamilyPairingProbability
    (n := n) (d := d) (D := D)).trans
    (doubleLinkFamilyPairingProbability_le_factorial_regular_scale
      hparity hn hlarge hcount)

end
end
end Games.FeigeKilian
