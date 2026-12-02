import Games.FeigeKilian.McKayWormald.Truncation.NoTripleCoverage
import Games.FeigeKilian.McKayWormald.TripleLinks.Patterns

/-!
# McKay--Wormald: probability of a truncated pairing with no triple link

The pairings of `Fin n × Fin d` split into the truncated pairings with no triple link, the
non-truncated pairings, and the truncated pairings with a triple link. Dividing the cardinality
bound of `mckayWormaldExcludedCarrier_card_le_event_sum` by the number of pairings, this file
shows that a uniform pairing is truncated with no triple link with probability at least
`1 - (P(two loops at a vertex) + P(four parallel links) + P(three parallel links))`, and, with
the regular estimates of these three probabilities, at least
`1 - (4 d²/n + 16 d⁴/n² + 8 d³/n)`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The probability that a uniform pairing is not truncated, or is truncated with a triple link, is
at most the sum of the double-loop, quadruple-link and triple-link probabilities. -/
theorem mckayWormaldExcludedCarrier_probability_le_event_sum
    (n d : ℕ) (hparity : 2 ∣ n * d) :
    ((Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
        ¬ mckayWormaldTruncated p} : ℝ) +
      (Fintype.card {p : mckayWormaldTruncatedCarrier n d //
        mckayWormaldTripleLinkCount p.1 ≠ 0} : ℝ)) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
      doubleLoopPairingProbability n d +
        quadrupleLinkPairingProbability n d +
        tripleLinkPairingProbability n d := by
  have hcard := mckayWormaldExcludedCarrier_card_le_event_sum n d
  have hcardR :
      (Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
          ¬ mckayWormaldTruncated p} : ℝ) +
          (Fintype.card {p : mckayWormaldTruncatedCarrier n d //
            mckayWormaldTripleLinkCount p.1 ≠ 0} : ℝ) ≤
        (Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
            twoLoopsInCell p} : ℝ) +
          (Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
            fourParallelLinksInDistinctCells p} : ℝ) +
          (Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
            threeParallelLinksInDistinctCells p} : ℝ) := by
    exact_mod_cast hcard
  have hden : 0 < Fintype.card (FinitePairingOn (Fin n × Fin d)) := by
    let M : ℕ := n * d / 2
    have hα : Fintype.card (Fin n × Fin d) = 2 * M := by
      have hhalf : 2 * (n * d / 2) = n * d := by omega
      simpa [M] using hhalf.symm
    let e : Fin (2 * M) ≃ Fin n × Fin d := by
      apply Fintype.equivOfCardEq
      simpa using hα.symm
    rw [finitePairingOn_card_eq_doubleFactorial M e]
    positivity
  have hratio :
      ((Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
          ¬ mckayWormaldTruncated p} : ℝ) +
        (Fintype.card {p : mckayWormaldTruncatedCarrier n d //
          mckayWormaldTripleLinkCount p.1 ≠ 0} : ℝ)) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
        ((Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
            twoLoopsInCell p} : ℝ) +
          (Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
            fourParallelLinksInDistinctCells p} : ℝ) +
          (Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
            threeParallelLinksInDistinctCells p} : ℝ)) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) :=
    div_le_div_of_nonneg_right hcardR (by positivity)
  calc
    _ ≤
        ((Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
            twoLoopsInCell p} : ℝ) +
          (Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
            fourParallelLinksInDistinctCells p} : ℝ) +
          (Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
            threeParallelLinksInDistinctCells p} : ℝ)) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := hratio
    _ = doubleLoopPairingProbability n d +
        quadrupleLinkPairingProbability n d +
        tripleLinkPairingProbability n d := by
      simp [doubleLoopPairingProbability, quadrupleLinkPairingProbability,
        tripleLinkPairingProbability, add_div]

/-- A uniform pairing is truncated with no triple link with probability at least one minus the sum
of the double-loop, quadruple-link and triple-link probabilities. -/
theorem mckayWormaldNoTripleCarrier_probability_ge_one_sub_event_sum
    (n d : ℕ) (hparity : 2 ∣ n * d) :
    1 - (doubleLoopPairingProbability n d +
      quadrupleLinkPairingProbability n d +
      tripleLinkPairingProbability n d) ≤
      (Fintype.card (mckayWormaldNoTripleCarrier n d) : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
  have hpart := mckayWormaldNoTripleCarrier_card_partition n d
  have hpartR :
      (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) =
        (Fintype.card (mckayWormaldNoTripleCarrier n d) : ℝ) +
          (Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
            ¬ mckayWormaldTruncated p} : ℝ) +
          (Fintype.card {p : mckayWormaldTruncatedCarrier n d //
            mckayWormaldTripleLinkCount p.1 ≠ 0} : ℝ) := by
    exact_mod_cast hpart
  have hden : 0 < Fintype.card (FinitePairingOn (Fin n × Fin d)) := by
    let M : ℕ := n * d / 2
    have hα : Fintype.card (Fin n × Fin d) = 2 * M := by
      have hhalf : 2 * (n * d / 2) = n * d := by omega
      simpa [M] using hhalf.symm
    let e : Fin (2 * M) ≃ Fin n × Fin d := by
      apply Fintype.equivOfCardEq
      simpa using hα.symm
    rw [finitePairingOn_card_eq_doubleFactorial M e]
    positivity
  have hdenR :
      (0 : ℝ) < (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
    exact_mod_cast hden
  have hpartition_ratio :
      (1 : ℝ) =
        (Fintype.card (mckayWormaldNoTripleCarrier n d) : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) +
          ((Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
              ¬ mckayWormaldTruncated p} : ℝ) +
            (Fintype.card {p : mckayWormaldTruncatedCarrier n d //
              mckayWormaldTripleLinkCount p.1 ≠ 0} : ℝ)) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
    calc
      (1 : ℝ) =
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) :=
        (div_self (ne_of_gt hdenR)).symm
      _ =
          ((Fintype.card (mckayWormaldNoTripleCarrier n d) : ℝ) +
            (Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
              ¬ mckayWormaldTruncated p} : ℝ) +
            (Fintype.card {p : mckayWormaldTruncatedCarrier n d //
              mckayWormaldTripleLinkCount p.1 ≠ 0} : ℝ)) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
        rw [hpartR]
      _ =
          (Fintype.card (mckayWormaldNoTripleCarrier n d) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) +
            ((Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
                ¬ mckayWormaldTruncated p} : ℝ) +
              (Fintype.card {p : mckayWormaldTruncatedCarrier n d //
                mckayWormaldTripleLinkCount p.1 ≠ 0} : ℝ)) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
        ring
  have hexcl := mckayWormaldExcludedCarrier_probability_le_event_sum n d hparity
  calc
    1 - (doubleLoopPairingProbability n d +
        quadrupleLinkPairingProbability n d +
        tripleLinkPairingProbability n d) ≤
        1 -
          ((Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
              ¬ mckayWormaldTruncated p} : ℝ) +
            (Fintype.card {p : mckayWormaldTruncatedCarrier n d //
              mckayWormaldTripleLinkCount p.1 ≠ 0} : ℝ)) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
      linarith
    _ =
        (Fintype.card (mckayWormaldNoTripleCarrier n d) : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
      linarith

/-- If `2 ∣ n d`, `n > 0` and `16 ≤ n d`, a uniform pairing of `Fin n × Fin d` is truncated with no
triple link with probability at least `1 - (4 d²/n + 16 d⁴/n² + 8 d³/n)`. -/
theorem mckayWormaldNoTripleCarrier_probability_ge_regular_complement
    {n d : ℕ} (hparity : 2 ∣ n * d) (hn : 0 < n)
    (hlarge : 16 ≤ n * d) :
    1 - (4 * ((d : ℝ) ^ 2 / (n : ℝ)) +
      16 * ((d : ℝ) ^ 4 / (n : ℝ) ^ 2) +
      8 * ((d : ℝ) ^ 3 / (n : ℝ))) ≤
      (Fintype.card (mckayWormaldNoTripleCarrier n d) : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
  have hbase :=
    mckayWormaldNoTripleCarrier_probability_ge_one_sub_event_sum n d hparity
  have hloop := doubleLoopPairingProbability_le_regular_scale hparity hn hlarge
  have hquad := quadrupleLinkPairingProbability_le_regular_scale hparity hn hlarge
  have htriple := tripleLinkPairingProbability_le_regular_scale hparity hn hlarge
  linarith

end
end
end Games.FeigeKilian
