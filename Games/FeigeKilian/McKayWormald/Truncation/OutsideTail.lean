import Games.FeigeKilian.McKayWormald.DoubleLinks.Probability

/-!
# McKay--Wormald: upper bound on the probability of a truncated pairing with no triple link

Among truncated pairings with no triple link, the event of more than `L` loops or more than `D`
double links has probability at most `(d - 1)^(L+1) / (L+1)! + (4 d²)^(D+1) / (D+1)!`. Combined
with the decomposition of the truncated pairings with no triple link into the rectangle
`ℓ ≤ L`, `δ ≤ D` and this outside event, an upper bound on the sum of the class ratios over the
rectangle gives an upper bound on the probability that a uniform pairing is truncated with no
triple link.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- If `2 ∣ n d`, `n > 0`, `16 ≤ n d`, `4 (L + 1) ≤ n d` and `8 (D + 1) ≤ n d`, the probability
that a uniform pairing is truncated with no triple link and has more than `L` loops or more than
`D` double links is at most `(d - 1)^(L+1) / (L+1)! + (4 d²)^(D+1) / (D+1)!`. -/
theorem mckayWormaldNoTripleOutsideProbability_le_regular_tail
    {n d L D : ℕ} (hparity : 2 ∣ n * d) (hn : 0 < n)
    (hlarge : 16 ≤ n * d) (hloop : 4 * (L + 1) ≤ n * d)
    (hdouble : 8 * (D + 1) ≤ n * d) :
    (Fintype.card
        {p : mckayWormaldNoTripleCarrier n d //
          mckayWormaldNoTripleOutsideEvent (L := L) (D := D) p} : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)
      ≤
        ((d : ℝ) - 1) ^ (L + 1) / ((L + 1).factorial : ℝ) +
          (4 * (d : ℝ) ^ 2) ^ (D + 1) / ((D + 1).factorial : ℝ) := by
  have hsplit := mckayWormaldNoTripleOutsideProbability_le_loop_add_double
    (n := n) (d := d) (L := L) (D := D)
  have hloop' := mckayWormaldNoTripleLoopTailProbability_le_regular_scale
    (n := n) (d := d) (L := L) hparity hn hlarge hloop
  have hdouble' := mckayWormaldNoTripleDoubleLinkTailProbability_le_regular_scale
    (n := n) (d := d) (D := D) hparity hn hlarge hdouble
  exact hsplit.trans (add_le_add hloop' hdouble')

set_option maxHeartbeats 2400000 in
/-- If the sum of the class ratios `|𝒞(ℓ, δ, 0)| / |𝒞(0, 0, 0)|` over `ℓ ≤ L`, `δ ≤ D` is at most
the given product of exponentials, then the probability that a uniform pairing is truncated with no
triple link is at most `simplePairingProbability n d` times that product plus the two regular tail
terms `(d - 1)^(L+1) / (L+1)! + (4 d²)^(D+1) / (D+1)!`. -/
theorem mckayWormaldNoTripleCarrier_probability_le_simplePairing_mul_clean_exp_add_regular_tail
    {n d L D : ℕ}
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hzero : 0 < Fintype.card
      (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d)))
    (hclean :
      (∑ δ ∈ Finset.range (D + 1),
        ∑ ell ∈ Finset.range (L + 1),
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldCleanClassIndex hL hD ell δ)) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldCleanClassIndex hL hD 0 0)) : ℝ)) ≤
        (Real.exp (((d : ℝ) - 1) ^ 2 / 4) *
          Real.exp ((D : ℝ) *
            (2 * (((6 * L + 12 * D +
              mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
              ((n * d - 2 * L - 4 * D : ℕ) : ℝ)))) *
        (Real.exp (((d : ℝ) - 1) / 2) *
          Real.exp ((L : ℝ) *
            (2 * (((2 * L + 4 * D +
              mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
              ((n * d - 2 * L - 4 * D : ℕ) : ℝ)))))
    (hparity : 2 ∣ n * d)
    (hn : 0 < n)
    (hlarge : 16 ≤ n * d)
    (hloop : 4 * (L + 1) ≤ n * d)
    (hdouble : 8 * (D + 1) ≤ n * d) :
    (Fintype.card (mckayWormaldNoTripleCarrier n d) : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
      simplePairingProbability n d *
          ((Real.exp (((d : ℝ) - 1) ^ 2 / 4) *
            Real.exp ((D : ℝ) *
              (2 * (((6 * L + 12 * D +
                mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
                ((n * d - 2 * L - 4 * D : ℕ) : ℝ)))) *
          (Real.exp (((d : ℝ) - 1) / 2) *
            Real.exp ((L : ℝ) *
              (2 * (((2 * L + 4 * D +
                mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
                ((n * d - 2 * L - 4 * D : ℕ) : ℝ))))) +
        ((d : ℝ) - 1) ^ (L + 1) / ((L + 1).factorial : ℝ) +
          (4 * (d : ℝ) ^ 2) ^ (D + 1) / ((D + 1).factorial : ℝ) := by
  have hnormalization :=
    mckayWormaldNoTripleCarrier_probability_eq_simplePairing_mul_clean_ratio_add_outside
      hL hD hzero
  have houtside :=
    mckayWormaldNoTripleOutsideProbability_le_regular_tail
      hparity hn hlarge hloop hdouble
  have hsimple_nonneg : 0 ≤ simplePairingProbability n d := by
    unfold simplePairingProbability
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hclean' := mul_le_mul_of_nonneg_left hclean hsimple_nonneg
  calc
    (Fintype.card (mckayWormaldNoTripleCarrier n d) : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) =
      simplePairingProbability n d *
          (∑ δ ∈ Finset.range (D + 1),
            ∑ ell ∈ Finset.range (L + 1),
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldCleanClassIndex hL hD ell δ)) : ℝ) /
                (Fintype.card
                  (mckayWormaldConfigurationClass
                    (mckayWormaldCleanClassIndex hL hD 0 0)) : ℝ)) +
        (Fintype.card
          {p : mckayWormaldNoTripleCarrier n d //
            mckayWormaldNoTripleOutsideEvent (L := L) (D := D) p} : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := hnormalization
    _ ≤
        simplePairingProbability n d *
            ((Real.exp (((d : ℝ) - 1) ^ 2 / 4) *
              Real.exp ((D : ℝ) *
                (2 * (((6 * L + 12 * D +
                  mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
                  ((n * d - 2 * L - 4 * D : ℕ) : ℝ)))) *
            (Real.exp (((d : ℝ) - 1) / 2) *
              Real.exp ((L : ℝ) *
                (2 * (((2 * L + 4 * D +
                  mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
                  ((n * d - 2 * L - 4 * D : ℕ) : ℝ))))) +
          (Fintype.card
            {p : mckayWormaldNoTripleCarrier n d //
              mckayWormaldNoTripleOutsideEvent (L := L) (D := D) p} : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
      exact add_le_add_left hclean' _
    _ ≤
        simplePairingProbability n d *
            ((Real.exp (((d : ℝ) - 1) ^ 2 / 4) *
              Real.exp ((D : ℝ) *
                (2 * (((6 * L + 12 * D +
                  mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
                  ((n * d - 2 * L - 4 * D : ℕ) : ℝ)))) *
            (Real.exp (((d : ℝ) - 1) / 2) *
              Real.exp ((L : ℝ) *
                (2 * (((2 * L + 4 * D +
                  mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
                  ((n * d - 2 * L - 4 * D : ℕ) : ℝ))))) +
          ((d : ℝ) - 1) ^ (L + 1) / ((L + 1).factorial : ℝ) +
            (4 * (d : ℝ) ^ 2) ^ (D + 1) / ((D + 1).factorial : ℝ) := by
      simpa [add_assoc] using
        (add_le_add_right houtside
          (simplePairingProbability n d *
            ((Real.exp (((d : ℝ) - 1) ^ 2 / 4) *
              Real.exp ((D : ℝ) *
                (2 * (((6 * L + 12 * D +
                  mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
                  ((n * d - 2 * L - 4 * D : ℕ) : ℝ)))) *
            (Real.exp (((d : ℝ) - 1) / 2) *
              Real.exp ((L : ℝ) *
                (2 * (((2 * L + 4 * D +
                  mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
                  ((n * d - 2 * L - 4 * D : ℕ) : ℝ)))))))

end
end
end Games.FeigeKilian
