import Games.FeigeKilian.McKayWormald.Truncation.Rectangle

/-!
# McKay--Wormald: lower bound on the probability of a truncated pairing

The probability that a uniform pairing is truncated (at most one loop per vertex and at most
three links between two vertices) equals the simplicity probability times the sum of the class
ratios `|𝒞(ℓ, δ, t)| / |𝒞(0, 0, 0)|` over the rectangle `ℓ ≤ L`, `δ ≤ D`, `t ≤ T`, plus the
probability of a truncated pairing outside the rectangle. This file combines that decomposition
with the lower bound `mckayWormaldFixedRectangleLowerExpTail` on the rectangle sum, dropping the
nonnegative outside term.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

set_option maxHeartbeats 2400000 in
/-- Under the residual, nonemptiness and correction-size hypotheses on the rectangle
`ℓ ≤ L`, `δ ≤ D`, `t ≤ T`, the probability that a uniform pairing of `Fin n × Fin d` is truncated
is at least `simplePairingProbability n d · mckayWormaldFixedRectangleLowerExpTail n d L D T`.
This is the lower counterpart of the corresponding upper bound. -/
theorem mckayWormaldTruncatedCarrier_probability_ge_simple_mul_lowerExpTail
    {n d L D T : ℕ}
    (hzero : 0 < Fintype.card
      (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d)))
    (hd : 3 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hcard : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)))
    (hRmin : 0 < n * d - 2 * L - 4 * D - 6 * T)
    (huniform_loop :
      0 ≤ 1 -
        4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
          ((n * d - 2 * L - 4 * D - 6 * T : ℕ) : ℝ))
    (huniform_double :
      0 ≤ 1 -
        2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
          4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
          (((d : ℝ) - 1) *
            ((n * d - 2 * L - 4 * D - 6 * T : ℕ) : ℝ)))
    (huniform_triple :
      0 ≤ 1 -
        2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
          16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
          (((d : ℝ) - 1) * ((d : ℝ) - 2) *
            ((n * d - 2 * L - 4 * D - 6 * T : ℕ) : ℝ)))
    (hrect : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      mckayWormaldLSwitchingCollisionCoefficient d <
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        n * d ≤ 2 *
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
          mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        mckayWormaldDSwitchingCollisionCoefficient d <
          mckayWormaldDSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        n * d ≤ 2 *
          mckayWormaldDSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        2 * mckayWormaldDSwitchingCollisionCoefficient d ≤
          mckayWormaldDSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        mckayWormaldTSwitchingCollisionCoefficient d <
          mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c) ∧
        n * d ≤ 2 *
          mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c))
    (hlower_loop : ∀ j < L,
      0 ≤ 1 -
        4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
          (mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT (j + 1) 0 0) : ℝ))
    (hlower_double : ∀ a ≤ L, ∀ j < D,
      0 ≤ 1 -
        2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
          4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
          (((d : ℝ) - 1) *
            (mckayWormaldDSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT a (j + 1) 0) : ℝ)))
    (hlower_triple : ∀ a ≤ L, ∀ b ≤ D, ∀ j < T,
      0 ≤ 1 -
        2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
          16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
          (((d : ℝ) - 1) * ((d : ℝ) - 2) *
            (mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT a b (j + 1)) : ℝ)))
    (hcorrection_loop :
      0 ≤ 1 -
        (∑ _ ∈ Finset.range L,
          4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
            ((n * d - 2 * L - 4 * D - 6 * T : ℕ) : ℝ)))
    (hcorrection_double :
      0 ≤ 1 -
        (∑ _ ∈ Finset.range D,
          2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
            4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
            (((d : ℝ) - 1) *
              ((n * d - 2 * L - 4 * D - 6 * T : ℕ) : ℝ))))
    (hcorrection_triple :
      0 ≤ 1 -
        (∑ _ ∈ Finset.range T,
          2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
            16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
            (((d : ℝ) - 1) * ((d : ℝ) - 2) *
              ((n * d - 2 * L - 4 * D - 6 * T : ℕ) : ℝ))))
    (hscale_loop :
      (((d : ℝ) - 1) / 2) / ((L + 2 : ℕ) : ℝ) ≤ 1 / 2)
    (hscale_double :
      (((d : ℝ) - 1) ^ 2 / 4) / ((D + 2 : ℕ) : ℝ) ≤ 1 / 2)
    (hscale_triple :
      (((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
        (12 * ((n * d : ℕ) : ℝ))) / ((T + 2 : ℕ) : ℝ) ≤ 1 / 2) :
    simplePairingProbability n d *
        mckayWormaldFixedRectangleLowerExpTail n d L D T ≤
      (Fintype.card (mckayWormaldTruncatedCarrier n d) : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
  let rectangleMass : ℝ :=
    ∑ t ∈ Finset.range (T + 1),
      ∑ delta ∈ Finset.range (D + 1),
        ∑ ell ∈ Finset.range (L + 1),
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)
  let outsideMass : ℝ :=
    (Fintype.card
      {p : mckayWormaldTruncatedCarrier n d //
        mckayWormaldTruncatedOutsideRectangleEvent
          (L := L) (D := D) (T := T) p} : ℝ) /
      (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)
  have hdecomp :
      (Fintype.card (mckayWormaldTruncatedCarrier n d) : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) =
        simplePairingProbability n d * rectangleMass + outsideMass := by
    dsimp only [rectangleMass, outsideMass]
    exact
      mckayWormaldTruncatedCarrier_probability_eq_fixedRectangle_class_ratio_sum_add_outside
        (n := n) (d := d) (L := L) (D := D) (T := T) hzero hL hD hT
  have hrectangle :
      mckayWormaldFixedRectangleLowerExpTail n d L D T ≤ rectangleMass := by
    dsimp only [rectangleMass]
    exact
      mckayWormald_fixedRectangle_class_ratio_sum_ge_exp_sub_three_tails
        (n := n) (d := d) (L := L) (D := D) (T := T)
        hd hL hD hT hcard hRmin huniform_loop huniform_double huniform_triple hrect
        hlower_loop hlower_double hlower_triple hcorrection_loop
        hcorrection_double hcorrection_triple hscale_loop hscale_double hscale_triple
  have hsimple : 0 ≤ simplePairingProbability n d := by
    unfold simplePairingProbability
    positivity
  have houtside : 0 ≤ outsideMass := by
    dsimp only [outsideMass]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc
    simplePairingProbability n d *
          mckayWormaldFixedRectangleLowerExpTail n d L D T ≤
        simplePairingProbability n d * rectangleMass :=
      mul_le_mul_of_nonneg_left hrectangle hsimple
    _ ≤ simplePairingProbability n d * rectangleMass + outsideMass :=
      le_add_of_nonneg_right houtside
    _ = (Fintype.card (mckayWormaldTruncatedCarrier n d) : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := hdecomp.symm

end
end
end Games.FeigeKilian
