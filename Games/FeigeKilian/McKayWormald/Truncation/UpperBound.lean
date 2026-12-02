import Games.FeigeKilian.McKayWormald.Loops.TruncatedProbability
import Games.FeigeKilian.McKayWormald.DoubleLinks.TruncatedProbability

/-!
# McKay--Wormald: upper bound on the probability of the truncated pairings

The truncated pairings split into the configuration classes `C_{ℓ,δ,t}` with `ℓ ≤ L`, `δ ≤ D`,
`t ≤ T` (a rectangle of class indices) and three tails: more than `L` loops, more than `D` double
links, or more than `T` triple links. Combining this decomposition with the exponential bound on
the class ratios over the rectangle, this file bounds the probability of the truncated pairings by
`simplePairingProbability n d` times an explicit product of exponentials, plus the three tail
probabilities. The switching conditions on the class indices of the rectangle remain hypotheses
of the bound.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The product of exponentials bounding the sum, over the rectangle `ℓ ≤ L`, `δ ≤ D`, `t ≤ T`,
of the class ratios `|C_{ℓ,δ,t}| / |C_{0,0,0}|`. Its three factors correspond to loops, double
links and triple links; the main terms are `exp((d - 1) / 2)`, `exp((d - 1)² / 4)` and
`exp((d - 1)² (d - 2)² / (12 M'))` with `M' = n d - 2L - 4D - 6T`, each multiplied by an error
factor coming from the switching collision coefficients. -/
def mckayWormaldFixedRectangleExpProduct (n d L D T : ℕ) : ℝ :=
  (Real.exp (((d : ℝ) - 1) / 2) *
    Real.exp ((L : ℝ) *
      (2 * (((2 * L + 4 * D +
        mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
        ((n * d - 2 * L - 4 * D - 6 * T : ℕ) : ℝ)))) *
  (Real.exp (((d : ℝ) - 1) ^ 2 / 4) *
    Real.exp ((D : ℝ) *
      (2 * (((6 * L + 12 * D +
        mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
        ((n * d - 2 * L - 4 * D - 6 * T : ℕ) : ℝ)))) *
  (Real.exp (((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
      (12 * ((n * d - 2 * L - 4 * D - 6 * T : ℕ) : ℝ))) *
    Real.exp ((T : ℝ) *
      (((((2 * (2 * L + 4 * D + 6 * T) +
        mckayWormaldTSwitchingCollisionCoefficient d) *
          (n * d - 2 * L - 4 * D - 6 * T) +
        (2 * L + 4 * D + 6 * T) ^ 2 : ℕ) : ℝ)) /
        (((n * d - 2 * L - 4 * D - 6 * T : ℕ) : ℝ) *
          (((n * d - 2 * L - 4 * D - 6 * T -
            mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ))))))

set_option maxHeartbeats 1800000 in
/-- Upper bound on the probability that a uniform pairing is truncated: at most
`simplePairingProbability n d * mckayWormaldFixedRectangleExpProduct n d L D T` plus the
probabilities of more than `L` loops, more than `D` double links and more than `T` triple links
among the truncated pairings. The hypothesis `hrect` gives the residual-size conditions of the
three switchings at every class index of the rectangle, `hzero` says that `C_{0,0,0}` is
nonempty, and `hC` says that the triple-link collision coefficient is smaller than
`n d - 2L - 4D - 6T`. -/
theorem mckayWormaldTruncatedCarrier_probability_le_fixedRectangle_exp_product_add_three_tails
    {n d L D T : ℕ}
    (hzero : 0 < Fintype.card
      (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d)))
    (hd : 3 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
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
    (hC : mckayWormaldTSwitchingCollisionCoefficient d <
      n * d - 2 * L - 4 * D - 6 * T) :
    (Fintype.card (mckayWormaldTruncatedCarrier n d) : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
      simplePairingProbability n d *
          mckayWormaldFixedRectangleExpProduct n d L D T +
        (Fintype.card
            {p : mckayWormaldTruncatedCarrier n d //
              mckayWormaldTruncatedLoopTailEvent (L := L) p} : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) +
        (Fintype.card
            {p : mckayWormaldTruncatedCarrier n d //
              mckayWormaldTruncatedDoubleLinkTailEvent (D := D) p} : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) +
        (Fintype.card
            {p : mckayWormaldTruncatedCarrier n d //
              mckayWormaldTruncatedTripleLinkTailEvent (T := T) p} : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
  have hdecomp :=
    mckayWormaldTruncatedCarrier_probability_eq_fixedRectangle_class_ratio_sum_add_outside
      (n := n) (d := d) (L := L) (D := D) (T := T) hzero hL hD hT
  have hrectangle :=
    mckayWormald_fixedRectangle_class_ratio_sum_le_exp_product
      (n := n) (d := d) (L := L) (D := D) (T := T)
      hd hL hD hT hrect hC
  have hsimple : 0 ≤ simplePairingProbability n d := by
    unfold simplePairingProbability
    positivity
  have hscaled :
      simplePairingProbability n d *
          (∑ t ∈ Finset.range (T + 1),
            ∑ delta ∈ Finset.range (D + 1),
              ∑ ell ∈ Finset.range (L + 1),
                (Fintype.card
                  (mckayWormaldConfigurationClass
                    (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
                  (Fintype.card
                    (mckayWormaldConfigurationClass
                      (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) ≤
        simplePairingProbability n d *
          mckayWormaldFixedRectangleExpProduct n d L D T := by
    apply mul_le_mul_of_nonneg_left hrectangle hsimple
  have houtside :=
    mckayWormaldTruncatedOutsideRectangleProbability_le_three_tails
      (n := n) (d := d) (L := L) (D := D) (T := T)
  calc
    (Fintype.card (mckayWormaldTruncatedCarrier n d) : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) =
        simplePairingProbability n d *
            (∑ t ∈ Finset.range (T + 1),
              ∑ delta ∈ Finset.range (D + 1),
                ∑ ell ∈ Finset.range (L + 1),
                  (Fintype.card
                    (mckayWormaldConfigurationClass
                      (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
                    (Fintype.card
                      (mckayWormaldConfigurationClass
                        (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) +
          (Fintype.card
              {p : mckayWormaldTruncatedCarrier n d //
                mckayWormaldTruncatedOutsideRectangleEvent
                  (L := L) (D := D) (T := T) p} : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := hdecomp
    _ ≤ simplePairingProbability n d *
            mckayWormaldFixedRectangleExpProduct n d L D T +
          (Fintype.card
              {p : mckayWormaldTruncatedCarrier n d //
                mckayWormaldTruncatedOutsideRectangleEvent
                  (L := L) (D := D) (T := T) p} : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
      exact add_le_add_left hscaled _
    _ ≤ simplePairingProbability n d *
            mckayWormaldFixedRectangleExpProduct n d L D T +
          ((Fintype.card
              {p : mckayWormaldTruncatedCarrier n d //
                mckayWormaldTruncatedLoopTailEvent (L := L) p} : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) +
            (Fintype.card
              {p : mckayWormaldTruncatedCarrier n d //
                mckayWormaldTruncatedDoubleLinkTailEvent (D := D) p} : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) +
            (Fintype.card
              {p : mckayWormaldTruncatedCarrier n d //
                mckayWormaldTruncatedTripleLinkTailEvent (T := T) p} : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) := by
      exact add_le_add_right houtside _
    _ = _ := by ring

end
end
end Games.FeigeKilian
