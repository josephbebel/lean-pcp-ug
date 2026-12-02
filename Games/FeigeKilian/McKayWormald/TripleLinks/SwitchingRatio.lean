import Games.FeigeKilian.McKayWormald.SwitchingRatios
import Games.FeigeKilian.McKayWormald.TripleLinks.Switching

/-!
# McKay--Wormald: the `t`-switching class ratios and the rectangle sums

Lemma 4.1 of McKay--Wormald (*Asymptotic enumeration by degree sequence of graphs with degrees
`o(n^(1/2))`*) estimates the ratio `|C_{ℓ,δ,t}| / |C_{ℓ,δ,t-1}|` of adjacent configuration classes
by counting `t`-switchings, which remove one triple link. This file normalizes the two finite
endpoints of that ratio by the leading factor `(d - 1)² (d - 2)² / (12 t R)`, with `R` the number
of ports in single links, keeping the forward and reverse collision corrections explicit.

It then combines the `t`-switching ratios with the loop and double-link switching ratios along
the paths `(0,0,0) → (ℓ,0,0) → (ℓ,δ,0) → (ℓ,δ,t)`, and sums the resulting bounds over the
rectangle `ℓ ≤ L`, `δ ≤ D`, `t ≤ T`, as in the proof of Lemma 5.1. The upper bound on the
rectangle sum is a product of three exponentials
(`mckayWormald_fixedRectangle_class_ratio_sum_le_exp_product`); the lower bound is a product of
three exponentials minus explicit factorial tails
(`mckayWormald_fixedRectangle_class_ratio_sum_ge_exp_sub_three_tails`).
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The number `n d - 2ℓ - 4δ - 6t` of ports lying in single links of a pairing in the class
`(ℓ, δ, t)`. -/
def mckayWormaldTSwitchingResidual {n d : ℕ}
    (i : mckayWormaldClassIndex n d) : ℕ :=
  n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1

/-- The collision coefficient in the forward `t`-switching endpoint. -/
def mckayWormaldTSwitchingCollisionCoefficient (d : ℕ) : ℕ :=
  144 * d + 18 * d ^ 2

/-- The forward collision error in the `t`-switching endpoint. -/
def mckayWormaldTSwitchingForwardError {n d : ℕ}
    (i : mckayWormaldClassIndex n d) : ℕ :=
  24 * (72 * i.2.2.1 * d *
      (mckayWormaldTSwitchingResidual i) ^ 2) +
    6 * (36 * i.2.2.1 * d ^ 2 *
      (mckayWormaldTSwitchingResidual i) ^ 2)

/-- The reverse collision error in the `t`-switching endpoint. -/
def mckayWormaldTSwitchingReverseError {n d : ℕ}
    (i : mckayWormaldClassIndex n d) : ℕ :=
  6 * (2 * i.1.1 + 4 * i.2.1.1 + 6 * (i.2.2.1 - 1)) * d ^ 2 *
      (n * d * (d - 1) * (d - 2)) +
    16 * (n * d * (d - 1) * (d - 2)) * d ^ 3 +
    4 * (n * d * (d - 1) * (d - 2)) * d ^ 4

/-- Real-variable form of the lower endpoint: for `d > 2`, `t > 0` and `0 < R ≤ n d`, the leading
factor `(d - 1)² (d - 2)² / (12 t R)` times `1 - E / ((d - 1)² (d - 2)² R²)` is at most
`((n d (d - 1) (d - 2))² - E) / (12 t R³)`. -/
theorem mckayWormaldTSwitching_lowerEndpoint_normalized
    {n d t R E : ℝ}
    (hd : 2 < d)
    (ht : 0 < t)
    (hR : 0 < R)
    (hRle : R ≤ n * d) :
    ((d - 1) ^ 2 * (d - 2) ^ 2) / (12 * t * R) *
        (1 - E / (((d - 1) ^ 2 * (d - 2) ^ 2) * R ^ 2)) ≤
      ((n * d * (d - 1) * (d - 2)) ^ 2 - E) / (12 * t * R ^ 3) := by
  have hd1 : 0 < d - 1 := by linarith
  have hd2 : 0 < d - 2 := by linarith
  have hA : 0 < (d - 1) ^ 2 * (d - 2) ^ 2 := by positivity
  have hnd : 0 ≤ n * d := le_trans (le_of_lt hR) hRle
  have hsqprod : 0 ≤ (n * d - R) * (n * d + R) := by
    exact mul_nonneg (sub_nonneg.mpr hRle) (add_nonneg hnd (le_of_lt hR))
  have hsq : R ^ 2 ≤ (n * d) ^ 2 := by
    nlinarith [hsqprod]
  have hmain :
      ((d - 1) ^ 2 * (d - 2) ^ 2) * R ^ 2 ≤
        (n * d * (d - 1) * (d - 2)) ^ 2 := by
    calc
      ((d - 1) ^ 2 * (d - 2) ^ 2) * R ^ 2 ≤
          ((d - 1) ^ 2 * (d - 2) ^ 2) * (n * d) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (le_of_lt hA)
      _ = (n * d * (d - 1) * (d - 2)) ^ 2 := by ring
  have hrewrite :
      ((d - 1) ^ 2 * (d - 2) ^ 2) / (12 * t * R) *
          (1 - E / (((d - 1) ^ 2 * (d - 2) ^ 2) * R ^ 2)) =
        (((d - 1) ^ 2 * (d - 2) ^ 2) * R ^ 2 - E) /
          (12 * t * R ^ 3) := by
    field_simp [ne_of_gt ht, ne_of_gt hR, ne_of_gt hA]
  rw [hrewrite]
  have hden : (0 : ℝ) < 12 * t * R ^ 3 := by positivity
  apply (div_le_iff₀ hden).2
  have hcancel :
      (((n * d * (d - 1) * (d - 2)) ^ 2 - E) /
        (12 * t * R ^ 3)) * (12 * t * R ^ 3) =
        (n * d * (d - 1) * (d - 2)) ^ 2 - E := by
    field_simp [ne_of_gt hden]
  rw [hcancel]
  nlinarith [hmain]

/-- Real-variable form of the upper endpoint: if `n d = R + 2ℓ + 4δ + 6t`, then
`(n d (d - 1) (d - 2))² / (12 t R³ - 12 t R² C)` equals the leading factor
`(d - 1)² (d - 2)² / (12 t R)` times `1 + ((2 S + C) R + S²) / (R (R - C))`, where
`S = 2ℓ + 4δ + 6t`. -/
theorem mckayWormaldTSwitching_upperEndpoint_normalized
    {n d ell delta t R C : ℝ}
    (ht : 0 < t)
    (hR : 0 < R)
    (hRC : 0 < R - C)
    (hrel : n * d = R + 2 * ell + 4 * delta + 6 * t) :
    (n * d * (d - 1) * (d - 2)) ^ 2 /
        (12 * t * R ^ 3 - 12 * t * R ^ 2 * C) =
      ((d - 1) ^ 2 * (d - 2) ^ 2) / (12 * t * R) *
        (1 + (((2 * (2 * ell + 4 * delta + 6 * t) + C) * R +
          (2 * ell + 4 * delta + 6 * t) ^ 2) /
            (R * (R - C)))) := by
  have hden :
      12 * t * R ^ 3 - 12 * t * R ^ 2 * C =
        12 * t * R ^ 2 * (R - C) := by ring
  rw [hden]
  rw [hrel]
  field_simp [ne_of_gt ht, ne_of_gt hR, ne_of_gt hRC]
  ring

set_option maxHeartbeats 2400000 in
/-- Lemma 4.1 of McKay--Wormald for `d`-regular pairings, with explicit errors: for a nonempty
class `i = (ℓ, δ, t)` with `t > 0`, `d ≥ 3` and residual `R` larger than the collision
coefficient `C`, the ratio `|C_{ℓ,δ,t}| / |C_{ℓ,δ,t-1}|` lies between the leading factor
`(d - 1)² (d - 2)² / (12 t R)` times `1 - E / ((d - 1)² (d - 2)² R²)`, with `E` the reverse
collision error, and the leading factor times `1 + ((2 S + C) R + S²) / (R (R - C))`, with
`S = 2ℓ + 4δ + 6t`. -/
theorem mckayWormaldTSwitching_adjacentClass_ratio_relative_bounds
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.2.1)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hd : 3 ≤ d)
    (hres : mckayWormaldTSwitchingCollisionCoefficient d <
      mckayWormaldTSwitchingResidual i) :
    ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
          (12 * (i.2.2.1 : ℝ) *
            (mckayWormaldTSwitchingResidual i : ℝ)) *
        (1 - (mckayWormaldTSwitchingReverseError i : ℝ) /
          (((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 *
            (mckayWormaldTSwitchingResidual i : ℝ) ^ 2)) ≤
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexTriplePred i)) : ℝ) ∧
    (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexTriplePred i)) : ℝ) ≤
      ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
          (12 * (i.2.2.1 : ℝ) *
            (mckayWormaldTSwitchingResidual i : ℝ)) *
        (1 + (((2 * (2 * i.1.1 + 4 * i.2.1.1 + 6 * i.2.2.1) +
              mckayWormaldTSwitchingCollisionCoefficient d) *
              mckayWormaldTSwitchingResidual i +
              (2 * i.1.1 + 4 * i.2.1.1 + 6 * i.2.2.1) ^ 2 : ℕ) : ℝ) /
            ((mckayWormaldTSwitchingResidual i : ℝ) *
              ((mckayWormaldTSwitchingResidual i -
                mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ))) := by
  have hC : mckayWormaldTSwitchingCollisionCoefficient d <
      mckayWormaldTSwitchingResidual i := hres
  have hR : 0 < mckayWormaldTSwitchingResidual i :=
    lt_of_le_of_lt (Nat.zero_le _) hC
  have hRC : 0 < mckayWormaldTSwitchingResidual i -
      mckayWormaldTSwitchingCollisionCoefficient d :=
    Nat.sub_pos_of_lt hC
  have hsum : 2 * i.1.1 + 4 * i.2.1.1 + 6 * i.2.2.1 ≤ n * d := by
    dsimp [mckayWormaldTSwitchingResidual] at hR
    omega
  have hrelN : n * d = mckayWormaldTSwitchingResidual i +
      2 * i.1.1 + 4 * i.2.1.1 + 6 * i.2.2.1 := by
    dsimp [mckayWormaldTSwitchingResidual]
    omega
  have hrelR : (n : ℝ) * d =
      (mckayWormaldTSwitchingResidual i : ℝ) +
        2 * i.1.1 + 4 * i.2.1.1 + 6 * i.2.2.1 := by
    exact_mod_cast hrelN
  have hforward :
      0 < 12 * i.2.2.1 *
          (mckayWormaldTSwitchingResidual i) ^ 3 -
        mckayWormaldTSwitchingForwardError i := by
    have h :=
      mckayWormaldTSwitching_forwardBound_pos_of_residual_large i hi
        (by simpa [mckayWormaldTSwitchingCollisionCoefficient,
          mckayWormaldTSwitchingResidual] using hres)
    simpa [mckayWormaldTSwitchingForwardError,
      mckayWormaldTSwitchingResidual] using h
  have hElt : mckayWormaldTSwitchingForwardError i <
      12 * i.2.2.1 * (mckayWormaldTSwitchingResidual i) ^ 3 :=
    Nat.sub_pos_iff_lt.mp hforward
  have hincUpper :=
    mckayWormaldTSwitching_adjacentClass_incidence_le i hi
  have hleft :
      0 < Fintype.card (mckayWormaldConfigurationClass i) *
          (12 * i.2.2.1 *
              (mckayWormaldTSwitchingResidual i) ^ 3 -
            mckayWormaldTSwitchingForwardError i) :=
    Nat.mul_pos hcard hforward
  have hinc' :
      Fintype.card (mckayWormaldConfigurationClass i) *
          (12 * i.2.2.1 *
              (mckayWormaldTSwitchingResidual i) ^ 3 -
            mckayWormaldTSwitchingForwardError i) ≤
        Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexTriplePred i)) *
          (n * d * (d - 1) * (d - 2)) ^ 2 := by
    simpa [mckayWormaldTSwitchingForwardError,
      mckayWormaldTSwitchingResidual] using hincUpper
  have hright :
      0 < Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexTriplePred i)) *
          (n * d * (d - 1) * (d - 2)) ^ 2 :=
    lt_of_lt_of_le hleft hinc'
  have hpred :
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexTriplePred i)) := by
    by_contra h
    have hpred0 :
        Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexTriplePred i)) = 0 :=
      Nat.eq_zero_of_not_pos h
    simp [hpred0] at hright
  have hforwardInitial :
      0 < 12 * i.2.2.1 *
        (mckayWormaldTSwitchingResidual i) ^ 3 :=
    lt_of_lt_of_le hforward (Nat.sub_le _ _)
  have hlower :=
    mckayWormaldTSwitching_adjacentClass_ratio_ge i hi hpred
      hforwardInitial
  change
      (((n * d * (d - 1) * (d - 2)) ^ 2 -
        mckayWormaldTSwitchingReverseError i : ℕ) : ℝ) /
          ((12 * i.2.2.1 *
            (mckayWormaldTSwitchingResidual i) ^ 3 : ℕ) : ℝ) ≤
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexTriplePred i)) : ℝ) at hlower
  have hupper :=
    mckayWormaldTSwitching_adjacentClass_ratio_le i hi hcard
      (by simpa [mckayWormaldTSwitchingCollisionCoefficient,
        mckayWormaldTSwitchingResidual] using hres)
  change
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexTriplePred i)) : ℝ) ≤
        (((n * d * (d - 1) * (d - 2)) ^ 2 : ℕ) : ℝ) /
          ((12 * i.2.2.1 *
              (mckayWormaldTSwitchingResidual i) ^ 3 -
            mckayWormaldTSwitchingForwardError i : ℕ) : ℝ) at hupper
  have hdenCast :
      ((12 * i.2.2.1 *
          (mckayWormaldTSwitchingResidual i) ^ 3 -
        mckayWormaldTSwitchingForwardError i : ℕ) : ℝ) =
        12 * (i.2.2.1 : ℝ) *
            (mckayWormaldTSwitchingResidual i : ℝ) ^ 3 -
          12 * (i.2.2.1 : ℝ) *
            (mckayWormaldTSwitchingResidual i : ℝ) ^ 2 *
            (mckayWormaldTSwitchingCollisionCoefficient d : ℝ) := by
    rw [Nat.cast_sub (Nat.le_of_lt hElt)]
    push_cast
    unfold mckayWormaldTSwitchingForwardError
      mckayWormaldTSwitchingCollisionCoefficient
    push_cast
    ring
  have hnum :
      (((n * d * (d - 1) * (d - 2)) ^ 2 : ℕ) : ℝ) =
        ((n : ℝ) * d * ((d : ℝ) - 1) * ((d : ℝ) - 2)) ^ 2 := by
    simp only [Nat.cast_pow, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ d),
      Nat.cast_sub (by omega : 2 ≤ d)]
    ring
  have hRCr : (0 : ℝ) <
      (mckayWormaldTSwitchingResidual i : ℝ) -
        (mckayWormaldTSwitchingCollisionCoefficient d : ℝ) := by
    rw [← Nat.cast_sub (Nat.le_of_lt hC)]
    exact_mod_cast hRC
  have hupperEq :
      (((n * d * (d - 1) * (d - 2)) ^ 2 : ℕ) : ℝ) /
          ((12 * i.2.2.1 *
              (mckayWormaldTSwitchingResidual i) ^ 3 -
            mckayWormaldTSwitchingForwardError i : ℕ) : ℝ) =
        ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
            (12 * (i.2.2.1 : ℝ) *
              (mckayWormaldTSwitchingResidual i : ℝ)) *
          (1 + (((2 * (2 * i.1.1 + 4 * i.2.1.1 + 6 * i.2.2.1) +
                mckayWormaldTSwitchingCollisionCoefficient d) *
                mckayWormaldTSwitchingResidual i +
                (2 * i.1.1 + 4 * i.2.1.1 + 6 * i.2.2.1) ^ 2 : ℕ) : ℝ) /
              ((mckayWormaldTSwitchingResidual i : ℝ) *
                ((mckayWormaldTSwitchingResidual i -
                  mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ))) := by
    rw [hdenCast, hnum, Nat.cast_sub (Nat.le_of_lt hC)]
    push_cast
    have htR : (0 : ℝ) < (i.2.2.1 : ℝ) := by
      exact_mod_cast hi
    have hRR : (0 : ℝ) <
        (mckayWormaldTSwitchingResidual i : ℝ) := by
      exact_mod_cast hR
    exact mckayWormaldTSwitching_upperEndpoint_normalized
      htR hRR hRCr hrelR
  have hdenPos : (0 : ℝ) <
      12 * (i.2.2.1 : ℝ) *
        (mckayWormaldTSwitchingResidual i : ℝ) ^ 3 := by
    positivity
  have hsubCast :
      ((n : ℝ) * d * ((d : ℝ) - 1) * ((d : ℝ) - 2)) ^ 2 -
          (mckayWormaldTSwitchingReverseError i : ℝ) ≤
        (((n * d * (d - 1) * (d - 2)) ^ 2 -
          mckayWormaldTSwitchingReverseError i : ℕ) : ℝ) := by
    have hsubCastNat :
        (((n * d * (d - 1) * (d - 2)) ^ 2 : ℕ) : ℝ) -
            (mckayWormaldTSwitchingReverseError i : ℝ) ≤
          (((n * d * (d - 1) * (d - 2)) ^ 2 -
            mckayWormaldTSwitchingReverseError i : ℕ) : ℝ) := by
      by_cases hE : mckayWormaldTSwitchingReverseError i ≤
          (n * d * (d - 1) * (d - 2)) ^ 2
      · rw [Nat.cast_sub hE]
      · have hNE : (n * d * (d - 1) * (d - 2)) ^ 2 -
            mckayWormaldTSwitchingReverseError i = 0 :=
          Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hE)
        rw [hNE]
        have hlt : (n * d * (d - 1) * (d - 2)) ^ 2 <
            mckayWormaldTSwitchingReverseError i :=
          lt_of_not_ge hE
        have hltR :
            (((n * d * (d - 1) * (d - 2)) ^ 2 : ℕ) : ℝ) <
              (mckayWormaldTSwitchingReverseError i : ℝ) := by
          exact_mod_cast hlt
        linarith
    rw [hnum] at hsubCastNat
    exact hsubCastNat
  have hbaseLower :
      ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
          (12 * (i.2.2.1 : ℝ) *
            (mckayWormaldTSwitchingResidual i : ℝ)) *
        (1 - (mckayWormaldTSwitchingReverseError i : ℝ) /
          (((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 *
            (mckayWormaldTSwitchingResidual i : ℝ) ^ 2)) ≤
      (((n : ℝ) * d * ((d : ℝ) - 1) * ((d : ℝ) - 2)) ^ 2 -
          (mckayWormaldTSwitchingReverseError i : ℝ)) /
        (12 * (i.2.2.1 : ℝ) *
          (mckayWormaldTSwitchingResidual i : ℝ) ^ 3) := by
    have hRleN : mckayWormaldTSwitchingResidual i ≤ n * d := by
      dsimp [mckayWormaldTSwitchingResidual]
      omega
    have hRle : (mckayWormaldTSwitchingResidual i : ℝ) ≤
        (n : ℝ) * d := by
      exact_mod_cast hRleN
    exact mckayWormaldTSwitching_lowerEndpoint_normalized
      (by exact_mod_cast (show 2 < d by omega))
      (by exact_mod_cast hi)
      (by exact_mod_cast hR)
      hRle
  have hlowerEndpoint :
      ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
          (12 * (i.2.2.1 : ℝ) *
            (mckayWormaldTSwitchingResidual i : ℝ)) *
        (1 - (mckayWormaldTSwitchingReverseError i : ℝ) /
          (((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 *
            (mckayWormaldTSwitchingResidual i : ℝ) ^ 2)) ≤
        (((n * d * (d - 1) * (d - 2)) ^ 2 -
          mckayWormaldTSwitchingReverseError i : ℕ) : ℝ) /
          ((12 * i.2.2.1 *
            (mckayWormaldTSwitchingResidual i) ^ 3 : ℕ) : ℝ) := by
    have hdiv := (div_le_div_iff_of_pos_right hdenPos).2 hsubCast
    rw [show ((12 * i.2.2.1 *
        (mckayWormaldTSwitchingResidual i) ^ 3 : ℕ) : ℝ) =
      12 * (i.2.2.1 : ℝ) *
        (mckayWormaldTSwitchingResidual i : ℝ) ^ 3 by
      push_cast
      ring]
    exact hbaseLower.trans hdiv
  constructor
  · exact hlowerEndpoint.trans hlower
  · exact hupper.trans_eq hupperEq

/-- If the class `(ℓ, δ, t)` with `t > 0` is nonempty and its residual exceeds the `t`-switching
collision coefficient, then the class `(ℓ, δ, t - 1)` is nonempty: the forward switching count is
positive, so some pairing of the smaller class is reached. -/
theorem mckayWormaldTSwitching_pred_card_pos_of_card_pos
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.2.1)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hres : mckayWormaldTSwitchingCollisionCoefficient d <
      mckayWormaldTSwitchingResidual i) :
    0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexTriplePred i)) := by
  have hforward :
      0 < 12 * i.2.2.1 *
          (mckayWormaldTSwitchingResidual i) ^ 3 -
        mckayWormaldTSwitchingForwardError i := by
    have h :=
      mckayWormaldTSwitching_forwardBound_pos_of_residual_large i hi
        (by simpa [mckayWormaldTSwitchingCollisionCoefficient,
          mckayWormaldTSwitchingResidual] using hres)
    simpa [mckayWormaldTSwitchingForwardError,
      mckayWormaldTSwitchingResidual] using h
  have hinc :
      Fintype.card (mckayWormaldConfigurationClass i) *
          (12 * i.2.2.1 *
              (mckayWormaldTSwitchingResidual i) ^ 3 -
            mckayWormaldTSwitchingForwardError i) ≤
        Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexTriplePred i)) *
          (n * d * (d - 1) * (d - 2)) ^ 2 := by
    simpa [mckayWormaldTSwitchingForwardError,
      mckayWormaldTSwitchingResidual] using
      (mckayWormaldTSwitching_adjacentClass_incidence_le i hi)
  have hright :
      0 < Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexTriplePred i)) *
          (n * d * (d - 1) * (d - 2)) ^ 2 :=
    lt_of_lt_of_le (Nat.mul_pos hcard hforward) hinc
  by_contra h
  have hpred0 :
      Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexTriplePred i)) = 0 :=
    Nat.eq_zero_of_not_pos h
  simp [hpred0] at hright

/-- The analogue of `mckayWormaldTSwitching_pred_card_pos_of_card_pos` for the double-link
switching, on the classes with no triple link where that switching is defined: if `(ℓ, δ, 0)` with
`δ > 0` is nonempty, so is `(ℓ, δ - 1, 0)`. -/
theorem mckayWormaldDSwitching_pred_card_pos_of_card_pos
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.1.1)
    (hzero : i.2.2.1 = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hres : mckayWormaldDSwitchingCollisionCoefficient d <
      mckayWormaldDSwitchingResidual i) :
    0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) := by
  have hforward :
      0 < 4 * i.2.1.1 *
          (mckayWormaldDSwitchingResidual i) ^ 2 -
        mckayWormaldDSwitchingForwardError i := by
    have h :=
      mckayWormaldDSwitching_forwardBound_pos_of_residual_large i hi
        (by simpa [mckayWormaldDSwitchingCollisionCoefficient,
          mckayWormaldDSwitchingResidual] using hres)
    simpa [mckayWormaldDSwitchingForwardError,
      mckayWormaldDSwitchingResidual] using h
  have hinc :
      Fintype.card (mckayWormaldConfigurationClass i) *
          (4 * i.2.1.1 *
              (mckayWormaldDSwitchingResidual i) ^ 2 -
            mckayWormaldDSwitchingForwardError i) ≤
        Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexDoublePred i)) *
          (n * d * (d - 1)) ^ 2 := by
    simpa [mckayWormaldDSwitchingForwardError,
      mckayWormaldDSwitchingResidual] using
      (mckayWormaldDSwitching_adjacentClass_incidence_le i hi hzero)
  have hright :
      0 < Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexDoublePred i)) *
          (n * d * (d - 1)) ^ 2 :=
    lt_of_lt_of_le (Nat.mul_pos hcard hforward) hinc
  by_contra h
  have hpred0 :
      Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) = 0 :=
    Nat.eq_zero_of_not_pos h
  simp [hpred0] at hright

/-- The analogue of `mckayWormaldTSwitching_pred_card_pos_of_card_pos` for the loop switching, on
the classes with no triple link where that switching is defined: if `(ℓ, δ, 0)` with `ℓ > 0` is
nonempty, so is `(ℓ - 1, δ, 0)`. -/
theorem mckayWormaldLSwitching_pred_card_pos_of_card_pos
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.1.1)
    (hzero : i.2.2.1 = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hres : mckayWormaldLSwitchingCollisionCoefficient d <
      mckayWormaldLSwitchingResidual i) :
    0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexPred i)) := by
  have hforward :
      0 < i.1.1 * (mckayWormaldLSwitchingResidual i) ^ 2 -
        mckayWormaldLSwitchingForwardError i := by
    have h :=
      mckayWormaldLSwitching_forwardBound_pos_of_residual_large i hi
        (by simpa [mckayWormaldLSwitchingCollisionCoefficient,
          mckayWormaldLSwitchingResidual] using hres)
    simpa [mckayWormaldLSwitchingForwardError,
      mckayWormaldLSwitchingResidual] using h
  have hinc :
      Fintype.card (mckayWormaldConfigurationClass i) *
          (i.1.1 * (mckayWormaldLSwitchingResidual i) ^ 2 -
            mckayWormaldLSwitchingForwardError i) ≤
        Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexPred i)) *
          (n * Nat.choose d 2 *
            (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1)) := by
    simpa [mckayWormaldLSwitchingForwardError,
      mckayWormaldLSwitchingResidual] using
      (mckayWormaldLSwitching_adjacentClass_incidence_le i hi hzero)
  have hright :
      0 < Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexPred i)) *
          (n * Nat.choose d 2 *
            (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1)) :=
    lt_of_lt_of_le (Nat.mul_pos hcard hforward) hinc
  by_contra h
  have hpred0 :
      Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexPred i)) = 0 :=
    Nat.eq_zero_of_not_pos h
  simp [hpred0] at hright

/-- The lower bound of `mckayWormaldTSwitching_adjacentClass_ratio_relative_bounds` on the ratio
`|C_{ℓ,δ,t}| / |C_{ℓ,δ,t-1}|`, as a function of the class index `(ℓ, δ, t)`. -/
def mckayWormaldTSwitchingRelativeLowerEndpoint
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℝ :=
  ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
      (12 * (i.2.2.1 : ℝ) *
        (mckayWormaldTSwitchingResidual i : ℝ)) *
    (1 - (mckayWormaldTSwitchingReverseError i : ℝ) /
      (((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 *
        (mckayWormaldTSwitchingResidual i : ℝ) ^ 2))

/-- The upper bound of `mckayWormaldTSwitching_adjacentClass_ratio_relative_bounds` on the ratio
`|C_{ℓ,δ,t}| / |C_{ℓ,δ,t-1}|`, as a function of the class index `(ℓ, δ, t)`. -/
def mckayWormaldTSwitchingRelativeUpperEndpoint
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℝ :=
  ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
      (12 * (i.2.2.1 : ℝ) *
        (mckayWormaldTSwitchingResidual i : ℝ)) *
    (1 + (((2 * (2 * i.1.1 + 4 * i.2.1.1 + 6 * i.2.2.1) +
          mckayWormaldTSwitchingCollisionCoefficient d) *
          mckayWormaldTSwitchingResidual i +
          (2 * i.1.1 + 4 * i.2.1.1 + 6 * i.2.2.1) ^ 2 : ℕ) : ℝ) /
        ((mckayWormaldTSwitchingResidual i : ℝ) *
          ((mckayWormaldTSwitchingResidual i -
            mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ)))

set_option maxHeartbeats 9600000 in
/-- The bounds of `mckayWormaldTSwitching_adjacentClass_ratio_relative_bounds` made uniform over
the rectangle `ℓ ≤ L`, `δ ≤ D`, `t ≤ T`: when also `n d ≤ 2 R`, the error terms depend on the
class only through the residual `R`, with `S = 2ℓ + 4δ + 6t` replaced by `2L + 4D + 6T`. -/
theorem mckayWormaldTSwitching_adjacentClass_ratio_uniform_bounds
    {n d L D T : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.2.1)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hd : 3 ≤ d)
    (hres : mckayWormaldTSwitchingCollisionCoefficient d <
      mckayWormaldTSwitchingResidual i)
    (hR : 0 < mckayWormaldTSwitchingResidual i)
    (hloop : i.1.1 ≤ L)
    (hdelta : i.2.1.1 ≤ D)
    (ht : i.2.2.1 ≤ T)
    (hN : n * d ≤ 2 * mckayWormaldTSwitchingResidual i) :
    ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
          (12 * (i.2.2.1 : ℝ) *
            (mckayWormaldTSwitchingResidual i : ℝ)) *
        (1 - 2 * ((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
            16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ) /
          (((d : ℝ) - 1) * ((d : ℝ) - 2) *
            (mckayWormaldTSwitchingResidual i : ℝ))) ≤
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexTriplePred i)) : ℝ) ∧
    (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexTriplePred i)) : ℝ) ≤
      ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
          (12 * (i.2.2.1 : ℝ) *
            (mckayWormaldTSwitchingResidual i : ℝ)) *
        (1 + (((2 * (2 * L + 4 * D + 6 * T) +
              mckayWormaldTSwitchingCollisionCoefficient d) *
              mckayWormaldTSwitchingResidual i +
              (2 * L + 4 * D + 6 * T) ^ 2 : ℕ) : ℝ) /
            ((mckayWormaldTSwitchingResidual i : ℝ) *
              ((mckayWormaldTSwitchingResidual i -
                mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ))) := by
  let S : ℕ := 2 * i.1.1 + 4 * i.2.1.1 + 6 * i.2.2.1
  let Smax : ℕ := 2 * L + 4 * D + 6 * T
  let Kmax : ℕ := 6 * Smax * d ^ 2 + 16 * d ^ 3 + 4 * d ^ 4
  have hraw :=
    mckayWormaldTSwitching_adjacentClass_ratio_relative_bounds
      i hi hcard hd hres
  have hRreal : (0 : ℝ) <
      (mckayWormaldTSwitchingResidual i : ℝ) := by
    exact_mod_cast hR
  have hRC : 0 <
      mckayWormaldTSwitchingResidual i -
        mckayWormaldTSwitchingCollisionCoefficient d :=
    Nat.sub_pos_of_lt hres
  have hRCreal : (0 : ℝ) <
      ((mckayWormaldTSwitchingResidual i -
        mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ) := by
    exact_mod_cast hRC
  have htR : (0 : ℝ) < (i.2.2.1 : ℝ) := by
    exact_mod_cast hi
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have hd1' : (1 : ℝ) < (d : ℝ) := by
      exact_mod_cast (show 1 < d by omega)
    linarith
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by
    have hd2' : (2 : ℝ) < (d : ℝ) := by
      exact_mod_cast (show 2 < d by omega)
    linarith
  have hNreal : (n : ℝ) * d ≤
      2 * (mckayWormaldTSwitchingResidual i : ℝ) := by
    exact_mod_cast hN
  have hSprevBound :
      2 * i.1.1 + 4 * i.2.1.1 + 6 * (i.2.2.1 - 1) ≤
        2 * L + 4 * D + 6 * T := by
    omega
  have hKbound :
      6 * (2 * i.1.1 + 4 * i.2.1.1 + 6 * (i.2.2.1 - 1)) * d ^ 2 +
          16 * d ^ 3 + 4 * d ^ 4 ≤ Kmax := by
    dsimp [Kmax, Smax]
    gcongr
  have hfactor :
      mckayWormaldTSwitchingReverseError i =
        (n * d * (d - 1) * (d - 2)) *
          (6 * (2 * i.1.1 + 4 * i.2.1.1 + 6 * (i.2.2.1 - 1)) * d ^ 2 +
            16 * d ^ 3 + 4 * d ^ 4) := by
    unfold mckayWormaldTSwitchingReverseError
    ring
  have hfactorBound :
      mckayWormaldTSwitchingReverseError i ≤
        (n * d * (d - 1) * (d - 2)) * Kmax := by
    rw [hfactor]
    exact Nat.mul_le_mul_left _ hKbound
  have hEreal :
      (mckayWormaldTSwitchingReverseError i : ℝ) ≤
        ((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) * (Kmax : ℝ) := by
    exact_mod_cast hfactorBound
  have hM3 :
      ((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) =
        (n : ℝ) * d * ((d : ℝ) - 1) * ((d : ℝ) - 2) := by
    simp only [Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ d),
      Nat.cast_sub (by omega : 2 ≤ d)]
    ring
  have hEratio :
      (mckayWormaldTSwitchingReverseError i : ℝ) /
          (((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 *
            (mckayWormaldTSwitchingResidual i : ℝ) ^ 2) ≤
        2 * (Kmax : ℝ) /
          (((d : ℝ) - 1) * ((d : ℝ) - 2) *
            (mckayWormaldTSwitchingResidual i : ℝ)) := by
    have hdenA : (0 : ℝ) <
        ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 *
          (mckayWormaldTSwitchingResidual i : ℝ) ^ 2 := by
      positivity
    have hdenB : (0 : ℝ) <
        ((d : ℝ) - 1) * ((d : ℝ) - 2) *
          (mckayWormaldTSwitchingResidual i : ℝ) ^ 2 := by
      positivity
    have hNK :
        (n : ℝ) * d * (Kmax : ℝ) ≤
          2 * (mckayWormaldTSwitchingResidual i : ℝ) * (Kmax : ℝ) := by
      exact mul_le_mul_of_nonneg_right hNreal (by positivity)
    calc
      (mckayWormaldTSwitchingReverseError i : ℝ) /
          (((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 *
            (mckayWormaldTSwitchingResidual i : ℝ) ^ 2) ≤
          (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) * (Kmax : ℝ)) /
            (((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 *
              (mckayWormaldTSwitchingResidual i : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right hEreal (le_of_lt hdenA)
      _ = ((n : ℝ) * d * ((d : ℝ) - 1) * ((d : ℝ) - 2) *
            (Kmax : ℝ)) /
            (((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 *
              (mckayWormaldTSwitchingResidual i : ℝ) ^ 2) := by
        rw [hM3]
      _ = ((n : ℝ) * d * (Kmax : ℝ)) /
            (((d : ℝ) - 1) * ((d : ℝ) - 2) *
              (mckayWormaldTSwitchingResidual i : ℝ) ^ 2) := by
        field_simp [ne_of_gt hd1, ne_of_gt hd2, ne_of_gt hRreal]
      _ ≤ (2 * (mckayWormaldTSwitchingResidual i : ℝ) *
            (Kmax : ℝ)) /
            (((d : ℝ) - 1) * ((d : ℝ) - 2) *
              (mckayWormaldTSwitchingResidual i : ℝ) ^ 2) :=
        (div_le_div_iff_of_pos_right hdenB).2 hNK
      _ = 2 * (Kmax : ℝ) /
          (((d : ℝ) - 1) * ((d : ℝ) - 2) *
            (mckayWormaldTSwitchingResidual i : ℝ)) := by
        field_simp [ne_of_gt hd1, ne_of_gt hd2, ne_of_gt hRreal]
  have hmain : (0 : ℝ) ≤
      ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
        (12 * (i.2.2.1 : ℝ) *
          (mckayWormaldTSwitchingResidual i : ℝ)) := by
    exact div_nonneg
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt htR))
        (le_of_lt hRreal))
  have hlowerError :
      1 - 2 * (Kmax : ℝ) /
          (((d : ℝ) - 1) * ((d : ℝ) - 2) *
            (mckayWormaldTSwitchingResidual i : ℝ)) ≤
        1 - (mckayWormaldTSwitchingReverseError i : ℝ) /
          (((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 *
            (mckayWormaldTSwitchingResidual i : ℝ) ^ 2) := by
    linarith [hEratio]
  have hlower :
      ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
          (12 * (i.2.2.1 : ℝ) *
            (mckayWormaldTSwitchingResidual i : ℝ)) *
        (1 - 2 * (Kmax : ℝ) /
          (((d : ℝ) - 1) * ((d : ℝ) - 2) *
            (mckayWormaldTSwitchingResidual i : ℝ))) ≤
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexTriplePred i)) : ℝ) := by
    apply (mul_le_mul_of_nonneg_left hlowerError hmain).trans
    exact hraw.1
  have hSbound : S ≤ Smax := by
    dsimp [S, Smax]
    omega
  have hSreal : (S : ℝ) ≤ (Smax : ℝ) := by
    exact_mod_cast hSbound
  have hSsq : (S : ℝ) ^ 2 ≤ (Smax : ℝ) ^ 2 := by
    have hSnonneg : (0 : ℝ) ≤ (S : ℝ) := by
      exact_mod_cast (Nat.zero_le S)
    have hSmaxnonneg : (0 : ℝ) ≤ (Smax : ℝ) := by
      exact_mod_cast (Nat.zero_le Smax)
    have hprod : (0 : ℝ) ≤ ((Smax : ℝ) - (S : ℝ)) *
        ((Smax : ℝ) + (S : ℝ)) := by
      exact mul_nonneg (sub_nonneg.mpr hSreal)
        (add_nonneg hSmaxnonneg hSnonneg)
    have hdiff : (0 : ℝ) ≤ (Smax : ℝ) ^ 2 - (S : ℝ) ^ 2 := by
      calc
        (0 : ℝ) ≤ ((Smax : ℝ) - (S : ℝ)) *
            ((Smax : ℝ) + (S : ℝ)) := hprod
        _ = (Smax : ℝ) ^ 2 - (S : ℝ) ^ 2 := by ring
    exact sub_nonneg.mp hdiff
  have hSprod : (0 : ℝ) ≤
      ((Smax : ℝ) - (S : ℝ)) *
        (mckayWormaldTSwitchingResidual i : ℝ) := by
    exact mul_nonneg (sub_nonneg.mpr hSreal) (le_of_lt hRreal)
  have hupperNumerator :
      (((2 * S + mckayWormaldTSwitchingCollisionCoefficient d) *
          mckayWormaldTSwitchingResidual i + S ^ 2 : ℕ) : ℝ) ≤
        (((2 * Smax + mckayWormaldTSwitchingCollisionCoefficient d) *
          mckayWormaldTSwitchingResidual i + Smax ^ 2 : ℕ) : ℝ) := by
    have hlinear :
        (2 * (S : ℝ) +
            (mckayWormaldTSwitchingCollisionCoefficient d : ℝ)) *
            (mckayWormaldTSwitchingResidual i : ℝ) ≤
          (2 * (Smax : ℝ) +
            (mckayWormaldTSwitchingCollisionCoefficient d : ℝ)) *
            (mckayWormaldTSwitchingResidual i : ℝ) := by
      apply mul_le_mul_of_nonneg_right
      · linarith
      · exact le_of_lt hRreal
    push_cast
    exact add_le_add hlinear hSsq
  have hupperCorrection :
      (((2 * S + mckayWormaldTSwitchingCollisionCoefficient d) *
          mckayWormaldTSwitchingResidual i + S ^ 2 : ℕ) : ℝ) /
          ((mckayWormaldTSwitchingResidual i : ℝ) *
            ((mckayWormaldTSwitchingResidual i -
              mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ)) ≤
        (((2 * Smax + mckayWormaldTSwitchingCollisionCoefficient d) *
          mckayWormaldTSwitchingResidual i + Smax ^ 2 : ℕ) : ℝ) /
          ((mckayWormaldTSwitchingResidual i : ℝ) *
            ((mckayWormaldTSwitchingResidual i -
              mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ)) :=
    div_le_div_of_nonneg_right hupperNumerator
      (le_of_lt (mul_pos hRreal hRCreal))
  have hupperError :
      1 + (((2 * S + mckayWormaldTSwitchingCollisionCoefficient d) *
          mckayWormaldTSwitchingResidual i + S ^ 2 : ℕ) : ℝ) /
          ((mckayWormaldTSwitchingResidual i : ℝ) *
            ((mckayWormaldTSwitchingResidual i -
              mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ)) ≤
        1 + (((2 * Smax + mckayWormaldTSwitchingCollisionCoefficient d) *
          mckayWormaldTSwitchingResidual i + Smax ^ 2 : ℕ) : ℝ) /
          ((mckayWormaldTSwitchingResidual i : ℝ) *
            ((mckayWormaldTSwitchingResidual i -
              mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ)) := by
    linarith [hupperCorrection]
  have hupper :
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexTriplePred i)) : ℝ) ≤
        ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
            (12 * (i.2.2.1 : ℝ) *
              (mckayWormaldTSwitchingResidual i : ℝ)) *
          (1 + (((2 * Smax +
                mckayWormaldTSwitchingCollisionCoefficient d) *
                mckayWormaldTSwitchingResidual i + Smax ^ 2 : ℕ) : ℝ) /
              ((mckayWormaldTSwitchingResidual i : ℝ) *
                ((mckayWormaldTSwitchingResidual i -
                  mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ))) := by
    apply (show
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexTriplePred i)) : ℝ) ≤
        mckayWormaldTSwitchingRelativeUpperEndpoint i from
      hraw.2).trans
    exact mul_le_mul_of_nonneg_left hupperError hmain
  simpa [S, Smax, Kmax] using And.intro hlower hupper

set_option maxHeartbeats 1600000 in
/-- Telescoping Lemma 4.1 along a chain of class indices `idx 0, …, idx T`, each the triple-link
predecessor of the next: the ratio `|C(idx T)| / |C(idx 0)|` lies between the products of the
relative lower and upper endpoints (`mckayWormaldTSwitchingRelativeLowerEndpoint`,
`mckayWormaldTSwitchingRelativeUpperEndpoint`) over the chain. -/
theorem mckayWormaldTSwitching_class_ratio_chain_relative_bounds
    {n d T : ℕ}
    (idx : ℕ → mckayWormaldClassIndex n d)
    (hd : 3 ≤ d)
    (hpred : ∀ j < T,
      mckayWormaldClassIndexTriplePred (idx (j + 1)) = idx j)
    (htriple_pos : ∀ j < T, 0 < (idx (j + 1)).2.2.1)
    (hcard : ∀ j ≤ T,
      0 < Fintype.card (mckayWormaldConfigurationClass (idx j)))
    (hres : ∀ j < T,
      mckayWormaldTSwitchingCollisionCoefficient d <
        mckayWormaldTSwitchingResidual (idx (j + 1)))
    (hlower_factor : ∀ j < T,
      0 ≤ 1 - (mckayWormaldTSwitchingReverseError (idx (j + 1)) : ℝ) /
        (((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 *
          (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ) ^ 2)) :
    (∏ j ∈ Finset.range T,
      mckayWormaldTSwitchingRelativeLowerEndpoint (idx (j + 1))) ≤
        (Fintype.card (mckayWormaldConfigurationClass (idx T)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ) ∧
      (Fintype.card (mckayWormaldConfigurationClass (idx T)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ) ≤
        ∏ j ∈ Finset.range T,
          mckayWormaldTSwitchingRelativeUpperEndpoint (idx (j + 1)) := by
  let classMass : ℕ → ℝ := fun j =>
    (Fintype.card (mckayWormaldConfigurationClass (idx j)) : ℝ)
  let lower : ℕ → ℝ := fun j =>
    mckayWormaldTSwitchingRelativeLowerEndpoint (idx (j + 1))
  let upper : ℕ → ℝ :=
    fun j => mckayWormaldTSwitchingRelativeUpperEndpoint (idx (j + 1))
  have hcard' : ∀ j ≤ T, 0 < classMass j := by
    intro j hj
    dsimp [classMass]
    exact_mod_cast hcard j hj
  have hlower' : ∀ j < T,
      lower j ≤ classMass (j + 1) / classMass j := by
    intro j hj
    have hstep :=
      mckayWormaldTSwitching_adjacentClass_ratio_relative_bounds
        (idx (j + 1)) (htriple_pos j hj) (hcard (j + 1) (by omega)) hd
        (hres j hj)
    rw [hpred j hj] at hstep
    dsimp [lower, classMass]
    simpa [mckayWormaldTSwitchingRelativeLowerEndpoint] using hstep.1
  have hupper' : ∀ j < T,
      classMass (j + 1) / classMass j ≤ upper j := by
    intro j hj
    have hstep :=
      mckayWormaldTSwitching_adjacentClass_ratio_relative_bounds
        (idx (j + 1)) (htriple_pos j hj) (hcard (j + 1) (by omega)) hd
        (hres j hj)
    rw [hpred j hj] at hstep
    dsimp [upper, classMass]
    simpa [mckayWormaldTSwitchingRelativeUpperEndpoint] using hstep.2
  have hlower_nonneg' : ∀ j < T, 0 ≤ lower j := by
    intro j hj
    dsimp [lower, mckayWormaldTSwitchingRelativeLowerEndpoint]
    have hR : 0 < mckayWormaldTSwitchingResidual (idx (j + 1)) :=
      lt_of_le_of_lt (Nat.zero_le _) (hres j hj)
    have htR : (0 : ℝ) < ((idx (j + 1)).2.2.1 : ℝ) := by
      exact_mod_cast htriple_pos j hj
    have hRR : (0 : ℝ) <
        (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ) := by
      exact_mod_cast hR
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (show 1 ≤ d by omega)
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (show 2 ≤ d by omega)
    have hmain : (0 : ℝ) ≤
        ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
          (12 * ((idx (j + 1)).2.2.1 : ℝ) *
            (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ)) := by
      positivity
    exact mul_nonneg hmain (hlower_factor j hj)
  have hupper_nonneg' : ∀ j < T, 0 ≤ upper j := by
    intro j hj
    dsimp [upper, mckayWormaldTSwitchingRelativeUpperEndpoint]
    have hR : 0 < mckayWormaldTSwitchingResidual (idx (j + 1)) :=
      lt_of_le_of_lt (Nat.zero_le _) (hres j hj)
    have hRC : 0 <
        mckayWormaldTSwitchingResidual (idx (j + 1)) -
          mckayWormaldTSwitchingCollisionCoefficient d :=
      Nat.sub_pos_of_lt (hres j hj)
    have htR : (0 : ℝ) < ((idx (j + 1)).2.2.1 : ℝ) := by
      exact_mod_cast htriple_pos j hj
    have hRR : (0 : ℝ) <
        (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ) := by
      exact_mod_cast hR
    have hRCR : (0 : ℝ) <
        ((mckayWormaldTSwitchingResidual (idx (j + 1)) -
          mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ) := by
      exact_mod_cast hRC
    positivity
  have hchain :=
    mckayWormaldLSwitching_class_ratio_chain_bounds
      classMass lower upper hcard' hlower' hupper'
        hlower_nonneg' hupper_nonneg'
  simpa [classMass, lower, upper] using hchain

set_option maxHeartbeats 2400000 in
/-- Telescoping the uniform bounds of `mckayWormaldTSwitching_adjacentClass_ratio_uniform_bounds`
along a chain `idx 0, …, idx t` of class indices in the rectangle `ℓ ≤ L`, `δ ≤ D`, `t ≤ T`, each
the triple-link predecessor of the next: the ratio `|C(idx t)| / |C(idx 0)|` lies between the
products of the uniform lower and upper bounds. -/
theorem mckayWormaldTSwitching_class_ratio_chain_uniform_bounds
    {n d t L D T : ℕ}
    (idx : ℕ → mckayWormaldClassIndex n d)
    (hd : 3 ≤ d)
    (hpred : ∀ j < t,
      mckayWormaldClassIndexTriplePred (idx (j + 1)) = idx j)
    (htriple_pos : ∀ j < t, 0 < (idx (j + 1)).2.2.1)
    (hcard : ∀ j ≤ t,
      0 < Fintype.card (mckayWormaldConfigurationClass (idx j)))
    (hrect : ∀ j ≤ t,
      (idx j).1.1 ≤ L ∧
        (idx j).2.1.1 ≤ D ∧
        (idx j).2.2.1 ≤ T ∧
        mckayWormaldTSwitchingCollisionCoefficient d <
          mckayWormaldTSwitchingResidual (idx j) ∧
        n * d ≤ 2 * mckayWormaldTSwitchingResidual (idx j))
    (hlower_factor : ∀ j < t,
      0 ≤ 1 - 2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
          16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
        (((d : ℝ) - 1) * ((d : ℝ) - 2) *
          (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ))) :
    (∏ j ∈ Finset.range t,
      ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
          (12 * ((idx (j + 1)).2.2.1 : ℝ) *
            (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ)) *
        (1 - 2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
            16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
          (((d : ℝ) - 1) * ((d : ℝ) - 2) *
            (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ)))) ≤
        (Fintype.card (mckayWormaldConfigurationClass (idx t)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ) ∧
      (Fintype.card (mckayWormaldConfigurationClass (idx t)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ) ≤
        (∏ j ∈ Finset.range t,
          ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
              (12 * ((idx (j + 1)).2.2.1 : ℝ) *
                (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ)) *
            (1 + (((2 * (2 * L + 4 * D + 6 * T) +
                mckayWormaldTSwitchingCollisionCoefficient d) *
                mckayWormaldTSwitchingResidual (idx (j + 1)) +
                (2 * L + 4 * D + 6 * T) ^ 2 : ℕ) : ℝ) /
              ((mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ) *
                ((mckayWormaldTSwitchingResidual (idx (j + 1)) -
                  mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ)))) := by
  let Smax : ℕ := 2 * L + 4 * D + 6 * T
  let Kmax : ℕ := 6 * Smax * d ^ 2 + 16 * d ^ 3 + 4 * d ^ 4
  let classMass : ℕ → ℝ := fun j =>
    (Fintype.card (mckayWormaldConfigurationClass (idx j)) : ℝ)
  let lower : ℕ → ℝ := fun j =>
    ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
        (12 * ((idx (j + 1)).2.2.1 : ℝ) *
          (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ)) *
      (1 - 2 * (Kmax : ℝ) /
        (((d : ℝ) - 1) * ((d : ℝ) - 2) *
          (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ)))
  let upper : ℕ → ℝ := fun j =>
    ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
        (12 * ((idx (j + 1)).2.2.1 : ℝ) *
          (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ)) *
      (1 + (((2 * Smax + mckayWormaldTSwitchingCollisionCoefficient d) *
          mckayWormaldTSwitchingResidual (idx (j + 1)) + Smax ^ 2 : ℕ) : ℝ) /
        ((mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ) *
          ((mckayWormaldTSwitchingResidual (idx (j + 1)) -
            mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ)))
  have hcard' : ∀ j ≤ t, 0 < classMass j := by
    intro j hj
    dsimp [classMass]
    exact_mod_cast hcard j hj
  have hlower' : ∀ j < t,
      lower j ≤ classMass (j + 1) / classMass j := by
    intro j hj
    rcases hrect (j + 1) (by omega) with ⟨hloop, hdelta, ht, hres, hN⟩
    have hR : 0 < mckayWormaldTSwitchingResidual (idx (j + 1)) :=
      lt_of_le_of_lt (Nat.zero_le _) hres
    have hstep :=
      mckayWormaldTSwitching_adjacentClass_ratio_uniform_bounds
        (idx (j + 1)) (htriple_pos j hj) (hcard (j + 1) (by omega)) hd
        hres hR hloop hdelta ht hN
    rw [hpred j hj] at hstep
    dsimp [lower, classMass, Smax, Kmax]
    exact hstep.1
  have hupper' : ∀ j < t,
      classMass (j + 1) / classMass j ≤ upper j := by
    intro j hj
    rcases hrect (j + 1) (by omega) with ⟨hloop, hdelta, ht, hres, hN⟩
    have hR : 0 < mckayWormaldTSwitchingResidual (idx (j + 1)) :=
      lt_of_le_of_lt (Nat.zero_le _) hres
    have hstep :=
      mckayWormaldTSwitching_adjacentClass_ratio_uniform_bounds
        (idx (j + 1)) (htriple_pos j hj) (hcard (j + 1) (by omega)) hd
        hres hR hloop hdelta ht hN
    rw [hpred j hj] at hstep
    dsimp [upper, classMass, Smax, Kmax]
    exact hstep.2
  have hlower_nonneg' : ∀ j < t, 0 ≤ lower j := by
    intro j hj
    dsimp [lower]
    have hR : 0 < mckayWormaldTSwitchingResidual (idx (j + 1)) :=
      lt_of_le_of_lt (Nat.zero_le _) (hrect (j + 1) (by omega)).2.2.2.1
    have htR : (0 : ℝ) < ((idx (j + 1)).2.2.1 : ℝ) := by
      exact_mod_cast htriple_pos j hj
    have hRR : (0 : ℝ) <
        (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ) := by
      exact_mod_cast hR
    have hmain : (0 : ℝ) ≤
        ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
          (12 * ((idx (j + 1)).2.2.1 : ℝ) *
            (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ)) := by
      exact div_nonneg
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt htR))
          (le_of_lt hRR))
    exact mul_nonneg hmain (hlower_factor j hj)
  have hupper_nonneg' : ∀ j < t, 0 ≤ upper j := by
    intro j hj
    dsimp [upper]
    rcases hrect (j + 1) (by omega) with ⟨hloop, hdelta, ht, hres, hN⟩
    have hR : 0 < mckayWormaldTSwitchingResidual (idx (j + 1)) :=
      lt_of_le_of_lt (Nat.zero_le _) hres
    have hRC : 0 <
        mckayWormaldTSwitchingResidual (idx (j + 1)) -
          mckayWormaldTSwitchingCollisionCoefficient d :=
      Nat.sub_pos_of_lt hres
    have htR : (0 : ℝ) < ((idx (j + 1)).2.2.1 : ℝ) := by
      exact_mod_cast htriple_pos j hj
    have hRR : (0 : ℝ) <
        (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ) := by
      exact_mod_cast hR
    have hRCR : (0 : ℝ) <
        ((mckayWormaldTSwitchingResidual (idx (j + 1)) -
          mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ) := by
      exact_mod_cast hRC
    have hmain : (0 : ℝ) ≤
        ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
          (12 * ((idx (j + 1)).2.2.1 : ℝ) *
            (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ)) := by
      exact div_nonneg
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt htR))
          (le_of_lt hRR))
    have hnum : (0 : ℝ) ≤
        (((2 * Smax + mckayWormaldTSwitchingCollisionCoefficient d) *
          mckayWormaldTSwitchingResidual (idx (j + 1)) + Smax ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.zero_le _)
    have hden : (0 : ℝ) <
        (mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ) *
          ((mckayWormaldTSwitchingResidual (idx (j + 1)) -
            mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ) :=
      mul_pos hRR hRCR
    have hcorr : (0 : ℝ) ≤
        1 + (((2 * Smax + mckayWormaldTSwitchingCollisionCoefficient d) *
          mckayWormaldTSwitchingResidual (idx (j + 1)) + Smax ^ 2 : ℕ) : ℝ) /
          ((mckayWormaldTSwitchingResidual (idx (j + 1)) : ℝ) *
            ((mckayWormaldTSwitchingResidual (idx (j + 1)) -
              mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ)) := by
      exact add_nonneg (by norm_num)
        (div_nonneg hnum (le_of_lt hden))
    exact mul_nonneg hmain hcorr
  have hchain :=
    mckayWormaldLSwitching_class_ratio_chain_bounds
      classMass lower upper hcard' hlower' hupper'
        hlower_nonneg' hupper_nonneg'
  simpa [classMass, lower, upper, Smax, Kmax] using hchain

set_option maxHeartbeats 1600000 in
/-- Composing three ratio chains: if loop, double-link and triple-link chains are joined end to
start (`loopIdx ell = doubleIdx 0`, `doubleIdx delta = tripleIdx 0`) and each ratio is bounded by
products of lower and upper factors, then `|C(tripleIdx t)| / |C(loopIdx 0)|` is bounded by the
products of all three lower, respectively upper, products. -/
theorem mckayWormald_class_ratio_box_accumulation
    {n d ell delta t : ℕ}
    (loopIdx doubleIdx tripleIdx : ℕ → mckayWormaldClassIndex n d)
    (loopLower loopUpper doubleLower doubleUpper tripleLower tripleUpper : ℕ → ℝ)
    (hjoin_loop : loopIdx ell = doubleIdx 0)
    (hjoin_double : doubleIdx delta = tripleIdx 0)
    (hloop :
      (∏ j ∈ Finset.range ell, loopLower j) ≤
          (Fintype.card (mckayWormaldConfigurationClass (loopIdx ell)) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass (loopIdx 0)) : ℝ) ∧
        (Fintype.card (mckayWormaldConfigurationClass (loopIdx ell)) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass (loopIdx 0)) : ℝ) ≤
          ∏ j ∈ Finset.range ell, loopUpper j)
    (hdouble :
      (∏ j ∈ Finset.range delta, doubleLower j) ≤
          (Fintype.card (mckayWormaldConfigurationClass (doubleIdx delta)) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ) ∧
        (Fintype.card (mckayWormaldConfigurationClass (doubleIdx delta)) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ) ≤
          ∏ j ∈ Finset.range delta, doubleUpper j)
    (htriple :
      (∏ j ∈ Finset.range t, tripleLower j) ≤
          (Fintype.card (mckayWormaldConfigurationClass (tripleIdx t)) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass (tripleIdx 0)) : ℝ) ∧
        (Fintype.card (mckayWormaldConfigurationClass (tripleIdx t)) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass (tripleIdx 0)) : ℝ) ≤
          ∏ j ∈ Finset.range t, tripleUpper j)
    (hdouble_lower_nonneg : 0 ≤ ∏ j ∈ Finset.range delta, doubleLower j)
    (hdouble_upper_nonneg : 0 ≤ ∏ j ∈ Finset.range delta, doubleUpper j)
    (htriple_lower_nonneg : 0 ≤ ∏ j ∈ Finset.range t, tripleLower j)
    (htriple_upper_nonneg : 0 ≤ ∏ j ∈ Finset.range t, tripleUpper j)
    (hloop_zero_pos :
      0 < Fintype.card (mckayWormaldConfigurationClass (loopIdx 0)))
    (hloop_end_pos :
      0 < Fintype.card (mckayWormaldConfigurationClass (loopIdx ell)))
    (hdouble_end_pos :
      0 < Fintype.card (mckayWormaldConfigurationClass (doubleIdx delta))) :
    (∏ j ∈ Finset.range ell, loopLower j) *
          (∏ j ∈ Finset.range delta, doubleLower j) *
          (∏ j ∈ Finset.range t, tripleLower j) ≤
        (Fintype.card (mckayWormaldConfigurationClass (tripleIdx t)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (loopIdx 0)) : ℝ) ∧
      (Fintype.card (mckayWormaldConfigurationClass (tripleIdx t)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (loopIdx 0)) : ℝ) ≤
        (∏ j ∈ Finset.range ell, loopUpper j) *
          (∏ j ∈ Finset.range delta, doubleUpper j) *
          (∏ j ∈ Finset.range t, tripleUpper j) := by
  let loopLowerProduct : ℝ := ∏ j ∈ Finset.range ell, loopLower j
  let loopUpperProduct : ℝ := ∏ j ∈ Finset.range ell, loopUpper j
  let doubleLowerProduct : ℝ := ∏ j ∈ Finset.range delta, doubleLower j
  let doubleUpperProduct : ℝ := ∏ j ∈ Finset.range delta, doubleUpper j
  let tripleLowerProduct : ℝ := ∏ j ∈ Finset.range t, tripleLower j
  let tripleUpperProduct : ℝ := ∏ j ∈ Finset.range t, tripleUpper j
  let qLoop : ℝ :=
    (Fintype.card (mckayWormaldConfigurationClass (loopIdx ell)) : ℝ) /
      (Fintype.card (mckayWormaldConfigurationClass (loopIdx 0)) : ℝ)
  let qDouble : ℝ :=
    (Fintype.card (mckayWormaldConfigurationClass (doubleIdx delta)) : ℝ) /
      (Fintype.card (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ)
  let qTriple : ℝ :=
    (Fintype.card (mckayWormaldConfigurationClass (tripleIdx t)) : ℝ) /
      (Fintype.card (mckayWormaldConfigurationClass (tripleIdx 0)) : ℝ)
  have hloop' : loopLowerProduct ≤ qLoop ∧ qLoop ≤ loopUpperProduct := by
    simpa [loopLowerProduct, loopUpperProduct, qLoop] using hloop
  have hdouble' : doubleLowerProduct ≤ qDouble ∧ qDouble ≤ doubleUpperProduct := by
    simpa [doubleLowerProduct, doubleUpperProduct, qDouble] using hdouble
  have htriple' : tripleLowerProduct ≤ qTriple ∧ qTriple ≤ tripleUpperProduct := by
    simpa [tripleLowerProduct, tripleUpperProduct, qTriple] using htriple
  have hjoin_loop_card :
      (Fintype.card (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ) =
        (Fintype.card (mckayWormaldConfigurationClass (loopIdx ell)) : ℝ) := by
    exact congrArg (fun x : mckayWormaldClassIndex n d =>
      (Fintype.card (mckayWormaldConfigurationClass x) : ℝ)) hjoin_loop.symm
  have hjoin_double_card :
      (Fintype.card (mckayWormaldConfigurationClass (tripleIdx 0)) : ℝ) =
        (Fintype.card (mckayWormaldConfigurationClass (doubleIdx delta)) : ℝ) := by
    exact congrArg (fun x : mckayWormaldClassIndex n d =>
      (Fintype.card (mckayWormaldConfigurationClass x) : ℝ)) hjoin_double.symm
  have hloop_zero_pos_real :
      (0 : ℝ) < (Fintype.card (mckayWormaldConfigurationClass (loopIdx 0)) : ℝ) := by
    exact_mod_cast hloop_zero_pos
  have hloop_end_pos_real :
      (0 : ℝ) < (Fintype.card (mckayWormaldConfigurationClass (loopIdx ell)) : ℝ) := by
    exact_mod_cast hloop_end_pos
  have hdouble_end_pos_real :
      (0 : ℝ) < (Fintype.card (mckayWormaldConfigurationClass (doubleIdx delta)) : ℝ) := by
    exact_mod_cast hdouble_end_pos
  have hdouble_zero_pos_real :
      (0 : ℝ) < (Fintype.card (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ) := by
    rw [hjoin_loop_card]
    exact hloop_end_pos_real
  have htriple_zero_pos_real :
      (0 : ℝ) < (Fintype.card (mckayWormaldConfigurationClass (tripleIdx 0)) : ℝ) := by
    rw [hjoin_double_card]
    exact hdouble_end_pos_real
  have hqLoop_nonneg : 0 ≤ qLoop := by
    dsimp [qLoop]
    exact le_of_lt (div_pos hloop_end_pos_real hloop_zero_pos_real)
  have hqDouble_nonneg : 0 ≤ qDouble := by
    dsimp [qDouble]
    exact le_of_lt (div_pos hdouble_end_pos_real hdouble_zero_pos_real)
  have htriple_end_nonneg :
      (0 : ℝ) ≤ (Fintype.card (mckayWormaldConfigurationClass (tripleIdx t)) : ℝ) := by
    exact_mod_cast (Nat.zero_le _)
  have hqTriple_nonneg : 0 ≤ qTriple := by
    dsimp [qTriple]
    exact div_nonneg htriple_end_nonneg (le_of_lt htriple_zero_pos_real)
  have hquot_eq : qLoop * qDouble * qTriple =
      (Fintype.card (mckayWormaldConfigurationClass (tripleIdx t)) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass (loopIdx 0)) : ℝ) := by
    dsimp [qLoop, qDouble, qTriple]
    rw [hjoin_loop_card, hjoin_double_card]
    field_simp [ne_of_gt hloop_zero_pos_real, ne_of_gt hloop_end_pos_real,
      ne_of_gt hdouble_end_pos_real]
  have hlow : loopLowerProduct * doubleLowerProduct * tripleLowerProduct ≤
      (Fintype.card (mckayWormaldConfigurationClass (tripleIdx t)) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass (loopIdx 0)) : ℝ) := by
    calc
      loopLowerProduct * doubleLowerProduct * tripleLowerProduct ≤
          qLoop * doubleLowerProduct * tripleLowerProduct := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hloop'.1 hdouble_lower_nonneg)
          htriple_lower_nonneg
      _ ≤ qLoop * qDouble * tripleLowerProduct := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdouble'.1 hqLoop_nonneg)
          htriple_lower_nonneg
      _ ≤ qLoop * qDouble * qTriple := by
        exact mul_le_mul_of_nonneg_left htriple'.1
          (mul_nonneg hqLoop_nonneg hqDouble_nonneg)
      _ = (Fintype.card (mckayWormaldConfigurationClass (tripleIdx t)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (loopIdx 0)) : ℝ) := hquot_eq
  have hupp :
      (Fintype.card (mckayWormaldConfigurationClass (tripleIdx t)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (loopIdx 0)) : ℝ) ≤
        loopUpperProduct * doubleUpperProduct * tripleUpperProduct := by
    calc
      (Fintype.card (mckayWormaldConfigurationClass (tripleIdx t)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (loopIdx 0)) : ℝ) =
          qLoop * qDouble * qTriple := hquot_eq.symm
      _ ≤ qLoop * qDouble * tripleUpperProduct := by
        exact mul_le_mul_of_nonneg_left htriple'.2
          (mul_nonneg hqLoop_nonneg hqDouble_nonneg)
      _ ≤ qLoop * doubleUpperProduct * tripleUpperProduct := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdouble'.2 hqLoop_nonneg)
          htriple_upper_nonneg
      _ ≤ loopUpperProduct * doubleUpperProduct * tripleUpperProduct := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hloop'.2 hdouble_upper_nonneg)
          htriple_upper_nonneg
  constructor
  · exact hlow
  · exact hupp

/-- The class index `(min ell L, min delta D, min t T)`. Taking minima makes the index valid for
all natural numbers `ell, delta, t`; inside the rectangle `ell ≤ L`, `delta ≤ D`, `t ≤ T` it is
the class index `(ell, delta, t)`. -/
def mckayWormaldFixedRectangleClassIndex {n d L D T : ℕ}
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (ell delta t : ℕ) : mckayWormaldClassIndex n d :=
  ⟨⟨min ell L, (Nat.min_le_right _ _).trans_lt hL⟩,
    ⟨⟨min delta D, (Nat.min_le_right _ _).trans_lt hD⟩,
      ⟨min t T, (Nat.min_le_right _ _).trans_lt hT⟩⟩⟩

/-- If the class `(ℓ, δ, t)` in the rectangle is nonempty and the switching residual conditions
hold on the rectangle, then all classes on the paths `(j, 0, 0)` for `j ≤ ℓ`, `(ℓ, j, 0)` for
`j ≤ δ` and `(ℓ, δ, j)` for `j ≤ t` are nonempty. -/
theorem mckayWormald_fixedRectangle_class_path_card_pos_of_target_pos
    {n d L D T ell delta t : ℕ}
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hell : ell ≤ L)
    (hdelta : delta ≤ D)
    (ht : t ≤ T)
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
    (hpos : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t))) :
    (∀ j ≤ ell, 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT j 0 0))) ∧
    (∀ j ≤ delta, 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT ell j 0))) ∧
    (∀ j ≤ t, 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j))) := by
  let loopIdx : ℕ → mckayWormaldClassIndex n d :=
    fun j => mckayWormaldFixedRectangleClassIndex hL hD hT j 0 0
  let doubleIdx : ℕ → mckayWormaldClassIndex n d :=
    fun j => mckayWormaldFixedRectangleClassIndex hL hD hT ell j 0
  let tripleIdx : ℕ → mckayWormaldClassIndex n d :=
    fun j => mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j
  have hloop_pred : ∀ j < ell,
      mckayWormaldClassIndexPred (loopIdx (j + 1)) = loopIdx j := by
    intro j hj
    dsimp [loopIdx]
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldClassIndexPred,
        mckayWormaldFixedRectangleClassIndex,
        Nat.min_eq_left (show j + 1 ≤ L by omega),
        Nat.min_eq_left (show j ≤ L by omega)]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldClassIndexPred,
          mckayWormaldFixedRectangleClassIndex]
      · apply Fin.ext
        simp [mckayWormaldClassIndexPred,
          mckayWormaldFixedRectangleClassIndex]
  have hdouble_pred : ∀ j < delta,
      mckayWormaldClassIndexDoublePred (doubleIdx (j + 1)) = doubleIdx j := by
    intro j hj
    dsimp [doubleIdx]
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldClassIndexDoublePred,
        mckayWormaldFixedRectangleClassIndex]
    · apply Prod.ext
      · apply Fin.ext
        change min (j + 1) D - 1 = min j D
        rw [Nat.min_eq_left (show j + 1 ≤ D by omega),
          Nat.min_eq_left (show j ≤ D by omega)]
        omega
      · apply Fin.ext
        simp [mckayWormaldClassIndexDoublePred,
          mckayWormaldFixedRectangleClassIndex]
  have htriple_pred : ∀ j < t,
      mckayWormaldClassIndexTriplePred (tripleIdx (j + 1)) = tripleIdx j := by
    intro j hj
    dsimp [tripleIdx]
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldClassIndexTriplePred,
        mckayWormaldFixedRectangleClassIndex]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldClassIndexTriplePred,
          mckayWormaldFixedRectangleClassIndex]
      · apply Fin.ext
        change min (j + 1) T - 1 = min j T
        rw [Nat.min_eq_left (show j + 1 ≤ T by omega),
          Nat.min_eq_left (show j ≤ T by omega)]
        omega
  have hloop_pos : ∀ j < ell, 0 < (loopIdx (j + 1)).1.1 := by
    intro j hj
    dsimp [loopIdx]
    have hjBound : j + 1 ≤ L := by omega
    simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hjBound]
  have hdouble_pos : ∀ j < delta, 0 < (doubleIdx (j + 1)).2.1.1 := by
    intro j hj
    dsimp [doubleIdx]
    have hjBound : j + 1 ≤ D := by omega
    simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hjBound]
  have htriple_pos : ∀ j < t, 0 < (tripleIdx (j + 1)).2.2.1 := by
    intro j hj
    dsimp [tripleIdx]
    have hjBound : j + 1 ≤ T := by omega
    simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hjBound]
  have hloop_zero : ∀ j ≤ ell, (loopIdx j).2.2.1 = 0 := by
    intro j hj
    simp [loopIdx, mckayWormaldFixedRectangleClassIndex]
  have hdouble_zero : ∀ j ≤ delta, (doubleIdx j).2.2.1 = 0 := by
    intro j hj
    simp [doubleIdx, mckayWormaldFixedRectangleClassIndex]
  have htriple_path : ∀ j ≤ t, 0 < Fintype.card
      (mckayWormaldConfigurationClass (tripleIdx j)) := by
    intro j hj
    exact Nat.decreasingInduction
      (n := t)
      (motive := fun k _ => 0 < Fintype.card
        (mckayWormaldConfigurationClass (tripleIdx k)))
      (fun k hk ih => by
        rcases hrect ell hell delta hdelta (k + 1) (by omega) with
          ⟨hLres, hLN, hLC, hDres, hDN, hDC, hTres, hTN⟩
        have hTres' : mckayWormaldTSwitchingCollisionCoefficient d <
            mckayWormaldTSwitchingResidual (tripleIdx (k + 1)) := by
          simpa [tripleIdx] using hTres
        have hp :=
          mckayWormaldTSwitching_pred_card_pos_of_card_pos
            (tripleIdx (k + 1)) (htriple_pos k hk) ih hTres'
        rw [htriple_pred k hk] at hp
        exact hp)
      (by
        simpa [tripleIdx, mckayWormaldFixedRectangleClassIndex,
          Nat.min_eq_left ht] using hpos)
      hj
  have hdouble_path : ∀ j ≤ delta, 0 < Fintype.card
      (mckayWormaldConfigurationClass (doubleIdx j)) := by
    intro j hj
    exact Nat.decreasingInduction
      (n := delta)
      (motive := fun k _ => 0 < Fintype.card
        (mckayWormaldConfigurationClass (doubleIdx k)))
      (fun k hk ih => by
        rcases hrect ell hell (k + 1) (by omega) 0 (by omega) with
          ⟨hLres, hLN, hLC, hDres, hDN, hDC, hTres, hTN⟩
        have hDres'' : mckayWormaldDSwitchingCollisionCoefficient d <
            mckayWormaldDSwitchingResidual (doubleIdx (k + 1)) := by
          simpa [doubleIdx] using hDres
        have hp :=
          mckayWormaldDSwitching_pred_card_pos_of_card_pos
            (doubleIdx (k + 1)) (hdouble_pos k hk)
            (hdouble_zero (k + 1) (by omega)) ih hDres''
        rw [hdouble_pred k hk] at hp
        exact hp)
      (by
        have hz := htriple_path 0 (Nat.zero_le _)
        simpa [doubleIdx, tripleIdx] using hz)
      hj
  have hloop_path : ∀ j ≤ ell, 0 < Fintype.card
      (mckayWormaldConfigurationClass (loopIdx j)) := by
    intro j hj
    exact Nat.decreasingInduction
      (n := ell)
      (motive := fun k _ => 0 < Fintype.card
        (mckayWormaldConfigurationClass (loopIdx k)))
      (fun k hk ih => by
        rcases hrect (k + 1) (by omega) 0 (by omega) 0 (by omega) with
          ⟨hLres, hLN, hLC, hDres, hDN, hDC, hTres, hTN⟩
        have hLres' : mckayWormaldLSwitchingCollisionCoefficient d <
            mckayWormaldLSwitchingResidual (loopIdx (k + 1)) := by
          simpa [loopIdx] using hLres
        have hp :=
          mckayWormaldLSwitching_pred_card_pos_of_card_pos
            (loopIdx (k + 1)) (hloop_pos k hk)
            (hloop_zero (k + 1) (by omega)) ih hLres'
        rw [hloop_pred k hk] at hp
        exact hp)
      (by
        have hz := hdouble_path 0 (Nat.zero_le _)
        simpa [loopIdx, doubleIdx] using hz)
      hj
  exact ⟨by simpa [loopIdx] using hloop_path,
    by simpa [doubleIdx] using hdouble_path,
    by simpa [tripleIdx] using htriple_path⟩

set_option maxHeartbeats 4800000 in
/-- Two-sided bound on `|C_{ℓ,δ,t}| / |C_{0,0,0}|` for a class in the rectangle, assuming all
classes of the rectangle are nonempty: the ratio lies between the products of the lower and upper
switching bounds along the loop path `(j, 0, 0)`, the double-link path `(ℓ, j, 0)` and the
triple-link path `(ℓ, δ, j)`. -/
theorem mckayWormald_fixedRectangle_class_ratio_box_bounds
    {n d L D T ell delta t : ℕ}
    (hd : 3 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hell : ell ≤ L)
    (hdelta : delta ≤ D)
    (ht : t ≤ T)
    (hcard : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)))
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
    (hlower_loop : ∀ j < ell,
      0 ≤ 1 -
        4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
          (mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT (j + 1) 0 0) : ℝ))
    (hlower_double : ∀ j < delta,
      0 ≤ 1 -
        2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
          4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
          (((d : ℝ) - 1) *
            (mckayWormaldDSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT ell (j + 1) 0) : ℝ)))
    (hlower_triple : ∀ j < t,
      0 ≤ 1 -
        2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
          16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
          (((d : ℝ) - 1) * ((d : ℝ) - 2) *
            (mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta (j + 1)) : ℝ)))
    :
    (∏ j ∈ Finset.range ell,
      ((d : ℝ) - 1) /
          (2 * ((mckayWormaldFixedRectangleClassIndex hL hD hT
            (j + 1) 0 0).1.1 : ℝ)) *
        (1 -
          4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
            (mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT
                (j + 1) 0 0) : ℝ))) *
      (∏ j ∈ Finset.range delta,
        ((d : ℝ) - 1) ^ 2 /
            (4 * ((mckayWormaldFixedRectangleClassIndex hL hD hT
              ell (j + 1) 0).2.1.1 : ℝ)) *
          (1 -
            2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
              4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
              (((d : ℝ) - 1) *
                (mckayWormaldDSwitchingResidual
                  (mckayWormaldFixedRectangleClassIndex hL hD hT
                    ell (j + 1) 0) : ℝ)))) *
      (∏ j ∈ Finset.range t,
        ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
            (12 * ((mckayWormaldFixedRectangleClassIndex hL hD hT
              ell delta (j + 1)).2.2.1 : ℝ) *
              (mckayWormaldTSwitchingResidual
                (mckayWormaldFixedRectangleClassIndex hL hD hT
                  ell delta (j + 1)) : ℝ)) *
          (1 -
            2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
              16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
              (((d : ℝ) - 1) * ((d : ℝ) - 2) *
                (mckayWormaldTSwitchingResidual
                  (mckayWormaldFixedRectangleClassIndex hL hD hT
                    ell delta (j + 1)) : ℝ)))) ≤
      (Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ) ∧
    (Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ) ≤
      (∏ j ∈ Finset.range ell,
        ((d : ℝ) - 1) /
            (2 * ((mckayWormaldFixedRectangleClassIndex hL hD hT
              (j + 1) 0 0).1.1 : ℝ)) *
          (1 +
            2 * (((2 * L + 4 * D +
              mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
              (mckayWormaldLSwitchingResidual
                (mckayWormaldFixedRectangleClassIndex hL hD hT
                  (j + 1) 0 0) : ℝ))) *
      (∏ j ∈ Finset.range delta,
        ((d : ℝ) - 1) ^ 2 /
            (4 * ((mckayWormaldFixedRectangleClassIndex hL hD hT
              ell (j + 1) 0).2.1.1 : ℝ)) *
          (1 +
            2 * (((6 * L + 12 * D +
              mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
              (mckayWormaldDSwitchingResidual
                (mckayWormaldFixedRectangleClassIndex hL hD hT
                  ell (j + 1) 0) : ℝ))) *
      (∏ j ∈ Finset.range t,
        ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
            (12 * ((mckayWormaldFixedRectangleClassIndex hL hD hT
              ell delta (j + 1)).2.2.1 : ℝ) *
              (mckayWormaldTSwitchingResidual
                (mckayWormaldFixedRectangleClassIndex hL hD hT
                  ell delta (j + 1)) : ℝ)) *
          (1 +
            (((2 * (2 * L + 4 * D + 6 * T) +
                mckayWormaldTSwitchingCollisionCoefficient d) *
                mckayWormaldTSwitchingResidual
                  (mckayWormaldFixedRectangleClassIndex hL hD hT
                    ell delta (j + 1)) +
              (2 * L + 4 * D + 6 * T) ^ 2 : ℕ) : ℝ) /
              ((mckayWormaldTSwitchingResidual
                  (mckayWormaldFixedRectangleClassIndex hL hD hT
                    ell delta (j + 1)) : ℝ) *
                ((mckayWormaldTSwitchingResidual
                  (mckayWormaldFixedRectangleClassIndex hL hD hT
                    ell delta (j + 1)) -
                  mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ)))) := by
  let loopIdx : ℕ → mckayWormaldClassIndex n d :=
    fun j => mckayWormaldFixedRectangleClassIndex hL hD hT j 0 0
  let doubleIdx : ℕ → mckayWormaldClassIndex n d :=
    fun j => mckayWormaldFixedRectangleClassIndex hL hD hT ell j 0
  let tripleIdx : ℕ → mckayWormaldClassIndex n d :=
    fun j => mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j
  let loopLower : ℕ → ℝ := fun j =>
    ((d : ℝ) - 1) / (2 * ((loopIdx (j + 1)).1.1 : ℝ)) *
      (1 -
        4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
          (mckayWormaldLSwitchingResidual (loopIdx (j + 1)) : ℝ))
  let loopUpper : ℕ → ℝ := fun j =>
    ((d : ℝ) - 1) / (2 * ((loopIdx (j + 1)).1.1 : ℝ)) *
      (1 +
        2 * (((2 * L + 4 * D +
          mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
          (mckayWormaldLSwitchingResidual (loopIdx (j + 1)) : ℝ))
  let doubleLower : ℕ → ℝ := fun j =>
    ((d : ℝ) - 1) ^ 2 / (4 * ((doubleIdx (j + 1)).2.1.1 : ℝ)) *
      (1 -
        2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
          4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
          (((d : ℝ) - 1) *
            (mckayWormaldDSwitchingResidual (doubleIdx (j + 1)) : ℝ)))
  let doubleUpper : ℕ → ℝ := fun j =>
    ((d : ℝ) - 1) ^ 2 / (4 * ((doubleIdx (j + 1)).2.1.1 : ℝ)) *
      (1 +
        2 * (((6 * L + 12 * D +
          mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
          (mckayWormaldDSwitchingResidual (doubleIdx (j + 1)) : ℝ))
  let tripleLower : ℕ → ℝ := fun j =>
    ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
        (12 * ((tripleIdx (j + 1)).2.2.1 : ℝ) *
          (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ)) *
      (1 -
        2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
          16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
          (((d : ℝ) - 1) * ((d : ℝ) - 2) *
            (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ)))
  let tripleUpper : ℕ → ℝ := fun j =>
    ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
        (12 * ((tripleIdx (j + 1)).2.2.1 : ℝ) *
          (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ)) *
      (1 +
        (((2 * (2 * L + 4 * D + 6 * T) +
            mckayWormaldTSwitchingCollisionCoefficient d) *
            mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) +
          (2 * L + 4 * D + 6 * T) ^ 2 : ℕ) : ℝ) /
          ((mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ) *
            ((mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) -
              mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ)))
  have hloop_pred : ∀ j < ell, mckayWormaldClassIndexPred (loopIdx (j + 1)) = loopIdx j := by
    intro j hj
    dsimp [loopIdx]
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldClassIndexPred, mckayWormaldFixedRectangleClassIndex,
        Nat.min_eq_left (show j + 1 ≤ L by omega),
        Nat.min_eq_left (show j ≤ L by omega)]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldClassIndexPred, mckayWormaldFixedRectangleClassIndex]
      · apply Fin.ext
        simp [mckayWormaldClassIndexPred, mckayWormaldFixedRectangleClassIndex]
  have hdouble_pred : ∀ j < delta,
      mckayWormaldClassIndexDoublePred (doubleIdx (j + 1)) = doubleIdx j := by
    intro j hj
    dsimp [doubleIdx]
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldClassIndexDoublePred,
        mckayWormaldFixedRectangleClassIndex]
    · apply Prod.ext
      · apply Fin.ext
        change min (j + 1) D - 1 = min j D
        rw [Nat.min_eq_left (show j + 1 ≤ D by omega),
          Nat.min_eq_left (show j ≤ D by omega)]
        omega
      · apply Fin.ext
        simp [mckayWormaldClassIndexDoublePred,
          mckayWormaldFixedRectangleClassIndex]
  have htriple_pred : ∀ j < t,
      mckayWormaldClassIndexTriplePred (tripleIdx (j + 1)) = tripleIdx j := by
    intro j hj
    dsimp [tripleIdx]
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldClassIndexTriplePred,
        mckayWormaldFixedRectangleClassIndex]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldClassIndexTriplePred,
          mckayWormaldFixedRectangleClassIndex]
      · apply Fin.ext
        change min (j + 1) T - 1 = min j T
        rw [Nat.min_eq_left (show j + 1 ≤ T by omega),
          Nat.min_eq_left (show j ≤ T by omega)]
        omega
  have hloop_card : ∀ j ≤ ell,
      0 < Fintype.card (mckayWormaldConfigurationClass (loopIdx j)) := by
    intro j hj
    dsimp [loopIdx]
    exact hcard j (by omega) 0 (by omega) 0 (by omega)
  have hdouble_card : ∀ j ≤ delta,
      0 < Fintype.card (mckayWormaldConfigurationClass (doubleIdx j)) := by
    intro j hj
    dsimp [doubleIdx]
    exact hcard ell (by omega) j (by omega) 0 (by omega)
  have htriple_card : ∀ j ≤ t,
      0 < Fintype.card (mckayWormaldConfigurationClass (tripleIdx j)) := by
    intro j hj
    dsimp [tripleIdx]
    exact hcard ell (by omega) delta (by omega) j (by omega)
  have hloop_pos : ∀ j < ell, 0 < (loopIdx (j + 1)).1.1 := by
    intro j hj
    dsimp [loopIdx]
    have hjBound : j + 1 ≤ L := by omega
    simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hjBound]
  have hdouble_pos : ∀ j < delta, 0 < (doubleIdx (j + 1)).2.1.1 := by
    intro j hj
    dsimp [doubleIdx]
    have hjBound : j + 1 ≤ D := by omega
    simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hjBound]
  have htriple_pos : ∀ j < t, 0 < (tripleIdx (j + 1)).2.2.1 := by
    intro j hj
    dsimp [tripleIdx]
    have hjBound : j + 1 ≤ T := by omega
    simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hjBound]
  have hloop_zero : ∀ j ≤ ell, (loopIdx j).2.2.1 = 0 := by
    intro j hj
    simp [loopIdx, mckayWormaldFixedRectangleClassIndex]
  have hdouble_zero : ∀ j ≤ delta, (doubleIdx j).2.2.1 = 0 := by
    intro j hj
    simp [doubleIdx, mckayWormaldFixedRectangleClassIndex]
  have hloop_rect : ∀ j ≤ ell,
      (loopIdx j).1.1 ≤ L ∧
        (loopIdx j).2.1.1 ≤ D ∧
        mckayWormaldLSwitchingCollisionCoefficient d <
          mckayWormaldLSwitchingResidual (loopIdx j) ∧
        n * d ≤ 2 * mckayWormaldLSwitchingResidual (loopIdx j) ∧
        2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
          mckayWormaldLSwitchingResidual (loopIdx j) := by
    intro j hj
    have hjL : j ≤ L := le_trans hj hell
    rcases hrect j hjL 0 (Nat.zero_le _) 0 (Nat.zero_le _) with
      ⟨hLres, hLN, hLC, hDres, hDN, hDC, hTres, hTN⟩
    refine ⟨?_, ?_, hLres, hLN, hLC⟩
    · change min j L ≤ L
      exact Nat.min_le_right _ _
    · change min 0 D ≤ D
      exact Nat.min_le_right _ _
  have hdouble_rect : ∀ j ≤ delta,
      (doubleIdx j).1.1 ≤ L ∧
        (doubleIdx j).2.1.1 ≤ D ∧
        mckayWormaldDSwitchingCollisionCoefficient d <
          mckayWormaldDSwitchingResidual (doubleIdx j) ∧
        n * d ≤ 2 * mckayWormaldDSwitchingResidual (doubleIdx j) ∧
        2 * mckayWormaldDSwitchingCollisionCoefficient d ≤
          mckayWormaldDSwitchingResidual (doubleIdx j) := by
    intro j hj
    have hjD : j ≤ D := le_trans hj hdelta
    rcases hrect ell hell j hjD 0 (Nat.zero_le _) with
      ⟨hLres, hLN, hLC, hDres, hDN, hDC, hTres, hTN⟩
    refine ⟨?_, ?_, hDres, hDN, hDC⟩
    · change min ell L ≤ L
      exact Nat.min_le_right _ _
    · change min j D ≤ D
      exact Nat.min_le_right _ _
  have htriple_rect : ∀ j ≤ t,
      (tripleIdx j).1.1 ≤ L ∧
        (tripleIdx j).2.1.1 ≤ D ∧
        (tripleIdx j).2.2.1 ≤ T ∧
        mckayWormaldTSwitchingCollisionCoefficient d <
          mckayWormaldTSwitchingResidual (tripleIdx j) ∧
        n * d ≤ 2 * mckayWormaldTSwitchingResidual (tripleIdx j) := by
    intro j hj
    have hjT : j ≤ T := le_trans hj ht
    rcases hrect ell hell delta hdelta j hjT with
      ⟨hLres, hLN, hLC, hDres, hDN, hDC, hTres, hTN⟩
    refine ⟨?_, ?_, ?_, hTres, hTN⟩
    · change min ell L ≤ L
      exact Nat.min_le_right _ _
    · change min delta D ≤ D
      exact Nat.min_le_right _ _
    · change min j T ≤ T
      exact Nat.min_le_right _ _
  have hloop_chain :=
    mckayWormaldLSwitching_class_ratio_chain_uniform_bounds
      (idx := loopIdx) (ell := ell) (L := L) (D := D) (hd := by omega)
      hloop_pred hloop_pos hloop_zero hloop_card hloop_rect hlower_loop
  have hdouble_chain :=
    mckayWormaldDSwitching_class_ratio_chain_uniform_bounds
      (idx := doubleIdx) (ell := delta) (L := L) (D := D) (hd := by omega)
      hdouble_pred hdouble_pos hdouble_zero hdouble_card hdouble_rect
      hlower_double
  have htriple_chain :=
    mckayWormaldTSwitching_class_ratio_chain_uniform_bounds
      (idx := tripleIdx) (t := t) (L := L) (D := D) (T := T) (hd := hd)
      htriple_pred htriple_pos htriple_card htriple_rect hlower_triple
  have hloop :
      (∏ j ∈ Finset.range ell, loopLower j) ≤
          (Fintype.card (mckayWormaldConfigurationClass (loopIdx ell)) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass (loopIdx 0)) : ℝ) ∧
        (Fintype.card (mckayWormaldConfigurationClass (loopIdx ell)) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass (loopIdx 0)) : ℝ) ≤
          ∏ j ∈ Finset.range ell, loopUpper j := by
    simpa [loopLower, loopUpper] using hloop_chain
  have hdouble :
      (∏ j ∈ Finset.range delta, doubleLower j) ≤
          (Fintype.card (mckayWormaldConfigurationClass (doubleIdx delta)) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ) ∧
        (Fintype.card (mckayWormaldConfigurationClass (doubleIdx delta)) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ) ≤
          ∏ j ∈ Finset.range delta, doubleUpper j := by
    simpa [doubleLower, doubleUpper] using hdouble_chain
  have htriple :
      (∏ j ∈ Finset.range t, tripleLower j) ≤
          (Fintype.card (mckayWormaldConfigurationClass (tripleIdx t)) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass (tripleIdx 0)) : ℝ) ∧
        (Fintype.card (mckayWormaldConfigurationClass (tripleIdx t)) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass (tripleIdx 0)) : ℝ) ≤
          ∏ j ∈ Finset.range t, tripleUpper j := by
    simpa [tripleLower, tripleUpper] using htriple_chain
  have hdouble_lower_nonneg :
      0 ≤ ∏ j ∈ Finset.range delta, doubleLower j := by
    apply Finset.prod_nonneg
    intro j hj
    have hjlt : j < delta := Finset.mem_range.mp hj
    dsimp [doubleLower]
    have hmain : (0 : ℝ) ≤
        ((d : ℝ) - 1) ^ 2 /
          (4 * ((doubleIdx (j + 1)).2.1.1 : ℝ)) := by
      have hd1' : (1 : ℝ) < (d : ℝ) := by
        exact_mod_cast (show 1 < d by omega)
      have hi : (0 : ℝ) < ((doubleIdx (j + 1)).2.1.1 : ℝ) := by
        exact_mod_cast hdouble_pos j hjlt
      positivity
    exact mul_nonneg hmain (hlower_double j hjlt)
  have hdouble_upper_nonneg :
      0 ≤ ∏ j ∈ Finset.range delta, doubleUpper j := by
    apply Finset.prod_nonneg
    intro j hj
    have hjlt : j < delta := Finset.mem_range.mp hj
    dsimp [doubleUpper]
    have hmain : (0 : ℝ) ≤
        ((d : ℝ) - 1) ^ 2 /
          (4 * ((doubleIdx (j + 1)).2.1.1 : ℝ)) := by
      have hd1' : (1 : ℝ) < (d : ℝ) := by
        exact_mod_cast (show 1 < d by omega)
      have hi : (0 : ℝ) < ((doubleIdx (j + 1)).2.1.1 : ℝ) := by
        exact_mod_cast hdouble_pos j hjlt
      positivity
    have hR : 0 < mckayWormaldDSwitchingResidual (doubleIdx (j + 1)) :=
      lt_of_le_of_lt (Nat.zero_le _)
        (hdouble_rect (j + 1) (by omega)).2.2.1
    have hRreal : (0 : ℝ) <
        (mckayWormaldDSwitchingResidual (doubleIdx (j + 1)) : ℝ) := by
      exact_mod_cast hR
    have hnum : (0 : ℝ) ≤
        2 * (((6 * L + 12 * D +
          mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) := by
      positivity
    have hcorr : (0 : ℝ) ≤
        1 + 2 * (((6 * L + 12 * D +
          mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
          (mckayWormaldDSwitchingResidual (doubleIdx (j + 1)) : ℝ) := by
      exact add_nonneg (by norm_num)
        (div_nonneg hnum (le_of_lt hRreal))
    exact mul_nonneg hmain hcorr
  have htriple_lower_nonneg :
      0 ≤ ∏ j ∈ Finset.range t, tripleLower j := by
    apply Finset.prod_nonneg
    intro j hj
    have hjlt : j < t := Finset.mem_range.mp hj
    dsimp [tripleLower]
    have hR : 0 < mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) :=
      lt_of_le_of_lt (Nat.zero_le _)
        (htriple_rect (j + 1) (by omega)).2.2.2.1
    have htR : (0 : ℝ) < ((tripleIdx (j + 1)).2.2.1 : ℝ) := by
      exact_mod_cast htriple_pos j hjlt
    have hRR : (0 : ℝ) <
        (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ) := by
      exact_mod_cast hR
    have hmain : (0 : ℝ) ≤
        ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
          (12 * ((tripleIdx (j + 1)).2.2.1 : ℝ) *
            (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ)) := by
      exact div_nonneg
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt htR))
          (le_of_lt hRR))
    exact mul_nonneg hmain (hlower_triple j hjlt)
  have htriple_upper_nonneg :
      0 ≤ ∏ j ∈ Finset.range t, tripleUpper j := by
    apply Finset.prod_nonneg
    intro j hj
    have hjlt : j < t := Finset.mem_range.mp hj
    dsimp [tripleUpper]
    have hR : 0 < mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) :=
      lt_of_le_of_lt (Nat.zero_le _)
        (htriple_rect (j + 1) (by omega)).2.2.2.1
    have hRC : 0 <
        mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) -
          mckayWormaldTSwitchingCollisionCoefficient d :=
      Nat.sub_pos_of_lt (htriple_rect (j + 1) (by omega)).2.2.2.1
    have htR : (0 : ℝ) < ((tripleIdx (j + 1)).2.2.1 : ℝ) := by
      exact_mod_cast htriple_pos j hjlt
    have hRR : (0 : ℝ) <
        (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ) := by
      exact_mod_cast hR
    have hRCR : (0 : ℝ) <
        ((mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) -
          mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ) := by
      exact_mod_cast hRC
    have hmain : (0 : ℝ) ≤
        ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
          (12 * ((tripleIdx (j + 1)).2.2.1 : ℝ) *
            (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ)) := by
      exact div_nonneg
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt htR))
          (le_of_lt hRR))
    have hnum : (0 : ℝ) ≤
        (((2 * (2 * L + 4 * D + 6 * T) +
          mckayWormaldTSwitchingCollisionCoefficient d) *
          mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) +
          (2 * L + 4 * D + 6 * T) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.zero_le _)
    have hden : (0 : ℝ) <
        (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ) *
          ((mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) -
            mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ) :=
      mul_pos hRR hRCR
    have hcorr : (0 : ℝ) ≤
        1 + (((2 * (2 * L + 4 * D + 6 * T) +
          mckayWormaldTSwitchingCollisionCoefficient d) *
          mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) +
          (2 * L + 4 * D + 6 * T) ^ 2 : ℕ) : ℝ) /
          ((mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ) *
            ((mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) -
              mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ)) := by
      exact add_nonneg (by norm_num)
        (div_nonneg hnum (le_of_lt hden))
    exact mul_nonneg hmain hcorr
  have hbox :=
    mckayWormald_class_ratio_box_accumulation
      (loopIdx := loopIdx) (doubleIdx := doubleIdx) (tripleIdx := tripleIdx)
      (loopLower := loopLower) (loopUpper := loopUpper)
      (doubleLower := doubleLower) (doubleUpper := doubleUpper)
      (tripleLower := tripleLower) (tripleUpper := tripleUpper)
      (hjoin_loop := rfl) (hjoin_double := rfl)
      (hloop := hloop) (hdouble := hdouble) (htriple := htriple)
      (hdouble_lower_nonneg := hdouble_lower_nonneg)
      (hdouble_upper_nonneg := hdouble_upper_nonneg)
      (htriple_lower_nonneg := htriple_lower_nonneg)
      (htriple_upper_nonneg := htriple_upper_nonneg)
      (hloop_zero_pos := hloop_card 0 (by omega))
      (hloop_end_pos := hloop_card ell (by omega))
      (hdouble_end_pos := hdouble_card delta (by omega))
  exact hbox

/-- The lower bound on `|C_{ℓ,δ,t}| / |C_{0,0,0}|` from
`mckayWormald_fixedRectangle_class_ratio_box_bounds`: the product of the lower loop, double-link
and triple-link switching bounds along the three paths. -/
def mckayWormaldFixedRectangleLowerEnvelope
    {n d L D T : ℕ}
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (ell delta t : ℕ) : ℝ :=
  (∏ j ∈ Finset.range ell,
      ((d : ℝ) - 1) /
          (2 * ((mckayWormaldFixedRectangleClassIndex hL hD hT
            (j + 1) 0 0).1.1 : ℝ)) *
        (1 -
          4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
            (mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT
                (j + 1) 0 0) : ℝ))) *
    (∏ j ∈ Finset.range delta,
      ((d : ℝ) - 1) ^ 2 /
          (4 * ((mckayWormaldFixedRectangleClassIndex hL hD hT
            ell (j + 1) 0).2.1.1 : ℝ)) *
        (1 -
          2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
            4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
            (((d : ℝ) - 1) *
              (mckayWormaldDSwitchingResidual
                (mckayWormaldFixedRectangleClassIndex hL hD hT
                  ell (j + 1) 0) : ℝ)))) *
    (∏ j ∈ Finset.range t,
      ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
          (12 * ((mckayWormaldFixedRectangleClassIndex hL hD hT
            ell delta (j + 1)).2.2.1 : ℝ) *
            (mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT
                ell delta (j + 1)) : ℝ)) *
        (1 -
          2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
            16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
            (((d : ℝ) - 1) * ((d : ℝ) - 2) *
              (mckayWormaldTSwitchingResidual
                (mckayWormaldFixedRectangleClassIndex hL hD hT
                  ell delta (j + 1)) : ℝ))))

/-- The upper bound on `|C_{ℓ,δ,t}| / |C_{0,0,0}|` from
`mckayWormald_fixedRectangle_class_ratio_box_bounds`: the product of the upper loop, double-link
and triple-link switching bounds along the three paths. -/
def mckayWormaldFixedRectangleUpperEnvelope
    {n d L D T : ℕ}
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (ell delta t : ℕ) : ℝ :=
  (∏ j ∈ Finset.range ell,
      ((d : ℝ) - 1) /
          (2 * ((mckayWormaldFixedRectangleClassIndex hL hD hT
            (j + 1) 0 0).1.1 : ℝ)) *
        (1 +
          2 * (((2 * L + 4 * D +
            mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
            (mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT
                (j + 1) 0 0) : ℝ))) *
    (∏ j ∈ Finset.range delta,
      ((d : ℝ) - 1) ^ 2 /
          (4 * ((mckayWormaldFixedRectangleClassIndex hL hD hT
            ell (j + 1) 0).2.1.1 : ℝ)) *
        (1 +
          2 * (((6 * L + 12 * D +
            mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
            (mckayWormaldDSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT
                ell (j + 1) 0) : ℝ))) *
    (∏ j ∈ Finset.range t,
      ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
          (12 * ((mckayWormaldFixedRectangleClassIndex hL hD hT
            ell delta (j + 1)).2.2.1 : ℝ) *
            (mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT
                ell delta (j + 1)) : ℝ)) *
        (1 +
          (((2 * (2 * L + 4 * D + 6 * T) +
                mckayWormaldTSwitchingCollisionCoefficient d) *
                mckayWormaldTSwitchingResidual
                  (mckayWormaldFixedRectangleClassIndex hL hD hT
                    ell delta (j + 1)) +
              (2 * L + 4 * D + 6 * T) ^ 2 : ℕ) : ℝ) /
            ((mckayWormaldTSwitchingResidual
                (mckayWormaldFixedRectangleClassIndex hL hD hT
                  ell delta (j + 1)) : ℝ) *
              ((mckayWormaldTSwitchingResidual
                (mckayWormaldFixedRectangleClassIndex hL hD hT
                  ell delta (j + 1)) -
                mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ))))

/-- Under the residual conditions on the rectangle, the upper envelope is nonnegative, whether or
not the corresponding class is empty. -/
theorem mckayWormaldFixedRectangleUpperEnvelope_nonneg
    {n d L D T ell delta t : ℕ}
    (hd : 3 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hell : ell ≤ L)
    (hdelta : delta ≤ D)
    (ht : t ≤ T)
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
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)) :
    0 ≤ mckayWormaldFixedRectangleUpperEnvelope hL hD hT ell delta t := by
  have hloop_nonneg :
      0 ≤ ∏ j ∈ Finset.range ell,
        ((d : ℝ) - 1) /
            (2 * ((mckayWormaldFixedRectangleClassIndex hL hD hT
              (j + 1) 0 0).1.1 : ℝ)) *
          (1 + 2 * (((2 * L + 4 * D +
            mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
            (mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT
                (j + 1) 0 0) : ℝ)) := by
    apply Finset.prod_nonneg
    intro j hj
    have hjlt : j < ell := Finset.mem_range.mp hj
    rcases hrect (j + 1) (by omega) 0 (by omega) 0 (by omega) with
      ⟨hLres, hLN, hLC, hDres, hDN, hDC, hTres, hTN⟩
    have hR : 0 < mckayWormaldLSwitchingResidual
        (mckayWormaldFixedRectangleClassIndex hL hD hT (j + 1) 0 0) :=
      lt_of_le_of_lt (Nat.zero_le _) hLres
    have hRreal : (0 : ℝ) <
        (mckayWormaldLSwitchingResidual
          (mckayWormaldFixedRectangleClassIndex hL hD hT
            (j + 1) 0 0) : ℝ) := by
      exact_mod_cast hR
    have hcoord : 0 <
        (mckayWormaldFixedRectangleClassIndex hL hD hT
          (j + 1) 0 0).1.1 := by
      have hjBound : j + 1 ≤ L := by omega
      simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hjBound]
    have hi : (0 : ℝ) <
        ((mckayWormaldFixedRectangleClassIndex hL hD hT
          (j + 1) 0 0).1.1 : ℝ) := by
      exact_mod_cast hcoord
    have hd1' : (1 : ℝ) < (d : ℝ) := by
      exact_mod_cast (show 1 < d by omega)
    positivity
  have hdouble_nonneg :
      0 ≤ ∏ j ∈ Finset.range delta,
        ((d : ℝ) - 1) ^ 2 /
            (4 * ((mckayWormaldFixedRectangleClassIndex hL hD hT
              ell (j + 1) 0).2.1.1 : ℝ)) *
          (1 + 2 * (((6 * L + 12 * D +
            mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
            (mckayWormaldDSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT
                ell (j + 1) 0) : ℝ)) := by
    apply Finset.prod_nonneg
    intro j hj
    have hjlt : j < delta := Finset.mem_range.mp hj
    rcases hrect ell hell (j + 1) (by omega) 0 (by omega) with
      ⟨hLres, hLN, hLC, hDres, hDN, hDC, hTres, hTN⟩
    have hR : 0 < mckayWormaldDSwitchingResidual
        (mckayWormaldFixedRectangleClassIndex hL hD hT ell (j + 1) 0) :=
      lt_of_le_of_lt (Nat.zero_le _) hDres
    have hRreal : (0 : ℝ) <
        (mckayWormaldDSwitchingResidual
          (mckayWormaldFixedRectangleClassIndex hL hD hT
            ell (j + 1) 0) : ℝ) := by
      exact_mod_cast hR
    have hcoord : 0 <
        (mckayWormaldFixedRectangleClassIndex hL hD hT
          ell (j + 1) 0).2.1.1 := by
      have hjBound : j + 1 ≤ D := by omega
      simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hjBound]
    have hi : (0 : ℝ) <
        ((mckayWormaldFixedRectangleClassIndex hL hD hT
          ell (j + 1) 0).2.1.1 : ℝ) := by
      exact_mod_cast hcoord
    have hd1' : (1 : ℝ) < (d : ℝ) := by
      exact_mod_cast (show 1 < d by omega)
    positivity
  have htriple_nonneg :
      0 ≤ ∏ j ∈ Finset.range t,
        ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
            (12 * ((mckayWormaldFixedRectangleClassIndex hL hD hT
              ell delta (j + 1)).2.2.1 : ℝ) *
              (mckayWormaldTSwitchingResidual
                (mckayWormaldFixedRectangleClassIndex hL hD hT
                  ell delta (j + 1)) : ℝ)) *
          (1 + (((2 * (2 * L + 4 * D + 6 * T) +
            mckayWormaldTSwitchingCollisionCoefficient d) *
              mckayWormaldTSwitchingResidual
                (mckayWormaldFixedRectangleClassIndex hL hD hT
                  ell delta (j + 1)) +
            (2 * L + 4 * D + 6 * T) ^ 2 : ℕ) : ℝ) /
            ((mckayWormaldTSwitchingResidual
                (mckayWormaldFixedRectangleClassIndex hL hD hT
                  ell delta (j + 1)) : ℝ) *
              ((mckayWormaldTSwitchingResidual
                (mckayWormaldFixedRectangleClassIndex hL hD hT
                  ell delta (j + 1)) -
                mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ))) := by
    apply Finset.prod_nonneg
    intro j hj
    have hjlt : j < t := Finset.mem_range.mp hj
    rcases hrect ell hell delta hdelta j (by omega) with
      ⟨hLres, hLN, hLC, hDres, hDN, hDC, hTres, hTN⟩
    have hR : 0 < mckayWormaldTSwitchingResidual
        (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j) :=
      lt_of_le_of_lt (Nat.zero_le _) hTres
    have hRC : 0 <
        mckayWormaldTSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j) -
          mckayWormaldTSwitchingCollisionCoefficient d :=
      Nat.sub_pos_of_lt hTres
    have hcoord : 0 <
        (mckayWormaldFixedRectangleClassIndex hL hD hT
          ell delta (j + 1)).2.2.1 := by
      have hjBound : j + 1 ≤ T := by omega
      simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hjBound]
    have hi : (0 : ℝ) <
        ((mckayWormaldFixedRectangleClassIndex hL hD hT
          ell delta (j + 1)).2.2.1 : ℝ) := by
      exact_mod_cast hcoord
    have hRreal : (0 : ℝ) <
        (mckayWormaldTSwitchingResidual
          (mckayWormaldFixedRectangleClassIndex hL hD hT
            ell delta (j + 1)) : ℝ) := by
      exact_mod_cast (show 0 < mckayWormaldTSwitchingResidual
        (mckayWormaldFixedRectangleClassIndex hL hD hT
          ell delta (j + 1)) by
          exact lt_of_le_of_lt (Nat.zero_le _) (by
            exact (hrect ell hell delta hdelta (j + 1) (by omega)).2.2.2.2.2.2.1))
    have hRCR : (0 : ℝ) <
        ((mckayWormaldTSwitchingResidual
          (mckayWormaldFixedRectangleClassIndex hL hD hT
            ell delta (j + 1)) -
          mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ) := by
      exact_mod_cast (show 0 <
        mckayWormaldTSwitchingResidual
          (mckayWormaldFixedRectangleClassIndex hL hD hT
            ell delta (j + 1)) -
          mckayWormaldTSwitchingCollisionCoefficient d by
        exact Nat.sub_pos_of_lt
          (hrect ell hell delta hdelta (j + 1) (by omega)).2.2.2.2.2.2.1)
    have hd1' : (1 : ℝ) < (d : ℝ) := by
      exact_mod_cast (show 1 < d by omega)
    positivity
  simpa [mckayWormaldFixedRectangleUpperEnvelope] using
    (mul_nonneg (mul_nonneg hloop_nonneg hdouble_nonneg) htriple_nonneg)

set_option maxHeartbeats 9600000 in
/-- The upper bound `|C_{ℓ,δ,t}| / |C_{0,0,0}| ≤ mckayWormaldFixedRectangleUpperEnvelope`, assuming
that the classes on the three paths are nonempty; no lower-endpoint conditions are needed. The three
upper chains are telescoped separately and joined through the classes `(ℓ, 0, 0)` and
`(ℓ, δ, 0)`. -/
theorem mckayWormald_fixedRectangle_class_ratio_box_upper_bound
    {n d L D T ell delta t : ℕ}
    (hd : 3 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hell : ell ≤ L)
    (hdelta : delta ≤ D)
    (ht : t ≤ T)
    (hloop_card : ∀ j ≤ ell,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT j 0 0)))
    (hdouble_card : ∀ j ≤ delta,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT ell j 0)))
    (htriple_card : ∀ j ≤ t,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j)))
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
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)) :
    (Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ) ≤
      mckayWormaldFixedRectangleUpperEnvelope hL hD hT ell delta t := by
  let loopIdx : ℕ → mckayWormaldClassIndex n d :=
    fun j => mckayWormaldFixedRectangleClassIndex hL hD hT j 0 0
  let doubleIdx : ℕ → mckayWormaldClassIndex n d :=
    fun j => mckayWormaldFixedRectangleClassIndex hL hD hT ell j 0
  let tripleIdx : ℕ → mckayWormaldClassIndex n d :=
    fun j => mckayWormaldFixedRectangleClassIndex hL hD hT ell delta j
  let loopUpper : ℕ → ℝ := fun j =>
    ((d : ℝ) - 1) / (2 * ((loopIdx (j + 1)).1.1 : ℝ)) *
      (1 +
        2 * (((2 * L + 4 * D +
          mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
          (mckayWormaldLSwitchingResidual (loopIdx (j + 1)) : ℝ))
  let doubleUpper : ℕ → ℝ := fun j =>
    ((d : ℝ) - 1) ^ 2 / (4 * ((doubleIdx (j + 1)).2.1.1 : ℝ)) *
      (1 +
        2 * (((6 * L + 12 * D +
          mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
          (mckayWormaldDSwitchingResidual (doubleIdx (j + 1)) : ℝ))
  let tripleUpper : ℕ → ℝ := fun j =>
    ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
        (12 * ((tripleIdx (j + 1)).2.2.1 : ℝ) *
          (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ)) *
      (1 +
        (((2 * (2 * L + 4 * D + 6 * T) +
            mckayWormaldTSwitchingCollisionCoefficient d) *
            mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) +
          (2 * L + 4 * D + 6 * T) ^ 2 : ℕ) : ℝ) /
          ((mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ) *
            ((mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) -
              mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ)))
  let loopUpperProduct : ℝ := ∏ j ∈ Finset.range ell, loopUpper j
  let doubleUpperProduct : ℝ := ∏ j ∈ Finset.range delta, doubleUpper j
  let tripleUpperProduct : ℝ := ∏ j ∈ Finset.range t, tripleUpper j
  have hloop_pred : ∀ j < ell,
      mckayWormaldClassIndexPred (loopIdx (j + 1)) = loopIdx j := by
    intro j hj
    dsimp [loopIdx]
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldClassIndexPred,
        mckayWormaldFixedRectangleClassIndex,
        Nat.min_eq_left (show j + 1 ≤ L by omega),
        Nat.min_eq_left (show j ≤ L by omega)]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldClassIndexPred,
          mckayWormaldFixedRectangleClassIndex]
      · apply Fin.ext
        simp [mckayWormaldClassIndexPred,
          mckayWormaldFixedRectangleClassIndex]
  have hdouble_pred : ∀ j < delta,
      mckayWormaldClassIndexDoublePred (doubleIdx (j + 1)) = doubleIdx j := by
    intro j hj
    dsimp [doubleIdx]
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldClassIndexDoublePred,
        mckayWormaldFixedRectangleClassIndex]
    · apply Prod.ext
      · apply Fin.ext
        change min (j + 1) D - 1 = min j D
        rw [Nat.min_eq_left (show j + 1 ≤ D by omega),
          Nat.min_eq_left (show j ≤ D by omega)]
        omega
      · apply Fin.ext
        simp [mckayWormaldClassIndexDoublePred,
          mckayWormaldFixedRectangleClassIndex]
  have htriple_pred : ∀ j < t,
      mckayWormaldClassIndexTriplePred (tripleIdx (j + 1)) = tripleIdx j := by
    intro j hj
    dsimp [tripleIdx]
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldClassIndexTriplePred,
        mckayWormaldFixedRectangleClassIndex]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldClassIndexTriplePred,
          mckayWormaldFixedRectangleClassIndex]
      · apply Fin.ext
        change min (j + 1) T - 1 = min j T
        rw [Nat.min_eq_left (show j + 1 ≤ T by omega),
          Nat.min_eq_left (show j ≤ T by omega)]
        omega
  have hloop_pos : ∀ j < ell, 0 < (loopIdx (j + 1)).1.1 := by
    intro j hj
    dsimp [loopIdx]
    have hjBound : j + 1 ≤ L := by omega
    simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hjBound]
  have hdouble_pos : ∀ j < delta, 0 < (doubleIdx (j + 1)).2.1.1 := by
    intro j hj
    dsimp [doubleIdx]
    have hjBound : j + 1 ≤ D := by omega
    simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hjBound]
  have htriple_pos : ∀ j < t, 0 < (tripleIdx (j + 1)).2.2.1 := by
    intro j hj
    dsimp [tripleIdx]
    have hjBound : j + 1 ≤ T := by omega
    simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hjBound]
  have hloop_zero : ∀ j ≤ ell, (loopIdx j).2.2.1 = 0 := by
    intro j hj
    simp [loopIdx, mckayWormaldFixedRectangleClassIndex]
  have hdouble_zero : ∀ j ≤ delta, (doubleIdx j).2.2.1 = 0 := by
    intro j hj
    simp [doubleIdx, mckayWormaldFixedRectangleClassIndex]
  have hloop_rect : ∀ j ≤ ell,
      (loopIdx j).1.1 ≤ L ∧
        (loopIdx j).2.1.1 ≤ D ∧
        mckayWormaldLSwitchingCollisionCoefficient d <
          mckayWormaldLSwitchingResidual (loopIdx j) ∧
        n * d ≤ 2 * mckayWormaldLSwitchingResidual (loopIdx j) ∧
        2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
          mckayWormaldLSwitchingResidual (loopIdx j) := by
    intro j hj
    have hjL : j ≤ L := le_trans hj hell
    rcases hrect j hjL 0 (Nat.zero_le _) 0 (Nat.zero_le _) with
      ⟨hLres, hLN, hLC, hDres, hDN, hDC, hTres, hTN⟩
    refine ⟨?_, ?_, hLres, hLN, hLC⟩
    · change min j L ≤ L
      exact Nat.min_le_right _ _
    · change min 0 D ≤ D
      exact Nat.min_le_right _ _
  have hdouble_rect : ∀ j ≤ delta,
      (doubleIdx j).1.1 ≤ L ∧
        (doubleIdx j).2.1.1 ≤ D ∧
        mckayWormaldDSwitchingCollisionCoefficient d <
          mckayWormaldDSwitchingResidual (doubleIdx j) ∧
        n * d ≤ 2 * mckayWormaldDSwitchingResidual (doubleIdx j) ∧
        2 * mckayWormaldDSwitchingCollisionCoefficient d ≤
          mckayWormaldDSwitchingResidual (doubleIdx j) := by
    intro j hj
    have hjD : j ≤ D := le_trans hj hdelta
    rcases hrect ell hell j hjD 0 (Nat.zero_le _) with
      ⟨hLres, hLN, hLC, hDres, hDN, hDC, hTres, hTN⟩
    refine ⟨?_, ?_, hDres, hDN, hDC⟩
    · change min ell L ≤ L
      exact Nat.min_le_right _ _
    · change min j D ≤ D
      exact Nat.min_le_right _ _
  have htriple_rect : ∀ j ≤ t,
      (tripleIdx j).1.1 ≤ L ∧
        (tripleIdx j).2.1.1 ≤ D ∧
        (tripleIdx j).2.2.1 ≤ T ∧
        mckayWormaldTSwitchingCollisionCoefficient d <
          mckayWormaldTSwitchingResidual (tripleIdx j) ∧
        n * d ≤ 2 * mckayWormaldTSwitchingResidual (tripleIdx j) := by
    intro j hj
    have hjT : j ≤ T := le_trans hj ht
    rcases hrect ell hell delta hdelta j hjT with
      ⟨hLres, hLN, hLC, hDres, hDN, hDC, hTres, hTN⟩
    refine ⟨?_, ?_, ?_, hTres, hTN⟩
    · change min ell L ≤ L
      exact Nat.min_le_right _ _
    · change min delta D ≤ D
      exact Nat.min_le_right _ _
    · change min j T ≤ T
      exact Nat.min_le_right _ _
  let loopMass : ℕ → ℝ := fun j =>
    (Fintype.card (mckayWormaldConfigurationClass (loopIdx j)) : ℝ)
  let doubleMass : ℕ → ℝ := fun j =>
    (Fintype.card (mckayWormaldConfigurationClass (doubleIdx j)) : ℝ)
  let tripleMass : ℕ → ℝ := fun j =>
    (Fintype.card (mckayWormaldConfigurationClass (tripleIdx j)) : ℝ)
  have hloop_lower_zero : ∀ j < ell,
      (0 : ℝ) ≤ loopMass (j + 1) / loopMass j := by
    intro j hj
    dsimp [loopMass]
    exact div_nonneg (by positivity)
      (le_of_lt (by exact_mod_cast hloop_card j (by omega)))
  have hdouble_lower_zero : ∀ j < delta,
      (0 : ℝ) ≤ doubleMass (j + 1) / doubleMass j := by
    intro j hj
    dsimp [doubleMass]
    exact div_nonneg (by positivity)
      (le_of_lt (by exact_mod_cast hdouble_card j (by omega)))
  have htriple_lower_zero : ∀ j < t,
      (0 : ℝ) ≤ tripleMass (j + 1) / tripleMass j := by
    intro j hj
    dsimp [tripleMass]
    exact div_nonneg (by positivity)
      (le_of_lt (by exact_mod_cast htriple_card j (by omega)))
  have hloop_upper_step : ∀ j < ell,
      loopMass (j + 1) / loopMass j ≤ loopUpper j := by
    intro j hj
    rcases hloop_rect (j + 1) (by omega) with
      ⟨hloop, hdelta', hres, hN, hCcap⟩
    have hR : 0 < mckayWormaldLSwitchingResidual (loopIdx (j + 1)) :=
      lt_of_le_of_lt (Nat.zero_le _) hres
    have hstep :=
      mckayWormaldLSwitching_adjacentClass_ratio_uniform_bounds
        (loopIdx (j + 1)) (hloop_pos j hj)
        (hloop_zero (j + 1) (by omega))
        (hloop_card (j + 1) (by omega)) (by omega) hres hR hloop hdelta' hN hCcap
    rw [hloop_pred j hj] at hstep
    dsimp [loopMass, loopUpper]
    exact hstep.2
  have hdouble_upper_step : ∀ j < delta,
      doubleMass (j + 1) / doubleMass j ≤ doubleUpper j := by
    intro j hj
    rcases hdouble_rect (j + 1) (by omega) with
      ⟨hloop', hdelta', hres, hN, hCcap⟩
    have hR : 0 < mckayWormaldDSwitchingResidual (doubleIdx (j + 1)) :=
      lt_of_le_of_lt (Nat.zero_le _) hres
    have hstep :=
      mckayWormaldDSwitching_adjacentClass_ratio_uniform_bounds
        (doubleIdx (j + 1)) (hdouble_pos j hj)
        (hdouble_zero (j + 1) (by omega))
        (hdouble_card (j + 1) (by omega)) (by omega) hres hR hloop' hdelta' hN hCcap
    rw [hdouble_pred j hj] at hstep
    dsimp [doubleMass, doubleUpper]
    exact hstep.2
  have htriple_upper_step : ∀ j < t,
      tripleMass (j + 1) / tripleMass j ≤ tripleUpper j := by
    intro j hj
    rcases htriple_rect (j + 1) (by omega) with
      ⟨hloop', hdelta', ht', hres, hN⟩
    have hR : 0 < mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) :=
      lt_of_le_of_lt (Nat.zero_le _) hres
    have hstep :=
      mckayWormaldTSwitching_adjacentClass_ratio_uniform_bounds
        (tripleIdx (j + 1)) (htriple_pos j hj)
        (htriple_card (j + 1) (by omega)) (by omega) hres hR hloop' hdelta' ht' hN
    rw [htriple_pred j hj] at hstep
    dsimp [tripleMass, tripleUpper]
    exact hstep.2
  have hloop_upper_nonneg' : ∀ j < ell, 0 ≤ loopUpper j := by
    intro j hj
    dsimp [loopUpper]
    rcases hloop_rect (j + 1) (by omega) with
      ⟨hloop, hdelta', hres, hN, hCcap⟩
    have hR : 0 < mckayWormaldLSwitchingResidual (loopIdx (j + 1)) :=
      lt_of_le_of_lt (Nat.zero_le _) hres
    have hRreal : (0 : ℝ) <
        (mckayWormaldLSwitchingResidual (loopIdx (j + 1)) : ℝ) := by
      exact_mod_cast hR
    have hi : (0 : ℝ) < ((loopIdx (j + 1)).1.1 : ℝ) := by
      exact_mod_cast hloop_pos j hj
    have hd1' : (1 : ℝ) < (d : ℝ) := by
      exact_mod_cast (show 1 < d by omega)
    positivity
  have hdouble_upper_nonneg' : ∀ j < delta, 0 ≤ doubleUpper j := by
    intro j hj
    dsimp [doubleUpper]
    rcases hdouble_rect (j + 1) (by omega) with
      ⟨hloop', hdelta', hres, hN, hCcap⟩
    have hR : 0 < mckayWormaldDSwitchingResidual (doubleIdx (j + 1)) :=
      lt_of_le_of_lt (Nat.zero_le _) hres
    have hRreal : (0 : ℝ) <
        (mckayWormaldDSwitchingResidual (doubleIdx (j + 1)) : ℝ) := by
      exact_mod_cast hR
    have hi : (0 : ℝ) < ((doubleIdx (j + 1)).2.1.1 : ℝ) := by
      exact_mod_cast hdouble_pos j hj
    have hd1' : (1 : ℝ) < (d : ℝ) := by
      exact_mod_cast (show 1 < d by omega)
    positivity
  have htriple_upper_nonneg' : ∀ j < t, 0 ≤ tripleUpper j := by
    intro j hj
    dsimp [tripleUpper]
    rcases htriple_rect (j + 1) (by omega) with
      ⟨hloop', hdelta', ht', hres, hN⟩
    have hR : 0 < mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) :=
      lt_of_le_of_lt (Nat.zero_le _) hres
    have hRC : 0 <
        mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) -
          mckayWormaldTSwitchingCollisionCoefficient d :=
      Nat.sub_pos_of_lt hres
    have htR : (0 : ℝ) < ((tripleIdx (j + 1)).2.2.1 : ℝ) := by
      exact_mod_cast htriple_pos j hj
    have hRR : (0 : ℝ) <
        (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ) := by
      exact_mod_cast hR
    have hRCR : (0 : ℝ) <
        ((mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) -
          mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ) := by
      exact_mod_cast hRC
    positivity
  have hloop_chain :
      (Fintype.card (mckayWormaldConfigurationClass (loopIdx ell)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (loopIdx 0)) : ℝ) ≤
        loopUpperProduct := by
    have hchain :=
      mckayWormaldLSwitching_class_ratio_chain_bounds
        loopMass (fun _ : ℕ => (0 : ℝ)) loopUpper
        (by
          intro j hj
          dsimp [loopMass]
          exact_mod_cast hloop_card j hj)
        hloop_lower_zero hloop_upper_step
        (by intro j hj; norm_num) hloop_upper_nonneg'
    simpa [loopMass, loopUpperProduct] using hchain.2
  have hdouble_chain :
      (Fintype.card (mckayWormaldConfigurationClass (doubleIdx delta)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ) ≤
        doubleUpperProduct := by
    have hchain :=
      mckayWormaldLSwitching_class_ratio_chain_bounds
        doubleMass (fun _ : ℕ => (0 : ℝ)) doubleUpper
        (by
          intro j hj
          dsimp [doubleMass]
          exact_mod_cast hdouble_card j hj)
        hdouble_lower_zero hdouble_upper_step
        (by intro j hj; norm_num) hdouble_upper_nonneg'
    simpa [doubleMass, doubleUpperProduct] using hchain.2
  have htriple_chain :
      (Fintype.card (mckayWormaldConfigurationClass (tripleIdx t)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (tripleIdx 0)) : ℝ) ≤
        tripleUpperProduct := by
    have hchain :=
      mckayWormaldLSwitching_class_ratio_chain_bounds
        tripleMass (fun _ : ℕ => (0 : ℝ)) tripleUpper
        (by
          intro j hj
          dsimp [tripleMass]
          exact_mod_cast htriple_card j hj)
        htriple_lower_zero htriple_upper_step
        (by intro j hj; norm_num) htriple_upper_nonneg'
    change
      (Fintype.card (mckayWormaldConfigurationClass (tripleIdx t)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (tripleIdx 0)) : ℝ) ≤
        ∏ j ∈ Finset.range t, tripleUpper j
    exact hchain.2
  have hloop_upper_nonneg : 0 ≤ loopUpperProduct := by
    dsimp [loopUpperProduct]
    apply Finset.prod_nonneg
    intro j hj
    exact hloop_upper_nonneg' j (Finset.mem_range.mp hj)
  have hdouble_upper_nonneg : 0 ≤ doubleUpperProduct := by
    dsimp [doubleUpperProduct]
    apply Finset.prod_nonneg
    intro j hj
    exact hdouble_upper_nonneg' j (Finset.mem_range.mp hj)
  have htriple_upper_nonneg : 0 ≤ tripleUpperProduct := by
    dsimp [tripleUpperProduct]
    apply Finset.prod_nonneg
    intro j hj
    exact htriple_upper_nonneg' j (Finset.mem_range.mp hj)
  have hjoin_loop_card' :
      (Fintype.card (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ) =
        (Fintype.card (mckayWormaldConfigurationClass (loopIdx ell)) : ℝ) := by
    exact congrArg (fun x : mckayWormaldClassIndex n d =>
      (Fintype.card (mckayWormaldConfigurationClass x) : ℝ))
      (by
        dsimp [loopIdx, doubleIdx]
        )
  have hjoin_double_card :
      (Fintype.card (mckayWormaldConfigurationClass (tripleIdx 0)) : ℝ) =
        (Fintype.card (mckayWormaldConfigurationClass (doubleIdx delta)) : ℝ) := by
    exact congrArg (fun x : mckayWormaldClassIndex n d =>
      (Fintype.card (mckayWormaldConfigurationClass x) : ℝ))
      (by
        dsimp [doubleIdx, tripleIdx]
        )
  have hloop_zero_pos :
      0 < Fintype.card (mckayWormaldConfigurationClass (loopIdx 0)) :=
    hloop_card 0 (by omega)
  have hloop_end_pos :
      0 < Fintype.card (mckayWormaldConfigurationClass (loopIdx ell)) :=
    hloop_card ell (by omega)
  have hdouble_end_pos :
      0 < Fintype.card (mckayWormaldConfigurationClass (doubleIdx delta)) :=
    hdouble_card delta (by omega)
  have htriple_end_pos :
      0 < Fintype.card (mckayWormaldConfigurationClass (tripleIdx t)) :=
    htriple_card t (by omega)
  have hloop_zero_pos_real : (0 : ℝ) <
      (Fintype.card (mckayWormaldConfigurationClass (loopIdx 0)) : ℝ) := by
    exact_mod_cast hloop_zero_pos
  have hloop_end_pos_real : (0 : ℝ) <
      (Fintype.card (mckayWormaldConfigurationClass (loopIdx ell)) : ℝ) := by
    exact_mod_cast hloop_end_pos
  have hdouble_end_pos_real : (0 : ℝ) <
      (Fintype.card (mckayWormaldConfigurationClass (doubleIdx delta)) : ℝ) := by
    exact_mod_cast hdouble_end_pos
  have hdouble_zero_pos_real : (0 : ℝ) <
      (Fintype.card (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ) := by
    rw [hjoin_loop_card']
    exact hloop_end_pos_real
  have htriple_zero_pos_real : (0 : ℝ) <
      (Fintype.card (mckayWormaldConfigurationClass (tripleIdx 0)) : ℝ) := by
    rw [hjoin_double_card]
    exact hdouble_end_pos_real
  let qLoop : ℝ :=
    (Fintype.card (mckayWormaldConfigurationClass (loopIdx ell)) : ℝ) /
      (Fintype.card (mckayWormaldConfigurationClass (loopIdx 0)) : ℝ)
  let qDouble : ℝ :=
    (Fintype.card (mckayWormaldConfigurationClass (doubleIdx delta)) : ℝ) /
      (Fintype.card (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ)
  let qTriple : ℝ :=
    (Fintype.card (mckayWormaldConfigurationClass (tripleIdx t)) : ℝ) /
      (Fintype.card (mckayWormaldConfigurationClass (tripleIdx 0)) : ℝ)
  have hqLoop_nonneg : 0 ≤ qLoop := by
    dsimp [qLoop]
    exact le_of_lt (div_pos hloop_end_pos_real hloop_zero_pos_real)
  have hqDouble_nonneg : 0 ≤ qDouble := by
    dsimp [qDouble]
    exact le_of_lt (div_pos hdouble_end_pos_real hdouble_zero_pos_real)
  have hqTriple_nonneg : 0 ≤ qTriple := by
    dsimp [qTriple]
    exact div_nonneg (by exact_mod_cast (Nat.zero_le _))
      (le_of_lt htriple_zero_pos_real)
  have hquot_eq : qLoop * qDouble * qTriple =
      (Fintype.card (mckayWormaldConfigurationClass (tripleIdx t)) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass (loopIdx 0)) : ℝ) := by
    dsimp [qLoop, qDouble, qTriple]
    rw [hjoin_loop_card', hjoin_double_card]
    field_simp [ne_of_gt hloop_zero_pos_real,
      ne_of_gt hloop_end_pos_real, ne_of_gt hdouble_end_pos_real]
  have hloop_ratio : qLoop ≤ loopUpperProduct := by
    change
      (Fintype.card (mckayWormaldConfigurationClass (loopIdx ell)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (loopIdx 0)) : ℝ) ≤
        loopUpperProduct
    exact hloop_chain
  have hdouble_ratio : qDouble ≤ doubleUpperProduct := by
    change
      (Fintype.card (mckayWormaldConfigurationClass (doubleIdx delta)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ) ≤
        doubleUpperProduct
    exact hdouble_chain
  have htriple_ratio : qTriple ≤ tripleUpperProduct := by
    change
      (Fintype.card (mckayWormaldConfigurationClass (tripleIdx t)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (tripleIdx 0)) : ℝ) ≤
        tripleUpperProduct
    exact htriple_chain
  have hcomp :
      (Fintype.card (mckayWormaldConfigurationClass (tripleIdx t)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (loopIdx 0)) : ℝ) ≤
        loopUpperProduct * doubleUpperProduct * tripleUpperProduct := by
    calc
      (Fintype.card (mckayWormaldConfigurationClass (tripleIdx t)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (loopIdx 0)) : ℝ) =
          qLoop * qDouble * qTriple := hquot_eq.symm
      _ ≤ qLoop * qDouble * tripleUpperProduct := by
        exact mul_le_mul_of_nonneg_left htriple_ratio
          (mul_nonneg hqLoop_nonneg hqDouble_nonneg)
      _ ≤ qLoop * doubleUpperProduct * tripleUpperProduct := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdouble_ratio hqLoop_nonneg)
          htriple_upper_nonneg
      _ ≤ loopUpperProduct * doubleUpperProduct * tripleUpperProduct := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hloop_ratio hdouble_upper_nonneg)
          htriple_upper_nonneg
  simpa [mckayWormaldFixedRectangleUpperEnvelope, loopIdx, doubleIdx,
    tripleIdx, loopUpper, doubleUpper, tripleUpper, loopUpperProduct,
    doubleUpperProduct, tripleUpperProduct] using hcomp

set_option maxHeartbeats 3600000 in
/-- The upper bound of `mckayWormald_fixedRectangle_class_ratio_box_upper_bound` without any
nonemptiness hypothesis: if the class `(ℓ, δ, t)` is empty the ratio is `0`, and otherwise the
classes on the three paths are nonempty by
`mckayWormald_fixedRectangle_class_path_card_pos_of_target_pos`. -/
theorem mckayWormald_fixedRectangle_class_ratio_box_upper_bound_of_target
    {n d L D T ell delta t : ℕ}
    (hd : 3 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hell : ell ≤ L)
    (hdelta : delta ≤ D)
    (ht : t ≤ T)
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
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)) :
    (Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ) ≤
      mckayWormaldFixedRectangleUpperEnvelope hL hD hT ell delta t := by
  by_cases hpos : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t))
  · rcases mckayWormald_fixedRectangle_class_path_card_pos_of_target_pos
        hL hD hT hell hdelta ht hrect hpos with
      ⟨hloop_card, hdouble_card, htriple_card⟩
    exact mckayWormald_fixedRectangle_class_ratio_box_upper_bound
      (ell := ell) (delta := delta) (t := t) hd hL hD hT
      hell hdelta ht hloop_card hdouble_card htriple_card hrect
  · have htarget0 : Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) = 0 :=
      Nat.eq_zero_of_not_pos hpos
    have hnonneg := mckayWormaldFixedRectangleUpperEnvelope_nonneg
      hd hL hD hT hell hdelta ht hrect
    rw [htarget0]
    simpa using hnonneg

set_option maxHeartbeats 4800000 in
/-- Summing the box bounds over the rectangle: if every class of the rectangle is nonempty, the
sum over `ℓ ≤ L`, `δ ≤ D`, `t ≤ T` of `|C_{ℓ,δ,t}| / |C_{0,0,0}|` lies between the sums of the
lower and upper envelopes. -/
theorem mckayWormald_fixedRectangle_class_ratio_sum_bounds
    {n d L D T : ℕ}
    (hd : 3 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hcard : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)))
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
    (hlower_double : ∀ ell ≤ L, ∀ j < D,
      0 ≤ 1 -
        2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
          4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
          (((d : ℝ) - 1) *
            (mckayWormaldDSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT
                ell (j + 1) 0) : ℝ)))
    (hlower_triple : ∀ ell ≤ L, ∀ delta ≤ D, ∀ j < T,
      0 ≤ 1 -
        2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
          16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
          (((d : ℝ) - 1) * ((d : ℝ) - 2) *
            (mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT
                ell delta (j + 1)) : ℝ))) :
    (∑ t ∈ Finset.range (T + 1),
      ∑ delta ∈ Finset.range (D + 1),
        ∑ ell ∈ Finset.range (L + 1),
          mckayWormaldFixedRectangleLowerEnvelope hL hD hT ell delta t) ≤
      ∑ t ∈ Finset.range (T + 1),
        ∑ delta ∈ Finset.range (D + 1),
          ∑ ell ∈ Finset.range (L + 1),
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ) ∧
    (∑ t ∈ Finset.range (T + 1),
      ∑ delta ∈ Finset.range (D + 1),
        ∑ ell ∈ Finset.range (L + 1),
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) ≤
      ∑ t ∈ Finset.range (T + 1),
        ∑ delta ∈ Finset.range (D + 1),
          ∑ ell ∈ Finset.range (L + 1),
            mckayWormaldFixedRectangleUpperEnvelope hL hD hT ell delta t := by
  have hpoint : ∀ ell ≤ L, ∀ delta ≤ D, ∀ t ≤ T,
      mckayWormaldFixedRectangleLowerEnvelope hL hD hT ell delta t ≤
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ) ∧
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ) ≤
          mckayWormaldFixedRectangleUpperEnvelope hL hD hT ell delta t := by
    intro ell hell delta hdelta t ht
    have hloop_lower : ∀ j < ell,
        0 ≤ 1 -
          4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
            (mckayWormaldLSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT (j + 1) 0 0) : ℝ) := by
      intro j hj
      exact hlower_loop j (by omega)
    have hdouble_lower : ∀ j < delta,
        0 ≤ 1 -
          2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
            4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
            (((d : ℝ) - 1) *
              (mckayWormaldDSwitchingResidual
                (mckayWormaldFixedRectangleClassIndex hL hD hT
                  ell (j + 1) 0) : ℝ)) := by
      intro j hj
      exact hlower_double ell hell j (by omega)
    have htriple_lower : ∀ j < t,
        0 ≤ 1 -
          2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
            16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
            (((d : ℝ) - 1) * ((d : ℝ) - 2) *
              (mckayWormaldTSwitchingResidual
                (mckayWormaldFixedRectangleClassIndex hL hD hT
                  ell delta (j + 1)) : ℝ)) := by
      intro j hj
      exact hlower_triple ell hell delta hdelta j (by omega)
    simpa [mckayWormaldFixedRectangleLowerEnvelope,
      mckayWormaldFixedRectangleUpperEnvelope] using
      (mckayWormald_fixedRectangle_class_ratio_box_bounds
        hd hL hD hT hell hdelta ht hcard hrect
        hloop_lower hdouble_lower htriple_lower)
  constructor
  · apply Finset.sum_le_sum
    intro t htmem
    have ht_le : t ≤ T := by
      have ht_lt : t < T + 1 := Finset.mem_range.mp htmem
      omega
    apply Finset.sum_le_sum
    intro delta hdmem
    have hdelta_le : delta ≤ D := by
      have hdelta_lt : delta < D + 1 := Finset.mem_range.mp hdmem
      omega
    apply Finset.sum_le_sum
    intro ell hellmem
    have hell_le : ell ≤ L := by
      have hell_lt : ell < L + 1 := Finset.mem_range.mp hellmem
      omega
    exact (hpoint ell hell_le delta hdelta_le t ht_le).1
  · apply Finset.sum_le_sum
    intro t htmem
    have ht_le : t ≤ T := by
      have ht_lt : t < T + 1 := Finset.mem_range.mp htmem
      omega
    apply Finset.sum_le_sum
    intro delta hdmem
    have hdelta_le : delta ≤ D := by
      have hdelta_lt : delta < D + 1 := Finset.mem_range.mp hdmem
      omega
    apply Finset.sum_le_sum
    intro ell hellmem
    have hell_le : ell ≤ L := by
      have hell_lt : ell < L + 1 := Finset.mem_range.mp hellmem
      omega
    exact (hpoint ell hell_le delta hdelta_le t ht_le).2

/-- For `a, b ≥ 0` and `c < r ≤ R`, the correction `(a R + b) / (R (R - c))` is at most its value
at `R = r`; it is used to replace the triple-link residual by its floor on the rectangle. -/
theorem mckayWormald_fractional_correction_le_of_residual_floor
    {a b c r R : ℝ}
    (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (hr : 0 < r)
    (hcr : c < r)
    (hfloor : r ≤ R) :
    (a * R + b) / (R * (R - c)) ≤
      (a * r + b) / (r * (r - c)) := by
  have hR : 0 < R := lt_of_lt_of_le hr hfloor
  have hRcr : 0 < R - c := sub_pos.mpr (lt_of_lt_of_le hcr hfloor)
  have hdenR : 0 < R * (R - c) := mul_pos hR hRcr
  have hdenr : 0 < r * (r - c) := mul_pos hr (sub_pos.mpr hcr)
  apply (div_le_div_iff₀ hdenR hdenr).2
  have hfac : 0 ≤ (R - r) * (a * r * R + b * (R + r - c)) := by
    apply mul_nonneg (sub_nonneg.mpr hfloor)
    apply add_nonneg
    · exact mul_nonneg (mul_nonneg ha (le_of_lt hr)) (le_of_lt hR)
    · exact mul_nonneg hb (by linarith)
  nlinarith [hfac]

/-- The upper envelope in factorial form, with every residual replaced by the rectangle floor
`r = n d - 2L - 4D - 6T`: the product of `((d - 1) / 2)^ℓ / ℓ!`, `((d - 1)² / 4)^δ / δ!` and
`((d - 1)² (d - 2)² / (12 r))^t / t!`, each multiplied by the corresponding correction factor
`(1 + q)` raised to the same power. -/
def mckayWormaldFixedRectangleUpperFactorialEnvelope
    {n d L D T : ℕ}
    (ell delta t : ℕ) : ℝ :=
  let rmin : ℕ := n * d - 2 * L - 4 * D - 6 * T
  let qLoop : ℝ :=
    2 * (((2 * L + 4 * D +
      mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
      (rmin : ℝ)
  let qDouble : ℝ :=
    2 * (((6 * L + 12 * D +
      mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
      (rmin : ℝ)
  let smax : ℕ := 2 * L + 4 * D + 6 * T
  let qTriple : ℝ :=
    ((((2 * smax + mckayWormaldTSwitchingCollisionCoefficient d) * rmin +
      smax ^ 2 : ℕ) : ℝ)) /
      ((rmin : ℝ) *
        ((rmin - mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ))
  ((((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
      (1 + qLoop) ^ ell) *
    ((((d : ℝ) - 1) ^ 2 / 4) ^ delta / (Nat.factorial delta : ℝ) *
        (1 + qDouble) ^ delta) *
    ((((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
        (12 * (rmin : ℝ))) ^ t / (Nat.factorial t : ℝ) *
      (1 + qTriple) ^ t)

/-- The lower envelope in factorial form: the product of `((d - 1) / 2)^ℓ / ℓ!`,
`((d - 1)² / 4)^δ / δ!` and `((d - 1)² (d - 2)² / (12 n d))^t / t!`, each multiplied by a
correction factor `(1 - q)` raised to the same power, where the corrections `q` are evaluated at
the rectangle floor `n d - 2L - 4D - 6T`. The triple-link leading term uses the upper bound `n d`
for the residual. -/
def mckayWormaldFixedRectangleLowerFactorialEnvelope
    {n d L D T : ℕ}
    (ell delta t : ℕ) : ℝ :=
  let rmin : ℕ := n * d - 2 * L - 4 * D - 6 * T
  let qLoop : ℝ :=
    4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
      (rmin : ℝ)
  let qDouble : ℝ :=
    2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
      4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
      (((d : ℝ) - 1) * (rmin : ℝ))
  let qTriple : ℝ :=
    2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
      16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
      (((d : ℝ) - 1) * ((d : ℝ) - 2) * (rmin : ℝ))
  let tripleBase : ℝ :=
    ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2
  ((((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
      (1 - qLoop) ^ ell) *
    ((((d : ℝ) - 1) ^ 2 / 4) ^ delta / (Nat.factorial delta : ℝ) *
      (1 - qDouble) ^ delta) *
    (((tripleBase / (12 * ((n * d : ℕ) : ℝ))) ^ t /
        (Nat.factorial t : ℝ)) *
      (1 - qTriple) ^ t)

set_option maxHeartbeats 7200000 in
/-- The lower envelope at a class of the rectangle is at least its factorial form
`mckayWormaldFixedRectangleLowerFactorialEnvelope`. In the triple-link leading term the residual
is replaced by its upper bound `n d`; in the correction factors it is replaced by the rectangle
floor. -/
theorem mckayWormald_fixedRectangle_lowerEnvelope_ge_factorial
    {n d L D T ell delta t : ℕ}
    (hd : 3 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hell : ell ≤ L)
    (hdelta : delta ≤ D)
    (ht : t ≤ T)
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
    (hlower_loop : ∀ j < ell,
      0 ≤ 1 -
        4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
          (mckayWormaldLSwitchingResidual
            (mckayWormaldFixedRectangleClassIndex hL hD hT (j + 1) 0 0) : ℝ))
    (hlower_double : ∀ j < delta,
      0 ≤ 1 -
        2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
          4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
          (((d : ℝ) - 1) *
            (mckayWormaldDSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT ell (j + 1) 0) : ℝ)))
    (hlower_triple : ∀ j < t,
      0 ≤ 1 -
        2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
          16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
          (((d : ℝ) - 1) * ((d : ℝ) - 2) *
            (mckayWormaldTSwitchingResidual
              (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta (j + 1)) : ℝ))) :
    mckayWormaldFixedRectangleLowerFactorialEnvelope
      (n := n) (d := d) (L := L) (D := D) (T := T) ell delta t ≤
      mckayWormaldFixedRectangleLowerEnvelope hL hD hT ell delta t := by
  let B : ℕ → ℕ → ℕ → mckayWormaldClassIndex n d :=
    fun a b c => mckayWormaldFixedRectangleClassIndex hL hD hT a b c
  let rmin : ℕ := n * d - 2 * L - 4 * D - 6 * T
  let loopIdx : ℕ → mckayWormaldClassIndex n d := fun j => B j 0 0
  let doubleIdx : ℕ → mckayWormaldClassIndex n d := fun j => B ell j 0
  let tripleIdx : ℕ → mckayWormaldClassIndex n d := fun j => B ell delta j
  let loopCorrection : ℕ → ℝ := fun j =>
    1 - 4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
      (mckayWormaldLSwitchingResidual (loopIdx (j + 1)) : ℝ)
  let doubleCorrection : ℕ → ℝ := fun j =>
    1 - 2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
      4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
      (((d : ℝ) - 1) *
        (mckayWormaldDSwitchingResidual (doubleIdx (j + 1)) : ℝ))
  let tripleCorrection : ℕ → ℝ := fun j =>
    1 - 2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
      16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
      (((d : ℝ) - 1) * ((d : ℝ) - 2) *
        (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ))
  let loopFloorCorrection : ℕ → ℝ := fun _ =>
    1 - 4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
      (rmin : ℝ)
  let doubleFloorCorrection : ℕ → ℝ := fun _ =>
    1 - 2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
      4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
      (((d : ℝ) - 1) * (rmin : ℝ))
  let tripleFloorCorrection : ℕ → ℝ := fun _ =>
    1 - 2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
      16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
      (((d : ℝ) - 1) * ((d : ℝ) - 2) * (rmin : ℝ))
  let loopUniformFactor : ℕ → ℝ := fun j =>
    (((d : ℝ) - 1) / 2) / ((j + 1 : ℕ) : ℝ) * loopFloorCorrection j
  let doubleUniformFactor : ℕ → ℝ := fun j =>
    (((d : ℝ) - 1) ^ 2 / 4) / ((j + 1 : ℕ) : ℝ) * doubleFloorCorrection j
  let tripleUniformFactor : ℕ → ℝ := fun j =>
    ((((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2) /
        (12 * ((n * d : ℕ) : ℝ))) / ((j + 1 : ℕ) : ℝ) * tripleFloorCorrection j
  let loopActualFactor : ℕ → ℝ := fun j =>
    ((d : ℝ) - 1) /
        (2 * ((loopIdx (j + 1)).1.1 : ℝ)) * loopCorrection j
  let doubleActualFactor : ℕ → ℝ := fun j =>
    ((d : ℝ) - 1) ^ 2 /
        (4 * ((doubleIdx (j + 1)).2.1.1 : ℝ)) * doubleCorrection j
  let tripleActualFactor : ℕ → ℝ := fun j =>
    ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
        (12 * ((tripleIdx (j + 1)).2.2.1 : ℝ) *
          (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ)) *
      tripleCorrection j
  let loopUniformProduct : ℝ := ∏ j ∈ Finset.range ell, loopUniformFactor j
  let doubleUniformProduct : ℝ := ∏ j ∈ Finset.range delta, doubleUniformFactor j
  let tripleUniformProduct : ℝ := ∏ j ∈ Finset.range t, tripleUniformFactor j
  let loopActualProduct : ℝ := ∏ j ∈ Finset.range ell, loopActualFactor j
  let doubleActualProduct : ℝ := ∏ j ∈ Finset.range delta, doubleActualFactor j
  let tripleActualProduct : ℝ := ∏ j ∈ Finset.range t, tripleActualFactor j
  have hRmin' : 0 < rmin := by
    exact hRmin
  have hRmin_real : (0 : ℝ) < (rmin : ℝ) := by
    exact_mod_cast hRmin'
  have hnd_nat : 0 < n * d := by
    have hle : rmin ≤ n * d := by
      dsimp [rmin]
      omega
    omega
  have hnd_real : (0 : ℝ) < ((n * d : ℕ) : ℝ) := by
    exact_mod_cast hnd_nat
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have h : (1 : ℝ) < (d : ℝ) := by
      exact_mod_cast (show 1 < d by omega)
    linarith
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by
    have h : (2 : ℝ) < (d : ℝ) := by
      exact_mod_cast (show 2 < d by omega)
    linarith
  have hloop_coord : ∀ j ≤ ell, (loopIdx j).1.1 = j := by
    intro j hj
    dsimp [loopIdx, B, mckayWormaldFixedRectangleClassIndex]
    exact Nat.min_eq_left (le_trans hj hell)
  have hdouble_coord : ∀ j ≤ delta, (doubleIdx j).2.1.1 = j := by
    intro j hj
    dsimp [doubleIdx, B, mckayWormaldFixedRectangleClassIndex]
    exact Nat.min_eq_left (le_trans hj hdelta)
  have htriple_coord : ∀ j ≤ t, (tripleIdx j).2.2.1 = j := by
    intro j hj
    dsimp [tripleIdx, B, mckayWormaldFixedRectangleClassIndex]
    exact Nat.min_eq_left (le_trans hj ht)
  have hloop_floor : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      rmin ≤ mckayWormaldLSwitchingResidual (B a b c) := by
    intro a ha b hb c hc
    dsimp [rmin, B, mckayWormaldFixedRectangleClassIndex,
      mckayWormaldLSwitchingResidual]
    simp [Nat.min_eq_left ha, Nat.min_eq_left hb]
    omega
  have hdouble_floor : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      rmin ≤ mckayWormaldDSwitchingResidual (B a b c) := by
    intro a ha b hb c hc
    dsimp [rmin, B, mckayWormaldFixedRectangleClassIndex,
      mckayWormaldDSwitchingResidual]
    simp [Nat.min_eq_left ha, Nat.min_eq_left hb]
    omega
  have htriple_floor : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      rmin ≤ mckayWormaldTSwitchingResidual (B a b c) := by
    intro a ha b hb c hc
    dsimp [rmin, B, mckayWormaldFixedRectangleClassIndex,
      mckayWormaldTSwitchingResidual]
    simp [Nat.min_eq_left ha, Nat.min_eq_left hb, Nat.min_eq_left hc]
    omega
  have hupper_residual : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      mckayWormaldTSwitchingResidual (B a b c) ≤ n * d := by
    intro a ha b hb c hc
    dsimp [B, mckayWormaldFixedRectangleClassIndex,
      mckayWormaldTSwitchingResidual]
    omega
  have hloop_floor_nonneg : ∀ j, 0 ≤ loopFloorCorrection j := by
    intro j
    simpa [loopFloorCorrection, rmin] using huniform_loop
  have hdouble_floor_nonneg : ∀ j, 0 ≤ doubleFloorCorrection j := by
    intro j
    simpa [doubleFloorCorrection, rmin] using huniform_double
  have htriple_floor_nonneg : ∀ j, 0 ≤ tripleFloorCorrection j := by
    intro j
    simpa [tripleFloorCorrection, rmin] using huniform_triple
  have hloop_pointwise : ∀ j ∈ Finset.range ell,
      loopUniformFactor j ≤ loopActualFactor j := by
    intro j hj
    have hjlt : j < ell := Finset.mem_range.mp hj
    have hcoord := hloop_coord (j + 1) (by omega)
    have hfloor_j := hloop_floor (j + 1) (by omega) 0 (by omega) 0 (by omega)
    have hres := (hrect (j + 1) (by omega) 0 (by omega) 0 (by omega)).1
    have hR : 0 < mckayWormaldLSwitchingResidual (loopIdx (j + 1)) := by
      dsimp [loopIdx, B]
      exact lt_of_le_of_lt (Nat.zero_le _) hres
    have hRreal : (0 : ℝ) <
        (mckayWormaldLSwitchingResidual (loopIdx (j + 1)) : ℝ) := by
      exact_mod_cast hR
    have hnum : (0 : ℝ) ≤
        4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) := by
      positivity
    have hdiv :
        4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
            (mckayWormaldLSwitchingResidual (loopIdx (j + 1)) : ℝ) ≤
          4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
            (rmin : ℝ) := by
      apply (div_le_div_iff₀ hRreal hRmin_real).2
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hfloor_j) hnum
    have hcorr : loopFloorCorrection j ≤ loopCorrection j := by
      dsimp [loopFloorCorrection, loopCorrection]
      linarith
    have hjreal : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < j + 1 by omega)
    have hmain : (0 : ℝ) ≤ (((d : ℝ) - 1) / 2) / ((j + 1 : ℕ) : ℝ) := by
      positivity
    dsimp [loopUniformFactor, loopActualFactor]
    calc
      (((d : ℝ) - 1) / 2) / ((j + 1 : ℕ) : ℝ) * loopFloorCorrection j ≤
          (((d : ℝ) - 1) / 2) / ((j + 1 : ℕ) : ℝ) * loopCorrection j :=
        mul_le_mul_of_nonneg_left hcorr hmain
      _ = ((d : ℝ) - 1) /
          (2 * ((loopIdx (j + 1)).1.1 : ℝ)) * loopCorrection j := by
        rw [hcoord]
        field_simp [ne_of_gt hjreal]
  have hdouble_pointwise : ∀ j ∈ Finset.range delta,
      doubleUniformFactor j ≤ doubleActualFactor j := by
    intro j hj
    have hjlt : j < delta := Finset.mem_range.mp hj
    have hcoord := hdouble_coord (j + 1) (by omega)
    have hfloor_j := hdouble_floor ell hell (j + 1) (by omega) 0 (by omega)
    have hres := (hrect ell hell (j + 1) (by omega) 0 (by omega)).2.2.2.1
    have hR : 0 < mckayWormaldDSwitchingResidual (doubleIdx (j + 1)) := by
      dsimp [doubleIdx, B]
      exact lt_of_le_of_lt (Nat.zero_le _) hres
    have hRreal : (0 : ℝ) <
        (mckayWormaldDSwitchingResidual (doubleIdx (j + 1)) : ℝ) := by
      exact_mod_cast hR
    have hden_floor : (0 : ℝ) < (d - 1 : ℝ) * (rmin : ℝ) :=
      mul_pos hd1 hRmin_real
    have hden_actual : (0 : ℝ) < (d - 1 : ℝ) *
        (mckayWormaldDSwitchingResidual (doubleIdx (j + 1)) : ℝ) :=
      mul_pos hd1 hRreal
    have hden_order : (d - 1 : ℝ) * (rmin : ℝ) ≤
        (d - 1 : ℝ) *
          (mckayWormaldDSwitchingResidual (doubleIdx (j + 1)) : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hfloor_j) (le_of_lt hd1)
    have hnum : (0 : ℝ) ≤
        2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
          4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) := by
      positivity
    have hdiv :
        2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
          4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
            ((d - 1 : ℝ) *
              (mckayWormaldDSwitchingResidual (doubleIdx (j + 1)) : ℝ)) ≤
          2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
          4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
            ((d - 1 : ℝ) * (rmin : ℝ)) := by
      apply (div_le_div_iff₀ hden_actual hden_floor).2
      exact mul_le_mul_of_nonneg_left hden_order hnum
    have hcorr : doubleFloorCorrection j ≤ doubleCorrection j := by
      dsimp [doubleFloorCorrection, doubleCorrection]
      linarith
    have hjreal : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < j + 1 by omega)
    have hmain : (0 : ℝ) ≤
        (((d : ℝ) - 1) ^ 2 / 4) / ((j + 1 : ℕ) : ℝ) := by
      positivity
    dsimp [doubleUniformFactor, doubleActualFactor]
    calc
      (((d : ℝ) - 1) ^ 2 / 4) / ((j + 1 : ℕ) : ℝ) *
          doubleFloorCorrection j ≤
          (((d : ℝ) - 1) ^ 2 / 4) / ((j + 1 : ℕ) : ℝ) *
            doubleCorrection j := mul_le_mul_of_nonneg_left hcorr hmain
      _ = ((d : ℝ) - 1) ^ 2 /
          (4 * ((doubleIdx (j + 1)).2.1.1 : ℝ)) * doubleCorrection j := by
        rw [hcoord]
        field_simp [ne_of_gt hjreal]
  have htriple_pointwise : ∀ j ∈ Finset.range t,
      tripleUniformFactor j ≤ tripleActualFactor j := by
    intro j hj
    have hjlt : j < t := Finset.mem_range.mp hj
    have hcoord := htriple_coord (j + 1) (by omega)
    have hfloor_j := htriple_floor ell hell delta hdelta (j + 1) (by omega)
    have hupper_j := hupper_residual ell hell delta hdelta (j + 1) (by omega)
    have hres := (hrect ell hell delta hdelta (j + 1) (by omega)).2.2.2.2.2.2.1
    have hR : 0 < mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) := by
      dsimp [tripleIdx, B]
      exact lt_of_le_of_lt (Nat.zero_le _) hres
    have hRreal : (0 : ℝ) <
        (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ) := by
      exact_mod_cast hR
    have hRupper : (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ) ≤
        ((n * d : ℕ) : ℝ) := by
      exact_mod_cast hupper_j
    have hcoord_real : (0 : ℝ) < ((tripleIdx (j + 1)).2.2.1 : ℝ) := by
      rw [hcoord]
      exact_mod_cast (show 0 < j + 1 by omega)
    have hjreal : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < j + 1 by omega)
    have hbase : (0 : ℝ) ≤
        ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 := by
      positivity
    have hmain_uniform : (0 : ℝ) ≤
        ((((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2) /
          (12 * ((n * d : ℕ) : ℝ))) / ((j + 1 : ℕ) : ℝ) := by
      positivity
    have hmain_actual : (0 : ℝ) ≤
        ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
          (12 * ((tripleIdx (j + 1)).2.2.1 : ℝ) *
            (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ)) := by
      positivity
    have hden_order :
        12 * ((j + 1 : ℕ) : ℝ) *
            (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ) ≤
          12 * ((j + 1 : ℕ) : ℝ) * ((n * d : ℕ) : ℝ) := by
      exact mul_le_mul_of_nonneg_left hRupper (by positivity)
    have hmain_le :
        ((((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2) /
          (12 * ((n * d : ℕ) : ℝ))) / ((j + 1 : ℕ) : ℝ) ≤
          ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
            (12 * ((tripleIdx (j + 1)).2.2.1 : ℝ) *
              (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ)) := by
      rw [hcoord]
      calc
        ((((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2) /
            (12 * ((n * d : ℕ) : ℝ))) / ((j + 1 : ℕ) : ℝ) =
            (((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2) /
              (12 * ((j + 1 : ℕ) : ℝ) * ((n * d : ℕ) : ℝ)) := by
                field_simp [ne_of_gt hnd_real, ne_of_gt hjreal]
        _ ≤ (((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2) /
              (12 * ((j + 1 : ℕ) : ℝ) *
                (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ)) := by
          apply (div_le_div_iff₀ (by positivity) (by positivity)).2
          exact mul_le_mul_of_nonneg_left hden_order hbase
    have hden_floor : (0 : ℝ) < (d - 1 : ℝ) * (d - 2 : ℝ) * (rmin : ℝ) :=
      mul_pos (mul_pos hd1 hd2) hRmin_real
    have hden_actual : (0 : ℝ) < (d - 1 : ℝ) * (d - 2 : ℝ) *
        (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ) :=
      mul_pos (mul_pos hd1 hd2) hRreal
    have hden_correction_order :
        (d - 1 : ℝ) * (d - 2 : ℝ) * (rmin : ℝ) ≤
          (d - 1 : ℝ) * (d - 2 : ℝ) *
            (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hfloor_j)
        (mul_nonneg (le_of_lt hd1) (le_of_lt hd2))
    have hnum : (0 : ℝ) ≤
        2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
          16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) := by
      positivity
    have hdiv :
        2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
          16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
            ((d - 1 : ℝ) * (d - 2 : ℝ) *
              (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ)) ≤
          2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
          16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
            ((d - 1 : ℝ) * (d - 2 : ℝ) * (rmin : ℝ)) := by
      apply (div_le_div_iff₀ hden_actual hden_floor).2
      exact mul_le_mul_of_nonneg_left hden_correction_order hnum
    have hcorr : tripleFloorCorrection j ≤ tripleCorrection j := by
      dsimp [tripleFloorCorrection, tripleCorrection]
      linarith
    dsimp [tripleUniformFactor, tripleActualFactor]
    calc
      ((((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2) /
          (12 * ((n * d : ℕ) : ℝ))) / ((j + 1 : ℕ) : ℝ) *
          tripleFloorCorrection j ≤
          (((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
            (12 * ((tripleIdx (j + 1)).2.2.1 : ℝ) *
              (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ))) *
            tripleFloorCorrection j :=
        mul_le_mul_of_nonneg_right hmain_le (htriple_floor_nonneg j)
      _ ≤ (((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
            (12 * ((tripleIdx (j + 1)).2.2.1 : ℝ) *
              (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ))) *
            tripleCorrection j :=
        mul_le_mul_of_nonneg_left hcorr hmain_actual
  have hloop_uniform_nonneg : ∀ j, 0 ≤ loopUniformFactor j := by
    intro j
    dsimp [loopUniformFactor]
    exact mul_nonneg (by positivity) (hloop_floor_nonneg j)
  have hdouble_uniform_nonneg : ∀ j, 0 ≤ doubleUniformFactor j := by
    intro j
    dsimp [doubleUniformFactor]
    exact mul_nonneg (by positivity) (hdouble_floor_nonneg j)
  have htriple_uniform_nonneg : ∀ j, 0 ≤ tripleUniformFactor j := by
    intro j
    dsimp [tripleUniformFactor]
    exact mul_nonneg (by positivity) (htriple_floor_nonneg j)
  have hloop_actual_nonneg : ∀ j ∈ Finset.range ell, 0 ≤ loopActualFactor j := by
    intro j hj
    have hjlt : j < ell := Finset.mem_range.mp hj
    have hcorr : 0 ≤ loopCorrection j := by
      simpa [loopCorrection, loopIdx, B] using hlower_loop j hjlt
    dsimp [loopActualFactor]
    exact mul_nonneg (by positivity) hcorr
  have hdouble_actual_nonneg : ∀ j ∈ Finset.range delta,
      0 ≤ doubleActualFactor j := by
    intro j hj
    have hjlt : j < delta := Finset.mem_range.mp hj
    have hcorr : 0 ≤ doubleCorrection j := by
      simpa [doubleCorrection, doubleIdx, B] using hlower_double j hjlt
    dsimp [doubleActualFactor]
    exact mul_nonneg (by positivity) hcorr
  have htriple_actual_nonneg : ∀ j ∈ Finset.range t,
      0 ≤ tripleActualFactor j := by
    intro j hj
    have hjlt : j < t := Finset.mem_range.mp hj
    have hcorr : 0 ≤ tripleCorrection j := by
      simpa [tripleCorrection, tripleIdx, B] using hlower_triple j hjlt
    dsimp [tripleActualFactor]
    exact mul_nonneg (by positivity) hcorr
  have hloop_product : loopUniformProduct ≤ loopActualProduct := by
    dsimp [loopUniformProduct, loopActualProduct]
    apply Finset.prod_le_prod₀
    · intro j hj
      exact hloop_uniform_nonneg j
    · intro j hj
      exact hloop_pointwise j hj
  have hdouble_product : doubleUniformProduct ≤ doubleActualProduct := by
    dsimp [doubleUniformProduct, doubleActualProduct]
    apply Finset.prod_le_prod₀
    · intro j hj
      exact hdouble_uniform_nonneg j
    · intro j hj
      exact hdouble_pointwise j hj
  have htriple_product : tripleUniformProduct ≤ tripleActualProduct := by
    dsimp [tripleUniformProduct, tripleActualProduct]
    apply Finset.prod_le_prod₀
    · intro j hj
      exact htriple_uniform_nonneg j
    · intro j hj
      exact htriple_pointwise j hj
  have hloop_factorial :
      loopUniformProduct =
        (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
          ∏ j ∈ Finset.range ell, loopFloorCorrection j := by
    change
      (∏ j ∈ Finset.range ell,
        (((d : ℝ) - 1) / 2) / ((j + 1 : ℕ) : ℝ) * loopFloorCorrection j) = _
    exact mckayWormald_prod_const_div_succ_mul
      (((d : ℝ) - 1) / 2) loopFloorCorrection ell
  have hdouble_factorial :
      doubleUniformProduct =
        (((d : ℝ) - 1) ^ 2 / 4) ^ delta / (Nat.factorial delta : ℝ) *
          ∏ j ∈ Finset.range delta, doubleFloorCorrection j := by
    change
      (∏ j ∈ Finset.range delta,
        (((d : ℝ) - 1) ^ 2 / 4) / ((j + 1 : ℕ) : ℝ) *
          doubleFloorCorrection j) = _
    exact mckayWormald_prod_const_div_succ_mul
      (((d : ℝ) - 1) ^ 2 / 4) doubleFloorCorrection delta
  have htriple_factorial :
      tripleUniformProduct =
        ((((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
          (12 * ((n * d : ℕ) : ℝ))) ^ t / (Nat.factorial t : ℝ)) *
          ∏ j ∈ Finset.range t, tripleFloorCorrection j := by
    change
      (∏ j ∈ Finset.range t,
        ((((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
          (12 * ((n * d : ℕ) : ℝ))) / ((j + 1 : ℕ) : ℝ)) *
          tripleFloorCorrection j) = _
    exact mckayWormald_prod_const_div_succ_mul
      (((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
        (12 * ((n * d : ℕ) : ℝ))) tripleFloorCorrection t
  have hloop_uniform_product_nonneg : 0 ≤ loopUniformProduct := by
    dsimp [loopUniformProduct]
    exact Finset.prod_nonneg (fun j hj => hloop_uniform_nonneg j)
  have hdouble_uniform_product_nonneg : 0 ≤ doubleUniformProduct := by
    dsimp [doubleUniformProduct]
    exact Finset.prod_nonneg (fun j hj => hdouble_uniform_nonneg j)
  have htriple_uniform_product_nonneg : 0 ≤ tripleUniformProduct := by
    dsimp [tripleUniformProduct]
    exact Finset.prod_nonneg (fun j hj => htriple_uniform_nonneg j)
  have hloop_actual_product_nonneg : 0 ≤ loopActualProduct := by
    dsimp [loopActualProduct]
    exact Finset.prod_nonneg (fun j hj => hloop_actual_nonneg j hj)
  have hdouble_actual_product_nonneg : 0 ≤ doubleActualProduct := by
    dsimp [doubleActualProduct]
    exact Finset.prod_nonneg (fun j hj => hdouble_actual_nonneg j hj)
  have hcombined :
      loopUniformProduct * doubleUniformProduct * tripleUniformProduct ≤
        loopActualProduct * doubleActualProduct * tripleActualProduct := by
    calc
      loopUniformProduct * doubleUniformProduct * tripleUniformProduct ≤
          loopActualProduct * doubleUniformProduct * tripleUniformProduct := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hloop_product
            hdouble_uniform_product_nonneg)
          htriple_uniform_product_nonneg
      _ ≤ loopActualProduct * doubleActualProduct * tripleUniformProduct := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdouble_product
            hloop_actual_product_nonneg)
          htriple_uniform_product_nonneg
      _ ≤ loopActualProduct * doubleActualProduct * tripleActualProduct := by
        exact mul_le_mul_of_nonneg_left htriple_product
          (mul_nonneg hloop_actual_product_nonneg hdouble_actual_product_nonneg)
  have hactual :
      loopActualProduct * doubleActualProduct * tripleActualProduct =
        mckayWormaldFixedRectangleLowerEnvelope hL hD hT ell delta t := by
    simp [loopActualProduct, doubleActualProduct, tripleActualProduct,
      loopActualFactor, doubleActualFactor, tripleActualFactor,
      loopCorrection, doubleCorrection, tripleCorrection,
      loopIdx, doubleIdx, tripleIdx, B,
      mckayWormaldFixedRectangleLowerEnvelope]
  calc
    mckayWormaldFixedRectangleLowerFactorialEnvelope
      (n := n) (d := d) (L := L) (D := D) (T := T) ell delta t =
        ((((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
          ∏ j ∈ Finset.range ell, loopFloorCorrection j) *
          ((((d : ℝ) - 1) ^ 2 / 4) ^ delta /
            (Nat.factorial delta : ℝ) *
            ∏ j ∈ Finset.range delta, doubleFloorCorrection j) *
          (((((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
            (12 * ((n * d : ℕ) : ℝ))) ^ t /
            (Nat.factorial t : ℝ)) *
            ∏ j ∈ Finset.range t, tripleFloorCorrection j) := by
              simp [mckayWormaldFixedRectangleLowerFactorialEnvelope,
                loopFloorCorrection, doubleFloorCorrection, tripleFloorCorrection,
                rmin, Finset.prod_const, Finset.card_range]
    _ = loopUniformProduct * doubleUniformProduct * tripleUniformProduct := by
      rw [hloop_factorial, hdouble_factorial, htriple_factorial]
    _ ≤ loopActualProduct * doubleActualProduct * tripleActualProduct := hcombined
    _ = mckayWormaldFixedRectangleLowerEnvelope hL hD hT ell delta t := hactual

set_option maxHeartbeats 4800000 in
/-- The upper envelope at a class of the rectangle is at most its factorial form
`mckayWormaldFixedRectangleUpperFactorialEnvelope`, in which every residual is replaced by the
rectangle floor. -/
theorem mckayWormald_fixedRectangle_upperEnvelope_le_factorial
    {n d L D T ell delta t : ℕ}
    (hd : 3 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hell : ell ≤ L)
    (hdelta : delta ≤ D)
    (ht : t ≤ T)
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
            (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)) :
    mckayWormaldFixedRectangleUpperEnvelope hL hD hT ell delta t ≤
      mckayWormaldFixedRectangleUpperFactorialEnvelope
        (n := n) (d := d) (L := L) (D := D) (T := T) ell delta t := by
  let B : ℕ → ℕ → ℕ → mckayWormaldClassIndex n d :=
    fun a b c => mckayWormaldFixedRectangleClassIndex hL hD hT a b c
  let loopIdx : ℕ → mckayWormaldClassIndex n d := fun j => B j 0 0
  let doubleIdx : ℕ → mckayWormaldClassIndex n d := fun j => B ell j 0
  let tripleIdx : ℕ → mckayWormaldClassIndex n d := fun j => B ell delta j
  let rmin : ℕ := n * d - 2 * L - 4 * D - 6 * T
  let smax : ℕ := 2 * L + 4 * D + 6 * T
  let qLoop : ℝ :=
    2 * (((2 * L + 4 * D +
      mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
      (rmin : ℝ)
  let qDouble : ℝ :=
    2 * (((6 * L + 12 * D +
      mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
      (rmin : ℝ)
  let qTriple : ℝ :=
    ((((2 * smax + mckayWormaldTSwitchingCollisionCoefficient d) * rmin +
      smax ^ 2 : ℕ) : ℝ)) /
      ((rmin : ℝ) *
        ((rmin - mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ))
  let tripleBase : ℝ :=
    ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2
  let loopSource : ℕ → ℝ := fun j =>
    ((d : ℝ) - 1) / (2 * ((loopIdx (j + 1)).1.1 : ℝ)) *
      (1 +
        2 * (((2 * L + 4 * D +
          mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
          (mckayWormaldLSwitchingResidual (loopIdx (j + 1)) : ℝ))
  let loopSimple : ℕ → ℝ := fun j =>
    (((d : ℝ) - 1) / 2) / ((j + 1 : ℕ) : ℝ) * (1 + qLoop)
  let doubleSource : ℕ → ℝ := fun j =>
    ((d : ℝ) - 1) ^ 2 /
        (4 * ((doubleIdx (j + 1)).2.1.1 : ℝ)) *
      (1 +
        2 * (((6 * L + 12 * D +
          mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
          (mckayWormaldDSwitchingResidual (doubleIdx (j + 1)) : ℝ))
  let doubleSimple : ℕ → ℝ := fun j =>
    (((d : ℝ) - 1) ^ 2 / 4) / ((j + 1 : ℕ) : ℝ) * (1 + qDouble)
  let tripleSource : ℕ → ℝ := fun j =>
    tripleBase /
        (12 * ((tripleIdx (j + 1)).2.2.1 : ℝ) *
          (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ)) *
      (1 +
        (((2 * smax + mckayWormaldTSwitchingCollisionCoefficient d) *
              mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) +
            smax ^ 2 : ℕ) : ℝ) /
          ((mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ) *
            ((mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) -
              mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ)))
  let tripleSimple : ℕ → ℝ := fun j =>
    (tripleBase / (12 * (rmin : ℝ))) /
        ((j + 1 : ℕ) : ℝ) * (1 + qTriple)
  have hloop_coord : ∀ j ≤ ell, (loopIdx j).1.1 = j := by
    intro j hj
    dsimp [loopIdx, B, mckayWormaldFixedRectangleClassIndex]
    exact Nat.min_eq_left (le_trans hj hell)
  have hdouble_coord : ∀ j ≤ delta, (doubleIdx j).2.1.1 = j := by
    intro j hj
    dsimp [doubleIdx, B, mckayWormaldFixedRectangleClassIndex]
    exact Nat.min_eq_left (le_trans hj hdelta)
  have htriple_coord : ∀ j ≤ t, (tripleIdx j).2.2.1 = j := by
    intro j hj
    dsimp [tripleIdx, B, mckayWormaldFixedRectangleClassIndex]
    exact Nat.min_eq_left (le_trans hj ht)
  have hloop_floor : ∀ j < ell,
      rmin ≤ mckayWormaldLSwitchingResidual (loopIdx (j + 1)) := by
    intro j hj
    dsimp [rmin, loopIdx, B, mckayWormaldLSwitchingResidual,
      mckayWormaldFixedRectangleClassIndex]
    omega
  have hdouble_floor : ∀ j < delta,
      rmin ≤ mckayWormaldDSwitchingResidual (doubleIdx (j + 1)) := by
    intro j hj
    dsimp [rmin, doubleIdx, B, mckayWormaldDSwitchingResidual,
      mckayWormaldFixedRectangleClassIndex]
    omega
  have htriple_floor : ∀ j < t,
      rmin ≤ mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) := by
    intro j hj
    dsimp [rmin, tripleIdx, B, mckayWormaldTSwitchingResidual,
      mckayWormaldFixedRectangleClassIndex]
    omega
  have hC_floor :
      mckayWormaldTSwitchingCollisionCoefficient d < rmin := by
    rcases hrect L (le_refl _) D (le_refl _) T (le_refl _) with
      ⟨_, _, _, _, _, _, hTres, _⟩
    simpa [rmin, B, mckayWormaldTSwitchingResidual,
      mckayWormaldFixedRectangleClassIndex] using hTres
  have hrmin_nat : 0 < rmin :=
    lt_of_le_of_lt (Nat.zero_le _) hC_floor
  have hsub_nat :
      0 < rmin - mckayWormaldTSwitchingCollisionCoefficient d :=
    Nat.sub_pos_of_lt hC_floor
  have hrmin_real : (0 : ℝ) < (rmin : ℝ) := by
    exact_mod_cast hrmin_nat
  have hsub_real :
      (0 : ℝ) <
        ((rmin - mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ) := by
    exact_mod_cast hsub_nat
  have hloop_residual_pos : ∀ j < ell,
      0 < mckayWormaldLSwitchingResidual (loopIdx (j + 1)) := by
    intro j hj
    rcases hrect (j + 1) (by omega) 0 (by omega) 0 (by omega) with
      ⟨hres, _, _, _, _, _, _, _⟩
    simpa [loopIdx, B] using lt_of_le_of_lt (Nat.zero_le _) hres
  have hdouble_residual_pos : ∀ j < delta,
      0 < mckayWormaldDSwitchingResidual (doubleIdx (j + 1)) := by
    intro j hj
    rcases hrect ell hell (j + 1) (by omega) 0 (by omega) with
      ⟨_, _, _, hres, _, _, _, _⟩
    simpa [doubleIdx, B] using lt_of_le_of_lt (Nat.zero_le _) hres
  have htriple_residual_pos : ∀ j < t,
      0 < mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) := by
    intro j hj
    rcases hrect ell hell delta hdelta (j + 1) (by omega) with
      ⟨_, _, _, _, _, _, hres, _⟩
    simpa [tripleIdx, B] using lt_of_le_of_lt (Nat.zero_le _) hres
  have htriple_sub_pos : ∀ j < t,
      0 < mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) -
        mckayWormaldTSwitchingCollisionCoefficient d := by
    intro j hj
    rcases hrect ell hell delta hdelta (j + 1) (by omega) with
      ⟨_, _, _, _, _, _, hres, _⟩
    exact Nat.sub_pos_of_lt (by simpa [tripleIdx, B] using hres)
  have hqLoop_nonneg : 0 ≤ qLoop := by
    dsimp [qLoop]
    exact div_nonneg (by positivity) (le_of_lt hrmin_real)
  have hqDouble_nonneg : 0 ≤ qDouble := by
    dsimp [qDouble]
    exact div_nonneg (by positivity) (le_of_lt hrmin_real)
  have hqTriple_nonneg : 0 ≤ qTriple := by
    dsimp [qTriple]
    exact div_nonneg (by positivity)
      (le_of_lt (mul_pos hrmin_real hsub_real))
  have hd1_nonneg : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have hdreal : (3 : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast hd
    linarith
  have hd2_nonneg : (0 : ℝ) ≤ (d : ℝ) - 2 := by
    have hdreal : (3 : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast hd
    linarith
  have htripleBase_nonneg : 0 ≤ tripleBase := by
    dsimp [tripleBase]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hloop_factor : ∀ j < ell, loopSource j ≤ loopSimple j := by
    intro j hj
    have hR : 0 < mckayWormaldLSwitchingResidual (loopIdx (j + 1)) :=
      hloop_residual_pos j hj
    have hRreal : (0 : ℝ) <
        (mckayWormaldLSwitchingResidual (loopIdx (j + 1)) : ℝ) := by
      exact_mod_cast hR
    have hfloor : (rmin : ℝ) ≤
        (mckayWormaldLSwitchingResidual (loopIdx (j + 1)) : ℝ) := by
      exact_mod_cast hloop_floor j hj
    have hnum : (0 : ℝ) ≤
        2 * (((2 * L + 4 * D +
          mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) := by
      positivity
    have hfrac :
        2 * (((2 * L + 4 * D +
          mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
            (mckayWormaldLSwitchingResidual (loopIdx (j + 1)) : ℝ) ≤
          2 * (((2 * L + 4 * D +
            mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
            (rmin : ℝ) :=
      div_le_div_of_nonneg_left hnum hrmin_real hfloor
    have hcorr :
        1 + 2 * (((2 * L + 4 * D +
          mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
            (mckayWormaldLSwitchingResidual (loopIdx (j + 1)) : ℝ) ≤
          1 + qLoop := by
      simpa only [qLoop, add_comm] using add_le_add_left hfrac 1
    have hcoordNat : (loopIdx (j + 1)).1.1 = j + 1 :=
      hloop_coord (j + 1) (by omega)
    have hcoord : (0 : ℝ) < ((loopIdx (j + 1)).1.1 : ℝ) := by
      rw [hcoordNat]
      exact_mod_cast (show 0 < j + 1 by omega)
    dsimp [loopSource, loopSimple]
    rw [hloop_coord (j + 1) (by omega)]
    have hlead :
        ((d : ℝ) - 1) / (2 * ((j + 1 : ℕ) : ℝ)) =
          (((d : ℝ) - 1) / 2) / ((j + 1 : ℕ) : ℝ) := by
      field_simp
    calc
      ((d : ℝ) - 1) / (2 * ((j + 1 : ℕ) : ℝ)) *
          (1 + 2 * (((2 * L + 4 * D +
            mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
              (mckayWormaldLSwitchingResidual (loopIdx (j + 1)) : ℝ)) =
        (((d : ℝ) - 1) / 2) / ((j + 1 : ℕ) : ℝ) *
          (1 + 2 * (((2 * L + 4 * D +
            mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
              (mckayWormaldLSwitchingResidual (loopIdx (j + 1)) : ℝ)) := by
            rw [hlead]
      _ ≤ (((d : ℝ) - 1) / 2) / ((j + 1 : ℕ) : ℝ) * (1 + qLoop) := by
        exact mul_le_mul_of_nonneg_left hcorr (by positivity)
  have hdouble_factor : ∀ j < delta, doubleSource j ≤ doubleSimple j := by
    intro j hj
    have hR : 0 < mckayWormaldDSwitchingResidual (doubleIdx (j + 1)) :=
      hdouble_residual_pos j hj
    have hRreal : (0 : ℝ) <
        (mckayWormaldDSwitchingResidual (doubleIdx (j + 1)) : ℝ) := by
      exact_mod_cast hR
    have hfloor : (rmin : ℝ) ≤
        (mckayWormaldDSwitchingResidual (doubleIdx (j + 1)) : ℝ) := by
      exact_mod_cast hdouble_floor j hj
    have hnum : (0 : ℝ) ≤
        2 * (((6 * L + 12 * D +
          mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) := by
      positivity
    have hfrac :
        2 * (((6 * L + 12 * D +
          mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
            (mckayWormaldDSwitchingResidual (doubleIdx (j + 1)) : ℝ) ≤
          2 * (((6 * L + 12 * D +
            mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
            (rmin : ℝ) :=
      div_le_div_of_nonneg_left hnum hrmin_real hfloor
    have hcorr :
        1 + 2 * (((6 * L + 12 * D +
          mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
            (mckayWormaldDSwitchingResidual (doubleIdx (j + 1)) : ℝ) ≤
          1 + qDouble := by
      simpa only [qDouble, add_comm] using add_le_add_left hfrac 1
    dsimp [doubleSource, doubleSimple]
    rw [hdouble_coord (j + 1) (by omega)]
    have hlead :
        ((d : ℝ) - 1) ^ 2 / (4 * ((j + 1 : ℕ) : ℝ)) =
          (((d : ℝ) - 1) ^ 2 / 4) / ((j + 1 : ℕ) : ℝ) := by
      field_simp
    calc
      ((d : ℝ) - 1) ^ 2 / (4 * ((j + 1 : ℕ) : ℝ)) *
          (1 + 2 * (((6 * L + 12 * D +
            mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
              (mckayWormaldDSwitchingResidual (doubleIdx (j + 1)) : ℝ)) =
        (((d : ℝ) - 1) ^ 2 / 4) / ((j + 1 : ℕ) : ℝ) *
          (1 + 2 * (((6 * L + 12 * D +
            mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
              (mckayWormaldDSwitchingResidual (doubleIdx (j + 1)) : ℝ)) := by
            rw [hlead]
      _ ≤ (((d : ℝ) - 1) ^ 2 / 4) / ((j + 1 : ℕ) : ℝ) * (1 + qDouble) := by
        exact mul_le_mul_of_nonneg_left hcorr (by positivity)
  have htriple_factor : ∀ j < t, tripleSource j ≤ tripleSimple j := by
    intro j hj
    have hR : 0 < mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) :=
      htriple_residual_pos j hj
    have hRreal : (0 : ℝ) <
        (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ) := by
      exact_mod_cast hR
    have hfloor : (rmin : ℝ) ≤
        (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ) := by
      exact_mod_cast htriple_floor j hj
    have hC :
        mckayWormaldTSwitchingCollisionCoefficient d <
          mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) := by
      have h := htriple_sub_pos j hj
      omega
    have hCreal : (mckayWormaldTSwitchingCollisionCoefficient d : ℝ) <
        (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ) := by
      exact_mod_cast hC
    have hCminreal :
        (mckayWormaldTSwitchingCollisionCoefficient d : ℝ) < (rmin : ℝ) := by
      exact_mod_cast hC_floor
    have hsub : 0 <
        mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) -
          mckayWormaldTSwitchingCollisionCoefficient d :=
      htriple_sub_pos j hj
    have hsubR : (0 : ℝ) <
        ((mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) -
          mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ) := by
      exact_mod_cast hsub
    have hTres_sub :
        ((mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) -
          mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ) =
          (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ) -
            (mckayWormaldTSwitchingCollisionCoefficient d : ℝ) := by
      exact_mod_cast Nat.cast_sub (Nat.le_of_lt hC)
    have hrmin_sub :
        ((rmin - mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ) =
          (rmin : ℝ) -
            (mckayWormaldTSwitchingCollisionCoefficient d : ℝ) := by
      exact_mod_cast Nat.cast_sub (Nat.le_of_lt hC_floor)
    have hfrac' :=
      mckayWormald_fractional_correction_le_of_residual_floor
        (a := ((2 * smax + mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ))
        (b := ((smax ^ 2 : ℕ) : ℝ))
        (c := (mckayWormaldTSwitchingCollisionCoefficient d : ℝ))
        (r := (rmin : ℝ))
        (R := (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ))
        (by positivity) (by positivity) hrmin_real hCminreal hfloor
    have hfrac :
        (((2 * smax + mckayWormaldTSwitchingCollisionCoefficient d) *
              mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) +
            smax ^ 2 : ℕ) : ℝ) /
            ((mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ) *
              ((mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) -
                mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ)) ≤
          (((2 * smax + mckayWormaldTSwitchingCollisionCoefficient d) * rmin +
              smax ^ 2 : ℕ) : ℝ) /
            ((rmin : ℝ) *
              ((rmin - mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ)) := by
      simpa [hTres_sub, hrmin_sub, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
        using hfrac'
    have hcorr :
        1 +
            (((2 * smax + mckayWormaldTSwitchingCollisionCoefficient d) *
                  mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) +
                smax ^ 2 : ℕ) : ℝ) /
              ((mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ) *
                ((mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) -
                  mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ)) ≤
          1 + qTriple := by
      simpa only [qTriple, add_comm] using add_le_add_left hfrac 1
    have hcoordNat : (tripleIdx (j + 1)).2.2.1 = j + 1 :=
      htriple_coord (j + 1) (by omega)
    have hcoord : (0 : ℝ) < ((tripleIdx (j + 1)).2.2.1 : ℝ) := by
      rw [hcoordNat]
      exact_mod_cast (show 0 < j + 1 by omega)
    have hden_order :
        12 * (rmin : ℝ) * ((tripleIdx (j + 1)).2.2.1 : ℝ) ≤
          12 * ((tripleIdx (j + 1)).2.2.1 : ℝ) *
            (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ) := by
      calc
        12 * (rmin : ℝ) * ((tripleIdx (j + 1)).2.2.1 : ℝ) =
            (12 * ((tripleIdx (j + 1)).2.2.1 : ℝ)) * (rmin : ℝ) := by ring
        _ ≤ (12 * ((tripleIdx (j + 1)).2.2.1 : ℝ)) *
            (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ) := by
              exact mul_le_mul_of_nonneg_left hfloor (by positivity)
        _ = 12 * ((tripleIdx (j + 1)).2.2.1 : ℝ) *
            (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ) := by ring
    have hdiv :
        tripleBase /
            (12 * ((tripleIdx (j + 1)).2.2.1 : ℝ) *
              (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ)) ≤
          tripleBase /
            (12 * (rmin : ℝ) * ((tripleIdx (j + 1)).2.2.1 : ℝ)) := by
      exact div_le_div_of_nonneg_left htripleBase_nonneg
        (by positivity) hden_order
    have hrewrite :
        tripleBase /
            (12 * (rmin : ℝ) * ((tripleIdx (j + 1)).2.2.1 : ℝ)) =
          (tripleBase / (12 * (rmin : ℝ))) /
            ((tripleIdx (j + 1)).2.2.1 : ℝ) := by
      field_simp [ne_of_gt hrmin_real, ne_of_gt hcoord]
    have hlead :
        tripleBase /
            (12 * ((tripleIdx (j + 1)).2.2.1 : ℝ) *
              (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ)) ≤
          (tripleBase / (12 * (rmin : ℝ))) /
            ((tripleIdx (j + 1)).2.2.1 : ℝ) := hdiv.trans_eq hrewrite
    rw [hcoordNat] at hlead
    have hsource_corr_nonneg : (0 : ℝ) ≤
        1 +
          (((2 * smax + mckayWormaldTSwitchingCollisionCoefficient d) *
                mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) +
              smax ^ 2 : ℕ) : ℝ) /
            ((mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ) *
              ((mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) -
                mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ)) := by
      exact add_nonneg (by norm_num)
        (div_nonneg (by positivity)
          (le_of_lt (mul_pos hRreal hsubR)))
    dsimp [tripleSource, tripleSimple]
    rw [htriple_coord (j + 1) (by omega)]
    calc
      tripleBase /
          (12 * ((j + 1 : ℕ) : ℝ) *
            (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ)) *
          (1 +
            (((2 * smax + mckayWormaldTSwitchingCollisionCoefficient d) *
                  mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) +
                smax ^ 2 : ℕ) : ℝ) /
              ((mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ) *
                ((mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) -
                  mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ))) ≤
        (tripleBase / (12 * (rmin : ℝ))) /
            ((j + 1 : ℕ) : ℝ) *
          (1 +
            (((2 * smax + mckayWormaldTSwitchingCollisionCoefficient d) *
                  mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) +
                smax ^ 2 : ℕ) : ℝ) /
              ((mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ) *
                ((mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) -
                  mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ))) := by
            exact mul_le_mul_of_nonneg_right hlead hsource_corr_nonneg
      _ ≤ (tripleBase / (12 * (rmin : ℝ))) /
            ((j + 1 : ℕ) : ℝ) * (1 + qTriple) := by
        exact mul_le_mul_of_nonneg_left hcorr (by positivity)
  have hloop_source_nonneg : ∀ j < ell, 0 ≤ loopSource j := by
    intro j hj
    have hRreal : (0 : ℝ) <
        (mckayWormaldLSwitchingResidual (loopIdx (j + 1)) : ℝ) := by
      exact_mod_cast hloop_residual_pos j hj
    have hcoordNat : (loopIdx (j + 1)).1.1 = j + 1 :=
      hloop_coord (j + 1) (by omega)
    have hcoord : (0 : ℝ) < ((loopIdx (j + 1)).1.1 : ℝ) := by
      rw [hcoordNat]
      exact_mod_cast (show 0 < j + 1 by omega)
    have hmain : (0 : ℝ) ≤
        ((d : ℝ) - 1) / (2 * ((loopIdx (j + 1)).1.1 : ℝ)) := by
      exact div_nonneg hd1_nonneg
        (le_of_lt (mul_pos (by norm_num) hcoord))
    have hcorr : (0 : ℝ) ≤
        1 + 2 * (((2 * L + 4 * D +
          mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
            (mckayWormaldLSwitchingResidual (loopIdx (j + 1)) : ℝ) := by
      exact add_nonneg (by norm_num)
        (div_nonneg (by positivity) (le_of_lt hRreal))
    exact mul_nonneg hmain hcorr
  have hdouble_source_nonneg : ∀ j < delta, 0 ≤ doubleSource j := by
    intro j hj
    have hRreal : (0 : ℝ) <
        (mckayWormaldDSwitchingResidual (doubleIdx (j + 1)) : ℝ) := by
      exact_mod_cast hdouble_residual_pos j hj
    have hcoordNat : (doubleIdx (j + 1)).2.1.1 = j + 1 :=
      hdouble_coord (j + 1) (by omega)
    have hcoord : (0 : ℝ) < ((doubleIdx (j + 1)).2.1.1 : ℝ) := by
      rw [hcoordNat]
      exact_mod_cast (show 0 < j + 1 by omega)
    have hmain : (0 : ℝ) ≤
        ((d : ℝ) - 1) ^ 2 /
          (4 * ((doubleIdx (j + 1)).2.1.1 : ℝ)) := by
      exact div_nonneg (sq_nonneg _)
        (le_of_lt (mul_pos (by norm_num) hcoord))
    have hcorr : (0 : ℝ) ≤
        1 + 2 * (((6 * L + 12 * D +
          mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
            (mckayWormaldDSwitchingResidual (doubleIdx (j + 1)) : ℝ) := by
      exact add_nonneg (by norm_num)
        (div_nonneg (by positivity) (le_of_lt hRreal))
    exact mul_nonneg hmain hcorr
  have htriple_source_nonneg : ∀ j < t, 0 ≤ tripleSource j := by
    intro j hj
    have hRreal : (0 : ℝ) <
        (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ) := by
      exact_mod_cast htriple_residual_pos j hj
    have hsubR : (0 : ℝ) <
        ((mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) -
          mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ) := by
      exact_mod_cast htriple_sub_pos j hj
    have hcoordNat : (tripleIdx (j + 1)).2.2.1 = j + 1 :=
      htriple_coord (j + 1) (by omega)
    have hcoord : (0 : ℝ) < ((tripleIdx (j + 1)).2.2.1 : ℝ) := by
      rw [hcoordNat]
      exact_mod_cast (show 0 < j + 1 by omega)
    have hmain : (0 : ℝ) ≤
        tripleBase /
          (12 * ((tripleIdx (j + 1)).2.2.1 : ℝ) *
            (mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ)) := by
      exact div_nonneg htripleBase_nonneg
        (le_of_lt (mul_pos (mul_pos (by norm_num) hcoord) hRreal))
    have hcorr : (0 : ℝ) ≤
        1 +
          (((2 * smax + mckayWormaldTSwitchingCollisionCoefficient d) *
                mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) +
              smax ^ 2 : ℕ) : ℝ) /
            ((mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) : ℝ) *
              ((mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) -
                mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ)) := by
      exact add_nonneg (by norm_num)
        (div_nonneg (by positivity)
          (le_of_lt (mul_pos hRreal hsubR)))
    exact mul_nonneg hmain hcorr
  have hdouble_source_nonneg_prod :
      0 ≤ ∏ j ∈ Finset.range delta, doubleSource j := by
    apply Finset.prod_nonneg
    intro j hj
    exact hdouble_source_nonneg j (Finset.mem_range.mp hj)
  have htriple_source_nonneg_prod :
      0 ≤ ∏ j ∈ Finset.range t, tripleSource j := by
    apply Finset.prod_nonneg
    intro j hj
    exact htriple_source_nonneg j (Finset.mem_range.mp hj)
  have hloop_prod :
      (∏ j ∈ Finset.range ell, loopSource j) ≤
        ∏ j ∈ Finset.range ell, loopSimple j := by
    apply Finset.prod_le_prod₀
    · intro j hj
      exact hloop_source_nonneg j (Finset.mem_range.mp hj)
    · intro j hj
      exact hloop_factor j (Finset.mem_range.mp hj)
  have hdouble_prod :
      (∏ j ∈ Finset.range delta, doubleSource j) ≤
        ∏ j ∈ Finset.range delta, doubleSimple j := by
    apply Finset.prod_le_prod₀
    · intro j hj
      exact hdouble_source_nonneg j (Finset.mem_range.mp hj)
    · intro j hj
      exact hdouble_factor j (Finset.mem_range.mp hj)
  have htriple_prod :
      (∏ j ∈ Finset.range t, tripleSource j) ≤
        ∏ j ∈ Finset.range t, tripleSimple j := by
    apply Finset.prod_le_prod₀
    · intro j hj
      exact htriple_source_nonneg j (Finset.mem_range.mp hj)
    · intro j hj
      exact htriple_factor j (Finset.mem_range.mp hj)
  have hloop_simple_nonneg :
      0 ≤ ∏ j ∈ Finset.range ell, loopSimple j := by
    apply Finset.prod_nonneg
    intro j hj
    dsimp [loopSimple]
    have hjpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.zero_lt_succ j)
    exact mul_nonneg
      (div_nonneg (div_nonneg hd1_nonneg (by norm_num)) (le_of_lt hjpos))
      (add_nonneg (by norm_num) hqLoop_nonneg)
  have hdouble_simple_nonneg :
      0 ≤ ∏ j ∈ Finset.range delta, doubleSimple j := by
    apply Finset.prod_nonneg
    intro j hj
    dsimp [doubleSimple]
    have hjpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.zero_lt_succ j)
    exact mul_nonneg
      (div_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (le_of_lt hjpos))
      (add_nonneg (by norm_num) hqDouble_nonneg)
  have htriple_simple_nonneg :
      0 ≤ ∏ j ∈ Finset.range t, tripleSimple j := by
    apply Finset.prod_nonneg
    intro j hj
    dsimp [tripleSimple]
    have hjpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.zero_lt_succ j)
    exact mul_nonneg
      (div_nonneg
        (div_nonneg htripleBase_nonneg
          (le_of_lt (mul_pos (by norm_num) hrmin_real)))
        (le_of_lt hjpos))
      (add_nonneg (by norm_num) hqTriple_nonneg)
  have htotal :
      (∏ j ∈ Finset.range ell, loopSource j) *
          (∏ j ∈ Finset.range delta, doubleSource j) *
          (∏ j ∈ Finset.range t, tripleSource j) ≤
        (∏ j ∈ Finset.range ell, loopSimple j) *
          (∏ j ∈ Finset.range delta, doubleSimple j) *
          (∏ j ∈ Finset.range t, tripleSimple j) := by
    calc
      (∏ j ∈ Finset.range ell, loopSource j) *
            (∏ j ∈ Finset.range delta, doubleSource j) *
            (∏ j ∈ Finset.range t, tripleSource j) ≤
          (∏ j ∈ Finset.range ell, loopSimple j) *
            (∏ j ∈ Finset.range delta, doubleSource j) *
            (∏ j ∈ Finset.range t, tripleSource j) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hloop_prod hdouble_source_nonneg_prod)
          htriple_source_nonneg_prod
      _ ≤ (∏ j ∈ Finset.range ell, loopSimple j) *
            (∏ j ∈ Finset.range delta, doubleSimple j) *
            (∏ j ∈ Finset.range t, tripleSource j) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdouble_prod hloop_simple_nonneg)
          htriple_source_nonneg_prod
      _ ≤ (∏ j ∈ Finset.range ell, loopSimple j) *
            (∏ j ∈ Finset.range delta, doubleSimple j) *
            (∏ j ∈ Finset.range t, tripleSimple j) := by
        exact mul_le_mul_of_nonneg_left htriple_prod
          (mul_nonneg hloop_simple_nonneg hdouble_simple_nonneg)
  have hloop_factorial :
      (∏ j ∈ Finset.range ell, loopSimple j) =
        (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
          ∏ j ∈ Finset.range ell, (1 + qLoop) := by
    simpa [loopSimple] using
      (mckayWormald_prod_const_div_succ_mul
        (((d : ℝ) - 1) / 2) (fun _ => 1 + qLoop) ell)
  have hdouble_factorial :
      (∏ j ∈ Finset.range delta, doubleSimple j) =
        (((d : ℝ) - 1) ^ 2 / 4) ^ delta /
            (Nat.factorial delta : ℝ) *
          ∏ j ∈ Finset.range delta, (1 + qDouble) := by
    simpa [doubleSimple] using
      (mckayWormald_prod_const_div_succ_mul
        (((d : ℝ) - 1) ^ 2 / 4) (fun _ => 1 + qDouble) delta)
  have htriple_factorial :
      (∏ j ∈ Finset.range t, tripleSimple j) =
        (tripleBase / (12 * (rmin : ℝ))) ^ t /
            (Nat.factorial t : ℝ) *
          ∏ j ∈ Finset.range t, (1 + qTriple) := by
    simpa [tripleSimple] using
      (mckayWormald_prod_const_div_succ_mul
        (tripleBase / (12 * (rmin : ℝ))) (fun _ => 1 + qTriple) t)
  calc
    mckayWormaldFixedRectangleUpperEnvelope hL hD hT ell delta t =
        (∏ j ∈ Finset.range ell, loopSource j) *
            (∏ j ∈ Finset.range delta, doubleSource j) *
            (∏ j ∈ Finset.range t, tripleSource j) := by
      simp [mckayWormaldFixedRectangleUpperEnvelope, loopSource, doubleSource,
        tripleSource, loopIdx, doubleIdx, tripleIdx, B, tripleBase, smax]
    _ ≤ (∏ j ∈ Finset.range ell, loopSimple j) *
          (∏ j ∈ Finset.range delta, doubleSimple j) *
          (∏ j ∈ Finset.range t, tripleSimple j) := htotal
    _ = mckayWormaldFixedRectangleUpperFactorialEnvelope
      (n := n) (d := d) (L := L) (D := D) (T := T) ell delta t := by
      rw [hloop_factorial, hdouble_factorial, htriple_factorial]
      simp [mckayWormaldFixedRectangleUpperFactorialEnvelope, qLoop, qDouble,
        qTriple, tripleBase, smax, rmin]

set_option maxHeartbeats 3600000 in
/-- The sum of the factorial upper envelope over the rectangle is at most a product of three
exponentials: each truncated exponential series is bounded by `exp((d - 1) / 2)`,
`exp((d - 1)² / 4)` or `exp((d - 1)² (d - 2)² / (12 r))`, and each correction power by the
exponential of the cutoff times the correction. -/
theorem mckayWormald_fixedRectangle_upperFactorial_sum_le_exp_product
    {n d L D T : ℕ}
    (hd : 3 ≤ d)
    (hC : mckayWormaldTSwitchingCollisionCoefficient d <
      n * d - 2 * L - 4 * D - 6 * T) :
    (∑ t ∈ Finset.range (T + 1),
      ∑ delta ∈ Finset.range (D + 1),
        ∑ ell ∈ Finset.range (L + 1),
          mckayWormaldFixedRectangleUpperFactorialEnvelope
            (n := n) (d := d) (L := L) (D := D) (T := T) ell delta t) ≤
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
                mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ)))))) := by
  let rmin : ℕ := n * d - 2 * L - 4 * D - 6 * T
  let smax : ℕ := 2 * L + 4 * D + 6 * T
  let qLoop : ℝ :=
    2 * (((2 * L + 4 * D +
      mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
      (rmin : ℝ)
  let qDouble : ℝ :=
    2 * (((6 * L + 12 * D +
      mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
      (rmin : ℝ)
  let qTriple : ℝ :=
    ((((2 * smax + mckayWormaldTSwitchingCollisionCoefficient d) * rmin +
      smax ^ 2 : ℕ) : ℝ)) /
      ((rmin : ℝ) *
        ((rmin - mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ))
  let tripleBase : ℝ :=
    ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2
  let loopTerm : ℕ → ℝ := fun ell =>
    (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
      ∏ j ∈ Finset.range ell, (1 + qLoop)
  let doubleTerm : ℕ → ℝ := fun delta =>
    (((d : ℝ) - 1) ^ 2 / 4) ^ delta / (Nat.factorial delta : ℝ) *
      ∏ j ∈ Finset.range delta, (1 + qDouble)
  let tripleTerm : ℕ → ℝ := fun t =>
    (tripleBase / (12 * (rmin : ℝ))) ^ t / (Nat.factorial t : ℝ) *
      ∏ j ∈ Finset.range t, (1 + qTriple)
  let loopExp : ℝ :=
    Real.exp (((d : ℝ) - 1) / 2) * Real.exp ((L : ℝ) * qLoop)
  let doubleExp : ℝ :=
    Real.exp (((d : ℝ) - 1) ^ 2 / 4) * Real.exp ((D : ℝ) * qDouble)
  let tripleExp : ℝ :=
    Real.exp (tripleBase / (12 * (rmin : ℝ))) *
      Real.exp ((T : ℝ) * qTriple)
  have hC' : mckayWormaldTSwitchingCollisionCoefficient d < rmin := by
    simpa [rmin] using hC
  have hrmin_nat : 0 < rmin :=
    lt_of_le_of_lt (Nat.zero_le _) hC'
  have hsub_nat :
      0 < rmin - mckayWormaldTSwitchingCollisionCoefficient d :=
    Nat.sub_pos_of_lt hC'
  have hrmin_real : (0 : ℝ) < (rmin : ℝ) := by
    exact_mod_cast hrmin_nat
  have hsub_real :
      (0 : ℝ) <
        ((rmin - mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ) := by
    exact_mod_cast hsub_nat
  have hqLoop_nonneg : 0 ≤ qLoop := by
    dsimp [qLoop]
    exact div_nonneg (by positivity) (le_of_lt hrmin_real)
  have hqDouble_nonneg : 0 ≤ qDouble := by
    dsimp [qDouble]
    exact div_nonneg (by positivity) (le_of_lt hrmin_real)
  have hqTriple_nonneg : 0 ≤ qTriple := by
    dsimp [qTriple]
    exact div_nonneg (by positivity)
      (le_of_lt (mul_pos hrmin_real hsub_real))
  have hdreal : (3 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast hd
  have hLoopBase : (0 : ℝ) ≤ ((d : ℝ) - 1) / 2 := by
    linarith
  have hDoubleBase : (0 : ℝ) ≤ ((d : ℝ) - 1) ^ 2 / 4 := by
    positivity
  have hTripleBase : 0 ≤ tripleBase := by
    dsimp [tripleBase]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hTripleMain :
      (0 : ℝ) ≤ tripleBase / (12 * (rmin : ℝ)) := by
    exact div_nonneg hTripleBase
      (le_of_lt (mul_pos (by norm_num) hrmin_real))
  have hloop_series :
      (∑ ell ∈ Finset.range (L + 1), loopTerm ell) ≤ loopExp := by
    have hs :=
      mckayWormald_factorial_series_sum_le_exp_mul_exp
        (((d : ℝ) - 1) / 2) L (fun _ => 1 + qLoop) (fun _ => qLoop)
        hLoopBase
        (fun _ => add_nonneg (by norm_num) hqLoop_nonneg)
        (fun _ => hqLoop_nonneg)
        (fun _ => le_rfl)
    calc
      (∑ ell ∈ Finset.range (L + 1), loopTerm ell) ≤
          Real.exp (((d : ℝ) - 1) / 2) *
            Real.exp (∑ j ∈ Finset.range L, qLoop) := by
        simpa [loopTerm] using hs
      _ = loopExp := by
        simp [loopExp]
  have hdouble_series :
      (∑ delta ∈ Finset.range (D + 1), doubleTerm delta) ≤ doubleExp := by
    have hs :=
      mckayWormald_factorial_series_sum_le_exp_mul_exp
        (((d : ℝ) - 1) ^ 2 / 4) D (fun _ => 1 + qDouble) (fun _ => qDouble)
        hDoubleBase
        (fun _ => add_nonneg (by norm_num) hqDouble_nonneg)
        (fun _ => hqDouble_nonneg)
        (fun _ => le_rfl)
    calc
      (∑ delta ∈ Finset.range (D + 1), doubleTerm delta) ≤
          Real.exp (((d : ℝ) - 1) ^ 2 / 4) *
            Real.exp (∑ j ∈ Finset.range D, qDouble) := by
        simpa [doubleTerm] using hs
      _ = doubleExp := by
        simp [doubleExp]
  have htriple_series :
      (∑ t ∈ Finset.range (T + 1), tripleTerm t) ≤ tripleExp := by
    have hs :=
      mckayWormald_factorial_series_sum_le_exp_mul_exp
        (tripleBase / (12 * (rmin : ℝ))) T
        (fun _ => 1 + qTriple) (fun _ => qTriple)
        hTripleMain
        (fun _ => add_nonneg (by norm_num) hqTriple_nonneg)
        (fun _ => hqTriple_nonneg)
        (fun _ => le_rfl)
    calc
      (∑ t ∈ Finset.range (T + 1), tripleTerm t) ≤
          Real.exp (tripleBase / (12 * (rmin : ℝ))) *
            Real.exp (∑ j ∈ Finset.range T, qTriple) := by
        simpa [tripleTerm] using hs
      _ = tripleExp := by
        simp [tripleExp]
  have hfactor :
      (∑ t ∈ Finset.range (T + 1),
        ∑ delta ∈ Finset.range (D + 1),
          ∑ ell ∈ Finset.range (L + 1),
            mckayWormaldFixedRectangleUpperFactorialEnvelope
              (n := n) (d := d) (L := L) (D := D) (T := T) ell delta t) =
        (∑ ell ∈ Finset.range (L + 1), loopTerm ell) *
          (∑ delta ∈ Finset.range (D + 1), doubleTerm delta) *
          (∑ t ∈ Finset.range (T + 1), tripleTerm t) := by
    calc
      (∑ t ∈ Finset.range (T + 1),
          ∑ delta ∈ Finset.range (D + 1),
            ∑ ell ∈ Finset.range (L + 1),
              mckayWormaldFixedRectangleUpperFactorialEnvelope
                (n := n) (d := d) (L := L) (D := D) (T := T) ell delta t) =
          ∑ t ∈ Finset.range (T + 1),
            ∑ delta ∈ Finset.range (D + 1),
              ∑ ell ∈ Finset.range (L + 1),
                loopTerm ell * doubleTerm delta * tripleTerm t := by
        apply Finset.sum_congr rfl
        intro t ht
        apply Finset.sum_congr rfl
        intro delta hdelta
        apply Finset.sum_congr rfl
        intro ell hell
        simp [mckayWormaldFixedRectangleUpperFactorialEnvelope, loopTerm,
          doubleTerm, tripleTerm, qLoop, qDouble, qTriple, tripleBase, smax,
          rmin]
      _ = ∑ t ∈ Finset.range (T + 1),
          ∑ delta ∈ Finset.range (D + 1),
            ((∑ ell ∈ Finset.range (L + 1), loopTerm ell) *
              doubleTerm delta) * tripleTerm t := by
        apply Finset.sum_congr rfl
        intro t ht
        apply Finset.sum_congr rfl
        intro delta hdelta
        rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ = ∑ t ∈ Finset.range (T + 1),
          (((∑ ell ∈ Finset.range (L + 1), loopTerm ell) *
            (∑ delta ∈ Finset.range (D + 1), doubleTerm delta)) *
              tripleTerm t) := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = ((∑ ell ∈ Finset.range (L + 1), loopTerm ell) *
          (∑ delta ∈ Finset.range (D + 1), doubleTerm delta)) *
            (∑ t ∈ Finset.range (T + 1), tripleTerm t) := by
        rw [← Finset.mul_sum]
      _ = (∑ ell ∈ Finset.range (L + 1), loopTerm ell) *
          (∑ delta ∈ Finset.range (D + 1), doubleTerm delta) *
            (∑ t ∈ Finset.range (T + 1), tripleTerm t) := by
        ring
  have hloop_nonneg :
      0 ≤ ∑ ell ∈ Finset.range (L + 1), loopTerm ell := by
    apply Finset.sum_nonneg
    intro ell hell
    dsimp [loopTerm]
    exact mul_nonneg
      (div_nonneg (pow_nonneg hLoopBase _) (by positivity))
      (Finset.prod_nonneg (fun _ _ => add_nonneg (by norm_num) hqLoop_nonneg))
  have hdouble_nonneg :
      0 ≤ ∑ delta ∈ Finset.range (D + 1), doubleTerm delta := by
    apply Finset.sum_nonneg
    intro delta hdelta
    dsimp [doubleTerm]
    exact mul_nonneg
      (div_nonneg (pow_nonneg hDoubleBase _) (by positivity))
      (Finset.prod_nonneg
        (fun _ _ => add_nonneg (by norm_num) hqDouble_nonneg))
  have htriple_nonneg :
      0 ≤ ∑ t ∈ Finset.range (T + 1), tripleTerm t := by
    apply Finset.sum_nonneg
    intro t ht
    dsimp [tripleTerm]
    exact mul_nonneg
      (div_nonneg (pow_nonneg hTripleMain _) (by positivity))
      (Finset.prod_nonneg
        (fun _ _ => add_nonneg (by norm_num) hqTriple_nonneg))
  have hloopExp_nonneg : 0 ≤ loopExp := by
    dsimp [loopExp]
    exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hdoubleExp_nonneg : 0 ≤ doubleExp := by
    dsimp [doubleExp]
    exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hcombined :
      (∑ ell ∈ Finset.range (L + 1), loopTerm ell) *
          (∑ delta ∈ Finset.range (D + 1), doubleTerm delta) *
          (∑ t ∈ Finset.range (T + 1), tripleTerm t) ≤
        loopExp * doubleExp * tripleExp := by
    calc
      (∑ ell ∈ Finset.range (L + 1), loopTerm ell) *
            (∑ delta ∈ Finset.range (D + 1), doubleTerm delta) *
            (∑ t ∈ Finset.range (T + 1), tripleTerm t) ≤
          loopExp *
            (∑ delta ∈ Finset.range (D + 1), doubleTerm delta) *
            (∑ t ∈ Finset.range (T + 1), tripleTerm t) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hloop_series hdouble_nonneg)
          htriple_nonneg
      _ ≤ loopExp * doubleExp *
            (∑ t ∈ Finset.range (T + 1), tripleTerm t) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdouble_series hloopExp_nonneg)
          htriple_nonneg
      _ ≤ loopExp * doubleExp * tripleExp := by
        exact mul_le_mul_of_nonneg_left htriple_series
          (mul_nonneg hloopExp_nonneg hdoubleExp_nonneg)
  calc
    (∑ t ∈ Finset.range (T + 1),
        ∑ delta ∈ Finset.range (D + 1),
          ∑ ell ∈ Finset.range (L + 1),
            mckayWormaldFixedRectangleUpperFactorialEnvelope
              (n := n) (d := d) (L := L) (D := D) (T := T) ell delta t) =
        (∑ ell ∈ Finset.range (L + 1), loopTerm ell) *
          (∑ delta ∈ Finset.range (D + 1), doubleTerm delta) *
          (∑ t ∈ Finset.range (T + 1), tripleTerm t) := hfactor
    _ ≤ loopExp * doubleExp * tripleExp := hcombined
    _ = _ := by
      simp [loopExp, doubleExp, tripleExp, qLoop, qDouble, qTriple,
        tripleBase, smax, rmin]

set_option maxHeartbeats 3600000 in
/-- Upper bound on the rectangle sum, in the exponential form of the proof of Lemma 5.1 of
McKay--Wormald: under the switching residual conditions on the rectangle, the sum over `ℓ ≤ L`,
`δ ≤ D`, `t ≤ T` of `|C_{ℓ,δ,t}| / |C_{0,0,0}|` is at most the product of three exponentials of
`mckayWormald_fixedRectangle_upperFactorial_sum_le_exp_product`. It chains the box upper bound,
the factorial envelope and the exponential series bound. -/
theorem mckayWormald_fixedRectangle_class_ratio_sum_le_exp_product
    {n d L D T : ℕ}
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
    (∑ t ∈ Finset.range (T + 1),
      ∑ delta ∈ Finset.range (D + 1),
        ∑ ell ∈ Finset.range (L + 1),
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) ≤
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
                mckayWormaldTSwitchingCollisionCoefficient d : ℕ) : ℝ)))))) := by
  have hsum_box :
      (∑ t ∈ Finset.range (T + 1),
        ∑ delta ∈ Finset.range (D + 1),
          ∑ ell ∈ Finset.range (L + 1),
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) ≤
        ∑ t ∈ Finset.range (T + 1),
          ∑ delta ∈ Finset.range (D + 1),
            ∑ ell ∈ Finset.range (L + 1),
              mckayWormaldFixedRectangleUpperEnvelope hL hD hT ell delta t := by
    apply Finset.sum_le_sum
    intro t htmem
    have ht_le : t ≤ T := by
      have ht_lt : t < T + 1 := Finset.mem_range.mp htmem
      omega
    apply Finset.sum_le_sum
    intro delta hdmem
    have hdelta_le : delta ≤ D := by
      have hdelta_lt : delta < D + 1 := Finset.mem_range.mp hdmem
      omega
    apply Finset.sum_le_sum
    intro ell hellmem
    have hell_le : ell ≤ L := by
      have hell_lt : ell < L + 1 := Finset.mem_range.mp hellmem
      omega
    exact mckayWormald_fixedRectangle_class_ratio_box_upper_bound_of_target
      (ell := ell) (delta := delta) (t := t) hd hL hD hT
      hell_le hdelta_le ht_le hrect
  have hsum_factorial :
      (∑ t ∈ Finset.range (T + 1),
        ∑ delta ∈ Finset.range (D + 1),
          ∑ ell ∈ Finset.range (L + 1),
            mckayWormaldFixedRectangleUpperEnvelope hL hD hT ell delta t) ≤
        ∑ t ∈ Finset.range (T + 1),
          ∑ delta ∈ Finset.range (D + 1),
            ∑ ell ∈ Finset.range (L + 1),
              mckayWormaldFixedRectangleUpperFactorialEnvelope
                (n := n) (d := d) (L := L) (D := D) (T := T) ell delta t := by
    apply Finset.sum_le_sum
    intro t htmem
    have ht_le : t ≤ T := by
      have ht_lt : t < T + 1 := Finset.mem_range.mp htmem
      omega
    apply Finset.sum_le_sum
    intro delta hdmem
    have hdelta_le : delta ≤ D := by
      have hdelta_lt : delta < D + 1 := Finset.mem_range.mp hdmem
      omega
    apply Finset.sum_le_sum
    intro ell hellmem
    have hell_le : ell ≤ L := by
      have hell_lt : ell < L + 1 := Finset.mem_range.mp hellmem
      omega
    exact mckayWormald_fixedRectangle_upperEnvelope_le_factorial
      hd hL hD hT hell_le hdelta_le ht_le hrect
  exact hsum_box.trans (hsum_factorial.trans
    (mckayWormald_fixedRectangle_upperFactorial_sum_le_exp_product
      hd hC))

set_option maxHeartbeats 4800000 in
/-- Lower bound on the sum of the lower envelopes over the rectangle by a product of three
factors, each a signed correction `1 - Σ q` times a truncated exponential series
(`Σ_{ℓ ≤ L} ((d - 1) / 2)^ℓ / ℓ!` and its double-link and triple-link analogues). Together with
`mckayWormald_fixedRectangle_class_ratio_sum_bounds` this bounds the rectangle sum of class ratios
from below. -/
theorem mckayWormald_fixedRectangle_lowerFactorial_sum_le_class_ratio_sum
    {n d L D T : ℕ}
    (hd : 3 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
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
        (∑ _j ∈ Finset.range L,
          4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
            ((n * d - 2 * L - 4 * D - 6 * T : ℕ) : ℝ)))
    (hcorrection_double :
      0 ≤ 1 -
        (∑ _j ∈ Finset.range D,
          2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
            4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
            (((d : ℝ) - 1) *
              ((n * d - 2 * L - 4 * D - 6 * T : ℕ) : ℝ))))
    (hcorrection_triple :
      0 ≤ 1 -
        (∑ _j ∈ Finset.range T,
          2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
            16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
            (((d : ℝ) - 1) * ((d : ℝ) - 2) *
              ((n * d - 2 * L - 4 * D - 6 * T : ℕ) : ℝ)))) :
    (let rmin : ℕ := n * d - 2 * L - 4 * D - 6 * T
     let qLoop : ℝ :=
       4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
         (rmin : ℝ)
     let qDouble : ℝ :=
       2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
         4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
         (((d : ℝ) - 1) * (rmin : ℝ))
     let qTriple : ℝ :=
       2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
         16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
         (((d : ℝ) - 1) * ((d : ℝ) - 2) * (rmin : ℝ))
     ((1 - (∑ _j ∈ Finset.range L, qLoop)) *
          (∑ ell ∈ Finset.range (L + 1),
            (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ)) *
        ((1 - (∑ _j ∈ Finset.range D, qDouble)) *
          (∑ delta ∈ Finset.range (D + 1),
            (((d : ℝ) - 1) ^ 2 / 4) ^ delta /
              (Nat.factorial delta : ℝ))) *
        ((1 - (∑ _j ∈ Finset.range T, qTriple)) *
          (∑ t ∈ Finset.range (T + 1),
            (((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
              (12 * ((n * d : ℕ) : ℝ))) ^ t /
                (Nat.factorial t : ℝ))) ≤
       ∑ t ∈ Finset.range (T + 1),
         ∑ delta ∈ Finset.range (D + 1),
           ∑ ell ∈ Finset.range (L + 1),
             mckayWormaldFixedRectangleLowerEnvelope hL hD hT ell delta t)) := by
  dsimp
  let rmin : ℕ := n * d - 2 * L - 4 * D - 6 * T
  let qLoop : ℝ :=
    4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
      (rmin : ℝ)
  let qDouble : ℝ :=
    2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
      4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
      (((d : ℝ) - 1) * (rmin : ℝ))
  let qTriple : ℝ :=
    2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
      16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
      (((d : ℝ) - 1) * ((d : ℝ) - 2) * (rmin : ℝ))
  let loopBase : ℝ := ((d : ℝ) - 1) / 2
  let doubleBase : ℝ := ((d : ℝ) - 1) ^ 2 / 4
  let tripleBase : ℝ :=
    ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
      (12 * ((n * d : ℕ) : ℝ))
  let loopTerm : ℕ → ℝ := fun ell =>
    loopBase ^ ell / (Nat.factorial ell : ℝ) *
      ∏ j ∈ Finset.range ell, (1 - qLoop)
  let doubleTerm : ℕ → ℝ := fun delta =>
    doubleBase ^ delta / (Nat.factorial delta : ℝ) *
      ∏ j ∈ Finset.range delta, (1 - qDouble)
  let tripleTerm : ℕ → ℝ := fun t =>
    tripleBase ^ t / (Nat.factorial t : ℝ) *
      ∏ j ∈ Finset.range t, (1 - qTriple)
  have hRmin' : 0 < rmin := by
    exact hRmin
  have hRmin_real : (0 : ℝ) < (rmin : ℝ) := by
    exact_mod_cast hRmin'
  have hnd_nat : 0 < n * d := by
    have hle : rmin ≤ n * d := by
      dsimp [rmin]
      omega
    omega
  have hnd_real : (0 : ℝ) < ((n * d : ℕ) : ℝ) := by
    exact_mod_cast hnd_nat
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have h : (1 : ℝ) < (d : ℝ) := by
      exact_mod_cast (show 1 < d by omega)
    linarith
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by
    have h : (2 : ℝ) < (d : ℝ) := by
      exact_mod_cast (show 2 < d by omega)
    linarith
  have hqLoop_nonneg : 0 ≤ qLoop := by
    dsimp [qLoop]
    exact div_nonneg (by positivity) (le_of_lt hRmin_real)
  have hqDouble_nonneg : 0 ≤ qDouble := by
    dsimp [qDouble]
    exact div_nonneg (by positivity)
      (le_of_lt (mul_pos hd1 hRmin_real))
  have hqTriple_nonneg : 0 ≤ qTriple := by
    dsimp [qTriple]
    exact div_nonneg (by positivity)
      (le_of_lt (mul_pos (mul_pos hd1 hd2) hRmin_real))
  have hqLoop_one : qLoop ≤ 1 := by
    have hnonneg : 0 ≤ 1 - qLoop := by
      simpa [qLoop, rmin] using huniform_loop
    linarith
  have hqDouble_one : qDouble ≤ 1 := by
    have hnonneg : 0 ≤ 1 - qDouble := by
      simpa [qDouble, rmin] using huniform_double
    linarith
  have hqTriple_one : qTriple ≤ 1 := by
    have hnonneg : 0 ≤ 1 - qTriple := by
      simpa [qTriple, rmin] using huniform_triple
    linarith
  have hcorrection_loop' :
      0 ≤ 1 - (∑ j ∈ Finset.range L, qLoop) := by
    simpa [qLoop, rmin] using hcorrection_loop
  have hcorrection_double' :
      0 ≤ 1 - (∑ j ∈ Finset.range D, qDouble) := by
    simpa [qDouble, rmin] using hcorrection_double
  have hcorrection_triple' :
      0 ≤ 1 - (∑ j ∈ Finset.range T, qTriple) := by
    simpa [qTriple, rmin] using hcorrection_triple
  have hdreal : (3 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast hd
  have hLoopBase : 0 ≤ loopBase := by
    dsimp [loopBase]
    linarith
  have hDoubleBase : 0 ≤ doubleBase := by
    dsimp [doubleBase]
    positivity
  have hTripleBase : 0 ≤ tripleBase := by
    dsimp [tripleBase]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (le_of_lt (mul_pos (by norm_num) hnd_real))
  have hloop_series :
      (1 - (∑ j ∈ Finset.range L, qLoop)) *
          (∑ ell ∈ Finset.range (L + 1),
            loopBase ^ ell / (Nat.factorial ell : ℝ)) ≤
        ∑ ell ∈ Finset.range (L + 1), loopTerm ell := by
    have hs :=
      mckayWormald_factorial_series_sum_ge_factor_mul_sum
        loopBase L (fun _ => 1 - qLoop) (fun _ => qLoop)
        hLoopBase (fun _ => hqLoop_nonneg) (fun _ => hqLoop_one)
        (fun _ => le_rfl)
    simpa [loopTerm] using hs
  have hdouble_series :
      (1 - (∑ j ∈ Finset.range D, qDouble)) *
          (∑ delta ∈ Finset.range (D + 1),
            doubleBase ^ delta / (Nat.factorial delta : ℝ)) ≤
        ∑ delta ∈ Finset.range (D + 1), doubleTerm delta := by
    have hs :=
      mckayWormald_factorial_series_sum_ge_factor_mul_sum
        doubleBase D (fun _ => 1 - qDouble) (fun _ => qDouble)
        hDoubleBase (fun _ => hqDouble_nonneg) (fun _ => hqDouble_one)
        (fun _ => le_rfl)
    simpa [doubleTerm] using hs
  have htriple_series :
      (1 - (∑ j ∈ Finset.range T, qTriple)) *
          (∑ t ∈ Finset.range (T + 1),
            tripleBase ^ t / (Nat.factorial t : ℝ)) ≤
        ∑ t ∈ Finset.range (T + 1), tripleTerm t := by
    have hs :=
      mckayWormald_factorial_series_sum_ge_factor_mul_sum
        tripleBase T (fun _ => 1 - qTriple) (fun _ => qTriple)
        hTripleBase (fun _ => hqTriple_nonneg) (fun _ => hqTriple_one)
        (fun _ => le_rfl)
    simpa [tripleTerm] using hs
  have hloop_series_nonneg :
      0 ≤ ∑ ell ∈ Finset.range (L + 1), loopTerm ell := by
    apply Finset.sum_nonneg
    intro ell hell
    dsimp [loopTerm]
    exact mul_nonneg
      (div_nonneg (pow_nonneg hLoopBase _) (by positivity))
      (Finset.prod_nonneg (fun _ _ => sub_nonneg.mpr hqLoop_one))
  have hdouble_series_nonneg :
      0 ≤ ∑ delta ∈ Finset.range (D + 1), doubleTerm delta := by
    apply Finset.sum_nonneg
    intro delta hdelta
    dsimp [doubleTerm]
    exact mul_nonneg
      (div_nonneg (pow_nonneg hDoubleBase _) (by positivity))
      (Finset.prod_nonneg (fun _ _ => sub_nonneg.mpr hqDouble_one))
  have htriple_series_nonneg :
      0 ≤ ∑ t ∈ Finset.range (T + 1), tripleTerm t := by
    apply Finset.sum_nonneg
    intro t ht
    dsimp [tripleTerm]
    exact mul_nonneg
      (div_nonneg (pow_nonneg hTripleBase _) (by positivity))
      (Finset.prod_nonneg (fun _ _ => sub_nonneg.mpr hqTriple_one))
  have hloop_factor :
      (∑ ell ∈ Finset.range (L + 1), loopTerm ell) =
        (∑ ell ∈ Finset.range (L + 1),
          loopBase ^ ell / (Nat.factorial ell : ℝ) *
            ∏ j ∈ Finset.range ell, (1 - qLoop)) := by
    rfl
  have hdouble_factor :
      (∑ delta ∈ Finset.range (D + 1), doubleTerm delta) =
        (∑ delta ∈ Finset.range (D + 1),
          doubleBase ^ delta / (Nat.factorial delta : ℝ) *
            ∏ j ∈ Finset.range delta, (1 - qDouble)) := by
    rfl
  have htriple_factor :
      (∑ t ∈ Finset.range (T + 1), tripleTerm t) =
        (∑ t ∈ Finset.range (T + 1),
          tripleBase ^ t / (Nat.factorial t : ℝ) *
            ∏ j ∈ Finset.range t, (1 - qTriple)) := by
    rfl
  have hfactor :
      (∑ t ∈ Finset.range (T + 1),
        ∑ delta ∈ Finset.range (D + 1),
          ∑ ell ∈ Finset.range (L + 1),
            mckayWormaldFixedRectangleLowerFactorialEnvelope
              (n := n) (d := d) (L := L) (D := D) (T := T) ell delta t) =
        (∑ ell ∈ Finset.range (L + 1), loopTerm ell) *
          (∑ delta ∈ Finset.range (D + 1), doubleTerm delta) *
          (∑ t ∈ Finset.range (T + 1), tripleTerm t) := by
    calc
      (∑ t ∈ Finset.range (T + 1),
          ∑ delta ∈ Finset.range (D + 1),
            ∑ ell ∈ Finset.range (L + 1),
              mckayWormaldFixedRectangleLowerFactorialEnvelope
                (n := n) (d := d) (L := L) (D := D) (T := T) ell delta t) =
          ∑ t ∈ Finset.range (T + 1),
            ∑ delta ∈ Finset.range (D + 1),
              ∑ ell ∈ Finset.range (L + 1),
                loopTerm ell * doubleTerm delta * tripleTerm t := by
        apply Finset.sum_congr rfl
        intro t ht
        apply Finset.sum_congr rfl
        intro delta hdelta
        apply Finset.sum_congr rfl
        intro ell hell
        simp [mckayWormaldFixedRectangleLowerFactorialEnvelope,
          loopTerm, doubleTerm, tripleTerm, loopBase, doubleBase,
          tripleBase, qLoop, qDouble, qTriple, rmin]
      _ = ∑ t ∈ Finset.range (T + 1),
          ∑ delta ∈ Finset.range (D + 1),
            ((∑ ell ∈ Finset.range (L + 1), loopTerm ell) *
              doubleTerm delta) * tripleTerm t := by
        apply Finset.sum_congr rfl
        intro t ht
        apply Finset.sum_congr rfl
        intro delta hdelta
        rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ = ∑ t ∈ Finset.range (T + 1),
          (((∑ ell ∈ Finset.range (L + 1), loopTerm ell) *
            (∑ delta ∈ Finset.range (D + 1), doubleTerm delta)) *
              tripleTerm t) := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = ((∑ ell ∈ Finset.range (L + 1), loopTerm ell) *
          (∑ delta ∈ Finset.range (D + 1), doubleTerm delta)) *
            (∑ t ∈ Finset.range (T + 1), tripleTerm t) := by
        rw [← Finset.mul_sum]
      _ = (∑ ell ∈ Finset.range (L + 1), loopTerm ell) *
          (∑ delta ∈ Finset.range (D + 1), doubleTerm delta) *
            (∑ t ∈ Finset.range (T + 1), tripleTerm t) := by
        ring
  have hcombined :
      ((1 - (∑ j ∈ Finset.range L, qLoop)) *
          (∑ ell ∈ Finset.range (L + 1),
            loopBase ^ ell / (Nat.factorial ell : ℝ))) *
          ((1 - (∑ j ∈ Finset.range D, qDouble)) *
            (∑ delta ∈ Finset.range (D + 1),
              doubleBase ^ delta / (Nat.factorial delta : ℝ))) *
          ((1 - (∑ j ∈ Finset.range T, qTriple)) *
            (∑ t ∈ Finset.range (T + 1),
              tripleBase ^ t / (Nat.factorial t : ℝ))) ≤
        (∑ ell ∈ Finset.range (L + 1), loopTerm ell) *
          (∑ delta ∈ Finset.range (D + 1), doubleTerm delta) *
            (∑ t ∈ Finset.range (T + 1), tripleTerm t) := by
    have hloop_target_nonneg :
        0 ≤ (1 - (∑ j ∈ Finset.range L, qLoop)) *
          (∑ ell ∈ Finset.range (L + 1),
            loopBase ^ ell / (Nat.factorial ell : ℝ)) := by
      exact mul_nonneg hcorrection_loop'
        (Finset.sum_nonneg (fun ell hell =>
          div_nonneg (pow_nonneg hLoopBase _) (by positivity)))
    have hdouble_target_nonneg :
        0 ≤ (1 - (∑ j ∈ Finset.range D, qDouble)) *
          (∑ delta ∈ Finset.range (D + 1),
            doubleBase ^ delta / (Nat.factorial delta : ℝ)) := by
      exact mul_nonneg hcorrection_double'
        (Finset.sum_nonneg (fun delta hdelta =>
          div_nonneg (pow_nonneg hDoubleBase _) (by positivity)))
    have htriple_target_nonneg :
        0 ≤ (1 - (∑ j ∈ Finset.range T, qTriple)) *
          (∑ t ∈ Finset.range (T + 1),
            tripleBase ^ t / (Nat.factorial t : ℝ)) := by
      exact mul_nonneg hcorrection_triple'
        (Finset.sum_nonneg (fun t ht =>
          div_nonneg (pow_nonneg hTripleBase _) (by positivity)))
    calc
      ((1 - (∑ j ∈ Finset.range L, qLoop)) *
            (∑ ell ∈ Finset.range (L + 1),
              loopBase ^ ell / (Nat.factorial ell : ℝ))) *
          ((1 - (∑ j ∈ Finset.range D, qDouble)) *
            (∑ delta ∈ Finset.range (D + 1),
              doubleBase ^ delta / (Nat.factorial delta : ℝ))) *
          ((1 - (∑ j ∈ Finset.range T, qTriple)) *
            (∑ t ∈ Finset.range (T + 1),
              tripleBase ^ t / (Nat.factorial t : ℝ))) ≤
          (∑ ell ∈ Finset.range (L + 1), loopTerm ell) *
            ((1 - (∑ j ∈ Finset.range D, qDouble)) *
              (∑ delta ∈ Finset.range (D + 1),
                doubleBase ^ delta / (Nat.factorial delta : ℝ))) *
            ((1 - (∑ j ∈ Finset.range T, qTriple)) *
              (∑ t ∈ Finset.range (T + 1),
                tripleBase ^ t / (Nat.factorial t : ℝ))) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hloop_series hdouble_target_nonneg)
          htriple_target_nonneg
      _ ≤ (∑ ell ∈ Finset.range (L + 1), loopTerm ell) *
            (∑ delta ∈ Finset.range (D + 1), doubleTerm delta) *
              ((1 - (∑ j ∈ Finset.range T, qTriple)) *
                (∑ t ∈ Finset.range (T + 1),
                  tripleBase ^ t / (Nat.factorial t : ℝ))) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdouble_series hloop_series_nonneg)
          htriple_target_nonneg
      _ ≤ (∑ ell ∈ Finset.range (L + 1), loopTerm ell) *
            (∑ delta ∈ Finset.range (D + 1), doubleTerm delta) *
              (∑ t ∈ Finset.range (T + 1), tripleTerm t) := by
        exact mul_le_mul_of_nonneg_left htriple_series
          (mul_nonneg hloop_series_nonneg hdouble_series_nonneg)
  have hsum_point :
      (∑ t ∈ Finset.range (T + 1),
        ∑ delta ∈ Finset.range (D + 1),
          ∑ ell ∈ Finset.range (L + 1),
            mckayWormaldFixedRectangleLowerFactorialEnvelope
              (n := n) (d := d) (L := L) (D := D) (T := T) ell delta t) ≤
        ∑ t ∈ Finset.range (T + 1),
          ∑ delta ∈ Finset.range (D + 1),
            ∑ ell ∈ Finset.range (L + 1),
              mckayWormaldFixedRectangleLowerEnvelope hL hD hT ell delta t := by
    apply Finset.sum_le_sum
    intro t htmem
    have ht_le : t ≤ T := by
      have ht_lt : t < T + 1 := Finset.mem_range.mp htmem
      omega
    apply Finset.sum_le_sum
    intro delta hdmem
    have hdelta_le : delta ≤ D := by
      have hdelta_lt : delta < D + 1 := Finset.mem_range.mp hdmem
      omega
    apply Finset.sum_le_sum
    intro ell hellmem
    have hell_le : ell ≤ L := by
      have hell_lt : ell < L + 1 := Finset.mem_range.mp hellmem
      omega
    exact mckayWormald_fixedRectangle_lowerEnvelope_ge_factorial
      hd hL hD hT hell_le hdelta_le ht_le hRmin huniform_loop
      huniform_double huniform_triple hrect
      (fun j hj => hlower_loop j (by omega))
      (fun j hj => hlower_double ell (by omega) j (by omega))
      (fun j hj => hlower_triple ell (by omega) delta (by omega) j (by omega))
  calc
    ((1 - (∑ j ∈ Finset.range L, qLoop)) *
          (∑ ell ∈ Finset.range (L + 1),
            loopBase ^ ell / (Nat.factorial ell : ℝ))) *
        ((1 - (∑ j ∈ Finset.range D, qDouble)) *
          (∑ delta ∈ Finset.range (D + 1),
            doubleBase ^ delta / (Nat.factorial delta : ℝ))) *
        ((1 - (∑ j ∈ Finset.range T, qTriple)) *
          (∑ t ∈ Finset.range (T + 1),
            tripleBase ^ t / (Nat.factorial t : ℝ))) ≤
        (∑ ell ∈ Finset.range (L + 1), loopTerm ell) *
          (∑ delta ∈ Finset.range (D + 1), doubleTerm delta) *
            (∑ t ∈ Finset.range (T + 1), tripleTerm t) := hcombined
    _ = ∑ t ∈ Finset.range (T + 1),
          ∑ delta ∈ Finset.range (D + 1),
            ∑ ell ∈ Finset.range (L + 1),
              mckayWormaldFixedRectangleLowerFactorialEnvelope
                (n := n) (d := d) (L := L) (D := D) (T := T) ell delta t := hfactor.symm
    _ ≤ ∑ t ∈ Finset.range (T + 1),
          ∑ delta ∈ Finset.range (D + 1),
            ∑ ell ∈ Finset.range (L + 1),
              mckayWormaldFixedRectangleLowerEnvelope hL hD hT ell delta t := hsum_point

/-- The lower bound on the rectangle sum used for the cutoffs `L, D, T`: the product of three
factors, each a signed correction `1 - Σ q` times `exp(x) - 2 x^(K + 1) / (K + 1)!`, where
`x` is `(d - 1) / 2`, `(d - 1)² / 4` or `(d - 1)² (d - 2)² / (12 n d)` and `K` is the cutoff
`L`, `D` or `T`. -/
def mckayWormaldFixedRectangleLowerExpTail
    (n d L D T : ℕ) : ℝ :=
  let rmin : ℕ := n * d - 2 * L - 4 * D - 6 * T
  let qLoop : ℝ :=
    4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
      (rmin : ℝ)
  let qDouble : ℝ :=
    2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
      4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
      (((d : ℝ) - 1) * (rmin : ℝ))
  let qTriple : ℝ :=
    2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
      16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
      (((d : ℝ) - 1) * ((d : ℝ) - 2) * (rmin : ℝ))
  let loopBase : ℝ := ((d : ℝ) - 1) / 2
  let doubleBase : ℝ := ((d : ℝ) - 1) ^ 2 / 4
  let tripleBase : ℝ :=
    ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
      (12 * ((n * d : ℕ) : ℝ))
  ((1 - (∑ _j ∈ Finset.range L, qLoop)) *
      (Real.exp loopBase -
        2 * loopBase ^ (L + 1) / (Nat.factorial (L + 1) : ℝ))) *
    ((1 - (∑ _j ∈ Finset.range D, qDouble)) *
      (Real.exp doubleBase -
        2 * doubleBase ^ (D + 1) / (Nat.factorial (D + 1) : ℝ))) *
    ((1 - (∑ _j ∈ Finset.range T, qTriple)) *
      (Real.exp tripleBase -
        2 * tripleBase ^ (T + 1) / (Nat.factorial (T + 1) : ℝ)))

set_option maxHeartbeats 2400000 in
/-- Lower bound on the rectangle sum: if every class of the rectangle is nonempty, the switching
residual and correction conditions hold, and the scale conditions `x / (K + 2) ≤ 1/2` hold for
the three series, then the sum over `ℓ ≤ L`, `δ ≤ D`, `t ≤ T` of `|C_{ℓ,δ,t}| / |C_{0,0,0}|` is
at least `mckayWormaldFixedRectangleLowerExpTail n d L D T`. Each truncated exponential series is
bounded below by the exponential minus twice its first omitted term. -/
theorem mckayWormald_fixedRectangle_class_ratio_sum_ge_exp_sub_three_tails
    {n d L D T : ℕ}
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
        (∑ _j ∈ Finset.range L,
          4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
            ((n * d - 2 * L - 4 * D - 6 * T : ℕ) : ℝ)))
    (hcorrection_double :
      0 ≤ 1 -
        (∑ _j ∈ Finset.range D,
          2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
            4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
            (((d : ℝ) - 1) *
              ((n * d - 2 * L - 4 * D - 6 * T : ℕ) : ℝ))))
    (hcorrection_triple :
      0 ≤ 1 -
        (∑ _j ∈ Finset.range T,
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
    mckayWormaldFixedRectangleLowerExpTail n d L D T ≤
      ∑ t ∈ Finset.range (T + 1),
        ∑ delta ∈ Finset.range (D + 1),
          ∑ ell ∈ Finset.range (L + 1),
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ) := by
  let rmin : ℕ := n * d - 2 * L - 4 * D - 6 * T
  let qLoop : ℝ :=
    4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
      (rmin : ℝ)
  let qDouble : ℝ :=
    2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
      4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
      (((d : ℝ) - 1) * (rmin : ℝ))
  let qTriple : ℝ :=
    2 * (((6 * (2 * L + 4 * D + 6 * T) * d ^ 2 +
      16 * d ^ 3 + 4 * d ^ 4 : ℕ) : ℝ)) /
      (((d : ℝ) - 1) * ((d : ℝ) - 2) * (rmin : ℝ))
  let loopBase : ℝ := ((d : ℝ) - 1) / 2
  let doubleBase : ℝ := ((d : ℝ) - 1) ^ 2 / 4
  let tripleBase : ℝ :=
    ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) ^ 2 /
      (12 * ((n * d : ℕ) : ℝ))
  have hlower :=
    mckayWormald_fixedRectangle_lowerFactorial_sum_le_class_ratio_sum
      (n := n) (d := d) (L := L) (D := D) (T := T)
      hd hL hD hT hRmin huniform_loop huniform_double huniform_triple hrect
      hlower_loop hlower_double hlower_triple hcorrection_loop
      hcorrection_double hcorrection_triple
  have hloop_base : 0 ≤ loopBase := by
    dsimp [loopBase]
    have hdreal : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hdouble_base : 0 ≤ doubleBase := by
    dsimp [doubleBase]
    positivity
  have htriple_base : 0 ≤ tripleBase := by
    dsimp [tripleBase]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (le_of_lt (mul_pos (by norm_num) (by
        have hnd : 0 < n * d := by
          have hle : rmin ≤ n * d := by
            dsimp [rmin]
            omega
          omega
        exact_mod_cast hnd)))
  have hloop_partial :
      Real.exp loopBase -
          2 * loopBase ^ (L + 1) / (Nat.factorial (L + 1) : ℝ) ≤
        ∑ ell ∈ Finset.range (L + 1),
          loopBase ^ ell / (Nat.factorial ell : ℝ) := by
    exact mckayWormald_factorial_partial_sum_ge_exp_sub_tail
      loopBase L hloop_base hscale_loop
  have hdouble_partial :
      Real.exp doubleBase -
          2 * doubleBase ^ (D + 1) / (Nat.factorial (D + 1) : ℝ) ≤
        ∑ delta ∈ Finset.range (D + 1),
          doubleBase ^ delta / (Nat.factorial delta : ℝ) := by
    exact mckayWormald_factorial_partial_sum_ge_exp_sub_tail
      doubleBase D hdouble_base hscale_double
  have htriple_partial :
      Real.exp tripleBase -
          2 * tripleBase ^ (T + 1) / (Nat.factorial (T + 1) : ℝ) ≤
        ∑ t ∈ Finset.range (T + 1),
          tripleBase ^ t / (Nat.factorial t : ℝ) := by
    exact mckayWormald_factorial_partial_sum_ge_exp_sub_tail
      tripleBase T htriple_base hscale_triple
  have hloop_corr : 0 ≤ 1 - ∑ j ∈ Finset.range L, qLoop := by
    simpa [qLoop, rmin] using hcorrection_loop
  have hdouble_corr : 0 ≤ 1 - ∑ j ∈ Finset.range D, qDouble := by
    simpa [qDouble, rmin] using hcorrection_double
  have htriple_corr : 0 ≤ 1 - ∑ j ∈ Finset.range T, qTriple := by
    simpa [qTriple, rmin] using hcorrection_triple
  have hloop_series_nonneg :
      0 ≤ ∑ ell ∈ Finset.range (L + 1),
        loopBase ^ ell / (Nat.factorial ell : ℝ) := by
    apply Finset.sum_nonneg
    intro ell hell
    positivity
  have hdouble_series_nonneg :
      0 ≤ ∑ delta ∈ Finset.range (D + 1),
        doubleBase ^ delta / (Nat.factorial delta : ℝ) := by
    apply Finset.sum_nonneg
    intro delta hdelta
    positivity
  have htriple_series_nonneg :
      0 ≤ ∑ t ∈ Finset.range (T + 1),
        tripleBase ^ t / (Nat.factorial t : ℝ) := by
    apply Finset.sum_nonneg
    intro t ht
    positivity
  have htail_nonneg : ∀ (a : ℝ) (m : ℕ), 0 ≤ a →
      a / ((m + 2 : ℕ) : ℝ) ≤ 1 / 2 →
      0 ≤ Real.exp a -
        2 * a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
    intro a m ha hscale
    have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have ha_half : a ≤ ((m + 2 : ℕ) : ℝ) / 2 := by
      have h := (div_le_iff₀ hm2).mp hscale
      nlinarith
    have ha_le : a ≤ ((m + 1 : ℕ) : ℝ) := by
      have hm : (0 : ℝ) ≤ (m : ℝ) := by positivity
      norm_num at ha_half ⊢
      nlinarith
    let term : ℕ → ℝ := fun k => a ^ k / (Nat.factorial k : ℝ)
    have hterm_mono : term (m + 1) ≤ term m := by
      dsimp [term]
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have hfact : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
      have hnext : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      apply (div_le_div_iff₀ (mul_pos hnext hfact) hfact).2
      have hpow : 0 ≤ a ^ m := pow_nonneg ha _
      have hmul := mul_le_mul_of_nonneg_left ha_le hpow
      calc
        a ^ m * a * (Nat.factorial m : ℝ) =
            (a ^ m * a) * (Nat.factorial m : ℝ) := by ring
        _ ≤ (a ^ m * ((m + 1 : ℕ) : ℝ)) * (Nat.factorial m : ℝ) :=
          mul_le_mul_of_nonneg_right hmul (le_of_lt hfact)
        _ = a ^ m * (((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ)) := by ring
    have hsum_m : term m ≤ ∑ k ∈ Finset.range (m + 1), term k := by
      rw [Finset.sum_range_succ]
      have hnonneg : 0 ≤ ∑ x ∈ Finset.range m, term x := by
        apply Finset.sum_nonneg
        intro x hx
        dsimp [term]
        positivity
      linarith
    have hsum_two :
        2 * term (m + 1) ≤ ∑ k ∈ Finset.range (m + 2), term k := by
      rw [Finset.sum_range_succ]
      have hnonneg : 0 ≤ ∑ x ∈ Finset.range (m + 1), term x := by
        apply Finset.sum_nonneg
        intro x hx
        dsimp [term]
        positivity
      nlinarith [hsum_m, hterm_mono]
    have hexp :
        (∑ k ∈ Finset.range (m + 2), a ^ k / (Nat.factorial k : ℝ)) ≤
          Real.exp a :=
      Real.sum_le_exp_of_nonneg ha (m + 2)
    have htail_le_exp :
        2 * a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) ≤ Real.exp a := by
      calc
        2 * a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) =
            2 * (a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by ring
        _ ≤ ∑ k ∈ Finset.range (m + 2), term k := by
          simpa [term] using hsum_two
        _ ≤ Real.exp a := hexp
    linarith
  have hloop_exp_nonneg :
      0 ≤ Real.exp loopBase -
        2 * loopBase ^ (L + 1) / (Nat.factorial (L + 1) : ℝ) :=
    htail_nonneg loopBase L hloop_base hscale_loop
  have hdouble_exp_nonneg :
      0 ≤ Real.exp doubleBase -
        2 * doubleBase ^ (D + 1) / (Nat.factorial (D + 1) : ℝ) :=
    htail_nonneg doubleBase D hdouble_base hscale_double
  have htriple_exp_nonneg :
      0 ≤ Real.exp tripleBase -
        2 * tripleBase ^ (T + 1) / (Nat.factorial (T + 1) : ℝ) :=
    htail_nonneg tripleBase T htriple_base hscale_triple
  have hloop_bound :
      (1 - ∑ j ∈ Finset.range L, qLoop) *
          (Real.exp loopBase -
            2 * loopBase ^ (L + 1) / (Nat.factorial (L + 1) : ℝ)) ≤
        (1 - ∑ j ∈ Finset.range L, qLoop) *
          (∑ ell ∈ Finset.range (L + 1),
            loopBase ^ ell / (Nat.factorial ell : ℝ)) := by
    exact mul_le_mul_of_nonneg_left hloop_partial hloop_corr
  have hdouble_bound :
      (1 - ∑ j ∈ Finset.range D, qDouble) *
          (Real.exp doubleBase -
            2 * doubleBase ^ (D + 1) / (Nat.factorial (D + 1) : ℝ)) ≤
        (1 - ∑ j ∈ Finset.range D, qDouble) *
          (∑ delta ∈ Finset.range (D + 1),
            doubleBase ^ delta / (Nat.factorial delta : ℝ)) := by
    exact mul_le_mul_of_nonneg_left hdouble_partial hdouble_corr
  have htriple_bound :
      (1 - ∑ j ∈ Finset.range T, qTriple) *
          (Real.exp tripleBase -
            2 * tripleBase ^ (T + 1) / (Nat.factorial (T + 1) : ℝ)) ≤
        (1 - ∑ j ∈ Finset.range T, qTriple) *
          (∑ t ∈ Finset.range (T + 1),
            tripleBase ^ t / (Nat.factorial t : ℝ)) := by
    exact mul_le_mul_of_nonneg_left htriple_partial htriple_corr
  have hloop_target_nonneg :
      0 ≤ (1 - ∑ j ∈ Finset.range L, qLoop) *
        (Real.exp loopBase -
          2 * loopBase ^ (L + 1) / (Nat.factorial (L + 1) : ℝ)) :=
    mul_nonneg hloop_corr hloop_exp_nonneg
  have hdouble_target_nonneg :
      0 ≤ (1 - ∑ j ∈ Finset.range D, qDouble) *
        (Real.exp doubleBase -
          2 * doubleBase ^ (D + 1) / (Nat.factorial (D + 1) : ℝ)) :=
    mul_nonneg hdouble_corr hdouble_exp_nonneg
  have htriple_target_nonneg :
      0 ≤ (1 - ∑ j ∈ Finset.range T, qTriple) *
        (Real.exp tripleBase -
          2 * tripleBase ^ (T + 1) / (Nat.factorial (T + 1) : ℝ)) :=
    mul_nonneg htriple_corr htriple_exp_nonneg
  have hloop_series_target_nonneg :
      0 ≤ (1 - ∑ j ∈ Finset.range L, qLoop) *
        (∑ ell ∈ Finset.range (L + 1),
          loopBase ^ ell / (Nat.factorial ell : ℝ)) :=
    mul_nonneg hloop_corr hloop_series_nonneg
  have hdouble_series_target_nonneg :
      0 ≤ (1 - ∑ j ∈ Finset.range D, qDouble) *
        (∑ delta ∈ Finset.range (D + 1),
          doubleBase ^ delta / (Nat.factorial delta : ℝ)) :=
    mul_nonneg hdouble_corr hdouble_series_nonneg
  have hcombined :
      ((1 - ∑ j ∈ Finset.range L, qLoop) *
          (Real.exp loopBase -
            2 * loopBase ^ (L + 1) / (Nat.factorial (L + 1) : ℝ))) *
        ((1 - ∑ j ∈ Finset.range D, qDouble) *
          (Real.exp doubleBase -
            2 * doubleBase ^ (D + 1) / (Nat.factorial (D + 1) : ℝ))) *
        ((1 - ∑ j ∈ Finset.range T, qTriple) *
          (Real.exp tripleBase -
            2 * tripleBase ^ (T + 1) / (Nat.factorial (T + 1) : ℝ))) ≤
      ((1 - ∑ j ∈ Finset.range L, qLoop) *
          (∑ ell ∈ Finset.range (L + 1),
            loopBase ^ ell / (Nat.factorial ell : ℝ))) *
        ((1 - ∑ j ∈ Finset.range D, qDouble) *
          (∑ delta ∈ Finset.range (D + 1),
            doubleBase ^ delta / (Nat.factorial delta : ℝ))) *
        ((1 - ∑ j ∈ Finset.range T, qTriple) *
          (∑ t ∈ Finset.range (T + 1),
            tripleBase ^ t / (Nat.factorial t : ℝ))) := by
    calc
      _ ≤
          ((1 - ∑ j ∈ Finset.range L, qLoop) *
              (∑ ell ∈ Finset.range (L + 1),
                loopBase ^ ell / (Nat.factorial ell : ℝ))) *
            ((1 - ∑ j ∈ Finset.range D, qDouble) *
              (Real.exp doubleBase -
                2 * doubleBase ^ (D + 1) / (Nat.factorial (D + 1) : ℝ))) *
            ((1 - ∑ j ∈ Finset.range T, qTriple) *
              (Real.exp tripleBase -
                2 * tripleBase ^ (T + 1) / (Nat.factorial (T + 1) : ℝ))) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hloop_bound hdouble_target_nonneg)
          htriple_target_nonneg
      _ ≤
          ((1 - ∑ j ∈ Finset.range L, qLoop) *
              (∑ ell ∈ Finset.range (L + 1),
                loopBase ^ ell / (Nat.factorial ell : ℝ))) *
            ((1 - ∑ j ∈ Finset.range D, qDouble) *
              (∑ delta ∈ Finset.range (D + 1),
                doubleBase ^ delta / (Nat.factorial delta : ℝ))) *
            ((1 - ∑ j ∈ Finset.range T, qTriple) *
              (Real.exp tripleBase -
                2 * tripleBase ^ (T + 1) / (Nat.factorial (T + 1) : ℝ))) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdouble_bound hloop_series_target_nonneg)
          htriple_target_nonneg
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left htriple_bound
          (mul_nonneg hloop_series_target_nonneg hdouble_series_target_nonneg)
  have hbounds :=
    mckayWormald_fixedRectangle_class_ratio_sum_bounds
      (n := n) (d := d) (L := L) (D := D) (T := T)
      hd hL hD hT hcard hrect hlower_loop hlower_double hlower_triple
  have hfinite :
      ((1 - ∑ j ∈ Finset.range L, qLoop) *
          (∑ ell ∈ Finset.range (L + 1),
            loopBase ^ ell / (Nat.factorial ell : ℝ))) *
        ((1 - ∑ j ∈ Finset.range D, qDouble) *
          (∑ delta ∈ Finset.range (D + 1),
            doubleBase ^ delta / (Nat.factorial delta : ℝ))) *
        ((1 - ∑ j ∈ Finset.range T, qTriple) *
          (∑ t ∈ Finset.range (T + 1),
            tripleBase ^ t / (Nat.factorial t : ℝ))) ≤
      ∑ t ∈ Finset.range (T + 1),
        ∑ delta ∈ Finset.range (D + 1),
          ∑ ell ∈ Finset.range (L + 1),
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ) := by
    have hfactorial_to_class := hlower.trans hbounds.1
    simpa [qLoop, qDouble, qTriple, loopBase, doubleBase, tripleBase, rmin]
      using hfactorial_to_class
  calc
    mckayWormaldFixedRectangleLowerExpTail n d L D T =
        ((1 - ∑ j ∈ Finset.range L, qLoop) *
            (Real.exp loopBase -
              2 * loopBase ^ (L + 1) / (Nat.factorial (L + 1) : ℝ))) *
          ((1 - ∑ j ∈ Finset.range D, qDouble) *
            (Real.exp doubleBase -
              2 * doubleBase ^ (D + 1) / (Nat.factorial (D + 1) : ℝ))) *
          ((1 - ∑ j ∈ Finset.range T, qTriple) *
            (Real.exp tripleBase -
              2 * tripleBase ^ (T + 1) / (Nat.factorial (T + 1) : ℝ))) := by
      rfl
    _ ≤ _ := hcombined.trans hfinite
