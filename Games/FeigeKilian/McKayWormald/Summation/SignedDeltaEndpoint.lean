import Games.FeigeKilian.McKayWormald.DoubleLinks.SwitchingAverage

/-!
# McKay--Wormald: affine signed reverse endpoint

The reverse-switching average in Lemma 4.4 of McKay--Wormald contains two occurrences of
`delta - 1`.  This file writes the signed reverse endpoint
`mckayWormaldDSwitching_cleanReverseEndpointSigned` with an explicitly affine dependence on the
double-link count `delta`.  The denominator stays in its residual form: replacing it by a uniform
absolute correction would lose the signed `delta` cancellation needed when the class masses are
summed.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- For `2 ≤ d` and `0 < delta`, the numerator of the signed reverse endpoint is
`(nd(d-1))² - nd(d-1) (3d³ + 9d² - 25d + 32 + (24d - 32) delta)`, affine in `delta`. -/
theorem mckayWormaldDSwitching_cleanReverseEndpointSigned_eq_affine_delta
    {n d delta : ℕ} (hd : 2 ≤ d) (hdelta : 0 < delta) :
    mckayWormaldDSwitching_cleanReverseEndpointSigned n d delta =
      (((n * d * (d - 1) : ℕ) : ℝ) ^ 2 -
        ((n * d * (d - 1) : ℕ) : ℝ) *
          ((3 : ℝ) * (d : ℝ) ^ 3 + 9 * (d : ℝ) ^ 2 -
            25 * (d : ℝ) + 32 +
            (24 * (d : ℝ) - 32) * (delta : ℝ))) /
        (4 * (delta : ℝ) *
          (((n * d : ℕ) : ℝ) - 4 * (delta : ℝ)) ^ 2) := by
  simp [mckayWormaldDSwitching_cleanReverseEndpointSigned]
  congr 1
  rw [Nat.cast_sub (show 1 ≤ delta by omega),
    Nat.cast_sub (show 1 ≤ d by omega),
    Nat.cast_sub (show 2 ≤ d by omega)]
  push_cast
  ring

/-- The signed reverse endpoint divided by the factorial main-term factor `(d - 1)² / (4 delta)`,
written as an explicit rational function of `delta` with denominator `(nd - 4 delta)²`. -/
theorem mckayWormaldDSwitching_cleanReverseEndpointSigned_normalized_affine_delta
    {n d delta : ℕ} (hd : 2 ≤ d) (hdelta : 0 < delta)
    (hres : 4 * delta < n * d) :
    mckayWormaldDSwitching_cleanReverseEndpointSigned n d delta *
        (4 * (delta : ℝ)) / ((d : ℝ) - 1)^2 =
      (((n * d : ℕ) : ℝ)^2
        - (((n * d : ℕ) : ℝ) / ((d : ℝ) - 1)) *
          (3 * (d : ℝ)^3 + 9 * (d : ℝ)^2 - 25 * (d : ℝ) + 32
            + (24 * (d : ℝ) - 32) * (delta : ℝ))) /
        (((n * d : ℕ) : ℝ) - 4 * (delta : ℝ))^2 := by
  rw [mckayWormaldDSwitching_cleanReverseEndpointSigned_eq_affine_delta hd hdelta]
  have hd1n : 1 < d := by omega
  have hd1c : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd1n
  have hdsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hdeltaC : (0 : ℝ) < (delta : ℝ) := by exact_mod_cast hdelta
  have hresCast : (4 : ℝ) * (delta : ℝ) < ((n * d : ℕ) : ℝ) := by
    exact_mod_cast hres
  have hR : (0 : ℝ) < ((n * d : ℕ) : ℝ) - 4 * (delta : ℝ) :=
    sub_pos.mpr hresCast
  have hdR : (0 : ℝ) < (d : ℝ) - 1 := sub_pos.mpr hd1c
  simp only [Nat.cast_mul, hdsub]
  field_simp [ne_of_gt hdR, ne_of_gt hdeltaC, ne_of_gt hR]

set_option maxHeartbeats 2400000 in
/-- Without loops or triple links, the signed reverse endpoint is a lower bound for the
consecutive class ratio `|C_i| / |C_{i'}|` (with `i'` the class with one double link fewer), and
it is nonnegative.  The first part is the reverse-incidence half of Lemma 4.4; the second holds
because, under `hnum`, the endpoint equals the truncated-subtraction count
`mckayWormaldDSwitching_cleanReverseEndpoint`. -/
theorem mckayWormaldDSwitching_signedReverseEndpoint_lower_nonneg
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hdelta : 0 < i.2.1.1)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0)
    (hpred : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)))
    (hforward : 0 < 4 * i.2.1.1 *
      (n * d - 4 * i.2.1.1) ^ 2)
    (hres : 4 * i.2.1.1 < n * d)
    (hnum :
      (n * d * (d - 1) : ℕ) ^ 2 ≥
        n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          3 * (n * d * (d - 1)) * d ^ 3 +
          2 * (4 * (i.2.1.1 - 1)) * d * (n * d * (d - 1)) +
          16 * (i.2.1.1 - 1) * (d - 2) * (n * d * (d - 1))) :
    mckayWormaldDSwitching_cleanReverseEndpointSigned n d i.2.1.1 ≤
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ) ∧
      0 ≤ mckayWormaldDSwitching_cleanReverseEndpointSigned n d i.2.1.1 := by
  constructor
  · exact mckayWormaldDSwitching_cleanAdjacentClass_ratio_ge_sharpY4_signed
      i hdelta hloop htriple hpred hforward hres hnum
  · rw [← mckayWormaldDSwitching_cleanReverseEndpoint_eq_signed_of_zeroLoop
      i hloop hdelta hres hnum]
    dsimp [mckayWormaldDSwitching_cleanReverseEndpoint]
    positivity

end
end
end Games.FeigeKilian
