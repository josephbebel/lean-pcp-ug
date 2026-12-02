import Games.FeigeKilian.McKayWormald.TripleLinks.Factorial
import Games.FeigeKilian.RandomRegular.ProfileProbability

/-!
# McKay--Wormald: factorial tail bounds for triple links

The probability that a uniform pairing contains `r` given triple links is at most
`(8 d³ / n)^r / r!`. This file shows `x^r / r! ≤ 2^(-r)` when `6x ≤ r` (and `≤ 4^(-r)` when
`12x ≤ r`), using `(r/3)^r ≤ r!`, and deduces
`n d · P(r triple links) ≤ n d · 2^(-r)` once `r ≥ 48 d³ / n`, the regime of the cutoff `N₃`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- For `r > 0`, `0 ≤ x` and `6x ≤ r`, `x^r / r! ≤ (1/2)^r`. -/
theorem factorial_div_pow_le_inv_two_pow {r : ℕ} {x : ℝ}
    (hr : 0 < r) (hx : 0 ≤ x) (hscale : 6 * x ≤ r) :
    x ^ r / (r.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ r := by
  have hfactorial : ((r : ℝ) / 3) ^ r ≤ (r.factorial : ℝ) :=
    factorial_lower_pow_three hr
  have hbase : x ≤ ((r : ℝ) / 3) / 2 := by
    linarith
  have hpow : x ^ r ≤ (((r : ℝ) / 3) / 2) ^ r := by
    exact pow_le_pow_left₀ hx hbase r
  have hnum : x ^ r ≤ (r.factorial : ℝ) * (1 / 2 : ℝ) ^ r := by
    calc
      x ^ r ≤ (((r : ℝ) / 3) / 2) ^ r := hpow
      _ = ((r : ℝ) / 3) ^ r * (1 / 2 : ℝ) ^ r := by
        rw [show ((r : ℝ) / 3) / 2 = ((r : ℝ) / 3) * (1 / 2) by ring,
          mul_pow]
      _ ≤ (r.factorial : ℝ) * (1 / 2 : ℝ) ^ r := by
        exact mul_le_mul_of_nonneg_right hfactorial (by positivity)
  apply (div_le_iff₀ (show (0 : ℝ) < (r.factorial : ℝ) by positivity)).2
  simpa [mul_comm] using hnum

/-- For `r > 0`, `0 ≤ x` and `12x ≤ r`, `x^r / r! ≤ (1/4)^r`. -/
theorem factorial_div_pow_le_inv_four_pow {r : ℕ} {x : ℝ}
    (hr : 0 < r) (hx : 0 ≤ x) (hscale : 12 * x ≤ r) :
    x ^ r / (r.factorial : ℝ) ≤ (1 / 4 : ℝ) ^ r := by
  have hfactorial : ((r : ℝ) / 3) ^ r ≤ (r.factorial : ℝ) :=
    factorial_lower_pow_three hr
  have hbase : x ≤ ((r : ℝ) / 3) / 4 := by
    linarith
  have hpow : x ^ r ≤ (((r : ℝ) / 3) / 4) ^ r := by
    exact pow_le_pow_left₀ hx hbase r
  have hnum : x ^ r ≤ (r.factorial : ℝ) * (1 / 4 : ℝ) ^ r := by
    calc
      x ^ r ≤ (((r : ℝ) / 3) / 4) ^ r := hpow
      _ = ((r : ℝ) / 3) ^ r * (1 / 4 : ℝ) ^ r := by
        rw [show ((r : ℝ) / 3) / 4 = ((r : ℝ) / 3) * (1 / 4) by ring,
          mul_pow]
      _ ≤ (r.factorial : ℝ) * (1 / 4 : ℝ) ^ r := by
        exact mul_le_mul_of_nonneg_right hfactorial (by positivity)
  apply (div_le_iff₀ (show (0 : ℝ) < (r.factorial : ℝ) by positivity)).2
  simpa [mul_comm] using hnum

/-- If `2 ∣ n d`, `n > 0`, `16 ≤ n d`, `12 r ≤ n d`, `r > 0` and `6 · 8 d³ / n ≤ r`, then
`n d · tripleLinkFamilyPairingProbability n d r ≤ n d · (1/2)^r`. -/
theorem tripleLinkFamilyPairingProbability_mul_carrier_le_inv_two_pow
    {n d r : ℕ} (hparity : 2 ∣ n * d) (hn : 0 < n)
    (hlarge : 16 ≤ n * d) (hcount : 12 * r ≤ n * d) (hr : 0 < r)
    (hscale : 6 * (8 * ((d : ℝ) ^ 3 / (n : ℝ))) ≤ r) :
    ((n * d : ℕ) : ℝ) * tripleLinkFamilyPairingProbability n d r ≤
      ((n * d : ℕ) : ℝ) * (1 / 2 : ℝ) ^ r := by
  have hprob := tripleLinkFamilyPairingProbability_le_factorial_regular_scale
    hparity hn hlarge hcount
  have htail := factorial_div_pow_le_inv_two_pow
    (r := r) (x := 8 * ((d : ℝ) ^ 3 / (n : ℝ)))
    hr (by positivity) hscale
  have hmul := mul_le_mul_of_nonneg_left hprob
    (show (0 : ℝ) ≤ ((n * d : ℕ) : ℝ) by positivity)
  calc
    ((n * d : ℕ) : ℝ) * tripleLinkFamilyPairingProbability n d r ≤
        ((n * d : ℕ) : ℝ) *
          ((8 * ((d : ℝ) ^ 3 / (n : ℝ))) ^ r / (r.factorial : ℝ)) := hmul
    _ ≤ ((n * d : ℕ) : ℝ) * (1 / 2 : ℝ) ^ r := by
      exact mul_le_mul_of_nonneg_left htail (by positivity)

end
end
end Games.FeigeKilian
