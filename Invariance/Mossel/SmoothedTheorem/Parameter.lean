import Invariance.Mossel.SmoothedTheorem.Final

/-!
# Parameter choice for the smoothed theorem

The scalar calculation used after Theorem 4.2 of Mossel, *Gaussian bounds for noise correlation
of functions*, in the proof of Theorem 6.3: choosing `τ` below an explicit power threshold makes
the error term `C τ^{cγ/K}` of Theorem 4.2 at most a prescribed `δ` (or `ε/2`).
-/

namespace Invariance.Mossel

noncomputable section

/--
For `c, C, γ, K, δ > 0` and `0 ≤ τ ≤ (δ/C)^(K/(cγ))`, the error term `C τ^(cγ/K)` is at most
`δ`.
-/
theorem smoothedPowerLaw_error_le
    {c C γ K δ τ : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hγ : 0 < γ) (hK : 0 < K)
    (hδ : 0 < δ) (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ (δ / C) ^ (K / (c * γ))) :
    C * τ ^ (c * γ / K) ≤ δ := by
  let a : ℝ := δ / C
  have ha0 : 0 < a := by
    dsimp [a]
    positivity
  have hp0 : 0 ≤ c * γ / K := by
    positivity
  have hpow :
      τ ^ (c * γ / K) ≤
        ((δ / C) ^ (K / (c * γ))) ^ (c * γ / K) :=
    Real.rpow_le_rpow hτ0 hτ hp0
  have hcγ_ne : c * γ ≠ 0 := mul_ne_zero (ne_of_gt hc) (ne_of_gt hγ)
  have hmul : K / (c * γ) * (c * γ / K) = 1 := by
    field_simp [hcγ_ne, ne_of_gt hK]
  have hthreshold :
      ((δ / C) ^ (K / (c * γ))) ^ (c * γ / K) = δ / C := by
    rw [← Real.rpow_mul (le_of_lt ha0)]
    rw [hmul]
    simp [a]
  have hpow' : τ ^ (c * γ / K) ≤ δ / C := by
    simpa [hthreshold] using hpow
  calc
    C * τ ^ (c * γ / K)
        ≤ C * (δ / C) :=
          mul_le_mul_of_nonneg_left hpow' (le_of_lt hC)
    _ = δ := by
          field_simp [ne_of_gt hC]

/--
For `c, C, γ, K, ε > 0` and `0 ≤ τ ≤ (ε/(2C))^(K/(cγ))`, the error term `C τ^(cγ/K)` is at most
`ε/2`.
-/
theorem smoothedPowerLaw_error_le_half
    {c C γ K ε τ : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hγ : 0 < γ) (hK : 0 < K)
    (hε : 0 < ε) (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ (ε / (2 * C)) ^ (K / (c * γ))) :
    C * τ ^ (c * γ / K) ≤ ε / 2 := by
  have hδ : 0 < ε / 2 := by positivity
  have hτ' : τ ≤ ((ε / 2) / C) ^ (K / (c * γ)) := by
    have hbase : (ε / 2) / C = ε / (2 * C) := by ring
    simpa [hbase] using hτ
  exact smoothedPowerLaw_error_le hc hC hγ hK hδ hτ0 hτ'

end

end Invariance.Mossel
