import UniqueGames.EldanMoshkovitz.Radial.Weighted

/-!
# Negative Gaussian radial moments for §6.3

In §6.3 of Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games*, the
`Γ₃` block is put in polar coordinates after the pointwise radial argument estimate. The radial
measure is `Measure.volumeIoiPow d`, with density `r^d` on `(0, ∞)`, so `r^(-q) e^(-r²/2)` is
integrable for `q ≤ d`. This file proves that integrability, evaluates the integral through the
Gamma function, and derives the recurrences
`∫ r^(-q) e^(-r²/2) · (d - 1)(d - 3)⋯(d - q + 1) = ∫ e^(-r²/2)` for `q = 2, 4, 6`.
-/

open MeasureTheory Set

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-- For `q ≤ d`, the function `r ↦ r^(-q) e^(-r²/2)` is integrable on `(0, ∞)` with respect to
`Measure.volumeIoiPow d` (density `r^d`). -/
theorem integrable_inv_rpow_gaussian_volumeIoiPow {d q : ℕ} (hqd : q ≤ d) :
    Integrable
      (fun r : Set.Ioi (0 : ℝ) =>
        r.1 ^ (-(q : ℝ)) * Real.exp (-(r.1 ^ 2 / 2)))
      (Measure.volumeIoiPow d) := by
  rw [Measure.volumeIoiPow]
  have hmeas : Measurable (fun r : Set.Ioi (0 : ℝ) =>
      ENNReal.ofReal (r.1 ^ d)) := by
    fun_prop
  have htop : ∀ᵐ r : Set.Ioi (0 : ℝ)
      ∂(Measure.comap (↑) (volume : Measure ℝ)),
      ENNReal.ofReal (r.1 ^ d) < (⊤ : ENNReal) := by
    filter_upwards [] with r
    exact ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul' hmeas htop]
  have hdiff : -1 < ((d - q : ℕ) : ℝ) := by
    have hnonneg : 0 ≤ ((d - q : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hbase : IntegrableOn
      (fun x : ℝ =>
        x ^ ((d - q : ℕ) : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ 2))
      (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num) hdiff
  have hbase' := (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).1 hbase
  apply hbase'.congr
  filter_upwards [] with r
  change r.1 ^ ((d - q : ℕ) : ℝ) * Real.exp (-(1 / 2 : ℝ) * r.1 ^ 2) =
    (ENNReal.ofReal (r.1 ^ d)).toReal •
      (r.1 ^ (-(q : ℝ)) * Real.exp (-(r.1 ^ 2 / 2)))
  rw [ENNReal.toReal_ofReal (pow_nonneg (le_of_lt r.2) _)]
  simp only [smul_eq_mul]
  rw [← Real.rpow_natCast r.1 d]
  calc
    r.1 ^ ((d - q : ℕ) : ℝ) * Real.exp (-(1 / 2 : ℝ) * r.1 ^ 2) =
        (r.1 ^ (d : ℝ) * r.1 ^ (-(q : ℝ))) *
          Real.exp (-(1 / 2 : ℝ) * r.1 ^ 2) := by
            rw [← Real.rpow_add r.2]
            have hcast : (d : ℝ) + -(q : ℝ) = ((d - q : ℕ) : ℝ) := by
              rw [Nat.cast_sub hqd]
              ring
            rw [hcast]
    _ = r.1 ^ (d : ℝ) *
          (r.1 ^ (-(q : ℝ)) * Real.exp (-(r.1 ^ 2 / 2))) := by ring_nf

/-- For `q ≤ d`, `∫ r^(-q) e^(-r²/2) d(volumeIoiPow d) = (1/2)^(-(d - q + 1)/2) · (1/2) ·
Γ((d - q + 1)/2)`. -/
theorem integral_inv_rpow_gaussian_volumeIoiPow {d q : ℕ} (hqd : q ≤ d) :
    ∫ r : Set.Ioi (0 : ℝ),
        r.1 ^ (-(q : ℝ)) * Real.exp (-(r.1 ^ 2 / 2))
      ∂Measure.volumeIoiPow d =
      (1 / 2 : ℝ) ^ (-(((d - q : ℕ) : ℝ) + 1) / 2) * (1 / 2 : ℝ) *
        Real.Gamma ((((d - q : ℕ) : ℝ) + 1) / 2) := by
  rw [integral_volumeIoiPow d
    (fun x : ℝ => x ^ (-(q : ℝ)) * Real.exp (-(x ^ 2 / 2)))]
  have hpow : ∀ x : ℝ, 0 < x →
      x ^ (d : ℝ) * (x ^ (-(q : ℝ)) * Real.exp (-(x ^ 2 / 2))) =
        x ^ ((d - q : ℕ) : ℝ) * Real.exp (-(x ^ 2 / 2)) := by
    intro x hx
    calc
      x ^ (d : ℝ) * (x ^ (-(q : ℝ)) * Real.exp (-(x ^ 2 / 2))) =
          (x ^ (d : ℝ) * x ^ (-(q : ℝ))) * Real.exp (-(x ^ 2 / 2)) := by ring
      _ = x ^ ((d - q : ℕ) : ℝ) * Real.exp (-(x ^ 2 / 2)) := by
        rw [← Real.rpow_add hx]
        have hcast : (d : ℝ) + -(q : ℝ) = ((d - q : ℕ) : ℝ) := by
          rw [Nat.cast_sub hqd]
          ring
        rw [hcast]
  calc
    _ = ∫ x in Set.Ioi (0 : ℝ),
        x ^ ((d - q : ℕ) : ℝ) * Real.exp (-(x ^ 2 / 2)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      simpa only [Real.rpow_natCast] using hpow x hx
    _ = _ := by
      convert (integral_rpow_mul_exp_neg_mul_rpow
        (p := (2 : ℝ)) (q := ((d - q : ℕ) : ℝ)) (b := (1 / 2 : ℝ))
        (by norm_num) (by
          have : 0 ≤ ((d - q : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith) (by norm_num)) using 1
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change x ^ ((d - q : ℕ) : ℝ) * Real.exp (-(x ^ 2 / 2)) =
        x ^ ((d - q : ℕ) : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)
      have harg : -(x ^ (2 : ℕ) / 2) =
          -(1 / 2 : ℝ) * x ^ (2 : ℝ) := by
        have hsq : x ^ (2 : ℝ) = x ^ (2 : ℕ) := Real.rpow_natCast x 2
        rw [hsq]
        ring
      rw [harg]

/-- For `d ≥ 2`, `∫ r^(-2) e^(-r²/2) · (d - 1) = ∫ e^(-r²/2)`, both integrals against
`Measure.volumeIoiPow d`. -/
theorem integral_inv_sq_gaussian_volumeIoiPow_mul_eq {d : ℕ} (hd : 2 ≤ d) :
    (∫ r : Set.Ioi (0 : ℝ),
        r.1 ^ (-(2 : ℝ)) * Real.exp (-(r.1 ^ 2 / 2))
      ∂Measure.volumeIoiPow d) * ((d : ℝ) - 1) =
      ∫ r : Set.Ioi (0 : ℝ), Real.exp (-(r.1 ^ 2 / 2))
        ∂Measure.volumeIoiPow d := by
  have h2 := integral_inv_rpow_gaussian_volumeIoiPow (d := d) (q := 2) (by omega)
  have h0 := integral_inv_rpow_gaussian_volumeIoiPow (d := d) (q := 0) (by omega)
  have h2' :
      ∫ r : Set.Ioi (0 : ℝ),
          r.1 ^ (-(2 : ℝ)) * Real.exp (-(r.1 ^ 2 / 2))
        ∂Measure.volumeIoiPow d =
        (1 / 2 : ℝ) ^ (-(((d - 2 : ℕ) : ℝ) + 1) / 2) * (1 / 2 : ℝ) *
          Real.Gamma ((((d - 2 : ℕ) : ℝ) + 1) / 2) := by
    convert h2 using 1
  have h0' :
      ∫ r : Set.Ioi (0 : ℝ), Real.exp (-(r.1 ^ 2 / 2))
        ∂Measure.volumeIoiPow d =
        (1 / 2 : ℝ) ^ (-(((d : ℝ) + 1) / 2)) * (1 / 2 : ℝ) *
          Real.Gamma (((d : ℝ) + 1) / 2) := by
    have h0'' := h0
    simp only [Nat.sub_zero, Nat.cast_zero, neg_zero] at h0''
    calc
      _ = (1 / 2 : ℝ) ^ ((-1 + -(d : ℝ)) / 2) * (1 / 2 : ℝ) *
          Real.Gamma (((d : ℝ) + 1) / 2) := by simpa using h0''
      _ = _ := by
        rw [show (-1 + -(d : ℝ)) / 2 = -(((d : ℝ) + 1) / 2) by ring]
  rw [h2', h0']
  let a : ℝ := (((d - 2 : ℕ) : ℝ) + 1) / 2
  have ha : 0 < a := by
    dsimp [a]
    have hcast : 0 ≤ ((d - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have harg : ((d : ℝ) + 1) / 2 = a + 1 := by
    dsimp [a]
    rw [Nat.cast_sub (by omega : 2 ≤ d)]
    ring
  have hda : (d : ℝ) - 1 = 2 * a := by
    dsimp [a]
    rw [Nat.cast_sub (by omega : 2 ≤ d)]
    ring
  have hq2 : -(((d - 2 : ℕ) : ℝ) + 1) / 2 = -a := by
    dsimp [a]
    ring
  have hpow :
      (1 / 2 : ℝ) ^ (-(a + 1)) * (1 / 2 : ℝ) =
        (1 / 2 : ℝ) ^ (-a) := by
    calc
      (1 / 2 : ℝ) ^ (-(a + 1)) * (1 / 2 : ℝ) =
          (1 / 2 : ℝ) ^ (-(a + 1)) * (1 / 2 : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
      _ = (1 / 2 : ℝ) ^ (-(a + 1) + 1) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
      _ = (1 / 2 : ℝ) ^ (-a) := by
        congr 1
        ring
  rw [hq2, show (((d - 2 : ℕ) : ℝ) + 1) / 2 = a by rfl, harg,
    Real.Gamma_add_one (ne_of_gt ha), hda, hpow]
  ring

/-- For `d ≥ 4`, `∫ r^(-4) e^(-r²/2) · (d - 1)(d - 3) = ∫ e^(-r²/2)`, both integrals against
`Measure.volumeIoiPow d`. -/
theorem integral_inv_fourth_gaussian_volumeIoiPow_mul_eq {d : ℕ} (hd : 4 ≤ d) :
    (∫ r : Set.Ioi (0 : ℝ),
        r.1 ^ (-(4 : ℝ)) * Real.exp (-(r.1 ^ 2 / 2))
      ∂Measure.volumeIoiPow d) * (((d : ℝ) - 1) * ((d : ℝ) - 3)) =
      ∫ r : Set.Ioi (0 : ℝ), Real.exp (-(r.1 ^ 2 / 2))
        ∂Measure.volumeIoiPow d := by
  have h4 := integral_inv_rpow_gaussian_volumeIoiPow (d := d) (q := 4) (by omega)
  have h0 := integral_inv_rpow_gaussian_volumeIoiPow (d := d) (q := 0) (by omega)
  have h4' :
      ∫ r : Set.Ioi (0 : ℝ),
          r.1 ^ (-(4 : ℝ)) * Real.exp (-(r.1 ^ 2 / 2))
        ∂Measure.volumeIoiPow d =
        (1 / 2 : ℝ) ^ (-(((d - 4 : ℕ) : ℝ) + 1) / 2) * (1 / 2 : ℝ) *
          Real.Gamma ((((d - 4 : ℕ) : ℝ) + 1) / 2) := by
    convert h4 using 1
  have h0' :
      ∫ r : Set.Ioi (0 : ℝ), Real.exp (-(r.1 ^ 2 / 2))
        ∂Measure.volumeIoiPow d =
        (1 / 2 : ℝ) ^ (-(((d : ℝ) + 1) / 2)) * (1 / 2 : ℝ) *
          Real.Gamma (((d : ℝ) + 1) / 2) := by
    have h0'' := h0
    simp only [Nat.sub_zero, Nat.cast_zero, neg_zero] at h0''
    calc
      _ = (1 / 2 : ℝ) ^ ((-1 + -(d : ℝ)) / 2) * (1 / 2 : ℝ) *
          Real.Gamma (((d : ℝ) + 1) / 2) := by simpa using h0''
      _ = _ := by
        rw [show (-1 + -(d : ℝ)) / 2 = -(((d : ℝ) + 1) / 2) by ring]
  rw [h4', h0']
  let a : ℝ := (((d - 4 : ℕ) : ℝ) + 1) / 2
  have ha : 0 < a := by
    dsimp [a]
    have hcast : 0 ≤ ((d - 4 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have harg : ((d : ℝ) + 1) / 2 = a + 2 := by
    dsimp [a]
    rw [Nat.cast_sub (by omega : 4 ≤ d)]
    ring
  have hdminus1 : (d : ℝ) - 1 = 2 * (a + 1) := by
    dsimp [a]
    rw [Nat.cast_sub (by omega : 4 ≤ d)]
    ring
  have hdminus3 : (d : ℝ) - 3 = 2 * a := by
    dsimp [a]
    rw [Nat.cast_sub (by omega : 4 ≤ d)]
    ring
  have hq4 : -(((d - 4 : ℕ) : ℝ) + 1) / 2 = -a := by
    dsimp [a]
    ring
  have hpow :
      (1 / 2 : ℝ) ^ (-(a + 2)) * (1 / 2 : ℝ) =
        (1 / 2 : ℝ) ^ (-a - 1) := by
    calc
      (1 / 2 : ℝ) ^ (-(a + 2)) * (1 / 2 : ℝ) =
          (1 / 2 : ℝ) ^ (-(a + 2)) * (1 / 2 : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
      _ = (1 / 2 : ℝ) ^ (-(a + 2) + 1) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
      _ = (1 / 2 : ℝ) ^ (-a - 1) := by
        congr 1
        ring
  have hgam : Real.Gamma (a + 2) = (a + 1) * (a * Real.Gamma a) := by
    rw [show a + 2 = (a + 1) + 1 by ring,
      Real.Gamma_add_one (by linarith : a + 1 ≠ 0),
      Real.Gamma_add_one (ne_of_gt ha)]
  have hpow2 :
      (1 / 2 : ℝ) ^ (-a) * 2 = (1 / 2 : ℝ) ^ (-a - 1) := by
    calc
      (1 / 2 : ℝ) ^ (-a) * 2 =
          (1 / 2 : ℝ) ^ (-a) * (1 / 2 : ℝ) ^ (-(1 : ℝ)) := by
            rw [Real.rpow_neg_one]
            norm_num
      _ = (1 / 2 : ℝ) ^ (-a + (-(1 : ℝ))) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
      _ = (1 / 2 : ℝ) ^ (-a - 1) := by
        congr 1
  rw [hq4, show (((d - 4 : ℕ) : ℝ) + 1) / 2 = a by rfl, harg, hgam,
    hdminus1, hdminus3, hpow]
  calc
    _ = ((1 / 2 : ℝ) ^ (-a) * 2) * ((a + 1) * (a * Real.Gamma a)) := by
      ring
    _ = (1 / 2 : ℝ) ^ (-a - 1) * ((a + 1) * (a * Real.Gamma a)) := by
      rw [hpow2]
    _ = _ := by rfl

/-- For `d ≥ 6`, `∫ r^(-6) e^(-r²/2) · (d - 1)(d - 3)(d - 5) = ∫ e^(-r²/2)`, both integrals
against `Measure.volumeIoiPow d`. This is the cubic inverse-radial factor produced by squaring
the §6.3 radial argument bound. -/
theorem integral_inv_sixth_gaussian_volumeIoiPow_mul_eq {d : ℕ} (hd : 6 ≤ d) :
    (∫ r : Set.Ioi (0 : ℝ),
        r.1 ^ (-(6 : ℝ)) * Real.exp (-(r.1 ^ 2 / 2))
      ∂Measure.volumeIoiPow d) * (((d : ℝ) - 1) * ((d : ℝ) - 3) * ((d : ℝ) - 5)) =
      ∫ r : Set.Ioi (0 : ℝ), Real.exp (-(r.1 ^ 2 / 2))
        ∂Measure.volumeIoiPow d := by
  have h6 := integral_inv_rpow_gaussian_volumeIoiPow (d := d) (q := 6) (by omega)
  have h0 := integral_inv_rpow_gaussian_volumeIoiPow (d := d) (q := 0) (by omega)
  have h6' :
      ∫ r : Set.Ioi (0 : ℝ),
          r.1 ^ (-(6 : ℝ)) * Real.exp (-(r.1 ^ 2 / 2))
        ∂Measure.volumeIoiPow d =
        (1 / 2 : ℝ) ^ (-(((d - 6 : ℕ) : ℝ) + 1) / 2) * (1 / 2 : ℝ) *
          Real.Gamma ((((d - 6 : ℕ) : ℝ) + 1) / 2) := by
    convert h6 using 1
  have h0' :
      ∫ r : Set.Ioi (0 : ℝ), Real.exp (-(r.1 ^ 2 / 2))
        ∂Measure.volumeIoiPow d =
        (1 / 2 : ℝ) ^ (-(((d : ℝ) + 1) / 2)) * (1 / 2 : ℝ) *
          Real.Gamma (((d : ℝ) + 1) / 2) := by
    have h0'' := h0
    simp only [Nat.sub_zero, Nat.cast_zero, neg_zero] at h0''
    calc
      _ = (1 / 2 : ℝ) ^ ((-1 + -(d : ℝ)) / 2) * (1 / 2 : ℝ) *
          Real.Gamma (((d : ℝ) + 1) / 2) := by simpa using h0''
      _ = _ := by
        rw [show (-1 + -(d : ℝ)) / 2 = -(((d : ℝ) + 1) / 2) by ring]
  rw [h6', h0']
  let a : ℝ := (((d - 6 : ℕ) : ℝ) + 1) / 2
  have ha : 0 < a := by
    dsimp [a]
    have hcast : 0 ≤ ((d - 6 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have harg : ((d : ℝ) + 1) / 2 = a + 3 := by
    dsimp [a]
    rw [Nat.cast_sub (by omega : 6 ≤ d)]
    ring
  have hdminus1 : (d : ℝ) - 1 = 2 * (a + 2) := by
    dsimp [a]
    rw [Nat.cast_sub (by omega : 6 ≤ d)]
    ring
  have hdminus3 : (d : ℝ) - 3 = 2 * (a + 1) := by
    dsimp [a]
    rw [Nat.cast_sub (by omega : 6 ≤ d)]
    ring
  have hdminus5 : (d : ℝ) - 5 = 2 * a := by
    dsimp [a]
    rw [Nat.cast_sub (by omega : 6 ≤ d)]
    ring
  have hq6 : -(((d - 6 : ℕ) : ℝ) + 1) / 2 = -a := by
    dsimp [a]
    ring
  have hpow :
      (1 / 2 : ℝ) ^ (-(a + 3)) * (1 / 2 : ℝ) =
        (1 / 2 : ℝ) ^ (-a - 2) := by
    calc
      (1 / 2 : ℝ) ^ (-(a + 3)) * (1 / 2 : ℝ) =
          (1 / 2 : ℝ) ^ (-(a + 3)) * (1 / 2 : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
      _ = (1 / 2 : ℝ) ^ (-(a + 3) + 1) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
      _ = (1 / 2 : ℝ) ^ (-a - 2) := by
        congr 1
        ring
  have hgam : Real.Gamma (a + 3) =
      (a + 2) * ((a + 1) * (a * Real.Gamma a)) := by
    rw [show a + 3 = (a + 2) + 1 by ring,
      Real.Gamma_add_one (by linarith : a + 2 ≠ 0),
      show a + 2 = (a + 1) + 1 by ring,
      Real.Gamma_add_one (by linarith : a + 1 ≠ 0),
      Real.Gamma_add_one (ne_of_gt ha)]
  have hpow2 :
      (1 / 2 : ℝ) ^ (-a) * 4 = (1 / 2 : ℝ) ^ (-a - 2) := by
    have hone : (1 / 2 : ℝ) ^ (-a) * 2 = (1 / 2 : ℝ) ^ (-a - 1) := by
      calc
        (1 / 2 : ℝ) ^ (-a) * 2 =
            (1 / 2 : ℝ) ^ (-a) * (1 / 2 : ℝ) ^ (-(1 : ℝ)) := by
              rw [Real.rpow_neg_one]
              norm_num
        _ = (1 / 2 : ℝ) ^ (-a + (-(1 : ℝ))) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
        _ = (1 / 2 : ℝ) ^ (-a - 1) := by
          congr 1
    have htwo : (1 / 2 : ℝ) ^ (-a - 1) * 2 = (1 / 2 : ℝ) ^ (-a - 2) := by
      calc
        (1 / 2 : ℝ) ^ (-a - 1) * 2 =
            (1 / 2 : ℝ) ^ (-a - 1) * (1 / 2 : ℝ) ^ (-(1 : ℝ)) := by
              rw [Real.rpow_neg_one]
              norm_num
        _ = (1 / 2 : ℝ) ^ ((-a - 1) + (-(1 : ℝ))) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
        _ = (1 / 2 : ℝ) ^ (-a - 2) := by
          congr 1
          ring
    calc
      (1 / 2 : ℝ) ^ (-a) * 4 =
          ((1 / 2 : ℝ) ^ (-a) * 2) * 2 := by ring
      _ = (1 / 2 : ℝ) ^ (-a - 1) * 2 := by rw [hone]
      _ = (1 / 2 : ℝ) ^ (-a - 2) := htwo
  rw [hq6, show (((d - 6 : ℕ) : ℝ) + 1) / 2 = a by rfl, harg, hgam,
    hdminus1, hdminus3, hdminus5, hpow]
  calc
    _ = ((1 / 2 : ℝ) ^ (-a) * 4) *
        ((a + 2) * ((a + 1) * (a * Real.Gamma a))) := by ring
    _ = (1 / 2 : ℝ) ^ (-a - 2) *
        ((a + 2) * ((a + 1) * (a * Real.Gamma a))) := by
      rw [hpow2]
    _ = _ := by rfl

end

end UniqueGames.EldanMoshkovitz
