import Games.FeigeKilian.McKayWormald.TripleLinks.N3

/-!
# The size of the McKay–Wormald `N₃` cutoff

McKay and Wormald ("Asymptotic enumeration by degree sequence of graphs with degrees
`o(n^(1/2))`") truncate the number of triple links in the regular configuration model at

```text
M  = n*d/2,
M₃ = n*[d]₃,
N₃ = max(ceil(log M), ceil(M₃²/M³)).
```

This file proves `(N₃ + 1)/M → 0` when `d = d(n) ≥ 4`, `n*d` is even and `d = o(sqrt n)`
(`mckayWormaldN3_div_halfCarrier_tendsto_zero`).  From this and the factorial tail bound for
families of triple links it deduces that, at this growing degree, more than `N₃` cell pairs carry
exactly three links with probability `o(1/(n*d))`
(`tripleCellPairCountProbability_mckayWormaldN3_mul_carrier_tendsto_zero`).
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open Asymptotics
open scoped Topology

/-- The cutoff `N₃` is at most `log M + 1 + M₃²/M³ + 1`, bounding each ceiling by its argument plus
one. -/
lemma mckayWormaldN3_cast_le {n d : ℕ} (hM : 0 < n * d / 2) :
    (mckayWormaldN3 n d : ℝ) ≤
      Real.log (((n * d / 2 : ℕ) : ℝ)) + 1 +
        (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
          (((n * d / 2 : ℕ) : ℝ) ^ 3)) + 1 := by
  have hlog : 0 ≤ Real.log (((n * d / 2 : ℕ) : ℝ)) := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ n * d / 2 by omega)
  have hscale : 0 ≤
      (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
        (((n * d / 2 : ℕ) : ℝ) ^ 3)) := by
    positivity
  have hceil_log : (Nat.ceil (Real.log (((n * d / 2 : ℕ) : ℝ))) : ℝ) ≤
      Real.log (((n * d / 2 : ℕ) : ℝ)) + 1 :=
    (Nat.ceil_lt_add_one hlog).le
  have hceil_scale :
      (Nat.ceil
          ((((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
            (((n * d / 2 : ℕ) : ℝ) ^ 3))) : ℝ) ≤
        (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
          (((n * d / 2 : ℕ) : ℝ) ^ 3)) + 1 :=
    (Nat.ceil_lt_add_one hscale).le
  dsimp [mckayWormaldN3]
  rw [Nat.cast_max]
  exact max_le
    (hceil_log.trans (by linarith))
    (hceil_scale.trans (by linarith))

/-- The second term of `N₃`, divided by `M`, is at most `16 (d / sqrt n)²` when `d ≥ 4`. -/
lemma mckayWormaldTripleMoment_ratio_le
    {n d : ℕ} (hn : 0 < n) (hd : 4 ≤ d) (hN : 2 ∣ n * d) :
    ((((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
      (((n * d / 2 : ℕ) : ℝ) ^ 3)) /
      ((n * d / 2 : ℕ) : ℝ))
      ≤ 16 * ((d : ℝ) / Real.sqrt (n : ℝ)) ^ 2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hdpos : 0 < (d : ℝ) := by
    have : 0 < d := by omega
    exact_mod_cast this
  have hd' : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn1 : 1 ≤ n := by omega
  have hnreal1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnd_ge : d ≤ n * d := by
    calc
      d = 1 * d := by simp
      _ ≤ n * d := Nat.mul_le_mul_right d hn1
  have hnd2 : 2 ≤ n * d := by omega
  have hmnat : 0 < n * d / 2 := Nat.div_pos hnd2 (by norm_num)
  have hm' : 0 < ((n * d / 2 : ℕ) : ℝ) := by exact_mod_cast hmnat
  have hm_eq :
      ((n * d / 2 : ℕ) : ℝ) = (n : ℝ) * (d : ℝ) / 2 := by
    rw [Nat.cast_div hN (by norm_num : (2 : ℝ) ≠ 0)]
    push_cast
    rfl
  have hA_eq :
      ((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) =
        (n : ℝ) * (d : ℝ) * ((d - 1 : ℕ) : ℝ) * ((d - 2 : ℕ) : ℝ) := by
    push_cast
    rfl
  have hdm1 : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.sub_le d 1
  have hdm2 : ((d - 2 : ℕ) : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.sub_le d 2
  have hdm1nonneg : 0 ≤ ((d - 1 : ℕ) : ℝ) := by positivity
  have hdm2nonneg : 0 ≤ ((d - 2 : ℕ) : ℝ) := by positivity
  have hprod :
      ((d - 1 : ℕ) : ℝ) * ((d - 2 : ℕ) : ℝ) ≤ (d : ℝ) * d := by
    have h1 := mul_le_mul_of_nonneg_right hdm1 hdm2nonneg
    have h2 := mul_le_mul_of_nonneg_left hdm2 hdm1nonneg
    nlinarith
  have hA_nonneg :
      0 ≤ (n : ℝ) * (d : ℝ) *
        ((d - 1 : ℕ) : ℝ) * ((d - 2 : ℕ) : ℝ) := by
    positivity
  have hA_le :
      (n : ℝ) * (d : ℝ) *
          ((d - 1 : ℕ) : ℝ) * ((d - 2 : ℕ) : ℝ) ≤
        (n : ℝ) * (d : ℝ) ^ 3 := by
    have hleft := mul_le_mul_of_nonneg_left hprod
      (by positivity : 0 ≤ (n : ℝ) * (d : ℝ))
    nlinarith
  have hsq :
      ((n : ℝ) * (d : ℝ) *
          ((d - 1 : ℕ) : ℝ) * ((d - 2 : ℕ) : ℝ)) ^ 2 ≤
        ((n : ℝ) * (d : ℝ) ^ 3) ^ 2 :=
    (sq_le_sq₀ hA_nonneg (by positivity)).2 hA_le
  have hMpow : 0 < ((n : ℝ) * (d : ℝ) / 2) ^ 4 := by positivity
  have hfirst :
      ((n : ℝ) * (d : ℝ) *
          ((d - 1 : ℕ) : ℝ) * ((d - 2 : ℕ) : ℝ)) ^ 2 /
          ((n : ℝ) * (d : ℝ) / 2) ^ 4 ≤
        ((n : ℝ) * (d : ℝ) ^ 3) ^ 2 /
          ((n : ℝ) * (d : ℝ) / 2) ^ 4 :=
    div_le_div_of_nonneg_right hsq (le_of_lt hMpow)
  have hsqrt : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) :=
    Real.sq_sqrt hn'.le
  have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hmul : 0 ≤ ((n : ℝ) - 1) * (n : ℝ) := by
      exact mul_nonneg (sub_nonneg.mpr hnreal1) (le_of_lt hn')
    nlinarith
  have hsecond :
      ((n : ℝ) * (d : ℝ) ^ 3) ^ 2 /
          ((n : ℝ) * (d : ℝ) / 2) ^ 4 ≤
        16 * ((d : ℝ) / Real.sqrt (n : ℝ)) ^ 2 := by
    field_simp [ne_of_gt hn', ne_of_gt hdpos,
      ne_of_gt (Real.sqrt_pos.2 hn')]
    nlinarith
  calc
    ((((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
      (((n * d / 2 : ℕ) : ℝ) ^ 3)) /
      ((n * d / 2 : ℕ) : ℝ))
        =
      ((n : ℝ) * (d : ℝ) *
          ((d - 1 : ℕ) : ℝ) * ((d - 2 : ℕ) : ℝ)) ^ 2 /
        ((n : ℝ) * (d : ℝ) / 2) ^ 4 := by
          rw [hA_eq, hm_eq]
          field_simp [ne_of_gt hm']
    _ ≤ ((n : ℝ) * (d : ℝ) ^ 3) ^ 2 /
        ((n : ℝ) * (d : ℝ) / 2) ^ 4 := hfirst
    _ ≤ 16 * ((d : ℝ) / Real.sqrt (n : ℝ)) ^ 2 := hsecond

/-- Under `d = o(sqrt n)` (with `d ≥ 4` and `n*d` even eventually), `(M₃²/M³)/M → 0`. -/
lemma mckayWormaldTripleMoment_ratio_tendsto_zero
    (d : ℕ → ℕ) (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    Tendsto
      (fun n : ℕ =>
        ((((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
          (((n * d n / 2 : ℕ) : ℝ) ^ 3)) /
          ((n * d n / 2 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
  have hratio : Tendsto
      (fun n : ℕ => (d n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    simpa using hdegree.tendsto_div_nhds_zero
  have hsq : Tendsto
      (fun n : ℕ => ((d n : ℝ) / Real.sqrt (n : ℝ)) ^ 2)
      atTop (𝓝 0) := by
    simpa using hratio.pow 2
  have hupper : Tendsto
      (fun n : ℕ => 16 * ((d n : ℝ) / Real.sqrt (n : ℝ)) ^ 2)
      atTop (𝓝 0) := by
    simpa using hsq.const_mul 16
  have hlow : ∀ᶠ n : ℕ in atTop,
      0 ≤ ((((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
        (((n * d n / 2 : ℕ) : ℝ) ^ 3)) /
        ((n * d n / 2 : ℕ) : ℝ)) := by
    filter_upwards [hd, hN] with n hdn hNn
    positivity
  have hupp : ∀ᶠ n : ℕ in atTop,
      ((((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
        (((n * d n / 2 : ℕ) : ℝ) ^ 3)) /
        ((n * d n / 2 : ℕ) : ℝ)) ≤
        16 * ((d n : ℝ) / Real.sqrt (n : ℝ)) ^ 2 := by
    filter_upwards [hd, hN, eventually_gt_atTop (0 : ℕ)] with n hdn hNn hn
    exact mckayWormaldTripleMoment_ratio_le hn hdn hNn
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    hupper hlow hupp

lemma mckayWormald_halfCarrier_tendsto_atTop
    (d : ℕ → ℕ) (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n) :
    Tendsto (fun n : ℕ => ((n * d n / 2 : ℕ) : ℝ)) atTop atTop := by
  have hge : (fun n : ℕ => (n : ℝ)) ≤ᶠ[atTop]
      (fun n : ℕ => ((n * d n / 2 : ℕ) : ℝ)) := by
    filter_upwards [hd, hN] with n hdn hNn
    rw [Nat.cast_div hNn (by norm_num : (2 : ℝ) ≠ 0)]
    push_cast
    have hdn' : (4 : ℝ) ≤ (d n : ℝ) := by exact_mod_cast hdn
    have hmul : (4 : ℝ) * (n : ℝ) ≤ (d n : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hdn' (by positivity)
    nlinarith
  exact Filter.tendsto_atTop_mono' atTop hge tendsto_natCast_atTop_atTop

/-- If `d(n) ≥ 4`, `n * d(n)` is even and `d = o(sqrt n)` (all eventually), then
`(N₃ + 1)/M → 0`: the logarithmic term, the moment term and the ceiling slack each vanish relative
to `M = n*d/2`. -/
theorem mckayWormaldN3_div_halfCarrier_tendsto_zero
    (d : ℕ → ℕ) (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    Tendsto
      (fun n : ℕ =>
        (((mckayWormaldN3 n (d n) + 1 : ℕ) : ℝ) /
          ((n * d n / 2 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
  have hM := mckayWormald_halfCarrier_tendsto_atTop d hd hN
  have hlogratio : Tendsto
      (fun n : ℕ =>
        Real.log (((n * d n / 2 : ℕ) : ℝ)) /
          ((n * d n / 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hlittle :
        (fun n : ℕ => Real.log (((n * d n / 2 : ℕ) : ℝ))) =o[atTop]
          (fun n : ℕ => ((n * d n / 2 : ℕ) : ℝ)) := by
      simpa [Function.comp_def] using
        (Real.isLittleO_log_id_atTop.comp_tendsto hM)
    exact hlittle.tendsto_div_nhds_zero
  have hmoment :=
    mckayWormaldTripleMoment_ratio_tendsto_zero d hd hN hdegree
  have hinv : Tendsto
      (fun n : ℕ => (((n * d n / 2 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp hM
  have h3inv : Tendsto
      (fun n : ℕ => (3 : ℝ) /
        ((n * d n / 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul 3
  have hbound : Tendsto
      (fun n : ℕ =>
        Real.log (((n * d n / 2 : ℕ) : ℝ)) /
            ((n * d n / 2 : ℕ) : ℝ) +
          ((((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
            (((n * d n / 2 : ℕ) : ℝ) ^ 3)) /
            ((n * d n / 2 : ℕ) : ℝ)) +
          (3 : ℝ) / ((n * d n / 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    by simpa using (hlogratio.add hmoment).add h3inv
  have hupper : ∀ᶠ n : ℕ in atTop,
      (((mckayWormaldN3 n (d n) + 1 : ℕ) : ℝ) /
          ((n * d n / 2 : ℕ) : ℝ)) ≤
        Real.log (((n * d n / 2 : ℕ) : ℝ)) /
            ((n * d n / 2 : ℕ) : ℝ) +
          ((((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
            (((n * d n / 2 : ℕ) : ℝ) ^ 3)) /
            ((n * d n / 2 : ℕ) : ℝ)) +
          (3 : ℝ) / ((n * d n / 2 : ℕ) : ℝ) := by
    filter_upwards [hd, hN, eventually_gt_atTop (0 : ℕ)] with n hdn hNn hn
    have hmnat : 0 < n * d n / 2 := by
      have hn1 : 1 ≤ n := by omega
      have hnd_ge : d n ≤ n * d n := by
        calc
          d n = 1 * d n := by simp
          _ ≤ n * d n := Nat.mul_le_mul_right (d n) hn1
      exact Nat.div_pos (le_trans (by omega) hnd_ge) (by norm_num)
    have hmpos : 0 < ((n * d n / 2 : ℕ) : ℝ) := by exact_mod_cast hmnat
    have hN3 := mckayWormaldN3_cast_le (n := n) (d := d n) hmnat
    have hN3plus :
        (((mckayWormaldN3 n (d n) + 1 : ℕ) : ℝ)) ≤
          Real.log (((n * d n / 2 : ℕ) : ℝ)) +
            (((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
              (((n * d n / 2 : ℕ) : ℝ) ^ 3)) + 3 := by
      calc
        (((mckayWormaldN3 n (d n) + 1 : ℕ) : ℝ)) =
            (mckayWormaldN3 n (d n) : ℝ) + 1 := by
              rw [Nat.cast_add, Nat.cast_one]
        _ ≤ (Real.log (((n * d n / 2 : ℕ) : ℝ)) + 1 +
            (((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
              (((n * d n / 2 : ℕ) : ℝ) ^ 3)) + 1) + 1 := by
          simpa [add_comm] using (add_le_add_right hN3 (1 : ℝ))
        _ = Real.log (((n * d n / 2 : ℕ) : ℝ)) +
            (((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
              (((n * d n / 2 : ℕ) : ℝ) ^ 3)) + 3 := by ring
    calc
      (((mckayWormaldN3 n (d n) + 1 : ℕ) : ℝ) /
          ((n * d n / 2 : ℕ) : ℝ)) ≤
          (Real.log (((n * d n / 2 : ℕ) : ℝ)) +
            (((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
              (((n * d n / 2 : ℕ) : ℝ) ^ 3)) + 3) /
            ((n * d n / 2 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hN3plus (le_of_lt hmpos)
      _ = Real.log (((n * d n / 2 : ℕ) : ℝ)) /
            ((n * d n / 2 : ℕ) : ℝ) +
          ((((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
            (((n * d n / 2 : ℕ) : ℝ) ^ 3)) /
            ((n * d n / 2 : ℕ) : ℝ)) +
          (3 : ℝ) / ((n * d n / 2 : ℕ) : ℝ) := by ring
  have hlow : ∀ᶠ n : ℕ in atTop,
      0 ≤ (((mckayWormaldN3 n (d n) + 1 : ℕ) : ℝ) /
        ((n * d n / 2 : ℕ) : ℝ)) := by
    filter_upwards [] with n
    positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    hbound hlow hupper

/-- Under the hypotheses of `mckayWormaldN3_div_halfCarrier_tendsto_zero`, the probability of
`N₃ + 1` triple links on distinct ports is `o(1/(n*d))`, by the factorial tail bound for triple-link
families. -/
theorem tripleLinkFamilyPairingProbability_mckayWormaldN3_mul_carrier_tendsto_zero
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    Tendsto
      (fun n : ℕ =>
        ((n * d n : ℕ) : ℝ) *
          tripleLinkFamilyPairingProbability n (d n)
            (mckayWormaldN3 n (d n) + 1))
      atTop (𝓝 0) := by
  let M : ℕ → ℝ := fun n => ((n * d n / 2 : ℕ) : ℝ)
  let R : ℕ → ℕ := fun n => mckayWormaldN3 n (d n) + 1
  let B : ℕ → ℝ := fun n =>
    (((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
      ((n * d n / 2 : ℕ) : ℝ) ^ 3)
  have hM : Tendsto M atTop atTop := by
    dsimp [M]
    exact mckayWormald_halfCarrier_tendsto_atTop d hd hN
  have hratioM : Tendsto (fun n : ℕ => (R n : ℝ) / M n) atTop (𝓝 0) := by
    simpa [R, M] using
      (mckayWormaldN3_div_halfCarrier_tendsto_zero d hd hN hdegree)
  have hlog_atTop : Tendsto (fun n : ℕ => Real.log (M n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hM
  have hRlog : ∀ᶠ n : ℕ in atTop,
      Real.log (M n) ≤ (R n : ℝ) := by
    filter_upwards [] with n
    have hceil :
        Real.log (M n) ≤ (Nat.ceil (Real.log (M n)) : ℝ) :=
      Nat.le_ceil _
    have hmax :
        (Nat.ceil (Real.log (M n)) : ℝ) ≤
          (mckayWormaldN3 n (d n) : ℝ) := by
      dsimp [R, mckayWormaldN3]
      rw [Nat.cast_max]
      exact le_max_left _ _
    have hplus :
        (mckayWormaldN3 n (d n) : ℝ) ≤ (R n : ℝ) := by
      dsimp [R]
      norm_num [Nat.cast_add]
    exact hceil.trans (hmax.trans hplus)
  have hR : Tendsto R atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro k
    filter_upwards [hlog_atTop.eventually_ge_atTop (k : ℝ), hRlog] with n hkn hlogn
    exact_mod_cast hkn.trans hlogn
  have hBle : ∀ᶠ n : ℕ in atTop, B n ≤ (R n : ℝ) := by
    filter_upwards [] with n
    have hceil :
        B n ≤ (Nat.ceil (B n) : ℝ) :=
      Nat.le_ceil _
    have hmax :
        (Nat.ceil (B n) : ℝ) ≤
          (mckayWormaldN3 n (d n) : ℝ) := by
      dsimp [B, R, mckayWormaldN3]
      rw [Nat.cast_max]
      exact le_max_right _ _
    have hplus :
        (mckayWormaldN3 n (d n) : ℝ) ≤ (R n : ℝ) := by
      dsimp [R]
      norm_num [Nat.cast_add]
    exact hceil.trans (hmax.trans hplus)
  have hscale : ∀ᶠ n : ℕ in atTop,
      12 * (B n / 12) ≤ (R n : ℝ) := by
    filter_upwards [hBle] with n hn
    calc
      12 * (B n / 12) = B n := by ring
      _ ≤ (R n : ℝ) := hn
  have hMpos : ∀ᶠ n : ℕ in atTop, 0 < M n := by
    filter_upwards [hd, eventually_ge_atTop (1 : ℕ)] with n hdn hn
    dsimp [M]
    have hprod : 1 * 4 ≤ n * d n := Nat.mul_le_mul hn hdn
    exact_mod_cast (Nat.div_pos (by omega) (by norm_num : (0 : ℕ) < 2))
  have hsmall_lt : ∀ᶠ n : ℕ in atTop,
      (R n : ℝ) / M n < (1 / 12 : ℝ) :=
    (tendsto_order.1 hratioM).2 _ (by norm_num)
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (R n : ℝ) / M n ≤ (1 / 12 : ℝ) :=
    hsmall_lt.mono fun n hn => hn.le
  have hcount : ∀ᶠ n : ℕ in atTop, 12 * R n ≤ n * d n := by
    filter_upwards [hsmall, hMpos] with n hs hm
    have hreal : (12 : ℝ) * (R n : ℝ) ≤ M n := by
      have hdiv := (div_le_iff₀ hm).mp hs
      nlinarith
    have hnatM : 12 * R n ≤ n * d n / 2 := by
      dsimp [M] at hreal
      exact_mod_cast hreal
    exact hnatM.trans (by omega)
  have hprob : ∀ᶠ n : ℕ in atTop,
      tripleLinkFamilyPairingProbability n (d n) (R n) ≤
        (1 / 4 : ℝ) ^ (R n) := by
    filter_upwards [hN, hd, hcount, eventually_ge_atTop (4 : ℕ), hscale, hMpos] with
      n hpar hdn hcnt hn4 hsc hm
    have hnpos : 0 < n := by omega
    have hlarge : 16 ≤ n * d n := by
      have hprod := Nat.mul_le_mul hn4 hdn
      norm_num at hprod ⊢
      exact hprod
    have hbase :=
      tripleLinkFamilyPairingProbability_le_factorial_twelve_pow_regular_scale
        (n := n) (d := d n) (r := R n) hpar hnpos hlarge hcnt
    have hrpos : 0 < R n := by
      dsimp [R]
      omega
    have hxnonneg : 0 ≤ B n / 12 := by
      dsimp [B] at *
      positivity
    have htail : (B n / 12) ^ (R n) / ((R n).factorial : ℝ) ≤
        (1 / 4 : ℝ) ^ (R n) :=
      factorial_div_pow_le_inv_four_pow hrpos hxnonneg hsc
    have hbase' :
        tripleLinkFamilyPairingProbability n (d n) (R n) ≤
          (B n / 12) ^ (R n) / ((R n).factorial : ℝ) := by
      simpa [B] using hbase
    exact hbase'.trans htail
  have hgeom : Tendsto
      (fun n : ℕ => M n * (1 / 4 : ℝ) ^ (R n)) atTop (𝓝 0) := by
    have hM3 : ∀ᶠ n : ℕ in atTop, M n ≤ (3 : ℝ) ^ (R n) := by
      filter_upwards [hRlog] with n hlogn
      have hexp : M n ≤ Real.exp (R n : ℝ) :=
        Real.le_exp_of_log_le hlogn
      have hexp' : Real.exp (R n : ℝ) = Real.exp 1 ^ (R n) :=
        (Real.exp_one_pow (R n)).symm
      have hpow : Real.exp 1 ^ (R n) ≤ (3 : ℝ) ^ (R n) :=
        pow_le_pow_left₀ (by positivity) (le_of_lt Real.exp_one_lt_three) (R n)
      exact hexp.trans (hexp'.symm ▸ hpow)
    have hbound : ∀ᶠ n : ℕ in atTop,
        M n * (1 / 4 : ℝ) ^ (R n) ≤ (3 / 4 : ℝ) ^ (R n) := by
      filter_upwards [hM3] with n hn
      calc
        M n * (1 / 4 : ℝ) ^ (R n) ≤
            (3 : ℝ) ^ (R n) * (1 / 4 : ℝ) ^ (R n) :=
          mul_le_mul_of_nonneg_right hn (by positivity)
        _ = (3 / 4 : ℝ) ^ (R n) := by
          rw [← mul_pow]
          norm_num
    have hgeom' : Tendsto
        (fun n : ℕ => (3 / 4 : ℝ) ^ (R n)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hR
    have hlow : ∀ᶠ n : ℕ in atTop,
        0 ≤ M n * (1 / 4 : ℝ) ^ (R n) := by
      filter_upwards [] with n
      dsimp [M]
      positivity
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      hgeom' hlow hbound
  have hcarrier : Tendsto
      (fun n : ℕ =>
        ((n * d n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (R n))
      atTop (𝓝 0) := by
    have hscaled : Tendsto
        (fun n : ℕ => 2 * (M n * (1 / 4 : ℝ) ^ (R n))) atTop (𝓝 0) := by
      simpa using hgeom.const_mul (2 : ℝ)
    have heq : (fun n : ℕ =>
        2 * (M n * (1 / 4 : ℝ) ^ (R n))) =ᶠ[atTop]
        (fun n : ℕ =>
          ((n * d n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (R n)) := by
      filter_upwards [hN] with n hpar
      dsimp [M]
      rw [Nat.cast_div hpar (by norm_num : (2 : ℝ) ≠ 0)]
      push_cast
      ring
    exact hscaled.congr' heq
  have hupper : ∀ᶠ n : ℕ in atTop,
      ((n * d n : ℕ) : ℝ) *
          tripleLinkFamilyPairingProbability n (d n) (R n) ≤
        ((n * d n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (R n) := by
    filter_upwards [hprob] with n hp
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have hlower : ∀ᶠ n : ℕ in atTop,
      0 ≤ ((n * d n : ℕ) : ℝ) *
        tripleLinkFamilyPairingProbability n (d n) (R n) := by
    filter_upwards [] with n
    unfold tripleLinkFamilyPairingProbability
    positivity
  have hfamily : Tendsto
      (fun n : ℕ =>
        ((n * d n : ℕ) : ℝ) *
          tripleLinkFamilyPairingProbability n (d n) (R n))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      hcarrier hlower hupper
  simpa [R] using hfamily

/-- Under the hypotheses of `mckayWormaldN3_div_halfCarrier_tendsto_zero`, the event of more than
`N₃` canonical triple cell pairs has probability `o(1/(n*d))`. -/
theorem tripleCellPairCountProbability_mckayWormaldN3_mul_carrier_tendsto_zero
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    Tendsto
      (fun n : ℕ =>
        ((n * d n : ℕ) : ℝ) * tripleCellPairCountProbability n (d n))
      atTop (𝓝 0) := by
  have hfamily :=
    tripleLinkFamilyPairingProbability_mckayWormaldN3_mul_carrier_tendsto_zero
      d hd hN hdegree
  have hupper : ∀ᶠ n : ℕ in atTop,
      ((n * d n : ℕ) : ℝ) * tripleCellPairCountProbability n (d n) ≤
        ((n * d n : ℕ) : ℝ) *
          tripleLinkFamilyPairingProbability n (d n)
            (mckayWormaldN3 n (d n) + 1) := by
    filter_upwards [] with n
    exact mul_le_mul_of_nonneg_left
      (tripleCellPairCountProbability_le_familyProbability n (d n)) (by positivity)
  have hlower : ∀ᶠ n : ℕ in atTop,
      0 ≤ ((n * d n : ℕ) : ℝ) * tripleCellPairCountProbability n (d n) := by
    filter_upwards [] with n
    unfold tripleCellPairCountProbability
    positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    hfamily hlower hupper

end
end
end Games.FeigeKilian
