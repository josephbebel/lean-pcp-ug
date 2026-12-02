import Games.FeigeKilian.McKayWormald.Selectors.Nonemptiness
import Games.FeigeKilian.McKayWormald.Selectors.Cutoffs

/-!
# McKay--Wormald: the selector carrier scale

The reverse-incidence estimate in `Games.FeigeKilian.McKayWormald.Selectors.Nonemptiness` needs an
`n`-scale bound on the sum of the three selectors `N₁ + N₂ + N₃`.  The admissibility estimates in
`Games.FeigeKilian.McKayWormald.Selectors.Admissibility` use a coarser bound normalized by `n*d`;
this file proves the stronger bound `200 (N₁ + N₂ + N₃ + d + 1) ≤ n` (eventually) directly from the
selector definitions and `d = o(√n)`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open Asymptotics
open scoped Topology

lemma mckayWormald_degree_le_n_eventually
    (d : ℕ → ℕ)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop, d n ≤ n := by
  have hdegree_n : Tendsto
      (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    mckayWormald_degree_div_n_tendsto_zero d hdegree
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (d n : ℝ) / (n : ℝ) < (1 / 2 : ℝ) :=
    (tendsto_order.1 hdegree_n).2 _ (by norm_num)
  filter_upwards [hsmall, eventually_gt_atTop (0 : ℕ)] with n hds hn
  have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlt : (d n : ℝ) < (n : ℝ) := by
    have hmul := (div_lt_iff₀ hnreal).mp hds
    nlinarith
  exact_mod_cast hlt.le

/-- The logarithmic selector term is negligible at the carrier scale: `log(n d / 2) / n → 0`. -/
lemma mckayWormald_log_carrier_div_n_tendsto_zero
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    Tendsto
      (fun n : ℕ =>
        Real.log (((n * d n / 2 : ℕ) : ℝ)) / (n : ℝ))
      atTop (𝓝 0) := by
  have hdle := mckayWormald_degree_le_n_eventually d hdegree
  have hlogn : Tendsto
      (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
    have hlittle :
        (fun n : ℕ => Real.log (n : ℝ)) =o[atTop]
          (fun n : ℕ => (n : ℝ)) := by
      simpa [Function.comp_def] using
        (Real.isLittleO_log_id_atTop.comp_tendsto
          tendsto_natCast_atTop_atTop)
    exact hlittle.tendsto_div_nhds_zero
  have hupper : ∀ᶠ n : ℕ in atTop,
      Real.log (((n * d n / 2 : ℕ) : ℝ)) / (n : ℝ) ≤
        2 * (Real.log (n : ℝ) / (n : ℝ)) := by
    filter_upwards [hd, hdle, eventually_gt_atTop (0 : ℕ)] with n hdn hd_n hn
    have hMnat : 0 < n * d n / 2 := by
      have hprod : 1 * 4 ≤ n * d n := Nat.mul_le_mul hn hdn
      exact Nat.div_pos (by omega) (by norm_num)
    have hMle_nat : n * d n / 2 ≤ n * n := by
      exact (Nat.div_le_self (n * d n) 2).trans
        (Nat.mul_le_mul_left n hd_n)
    have hmpos : 0 < ((n * d n / 2 : ℕ) : ℝ) := by
      exact_mod_cast hMnat
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hMle : ((n * d n / 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      norm_num [pow_two]
      exact_mod_cast hMle_nat
    have hlog :
        Real.log (((n * d n / 2 : ℕ) : ℝ)) ≤
          Real.log ((n : ℝ) ^ 2) := by
      exact Real.strictMonoOn_log.monotoneOn hmpos
        (show (0 : ℝ) < (n : ℝ) ^ 2 by positivity) hMle
    rw [Real.log_pow] at hlog
    calc
      Real.log (((n * d n / 2 : ℕ) : ℝ)) / (n : ℝ) ≤
          (2 * Real.log (n : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num at hlog ⊢; exact hlog)
          (le_of_lt hnpos)
      _ = 2 * (Real.log (n : ℝ) / (n : ℝ)) := by ring
  have hlow : ∀ᶠ n : ℕ in atTop,
      0 ≤ Real.log (((n * d n / 2 : ℕ) : ℝ)) / (n : ℝ) := by
    filter_upwards [hd, eventually_gt_atTop (0 : ℕ)] with n hdn hn
    have hMone : 1 ≤ n * d n / 2 := by
      have hprod : 1 * 4 ≤ n * d n := Nat.mul_le_mul hn hdn
      omega
    have hmone : (1 : ℝ) ≤ ((n * d n / 2 : ℕ) : ℝ) := by
      exact_mod_cast hMone
    have hnnonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
    exact div_nonneg (Real.log_nonneg hmone) hnnonneg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    (by simpa using hlogn.const_mul 2) hlow hupper

/-- If `d = o(√n)` then `d² / n → 0`; this and `d³ / n² → 0` below are the degree moments needed
for the `N₂` and `N₃` selector terms. -/
lemma mckayWormald_degree_sq_div_n_tendsto_zero
    (d : ℕ → ℕ)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    Tendsto (fun n : ℕ => (d n : ℝ) ^ 2 / (n : ℝ))
      atTop (𝓝 0) := by
  have hratio : Tendsto
      (fun n : ℕ => (d n : ℝ) / Real.sqrt (n : ℝ))
      atTop (𝓝 0) := by
    simpa using hdegree.tendsto_div_nhds_zero
  have hsq : Tendsto
      (fun n : ℕ => ((d n : ℝ) / Real.sqrt (n : ℝ)) ^ 2)
      atTop (𝓝 0) := by
    simpa using hratio.pow 2
  apply hsq.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) :=
    Real.sq_sqrt hnreal.le
  field_simp [ne_of_gt hnreal, ne_of_gt (Real.sqrt_pos.2 hnreal)];
    nlinarith [hsqrt]

lemma mckayWormald_degree_cube_div_n_sq_tendsto_zero
    (d : ℕ → ℕ)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    Tendsto (fun n : ℕ => (d n : ℝ) ^ 3 / (n : ℝ) ^ 2)
      atTop (𝓝 0) := by
  have hsq := mckayWormald_degree_sq_div_n_tendsto_zero d hdegree
  have hdn : Tendsto
      (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    mckayWormald_degree_div_n_tendsto_zero d hdegree
  have hprod : Tendsto
      (fun n : ℕ =>
        ((d n : ℝ) ^ 2 / (n : ℝ)) * ((d n : ℝ) / (n : ℝ)))
      atTop (𝓝 0) := by
    simpa using hsq.mul hdn
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  field_simp [ne_of_gt hnreal]

/-- The moment term of `N₃` divided by `n` is bounded by the cubic degree scale:
`(n d (d-1) (d-2))² / (n d / 2)³ / n ≤ 8 d³ / n²`. -/
lemma mckayWormaldTripleMoment_div_n_le
    {n d : ℕ} (hn : 0 < n) (hd : 4 ≤ d) (hN : 2 ∣ n * d) :
    (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
        (((n * d / 2 : ℕ) : ℝ) ^ 3)) / (n : ℝ) ≤
      8 * (d : ℝ) ^ 3 / (n : ℝ) ^ 2 := by
  have hA_nat :
      n * d * (d - 1) * (d - 2) ≤ n * d * d * d := by
    have hd1 : d - 1 ≤ d := Nat.sub_le d 1
    have hd2 : d - 2 ≤ d := Nat.sub_le d 2
    have h1 : n * d * (d - 1) ≤ n * d * d :=
      Nat.mul_le_mul_left (n * d) hd1
    have h2 : n * d * d * (d - 2) ≤ n * d * d * d :=
      Nat.mul_le_mul_left (n * d * d) hd2
    exact (Nat.mul_le_mul_right (d - 2) h1).trans h2
  have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdpos : 0 < d := by omega
  have hdreal : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
  have hmnat : 0 < n * d / 2 := by
    have hprod : 1 * 4 ≤ n * d := Nat.mul_le_mul hn hd
    exact Nat.div_pos (by omega) (by norm_num)
  have hm_eq :
      ((n * d / 2 : ℕ) : ℝ) = (n : ℝ) * (d : ℝ) / 2 := by
    rw [Nat.cast_div hN (by norm_num : (2 : ℝ) ≠ 0)]
    push_cast
    rfl
  have hA_nonneg :
      0 ≤ ((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) := by positivity
  have hA_le :
      ((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ≤
        (n : ℝ) * (d : ℝ) ^ 3 := by
    calc
      ((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ≤
          ((n * d * d * d : ℕ) : ℝ) := by exact_mod_cast hA_nat
      _ = (n : ℝ) * (d : ℝ) ^ 3 := by push_cast; ring
  have hsq :
      ((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 ≤
        ((n : ℝ) * (d : ℝ) ^ 3) ^ 2 :=
    (sq_le_sq₀ hA_nonneg (by positivity)).2 hA_le
  have hmpos : (0 : ℝ) < ((n * d / 2 : ℕ) : ℝ) := by
    exact_mod_cast hmnat
  have hden :
      0 < ((n * d / 2 : ℕ) : ℝ) ^ 3 * (n : ℝ) := by positivity
  have hfrac :
      (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2) /
          (((n * d / 2 : ℕ) : ℝ) ^ 3 * (n : ℝ)) ≤
        ((n : ℝ) * (d : ℝ) ^ 3) ^ 2 /
          (((n * d / 2 : ℕ) : ℝ) ^ 3 * (n : ℝ)) :=
    div_le_div_of_nonneg_right hsq (le_of_lt hden)
  calc
    (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
        (((n * d / 2 : ℕ) : ℝ) ^ 3)) / (n : ℝ) =
      ((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
        (((n * d / 2 : ℕ) : ℝ) ^ 3 * (n : ℝ)) := by ring
    _ ≤ ((n : ℝ) * (d : ℝ) ^ 3) ^ 2 /
        (((n * d / 2 : ℕ) : ℝ) ^ 3 * (n : ℝ)) := hfrac
    _ = 8 * (d : ℝ) ^ 3 / (n : ℝ) ^ 2 := by
      rw [hm_eq]
      field_simp [ne_of_gt hnreal, ne_of_gt hdreal]; ring

lemma mckayWormaldTripleMoment_div_n_tendsto_zero
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    Tendsto
      (fun n : ℕ =>
        (((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
          (((n * d n / 2 : ℕ) : ℝ) ^ 3)) / (n : ℝ))
      atTop (𝓝 0) := by
  have hcube := mckayWormald_degree_cube_div_n_sq_tendsto_zero d hdegree
  have hupper : ∀ᶠ n : ℕ in atTop,
      (((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
        (((n * d n / 2 : ℕ) : ℝ) ^ 3)) / (n : ℝ) ≤
      8 * ((d n : ℝ) ^ 3 / (n : ℝ) ^ 2) := by
    filter_upwards [hd, hN, eventually_gt_atTop (0 : ℕ)] with n hdn hNn hn
    simpa only [mul_div_assoc] using
      (mckayWormaldTripleMoment_div_n_le hn hdn hNn)
  have hlow : ∀ᶠ n : ℕ in atTop,
      0 ≤ (((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
        (((n * d n / 2 : ℕ) : ℝ) ^ 3)) / (n : ℝ) := by
    filter_upwards [hN, eventually_gt_atTop (0 : ℕ)] with n hNn hn
    positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    (by simpa using hcube.const_mul 8) hlow hupper

/-- If `4 ≤ d` and `d = o(√n)`, then `(N₁ + 1) / n → 0`. -/
lemma mckayWormaldN1_plus_one_div_n_tendsto_zero
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    Tendsto
      (fun n : ℕ =>
        ((mckayWormaldN1 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
  have hlog := mckayWormald_log_carrier_div_n_tendsto_zero d hd hdegree
  have hdn : Tendsto
      (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    mckayWormald_degree_div_n_tendsto_zero d hdegree
  have hinv : Tendsto
      (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hupper : ∀ᶠ n : ℕ in atTop,
      (((mckayWormaldN1 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ)) ≤
        Real.log (((n * d n / 2 : ℕ) : ℝ)) / (n : ℝ) +
          4 * ((d n : ℝ) / (n : ℝ)) + 2 * ((n : ℝ))⁻¹ := by
    filter_upwards [hd, eventually_gt_atTop (0 : ℕ)] with n hdn hn
    have hMnat : 0 < n * d n / 2 := by
      have hprod : 1 * 4 ≤ n * d n := Nat.mul_le_mul hn hdn
      exact Nat.div_pos (by omega) (by norm_num)
    have hN1 := mckayWormaldN1_cast_le (n := n) (d := d n) hMnat
    have hN1plus :
        (((mckayWormaldN1 n (d n) + 1 : ℕ) : ℝ)) ≤
          Real.log (((n * d n / 2 : ℕ) : ℝ)) +
            4 * (d n : ℝ) + 2 := by
      calc
        (((mckayWormaldN1 n (d n) + 1 : ℕ) : ℝ)) =
            (mckayWormaldN1 n (d n) : ℝ) + 1 := by
              rw [Nat.cast_add, Nat.cast_one]
        _ ≤ (Real.log (((n * d n / 2 : ℕ) : ℝ)) + 1 +
            4 * (d n : ℝ)) + 1 := by
          simpa using (add_le_add_right hN1 (1 : ℝ))
        _ = Real.log (((n * d n / 2 : ℕ) : ℝ)) +
            4 * (d n : ℝ) + 2 := by ring
    calc
      (((mckayWormaldN1 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ)) ≤
          (Real.log (((n * d n / 2 : ℕ) : ℝ)) +
            4 * (d n : ℝ) + 2) / (n : ℝ) :=
        div_le_div_of_nonneg_right hN1plus (by positivity)
      _ = Real.log (((n * d n / 2 : ℕ) : ℝ)) / (n : ℝ) +
          4 * ((d n : ℝ) / (n : ℝ)) + 2 * ((n : ℝ))⁻¹ := by ring
  have hbound : Tendsto
      (fun n : ℕ =>
        Real.log (((n * d n / 2 : ℕ) : ℝ)) / (n : ℝ) +
          4 * ((d n : ℝ) / (n : ℝ)) + 2 * ((n : ℝ))⁻¹)
      atTop (𝓝 0) := by
    convert (hlog.add (by simpa using hdn.const_mul 4)).add
      (by simpa using hinv.const_mul 2) using 1; simp
  have hlow : ∀ᶠ n : ℕ in atTop,
      0 ≤ (((mckayWormaldN1 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    hbound hlow hupper

lemma mckayWormaldN3_plus_one_div_n_tendsto_zero
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    Tendsto
      (fun n : ℕ =>
        ((mckayWormaldN3 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
  have hlog := mckayWormald_log_carrier_div_n_tendsto_zero d hd hdegree
  have hmoment := mckayWormaldTripleMoment_div_n_tendsto_zero d hd hN hdegree
  have hinv : Tendsto
      (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hupper : ∀ᶠ n : ℕ in atTop,
      (((mckayWormaldN3 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ)) ≤
        Real.log (((n * d n / 2 : ℕ) : ℝ)) / (n : ℝ) +
          ((((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
            (((n * d n / 2 : ℕ) : ℝ) ^ 3)) / (n : ℝ)) +
          3 * ((n : ℝ))⁻¹ := by
    filter_upwards [hd, hN, eventually_gt_atTop (0 : ℕ)] with n hdn hNn hn
    have hMnat : 0 < n * d n / 2 := by
      have hn1 : 1 ≤ n := by omega
      have hnd_ge : d n ≤ n * d n := by
        calc
          d n = 1 * d n := by simp
          _ ≤ n * d n := Nat.mul_le_mul_right (d n) hn1
      exact Nat.div_pos (le_trans (by omega) hnd_ge) (by norm_num)
    have hN3 := mckayWormaldN3_cast_le (n := n) (d := d n) hMnat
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
      (((mckayWormaldN3 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ)) ≤
          (Real.log (((n * d n / 2 : ℕ) : ℝ)) +
            (((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
              (((n * d n / 2 : ℕ) : ℝ) ^ 3)) + 3) / (n : ℝ) :=
        div_le_div_of_nonneg_right hN3plus (by positivity)
      _ = Real.log (((n * d n / 2 : ℕ) : ℝ)) / (n : ℝ) +
          ((((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
            (((n * d n / 2 : ℕ) : ℝ) ^ 3)) / (n : ℝ)) +
          3 * ((n : ℝ))⁻¹ := by ring
  have hbound : Tendsto
      (fun n : ℕ =>
        Real.log (((n * d n / 2 : ℕ) : ℝ)) / (n : ℝ) +
          ((((n * d n * (d n - 1) * (d n - 2) : ℕ) : ℝ) ^ 2 /
            (((n * d n / 2 : ℕ) : ℝ) ^ 3)) / (n : ℝ)) +
          3 * ((n : ℝ))⁻¹)
      atTop (𝓝 0) := by
    convert (hlog.add hmoment).add
      (by simpa using hinv.const_mul 3) using 1; simp
  have hlow : ∀ᶠ n : ℕ in atTop,
      0 ≤ (((mckayWormaldN3 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    hbound hlow hupper

lemma mckayWormaldN2_plus_one_div_n_tendsto_zero
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    Tendsto
      (fun n : ℕ =>
        ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
  have hlog := mckayWormald_log_carrier_div_n_tendsto_zero d hd hdegree
  have hsq := mckayWormald_degree_sq_div_n_tendsto_zero d hdegree
  have hinv : Tendsto
      (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hupper : ∀ᶠ n : ℕ in atTop,
      (((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ)) ≤
        Real.log (((n * d n / 2 : ℕ) : ℝ)) / (n : ℝ) +
          2 * ((d n : ℝ) ^ 2 / (n : ℝ)) + 2 * ((n : ℝ))⁻¹ := by
    filter_upwards [hd, eventually_gt_atTop (0 : ℕ)] with n hdn hn
    have hMnat : 0 < n * d n / 2 := by
      have hprod : 1 * 4 ≤ n * d n := Nat.mul_le_mul hn hdn
      exact Nat.div_pos (by omega) (by norm_num)
    have hN2 := mckayWormaldN2_cast_le (n := n) (d := d n) hMnat
    have hN2plus :
        (((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ)) ≤
          Real.log (((n * d n / 2 : ℕ) : ℝ)) +
            2 * (d n : ℝ) ^ 2 + 2 := by
      calc
        (((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ)) =
            (mckayWormaldN2 n (d n) : ℝ) + 1 := by
              rw [Nat.cast_add, Nat.cast_one]
        _ ≤ (Real.log (((n * d n / 2 : ℕ) : ℝ)) + 1 +
            2 * (d n : ℝ) ^ 2) + 1 := by
          simpa using (add_le_add_right hN2 (1 : ℝ))
        _ = Real.log (((n * d n / 2 : ℕ) : ℝ)) +
            2 * (d n : ℝ) ^ 2 + 2 := by ring
    calc
      (((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ)) ≤
          (Real.log (((n * d n / 2 : ℕ) : ℝ)) +
            2 * (d n : ℝ) ^ 2 + 2) / (n : ℝ) :=
        div_le_div_of_nonneg_right hN2plus (by positivity)
      _ = Real.log (((n * d n / 2 : ℕ) : ℝ)) / (n : ℝ) +
          2 * ((d n : ℝ) ^ 2 / (n : ℝ)) + 2 * ((n : ℝ))⁻¹ := by ring
  have hbound : Tendsto
      (fun n : ℕ =>
        Real.log (((n * d n / 2 : ℕ) : ℝ)) / (n : ℝ) +
          2 * ((d n : ℝ) ^ 2 / (n : ℝ)) + 2 * ((n : ℝ))⁻¹)
      atTop (𝓝 0) := by
    convert (hlog.add (by simpa using hsq.const_mul 2)).add
      (by simpa using hinv.const_mul 2) using 1; simp
  have hlow : ∀ᶠ n : ℕ in atTop,
      0 ≤ (((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    hbound hlow hupper

/-- If `4 ≤ d`, `n d` is even and `d = o(√n)`, then eventually
`200 (N₁ + N₂ + N₃ + d + 1) ≤ n`; this is the carrier condition used by the reverse-incidence
rectangle theorem. -/
theorem mckayWormaldSelectors_eventually_carrier_scale
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      200 * (mckayWormaldN1 n (d n) + mckayWormaldN2 n (d n) +
        mckayWormaldN3 n (d n) + d n + 1) ≤ n := by
  have h1 := mckayWormaldN1_plus_one_div_n_tendsto_zero d hd hdegree
  have h2 := mckayWormaldN2_plus_one_div_n_tendsto_zero d hd hdegree
  have h3 := mckayWormaldN3_plus_one_div_n_tendsto_zero d hd hN hdegree
  have hdn : Tendsto
      (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    mckayWormald_degree_div_n_tendsto_zero d hdegree
  have hinv : Tendsto
      (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  let A : ℕ → ℕ := fun n =>
    (mckayWormaldN1 n (d n) + 1) +
      (mckayWormaldN2 n (d n) + 1) +
      (mckayWormaldN3 n (d n) + 1) + d n + 1
  have hsum : Tendsto
      (fun n : ℕ => ((A n : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
    have hsum' : Tendsto
        (fun n : ℕ =>
          ((mckayWormaldN1 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ) +
            ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ) +
            ((mckayWormaldN3 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ) +
            (d n : ℝ) / (n : ℝ) + ((n : ℝ))⁻¹)
        atTop (𝓝 0) := by
      convert (((h1.add h2).add h3).add hdn).add hinv using 1; simp
    apply hsum'.congr'
    filter_upwards [] with n
    dsimp [A]
    push_cast
    ring
  have hsmall : ∀ᶠ n : ℕ in atTop,
      ((A n : ℕ) : ℝ) / (n : ℝ) < (1 / 200 : ℝ) :=
    (tendsto_order.1 hsum).2 _ (by norm_num)
  filter_upwards [hsmall, eventually_gt_atTop (0 : ℕ)] with n hs hn
  have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hreal := (div_lt_iff₀ hnreal).mp hs
  have hreal' : (200 : ℝ) * (A n : ℝ) < (n : ℝ) := by
    nlinarith
  have hnatA : 200 * A n < n := by exact_mod_cast hreal'
  dsimp [A] at hnatA
  omega

end
end
end Games.FeigeKilian
