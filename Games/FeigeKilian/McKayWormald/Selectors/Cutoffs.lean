import Games.FeigeKilian.McKayWormald.TripleLinks.N3Scale

/-!
# The regular `N₁` and `N₂` cutoffs in McKay--Wormald

For a regular configuration model, the moment ratios in McKay--Wormald's Lemma 3.2 specialize to
`M₂ / M₁ = d - 1`.  Thus the first two selectors can be written as

```text
N₁ = max(ceil(log M), 4*(d-1))
N₂ = max(ceil(log M), 2*(d-1)^2),
```

where `M = n*d/2`.  This file proves the resulting normalized cutoff bounds: under `d = o(√n)`,
`(N₁ + 1) / M → 0` and `(N₂ + 1) / M → 0`.  These are the size bounds needed by the switching
truncation; this file does not prove the corresponding tail probability estimates.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open Asymptotics
open scoped Topology

/-- The regular specialization of McKay--Wormald's `N₁` selector, the cutoff for the number of
loops: `max(⌈log M⌉, 4 (d - 1))` with `M = n d / 2`. -/
def mckayWormaldN1 (n d : ℕ) : ℕ :=
  max (Nat.ceil (Real.log (((n * d / 2 : ℕ) : ℝ)))) (4 * (d - 1))

/-- The regular specialization of McKay--Wormald's `N₂` selector, the cutoff for the number of
double links: `max(⌈log M⌉, 2 (d - 1)²)` with `M = n d / 2`. -/
def mckayWormaldN2 (n d : ℕ) : ℕ :=
  max (Nat.ceil (Real.log (((n * d / 2 : ℕ) : ℝ)))) (2 * (d - 1) ^ 2)

/-- The first selector is bounded by the logarithmic term and its regular moment term. -/
lemma mckayWormaldN1_cast_le {n d : ℕ} (hM : 0 < n * d / 2) :
    (mckayWormaldN1 n d : ℝ) ≤
      Real.log (((n * d / 2 : ℕ) : ℝ)) + 1 + 4 * (d : ℝ) := by
  have hlog : 0 ≤ Real.log (((n * d / 2 : ℕ) : ℝ)) := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ n * d / 2 by omega)
  have hceil :
      (Nat.ceil (Real.log (((n * d / 2 : ℕ) : ℝ))) : ℝ) ≤
        Real.log (((n * d / 2 : ℕ) : ℝ)) + 1 :=
    (Nat.ceil_lt_add_one hlog).le
  have hdegree : ((4 * (d - 1) : ℕ) : ℝ) ≤ 4 * (d : ℝ) := by
    exact_mod_cast (show 4 * (d - 1) ≤ 4 * d by omega)
  have hceil' :
      (Nat.ceil (Real.log (((n * d / 2 : ℕ) : ℝ))) : ℝ) ≤
        Real.log (((n * d / 2 : ℕ) : ℝ)) + 1 + 4 * (d : ℝ) := by
    linarith
  have hdegree' :
      ((4 * (d - 1) : ℕ) : ℝ) ≤
        Real.log (((n * d / 2 : ℕ) : ℝ)) + 1 + 4 * (d : ℝ) :=
    hdegree.trans (by linarith)
  dsimp [mckayWormaldN1]
  rw [Nat.cast_max]
  exact max_le hceil' hdegree'

/-- The second selector is bounded by the logarithmic term and its regular moment term. -/
lemma mckayWormaldN2_cast_le {n d : ℕ} (hM : 0 < n * d / 2) :
    (mckayWormaldN2 n d : ℝ) ≤
      Real.log (((n * d / 2 : ℕ) : ℝ)) + 1 + 2 * (d : ℝ) ^ 2 := by
  have hlog : 0 ≤ Real.log (((n * d / 2 : ℕ) : ℝ)) := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ n * d / 2 by omega)
  have hceil :
      (Nat.ceil (Real.log (((n * d / 2 : ℕ) : ℝ))) : ℝ) ≤
        Real.log (((n * d / 2 : ℕ) : ℝ)) + 1 :=
    (Nat.ceil_lt_add_one hlog).le
  have hdegree : ((2 * (d - 1) ^ 2 : ℕ) : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by
    exact_mod_cast (show 2 * (d - 1) ^ 2 ≤ 2 * d ^ 2 by
      nlinarith [Nat.sub_le d 1])
  have hceil' :
      (Nat.ceil (Real.log (((n * d / 2 : ℕ) : ℝ))) : ℝ) ≤
        Real.log (((n * d / 2 : ℕ) : ℝ)) + 1 + 2 * (d : ℝ) ^ 2 := by
    linarith
  have hdegree' :
      ((2 * (d - 1) ^ 2 : ℕ) : ℝ) ≤
        Real.log (((n * d / 2 : ℕ) : ℝ)) + 1 + 2 * (d : ℝ) ^ 2 :=
    hdegree.trans (by linarith)
  dsimp [mckayWormaldN2]
  rw [Nat.cast_max]
  exact max_le hceil' hdegree'

/-- The hypothesis `d = o(√n)` also gives the weaker ratio `d / n → 0`. -/
lemma mckayWormald_degree_div_n_tendsto_zero
    (d : ℕ → ℕ)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    Tendsto (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hratio : Tendsto
      (fun n : ℕ => (d n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    simpa using hdegree.tendsto_div_nhds_zero
  have hsqrt : Tendsto
      (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop := by
    exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinvsqrt : Tendsto
      (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp hsqrt
  have hprod : Tendsto
      (fun n : ℕ =>
        ((d n : ℝ) / Real.sqrt (n : ℝ)) *
          (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using hratio.mul hinvsqrt
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hsquare : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) :=
    Real.sq_sqrt hn0
  field_simp [ne_of_gt (Real.sqrt_pos.2
    (show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn))]
  nlinarith

/-- The logarithmic part of each cutoff is negligible relative to the half-carrier:
`log M / M → 0`. -/
lemma mckayWormald_log_div_halfCarrier_tendsto_zero
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n) :
    Tendsto
      (fun n : ℕ =>
        Real.log (((n * d n / 2 : ℕ) : ℝ)) /
          ((n * d n / 2 : ℕ) : ℝ))
      atTop (𝓝 0) := by
  have hM := mckayWormald_halfCarrier_tendsto_atTop d hd hN
  have hlittle :
      (fun n : ℕ => Real.log (((n * d n / 2 : ℕ) : ℝ))) =o[atTop]
        (fun n : ℕ => ((n * d n / 2 : ℕ) : ℝ)) := by
    simpa [Function.comp_def] using
      (Real.isLittleO_log_id_atTop.comp_tendsto hM)
  exact hlittle.tendsto_div_nhds_zero

/-- Under `4 ≤ d`, `n d` even and `d = o(√n)`, the first selector is negligible:
`(N₁ + 1) / M → 0` with `M = n d / 2`. -/
theorem mckayWormaldN1_div_halfCarrier_tendsto_zero
    (d : ℕ → ℕ) (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    Tendsto
      (fun n : ℕ =>
        (((mckayWormaldN1 n (d n) + 1 : ℕ) : ℝ) /
          ((n * d n / 2 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
  have hM := mckayWormald_halfCarrier_tendsto_atTop d hd hN
  have hlogratio := mckayWormald_log_div_halfCarrier_tendsto_zero d hd hN
  have hdegree_n := mckayWormald_degree_div_n_tendsto_zero d hdegree
  have hinv : Tendsto
      (fun n : ℕ => (((n * d n / 2 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp hM
  have htwo_over_M : Tendsto
      (fun n : ℕ => (2 : ℝ) / ((n * d n / 2 : ℕ) : ℝ))
      atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul 2
  have htwo_over_n : Tendsto
      (fun n : ℕ => (2 : ℝ) * ((n : ℝ))⁻¹) atTop (𝓝 0) := by
    have hinv_n : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using hinv_n.const_mul 2
  have hdm : Tendsto
      (fun n : ℕ => (d n : ℝ) /
        ((n * d n / 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    apply htwo_over_n.congr'
    filter_upwards [hd, hN, eventually_gt_atTop (0 : ℕ)] with n hdn hNn hn
    have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hdreal : (0 : ℝ) < (d n : ℝ) := by
      exact_mod_cast (show 0 < d n by omega)
    rw [Nat.cast_div hNn (by norm_num : (2 : ℝ) ≠ 0)]
    push_cast
    field_simp [ne_of_gt hnreal, ne_of_gt hdreal]
  have hfour_dm : Tendsto
      (fun n : ℕ => (4 : ℝ) * ((d n : ℝ) /
        ((n * d n / 2 : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa using hdm.const_mul 4
  have hbound : Tendsto
      (fun n : ℕ =>
        Real.log (((n * d n / 2 : ℕ) : ℝ)) /
            ((n * d n / 2 : ℕ) : ℝ) +
          (4 : ℝ) * ((d n : ℝ) / ((n * d n / 2 : ℕ) : ℝ)) +
          (2 : ℝ) / ((n * d n / 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa using (hlogratio.add hfour_dm).add htwo_over_M
  have hupper : ∀ᶠ n : ℕ in atTop,
      (((mckayWormaldN1 n (d n) + 1 : ℕ) : ℝ) /
          ((n * d n / 2 : ℕ) : ℝ)) ≤
        Real.log (((n * d n / 2 : ℕ) : ℝ)) /
            ((n * d n / 2 : ℕ) : ℝ) +
          (4 : ℝ) * ((d n : ℝ) / ((n * d n / 2 : ℕ) : ℝ)) +
          (2 : ℝ) / ((n * d n / 2 : ℕ) : ℝ) := by
    filter_upwards [hd, hN, eventually_gt_atTop (0 : ℕ)] with n hdn hNn hn
    have hmnat : 0 < n * d n / 2 := by
      have hprod : 1 * 4 ≤ n * d n := Nat.mul_le_mul hn hdn
      exact Nat.div_pos (by omega) (by norm_num)
    have hmpos : 0 < ((n * d n / 2 : ℕ) : ℝ) := by exact_mod_cast hmnat
    have hN1 := mckayWormaldN1_cast_le (n := n) (d := d n) hmnat
    have hN1plus :
        (((mckayWormaldN1 n (d n) + 1 : ℕ) : ℝ)) ≤
          Real.log (((n * d n / 2 : ℕ) : ℝ)) + 4 * (d n : ℝ) + 2 := by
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
      (((mckayWormaldN1 n (d n) + 1 : ℕ) : ℝ) /
          ((n * d n / 2 : ℕ) : ℝ)) ≤
          (Real.log (((n * d n / 2 : ℕ) : ℝ)) +
            4 * (d n : ℝ) + 2) /
            ((n * d n / 2 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hN1plus (le_of_lt hmpos)
      _ = Real.log (((n * d n / 2 : ℕ) : ℝ)) /
            ((n * d n / 2 : ℕ) : ℝ) +
          (4 : ℝ) * ((d n : ℝ) / ((n * d n / 2 : ℕ) : ℝ)) +
          (2 : ℝ) / ((n * d n / 2 : ℕ) : ℝ) := by ring
  have hlow : ∀ᶠ n : ℕ in atTop,
      0 ≤ (((mckayWormaldN1 n (d n) + 1 : ℕ) : ℝ) /
        ((n * d n / 2 : ℕ) : ℝ)) := by
    filter_upwards [] with n
    positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    hbound hlow hupper

/-- Under the same hypotheses, `(N₂ + 1) / M → 0`. -/
theorem mckayWormaldN2_div_halfCarrier_tendsto_zero
    (d : ℕ → ℕ) (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    Tendsto
      (fun n : ℕ =>
        (((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) /
          ((n * d n / 2 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
  have hM := mckayWormald_halfCarrier_tendsto_atTop d hd hN
  have hlogratio := mckayWormald_log_div_halfCarrier_tendsto_zero d hd hN
  have hdegree_n := mckayWormald_degree_div_n_tendsto_zero d hdegree
  have hinv : Tendsto
      (fun n : ℕ => (((n * d n / 2 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp hM
  have htwo_over_M : Tendsto
      (fun n : ℕ => (2 : ℝ) / ((n * d n / 2 : ℕ) : ℝ))
      atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul 2
  have htwo_d_over_n : Tendsto
      (fun n : ℕ => (2 : ℝ) * ((d n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    simpa using hdegree_n.const_mul 2
  have hdm2 : Tendsto
      (fun n : ℕ => ((d n : ℝ) ^ 2) /
        ((n * d n / 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    apply htwo_d_over_n.congr'
    filter_upwards [hd, hN, eventually_gt_atTop (0 : ℕ)] with n hdn hNn hn
    have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hdreal : (0 : ℝ) < (d n : ℝ) := by
      exact_mod_cast (show 0 < d n by omega)
    rw [Nat.cast_div hNn (by norm_num : (2 : ℝ) ≠ 0)]
    push_cast
    field_simp [ne_of_gt hnreal, ne_of_gt hdreal]
  have htwo_d2_over_M : Tendsto
      (fun n : ℕ => (2 : ℝ) * (((d n : ℝ) ^ 2) /
        ((n * d n / 2 : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa using hdm2.const_mul 2
  have hbound : Tendsto
      (fun n : ℕ =>
        Real.log (((n * d n / 2 : ℕ) : ℝ)) /
            ((n * d n / 2 : ℕ) : ℝ) +
          (2 : ℝ) * (((d n : ℝ) ^ 2) /
            ((n * d n / 2 : ℕ) : ℝ)) +
          (2 : ℝ) / ((n * d n / 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa using (hlogratio.add htwo_d2_over_M).add htwo_over_M
  have hupper : ∀ᶠ n : ℕ in atTop,
      (((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) /
          ((n * d n / 2 : ℕ) : ℝ)) ≤
        Real.log (((n * d n / 2 : ℕ) : ℝ)) /
            ((n * d n / 2 : ℕ) : ℝ) +
          (2 : ℝ) * (((d n : ℝ) ^ 2) /
            ((n * d n / 2 : ℕ) : ℝ)) +
          (2 : ℝ) / ((n * d n / 2 : ℕ) : ℝ) := by
    filter_upwards [hd, hN, eventually_gt_atTop (0 : ℕ)] with n hdn hNn hn
    have hmnat : 0 < n * d n / 2 := by
      have hprod : 1 * 4 ≤ n * d n := Nat.mul_le_mul hn hdn
      exact Nat.div_pos (by omega) (by norm_num)
    have hmpos : 0 < ((n * d n / 2 : ℕ) : ℝ) := by exact_mod_cast hmnat
    have hN2 := mckayWormaldN2_cast_le (n := n) (d := d n) hmnat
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
      (((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) /
          ((n * d n / 2 : ℕ) : ℝ)) ≤
          (Real.log (((n * d n / 2 : ℕ) : ℝ)) +
            2 * (d n : ℝ) ^ 2 + 2) /
            ((n * d n / 2 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hN2plus (le_of_lt hmpos)
      _ = Real.log (((n * d n / 2 : ℕ) : ℝ)) /
            ((n * d n / 2 : ℕ) : ℝ) +
          (2 : ℝ) * (((d n : ℝ) ^ 2) /
            ((n * d n / 2 : ℕ) : ℝ)) +
          (2 : ℝ) / ((n * d n / 2 : ℕ) : ℝ) := by ring
  have hlow : ∀ᶠ n : ℕ in atTop,
      0 ≤ (((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) /
        ((n * d n / 2 : ℕ) : ℝ)) := by
    filter_upwards [] with n
    positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    hbound hlow hupper

end
end
end Games.FeigeKilian
