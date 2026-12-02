import Games.FeigeKilian.McKayWormald.Loops.Probability
import Games.FeigeKilian.McKayWormald.Selectors.Cutoffs

/-!
# McKay--Wormald: the loop tail at the cutoff `N₁`

In McKay--Wormald (*Asymptotic enumeration by degree sequence of graphs with degrees
`o(n^(1/2))`*, Lemma 3.2), pairings with more than `N₁` loops are discarded, where the cutoff
`N₁ = max(⌈log M⌉, 4(d - 1))` grows with `n`. This file shows that for `4 ≤ d = o(√n)` with `nd`
even, `n d · P(N₁ + 1 loops) → 0`. It combines the factorial loop-family estimate
`loopFamilyPairingProbability_le_factorial_regular_residual_scale`, which keeps the denominator
`M - r` with `M = nd/2`, with the fact that `N₁ / M → 0`, and a Stirling-type bound on
`x^r / r!`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open Asymptotics
open scoped Topology

/-- A Stirling-type bound: `x^r / r! ≤ (e x / r)^r` for `r > 0` and `x ≥ 0`. -/
lemma factorial_div_pow_le_exp_scaled_pow {r : ℕ} {x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    x ^ r / (r.factorial : ℝ) ≤ (Real.exp 1 * x / (r : ℝ)) ^ r := by
  have hinside : (1 : ℝ) ≤ 2 * Real.pi * (r : ℝ) := by
    have hrreal : (1 : ℝ) ≤ (r : ℝ) :=
      by exact_mod_cast (show 1 ≤ r by omega)
    nlinarith [Real.pi_gt_three]
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (r : ℝ)) :=
    Real.one_le_sqrt.mpr hinside
  have hpow : 0 ≤ ((r : ℝ) / Real.exp 1) ^ r := by positivity
  have hfac : ((r : ℝ) / Real.exp 1) ^ r ≤ (r.factorial : ℝ) := by
    simpa using (mul_le_mul_of_nonneg_right hsqrt hpow).trans
      (Stirling.le_factorial_stirling r)
  have hrreal : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrreal
  have hident :
      Real.exp 1 * x / (r : ℝ) * ((r : ℝ) / Real.exp 1) = x := by
    field_simp [hrne]
  have hnum : x ^ r ≤
      ((Real.exp 1 * x / (r : ℝ)) ^ r) * ((r : ℝ) / Real.exp 1) ^ r := by
    calc
      x ^ r = (Real.exp 1 * x / (r : ℝ) *
          ((r : ℝ) / Real.exp 1)) ^ r := by rw [hident]
      _ ≤ ((Real.exp 1 * x / (r : ℝ)) ^ r) *
          ((r : ℝ) / Real.exp 1) ^ r := by
        exact le_of_eq (by rw [mul_pow])
  have hright : 0 < (r.factorial : ℝ) := by positivity
  apply (div_le_iff₀ hright).2
  calc
    x ^ r ≤
        ((Real.exp 1 * x / (r : ℝ)) ^ r) * ((r : ℝ) / Real.exp 1) ^ r := hnum
    _ ≤ ((Real.exp 1 * x / (r : ℝ)) ^ r) * (r.factorial : ℝ) :=
      mul_le_mul_of_nonneg_left hfac (by positivity)

/-- For `4 ≤ d = o(√n)` with `nd` even, `n d` times the probability that a random `d`-regular
pairing contains `N₁ + 1` loops at distinct ports tends to `0`. -/
theorem loopFamilyPairingProbability_mckayWormaldN1_mul_carrier_tendsto_zero
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    Tendsto
      (fun n : ℕ =>
        ((n * d n : ℕ) : ℝ) *
          loopFamilyPairingProbability n (d n)
            (mckayWormaldN1 n (d n) + 1))
      atTop (𝓝 0) := by
  let M : ℕ → ℝ := fun n => ((n * d n / 2 : ℕ) : ℝ)
  let R : ℕ → ℕ := fun n => mckayWormaldN1 n (d n) + 1
  let X : ℕ → ℝ := fun n =>
    (((d n : ℝ) - 1) / 2) /
      (1 - (R n : ℝ) / M n)
  have hM : Tendsto M atTop atTop := by
    dsimp [M]
    exact mckayWormald_halfCarrier_tendsto_atTop d hd hN
  have hratioM : Tendsto (fun n : ℕ => (R n : ℝ) / M n) atTop (𝓝 0) := by
    simpa [R, M] using
      (mckayWormaldN1_div_halfCarrier_tendsto_zero d hd hN hdegree)
  have hlog_atTop : Tendsto (fun n : ℕ => Real.log (M n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hM
  have hRlog : ∀ᶠ n : ℕ in atTop,
      Real.log (M n) ≤ (R n : ℝ) := by
    filter_upwards [] with n
    have hceil : Real.log (M n) ≤ (Nat.ceil (Real.log (M n)) : ℝ) :=
      Nat.le_ceil _
    have hmax :
        (Nat.ceil (Real.log (M n)) : ℝ) ≤
          (mckayWormaldN1 n (d n) : ℝ) := by
      dsimp [R, mckayWormaldN1]
      rw [Nat.cast_max]
      exact le_max_left _ _
    have hplus : (mckayWormaldN1 n (d n) : ℝ) ≤ (R n : ℝ) := by
      dsimp [R]
      norm_num [Nat.cast_add]
    exact hceil.trans (hmax.trans hplus)
  have hR : Tendsto R atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro k
    filter_upwards [hlog_atTop.eventually_ge_atTop (k : ℝ), hRlog] with n hkn hlogn
    exact_mod_cast hkn.trans hlogn
  have hRdegree : ∀ᶠ n : ℕ in atTop, 4 * (d n - 1) ≤ R n := by
    filter_upwards [] with n
    have hmax : 4 * (d n - 1) ≤ mckayWormaldN1 n (d n) := by
      dsimp [mckayWormaldN1]
      exact Nat.le_max_right _ _
    dsimp [R]
    omega
  have hMpos : ∀ᶠ n : ℕ in atTop, 0 < M n := by
    filter_upwards [hd, eventually_ge_atTop (1 : ℕ)] with n hdn hn
    dsimp [M]
    have hprod : 1 * 4 ≤ n * d n := Nat.mul_le_mul hn hdn
    exact_mod_cast (Nat.div_pos (by omega) (by norm_num : (0 : ℕ) < 2))
  have hsmall_lt : ∀ᶠ n : ℕ in atTop,
      (R n : ℝ) / M n < (1 / 100 : ℝ) :=
    (tendsto_order.1 hratioM).2 _ (by norm_num)
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (R n : ℝ) / M n ≤ (1 / 100 : ℝ) :=
    hsmall_lt.mono fun n hn => hn.le
  have hcount : ∀ᶠ n : ℕ in atTop, 4 * R n ≤ n * d n := by
    filter_upwards [hsmall, hMpos] with n hs hm
    have hreal : (100 : ℝ) * (R n : ℝ) ≤ M n := by
      have hdiv := (div_le_iff₀ hm).mp hs
      nlinarith
    have hnatM : 100 * R n ≤ n * d n / 2 := by
      dsimp [M] at hreal
      exact_mod_cast hreal
    omega
  have hXle : ∀ᶠ n : ℕ in atTop,
      X n ≤ (25 / 198 : ℝ) * (R n : ℝ) := by
    filter_upwards [hsmall, hRdegree, hMpos, hd] with n hs hdeg hm hdn
    have hdenpos : 0 < 1 - (R n : ℝ) / M n := by
      nlinarith
    have hden : (99 / 100 : ℝ) ≤ 1 - (R n : ℝ) / M n := by
      nlinarith
    have hinv0 :
        1 / (1 - (R n : ℝ) / M n) ≤ 1 / (99 / 100 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) hden
    have hinv : (1 - (R n : ℝ) / M n)⁻¹ ≤ (100 / 99 : ℝ) := by
      norm_num at hinv0 ⊢
      exact hinv0
    have hRdegreeR : (4 : ℝ) * ((d n - 1 : ℕ) : ℝ) ≤ (R n : ℝ) := by
      exact_mod_cast hdeg
    have hdm : ((d n - 1 : ℕ) : ℝ) = (d n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [hdm] at hRdegreeR
    have hdegreeR : ((d n : ℝ) - 1) / 2 ≤ (R n : ℝ) / 8 := by
      linarith
    have hnonneg : 0 ≤ ((d n : ℝ) - 1) / 2 := by
      have hdn' : (4 : ℝ) ≤ (d n : ℝ) := by exact_mod_cast hdn
      linarith
    dsimp [X]
    rw [div_eq_mul_inv]
    calc
      ((d n : ℝ) - 1) / 2 * (1 - (R n : ℝ) / M n)⁻¹ ≤
          (R n : ℝ) / 8 * (1 - (R n : ℝ) / M n)⁻¹ :=
        mul_le_mul_of_nonneg_right hdegreeR (inv_nonneg.mpr hdenpos.le)
      _ ≤ (R n : ℝ) / 8 * (100 / 99 : ℝ) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (25 / 198 : ℝ) * (R n : ℝ) := by ring
  have hscale : ∀ᶠ n : ℕ in atTop,
      Real.exp 1 * X n / (R n : ℝ) ≤ (7 / 20 : ℝ) := by
    filter_upwards [hXle] with n hx
    have hrreal : 0 < (R n : ℝ) := by
      exact_mod_cast (show 0 < R n by
        dsimp [R]
        omega)
    have hmul :
        Real.exp 1 * X n ≤ Real.exp 1 * ((25 / 198 : ℝ) * (R n : ℝ)) :=
      mul_le_mul_of_nonneg_left hx (le_of_lt (Real.exp_pos 1))
    apply (div_le_iff₀ hrreal).2
    calc
      Real.exp 1 * X n ≤
          Real.exp 1 * ((25 / 198 : ℝ) * (R n : ℝ)) := hmul
      _ ≤ (7 / 20 : ℝ) * (R n : ℝ) := by
        nlinarith [Real.exp_one_lt_d9]
  have hprob : ∀ᶠ n : ℕ in atTop,
      loopFamilyPairingProbability n (d n) (R n) ≤ (7 / 20 : ℝ) ^ (R n) := by
    filter_upwards [hN, hd, hcount, hscale, hMpos, hsmall,
        eventually_ge_atTop (4 : ℕ)] with
      n hpar hdn hcnt hsc hm hs hn4
    have hnpos : 0 < n := by omega
    have hlarge : 16 ≤ n * d n := by
      have hprod := Nat.mul_le_mul hn4 hdn
      norm_num at hprod ⊢
      exact hprod
    have hrpos : 0 < R n := by
      dsimp [R]
      omega
    have hbase :=
      loopFamilyPairingProbability_le_factorial_regular_residual_scale
        (n := n) (d := d n) (r := R n) hpar hnpos hlarge hcnt
    have hdenpos : 0 < 1 - (R n : ℝ) / M n := by
      nlinarith
    have hdn' : (4 : ℝ) ≤ (d n : ℝ) := by exact_mod_cast hdn
    have hnum_nonneg : 0 ≤ ((d n : ℝ) - 1) / 2 := by
      linarith
    have hXpos : 0 ≤ X n := by
      dsimp [X]
      rw [div_eq_mul_inv]
      exact mul_nonneg hnum_nonneg (inv_nonneg.mpr hdenpos.le)
    have htail0 := factorial_div_pow_le_exp_scaled_pow
      (r := R n) (x := X n) hrpos hXpos
    have htail : X n ^ R n / ((R n).factorial : ℝ) ≤
        (7 / 20 : ℝ) ^ (R n) := by
      exact htail0.trans (pow_le_pow_left₀ (by positivity) hsc (R n))
    simpa [X, M, R] using hbase.trans htail
  have hgeom : Tendsto
      (fun n : ℕ => M n * (7 / 20 : ℝ) ^ (R n)) atTop (𝓝 0) := by
    have hMexp : ∀ᶠ n : ℕ in atTop, M n ≤ (Real.exp 1) ^ (R n) := by
      filter_upwards [hRlog] with n hlogn
      have hexp : M n ≤ Real.exp (R n : ℝ) :=
        Real.le_exp_of_log_le hlogn
      have hexp' : Real.exp (R n : ℝ) = Real.exp 1 ^ (R n) :=
        (Real.exp_one_pow (R n)).symm
      exact hexp.trans_eq hexp'
    have hbound : ∀ᶠ n : ℕ in atTop,
        M n * (7 / 20 : ℝ) ^ (R n) ≤
          (Real.exp 1 * (7 / 20 : ℝ)) ^ (R n) := by
      filter_upwards [hMexp] with n hn
      calc
        M n * (7 / 20 : ℝ) ^ (R n) ≤
            (Real.exp 1) ^ (R n) * (7 / 20 : ℝ) ^ (R n) :=
          mul_le_mul_of_nonneg_right hn (by positivity)
        _ = (Real.exp 1 * (7 / 20 : ℝ)) ^ (R n) := by
          rw [← mul_pow]
    have hbase_lt : Real.exp 1 * (7 / 20 : ℝ) < 1 := by
      nlinarith [Real.exp_one_lt_d9]
    have hgeom' : Tendsto
        (fun n : ℕ => (Real.exp 1 * (7 / 20 : ℝ)) ^ (R n))
        atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hbase_lt).comp hR
    have hlow : ∀ᶠ n : ℕ in atTop,
        0 ≤ M n * (7 / 20 : ℝ) ^ (R n) := by
      filter_upwards [] with n
      dsimp [M]
      positivity
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      hgeom' hlow hbound
  have hcarrier : Tendsto
      (fun n : ℕ => ((n * d n : ℕ) : ℝ) * (7 / 20 : ℝ) ^ (R n))
      atTop (𝓝 0) := by
    have hscaled : Tendsto
        (fun n : ℕ => 2 * (M n * (7 / 20 : ℝ) ^ (R n))) atTop (𝓝 0) := by
      simpa using hgeom.const_mul (2 : ℝ)
    have heq : (fun n : ℕ =>
        2 * (M n * (7 / 20 : ℝ) ^ (R n))) =ᶠ[atTop]
        (fun n : ℕ =>
          ((n * d n : ℕ) : ℝ) * (7 / 20 : ℝ) ^ (R n)) := by
      filter_upwards [hN] with n hpar
      dsimp [M]
      rw [Nat.cast_div hpar (by norm_num : (2 : ℝ) ≠ 0)]
      push_cast
      ring
    exact hscaled.congr' heq
  have hupper : ∀ᶠ n : ℕ in atTop,
      ((n * d n : ℕ) : ℝ) *
          loopFamilyPairingProbability n (d n) (R n) ≤
        ((n * d n : ℕ) : ℝ) * (7 / 20 : ℝ) ^ (R n) := by
    filter_upwards [hprob] with n hp
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have hlower : ∀ᶠ n : ℕ in atTop,
      0 ≤ ((n * d n : ℕ) : ℝ) *
        loopFamilyPairingProbability n (d n) (R n) := by
    filter_upwards [] with n
    unfold loopFamilyPairingProbability
    positivity
  have hfamily : Tendsto
      (fun n : ℕ =>
        ((n * d n : ℕ) : ℝ) *
          loopFamilyPairingProbability n (d n) (R n))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      hcarrier hlower hupper
  simpa [R] using hfamily

end
end
end Games.FeigeKilian
