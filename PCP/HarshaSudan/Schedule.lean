import PCP.Verifier.AsymptoticScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Harsha–Sudan, Theorem 2: the randomness schedule bound

The proof of Theorem 2 in Harsha–Sudan, *Small PCPs with low query complexity* (ECCC TR00-061):

> Proof of Theorem 2: The proof is straightforward given the above lemmas. We first apply Lemma 4
> to get a 3-prover MIP for SAT, then apply Lemma 5 twice to get a 6- and then a 9-prover MIP for
> SAT. The answer size in the final stage is poly log log log n. Applying Lemma 6 at this stage we
> obtain a 16-query PCP for SAT; and the total randomness in all stages remains `(3+ε) log n`.

After the two `PCP.HarshaSudan.lemma5_cs` applications the answer size `a` of the final 9-prover
MIP is `poly log log log n`, i.e. `a n ≤ c₂ * (log log log n)^c₃` for some constants `c₂, c₃`.
Lemma 6 adds `O(2^{pa})` extra random bits when it turns this MIP into a PCP verifier. For the
total randomness to keep its leading constant, i.e. for this `O(2^{pa})` term to be absorbed into
the `ε log n` slack, it must be asymptotically negligible: `2^{pa} = o(log n)`. This file proves
that asymptotic estimate, in two forms:

* `pow_two_polyLogLogLog_isLittleO_log` — the `Asymptotics.IsLittleO` statement
  `2^{c*(log log log n)^k} = o(log n)`, for any real `c` and `k` (for `k ≤ 0` the exponent is
  eventually bounded and the claim is easier).
* `exists_schedule_bound` — the `ℕ`-level corollary with an explicit threshold `N`, in the form
  used by the proof of Theorem 2 (`PCP.HarshaSudan.Theorem2`): for `a` bounded by the
  `poly log log log n` schedule, `K * 2^{pa}` is eventually at most `ε` times
  `PCP.logInputSize n`, the binary logarithm of the input size.

## Formalization choices

* **`Real.log (Real.log (Real.log n))` for `log log log n`**, and **`Real.rpow` (`^` on `ℝ`) for
  the `(·)^k`/`(·)^{c₃}` powers**: natural logarithm and real powers throughout, matching
  `PCP.logInputSize` and `PCP.logPowerScale` (module `PCP.Verifier.AsymptoticScale`), which are
  likewise `Real.log`/`Real.rpow`-based. The base of the logarithm does not matter for an `o(·)`
  statement (a base change is a positive constant factor), so natural logarithms are used here
  rather than `Nat.clog 2`, which `PCP.HarshaSudan.AroraSudan` uses for integer bit counts.
* **`PCP.logInputSize`, not `Real.log`, in `exists_schedule_bound`.** The randomness bound
  `(3+ε) log n` of Theorem 2 is stated against `logInputSize` in this library's statements of that
  shape (see `PCP.MRAlmostLinear.Statements`); `exists_schedule_bound` follows that convention.
  `logInputSize n = Real.log (max n 2) / Real.log 2`, i.e. `Real.log n / Real.log 2` once `n ≥ 2`.
* **`(K+1)`, not `K`, as the multiplicative slack.** `exists_schedule_bound`'s conclusion is proved
  by bounding `K * 2^{pa} ≤ (K+1) * 2^{c*(log log log n)^{c₃}}` and then applying the `IsLittleO`
  bound to the single power term; this avoids a case split on `K = 0`, since the `IsLittleO`
  constant `C := ε / ((K+1) * log 2)` is then always defined.
* **`c := p * c₂ + 1`, not `p * c₂`.** The extra `1` leaves room for the coefficient comparison
  (`p * a ≤ p * c₂ * (log log log n)^{c₃} ≤ c * (log log log n)^{c₃}` once the logarithm is at
  least `1`) and keeps the comparison coefficient positive.

## Main results

* `pow_two_polyLogLogLog_isLittleO_log` — `2^{c*(log log log n)^k} = o(log n)`.
* `exists_schedule_bound` — the `ℕ`-level corollary used in the proof of Theorem 2.
-/

namespace PCP.HarshaSudan
section

open Filter Asymptotics

noncomputable section

/-! ## The real-variable exponential domination chain

`(2:ℝ) ^ (c * s ^ k) = o(exp (exp s))` as `s → ∞`, built from the standard "power is little-o of
exp" fact (`isLittleO_rpow_exp_atTop`) via `exp (a - b) → 0` when `a - b → -∞`. -/

/-- `c * s ^ k = o(exp s)` as `s → ∞`: the standard power-vs-exponential domination
(`isLittleO_rpow_exp_atTop`), scaled by the constant `c`. -/
theorem rpow_const_mul_isLittleO_exp (c k : ℝ) :
    (fun s : ℝ => c * s ^ k) =o[atTop] Real.exp :=
  (isLittleO_rpow_exp_atTop k).const_mul_left c

/-- `c * s ^ k - exp s → -∞` as `s → ∞`: since `c * s ^ k = o(exp s)`, eventually
`c * s ^ k ≤ (1/2) * exp s`, and `(1/2) * exp s - exp s = -(1/2) * exp s → -∞`. -/
theorem tendsto_const_mul_rpow_sub_exp_atBot (c k : ℝ) :
    Tendsto (fun s : ℝ => c * s ^ k - Real.exp s) atTop atBot := by
  have hbound : ∀ᶠ s : ℝ in atTop, c * s ^ k - Real.exp s ≤ -((1 / 2) * Real.exp s) := by
    filter_upwards [(rpow_const_mul_isLittleO_exp c k).bound (show (0 : ℝ) < 1 / 2 by norm_num)]
      with s hs
    have hs' : |c * s ^ k| ≤ (1 / 2) * Real.exp s := by
      rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos s)] at hs
    linarith [le_abs_self (c * s ^ k)]
  have hneg : Tendsto (fun s : ℝ => -((1 / 2) * Real.exp s)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp
      (Filter.Tendsto.const_mul_atTop' (show (0 : ℝ) < 1 / 2 by norm_num) Real.tendsto_exp_atTop)
  exact Filter.tendsto_atBot_mono' atTop hbound hneg

/-- `exp (c * s ^ k) = o (exp (exp s))` as `s → ∞`. -/
theorem isLittleO_exp_const_mul_rpow_exp_exp (c k : ℝ) :
    (fun s : ℝ => Real.exp (c * s ^ k)) =o[atTop] (fun s : ℝ => Real.exp (Real.exp s)) := by
  have hne : ∀ s : ℝ, Real.exp (Real.exp s) = 0 → Real.exp (c * s ^ k) = 0 :=
    fun s hs => absurd hs (Real.exp_pos _).ne'
  rw [isLittleO_iff_tendsto hne]
  have hlim : Tendsto (fun s : ℝ => Real.exp (c * s ^ k - Real.exp s)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_const_mul_rpow_sub_exp_atBot c k)
  simpa [Real.exp_sub] using hlim

/-- `2 ^ (c * s ^ k) = o (exp (exp s))` as `s → ∞`: the multiplicative-base form of
`isLittleO_exp_const_mul_rpow_exp_exp`, via `2 ^ x = exp (log 2 * x)`. -/
theorem isLittleO_two_rpow_exp_exp (c k : ℝ) :
    (fun s : ℝ => (2 : ℝ) ^ (c * s ^ k)) =o[atTop] (fun s : ℝ => Real.exp (Real.exp s)) := by
  have heq : ∀ s : ℝ, (2 : ℝ) ^ (c * s ^ k) = Real.exp ((Real.log 2 * c) * s ^ k) := by
    intro s
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  simp only [heq]
  exact isLittleO_exp_const_mul_rpow_exp_exp (Real.log 2 * c) k

/-! ## Undoing the iterated logarithm -/

/-- `log ∘ log ∘ log → ∞` as the real argument `→ ∞`. -/
theorem logloglog_tendsto_atTop :
    Tendsto (fun s : ℝ => Real.log (Real.log (Real.log s))) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)

/-- Eventually (for `t` large), `exp (exp (log (log (log t)))) = log t`: the iterated logarithm
inverts back via two applications of `exp (log x) = x`. -/
theorem log_eq_exp_exp_logloglog_eventually :
    (fun t : ℝ => Real.exp (Real.exp (Real.log (Real.log (Real.log t))))) =ᶠ[atTop] Real.log := by
  have h : ∀ᶠ t : ℝ in atTop, 1 < Real.log t := Real.tendsto_log_atTop.eventually_gt_atTop 1
  filter_upwards [h] with t ht
  have ha : 0 < Real.log t := lt_trans one_pos ht
  have hb : 0 < Real.log (Real.log t) := Real.log_pos ht
  rw [Real.exp_log hb, Real.exp_log ha]

/-- The real-variable form: `2 ^ (c * (log log log t) ^ k) = o (log t)` as `t → ∞`. -/
theorem isLittleO_two_rpow_logloglog_log_real (c k : ℝ) :
    (fun t : ℝ => (2 : ℝ) ^ (c * Real.log (Real.log (Real.log t)) ^ k)) =o[atTop] Real.log := by
  have hcomp := (isLittleO_two_rpow_exp_exp c k).comp_tendsto logloglog_tendsto_atTop
  exact hcomp.congr' (Filter.EventuallyEq.rfl) log_eq_exp_exp_logloglog_eventually

/-- **`2^{(log log log n)^{O(1)}} = o(log n)`.**  Consequence of `isLittleO_rpow_exp_atTop`
("exponentials beat powers") composed through the iterated logarithm; see the module docstring for
why this is the asymptotic content behind the randomness claim in the proof of Theorem 2. -/
theorem pow_two_polyLogLogLog_isLittleO_log (c k : ℝ) :
    (fun n : ℕ => (2 : ℝ) ^ (c * Real.log (Real.log (Real.log n)) ^ k)) =o[atTop]
      (fun n : ℕ => Real.log n) :=
  (isLittleO_two_rpow_logloglog_log_real c k).comp_tendsto tendsto_natCast_atTop_atTop

/-- `log ∘ log ∘ log ∘ Nat.cast → ∞` as `n → ∞`, the `ℕ`-indexed form of
`logloglog_tendsto_atTop`. -/
theorem logloglog_nat_tendsto_atTop :
    Tendsto (fun n : ℕ => Real.log (Real.log (Real.log n))) atTop atTop :=
  logloglog_tendsto_atTop.comp tendsto_natCast_atTop_atTop

/-! ## The `ℕ`-level corollary used in the proof of Theorem 2 -/

/-- **`ℕ`-level randomness schedule bound.**  For all `p, K, c₂, c₃` and `ε > 0` there is `N`
such that for `n ≥ N`, every answer size `a ≤ c₂ * (log log log n)^{c₃}` satisfies
`K * 2^{pa} ≤ ε * PCP.logInputSize n`.  The hypothesis on `a` is the answer size left by Lemma 4
followed by two applications of `PCP.HarshaSudan.lemma5_cs`; the conclusion absorbs Lemma 6's
`O(2^{pa})` extra random bits into the `ε log n` slack in the proof of Theorem 2. -/
theorem exists_schedule_bound (p K c₂ c₃ : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, n ≥ N → ∀ a : ℕ,
      (a : ℝ) ≤ (c₂ : ℝ) * Real.log (Real.log (Real.log n)) ^ (c₃ : ℝ) →
        ((K * 2 ^ (p * a) : ℕ) : ℝ) ≤ ε * PCP.logInputSize n := by
  set c : ℝ := (p : ℝ) * c₂ + 1 with hc_def
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set C : ℝ := ε / (((K : ℝ) + 1) * Real.log 2) with hC_def
  have hC : 0 < C := by positivity
  have H := pow_two_polyLogLogLog_isLittleO_log c (c₃ : ℝ)
  have hev1 := H.bound hC
  have hev2 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (Real.log (Real.log n)) :=
    logloglog_nat_tendsto_atTop.eventually_ge_atTop 1
  have hev3 : ∀ᶠ n : ℕ in atTop, (2 : ℕ) ≤ n := Filter.eventually_ge_atTop 2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev1.and (hev2.and hev3))
  refine ⟨N, fun n hn a ha => ?_⟩
  obtain ⟨hbound, hL3ge1, hn2⟩ := hN n hn
  have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hL3_nonneg : (0 : ℝ) ≤ Real.log (Real.log (Real.log n)) := by linarith
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hlogInputSize : PCP.logInputSize n = Real.log (n : ℝ) / Real.log 2 := by
    unfold PCP.logInputSize
    rw [show Nat.max n 2 = n from Nat.max_eq_left hn2]
  -- `p * a ≤ c * (log log log n) ^ c₃`, as reals.
  have hpow_nonneg : (0 : ℝ) ≤ Real.log (Real.log (Real.log n)) ^ (c₃ : ℝ) :=
    Real.rpow_nonneg hL3_nonneg _
  have hpa_le : ((p * a : ℕ) : ℝ) ≤ c * Real.log (Real.log (Real.log n)) ^ (c₃ : ℝ) := by
    have h1 : (p : ℝ) * (a : ℝ) ≤
        (p : ℝ) * ((c₂ : ℝ) * Real.log (Real.log (Real.log n)) ^ (c₃ : ℝ)) :=
      mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg p)
    have hpc2_le_c : (p : ℝ) * (c₂ : ℝ) ≤ c := by rw [hc_def]; linarith
    have h2 : (p : ℝ) * ((c₂ : ℝ) * Real.log (Real.log (Real.log n)) ^ (c₃ : ℝ))
        ≤ c * Real.log (Real.log (Real.log n)) ^ (c₃ : ℝ) := by
      calc (p : ℝ) * ((c₂ : ℝ) * Real.log (Real.log (Real.log n)) ^ (c₃ : ℝ))
          = ((p : ℝ) * (c₂ : ℝ)) * Real.log (Real.log (Real.log n)) ^ (c₃ : ℝ) := by ring
        _ ≤ c * Real.log (Real.log (Real.log n)) ^ (c₃ : ℝ) :=
            mul_le_mul_of_nonneg_right hpc2_le_c hpow_nonneg
    push_cast
    linarith [h1, h2]
  -- `2 ^ (p * a) ≤ 2 ^ (c * (log log log n) ^ c₃)`, as reals.
  have h2pow_le : (2 : ℝ) ^ ((p * a : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (c * Real.log (Real.log (Real.log n)) ^ (c₃ : ℝ)) :=
    (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr hpa_le
  have h2pow_nat : ((2 ^ (p * a) : ℕ) : ℝ) = (2 : ℝ) ^ ((p * a : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    norm_num
  -- Assemble: `K * 2^{pa} ≤ (K+1) * 2^{c * L3^{c₃}} ≤ (K+1) * C * log n = ε * logInputSize n`.
  have hbound' : (2 : ℝ) ^ (c * Real.log (Real.log (Real.log n)) ^ (c₃ : ℝ)) ≤ C * Real.log n := by
    have habs : |(2 : ℝ) ^ (c * Real.log (Real.log (Real.log n)) ^ (c₃ : ℝ))| ≤ C * |Real.log n| := by
      rwa [Real.norm_eq_abs, Real.norm_eq_abs] at hbound
    rwa [abs_of_pos (by positivity), abs_of_nonneg hlogn_nonneg] at habs
  have hK2 : ((K * 2 ^ (p * a) : ℕ) : ℝ) ≤
      ((K : ℝ) + 1) * (2 : ℝ) ^ (c * Real.log (Real.log (Real.log n)) ^ (c₃ : ℝ)) := by
    have hstep1 : (K : ℝ) * ((2 ^ (p * a) : ℕ) : ℝ) ≤
        (K : ℝ) * (2 : ℝ) ^ (c * Real.log (Real.log (Real.log n)) ^ (c₃ : ℝ)) := by
      rw [h2pow_nat]
      exact mul_le_mul_of_nonneg_left h2pow_le (Nat.cast_nonneg K)
    have hstep2 : (K : ℝ) * (2 : ℝ) ^ (c * Real.log (Real.log (Real.log n)) ^ (c₃ : ℝ)) ≤
        ((K : ℝ) + 1) * (2 : ℝ) ^ (c * Real.log (Real.log (Real.log n)) ^ (c₃ : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [Nat.cast_mul]
    linarith [hstep1, hstep2]
  calc ((K * 2 ^ (p * a) : ℕ) : ℝ)
      ≤ ((K : ℝ) + 1) * (2 : ℝ) ^ (c * Real.log (Real.log (Real.log n)) ^ (c₃ : ℝ)) := hK2
    _ ≤ ((K : ℝ) + 1) * (C * Real.log n) :=
        mul_le_mul_of_nonneg_left hbound' (by positivity)
    _ = (ε / Real.log 2) * Real.log n := by rw [hC_def]; field_simp
    _ = ε * (Real.log (n : ℝ) / Real.log 2) := by ring
    _ = ε * PCP.logInputSize n := by rw [hlogInputSize]

end

end
end PCP.HarshaSudan
