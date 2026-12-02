import PCP.BGHSV05.Theorem26.Chain.Arithmetic

/-! Theorem 2.6 composition-chain accounting and the level-zero parameter bounds. -/

namespace PCP.BGHSV05

noncomputable section

open Filter

/-! ### The ℕ-side bookkeeping of the randomness sum

The three families of `chainRand_le_split` at the chain's own parameters, each reduced to the shape
its absorption takes.  Nothing here is an estimate: every lemma is a rewriting of a bound already
proved into the hypotheses of `theorem26_logAggregate_le_of_growing`, `geometricFamily_le` or
`exists_terminalLast_le_bracket`. -/

/-- **The level count squared is still `O(1/ε)`** — the second of the three facts
`theorem26_logAggregate_le_of_growing` absorbs the logarithmic aggregate with.

`levels ≤ log₂⌈dq₀/ε⌉ + k + 1`, `(a+b)² ≤ 2(a²+b²)` and `log_sq_le` at `u = ⌈dq₀/ε⌉`. -/
theorem theorem26ChainLevels_sq_le {mm dq₀ k : ℕ} (hmm : 2 ≤ mm) {ε : ℕ → ℝ} {M : ℕ}
    (hε0 : 0 < ε M) (hε1 : ε M ≤ 1) :
    ((theorem26ChainLevels mm dq₀ k ε M * theorem26ChainLevels mm dq₀ k ε M : ℕ) : ℝ)
      ≤ ((256 * (dq₀ + 1) + 4 * ((k + 1) * (k + 1)) : ℕ) : ℝ) * (1 / ε M) := by
  set u := ⌈(dq₀ : ℝ) / ε M⌉₊ with hu
  set L := theorem26ChainLevels mm dq₀ k ε M with hL
  have hone : (1 : ℝ) ≤ 1 / ε M := by rw [le_div_iff₀ hε0]; linarith
  have hLu : L ≤ Nat.log 2 u + (k + 1) := by
    have h1 : Nat.clog mm u ≤ Nat.clog 2 u := Nat.clog_anti_left (by norm_num) hmm
    have h2 : Nat.clog 2 u ≤ Nat.log 2 u + 1 :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by norm_num) u).le
    rw [hL, theorem26ChainLevels, ← hu]
    omega
  have hsq : L * L ≤ 256 * u + 4 * ((k + 1) * (k + 1)) := by
    have hmul : L * L ≤ (Nat.log 2 u + (k + 1)) * (Nat.log 2 u + (k + 1)) :=
      Nat.mul_le_mul hLu hLu
    have hexp : (Nat.log 2 u + (k + 1)) ^ 2 ≤ 2 ^ 2 * (Nat.log 2 u ^ 2 + (k + 1) ^ 2) :=
      add_pow_le _ _ 2
    have hsqu : (Nat.log 2 u + (k + 1)) ^ 2
        = (Nat.log 2 u + (k + 1)) * (Nat.log 2 u + (k + 1)) := by ring
    have hk2 : (k + 1) ^ 2 = (k + 1) * (k + 1) := by ring
    have hlog : Nat.log 2 u ^ 2 ≤ 64 * u := log_sq_le u
    omega
  have hsqR : ((L * L : ℕ) : ℝ) ≤ ((256 * u + 4 * ((k + 1) * (k + 1)) : ℕ) : ℝ) := by
    exact_mod_cast hsq
  have huR : ((u : ℕ) : ℝ) ≤ ((dq₀ + 1 : ℕ) : ℝ) * (1 / ε M) := by
    have hceil : ((u : ℕ) : ℝ) ≤ (dq₀ : ℝ) / ε M + 1 := by
      rw [hu]; exact (Nat.ceil_lt_add_one (by positivity)).le
    have hdiv : (dq₀ : ℝ) / ε M = (dq₀ : ℝ) * (1 / ε M) := by ring
    push_cast
    nlinarith [hceil, hdiv, hone]
  have h1 : (256 : ℝ) * ((u : ℕ) : ℝ) ≤ 256 * (((dq₀ + 1 : ℕ) : ℝ) * (1 / ε M)) := by
    linarith [huR]
  have hknn : (0 : ℝ) ≤ (((k + 1) * (k + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : (4 : ℝ) * (((k + 1) * (k + 1) : ℕ) : ℝ)
      ≤ 4 * ((((k + 1) * (k + 1) : ℕ) : ℝ) * (1 / ε M)) := by nlinarith [hone, hknn]
  push_cast at hsqR h1 h2 ⊢
  nlinarith [hsqR, h1, h2]

/-- **The level-`0` statement size, in bits, from the polylog class.**

`⌈log₂(2^{3mm}·cq₀^mm·Λ^{mm·dq₀})⌉ ≤ 3mm + mm·⌈log₂cq₀⌉ + mm·dq₀·log₂log₂T`, using
`⌈log₂Λ⌉ ≤ log₂Λ + 1 = log₂log₂T`. -/
theorem clog_le_of_polylogClass {T : ℕ → ℕ} {M mm cq₀ dq₀ q : ℕ}
    (hq : q ≤ 2 ^ (3 * mm) * cq₀ ^ mm * theorem25Log T M ^ (mm * dq₀)) :
    Nat.clog 2 q ≤ 3 * mm + mm * Nat.clog 2 cq₀ + mm * dq₀ * theorem25LogLog T M := by
  have hΛ : Nat.clog 2 (theorem25Log T M) ≤ theorem25LogLog T M := by
    rw [theorem25LogLog]
    exact Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have h1 : Nat.clog 2 q
      ≤ Nat.clog 2 (2 ^ (3 * mm) * cq₀ ^ mm) + Nat.clog 2 (theorem25Log T M ^ (mm * dq₀)) :=
    le_trans (Nat.clog_mono_right 2 hq) (clog_mul_le_add _ _)
  have h2 : Nat.clog 2 (2 ^ (3 * mm) * cq₀ ^ mm)
      ≤ Nat.clog 2 (2 ^ (3 * mm)) + Nat.clog 2 (cq₀ ^ mm) := clog_mul_le_add _ _
  have h3 : Nat.clog 2 (2 ^ (3 * mm)) = 3 * mm := Nat.clog_pow 2 _ (by norm_num)
  have h4 : Nat.clog 2 (cq₀ ^ mm) ≤ mm * Nat.clog 2 cq₀ := clog_pow_le _ _
  have h5 : Nat.clog 2 (theorem25Log T M ^ (mm * dq₀))
      ≤ mm * dq₀ * Nat.clog 2 (theorem25Log T M) := clog_pow_le _ _
  have h6 : mm * dq₀ * Nat.clog 2 (theorem25Log T M) ≤ mm * dq₀ * theorem25LogLog T M :=
    Nat.mul_le_mul_left _ hΛ
  omega


/-- **A `2`-power with a `ℕ` exponent, against an `rpow` with a real one.** -/
theorem two_pow_le_two_rpow {a : ℕ} {x : ℝ} (h : (a : ℝ) ≤ x) :
    ((2 ^ a : ℕ) : ℝ) ≤ (2 : ℝ) ^ x := by
  have hcast : ((2 ^ a : ℕ) : ℝ) = (2 : ℝ) ^ ((a : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    push_cast
    ring
  rw [hcast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

/-- **`2^{t·log₂log₂T} ≤ 2·Λ^t`**, the only place the regularized `log₂log₂` is compared with the
regularized `log₂`: `2^{log₂log₂T} = 2·2^{log₂(log₂T)} ≤ 2·log₂T`. -/
theorem two_rpow_mul_logLog_le {T : ℕ → ℕ} {M : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (2 : ℝ) ^ (t * (theorem25LogLog T M : ℝ))
      ≤ 2 * Real.rpow (theorem25Log T M : ℝ) t := by
  have hΛpos : 0 < theorem25Log T M := by rw [theorem25Log]; omega
  have hΛ1 : (1 : ℝ) ≤ (theorem25Log T M : ℝ) := by exact_mod_cast hΛpos
  have hpow : (2 : ℝ) ^ ((theorem25LogLog T M : ℕ) : ℝ) ≤ 2 * (theorem25Log T M : ℝ) := by
    have hnat : (2 : ℕ) ^ theorem25LogLog T M ≤ 2 * theorem25Log T M := by
      rw [theorem25LogLog, pow_succ]
      have := Nat.pow_log_le_self 2 (x := theorem25Log T M) (by omega)
      omega
    have hcast : ((2 ^ theorem25LogLog T M : ℕ) : ℝ)
        = (2 : ℝ) ^ ((theorem25LogLog T M : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; push_cast; ring
    have h := (Nat.cast_le (α := ℝ)).mpr hnat
    rw [hcast] at h
    push_cast at h ⊢
    linarith
  have hsplit : (2 : ℝ) ^ (t * (theorem25LogLog T M : ℝ))
      = ((2 : ℝ) ^ ((theorem25LogLog T M : ℕ) : ℝ)) ^ t := by
    rw [← Real.rpow_mul (by norm_num)]
    ring_nf
  rw [hsplit]
  have hbase0 : (0 : ℝ) ≤ (2 : ℝ) ^ ((theorem25LogLog T M : ℕ) : ℝ) :=
    Real.rpow_nonneg (by norm_num) _
  have hmono : ((2 : ℝ) ^ ((theorem25LogLog T M : ℕ) : ℝ)) ^ t
      ≤ (2 * (theorem25Log T M : ℝ)) ^ t := Real.rpow_le_rpow hbase0 hpow ht0
  have hprod : (2 * (theorem25Log T M : ℝ)) ^ t
      = (2 : ℝ) ^ t * Real.rpow (theorem25Log T M : ℝ) t :=
    Real.mul_rpow (by norm_num) (by linarith)
  have h2t : (2 : ℝ) ^ t ≤ 2 := by
    calc (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht1
      _ = 2 := Real.rpow_one 2
  have hrp : (0 : ℝ) ≤ Real.rpow (theorem25Log T M : ℝ) t := Real.rpow_nonneg (by linarith) _
  calc ((2 : ℝ) ^ ((theorem25LogLog T M : ℕ) : ℝ)) ^ t
      ≤ (2 * (theorem25Log T M : ℝ)) ^ t := hmono
    _ = (2 : ℝ) ^ t * Real.rpow (theorem25Log T M : ℝ) t := hprod
    _ ≤ 2 * Real.rpow (theorem25Log T M : ℝ) t := by nlinarith [h2t, hrp]

/-- **The last level's statement, in bits.**

`⌈log₂q₀⌉/mm^{levels−1} ≤ C + (ε/mm)·log₂log₂T`, from the level count's defining property
`mm·(mm·dq₀+1)/ε ≤ mm^{levels−1}` (`theorem26ChainLevels_pow_ge_mul` at the padded exponent) and the
polylog class `⌈log₂q₀⌉ ≤ mm·(C + dq₀·log₂log₂T)`.

Stated at `2·` throughout because the terminal's record is the *square*, and abstractly in `L1` so
that the level count's definition enters only through `hge`. -/
theorem two_mul_div_pow_le {mm dq₀ A L1 LL C : ℕ} {r : ℝ} (hmm : 2 ≤ mm)
    (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hge : (mm : ℝ) * (((mm * dq₀ + 1 : ℕ) : ℝ) / r) ≤ (mm : ℝ) ^ L1)
    (hA : A ≤ mm * (C + dq₀ * LL)) :
    2 * ((A / mm ^ L1 : ℕ) : ℝ) ≤ 2 * (C : ℝ) + (2 * r / (mm : ℝ)) * (LL : ℝ) := by
  have hmmR : (2 : ℝ) ≤ (mm : ℝ) := by exact_mod_cast hmm
  have hmm0 : (0 : ℝ) < (mm : ℝ) := by linarith
  set D := ((mm * dq₀ + 1 : ℕ) : ℝ) with hDdef
  have hDval : D = (mm : ℝ) * (dq₀ : ℝ) + 1 := by rw [hDdef]; push_cast; ring
  have hdq0 : (0 : ℝ) ≤ (dq₀ : ℝ) := Nat.cast_nonneg _
  have hD1 : (1 : ℝ) ≤ D := by rw [hDval]; nlinarith
  have hD0 : (0 : ℝ) < D := by linarith
  have hA0 : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg _
  have hcastp : ((mm ^ L1 : ℕ) : ℝ) = (mm : ℝ) ^ L1 := by push_cast; ring
  have hdiv : ((A / mm ^ L1 : ℕ) : ℝ) ≤ (A : ℝ) / ((mm : ℝ) ^ L1) := by
    rw [← hcastp]; exact Nat.cast_div_le
  have hpos : (0 : ℝ) < (mm : ℝ) * (D / r) := by positivity
  have hstep : (A : ℝ) / ((mm : ℝ) ^ L1) ≤ (A : ℝ) / ((mm : ℝ) * (D / r)) := by gcongr
  have hval : (A : ℝ) / ((mm : ℝ) * (D / r)) = r * (A : ℝ) / ((mm : ℝ) * D) := by field_simp
  have hAR : (A : ℝ) ≤ (mm : ℝ) * ((C : ℝ) + (dq₀ : ℝ) * (LL : ℝ)) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hA
    push_cast at h
    linarith
  have hmul : (0 : ℝ) < (mm : ℝ) * D := by positivity
  have ha : ((A / mm ^ L1 : ℕ) : ℝ) ≤ r * (A : ℝ) / ((mm : ℝ) * D) := by
    rw [← hval]; linarith
  rw [le_div_iff₀ hmul] at ha
  have hLL0 : (0 : ℝ) ≤ (LL : ℝ) := Nat.cast_nonneg _
  have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg _
  have hmmD : (mm : ℝ) * (dq₀ : ℝ) ≤ D := by rw [hDval]; linarith
  have hgoal : 2 * ((A / mm ^ L1 : ℕ) : ℝ) * ((mm : ℝ) * D)
      ≤ (2 * (C : ℝ) + (2 * r / (mm : ℝ)) * (LL : ℝ)) * ((mm : ℝ) * D) := by
    have hrhs : (2 * (C : ℝ) + (2 * r / (mm : ℝ)) * (LL : ℝ)) * ((mm : ℝ) * D)
        = 2 * (C : ℝ) * (mm : ℝ) * D + 2 * r * (LL : ℝ) * D := by field_simp
    rw [hrhs]
    have h2 : 2 * (r * (A : ℝ)) ≤ 2 * (r * ((mm : ℝ) * ((C : ℝ) + (dq₀ : ℝ) * (LL : ℝ)))) := by
      nlinarith [hAR, hr0.le]
    have hcterm : 2 * r * (mm : ℝ) * (C : ℝ) ≤ 2 * (C : ℝ) * (mm : ℝ) * D := by
      have h := mul_le_mul_of_nonneg_left (show r ≤ D from le_trans hr1 hD1)
        (show (0 : ℝ) ≤ 2 * (mm : ℝ) * (C : ℝ) by positivity)
      nlinarith [h]
    have hdterm : 2 * r * (mm : ℝ) * ((dq₀ : ℝ) * (LL : ℝ)) ≤ 2 * r * (LL : ℝ) * D := by
      have h := mul_le_mul_of_nonneg_left hmmD
        (show (0 : ℝ) ≤ 2 * r * (LL : ℝ) by positivity)
      nlinarith [h]
    nlinarith [ha, h2, hcterm, hdterm]
  exact le_of_mul_le_mul_right hgoal hmul

/-- **The last level's record, as `exists_terminalLast_le_bracket`'s `Λ^{2ε/mm}` factor.**

`two_mul_div_pow_le` exponentiated: `2^{2·(⌈log₂q₀⌉/mm^{levels−1})} ≤ 2^{2C+1}·Λ^{2ε/mm}`.  The `+1`
is the constant `two_rpow_mul_logLog_le` loses in `2^{log₂log₂T} ≤ 2·log₂T`. -/
theorem two_pow_lastLevelSize_le {T : ℕ → ℕ} {ε : ℕ → ℝ} {mm dq₀ A L1 C M : ℕ} (hmm : 2 ≤ mm)
    (hε0 : 0 < ε M) (hε1 : ε M ≤ 1)
    (hge : (mm : ℝ) * (((mm * dq₀ + 1 : ℕ) : ℝ) / ε M) ≤ (mm : ℝ) ^ L1)
    (hA : A ≤ mm * (C + dq₀ * theorem25LogLog T M)) :
    ((2 ^ (2 * (A / mm ^ L1)) : ℕ) : ℝ)
      ≤ ((2 ^ (2 * C + 1) : ℕ) : ℝ) * Real.rpow (theorem25Log T M : ℝ) (2 * ε M / (mm : ℝ)) := by
  have hmmR : (2 : ℝ) ≤ (mm : ℝ) := by exact_mod_cast hmm
  have hmm0 : (0 : ℝ) < (mm : ℝ) := by linarith
  set t := 2 * ε M / (mm : ℝ) with htdef
  have ht0 : (0 : ℝ) ≤ t := by rw [htdef]; positivity
  have ht1 : t ≤ 1 := by
    rw [htdef, div_le_one hmm0]
    linarith
  have h1 := two_mul_div_pow_le (mm := mm) (dq₀ := dq₀) (A := A) (L1 := L1)
    (LL := theorem25LogLog T M) (C := C) (r := ε M) hmm hε0 hε1 hge hA
  have hcast : ((2 * (A / mm ^ L1) : ℕ) : ℝ) = 2 * ((A / mm ^ L1 : ℕ) : ℝ) := by push_cast; ring
  have hexp : ((2 * (A / mm ^ L1) : ℕ) : ℝ) ≤ ((2 * C : ℕ) : ℝ) + t * (theorem25LogLog T M : ℝ) := by
    rw [hcast, htdef]
    push_cast
    linarith
  have hstep := two_pow_le_two_rpow hexp
  have hsplit : (2 : ℝ) ^ (((2 * C : ℕ) : ℝ) + t * (theorem25LogLog T M : ℝ))
      = (2 : ℝ) ^ ((2 * C : ℕ) : ℝ) * (2 : ℝ) ^ (t * (theorem25LogLog T M : ℝ)) :=
    Real.rpow_add (by norm_num) _ _
  have hconst : (2 : ℝ) ^ ((2 * C : ℕ) : ℝ) = ((2 ^ (2 * C) : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; push_cast; ring
  have hLL := two_rpow_mul_logLog_le (T := T) (M := M) (t := t) ht0 ht1
  have hrp : (0 : ℝ) ≤ Real.rpow (theorem25Log T M : ℝ) t := by
    refine Real.rpow_nonneg ?_ _
    exact Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ ((2 ^ (2 * C) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hfin : ((2 ^ (2 * C) : ℕ) : ℝ) * (2 : ℝ) ^ (t * (theorem25LogLog T M : ℝ))
      ≤ ((2 ^ (2 * C + 1) : ℕ) : ℝ) * Real.rpow (theorem25Log T M : ℝ) t := by
    have h := mul_le_mul_of_nonneg_left hLL hc0
    have hpow : ((2 ^ (2 * C + 1) : ℕ) : ℝ) = 2 * ((2 ^ (2 * C) : ℕ) : ℝ) := by
      push_cast [pow_succ]; ring
    rw [hpow]
    nlinarith [h, hrp, hc0]
  calc ((2 ^ (2 * (A / mm ^ L1)) : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ (((2 * C : ℕ) : ℝ) + t * (theorem25LogLog T M : ℝ)) := hstep
    _ = (2 : ℝ) ^ ((2 * C : ℕ) : ℝ) * (2 : ℝ) ^ (t * (theorem25LogLog T M : ℝ)) := hsplit
    _ = ((2 ^ (2 * C) : ℕ) : ℝ) * (2 : ℝ) ^ (t * (theorem25LogLog T M : ℝ)) := by rw [hconst]
    _ ≤ ((2 ^ (2 * C + 1) : ℕ) : ℝ) * Real.rpow (theorem25Log T M : ℝ) t := hfin



/-- **The geometric collapse, as the `1/ε` factor of `exists_terminalLast_le_bracket`.**

`levels·2^{K·levels} ≤ 2^{(K+1)·levels} = (2^{K+1})^{levels} ≤ mm^{levels} ≤ mm^3·⌈dq₀/ε⌉`, the last
step being `theorem26_geometricCore`'s own (`pow_clog_le_mul`).  This is the use of the `mm`-floor
that makes it depend on `c`: `K` is the coefficient of `levels` in the last terminal level's
exponent, and it grows with `c` through `chainStepSlack`. -/
theorem levels_mul_two_pow_le {mm dq₀ K : ℕ} (hmm : 2 ≤ mm) (hdq₀ : 0 < dq₀)
    (hK : 2 ^ (K + 1) ≤ mm) {ε : ℕ → ℝ} {M : ℕ} (hε0 : 0 < ε M) (hε1 : ε M ≤ 1) :
    ((theorem26ChainLevels mm dq₀ 2 ε M * 2 ^ (K * theorem26ChainLevels mm dq₀ 2 ε M) : ℕ) : ℝ)
      ≤ ((mm ^ 3 * (dq₀ + 1) : ℕ) : ℝ) * (1 / ε M) := by
  set n := ⌈(dq₀ : ℝ) / ε M⌉₊ with hndef
  set L := theorem26ChainLevels mm dq₀ 2 ε M with hLdef
  have hone : (1 : ℝ) ≤ 1 / ε M := by rw [le_div_iff₀ hε0]; linarith
  have hdq₀R : (0 : ℝ) < (dq₀ : ℝ) := by exact_mod_cast hdq₀
  have hn1 : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hnat : L * 2 ^ (K * L) ≤ mm ^ 3 * n := by
    have h1 : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
    have h2 : L * 2 ^ (K * L) ≤ 2 ^ L * 2 ^ (K * L) := Nat.mul_le_mul_right _ h1
    have h3 : (2 : ℕ) ^ L * 2 ^ (K * L) = (2 ^ (K + 1)) ^ L := by
      rw [← pow_add, ← pow_mul]
      congr 1
      ring
    have h4 : ((2 : ℕ) ^ (K + 1)) ^ L ≤ mm ^ L := Nat.pow_le_pow_left hK L
    have h5 : mm ^ L = mm ^ 2 * mm ^ Nat.clog mm n := by
      rw [hLdef, theorem26ChainLevels, ← hndef, pow_add]
      ring
    have h6 : mm ^ Nat.clog mm n ≤ mm * n := pow_clog_le_mul hmm hn1
    have h7 : mm ^ 2 * mm ^ Nat.clog mm n ≤ mm ^ 2 * (mm * n) := Nat.mul_le_mul_left _ h6
    have h8 : mm ^ 2 * (mm * n) = mm ^ 3 * n := by ring
    omega
  have hnR : ((n : ℕ) : ℝ) ≤ ((dq₀ + 1 : ℕ) : ℝ) * (1 / ε M) := by
    have hceil : ((n : ℕ) : ℝ) ≤ (dq₀ : ℝ) / ε M + 1 := by
      rw [hndef]; exact (Nat.ceil_lt_add_one (by positivity)).le
    have hdiv : (dq₀ : ℝ) / ε M = (dq₀ : ℝ) * (1 / ε M) := by ring
    push_cast
    nlinarith [hceil, hdiv, hone]
  have hnatR : ((L * 2 ^ (K * L) : ℕ) : ℝ) ≤ ((mm ^ 3 : ℕ) : ℝ) * ((n : ℕ) : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hnat
    push_cast at h ⊢
    linarith
  have hmm0 : (0 : ℝ) ≤ ((mm ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hstep : ((mm ^ 3 : ℕ) : ℝ) * ((n : ℕ) : ℝ)
      ≤ ((mm ^ 3 : ℕ) : ℝ) * (((dq₀ + 1 : ℕ) : ℝ) * (1 / ε M)) :=
    mul_le_mul_of_nonneg_left hnR hmm0
  have hfin : ((mm ^ 3 : ℕ) : ℝ) * (((dq₀ + 1 : ℕ) : ℝ) * (1 / ε M))
      = ((mm ^ 3 * (dq₀ + 1) : ℕ) : ℝ) * (1 / ε M) := by push_cast; ring
  linarith [hnatR, hstep, hfin.le, hfin.ge]


/-- **The chain's added randomness at one `M`, in closed form.**

`chainRand_le_split` fed by the two per-level majorants, with the terminal levels' statement size
left abstract as `S`: everything below the crossing is the Main Construct's (logarithmic plus walk),
everything at or after it is the terminal's square, and `S` is whatever bound the crossing analysis
supplies for the latter.  The three summands are exactly the three families of the sum. -/
theorem chainRand_le_closed {c c₀ cIn cQ cR B₀ mm Lw K₁ LL S G R : ℕ} {levels : ℕ → ℕ}
    {θ ρ₀ γ : ℕ → ℝ} {rIn d : ℕ → ℕ → ℕ → ℕ}
    (hrec : ChainLevelRecords c c₀ cIn cQ cR B₀ mm levels θ ρ₀ γ rIn d)
    {M q₀ : ℕ} (hc₀ : 0 < c₀) (hLL : 1 ≤ LL)
    (hγ0 : 0 < γ M) (hγ4 : γ M ≤ 1 / 4) (hθ0 : 0 < θ M) (hρ₀0 : 0 < ρ₀ M)
    (hγc : ⌈(1 : ℝ) / γ M⌉₊ ≤ 2 ^ G)
    (hθw : (1 : ℝ) / θ M ≤ 2 ^ Lw) (hρw : (c₀ : ℝ) / ρ₀ M ≤ 2 ^ R)
    (hsize : ∀ i, i < levels M →
      Nat.clog 2 (c₀ * decisionBudget cIn (chainQuery (d M) q₀ i)) ≤ K₁ * LL)
    (htermS : ∀ i, i < levels M →
      ¬ mainConstructBranch c c₀ cIn mm (levels M) i (chainQuery (d M) q₀ i) (γ M) (θ M) (ρ₀ M) →
      Nat.clog 2 (chainQuery (d M) q₀ i) ≤ S)
    (hδ : ∀ i, i < levels M → ⌈(1 : ℝ) / (θ M ^ i * ρ₀ M)⌉₊ ≤ 2 ^ (Lw * i + R))
    (hΛ : terminalSoundnessFactor (γ M) ≤ 2 ^ (G + 1)) :
    chainRand (rIn M) (d M) q₀ 0 (levels M)
      ≤ (∑ i ∈ Finset.range (levels M),
            (6 * (c * mm * (K₁ + Nat.clog 2 mm + G + R + Lw + 4)) + 8 * K₁ +
              (Nat.clog 2 (10 * mm) + 7 * mm + 57)) * (LL + i))
        + levels M * (spielmanWalkScale * 2 ^ (3 * G + 2 * (Lw * levels M) + 2 * R + 9) *
            ((Lw * levels M + R + 3) * Nat.clog 2 B₀))
        + levels M * (cR * 2 ^ (2 * ((S + chainStepGap c₀ cIn S + Nat.clog 2 cQ + R + (G + 1))
              + Lw * levels M) + 4)) := by
  classical
  refine chainRand_le_split (B := fun i =>
    mainConstructBranch c c₀ cIn mm (levels M) i (chainQuery (d M) q₀ i) (γ M) (θ M) (ρ₀ M))
    ?_ ?_
  · intro i hi hbr
    exact mainConstructRecord_le_of_size hrec hbr hc₀ hLL hγ0 hγ4 hθ0 hρ₀0 hγc hθw hρw
      (hsize i hi)
  · intro i hi hbr
    exact terminalRecord_le_of_size hc₀ hrec hbr (htermS i hi hbr) (htermS i hi hbr)
      (hδ i hi) hΛ


/-- **One level back, the chain's statement is at most `mm` times bigger plus `mm`.** -/
theorem div_pow_pred_le {A mm i : ℕ} (hmm : 0 < mm) (hi : 1 ≤ i) :
    A / mm ^ (i - 1) ≤ mm * (A / mm ^ i) + mm := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hpow : mm ^ (j + 1) = mm ^ j * mm := by ring
  rw [hpow, ← Nat.div_div_eq_div_mul]
  have hdm := Nat.div_add_mod (A / mm ^ j) mm
  have hmod := Nat.mod_lt (A / mm ^ j) hmm
  omega

/-- **The terminal levels' statement size.**

The crossing floor (`clog_div_pow_le_crossFloor`, through
`terminalLevel_ge_crossing_or_last`) plus the *damped* accumulated slack
(`chainSlackSeq_le_of_capBound`).  The damping is what keeps the level-`0` slack — whose `⌈log₂⌉ is
`Θ(log₂log₂log₂T)` and which the terminal record would square — out of this bound. -/
theorem terminalSize_le {c c₀ cIn cQ cR B₀ mm Lw G Γ R Dw : ℕ} {levels : ℕ → ℕ}
    {θ ρ₀ γ : ℕ → ℝ} {rIn d : ℕ → ℕ → ℕ → ℕ} (hmm : 2 ≤ mm) (hc₀ : 0 < c₀) (hcIn : 0 < cIn)
    (hrec : ChainLevelRecords c c₀ cIn cQ cR B₀ mm levels θ ρ₀ γ rIn d) {M q₀ n : ℕ}
    (hq₀ : 0 < q₀)
    (hθ0 : 0 < θ M) (hγ0 : 0 < γ M) (hρ₀0 : 0 < ρ₀ M)
    (hθw : (1 : ℝ) / θ M ≤ 2 ^ Lw) (hγw : (1 : ℝ) / γ M ≤ 2 ^ G) (hρw : (c₀ : ℝ) / ρ₀ M ≤ 2 ^ R)
    (hγc : ⌈(1 : ℝ) / γ M⌉₊ ≤ 2 ^ Γ)
    (hΛ : terminalSoundnessFactor (γ M) ≤ 2 ^ Γ)
    (hDw : ∀ i, i < levels M → ⌈(1 : ℝ) / (θ M ^ i * ρ₀ M / (c₀ : ℝ))⌉₊ ≤ 2 ^ Dw)
    (hDw' : ∀ i, i < levels M → ⌈(1 : ℝ) / (θ M ^ i * ρ₀ M)⌉₊ ≤ 2 ^ Dw)
    (hland1 : ∀ j, j < n → chainThresholdScale c mm Lw G R j ≤ Nat.clog 2 q₀)
    (hland3 : mm * Nat.clog 2 q₀ ≤ 2 * chainThresholdScale c mm Lw G R n) :
    ∀ i, i < levels M →
      ¬ mainConstructBranch c c₀ cIn mm (levels M) i (chainQuery (d M) q₀ i) (γ M) (θ M) (ρ₀ M) →
      Nat.clog 2 (chainQuery (d M) q₀ i)
        ≤ (chainCrossBits c mm Lw G R (min n (levels M - 1))
              + Nat.clog 2 q₀ / mm ^ (levels M - 1))
          + (chainStepSlack c c₀ cIn cQ mm
                (mm * ((chainCrossBits c mm Lw G R (min n (levels M - 1))
                    + Nat.clog 2 q₀ / mm ^ (levels M - 1)) + 1)
                  + chainSlackBound c c₀ cIn cQ mm Dw Γ (Nat.clog 2 q₀)) Dw Γ + 1
              + 2 * (chainStepSlack c c₀ cIn cQ mm
                    (Nat.clog 2 q₀ + chainSlackBound c c₀ cIn cQ mm Dw Γ (Nat.clog 2 q₀))
                    Dw Γ + 1) / mm
              + 2 * levels M) := by
  intro i hi hbr
  set A := Nat.clog 2 q₀ with hAdef
  set Y := chainCrossBits c mm Lw G R (min n (levels M - 1)) + A / mm ^ (levels M - 1) with hYdef
  -- the size invariant
  have hinv := clog_chainQuery_le_of_records_capSeq (N := levels M) (q₀ := q₀) (Dw := Dw)
    (Gw := Γ) hmm hrec (fun j hj => hDw j hj) (fun j hj => hDw' j hj) hγc hΛ i hi.le
  rw [← hAdef] at hinv
  -- the crossing floor
  have hor := terminalLevel_ge_crossing_or_last (n := n) (by omega) hc₀ hcIn hrec hθ0 hγ0 hρ₀0
    hθw hγw hρw hland1 hq₀ hi hbr
  have hfloor : A / mm ^ i ≤ Y := by
    rw [hYdef]
    refine clog_div_pow_le_crossFloor (levels := levels M) hmm ?_ hland3
    rcases hor with h | h
    · exact Or.inl ⟨h, hi⟩
    · exact Or.inr h
  -- the damped slack
  have hslack : chainSlackSeq c c₀ cIn cQ mm Dw Γ A i
      ≤ chainStepSlack c c₀ cIn cQ mm
            (mm * (Y + 1) + chainSlackBound c c₀ cIn cQ mm Dw Γ A) Dw Γ + 1
        + 2 * (chainStepSlack c c₀ cIn cQ mm
              (A + chainSlackBound c c₀ cIn cQ mm Dw Γ A) Dw Γ + 1) / mm
        + 2 * levels M := by
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · simp [chainSlackSeq]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hcap : A / mm ^ j ≤ mm * (Y + 1) := by
        have h1 := div_pow_pred_le (A := A) (mm := mm) (i := j + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at h1
        have h2 : mm * (A / mm ^ (j + 1)) ≤ mm * Y := Nat.mul_le_mul_left _ hfloor
        have h3 : mm * (Y + 1) = mm * Y + mm := by ring
        omega
      have h := chainSlackSeq_le_of_capBound (c := c) (c₀ := c₀) (cIn := cIn) (cQ := cQ)
        (mm := mm) (Dw := Dw) (Gw := Γ) (A := A) (Y := mm * (Y + 1)) hmm (j := j) hcap
      omega
  omega


/-- **The logarithmic family, against the displayed allowance.**

`theorem26_logAggregate_le_of_growing` at the chain's per-level constant, whose only `M`-dependence
is through the two witnesses `G`, `R` and is linear in the level count, which is what the
two-sided witness bound (`hGRle`) supplies.  The three facts the aggregate needs are
`K ≤ K₀(levels+1)`, `levels ≤ K₀/ε` (`theorem26ChainLevels_le`) and `levels² ≤ K₀/ε`
(`theorem26ChainLevels_sq_le`), all at one `K₀`. -/
theorem exists_logAggregate_le_bracket {T : ℕ → ℕ} {ε : ℕ → ℝ}
    (hε : Theorem26EpsilonAdmissible T ε) (mm dq₀ c K₁ G₀ R₀ Lw : ℕ) (hmm : 2 ≤ mm)
    (G R : ℕ → ℕ)
    (hG : ∀ M, G M ≤ G₀ + theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M)
    (hR : ∀ M, R M ≤ R₀ + theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M) :
    ∃ cA : ℕ, 0 < cA ∧ ∀ M,
      ((∑ i ∈ Finset.range (theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M),
          (6 * (c * mm * (K₁ + Nat.clog 2 mm + G M + R M + Lw + 4)) + 8 * K₁ +
            (Nat.clog 2 (10 * mm) + 7 * mm + 57)) * (theorem25LogLog T M + i) : ℕ) : ℝ)
        ≤ (cA : ℝ) * (Real.rpow (theorem25Log T M : ℝ) (2 * ε M) +
            ((1 : ℝ) / ε M + Real.rpow (theorem25Log T M : ℝ) (ε M)) *
              (theorem25LogLog T M : ℝ)) := by
  set K₀ : ℕ := 6 * (c * mm * (K₁ + Nat.clog 2 mm + G₀ + R₀ + Lw + 4)) + 12 * (c * mm) + 8 * K₁ +
      (Nat.clog 2 (10 * mm) + 7 * mm + 57) + (mm * dq₀ + 4) + (256 * (mm * dq₀ + 2) + 36) + 1
    with hK₀def
  have hK₀ : 0 < K₀ := by rw [hK₀def]; omega
  refine ⟨6 * (K₀ * K₀ * K₀), by positivity, ?_⟩
  intro M
  obtain ⟨hε0, hε1, -⟩ := hε M
  set L := theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M with hLdef
  set K : ℕ := 6 * (c * mm * (K₁ + Nat.clog 2 mm + G M + R M + Lw + 4)) + 8 * K₁ +
      (Nat.clog 2 (10 * mm) + 7 * mm + 57) with hKdef
  have hone : (1 : ℝ) ≤ 1 / ε M := by rw [le_div_iff₀ hε0]; linarith
  have hK : K ≤ K₀ * (L + 1) := by
    have h1 : G M + R M ≤ G₀ + R₀ + 2 * L := by
      have := hG M; have := hR M; rw [← hLdef] at *; omega
    have h2 : K ≤ 6 * (c * mm * (K₁ + Nat.clog 2 mm + G₀ + R₀ + Lw + 4)) + 12 * (c * mm) * L
        + 8 * K₁ + (Nat.clog 2 (10 * mm) + 7 * mm + 57) := by
      rw [hKdef]
      have hmul : c * mm * (K₁ + Nat.clog 2 mm + G M + R M + Lw + 4)
          ≤ c * mm * (K₁ + Nat.clog 2 mm + G₀ + R₀ + 2 * L + Lw + 4) :=
        Nat.mul_le_mul_left _ (by omega)
      have hexp : c * mm * (K₁ + Nat.clog 2 mm + G₀ + R₀ + 2 * L + Lw + 4)
          = c * mm * (K₁ + Nat.clog 2 mm + G₀ + R₀ + Lw + 4) + 2 * (c * mm) * L := by ring
      have hring : 12 * (c * mm) * L = 6 * (2 * (c * mm) * L) := by ring
      omega
    have h3 : 6 * (c * mm * (K₁ + Nat.clog 2 mm + G₀ + R₀ + Lw + 4)) + 12 * (c * mm) * L
        + 8 * K₁ + (Nat.clog 2 (10 * mm) + 7 * mm + 57) ≤ K₀ * (L + 1) := by
      have hexp : K₀ * (L + 1) = K₀ * L + K₀ := by ring
      have hle : 12 * (c * mm) * L ≤ K₀ * L := Nat.mul_le_mul_right _ (by rw [hK₀def]; omega)
      have hle2 : 6 * (c * mm * (K₁ + Nat.clog 2 mm + G₀ + R₀ + Lw + 4)) + 8 * K₁ +
          (Nat.clog 2 (10 * mm) + 7 * mm + 57) ≤ K₀ := by rw [hK₀def]; omega
      omega
    omega
  have hK₀R : (0 : ℝ) ≤ (K₀ : ℝ) := Nat.cast_nonneg _
  have hlev : ((L : ℕ) : ℝ) ≤ (K₀ : ℝ) * (1 / ε M) := by
    have h := theorem26ChainLevels_le (mm := mm) (dq₀ := mm * dq₀ + 1) (k := 2) hmm hε0 hε1.le
    rw [← hLdef] at h
    have hc : ((mm * dq₀ + 1 + 2 + 1 : ℕ) : ℝ) ≤ (K₀ : ℝ) := by
      have : mm * dq₀ + 1 + 2 + 1 ≤ K₀ := by rw [hK₀def]; omega
      exact_mod_cast this
    have := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ 1 / ε M)
    linarith
  have hlev2 : ((L * L : ℕ) : ℝ) ≤ (K₀ : ℝ) * (1 / ε M) := by
    have h := theorem26ChainLevels_sq_le (mm := mm) (dq₀ := mm * dq₀ + 1) (k := 2) hmm hε0 hε1.le
    rw [← hLdef] at h
    have hc : ((256 * (mm * dq₀ + 1 + 1) + 4 * ((2 + 1) * (2 + 1)) : ℕ) : ℝ) ≤ (K₀ : ℝ) := by
      have : 256 * (mm * dq₀ + 1 + 1) + 4 * ((2 + 1) * (2 + 1)) ≤ K₀ := by rw [hK₀def]; omega
      exact_mod_cast this
    have := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ 1 / ε M)
    linarith
  exact theorem26_logAggregate_le_of_growing (K := K) (K₀ := K₀) (levels := L)
    (f := fun i => K * (theorem25LogLog T M + i)) hK₀ hε0 (hε.one_div_le M) hK hlev hlev2
    (fun i => le_rfl)


/-- **A `2`-power below the floor, in `ℝ`** — the shape `geometricFamily_le` asks for. -/
theorem two_pow_le_mm_of_floor {mm c Lw n : ℕ} (hfloor : 2 ^ chainDegreeExponent c Lw ≤ mm)
    (h : n ≤ 64 * (Lw + 2) + 64) : (2 : ℝ) ^ n ≤ (mm : ℝ) := by
  have hnat : (2 : ℕ) ^ n ≤ mm :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (le_chainDegreeExponent h)) hfloor
  have hcast : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
  have := (Nat.cast_le (α := ℝ)).mpr hnat
  rw [hcast] at this
  exact this

/-- **The walk family, against `(1/ε)·log₂log₂T`.**

`walkTerm_le_geometric` at the two-sided witness bound, then `geometricFamily_le` at the base
`2^{2·Lw+5}` — the smallest of the floor's demands. -/
theorem exists_walk_le_bracket {T : ℕ → ℕ} {ε : ℕ → ℝ} (hε : Theorem26EpsilonAdmissible T ε)
    (mm dq₀ c Lw G₀ R₀ B₀ : ℕ) (hmm : 2 ≤ mm)
    (hfloor : 2 ^ chainDegreeExponent c Lw ≤ mm) (G R : ℕ → ℕ)
    (hG : ∀ M, G M ≤ G₀ + theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M)
    (hR : ∀ M, R M ≤ R₀ + theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M) :
    ∃ cA : ℕ, 0 < cA ∧ ∀ᶠ M in Filter.atTop,
      ((theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M *
          (spielmanWalkScale *
            2 ^ (3 * G M + 2 * (Lw * theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M) +
              2 * R M + 9) *
            ((Lw * theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M + R M + 3) *
              Nat.clog 2 B₀)) : ℕ) : ℝ)
        ≤ (cA : ℝ) * (1 / ε M) * (theorem25LogLog T M : ℝ) := by
  refine geometricFamily_le (mm := mm) (dq₀ := mm * dq₀ + 1) (B := 2 * Lw + 5)
    (C := spielmanWalkScale * 2 ^ (3 * G₀ + 2 * R₀ + 22) * ((Lw + R₀ + 6) * Nat.clog 2 B₀))
    hε hmm (by omega) (two_pow_le_mm_of_floor hfloor (by omega)) ?_
  intro M
  set L := theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M with hLdef
  have hL1 : 1 ≤ L := by rw [hLdef, theorem26ChainLevels]; omega
  have hGM : G M ≤ G₀ + L + 3 := by have := hG M; rw [← hLdef] at this; omega
  have hRM : R M ≤ R₀ + L + 2 := by have := hR M; rw [← hLdef] at this; omega
  have hmono : L * (spielmanWalkScale *
        2 ^ (3 * G M + 2 * (Lw * L) + 2 * R M + 9) * ((Lw * L + R M + 3) * Nat.clog 2 B₀))
      ≤ L * (spielmanWalkScale *
        2 ^ (3 * (G₀ + L + 3) + 2 * (Lw * L) + 2 * (R₀ + L + 2) + 9) *
          ((Lw * L + (R₀ + L + 2) + 3) * Nat.clog 2 B₀)) := by
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_)
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact Nat.mul_le_mul_right _ (by omega)
  exact le_trans hmono (walkTerm_le_geometric (S := spielmanWalkScale) (B₀ := B₀) (Lw := Lw)
    (G₀ := G₀) (R₀ := R₀) (levels := L) hL1)


/-- **The terminal exponent, split at the last level's own statement.**

`2·(S + gap(S) + ⌈log₂cQ⌉ + R + Gw + Lw·levels) + 4` with `S ≤ lastSize + V`: the `lastSize` is the
only part that is not `O(log)` of the rest, and it comes out with the coefficient `2` the terminal's
square demands.  `chainStepGap`'s `4·⌈log₂(S+2)⌉ splits by `clog_add_le_succ`. -/
theorem terminalExponent_le_of_split {c₀ cIn cQ Lw L G R S lastSize V : ℕ}
    (hS : S ≤ lastSize + V) :
    2 * ((S + chainStepGap c₀ cIn S + Nat.clog 2 cQ + R + (G + 1)) + Lw * L) + 4
      ≤ 2 * lastSize + 2 * V
        + 8 * Nat.clog 2 (lastSize + 2) + 8 * Nat.clog 2 (V + 1)
        + 2 * (Nat.clog 2 c₀ + Nat.clog 2 cIn + Nat.clog 2 cQ + R + G + 16)
        + 2 * (Lw * L) := by
  have hgap : chainStepGap c₀ cIn S
      = Nat.clog 2 c₀ + Nat.clog 2 cIn + 4 * Nat.clog 2 (S + 2) + 8 := rfl
  have hlog : Nat.clog 2 (S + 2) ≤ Nat.clog 2 (lastSize + 2) + Nat.clog 2 V + 1 := by
    have h1 : Nat.clog 2 (S + 2) ≤ Nat.clog 2 (lastSize + 2 + V) :=
      Nat.clog_mono_right 2 (by omega)
    have h2 := clog_add_le_succ (lastSize + 2) V
    omega
  have hV : Nat.clog 2 V ≤ Nat.clog 2 (V + 1) := Nat.clog_mono_right 2 (by omega)
  omega

/-- The floor is far above `64·(c+2)`, which is what the damped tail's division needs. -/
theorem sixtyFour_mul_le_of_floor {c Lw mm : ℕ} (hfloor : 2 ^ chainDegreeExponent c Lw ≤ mm) :
    64 * (c + 2) ≤ mm := by
  have h1 : 64 * (c + 2) < 2 ^ (64 * (c + 2)) := Nat.lt_two_pow_self
  have hexp : 64 * (c + 2) ≤ chainDegreeExponent c Lw := by
    simp only [chainDegreeExponent]
    obtain ⟨x, hx⟩ : ∃ x, (c + 2) * (Lw + 2) = x := ⟨_, rfl⟩
    have h2 : 128 * (c + 2) * (Lw + 2) = 128 * x := by rw [mul_assoc, hx]
    have h3 : (c + 2) * 1 ≤ x := by rw [← hx]; exact Nat.mul_le_mul_left _ (by omega)
    rw [h2]
    omega
  have h2 : (2 : ℕ) ^ (64 * (c + 2)) ≤ 2 ^ chainDegreeExponent c Lw :=
    Nat.pow_le_pow_right (by norm_num) hexp
  omega

/-- **The terminal levels' slack, against the three shapes the absorption uses.**

The crossing floor plus the damped accumulated slack, bounded by

  `⌈log₂(⌈log₂q₀⌉+2)⌉/8 + κ₁·(⌈log₂(lastSize+2)⌉ + ⌈log₂(⌈log₂(⌈log₂q₀⌉+2)⌉+levels+2)⌉) + κ₂·levels + κ₃`

The three destinations are `exists_terminalLast_le_bracket`'s `u` (the first summand, whose
`2`-power squares to `O(log₂log₂T)`), its `X` (the two logarithms, which are `O(log(ε·log₂log₂T))` and
`O(log₂log₂log₂log₂T)`), and the geometric collapse `levels_mul_two_pow_le` (the rest).

The proof is arithmetic only.  Every step is a `Nat.clog` bookkeeping move on the definitions of
`chainStepSlack`, `chainStepGap`, `chainSlackBound` and `chainCrossBits`:

* `crossFloor ≤ 2·c·mm·⌈log₂mm⌉ + 8(G+R+Lw·levels) ≤ κ₃ + (16+8Lw)·levels`, by the witness bounds;
* `chainStepSlack … (mm·(crossFloor+lastSize+1) + W) ≤ (c+2)(4·⌈log₂(cap+2)⌉ + C₀)`
  (`chainStepSlack_le`), and `cap+2 = mm·(lastSize+1) + (mm·crossFloor + W + 2)` splits by
  `clog_add_le_succ`, the first factor by `clog_mul_le_add` into `⌈log₂mm⌉ + ⌈log₂(lastSize+2)⌉` and
  the second by `mm·crossFloor + W + 2 ≤ κ·(P + levels + 1)` into `⌈log₂κ⌉ + Q`;
* `C₀ = ⌈log₂mm⌉+⌈log₂c₀⌉+⌈log₂cIn⌉+⌈log₂cQ⌉+(G+1)+Dw+20 ≤ κ₃ + (Lw+2)·levels`;
* the damped tail `2·Sm/mm` with `Sm ≤ 4(c+2)·P + 4(c+2)(⌈log₂W⌉+1) + (c+2)C₀ + 1`
  (`clog_add_le_succ` on `A+W+2 = (A+2)+W`), so `(2·Sm)/mm ≤ (8(c+2)P)/mm + 2·rest + 1` and
  `(8(c+2)P)/mm ≤ P/8` because `64(c+2) ≤ mm`, the `c`-dependent part of the floor supplied by
  `sixtyFour_mul_le_of_floor`. -/
theorem exists_terminalSlack_le (c c₀ cIn cQ mm Lw G₀ R₀ : ℕ)
    (h64 : 64 * (c + 2) ≤ mm) :
    ∃ κ₃ : ℕ, ∀ L G Γ R Dw A crossFloor lastSize : ℕ,
      G ≤ G₀ + L → Γ ≤ G₀ + L → R ≤ R₀ + L → Dw ≤ Lw * L + R →
      crossFloor ≤ 2 * (c * mm * Nat.clog 2 mm) + 8 * (G + R + Lw * L) →
      crossFloor
          + (chainStepSlack c c₀ cIn cQ mm
                (mm * (crossFloor + lastSize + 1)
                  + chainSlackBound c c₀ cIn cQ mm Dw Γ A) Dw Γ + 1
              + 2 * (chainStepSlack c c₀ cIn cQ mm
                    (A + chainSlackBound c c₀ cIn cQ mm Dw Γ A) Dw Γ + 1) / mm
              + 2 * L)
        ≤ Nat.clog 2 (A + 2) / 8
          + 32 * (c + 2) *
              (Nat.clog 2 (lastSize + 2) + Nat.clog 2 (Nat.clog 2 (A + 2) + L + 2))
          + 32 * (c + 2) * (Lw + 2) * L + κ₃ ∧
      Nat.clog 2 (crossFloor
          + (chainStepSlack c c₀ cIn cQ mm
                (mm * (crossFloor + lastSize + 1)
                  + chainSlackBound c c₀ cIn cQ mm Dw Γ A) Dw Γ + 1
              + 2 * (chainStepSlack c c₀ cIn cQ mm
                    (A + chainSlackBound c c₀ cIn cQ mm Dw Γ A) Dw Γ + 1) / mm
              + 2 * L) + 1)
        ≤ 32 * (c + 2) *
              (Nat.clog 2 (lastSize + 2) + Nat.clog 2 (Nat.clog 2 (A + 2) + L + 2)) + κ₃ := by
  -- the constants, as opaque atoms
  obtain ⟨Cst, hCst⟩ : ∃ Cst, Nat.clog 2 mm + Nat.clog 2 c₀ + Nat.clog 2 cIn + Nat.clog 2 cQ
      = Cst := ⟨_, rfl⟩
  obtain ⟨E₀, hE₀⟩ : ∃ E₀, Cst + 20 + G₀ + R₀ = E₀ := ⟨_, rfl⟩
  obtain ⟨D₁, hD₁⟩ : ∃ D₁, 16 * (c + 2) * ((16 * (c + 2) + 1) * (16 * (c + 2) + 2))
      + 16 * (c + 2) + 8 + 4 * (c + 2) * E₀ = D₁ := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, mm * (2 * (c * mm * Nat.clog 2 mm) + 8 * (G₀ + R₀)) + D₁ + 2
      + 16 * (c + 2) + 8 * mm * (Lw + 2) + 4 * (c + 2) * (Lw + 2) = κ := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, 4 * ((c + 2) * (Nat.clog 2 mm + Nat.clog 2 κ + 1)) + (c + 2) * E₀
      = A₁ := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, 4 * ((c + 2) * (Nat.clog 2 κ + 1)) + (c + 2) * E₀ + 1 = A₂ := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, 2 * (c * mm * Nat.clog 2 mm) + 8 * (G₀ + R₀) + A₁ + 2 * A₂ + 2
      + 8 * (c + 2) + 12 * (c + 2) + 8 * (Lw + 2) + 3 * ((c + 2) * (Lw + 2)) + 2 = μ := ⟨_, rfl⟩
  refine ⟨2 * (c * mm * Nat.clog 2 mm) + 8 * (G₀ + R₀) + A₁ + 2 * A₂ + 2 + Nat.clog 2 μ + 1, ?_⟩
  intro L G Γ R Dw A crossFloor lastSize hG hΓ hR hDw hcf
  -- the per-instance atoms
  obtain ⟨P, hP⟩ : ∃ P, Nat.clog 2 (A + 2) = P := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Nat.clog 2 (lastSize + 2) = Z := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Nat.clog 2 (P + L + 2) = Q := ⟨_, rfl⟩
  obtain ⟨LwL, hLwL⟩ : ∃ LwL, (Lw + 2) * L = LwL := ⟨_, rfl⟩
  obtain ⟨ZQ, hZQ⟩ : ∃ ZQ, (c + 2) * (Z + Q) = ZQ := ⟨_, rfl⟩
  obtain ⟨CL, hCL⟩ : ∃ CL, (c + 2) * LwL = CL := ⟨_, rfl⟩
  obtain ⟨CP, hCP⟩ : ∃ CP, (c + 2) * P = CP := ⟨_, rfl⟩
  have hLwLexp : LwL = Lw * L + 2 * L := by rw [← hLwL]; ring
  have hZQexp : ZQ = (c + 2) * Z + (c + 2) * Q := by rw [← hZQ]; ring
  -- the constant part of `chainStepSlack`
  have hCle : Cst + Γ + Dw + 20 ≤ E₀ + LwL := by omega
  -- the accumulated slack
  have hWform : chainSlackBound c c₀ cIn cQ mm Dw Γ A
      = (16 * (c + 2) * ((16 * (c + 2) + 1) * (16 * (c + 2) + 2)) + 16 * (c + 2) + 8)
        + 16 * (c + 2) * P + 4 * (c + 2) * (Cst + Γ + Dw + 20) := by
    simp only [chainSlackBound, ← hCst, ← hP]
    ring
  have hW : chainSlackBound c c₀ cIn cQ mm Dw Γ A ≤ D₁ + 16 * (c + 2) * P + 4 * ((c + 2) * LwL) := by
    have h1 : 4 * (c + 2) * (Cst + Γ + Dw + 20) ≤ 4 * (c + 2) * (E₀ + LwL) :=
      Nat.mul_le_mul_left _ hCle
    have h2 : 4 * (c + 2) * (E₀ + LwL) = 4 * (c + 2) * E₀ + 4 * ((c + 2) * LwL) := by ring
    omega
  have hκD₁ : D₁ ≤ κ := by omega
  have hκ16 : 16 * (c + 2) ≤ κ := by omega
  have hκ4 : 4 * ((c + 2) * (Lw + 2)) ≤ κ := by
    have h : 4 * (c + 2) * (Lw + 2) = 4 * ((c + 2) * (Lw + 2)) := by ring
    omega
  have hWκ : chainSlackBound c c₀ cIn cQ mm Dw Γ A ≤ κ * (P + L + 2) := by
    have hexp : κ * (P + L + 2) = κ * P + κ * L + 2 * κ := by ring
    have h1 : 16 * (c + 2) * P ≤ κ * P := Nat.mul_le_mul_right _ hκ16
    have h2 : 4 * ((c + 2) * LwL) ≤ κ * L := by
      have h3 : 4 * ((c + 2) * LwL) = 4 * ((c + 2) * (Lw + 2)) * L := by
        rw [← hLwL]; ring
      have h4 : 4 * ((c + 2) * (Lw + 2)) * L ≤ κ * L := Nat.mul_le_mul_right _ hκ4
      omega
    omega
  -- the crossing floor
  have hcf' : crossFloor ≤ 2 * (c * mm * Nat.clog 2 mm) + 8 * (G₀ + R₀) + 8 * LwL := by omega
  have hcfκ : mm * crossFloor + chainSlackBound c c₀ cIn cQ mm Dw Γ A + 2 ≤ κ * (P + L + 2) := by
    have hmul : mm * crossFloor
        ≤ mm * (2 * (c * mm * Nat.clog 2 mm) + 8 * (G₀ + R₀)) + 8 * mm * (Lw + 2) * L := by
      have h1 := Nat.mul_le_mul_left mm hcf'
      have h2 : mm * (2 * (c * mm * Nat.clog 2 mm) + 8 * (G₀ + R₀) + 8 * LwL)
          = mm * (2 * (c * mm * Nat.clog 2 mm) + 8 * (G₀ + R₀)) + 8 * mm * (Lw + 2) * L := by
        rw [← hLwL]; ring
      omega
    have hexp : κ * (P + L + 2) = κ * P + κ * L + 2 * κ := by ring
    have h1 : 16 * (c + 2) * P ≤ κ * P := Nat.mul_le_mul_right _ hκ16
    have hcoef : 8 * mm * (Lw + 2) + 4 * ((c + 2) * (Lw + 2)) ≤ κ := by
      have h : 4 * (c + 2) * (Lw + 2) = 4 * ((c + 2) * (Lw + 2)) := by ring
      omega
    have h23 : 8 * mm * (Lw + 2) * L + 4 * ((c + 2) * LwL) ≤ κ * L := by
      have h4 : 4 * ((c + 2) * LwL) = 4 * ((c + 2) * (Lw + 2)) * L := by rw [← hLwL]; ring
      have h5 : 8 * mm * (Lw + 2) * L + 4 * ((c + 2) * (Lw + 2)) * L
          = (8 * mm * (Lw + 2) + 4 * ((c + 2) * (Lw + 2))) * L := by ring
      have h6 : (8 * mm * (Lw + 2) + 4 * ((c + 2) * (Lw + 2))) * L ≤ κ * L :=
        Nat.mul_le_mul_right _ hcoef
      omega
    have hκc : mm * (2 * (c * mm * Nat.clog 2 mm) + 8 * (G₀ + R₀)) + D₁ + 2 ≤ κ := by omega
    omega
  -- the two logarithms
  have hlogW : Nat.clog 2 (chainSlackBound c c₀ cIn cQ mm Dw Γ A) ≤ Nat.clog 2 κ + Q := by
    have h1 := Nat.clog_mono_right 2 hWκ
    have h2 := clog_mul_le_add κ (P + L + 2)
    omega
  have hlog1 : Nat.clog 2 (mm * (crossFloor + lastSize + 1)
        + chainSlackBound c c₀ cIn cQ mm Dw Γ A + 2)
      ≤ Nat.clog 2 mm + Z + (Nat.clog 2 κ + Q) + 1 := by
    have hsplit : mm * (crossFloor + lastSize + 1) + chainSlackBound c c₀ cIn cQ mm Dw Γ A + 2
        = mm * (lastSize + 1) + (mm * crossFloor + chainSlackBound c c₀ cIn cQ mm Dw Γ A + 2) := by
      ring
    rw [hsplit]
    have h1 := clog_add_le_succ (mm * (lastSize + 1))
      (mm * crossFloor + chainSlackBound c c₀ cIn cQ mm Dw Γ A + 2)
    have h2 : Nat.clog 2 (mm * (lastSize + 1)) ≤ Nat.clog 2 mm + Z := by
      have h3 := clog_mul_le_add mm (lastSize + 1)
      have h4 : Nat.clog 2 (lastSize + 1) ≤ Z := by
        rw [← hZ]; exact Nat.clog_mono_right 2 (by omega)
      omega
    have h5 : Nat.clog 2 (mm * crossFloor + chainSlackBound c c₀ cIn cQ mm Dw Γ A + 2)
        ≤ Nat.clog 2 κ + Q := by
      have h6 := Nat.clog_mono_right 2 hcfκ
      have h7 := clog_mul_le_add κ (P + L + 2)
      omega
    omega
  have hlog2 : Nat.clog 2 (A + chainSlackBound c c₀ cIn cQ mm Dw Γ A + 2)
      ≤ P + (Nat.clog 2 κ + Q) + 1 := by
    have hsplit : A + chainSlackBound c c₀ cIn cQ mm Dw Γ A + 2
        = (A + 2) + chainSlackBound c c₀ cIn cQ mm Dw Γ A := by ring
    rw [hsplit]
    have h1 := clog_add_le_succ (A + 2) (chainSlackBound c c₀ cIn cQ mm Dw Γ A)
    omega
  -- the two per-level slacks
  have hS₁ : chainStepSlack c c₀ cIn cQ mm
        (mm * (crossFloor + lastSize + 1) + chainSlackBound c c₀ cIn cQ mm Dw Γ A) Dw Γ
      ≤ A₁ + 4 * ZQ + CL := by
    have hs := chainStepSlack_le c c₀ cIn cQ mm
      (mm * (crossFloor + lastSize + 1) + chainSlackBound c c₀ cIn cQ mm Dw Γ A) Dw Γ
    have hmono : (c + 2) * (4 * Nat.clog 2 (mm * (crossFloor + lastSize + 1)
            + chainSlackBound c c₀ cIn cQ mm Dw Γ A + 2)
          + Nat.clog 2 mm + Nat.clog 2 c₀ + Nat.clog 2 cIn + Nat.clog 2 cQ + Γ + Dw + 20)
        ≤ (c + 2) * (4 * (Nat.clog 2 mm + Z + (Nat.clog 2 κ + Q) + 1) + Cst + Γ + Dw + 20) := by
      refine Nat.mul_le_mul_left _ ?_
      rw [← hCst]
      omega
    have hval : (c + 2) * (4 * (Nat.clog 2 mm + Z + (Nat.clog 2 κ + Q) + 1) + Cst + Γ + Dw + 20)
        = 4 * ((c + 2) * (Nat.clog 2 mm + Nat.clog 2 κ + 1)) + 4 * ((c + 2) * (Z + Q))
          + (c + 2) * (Cst + Γ + Dw + 20) := by ring
    have hlast : (c + 2) * (Cst + Γ + Dw + 20) ≤ (c + 2) * (E₀ + LwL) :=
      Nat.mul_le_mul_left _ hCle
    have hlastexp : (c + 2) * (E₀ + LwL) = (c + 2) * E₀ + (c + 2) * LwL := by ring
    omega
  have hSm : chainStepSlack c c₀ cIn cQ mm (A + chainSlackBound c c₀ cIn cQ mm Dw Γ A) Dw Γ + 1
      ≤ 4 * CP + 4 * ZQ + A₂ + CL := by
    have hs := chainStepSlack_le c c₀ cIn cQ mm
      (A + chainSlackBound c c₀ cIn cQ mm Dw Γ A) Dw Γ
    have hmono : (c + 2) * (4 * Nat.clog 2 (A + chainSlackBound c c₀ cIn cQ mm Dw Γ A + 2)
          + Nat.clog 2 mm + Nat.clog 2 c₀ + Nat.clog 2 cIn + Nat.clog 2 cQ + Γ + Dw + 20)
        ≤ (c + 2) * (4 * (P + (Nat.clog 2 κ + Q) + 1) + Cst + Γ + Dw + 20) := by
      refine Nat.mul_le_mul_left _ ?_
      rw [← hCst]
      omega
    have hval : (c + 2) * (4 * (P + (Nat.clog 2 κ + Q) + 1) + Cst + Γ + Dw + 20)
        = 4 * ((c + 2) * P) + 4 * ((c + 2) * (Nat.clog 2 κ + 1)) + 4 * ((c + 2) * Q)
          + (c + 2) * (Cst + Γ + Dw + 20) := by ring
    have hlast : (c + 2) * (Cst + Γ + Dw + 20) ≤ (c + 2) * (E₀ + LwL) :=
      Nat.mul_le_mul_left _ hCle
    have hlastexp : (c + 2) * (E₀ + LwL) = (c + 2) * E₀ + (c + 2) * LwL := by ring
    have hQle : (c + 2) * Q ≤ ZQ := by omega
    omega
  -- the damped tail
  have hdamp : 2 * (chainStepSlack c c₀ cIn cQ mm
        (A + chainSlackBound c c₀ cIn cQ mm Dw Γ A) Dw Γ + 1) / mm
      ≤ P / 8 + 2 * (4 * ZQ + A₂ + CL) + 1 := by
    have hle : 2 * (chainStepSlack c c₀ cIn cQ mm
          (A + chainSlackBound c c₀ cIn cQ mm Dw Γ A) Dw Γ + 1)
        ≤ 8 * (c + 2) * P + 2 * (4 * ZQ + A₂ + CL) := by
      have h : 8 * (c + 2) * P = 8 * CP := by rw [← hCP]; ring
      omega
    have hdiv1 : 2 * (chainStepSlack c c₀ cIn cQ mm
          (A + chainSlackBound c c₀ cIn cQ mm Dw Γ A) Dw Γ + 1) / mm
        ≤ (8 * (c + 2) * P + 2 * (4 * ZQ + A₂ + CL)) / mm := Nat.div_le_div_right hle
    have hdiv2 := Nat.add_div_le_div_add_div_add_one (8 * (c + 2) * P) (2 * (4 * ZQ + A₂ + CL)) mm
    have hdiv3 : 2 * (4 * ZQ + A₂ + CL) / mm ≤ 2 * (4 * ZQ + A₂ + CL) := Nat.div_le_self _ _
    have hdiv4 : 8 * (c + 2) * P / mm ≤ P / 8 := by
      have hpos : 0 < 8 * (c + 2) := by omega
      have h1 : 8 * (c + 2) * P / mm ≤ 8 * (c + 2) * P / (8 * (c + 2) * 8) := by
        refine Nat.div_le_div_left ?_ (by positivity)
        omega
      have h2 : 8 * (c + 2) * P / (8 * (c + 2) * 8) = P / 8 := Nat.mul_div_mul_left _ _ hpos
      omega
    omega
  have hg1 : 32 * (c + 2) * (Z + Q) = 32 * ZQ := by rw [← hZQ]; ring
  have hg2 : 32 * (c + 2) * (Lw + 2) * L = 32 * CL := by rw [← hCL, ← hLwL]; ring
  have hg3 : 8 * LwL ≤ 4 * CL := by
    have h : 8 * LwL ≤ 4 * (c + 2) * LwL := Nat.mul_le_mul_right _ (by omega)
    have h2 : 4 * (c + 2) * LwL = 4 * ((c + 2) * LwL) := by ring
    omega
  have hg4 : 2 * L ≤ LwL := by
    have h : 2 * L ≤ (Lw + 2) * L := Nat.mul_le_mul_right _ (by omega)
    omega
  have hg5 : LwL ≤ CL := by
    have h : 1 * LwL ≤ (c + 2) * LwL := Nat.mul_le_mul_right _ (by omega)
    omega
  rw [hP, hZ, hQ]
  refine ⟨by omega, ?_⟩
  -- the second clause: the slack's own logarithm
  have hμle : crossFloor +
      (chainStepSlack c c₀ cIn cQ mm
            (mm * (crossFloor + lastSize + 1) + chainSlackBound c c₀ cIn cQ mm Dw Γ A) Dw Γ + 1
          + 2 * (chainStepSlack c c₀ cIn cQ mm
                (A + chainSlackBound c c₀ cIn cQ mm Dw Γ A) Dw Γ + 1) / mm
          + 2 * L) + 1 ≤ μ * (P + L + Z + Q + 2) := by
    have hexp : μ * (P + L + Z + Q + 2) = μ * P + μ * L + μ * Z + μ * Q + 2 * μ := by ring
    have hZQ12 : 12 * ZQ = 12 * ((c + 2) * Z) + 12 * ((c + 2) * Q) := by rw [← hZQ]; ring
    have h12Z : 12 * ((c + 2) * Z) ≤ μ * Z := by
      have h : 12 * ((c + 2) * Z) = (12 * (c + 2)) * Z := by ring
      have h2 : (12 * (c + 2)) * Z ≤ μ * Z := Nat.mul_le_mul_right _ (by omega)
      omega
    have h12Q : 12 * ((c + 2) * Q) ≤ μ * Q := by
      have h : 12 * ((c + 2) * Q) = (12 * (c + 2)) * Q := by ring
      have h2 : (12 * (c + 2)) * Q ≤ μ * Q := Nat.mul_le_mul_right _ (by omega)
      omega
    have hPμ : P ≤ μ * P := Nat.le_mul_of_pos_left _ (by omega)
    have hLcoef : 8 * (Lw + 2) + 3 * ((c + 2) * (Lw + 2)) + 2 ≤ μ := by omega
    have hLsum : 8 * LwL + 3 * CL + 2 * L ≤ μ * L := by
      have h1 : 8 * LwL = 8 * (Lw + 2) * L := by rw [← hLwL]; ring
      have h2 : 3 * CL = 3 * ((c + 2) * (Lw + 2)) * L := by rw [← hCL, ← hLwL]; ring
      have h3 : 8 * (Lw + 2) * L + 3 * ((c + 2) * (Lw + 2)) * L + 2 * L
          = (8 * (Lw + 2) + 3 * ((c + 2) * (Lw + 2)) + 2) * L := by ring
      have h4 : (8 * (Lw + 2) + 3 * ((c + 2) * (Lw + 2)) + 2) * L ≤ μ * L :=
        Nat.mul_le_mul_right _ hLcoef
      omega
    have hconst : 2 * (c * mm * Nat.clog 2 mm) + 8 * (G₀ + R₀) + A₁ + 2 * A₂ + 3 ≤ μ := by
      omega
    have hPd : P / 8 ≤ P := Nat.div_le_self _ _
    omega
  have hlogμ := Nat.clog_mono_right 2 hμle
  have hsplitμ : Nat.clog 2 (μ * (P + L + Z + Q + 2))
      ≤ Nat.clog 2 μ + Nat.clog 2 (P + L + Z + Q + 2) := clog_mul_le_add _ _
  have hsplit2 : Nat.clog 2 (P + L + Z + Q + 2) ≤ Nat.clog 2 (P + L + 2) + Nat.clog 2 (Z + Q) + 1 := by
    have h1 : P + L + Z + Q + 2 = (P + L + 2) + (Z + Q) := by ring
    rw [h1]
    exact clog_add_le_succ _ _
  have hZQself : Nat.clog 2 (Z + Q) ≤ Z + Q := clog_base_le_self (by norm_num) _
  have hQdef : Nat.clog 2 (P + L + 2) = Q := hQ
  have hfin : Z + Q + Q ≤ 32 * ZQ := by
    have h : Z + Q ≤ (c + 2) * (Z + Q) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  omega


/-- **The level count is `log₂log₂log₂T + O(1)`**, the form the polylogarithmic factor needs.

`theorem26ChainLevels_le_clog` with `2·dq₀·LL + 1 ≤ (2·dq₀+1)(LL+1)` and
`⌈log₂(LL+1)⌉ ≤ log₂log₂log₂T`. -/
theorem theorem26ChainLevels_le_logLogLog {mm dq₀ k : ℕ} (hmm : 2 ≤ mm) {T : ℕ → ℕ} {ε : ℕ → ℝ}
    (hε : Theorem26EpsilonAdmissible T ε) (M : ℕ) :
    theorem26ChainLevels mm dq₀ k ε M
      ≤ Nat.clog 2 (2 * dq₀ + 1) + theorem26LogLogLog T M + k := by
  have h := theorem26ChainLevels_le_clog (mm := mm) (dq₀ := dq₀) (k := k) hmm hε M
  have h1 : 2 * dq₀ * theorem25LogLog T M + 1 ≤ (2 * dq₀ + 1) * (theorem25LogLog T M + 1) := by
    nlinarith [Nat.zero_le dq₀, Nat.zero_le (theorem25LogLog T M)]
  have h2 : Nat.clog 2 (2 * dq₀ * theorem25LogLog T M + 1)
      ≤ Nat.clog 2 (2 * dq₀ + 1) + Nat.clog 2 (theorem25LogLog T M + 1) :=
    le_trans (Nat.clog_mono_right 2 h1) (clog_mul_le_add _ _)
  have h3 : Nat.clog 2 (theorem25LogLog T M + 1) ≤ theorem26LogLogLog T M := by
    rw [theorem26LogLogLog]
    exact Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by norm_num) _).le
  omega

/-- **`⌈log₂⌈log₂q₀⌉⌉ is `log₂log₂log₂T + O(1)`**, the other polylogarithmic factor. -/
theorem clog_clog_le_logLogLog {T : ℕ → ℕ} {M mm cq₀ dq₀ A : ℕ}
    (hA : A ≤ 3 * mm + mm * Nat.clog 2 cq₀ + mm * dq₀ * theorem25LogLog T M) :
    Nat.clog 2 (A + 2)
      ≤ Nat.clog 2 (3 * mm + mm * Nat.clog 2 cq₀ + mm * dq₀ + 2) + theorem26LogLogLog T M := by
  have h1 : A + 2
      ≤ (3 * mm + mm * Nat.clog 2 cq₀ + mm * dq₀ + 2) * (theorem25LogLog T M + 1) := by
    have hexp : (3 * mm + mm * Nat.clog 2 cq₀ + mm * dq₀ + 2) * (theorem25LogLog T M + 1)
        = (3 * mm + mm * Nat.clog 2 cq₀ + 2) * theorem25LogLog T M
          + mm * dq₀ * theorem25LogLog T M
          + (3 * mm + mm * Nat.clog 2 cq₀ + mm * dq₀ + 2) := by ring
    omega
  have h2 : Nat.clog 2 (A + 2)
      ≤ Nat.clog 2 (3 * mm + mm * Nat.clog 2 cq₀ + mm * dq₀ + 2)
        + Nat.clog 2 (theorem25LogLog T M + 1) :=
    le_trans (Nat.clog_mono_right 2 h1) (clog_mul_le_add _ _)
  have h3 : Nat.clog 2 (theorem25LogLog T M + 1) ≤ theorem26LogLogLog T M := by
    rw [theorem26LogLogLog]
    exact Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by norm_num) _).le
  omega

/-- **Every level's presented instance is `O(log₂log₂T)` bits.**

`clog_presentedInstance_le` at the cap `⌈log₂q₀⌉ + chainSlackBound`, with `⌈log₂z⌉ ≤ z` used on the
gap's own logarithm: the whole bound is then linear in `⌈log₂q₀⌉`, the accumulated slack and the
level count, and all three are `O(log₂log₂T)`, the first two by the polylog class and
`chainSlackBound`'s formula, the third by `theorem26ChainLevels_le_clog`.

This is `theorem26_levelSize_le`'s statement transported from `q₀` itself to the chain's later
statements, which need not be below `q₀` because the packaging factor may enlarge them, so the class
has to be inflated by the slack.  Everything is a monotonicity step plus `⌈log₂z⌉ ≤ z`.  The bound
must be linear in `log₂log₂T` with a constant independent of `M`, which is why
`theorem26ChainLevels_le_clog` and not the level count itself appears. -/
theorem exists_levelSize_bound (T : ℕ → ℕ) (ε : ℕ → ℝ) (hε : Theorem26EpsilonAdmissible T ε)
    (c c₀ cIn cQ mm Lw cq₀ dq₀ G₀ R₀ : ℕ) (hmm : 2 ≤ mm) :
    ∃ K₁ : ℕ, 0 < K₁ ∧ ∀ M A Γ R Dw x : ℕ,
      A ≤ 3 * mm + mm * Nat.clog 2 cq₀ + mm * dq₀ * theorem25LogLog T M →
      Γ ≤ G₀ + theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M →
      R ≤ R₀ + theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M →
      Dw ≤ Lw * theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M + R →
      Nat.clog 2 x ≤ A + chainSlackBound c c₀ cIn cQ mm Dw Γ A →
      Nat.clog 2 (c₀ * decisionBudget cIn x) ≤ K₁ * theorem25LogLog T M := by
  obtain ⟨P₀, hP₀⟩ : ∃ P₀, 3 * mm + mm * Nat.clog 2 cq₀ = P₀ := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K, 16 * (c + 2) = K := ⟨_, rfl⟩
  obtain ⟨K', hK'def⟩ : ∃ K', 4 * (c + 2) = K' := ⟨_, rfl⟩
  obtain ⟨E₀, hE₀⟩ : ∃ E₀, Nat.clog 2 mm + Nat.clog 2 c₀ + Nat.clog 2 cIn + Nat.clog 2 cQ
      + 20 + G₀ + R₀ = E₀ := ⟨_, rfl⟩
  obtain ⟨D₀, hD₀⟩ : ∃ D₀, K * ((K + 1) * (K + 2)) + K + 8 = D₀ := ⟨_, rfl⟩
  obtain ⟨a, hadef⟩ : ∃ a, P₀ + D₀ + K * (P₀ + 2) + K' * E₀ + 3 * (K' * (Lw + 2)) = a := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b, mm * dq₀ + K * (mm * dq₀)
      + 2 * (K' * ((Lw + 2) * (mm * dq₀ + 1))) = b := ⟨_, rfl⟩
  refine ⟨5 * a + 5 * b + (Nat.clog 2 c₀ + Nat.clog 2 cIn + 16) + 1, by omega, ?_⟩
  intro M A Γ R Dw x hA hΓ hR hDw hx
  have hLL1 : 1 ≤ theorem25LogLog T M := by rw [theorem25LogLog]; omega
  -- the level count, crudely, in `ℕ`
  have hLnat : theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M
      ≤ 2 * (mm * dq₀ + 1) * theorem25LogLog T M + 3 := by
    have h := theorem26ChainLevels_le_clog (mm := mm) (dq₀ := mm * dq₀ + 1) (k := 2) hmm hε M
    have h2 : Nat.clog 2 (2 * (mm * dq₀ + 1) * theorem25LogLog T M + 1)
        ≤ 2 * (mm * dq₀ + 1) * theorem25LogLog T M + 1 := clog_base_le_self (by norm_num) _
    omega
  -- the accumulated slack, crudely
  have hC₀ : Nat.clog 2 mm + Nat.clog 2 c₀ + Nat.clog 2 cIn + Nat.clog 2 cQ + Γ + Dw + 20
      ≤ E₀ + (Lw + 2) * theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M := by
    have hmul : (Lw + 2) * theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M
        = Lw * theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M
          + theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M
          + theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M := by ring
    omega
  have hclogA : Nat.clog 2 (A + 2) ≤ A + 2 := clog_base_le_self (by norm_num) _
  have hWform : chainSlackBound c c₀ cIn cQ mm Dw Γ A
      = D₀ + K * Nat.clog 2 (A + 2)
        + K' * (Nat.clog 2 mm + Nat.clog 2 c₀ + Nat.clog 2 cIn + Nat.clog 2 cQ + Γ + Dw + 20) := by
    simp only [chainSlackBound, ← hD₀, ← hKdef, ← hK'def]
    ring
  have hW : chainSlackBound c c₀ cIn cQ mm Dw Γ A
      ≤ D₀ + K * (A + 2)
        + K' * (E₀ + (Lw + 2) * theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M) := by
    rw [hWform]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hclogA) _)
      (Nat.mul_le_mul_left _ hC₀)
  -- the two products, expanded
  have hKA : K * (A + 2) ≤ K * (P₀ + 2) + K * (mm * dq₀) * theorem25LogLog T M := by
    have h1 : A + 2 ≤ (P₀ + 2) + mm * dq₀ * theorem25LogLog T M := by omega
    have h2 := Nat.mul_le_mul_left K h1
    have h3 : K * ((P₀ + 2) + mm * dq₀ * theorem25LogLog T M)
        = K * (P₀ + 2) + K * (mm * dq₀) * theorem25LogLog T M := by ring
    omega
  have hKL : K' * (E₀ + (Lw + 2) * theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M)
      ≤ K' * E₀ + 3 * (K' * (Lw + 2))
        + 2 * (K' * ((Lw + 2) * (mm * dq₀ + 1))) * theorem25LogLog T M := by
    have h1 : (Lw + 2) * theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M
        ≤ (Lw + 2) * (2 * (mm * dq₀ + 1) * theorem25LogLog T M + 3) :=
      Nat.mul_le_mul_left _ hLnat
    have h2 : E₀ + (Lw + 2) * theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M
        ≤ E₀ + (Lw + 2) * (2 * (mm * dq₀ + 1) * theorem25LogLog T M + 3) := by omega
    have h3 := Nat.mul_le_mul_left K' h2
    have h4 : K' * (E₀ + (Lw + 2) * (2 * (mm * dq₀ + 1) * theorem25LogLog T M + 3))
        = K' * E₀ + 3 * (K' * (Lw + 2))
          + 2 * (K' * ((Lw + 2) * (mm * dq₀ + 1))) * theorem25LogLog T M := by ring
    omega
  -- `A + W ≤ a + b·log₂log₂T`
  have hAW : A + chainSlackBound c c₀ cIn cQ mm Dw Γ A ≤ a + b * theorem25LogLog T M := by
    have hbexp : b * theorem25LogLog T M
        = mm * dq₀ * theorem25LogLog T M + K * (mm * dq₀) * theorem25LogLog T M
          + 2 * (K' * ((Lw + 2) * (mm * dq₀ + 1))) * theorem25LogLog T M := by
      rw [← hbdef]; ring
    omega
  -- the presented instance
  have hgap : Nat.clog 2 (c₀ * decisionBudget cIn x)
      ≤ Nat.clog 2 x + (Nat.clog 2 c₀ + Nat.clog 2 cIn
        + 4 * Nat.clog 2 (A + chainSlackBound c c₀ cIn cQ mm Dw Γ A + 2) + 8) :=
    clog_presentedInstance_le hx
  have hclogW : Nat.clog 2 (A + chainSlackBound c c₀ cIn cQ mm Dw Γ A + 2)
      ≤ A + chainSlackBound c c₀ cIn cQ mm Dw Γ A + 2 := clog_base_le_self (by norm_num) _
  have hfive : Nat.clog 2 (c₀ * decisionBudget cIn x)
      ≤ 5 * (a + b * theorem25LogLog T M) + (Nat.clog 2 c₀ + Nat.clog 2 cIn + 16) := by
    omega
  have hlast : 5 * (a + b * theorem25LogLog T M) + (Nat.clog 2 c₀ + Nat.clog 2 cIn + 16)
      ≤ (5 * a + 5 * b + (Nat.clog 2 c₀ + Nat.clog 2 cIn + 16) + 1) * theorem25LogLog T M := by
    have hexp : (5 * a + 5 * b + (Nat.clog 2 c₀ + Nat.clog 2 cIn + 16) + 1)
          * theorem25LogLog T M
        = 5 * a * theorem25LogLog T M + 5 * b * theorem25LogLog T M
          + (Nat.clog 2 c₀ + Nat.clog 2 cIn + 16) * theorem25LogLog T M
          + theorem25LogLog T M := by ring
    have h1 : 5 * a ≤ 5 * a * theorem25LogLog T M :=
      Nat.le_mul_of_pos_right _ (by omega)
    have h2 : Nat.clog 2 c₀ + Nat.clog 2 cIn + 16
        ≤ (Nat.clog 2 c₀ + Nat.clog 2 cIn + 16) * theorem25LogLog T M :=
      Nat.le_mul_of_pos_right _ (by omega)
    have h3 : 5 * (b * theorem25LogLog T M) = 5 * b * theorem25LogLog T M := by ring
    omega
  omega


/-- **The terminal family, in `exists_terminalLast_le_bracket`'s shape.**

The exponent's five parts go to five different places: `2·lastSize` to `Λ^{2ε/mm}`
(`two_pow_lastLevelSize_le`), `P/4` to the `u` whose square is `O(log₂log₂T)`, `κ₅·(Z+Q)` to the
polylogarithmic `X`, `κ₆·levels` together with the prefactor `levels` to the `1/ε`
(`levels_mul_two_pow_le`), and `κ₇` to the constant. -/
theorem terminalFamily_le {T : ℕ → ℕ} {ε : ℕ → ℝ}
    {mm dq₀ cR C₂ κ₅ κ₆ κ₇ L A lastSize P Z Q M Ex : ℕ}
    (hmm : 2 ≤ mm) (hε0 : 0 < ε M) (hε1 : ε M ≤ 1)
    (hK : 2 ^ (κ₆ + 1) ≤ mm)
    (hL : L = theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M)
    (hlastSize : lastSize = A / mm ^ (L - 1))
    (hA : A ≤ mm * (C₂ + dq₀ * theorem25LogLog T M))
    (hEx : Ex ≤ 2 * lastSize + P / 4 + κ₅ * (Z + Q) + κ₆ * L + κ₇) :
    ((L * (cR * 2 ^ Ex) : ℕ) : ℝ)
      ≤ ((cR * 2 ^ κ₇ * 2 ^ (2 * C₂ + 1) * (mm ^ 3 * (mm * dq₀ + 1 + 1)) : ℕ) : ℝ) *
          (Real.rpow (theorem25Log T M : ℝ) (2 * ε M / mm)
            * ((2 ^ (P / 4) : ℕ) : ℝ) * ((2 ^ (κ₅ * (Z + Q)) : ℕ) : ℝ)) * (1 / ε M) := by
  -- the `ℕ` factorisation of the exponent
  have hnat : L * (cR * 2 ^ Ex)
      ≤ (cR * 2 ^ κ₇) * (2 ^ (2 * lastSize) *
          (2 ^ (P / 4) * (2 ^ (κ₅ * (Z + Q)) * (L * 2 ^ (κ₆ * L))))) := by
    have hpow : (2 : ℕ) ^ Ex
        ≤ 2 ^ (2 * lastSize) * (2 ^ (P / 4) * (2 ^ (κ₅ * (Z + Q)) * (2 ^ (κ₆ * L) * 2 ^ κ₇))) := by
      calc (2 : ℕ) ^ Ex
          ≤ 2 ^ (2 * lastSize + P / 4 + κ₅ * (Z + Q) + κ₆ * L + κ₇) :=
            Nat.pow_le_pow_right (by norm_num) hEx
        _ = 2 ^ (2 * lastSize) * (2 ^ (P / 4) * (2 ^ (κ₅ * (Z + Q)) * (2 ^ (κ₆ * L) * 2 ^ κ₇))) := by
            rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
            congr 1
            omega
    calc L * (cR * 2 ^ Ex)
        ≤ L * (cR * (2 ^ (2 * lastSize) *
            (2 ^ (P / 4) * (2 ^ (κ₅ * (Z + Q)) * (2 ^ (κ₆ * L) * 2 ^ κ₇))))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
      _ = (cR * 2 ^ κ₇) * (2 ^ (2 * lastSize) *
            (2 ^ (P / 4) * (2 ^ (κ₅ * (Z + Q)) * (L * 2 ^ (κ₆ * L))))) := by ring
  -- the two real-valued absorptions
  have hge : (mm : ℝ) * (((mm * dq₀ + 1 : ℕ) : ℝ) / ε M) ≤ (mm : ℝ) ^ (L - 1) := by
    rw [hL]
    exact theorem26ChainLevels_pow_ge_mul (mm := mm) (dq₀ := mm * dq₀ + 1) hmm
  have hlast : ((2 ^ (2 * lastSize) : ℕ) : ℝ)
      ≤ ((2 ^ (2 * C₂ + 1) : ℕ) : ℝ) * Real.rpow (theorem25Log T M : ℝ) (2 * ε M / (mm : ℝ)) := by
    rw [hlastSize]
    exact two_pow_lastLevelSize_le (T := T) (ε := ε) (mm := mm) (dq₀ := dq₀) (A := A)
      (L1 := L - 1) (C := C₂) (M := M) hmm hε0 hε1 hge hA
  have hcoll : ((L * 2 ^ (κ₆ * L) : ℕ) : ℝ)
      ≤ ((mm ^ 3 * (mm * dq₀ + 1 + 1) : ℕ) : ℝ) * (1 / ε M) := by
    rw [hL]
    exact levels_mul_two_pow_le (mm := mm) (dq₀ := mm * dq₀ + 1) (K := κ₆) hmm (by omega) hK
      hε0 hε1
  have h0 : (0 : ℝ) ≤ ((2 ^ (P / 4) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ ((2 ^ (κ₅ * (Z + Q)) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ ((cR * 2 ^ κ₇ : ℕ) : ℝ) := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ Real.rpow (theorem25Log T M : ℝ) (2 * ε M / (mm : ℝ)) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h4 : (0 : ℝ) ≤ ((2 ^ (2 * C₂ + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ ((mm ^ 3 * (mm * dq₀ + 1 + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h6 : (0 : ℝ) ≤ 1 / ε M := by positivity
  have h7 : (0 : ℝ) ≤ ((2 ^ (2 * lastSize) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h8 : (0 : ℝ) ≤ ((L * 2 ^ (κ₆ * L) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnatR : ((L * (cR * 2 ^ Ex) : ℕ) : ℝ)
      ≤ ((cR * 2 ^ κ₇ : ℕ) : ℝ) * (((2 ^ (2 * lastSize) : ℕ) : ℝ) *
          (((2 ^ (P / 4) : ℕ) : ℝ) * (((2 ^ (κ₅ * (Z + Q)) : ℕ) : ℝ) *
            ((L * 2 ^ (κ₆ * L) : ℕ) : ℝ)))) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hnat
    push_cast at h ⊢
    linarith
  have hprod : ((cR * 2 ^ κ₇ : ℕ) : ℝ) * (((2 ^ (2 * lastSize) : ℕ) : ℝ) *
        (((2 ^ (P / 4) : ℕ) : ℝ) * (((2 ^ (κ₅ * (Z + Q)) : ℕ) : ℝ) *
          ((L * 2 ^ (κ₆ * L) : ℕ) : ℝ))))
      ≤ ((cR * 2 ^ κ₇ : ℕ) : ℝ) * ((((2 ^ (2 * C₂ + 1) : ℕ) : ℝ) *
          Real.rpow (theorem25Log T M : ℝ) (2 * ε M / (mm : ℝ))) *
          (((2 ^ (P / 4) : ℕ) : ℝ) * (((2 ^ (κ₅ * (Z + Q)) : ℕ) : ℝ) *
            (((mm ^ 3 * (mm * dq₀ + 1 + 1) : ℕ) : ℝ) * (1 / ε M))))) := by
    refine mul_le_mul_of_nonneg_left ?_ h2
    refine mul_le_mul hlast ?_ (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcoll h1) h0
  have hring : ((cR * 2 ^ κ₇ : ℕ) : ℝ) * ((((2 ^ (2 * C₂ + 1) : ℕ) : ℝ) *
        Real.rpow (theorem25Log T M : ℝ) (2 * ε M / (mm : ℝ))) *
        (((2 ^ (P / 4) : ℕ) : ℝ) * (((2 ^ (κ₅ * (Z + Q)) : ℕ) : ℝ) *
          (((mm ^ 3 * (mm * dq₀ + 1 + 1) : ℕ) : ℝ) * (1 / ε M)))))
      = ((cR * 2 ^ κ₇ * 2 ^ (2 * C₂ + 1) * (mm ^ 3 * (mm * dq₀ + 1 + 1)) : ℕ) : ℝ) *
          (Real.rpow (theorem25Log T M : ℝ) (2 * ε M / (mm : ℝ))
            * ((2 ^ (P / 4) : ℕ) : ℝ) * ((2 ^ (κ₅ * (Z + Q)) : ℕ) : ℝ)) * (1 / ε M) := by
    push_cast
    ring
  linarith [hnatR, hprod, hring.le, hring.ge]


/-- **The damped factor's square is linear in `log₂log₂T`.**

`(2^{P/4})² ≤ 2^P ≤ 2(⌈log₂q₀⌉+2)`, and the polylog class makes that `O(log₂log₂T)`.  This is the
`u` of `exists_terminalLast_le_bracket`, and the reason the level-`0` slack has to reach the terminal
levels *divided* by `mm`. -/
theorem two_pow_clog_sq_le {T : ℕ → ℕ} {M mm dq₀ C₂ A : ℕ}
    (hA : A ≤ mm * (C₂ + dq₀ * theorem25LogLog T M)) :
    ((2 ^ (Nat.clog 2 (A + 2) / 4) : ℕ) : ℝ) ^ 2
      ≤ ((2 * mm * C₂ + 4 + 2 * mm * dq₀ : ℕ) : ℝ) * ((theorem25LogLog T M : ℝ) + 1) := by
  have hnat : (2 ^ (Nat.clog 2 (A + 2) / 4)) ^ 2 ≤ 2 * (A + 2) := by
    have h1 : (2 ^ (Nat.clog 2 (A + 2) / 4) : ℕ) ^ 2 = 2 ^ (2 * (Nat.clog 2 (A + 2) / 4)) := by
      rw [← pow_mul]
      congr 1
      ring
    have h2 : (2 : ℕ) ^ (2 * (Nat.clog 2 (A + 2) / 4)) ≤ 2 ^ Nat.clog 2 (A + 2) := by
      refine Nat.pow_le_pow_right (by norm_num) ?_
      omega
    have h3 : (2 : ℕ) ^ Nat.clog 2 (A + 2) ≤ 2 * (A + 2) := pow_clog_le_mul (by norm_num) (by omega)
    omega
  have hgen : ∀ x z LL A' : ℕ, A' ≤ x + z * LL → 2 * (A' + 2) ≤ (2 * x + 4 + 2 * z) * (LL + 1) := by
    intro x z LL A' h
    nlinarith [h, Nat.zero_le z, Nat.zero_le LL, Nat.zero_le x]
  have hA' : A ≤ mm * C₂ + (mm * dq₀) * theorem25LogLog T M := by
    have h : mm * (C₂ + dq₀ * theorem25LogLog T M)
        = mm * C₂ + (mm * dq₀) * theorem25LogLog T M := by ring
    omega
  have hclass : 2 * (A + 2) ≤ (2 * mm * C₂ + 4 + 2 * mm * dq₀) * (theorem25LogLog T M + 1) := by
    have h := hgen (mm * C₂) (mm * dq₀) (theorem25LogLog T M) A hA'
    have heq : 2 * (mm * C₂) + 4 + 2 * (mm * dq₀) = 2 * mm * C₂ + 4 + 2 * mm * dq₀ := by ring
    rw [heq] at h
    exact h
  have hcast : ((2 ^ (Nat.clog 2 (A + 2) / 4) : ℕ) : ℝ) ^ 2
      = (((2 ^ (Nat.clog 2 (A + 2) / 4)) ^ 2 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  have h := (Nat.cast_le (α := ℝ)).mpr (le_trans hnat hclass)
  push_cast at h ⊢
  linarith

/-- **The polylogarithmic factor, against `(ε·log₂log₂T + log₂log₂log₂T + 2)^{2κ}`.**

`2^{⌈log₂z⌉} ≤ 2z` applied to both logarithms.  This is the `X` of
`exists_terminalLast_le_bracket`; the two arguments are the last level's own statement — `O(ε·LL)`,
which is where the bottom of the `ε` range is saved — and `P + levels`, which is `O(LLL)`. -/
theorem two_pow_polylog_le {T : ℕ → ℕ} {ε : ℕ → ℝ} {M κ₅ lastSize P L c₁ c₂ : ℕ}
    (hz : (2 : ℝ) * ((lastSize : ℝ) + 2)
      ≤ (c₁ : ℝ) * (ε M * (theorem25LogLog T M : ℝ) + (theorem26LogLogLog T M : ℝ) + 2))
    (hq : (2 : ℝ) * ((P : ℝ) + (L : ℝ) + 2)
      ≤ (c₂ : ℝ) * (ε M * (theorem25LogLog T M : ℝ) + (theorem26LogLogLog T M : ℝ) + 2))
    (hy : (0 : ℝ) ≤ ε M * (theorem25LogLog T M : ℝ) + (theorem26LogLogLog T M : ℝ) + 2) :
    ((2 ^ (κ₅ * (Nat.clog 2 (lastSize + 2) + Nat.clog 2 (P + L + 2))) : ℕ) : ℝ)
      ≤ ((c₁ ^ κ₅ * c₂ ^ κ₅ : ℕ) : ℝ) *
          (ε M * (theorem25LogLog T M : ℝ) + (theorem26LogLogLog T M : ℝ) + 2) ^ (2 * κ₅) := by
  set y := ε M * (theorem25LogLog T M : ℝ) + (theorem26LogLogLog T M : ℝ) + 2 with hydef
  have hnat : (2 : ℕ) ^ (κ₅ * (Nat.clog 2 (lastSize + 2) + Nat.clog 2 (P + L + 2)))
      ≤ (2 * (lastSize + 2)) ^ κ₅ * (2 * (P + L + 2)) ^ κ₅ := by
    have hz' : (2 : ℕ) ^ Nat.clog 2 (lastSize + 2) ≤ 2 * (lastSize + 2) :=
      pow_clog_le_mul (by norm_num) (by omega)
    have hq' : (2 : ℕ) ^ Nat.clog 2 (P + L + 2) ≤ 2 * (P + L + 2) :=
      pow_clog_le_mul (by norm_num) (by omega)
    calc (2 : ℕ) ^ (κ₅ * (Nat.clog 2 (lastSize + 2) + Nat.clog 2 (P + L + 2)))
        = (2 ^ Nat.clog 2 (lastSize + 2)) ^ κ₅ * (2 ^ Nat.clog 2 (P + L + 2)) ^ κ₅ := by
          rw [← pow_mul, ← pow_mul, ← pow_add]
          congr 1
          ring
      _ ≤ (2 * (lastSize + 2)) ^ κ₅ * (2 * (P + L + 2)) ^ κ₅ :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hz' _) (Nat.pow_le_pow_left hq' _)
  have hcast : (((2 * (lastSize + 2)) ^ κ₅ * (2 * (P + L + 2)) ^ κ₅ : ℕ) : ℝ)
      = ((2 : ℝ) * ((lastSize : ℝ) + 2)) ^ κ₅ * ((2 : ℝ) * ((P : ℝ) + (L : ℝ) + 2)) ^ κ₅ := by
    push_cast; ring
  have hstep : ((2 : ℝ) * ((lastSize : ℝ) + 2)) ^ κ₅ * ((2 : ℝ) * ((P : ℝ) + (L : ℝ) + 2)) ^ κ₅
      ≤ ((c₁ : ℝ) * y) ^ κ₅ * ((c₂ : ℝ) * y) ^ κ₅ :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) hz κ₅)
      (pow_le_pow_left₀ (by positivity) hq κ₅) (by positivity) (by positivity)
  have hfin : ((c₁ : ℝ) * y) ^ κ₅ * ((c₂ : ℝ) * y) ^ κ₅
      = ((c₁ ^ κ₅ * c₂ ^ κ₅ : ℕ) : ℝ) * y ^ (2 * κ₅) := by
    rw [mul_pow, mul_pow, two_mul, pow_add]
    push_cast
    ring
  have hle := (Nat.cast_le (α := ℝ)).mpr hnat
  rw [hcast] at hle
  linarith [hle, hstep, hfin.le, hfin.ge]


/-- **The last level's statement against the polylogarithmic scale**, the `X`-hypothesis's first
half, isolated so that the assembly's `nlinarith` runs in a small context. -/
theorem two_mul_lastSize_add_le {C : ℕ} {ls LL LLL r m : ℝ}
    (hr0 : 0 < r) (hm : 2 ≤ m) (hLL0 : 0 ≤ LL) (hLLL0 : 0 ≤ LLL)
    (hls : 2 * ls ≤ 2 * (C : ℝ) + 2 * r / m * LL) :
    2 * (ls + 2) ≤ (2 * (C : ℝ) + 6) * (r * LL + LLL + 2) := by
  have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) < m := by linarith
  have hstep : 2 * r / m ≤ 2 * r := by
    rw [div_le_iff₀ hm0]
    nlinarith [hr0.le]
  have hdiv : 2 * r / m * LL ≤ 2 * (r * LL) := by nlinarith [hstep, hLL0]
  have hy : r * LL + LLL + 2 ≥ 2 := by nlinarith [hr0.le, hLL0, hLLL0]
  nlinarith [hls, hdiv, hy, hC0, hLL0, hLLL0, hr0.le]

/-- **The two logarithms against the polylogarithmic scale**, the `X`-hypothesis's second half. -/
theorem two_mul_polylog_scale_le {K : ℕ} {P Lr LL LLL r : ℝ}
    (hLLL0 : 0 ≤ LLL) (hrLL : 0 ≤ r * LL)
    (hnat : P + Lr + 2 ≤ (K : ℝ) + 2 * LLL) :
    2 * (P + Lr + 2) ≤ (2 * (K : ℝ) + 4) * (r * LL + LLL + 2) := by
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  have hy : r * LL + LLL + 2 ≥ 2 := by linarith
  nlinarith [hnat, hy, hK0, hLLL0, hrLL]

set_option maxHeartbeats 2000000 in
/-- **The residual estimate: the randomness sum, at fixed parameters.**

`exists_theorem26_chainRandomness` minus its parameter choice.  Everything existential in that
statement has been fixed by `exists_theorem26_chainParameterChoice` and is passed in here, including
the two defining equations (the level count is `theorem26ChainLevels mm (mm·dq₀+1) 2 ε` and the
threshold sequence is `chainThresholdScale` at the witnesses `Gw`, `Rw`), without which this
statement would be false: an abstract `levels` has no relation to `ε`, and an abstract `Θ` no
relation to the Main Construct's threshold.

`hGRle` is needed for the same reason.  Without it `Gw`, `Rw` are constrained only from below (that
is all `exists_pow_two_ge` gives), so this statement would quantify over `Gw M = 2^M`, under which
`chainStepSlack`'s `(c+2)·(… + Gw + Dw + …)` is unbounded in `M` and the conclusion is false.
`exists_theorem26_chainParameterChoice` supplies it by defining the witnesses explicitly.

**Proof.**  The per-level majorants (`mainConstructRecord_le_of_size`, `terminalRecord_le_of_size`),
the split (`chainRand_le_split`), the size control under the descending cap
(`clog_chainQuery_le_of_records_capSeq`, `chainSlackSeq_le`, `chainSlackSeq_le_of_capBound`), the
crossing (`mainConstructBranch_of_chainLandingAt`, `clog_div_pow_le_chainCrossBits`,
`terminalLevel_ge_crossing_or_last`, `clog_div_pow_le_crossFloor`), and the absorptions of the
logarithmic aggregate (`theorem26_logAggregate_le_of_growing`) and of the walk family
(`geometricFamily_le`), against `three_families_le_bracket`.

The terminal family does not land on `(1/ε)·log₂log₂T`: `terminalLevel_ge_crossing_or_last` says
one terminal level can sit below the crossing, the last one, and by
`theorem26ChainLevels_pow_ge_mul` its statement is `Θ(ε·log₂log₂T/mm)` bits, so its record is
`Λ^{2ε/mm}`, which at `ε = 1` is polynomial in `Λ`.  The bracket term that takes it is
`Λ^ε·log₂log₂T`, and `exists_terminalLast_le_bracket` puts it there at every `M` (not eventually,
which matters because `Theorem26EpsilonAdmissible` says nothing about `T` growing).

The ℕ-side bookkeeping that produces that lemma's three hypotheses is `terminalFamily_le`, whose
five parts go to five destinations:

* `u`, with `u² ≤ Cu·(log₂log₂T + 1)` (`two_pow_clog_sq_le`): the level-`0` slack, damped by `mm`
  (`chainSlackSeq_le_of_capBound`), against `2^{⌈log₂⌈log₂q₀⌉⌉} ≤ 2(⌈log₂q₀⌉+2)` and the polylog
  class;
* `X ≤ Cx·(ε·log₂log₂T + log₂log₂log₂T + 2)^K` (`two_pow_polylog_le`): the remaining logarithmic
  factors, `⌈log₂⌉` of the last cap and of the accumulated slack, both `O(log₂log₂log₂T)` by
  `clog_clog_le_logLogLog` and `theorem26ChainLevels_le_logLogLog`;
* the `1/ε`: the collapse `2^{K·levels} ≤ mm^{levels} ≤ mm^{k+1}·⌈dq₀/ε⌉` (`levels_mul_two_pow_le`),
  which is `theorem26_geometricCore`'s step 2.  This is where `c` enters the `mm`-floor: it needs
  `K ≤ log₂mm` with `K = 2·κ₂ + 2·Lw + 4` the coefficient of `levels` in the record's exponent, and
  `κ₂ = 32(c+2)(Lw+2)` from `exists_terminalSlack_le`.  The floor is
  `chainDegreeExponent c Lw = 128(c+2)(Lw+2)+64` and `chainDegreeExponent_ge_collapse` covers it;
* `Λ^{2ε/mm}` (`two_pow_lastLevelSize_le`) and the constant. -/
theorem exists_theorem26_chainRandomnessSum
    (T : ℕ → ℕ) (ε : ℕ → ℝ) (hε : Theorem26EpsilonAdmissible T ε)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (cq₀ dq₀ : ℕ)
    (c c₀ cIn cQ cR B₀ : ℕ) (hc₀ : 0 < c₀) (hcIn : 0 < cIn)
    (θ ρ₀ : ℕ → ℝ) (levels : ℕ → ℕ) (Θ : ℕ → ℕ → ℕ) (Gw Rw : ℕ → ℕ) (mm Lw : ℕ)
    (hmm : 2 ≤ mm) (hfloor : 2 ^ chainDegreeExponent c Lw ≤ mm)
    (hθw : ∀ M, (1 : ℝ) / θ M ≤ 2 ^ Lw)
    (hlevdef : levels = theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε)
    (hΘdef : Θ = fun M i => chainThresholdScale c mm Lw (Gw M) (Rw M) i)
    (hGw : ∀ M, ((⌈(1 : ℝ) / theorem26LevelGamma s (levels M)⌉₊ : ℕ) : ℝ) ≤ 2 ^ Gw M)
    (hRw : ∀ M, (c₀ : ℝ) / ρ₀ M ≤ 2 ^ Rw M)
    (hGRle : ∃ G₀ R₀ : ℕ, (∀ M, Gw M ≤ G₀ + levels M) ∧ ∀ M, Rw M ≤ R₀ + levels M)
    (hlevels : ∀ M, 0 < levels M) (hθ : ∀ M, 0 < θ M ∧ θ M ≤ 1)
    (hρ₀ : ∀ M, 0 < ρ₀ M ∧ ρ₀ M ≤ 1 / 2) :
    ∃ cA : ℕ, 0 < cA ∧
      ∀ rIn d : ℕ → ℕ → ℕ → ℕ,
        ChainLevelRecords c c₀ cIn cQ cR B₀ mm levels θ ρ₀
            (fun M => theorem26LevelGamma s (levels M)) rIn d →
        ∀ q₀ : ℕ → ℕ, (∀ M, 0 < q₀ M) →
          (∀ᶠ M in Filter.atTop,
            q₀ M ≤ 2 ^ (3 * mm) * cq₀ ^ mm * theorem25Log T M ^ (mm * dq₀)) →
          (∀ M, ChainLandingAt mm (Θ M) (q₀ M)) →
          ∀ᶠ M in Filter.atTop,
            ((chainRand (rIn M) (d M) (q₀ M) 0 (levels M) : ℕ) : ℝ) ≤
              (cA : ℝ) *
                (Real.rpow (theorem25Log T M : ℝ) (2 * ε M) +
                  ((1 : ℝ) / ε M + Real.rpow (theorem25Log T M : ℝ) (ε M)) *
                    (theorem25LogLog T M : ℝ)) := by
  classical
  obtain ⟨G₀, R₀, hG₀, hR₀⟩ := hGRle
  subst hlevdef
  subst hΘdef
  have hmm8 : 8 ≤ mm := by
    have h : (2 : ℕ) ^ 3 ≤ 2 ^ chainDegreeExponent c Lw :=
      Nat.pow_le_pow_right (by norm_num) (le_chainDegreeExponent (by omega))
    omega
  have h64 := sixtyFour_mul_le_of_floor hfloor
  obtain ⟨K₁, hK₁pos, hK₁⟩ :=
    exists_levelSize_bound T ε hε c c₀ cIn cQ mm Lw cq₀ dq₀ (G₀ + 2) R₀ hmm
  obtain ⟨κ₃, hκ₃⟩ := exists_terminalSlack_le c c₀ cIn cQ mm Lw (G₀ + 2) R₀ h64
  obtain ⟨cA₁, hcA₁, h₁⟩ := exists_logAggregate_le_bracket hε mm dq₀ c K₁ (G₀ + 1) R₀ Lw hmm
    (fun M => Gw M + 1) Rw (fun M => by have := hG₀ M; omega) hR₀
  obtain ⟨cA₂, hcA₂, h₂⟩ := exists_walk_le_bracket hε mm dq₀ c Lw (G₀ + 1) R₀ B₀ hmm hfloor
    (fun M => Gw M + 1) Rw (fun M => by have := hG₀ M; omega) hR₀
  obtain ⟨cA₃, hcA₃, h₃⟩ := exists_terminalLast_le_bracket hε mm
    (2 * (320 * (c + 2) + 8))
    (2 * mm * (3 + Nat.clog 2 cq₀) + 4 + 2 * mm * dq₀)
    ((2 * (3 + Nat.clog 2 cq₀) + 6) ^ (320 * (c + 2) + 8) *
      (2 * (Nat.clog 2 (3 * mm + mm * Nat.clog 2 cq₀ + mm * dq₀ + 2)
        + Nat.clog 2 (2 * (mm * dq₀ + 1) + 1) + 4) + 4) ^ (320 * (c + 2) + 8))
    (cR * 2 ^ (10 * κ₃ + 2 * (Nat.clog 2 c₀ + Nat.clog 2 cIn + Nat.clog 2 cQ + G₀ + R₀ + 17))
      * 2 ^ (2 * (3 + Nat.clog 2 cq₀) + 1) * (mm ^ 3 * (mm * dq₀ + 1 + 1)))
    hmm8
  refine ⟨cA₁ + cA₂ + cA₃ + 1, by omega, ?_⟩
  intro rIn d hrec q₀ hq₀pos hq₀class hland
  filter_upwards [hq₀class, h₂] with M hMclass hM₂
  obtain ⟨hε0, hε1, -⟩ := hε M
  obtain ⟨n, hland1, -, hland3⟩ := hland M
  have hLL1 : 1 ≤ theorem25LogLog T M := by rw [theorem25LogLog]; omega
  have hθ0 : 0 < θ M := (hθ M).1
  have hρ₀0 : 0 < ρ₀ M := (hρ₀ M).1
  have hγ0 : 0 < theorem26LevelGamma s (theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M) :=
    (theorem26LevelGamma_spec hs0 hs1 _).1
  have hγ4 : theorem26LevelGamma s (theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M) ≤ 1 / 4 :=
    theorem26LevelGamma_le_quarter hs1 _
  -- the soundness witness, in `ℕ` and at the two exponents the two uses need
  have hγcn : ⌈(1 : ℝ) / theorem26LevelGamma s (theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M)⌉₊
      ≤ 2 ^ Gw M := by
    have h := hGw M
    have hcast : ((2 ^ Gw M : ℕ) : ℝ) = (2 : ℝ) ^ Gw M := by push_cast; ring
    rw [← hcast] at h
    exact_mod_cast h
  have hγw : (1 : ℝ) / theorem26LevelGamma s (theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M)
      ≤ 2 ^ Gw M := le_trans (Nat.le_ceil _) (hGw M)
  have hpow1 : (1 : ℕ) ≤ 2 ^ Gw M := Nat.one_le_two_pow
  have hpow2 : (2 : ℕ) ^ (Gw M + 1) = 2 * 2 ^ Gw M := by ring
  have hpow3 : (2 : ℕ) ^ (Gw M + 2) = 4 * 2 ^ Gw M := by ring
  have hΛ2 : terminalSoundnessFactor
      (theorem26LevelGamma s (theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M))
      ≤ 2 ^ (Gw M + 2) := by
    refine terminalSoundnessFactor_le_two_pow (t := Gw M + 1) ?_
    omega
  have hγc1 : ⌈(1 : ℝ) / theorem26LevelGamma s (theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M)⌉₊
      ≤ 2 ^ (Gw M + 1) := by omega
  have hγc2 : ⌈(1 : ℝ) / theorem26LevelGamma s (theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M)⌉₊
      ≤ 2 ^ (Gw M + 2) := by omega
  -- the proximity witnesses
  have hρ1 : (1 : ℝ) / ρ₀ M ≤ 2 ^ Rw M := by
    have hc₀R : (1 : ℝ) ≤ (c₀ : ℝ) := by exact_mod_cast hc₀
    have hstep : (1 : ℝ) / ρ₀ M ≤ (c₀ : ℝ) / ρ₀ M := by gcongr
    linarith [hRw M]
  have hδi : ∀ i, i < theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M →
      ⌈(1 : ℝ) / (θ M ^ i * ρ₀ M)⌉₊ ≤ 2 ^ (Lw * i + Rw M) :=
    fun i _ => ceil_one_div_pow_mul_le hθ0 hρ₀0 (hθw M) hρ1
  have hDwi' : ∀ i, i < theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M →
      ⌈(1 : ℝ) / (θ M ^ i * ρ₀ M)⌉₊
        ≤ 2 ^ (Lw * theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M + Rw M) := by
    intro i hi
    refine le_trans (hδi i hi) (Nat.pow_le_pow_right (by norm_num) ?_)
    have := Nat.mul_le_mul_left Lw hi.le
    omega
  have hDwi : ∀ i, i < theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M →
      ⌈(1 : ℝ) / (θ M ^ i * ρ₀ M / (c₀ : ℝ))⌉₊
        ≤ 2 ^ (Lw * theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M + Rw M) := by
    intro i hi
    rw [mul_div_assoc]
    have hρc : (0 : ℝ) < ρ₀ M / (c₀ : ℝ) := by
      have : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
      positivity
    have hρc' : (1 : ℝ) / (ρ₀ M / (c₀ : ℝ)) ≤ 2 ^ Rw M := by
      rw [one_div_div]; exact hRw M
    refine le_trans (ceil_one_div_pow_mul_le hθ0 hρc (hθw M) hρc')
      (Nat.pow_le_pow_right (by norm_num) ?_)
    have := Nat.mul_le_mul_left Lw hi.le
    omega
  -- the level-`0` statement, in bits
  have hA : Nat.clog 2 (q₀ M)
      ≤ 3 * mm + mm * Nat.clog 2 cq₀ + mm * dq₀ * theorem25LogLog T M :=
    clog_le_of_polylogClass hMclass
  -- every level's presented instance
  have hsize : ∀ i, i < theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M →
      Nat.clog 2 (c₀ * decisionBudget cIn (chainQuery (d M) (q₀ M) i))
        ≤ K₁ * theorem25LogLog T M := by
    intro i hi
    refine hK₁ M (Nat.clog 2 (q₀ M)) (Gw M + 2) (Rw M)
      (Lw * theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M + Rw M) _ hA ?_ (hR₀ M) le_rfl ?_
    · have := hG₀ M; omega
    · have hinv := clog_chainQuery_le_of_records_capSeq
        (N := theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M) (q₀ := q₀ M)
        (Dw := Lw * theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M + Rw M) (Gw := Gw M + 2)
        hmm hrec hDwi hDwi' hγc2 hΛ2 i hi.le
      have hb := chainSlackSeq_le_bound (c := c) (c₀ := c₀) (cIn := cIn) (cQ := cQ) (mm := mm)
        (Dw := Lw * theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M + Rw M) (Gw := Gw M + 2)
        (A := Nat.clog 2 (q₀ M)) hmm i
      have hd := Nat.div_le_self (Nat.clog 2 (q₀ M)) (mm ^ i)
      omega
  -- the terminal levels' statement
  have htermS := terminalSize_le (Γ := Gw M + 2) hmm hc₀ hcIn hrec (hq₀pos M) hθ0 hγ0 hρ₀0
    (hθw M) hγw (hRw M) hγc2 hΛ2 hDwi hDwi' hland1 hland3
  have hchain := chainRand_le_closed (G := Gw M + 1) (K₁ := K₁) (LL := theorem25LogLog T M)
    hrec hc₀ hLL1 hγ0 hγ4 hθ0 hρ₀0 hγc1 (hθw M) (hRw M) hsize htermS hδi hΛ2
  set L := theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M with hLdef
  set A := Nat.clog 2 (q₀ M) with hAdef
  set cf := chainCrossBits c mm Lw (Gw M) (Rw M) (min n (L - 1)) with hcfdef
  set ls := A / mm ^ (L - 1) with hlsdef
  set Wb := chainSlackBound c c₀ cIn cQ mm (Lw * L + Rw M) (Gw M + 2) A with hWbdef
  set Tsl := chainStepSlack c c₀ cIn cQ mm (mm * (cf + ls + 1) + Wb) (Lw * L + Rw M) (Gw M + 2) + 1
      + 2 * (chainStepSlack c c₀ cIn cQ mm (A + Wb) (Lw * L + Rw M) (Gw M + 2) + 1) / mm
      + 2 * L with hTsldef
  have hcfle : cf ≤ 2 * (c * mm * Nat.clog 2 mm) + 8 * (Gw M + Rw M + Lw * L) := by
    rw [hcfdef]
    simp only [chainCrossBits]
    have h : Lw * min n (L - 1) ≤ Lw * L := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨hκa, hκb⟩ := hκ₃ L (Gw M) (Gw M + 2) (Rw M) (Lw * L + Rw M) A cf ls
    (by have := hG₀ M; omega) (by have := hG₀ M; omega) (hR₀ M) le_rfl hcfle
  rw [← hTsldef] at hκa hκb
  -- the exponent
  have hEx : 2 * ((cf + ls + Tsl + chainStepGap c₀ cIn (cf + ls + Tsl) + Nat.clog 2 cQ + Rw M
        + (Gw M + 1 + 1)) + Lw * L) + 4
      ≤ 2 * ls + Nat.clog 2 (A + 2) / 4
        + (320 * (c + 2) + 8) * (Nat.clog 2 (ls + 2) + Nat.clog 2 (Nat.clog 2 (A + 2) + L + 2))
        + (64 * (c + 2) * (Lw + 2) + 2 * Lw + 4) * L
        + (10 * κ₃ + 2 * (Nat.clog 2 c₀ + Nat.clog 2 cIn + Nat.clog 2 cQ + G₀ + R₀ + 17)) := by
    have hsplit := terminalExponent_le_of_split (c₀ := c₀) (cIn := cIn) (cQ := cQ) (Lw := Lw)
      (L := L) (G := Gw M + 1) (R := Rw M) (S := cf + ls + Tsl) (lastSize := ls) (V := cf + Tsl)
      (by omega)
    have hring1 : (320 * (c + 2) + 8) *
          (Nat.clog 2 (ls + 2) + Nat.clog 2 (Nat.clog 2 (A + 2) + L + 2))
        = 10 * (32 * (c + 2) * (Nat.clog 2 (ls + 2) + Nat.clog 2 (Nat.clog 2 (A + 2) + L + 2)))
          + 8 * (Nat.clog 2 (ls + 2) + Nat.clog 2 (Nat.clog 2 (A + 2) + L + 2)) := by ring
    have hring2 : (64 * (c + 2) * (Lw + 2) + 2 * Lw + 4) * L
        = 2 * (32 * (c + 2) * (Lw + 2) * L) + 2 * (Lw * L) + 4 * L := by ring
    have hG := hG₀ M
    have hR := hR₀ M
    have hdiv : 2 * (Nat.clog 2 (A + 2) / 8) ≤ Nat.clog 2 (A + 2) / 4 := by omega
    omega
  -- the terminal family, in the absorption's shape
  have hKcoll : 2 ^ (64 * (c + 2) * (Lw + 2) + 2 * Lw + 4 + 1) ≤ mm := by
    refine le_trans (Nat.pow_le_pow_right (by norm_num) ?_) hfloor
    have := chainDegreeExponent_ge_collapse c Lw
    omega
  have hAmm : A ≤ mm * ((3 + Nat.clog 2 cq₀) + dq₀ * theorem25LogLog T M) := by
    have hring : mm * ((3 + Nat.clog 2 cq₀) + dq₀ * theorem25LogLog T M)
        = 3 * mm + mm * Nat.clog 2 cq₀ + mm * dq₀ * theorem25LogLog T M := by ring
    omega
  have hterm := terminalFamily_le (T := T) (ε := ε) (mm := mm) (dq₀ := dq₀) (cR := cR)
    (C₂ := 3 + Nat.clog 2 cq₀) (κ₅ := 320 * (c + 2) + 8)
    (κ₆ := 64 * (c + 2) * (Lw + 2) + 2 * Lw + 4)
    (κ₇ := 10 * κ₃ + 2 * (Nat.clog 2 c₀ + Nat.clog 2 cIn + Nat.clog 2 cQ + G₀ + R₀ + 17))
    (L := L) (A := A) (lastSize := ls) (P := Nat.clog 2 (A + 2))
    (Z := Nat.clog 2 (ls + 2)) (Q := Nat.clog 2 (Nat.clog 2 (A + 2) + L + 2)) (M := M)
    hmm hε0 hε1.le hKcoll hLdef hlsdef hAmm hEx
  -- the two hypotheses of the absorption
  have hu := two_pow_clog_sq_le (T := T) (M := M) (mm := mm) (dq₀ := dq₀)
    (C₂ := 3 + Nat.clog 2 cq₀) (A := A) hAmm
  have hy : (0 : ℝ) ≤ ε M * (theorem25LogLog T M : ℝ) + (theorem26LogLogLog T M : ℝ) + 2 := by
    positivity
  have hy2 : (2 : ℝ) ≤ ε M * (theorem25LogLog T M : ℝ) + (theorem26LogLogLog T M : ℝ) + 2 := by
    have h1 : (0 : ℝ) ≤ ε M * (theorem25LogLog T M : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (theorem26LogLogLog T M : ℝ) := Nat.cast_nonneg _
    linarith
  have hz : (2 : ℝ) * ((ls : ℝ) + 2)
      ≤ ((2 * (3 + Nat.clog 2 cq₀) + 6 : ℕ) : ℝ) *
          (ε M * (theorem25LogLog T M : ℝ) + (theorem26LogLogLog T M : ℝ) + 2) := by
    have hls := two_mul_div_pow_le (mm := mm) (dq₀ := dq₀) (A := A) (L1 := L - 1)
      (LL := theorem25LogLog T M) (C := 3 + Nat.clog 2 cq₀) (r := ε M) hmm hε0 hε1.le
      (by rw [hLdef]; exact theorem26ChainLevels_pow_ge_mul (mm := mm) (dq₀ := mm * dq₀ + 1) hmm)
      hAmm
    rw [← hlsdef] at hls
    have hmmR : (2 : ℝ) ≤ (mm : ℝ) := by exact_mod_cast hmm
    have hLL0 : (0 : ℝ) ≤ (theorem25LogLog T M : ℝ) := Nat.cast_nonneg _
    have hLLL0 : (0 : ℝ) ≤ (theorem26LogLogLog T M : ℝ) := Nat.cast_nonneg _
    have hmain := two_mul_lastSize_add_le (C := 3 + Nat.clog 2 cq₀) (ls := (ls : ℝ))
      (LL := (theorem25LogLog T M : ℝ)) (LLL := (theorem26LogLogLog T M : ℝ)) (r := ε M)
      (m := (mm : ℝ)) hε0 hmmR hLL0 hLLL0 hls
    have hceq : ((2 * (3 + Nat.clog 2 cq₀) + 6 : ℕ) : ℝ)
        = 2 * ((3 + Nat.clog 2 cq₀ : ℕ) : ℝ) + 6 := by push_cast; ring
    rw [hceq]
    exact hmain
  have hq : (2 : ℝ) * ((Nat.clog 2 (A + 2) : ℝ) + (L : ℝ) + 2)
      ≤ ((2 * (Nat.clog 2 (3 * mm + mm * Nat.clog 2 cq₀ + mm * dq₀ + 2)
            + Nat.clog 2 (2 * (mm * dq₀ + 1) + 1) + 4) + 4 : ℕ) : ℝ) *
          (ε M * (theorem25LogLog T M : ℝ) + (theorem26LogLogLog T M : ℝ) + 2) := by
    have hP := clog_clog_le_logLogLog (T := T) (M := M) (mm := mm) (cq₀ := cq₀) (dq₀ := dq₀)
      (A := A) hA
    have hLnat := theorem26ChainLevels_le_logLogLog (mm := mm) (dq₀ := mm * dq₀ + 1) (k := 2)
      hmm hε M
    rw [← hLdef] at hLnat
    have hnat : Nat.clog 2 (A + 2) + L + 2
        ≤ (Nat.clog 2 (3 * mm + mm * Nat.clog 2 cq₀ + mm * dq₀ + 2)
            + Nat.clog 2 (2 * (mm * dq₀ + 1) + 1) + 4) + 2 * theorem26LogLogLog T M := by
      omega
    have hnatR : ((Nat.clog 2 (A + 2) + L + 2 : ℕ) : ℝ)
        ≤ (((Nat.clog 2 (3 * mm + mm * Nat.clog 2 cq₀ + mm * dq₀ + 2)
            + Nat.clog 2 (2 * (mm * dq₀ + 1) + 1) + 4) + 2 * theorem26LogLogLog T M : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hLLL0 : (0 : ℝ) ≤ (theorem26LogLogLog T M : ℝ) := Nat.cast_nonneg _
    have hrLL : (0 : ℝ) ≤ ε M * (theorem25LogLog T M : ℝ) := by positivity
    have hnat' : (Nat.clog 2 (A + 2) : ℝ) + (L : ℝ) + 2
        ≤ ((Nat.clog 2 (3 * mm + mm * Nat.clog 2 cq₀ + mm * dq₀ + 2)
            + Nat.clog 2 (2 * (mm * dq₀ + 1) + 1) + 4 : ℕ) : ℝ)
          + 2 * (theorem26LogLogLog T M : ℝ) := by
      push_cast at hnatR
      push_cast
      linarith [hnatR]
    have hmain := two_mul_polylog_scale_le
      (K := Nat.clog 2 (3 * mm + mm * Nat.clog 2 cq₀ + mm * dq₀ + 2)
        + Nat.clog 2 (2 * (mm * dq₀ + 1) + 1) + 4)
      (P := (Nat.clog 2 (A + 2) : ℝ)) (Lr := (L : ℝ))
      (LL := (theorem25LogLog T M : ℝ)) (LLL := (theorem26LogLogLog T M : ℝ)) (r := ε M)
      hLLL0 hrLL hnat'
    have hceq : ((2 * (Nat.clog 2 (3 * mm + mm * Nat.clog 2 cq₀ + mm * dq₀ + 2)
          + Nat.clog 2 (2 * (mm * dq₀ + 1) + 1) + 4) + 4 : ℕ) : ℝ)
        = 2 * ((Nat.clog 2 (3 * mm + mm * Nat.clog 2 cq₀ + mm * dq₀ + 2)
          + Nat.clog 2 (2 * (mm * dq₀ + 1) + 1) + 4 : ℕ) : ℝ) + 4 := by push_cast; ring
    rw [hceq]
    exact hmain
  have hX := two_pow_polylog_le (T := T) (ε := ε) (M := M) (κ₅ := 320 * (c + 2) + 8)
    (lastSize := ls) (P := Nat.clog 2 (A + 2)) (L := L)
    (c₁ := 2 * (3 + Nat.clog 2 cq₀) + 6)
    (c₂ := 2 * (Nat.clog 2 (3 * mm + mm * Nat.clog 2 cq₀ + mm * dq₀ + 2)
      + Nat.clog 2 (2 * (mm * dq₀ + 1) + 1) + 4) + 4) hz hq hy
  have hfinal := h₃ M _ _ _ (Nat.cast_nonneg _) hu (Nat.cast_nonneg _) hX hterm
  -- combine the three families
  have hbr := one_div_mul_theorem25LogLog_le_theorem26Bracket (T := T) (ε := ε) (m := M)
  have hbr0 : (0 : ℝ) ≤ Real.rpow (theorem25Log T M : ℝ) (2 * ε M) +
      ((1 : ℝ) / ε M + Real.rpow (theorem25Log T M : ℝ) (ε M)) * (theorem25LogLog T M : ℝ) := by
    have h1 : (0 : ℝ) ≤ Real.rpow (theorem25Log T M : ℝ) (2 * ε M) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h2 : (0 : ℝ) ≤ Real.rpow (theorem25Log T M : ℝ) (ε M) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h3 : (0 : ℝ) ≤ (theorem25LogLog T M : ℝ) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ 1 / ε M := by positivity
    positivity
  have hwalk : ((theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M *
        (spielmanWalkScale *
            2 ^ (3 * (Gw M + 1) + 2 * (Lw * theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M) +
              2 * Rw M + 9) *
          ((Lw * theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε M + Rw M + 3) *
            Nat.clog 2 B₀)) : ℕ) : ℝ)
      ≤ (cA₂ : ℝ) * (Real.rpow (theorem25Log T M : ℝ) (2 * ε M) +
        ((1 : ℝ) / ε M + Real.rpow (theorem25Log T M : ℝ) (ε M)) * (theorem25LogLog T M : ℝ)) := by
    have hc : (0 : ℝ) ≤ (cA₂ : ℝ) := Nat.cast_nonneg _
    have hstep := mul_le_mul_of_nonneg_left hbr hc
    have heq : (cA₂ : ℝ) * (1 / ε M) * (theorem25LogLog T M : ℝ)
        = (cA₂ : ℝ) * ((1 / ε M) * (theorem25LogLog T M : ℝ)) := by ring
    linarith [hM₂, hstep, heq.le, heq.ge]
  have hcast := (Nat.cast_le (α := ℝ)).mpr hchain
  rw [Nat.cast_add, Nat.cast_add] at hcast
  have h1M := h₁ M
  have hgoal : ((cA₁ + cA₂ + cA₃ + 1 : ℕ) : ℝ) *
      (Real.rpow (theorem25Log T M : ℝ) (2 * ε M) +
        ((1 : ℝ) / ε M + Real.rpow (theorem25Log T M : ℝ) (ε M)) * (theorem25LogLog T M : ℝ))
      = (cA₁ : ℝ) * (Real.rpow (theorem25Log T M : ℝ) (2 * ε M) +
          ((1 : ℝ) / ε M + Real.rpow (theorem25Log T M : ℝ) (ε M)) * (theorem25LogLog T M : ℝ))
        + (cA₂ : ℝ) * (Real.rpow (theorem25Log T M : ℝ) (2 * ε M) +
          ((1 : ℝ) / ε M + Real.rpow (theorem25Log T M : ℝ) (ε M)) * (theorem25LogLog T M : ℝ))
        + (cA₃ : ℝ) * (Real.rpow (theorem25Log T M : ℝ) (2 * ε M) +
          ((1 : ℝ) / ε M + Real.rpow (theorem25Log T M : ℝ) (ε M)) * (theorem25LogLog T M : ℝ))
        + (Real.rpow (theorem25Log T M : ℝ) (2 * ε M) +
          ((1 : ℝ) / ε M + Real.rpow (theorem25Log T M : ℝ) (ε M)) *
            (theorem25LogLog T M : ℝ)) := by
    push_cast
    ring
  rw [hgoal]
  linarith [hcast, h1M, hwalk, hfinal, hbr0]

/-- **The chain's parameter choice, and the randomness sum it has to fit.**

Given the mixed crossover's constants, choose the retention `θ`, the proximity floor `ρ₀`, the
level count `levels`, the Main Construct's degree `mm`, and the two accounting constants, so that

* the scalar side conditions of
  `PCP.BGHSV05.exists_terminalCrossover_inhabitedRobustInnerFamily_addressable_sized_budget` hold at
  the chain's own soundness budget `theorem26LevelGamma s (levels M)`;
* the terminal's own query count at the last level is inside `cq/ε`, so the query clause follows;
  and
* the chain's added randomness stays inside the displayed allowance, for every family satisfying
  the crossover's per-level records and every level-`0` query count in the (padded) polylog class
  that satisfies the landing condition.

Everything here is numeric: no verifier, no language, no NTIME datum appears.  This is the
accounting obligation of Theorem 2.6; the family, the addressability invariant, the query clause and
the positivity of the chain's query count are all derived from it in
`exists_theorem26_chainAccounting` below.  The proof combines
`exists_theorem26_chainParameterChoice`
(the scalar clauses) with `exists_theorem26_chainRandomnessSum` (the randomness sum).

**Why the query clause is stated as `terminalQueryCount … ≤ cq/ε` and not as
`PCP.BGHSV05.chainQuery_le_div_of_terminal`'s two side conditions.**  Those side conditions are
sufficient but not necessary, and the first of them,
`(1/θ)^{levels-1}·terminalSoundnessFactor γ ≤ 1/ε`, is unsatisfiable over the whole admissible range:
`terminalSoundnessFactor γ = ⌈log₂(⌈1/γ⌉+1)⌉+1 ≥ 3` once `γ < 1/2`, while
`Theorem26EpsilonAdmissible` allows a constant `ε` anywhere below `1` (its lower bound
`theorem26EpsilonLowerBound` never exceeds `1/2`), so at e.g. `ε ≡ 0.9` the requirement reads
`3 ≤ 1.11…`.  The clause that is needed is the weaker `chainQuery ≤ cq/ε`, which at a constant `ε`
is satisfied by taking `cq` above a constant.  `chainQuery_le_of_terminal` plus this clause gives it
directly.

**TODO(theorem26-chain-randomness): the shape of the estimate.**  Write `Λ = theorem25Log T M`,
`LL = theorem25LogLog T M ≈ log₂Λ`, `LLL ≈ log₂LL`, and let the level count be

    levels M = ⌈log_mm (dq₀ / ε M)⌉ + O(1),

which is a constant at constant `ε` and grows like `log(1/ε M)`, so it grows with `M` only through
`ε`, never with `T`.  The choice is forced from both sides:

* **Below.**  The terminal's randomness record is `cR·(decisionBudget cIn x + d + 1)²` at the
  statement size `x` it is applied at, so the Main-Construct levels must first bring `x` down to
  `Λ^{ε}`, whose square is the displayed bracket's own first term `Λ^{2ε}`.  Level `0` starts at
  `log₂ N₀ = Θ(dq₀·LL)` and each level takes an `mm`-th root
  (`PCP.BGHSV05.lt_mainConstructLevelQueryRoot_of_pow_lt`,
  `PCP.BGHSV05.clog_div_le_clog_mainConstructLevelQueryRoot`), so `mm^{levels-1} ≳ dq₀/ε` is what is
  required.  At `levels = 1` the terminal sits at level `0` and its record is `poly(Λ)`, while at
  the smallest admissible `ε` the whole bracket is `Θ(LL²/LLL)`
  (`PCP.BGHSV05.theorem26_displayed_overhead_le`), so no constant level count suffices.  The offset
  is `k = 2` (`theorem26ChainLevels_pow_ge_mul`, whose docstring explains why `k = 1` fails at a
  constant `ε`).
* **Above.**  Two per-level costs grow with `levels`, and both are `(1/θ)^{p·levels}` for a `p` that
  determines the floor on `mm`.  `θ` is bounded below by an absolute constant, and
  `(1/θ)^{levels} = (dq₀/ε)^{log(1/θ)/log mm}`, so with `α := 2·log(1/θ)/log mm` and at the smallest
  `ε` (where `1/ε ≈ 2LL/LLL` and `levels = Θ(LLL)`):
  - the walk term, `p = 2`: Lemma 2.11's non-logarithmic cost `Θ((1/(γ³δ_i²))·log(1/δ_i))` at
    `δ_i = θ^i·ρ₀/c₀` (`PCP.BGHSV05.presentedLevelWalkLength`) sums to
    `Θ(levels⁴·(1/θ)^{2·levels}) = Θ(LLL⁴·(LL/LLL)^α)`, which against the allowance `Θ(LL²/LLL)`
    needs `α ≤ 1`, i.e. `mm ≥ (1/θ)²`;
  - the query-root packaging, `p = c`: `PCP.BGHSV05.pow_two_le_mainConstructLevelQueryRoot` says the
    majorant on the level-`i` query count is at least `(1/θ)^{i·c}`, so the statement size the
    terminal is applied at, as bounded by the records, is at least `(1/θ)^{c·(levels-1)}`, and its
    square is `(dq₀/ε)^{c·α}`; against `Θ(LL²/LLL)` this needs `c·α < 2`, i.e. `mm > (1/θ)^c`.
  So the floor on `mm` must cover both; the binding one is the query-root packaging whenever
  `c > 2`.  The same factor `(1/θ)^{c·i}` is charged against the query budget and enters the
  statement size the terminal is applied at, where the terminal's quadratic record squares it.  The
  floor used is `chainDegreeExponent`.
* **The logarithmic terms do not bind.**  Per level they are
  `⌈log₂(10·mm·blockedRouteDimension …)⌉ + 6·(c·mm·⌈log₂ queryBase⌉ + mm + ⌈log₂(5(3N_i+19))⌉)`
  (`PCP.BGHSV05.mainConstructLevelRandBits_le`), i.e. `Θ(log₂N_i) + O(c·mm·log(mm + log N_i + 1/γ +
  1/δ_i))`, and are absorbed by `theorem26_logAggregate_le_of_growing`.

`PCP.BGHSV05.not_mainConstructLevelSizeHyp_mono` does not give "once the chain falls back to the
terminal it stays fallen back": it is monotone in the level index at a fixed statement size, and
along the chain level `i+1` runs at `d i bound`, not at `bound`.  The size induction
(`clog_chainQuery_le_of_capSeq`) does not need it: the invariant is re-established in each branch
separately, and the terminal branch's cap is stronger than the invariant.

**TODO(theorem26-chain-randomness-refuted): without the landing hypothesis the clause is false.**
The defect is in `ChainLevelRecords`, not in any of the estimates, and it is the reason the
statement carries the hypothesis `ChainLandingAt`.  Three lemmas carry the argument,
`pow_le_of_mainConstructSizeHypAt`, `mainConstructBranch_size_ge` and
`not_geometricCollapse_of_retention`:

* The Main Construct will not run at a small statement.  `mainConstructSizeHypAt` is
  `N^{1/mm} ≥ mm^{c·mm}/(γ·(δ_i/c₀))^4`; raised to the `mm`-th power that is
  `N ≥ (1/(γ·δ_i/c₀))^{4·mm}`, and at `δ_i = θ^i·ρ₀` it is `N ≥ (1/θ)^{4·mm·i}`
  (`mainConstructBranch_size_ge`).  So the threshold a level must clear to be served by the Main
  Construct multiplies by `(1/θ)^{4·mm}` at every level, while the statement size only takes an
  `mm`-th root, and from some level on the crossover falls back to the terminal.
* At the first fallback level `i₀` the records bound the size only by the threshold,
  `(1/θ)^{4·mm·i₀}`, and the terminal's record is its square.  Summed, that is the
  `(1/θ)^{p·levels}` shape at `p = 8·mm`, which `theorem26_geometricCore` absorbs only above the
  floor `(1/θ)^p ≤ mm`.
* That floor is unsatisfiable: by `not_geometricCollapse_of_retention`, for `θ ≤ 3/4` and any `mm`
  and any `p ≥ 4·mm`, `(1/θ)^p ≥ 3^{mm} > mm`; and `θ ≤ 3/4` is forced by
  `exists_theorem26_chainParameters`.

The counterexample: take `dq₀ = cq₀ = 1` and `T` doubly exponential, so that
`LL := theorem25LogLog T M` runs through every natural number, and `ε` at the admissibility floor
`theorem26EpsilonLowerBound`, where `1/ε ≈ 2LL/LLL` and the whole displayed bracket is
`Θ(LL²/LLL)`.  Let `rIn`, `d` take the largest values `ChainLevelRecords` permits.  Writing
`y_i = ⌈log₂ (size at level i)⌉`, the root recursion gives `y_i ≈ dq₀·LL/mm^i` and the threshold is
`≈ 4·mm·log₂(1/θ)·i`.  The first fallback is the least `i₀` with `y_{i₀}` below that, so
`y_{i₀} ∈ [4·log₂(1/θ)·i₀, 4·mm·log₂(1/θ)·i₀]`, an interval a factor `mm` wide, and where in it
`y_{i₀}` lands is decided by `LL` alone.  For a positive fraction of `LL` it lands above `2·LLL`,
and then the level-`i₀` summand alone is `≈ 2^{4·LLL} = LL⁴`, against an allowance of `Θ(LL²/LLL)`.
That is infinitely many `M`, so the `∀ᶠ` fails, for every `mm`.  This concerns the intermediate
accounting clause only, not Theorem 2.6.

Re-assigning branches does not help (see `chainQuery_eq_of_identityRange` and the section on branch
re-assignments): the size is non-increasing and only the terminal shrinks below the Main
Construct's threshold, so the square of the crossing size is paid whatever the schedule.  The lever
that works is multiplicative padding of `q₀`.

**TODO(theorem26-chain-randomness-quantifier): where the landing hypothesis sits.**  The padding's
only lever is `q₀`, so a clause reading `∀ q₀` constrained only by the polylog class is false (the
counterexample lives inside that class).  The statement therefore keeps `q₀` universal and adds the
landing as a hypothesis on the input:

    ∀ q₀, (∀ M, 0 < q₀ M) → (∀ᶠ M, q₀ M ≤ 2^{3·mm}·cq₀^{mm}·Λ^{mm·dq₀}) →
      (∀ M, ChainLandingAt mm (Θ M) (q₀ M)) → (∀ᶠ M, chainRand … ≤ …)

The landing condition is an arithmetic property of the input `q₀`, and
`exists_padding_chainLandingAt` shows every positive `q₀ M` has a multiple satisfying it; the
caller `exists_theorem26_chainIngredients_of_base` pads the level-`0` verifier by proof-side
repetition (`PCP.BGHSV04.ProofRepetition`) to meet it.  The hypothesis has to sit inside the
`∀ q₀` block because the threshold depends on `mm`, `θ` and `ρ₀`, which this theorem chooses.  This
is not circular: in `exists_theorem26_chainIngredients_of_base` the existential is destructured
before its `∀ q₀` is applied, so the caller reads `mm`, `θ`, `ρ₀` off it, pads at the threshold
those determine, and only then applies the `∀ q₀` block at the padded sequence.  Only the
randomness conjunct needs the landing; attaching it to the whole block costs the caller nothing.

Three further features of the statement:

* `Θ` is quantified rather than given by a formula because the sum needs it to dominate the Main
  Construct's threshold (see the `TODO(theorem26-chain-randomness-sum)` section); only its
  factor-`mm` growth and unboundedness are exposed, which is all
  `exists_padding_chainLandingAt` uses;
* the polylog class in the block's second hypothesis is the padded one,
  `2^{3·mm}·cq₀^{mm}·Λ^{mm·dq₀}`, not `cq₀·Λ^{dq₀}`.  This weakens a hypothesis (so strengthens the
  clause), and it is needed because the caller cannot inflate `cq₀`, `dq₀` before calling: the
  padding factor is bounded by `mm`, which this theorem chooses.  It costs the estimates only
  constants, and `theorem26ChainLevels` one extra level;
* `ρ₀` is exposed as `≤ 1/4`, so the caller can ask the level-`0` verifier for robustness `2·ρ₀`
  and get `ρ₀` back after the repetition's factor-`2` loss. -/
theorem exists_theorem26_chainRandomness
    (T : ℕ → ℕ) (ε : ℕ → ℝ) (hε : Theorem26EpsilonAdmissible T ε)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (cq₀ dq₀ : ℕ)
    (c c₀ cIn cQ cR B₀ : ℕ) (hc : 0 < c) (hc₀ : 0 < c₀) (hcIn : 0 < cIn) (hcQ : 0 < cQ) :
    ∃ (θ ρ₀ : ℕ → ℝ) (levels : ℕ → ℕ) (Θ : ℕ → ℕ → ℕ) (mm cA cq : ℕ),
      0 < cA ∧ 0 < cq ∧ 2 ≤ mm ∧
      (∀ M i, mm * Θ M i ≤ Θ M (i + 1)) ∧
      (∀ M i, i ≤ Θ M i) ∧
      (∀ M, 0 < levels M) ∧
      (∀ M, 0 < θ M ∧ θ M ≤ 1) ∧
      (∀ M, 0 < ρ₀ M ∧ ρ₀ M ≤ 1 / 4) ∧
      (∀ M, θ M ≤ mainConstructRetention c₀ (theorem26LevelGamma s (levels M))) ∧
      (∀ M, θ M ≤ 1 / (cQ : ℝ)) ∧
      (∀ M, ρ₀ M / (c₀ : ℝ) < 1 / 2) ∧
      (∀ M, ρ₀ M / (c₀ : ℝ) ≤ theorem26LevelGamma s (levels M) / (c : ℝ)) ∧
      (∀ᶠ M in Filter.atTop,
        ((terminalQueryCount cQ (θ M ^ (levels M - 1) * ρ₀ M)
            (theorem26LevelGamma s (levels M)) : ℕ) : ℝ) ≤ (cq : ℝ) / ε M) ∧
      (∀ rIn d : ℕ → ℕ → ℕ → ℕ,
        ChainLevelRecords c c₀ cIn cQ cR B₀ mm levels θ ρ₀
            (fun M => theorem26LevelGamma s (levels M)) rIn d →
        ∀ q₀ : ℕ → ℕ, (∀ M, 0 < q₀ M) →
          (∀ᶠ M in Filter.atTop,
            q₀ M ≤ 2 ^ (3 * mm) * cq₀ ^ mm * theorem25Log T M ^ (mm * dq₀)) →
          (∀ M, ChainLandingAt mm (Θ M) (q₀ M)) →
          ∀ᶠ M in Filter.atTop,
            ((chainRand (rIn M) (d M) (q₀ M) 0 (levels M) : ℕ) : ℝ) ≤
              (cA : ℝ) *
                (Real.rpow (theorem25Log T M : ℝ) (2 * ε M) +
                  ((1 : ℝ) / ε M + Real.rpow (theorem25Log T M : ℝ) (ε M)) *
                    (theorem25LogLog T M : ℝ))) := by
  obtain ⟨θ, ρ₀, levels, Θ, Gw, Rw, mm, cq, Lw, hcq, hmm, hfloor, hθw, hlevdef, hΘdef, hGw, hRw,
    hGRle, hΘstep, hΘunb, hlevels, hθ, hρ₀, hret, hθcQ, hhalf, hcapc, hterm⟩ :=
    exists_theorem26_chainParameterChoice T ε hε s hs0 hs1 dq₀ c c₀ cQ hc hc₀ hcQ
  obtain ⟨cA, hcA, hsum⟩ :=
    exists_theorem26_chainRandomnessSum T ε hε s hs0 hs1 cq₀ dq₀ c c₀ cIn cQ cR B₀
      hc₀ hcIn θ ρ₀ levels Θ Gw Rw mm Lw hmm hfloor hθw hlevdef hΘdef hGw hRw
      hGRle hlevels hθ (fun M => ⟨(hρ₀ M).1, le_trans (hρ₀ M).2 (by norm_num)⟩)
  exact ⟨θ, ρ₀, levels, Θ, mm, cA, cq, hcA, hcq, hmm, hΘstep, hΘunb, hlevels, hθ, hρ₀, hret,
    hθcQ, hhalf, hcapc, Filter.Eventually.of_forall hterm, hsum⟩

/-- **`exists_theorem26_chainRandomness`, with the `levels` identity exposed.**

The same statement with the extra conjunct `levels = theorem26ChainLevels mm (mm·dq₀+1) 2 ε`,
which `exists_theorem26_chainParameterChoice` proves (its `hlevdef`).  This is the fact
`theorem26ChainLevels_le_clog` needs to bound `levels M` in terms of `dq₀` and `theorem25LogLog`,
used by `theorem26Gamma_lowerBoundClass`. -/
theorem exists_theorem26_chainRandomness_levels_eq
    (T : ℕ → ℕ) (ε : ℕ → ℝ) (hε : Theorem26EpsilonAdmissible T ε)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (cq₀ dq₀ : ℕ)
    (c c₀ cIn cQ cR B₀ : ℕ) (hc : 0 < c) (hc₀ : 0 < c₀) (hcIn : 0 < cIn) (hcQ : 0 < cQ) :
    ∃ (θ ρ₀ : ℕ → ℝ) (levels : ℕ → ℕ) (Θ : ℕ → ℕ → ℕ) (mm cA cq : ℕ),
      levels = theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε ∧
      0 < cA ∧ 0 < cq ∧ 2 ≤ mm ∧
      (∀ M i, mm * Θ M i ≤ Θ M (i + 1)) ∧
      (∀ M i, i ≤ Θ M i) ∧
      (∀ M, 0 < levels M) ∧
      (∀ M, 0 < θ M ∧ θ M ≤ 1) ∧
      (∀ M, 0 < ρ₀ M ∧ ρ₀ M ≤ 1 / 4) ∧
      (∀ M, θ M ≤ mainConstructRetention c₀ (theorem26LevelGamma s (levels M))) ∧
      (∀ M, θ M ≤ 1 / (cQ : ℝ)) ∧
      (∀ M, ρ₀ M / (c₀ : ℝ) < 1 / 2) ∧
      (∀ M, ρ₀ M / (c₀ : ℝ) ≤ theorem26LevelGamma s (levels M) / (c : ℝ)) ∧
      (∀ᶠ M in Filter.atTop,
        ((terminalQueryCount cQ (θ M ^ (levels M - 1) * ρ₀ M)
            (theorem26LevelGamma s (levels M)) : ℕ) : ℝ) ≤ (cq : ℝ) / ε M) ∧
      (∀ rIn d : ℕ → ℕ → ℕ → ℕ,
        ChainLevelRecords c c₀ cIn cQ cR B₀ mm levels θ ρ₀
            (fun M => theorem26LevelGamma s (levels M)) rIn d →
        ∀ q₀ : ℕ → ℕ, (∀ M, 0 < q₀ M) →
          (∀ᶠ M in Filter.atTop,
            q₀ M ≤ 2 ^ (3 * mm) * cq₀ ^ mm * theorem25Log T M ^ (mm * dq₀)) →
          (∀ M, ChainLandingAt mm (Θ M) (q₀ M)) →
          ∀ᶠ M in Filter.atTop,
            ((chainRand (rIn M) (d M) (q₀ M) 0 (levels M) : ℕ) : ℝ) ≤
              (cA : ℝ) *
                (Real.rpow (theorem25Log T M : ℝ) (2 * ε M) +
                  ((1 : ℝ) / ε M + Real.rpow (theorem25Log T M : ℝ) (ε M)) *
                    (theorem25LogLog T M : ℝ))) := by
  obtain ⟨θ, ρ₀, levels, Θ, Gw, Rw, mm, cq, Lw, hcq, hmm, hfloor, hθw, hlevdef, hΘdef, hGw, hRw,
    hGRle, hΘstep, hΘunb, hlevels, hθ, hρ₀, hret, hθcQ, hhalf, hcapc, hterm⟩ :=
    exists_theorem26_chainParameterChoice T ε hε s hs0 hs1 dq₀ c c₀ cQ hc hc₀ hcQ
  obtain ⟨cA, hcA, hsum⟩ :=
    exists_theorem26_chainRandomnessSum T ε hε s hs0 hs1 cq₀ dq₀ c c₀ cIn cQ cR B₀
      hc₀ hcIn θ ρ₀ levels Θ Gw Rw mm Lw hmm hfloor hθw hlevdef hΘdef hGw hRw
      hGRle hlevels hθ (fun M => ⟨(hρ₀ M).1, le_trans (hρ₀ M).2 (by norm_num)⟩)
  exact ⟨θ, ρ₀, levels, Θ, mm, cA, cq, hlevdef, hcA, hcq, hmm, hΘstep, hΘunb, hlevels, hθ, hρ₀,
    hret, hθcQ, hhalf, hcapc, Filter.Eventually.of_forall hterm, hsum⟩

/-- **The parameter accounting of BGHSV04a's Stage I chain.**

Everything about the chain, with nothing about the language: given the target soundness `s`, the
query-complexity parameter `ε`, and the polylog class `cq₀ · (log₂ T)^dq₀` the level-`0` query count
lives in, there is a chain ingredient family (retention `θ`, proximity floor `ρ₀`, level count
`levels`, per-level proof length / randomness / query count `ℓIn, rIn, d`) with Stage I's
addressability invariant, the chain's added randomness inside the displayed allowance, and its query
count inside `cq / ε`, for every (padded, landing) level-`0` query count in that class.

The conclusion is quantified over `q₀`, and the family itself does not depend on `q₀`, so that it
can be applied before the level-`0` verifier is known; this is what breaks the circularity: the base
verifier's soundness parameter is `theorem26Gamma s (levels m)`, and `levels` is chosen here.

The proof is the mixed crossover
(`PCP.BGHSV05.exists_terminalCrossover_inhabitedRobustInnerFamily_addressable_sized_budget`) at the
parameters `exists_theorem26_chainRandomness` chooses; the query clause is
`PCP.BGHSV05.chainQuery_le_div_of_terminal`, whose hypothesis is discharged because the last level
never satisfies `mainConstructBranch` (it requires `i + 1 < levels`) and so is always served by the
constant-query terminal.

The Main Construct's degree `mm` is exposed, and the landing hypothesis and the padded polylog
class are carried over verbatim from `exists_theorem26_chainRandomness`: in
`exists_theorem26_chainIngredients_of_base` this existential is destructured before its `∀ q₀`
block is applied, so the caller reads `mm`, `θ`, `ρ₀` off it, pads the level-`0` verifier at the
threshold those determine, and only then applies the block at the padded sequence.  That ordering
needs `mm` to be visible. -/
theorem exists_theorem26_chainAccounting
    (T : ℕ → ℕ) (ε : ℕ → ℝ) (hε : Theorem26EpsilonAdmissible T ε)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (cq₀ dq₀ : ℕ) :
    ∃ (θ ρ₀ : ℕ → ℝ) (levels : ℕ → ℕ) (ℓIn rIn d : ℕ → ℕ → ℕ → ℕ) (Θ : ℕ → ℕ → ℕ)
      (mm cA cq cIn : ℕ),
      0 < cA ∧ 0 < cq ∧ 0 < cIn ∧ 2 ≤ mm ∧
      (∀ M i, mm * Θ M i ≤ Θ M (i + 1)) ∧
      (∀ M i, i ≤ Θ M i) ∧
      (∀ m, 0 < θ m ∧ θ m ≤ 1) ∧
      (∀ m, 0 < ρ₀ m ∧ ρ₀ m ≤ 1 / 4) ∧
      (∀ m, InhabitedRobustInnerFamily cIn (ℓIn m) (rIn m) (d m) (θ m)
        (theorem26Gamma s (levels m)) (ρ₀ m) (levels m)) ∧
      (∀ m i x, x + ℓIn m i x ≤ 2 ^ rIn m i x * d m i x) ∧
      (∀ q₀ : ℕ → ℕ, (∀ m, 0 < q₀ m) →
        (∀ᶠ m in Filter.atTop,
          q₀ m ≤ 2 ^ (3 * mm) * cq₀ ^ mm * theorem25Log T m ^ (mm * dq₀)) →
        (∀ m, ChainLandingAt mm (Θ m) (q₀ m)) →
        (∀ m, 0 < chainQuery (d m) (q₀ m) (levels m)) ∧
        (∀ᶠ m in Filter.atTop,
          ((chainRand (rIn m) (d m) (q₀ m) 0 (levels m) : ℕ) : ℝ) ≤
            (cA : ℝ) *
              (Real.rpow (theorem25Log T m : ℝ) (2 * ε m) +
                ((1 : ℝ) / ε m + Real.rpow (theorem25Log T m : ℝ) (ε m)) *
                  (theorem25LogLog T m : ℝ))) ∧
        (∀ᶠ m in Filter.atTop,
          ((chainQuery (d m) (q₀ m) (levels m) : ℕ) : ℝ) ≤ (cq : ℝ) / ε m)) := by
  classical
  obtain ⟨c, c₀, cIn, cQ, cR, B₀, hc, hc₀, hcIn, hcQ, hcR, hB₀, hcross⟩ :=
    exists_terminalCrossover_inhabitedRobustInnerFamily_addressable_sized_budget
  obtain ⟨θ, ρ₀, levels, Θ, mm, cA, cq, hcA, hcq, hmm, hΘstep, hΘunb, hlevels, hθ, hρ₀, hθret,
    hθcQ, hhalf, hcapc, hqterm, hsum⟩ :=
    exists_theorem26_chainRandomness T ε hε s hs0 hs1 cq₀ dq₀ c c₀ cIn cQ cR B₀
      hc hc₀ hcIn hcQ
  set γ : ℕ → ℝ := fun M => theorem26LevelGamma s (levels M) with hγdef
  have hγspec : ∀ M, 0 < γ M ∧ γ M < 1 / 2 ∧ 2 * γ M = theorem26Gamma s (levels M) :=
    fun M => theorem26LevelGamma_spec hs0 hs1 (levels M)
  have hρ₀1 : ∀ M, ρ₀ M ≤ 1 := by
    intro M
    have := (hρ₀ M).2
    linarith
  choose ℓIn rIn d hfam hdpos haddr hMCrec htermrec using fun M =>
    hcross mm (levels M) hmm (θ M) (γ M) (ρ₀ M) (hγspec M).1 (hγspec M).2.1 (hρ₀ M).1
      (hρ₀1 M) (hθ M).1 (hθret M) (hθcQ M) (hhalf M) (hcapc M)
  refine ⟨θ, ρ₀, levels, ℓIn, rIn, d, Θ, mm, cA, cq, cIn, hcA, hcq, hcIn, hmm, hΘstep, hΘunb,
    hθ, hρ₀, ?_, haddr, ?_⟩
  · intro M
    have := hfam M
    rwa [(hγspec M).2.2] at this
  · intro q₀ hq₀pos hq₀poly hq₀land
    -- the last level is always the terminal's: `mainConstructBranch` asks for `i + 1 < levels`
    have hterm : ∀ M b, d M (levels M - 1) b ≤
        terminalQueryCount cQ (θ M ^ (levels M - 1) * ρ₀ M) (γ M) := by
      intro M b
      refine (htermrec M (levels M - 1) b ?_).2
      rintro ⟨-, hlt, -⟩
      have := hlevels M
      omega
    refine ⟨?_, ?_, ?_⟩
    · intro M
      have hl := hlevels M
      obtain ⟨j, hj⟩ : ∃ j, levels M = j + 1 := ⟨levels M - 1, by omega⟩
      rw [hj]
      simpa using hdpos M j (chainQuery (d M) (q₀ M) j)
    · exact hsum rIn d ⟨hdpos, hMCrec, htermrec⟩ q₀ hq₀pos hq₀poly hq₀land
    · filter_upwards [hqterm] with M hM
      refine le_trans ?_ hM
      exact_mod_cast chainQuery_le_of_terminal
        (Q := terminalQueryCount cQ (θ M ^ (levels M - 1) * ρ₀ M) (γ M)) (hlevels M) (hterm M)


/-- **`exists_theorem26_chainAccounting`, with the `levels` identity exposed.**

The same statement with the extra conjunct `levels = theorem26ChainLevels mm (mm·dq₀+1) 2 ε`, taken
from `exists_theorem26_chainRandomness_levels_eq`.  `exists_theorem26_chainIngredients_of_base` uses
it to discharge the `γ` lower-bound-class hypothesis of `exists_theorem26_basicVerifierData` at the
concrete `γ = theorem26Gamma s (levels m)` (`theorem26Gamma_lowerBoundClass`). -/
theorem exists_theorem26_chainAccounting_levels_eq
    (T : ℕ → ℕ) (ε : ℕ → ℝ) (hε : Theorem26EpsilonAdmissible T ε)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (cq₀ dq₀ : ℕ) :
    ∃ (θ ρ₀ : ℕ → ℝ) (levels : ℕ → ℕ) (ℓIn rIn d : ℕ → ℕ → ℕ → ℕ) (Θ : ℕ → ℕ → ℕ)
      (mm cA cq cIn : ℕ),
      levels = theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε ∧
      0 < cA ∧ 0 < cq ∧ 0 < cIn ∧ 2 ≤ mm ∧
      (∀ M i, mm * Θ M i ≤ Θ M (i + 1)) ∧
      (∀ M i, i ≤ Θ M i) ∧
      (∀ m, 0 < θ m ∧ θ m ≤ 1) ∧
      (∀ m, 0 < ρ₀ m ∧ ρ₀ m ≤ 1 / 4) ∧
      (∀ m, InhabitedRobustInnerFamily cIn (ℓIn m) (rIn m) (d m) (θ m)
        (theorem26Gamma s (levels m)) (ρ₀ m) (levels m)) ∧
      (∀ m i x, x + ℓIn m i x ≤ 2 ^ rIn m i x * d m i x) ∧
      (∀ q₀ : ℕ → ℕ, (∀ m, 0 < q₀ m) →
        (∀ᶠ m in Filter.atTop,
          q₀ m ≤ 2 ^ (3 * mm) * cq₀ ^ mm * theorem25Log T m ^ (mm * dq₀)) →
        (∀ m, ChainLandingAt mm (Θ m) (q₀ m)) →
        (∀ m, 0 < chainQuery (d m) (q₀ m) (levels m)) ∧
        (∀ᶠ m in Filter.atTop,
          ((chainRand (rIn m) (d m) (q₀ m) 0 (levels m) : ℕ) : ℝ) ≤
            (cA : ℝ) *
              (Real.rpow (theorem25Log T m : ℝ) (2 * ε m) +
                ((1 : ℝ) / ε m + Real.rpow (theorem25Log T m : ℝ) (ε m)) *
                  (theorem25LogLog T m : ℝ))) ∧
        (∀ᶠ m in Filter.atTop,
          ((chainQuery (d m) (q₀ m) (levels m) : ℕ) : ℝ) ≤ (cq : ℝ) / ε m)) := by
  classical
  obtain ⟨c, c₀, cIn, cQ, cR, B₀, hc, hc₀, hcIn, hcQ, hcR, hB₀, hcross⟩ :=
    exists_terminalCrossover_inhabitedRobustInnerFamily_addressable_sized_budget
  obtain ⟨θ, ρ₀, levels, Θ, mm, cA, cq, hlevdef, hcA, hcq, hmm, hΘstep, hΘunb, hlevels, hθ, hρ₀,
    hθret, hθcQ, hhalf, hcapc, hqterm, hsum⟩ :=
    exists_theorem26_chainRandomness_levels_eq T ε hε s hs0 hs1 cq₀ dq₀ c c₀ cIn cQ cR B₀
      hc hc₀ hcIn hcQ
  set γ : ℕ → ℝ := fun M => theorem26LevelGamma s (levels M) with hγdef
  have hγspec : ∀ M, 0 < γ M ∧ γ M < 1 / 2 ∧ 2 * γ M = theorem26Gamma s (levels M) :=
    fun M => theorem26LevelGamma_spec hs0 hs1 (levels M)
  have hρ₀1 : ∀ M, ρ₀ M ≤ 1 := by
    intro M
    have := (hρ₀ M).2
    linarith
  choose ℓIn rIn d hfam hdpos haddr hMCrec htermrec using fun M =>
    hcross mm (levels M) hmm (θ M) (γ M) (ρ₀ M) (hγspec M).1 (hγspec M).2.1 (hρ₀ M).1
      (hρ₀1 M) (hθ M).1 (hθret M) (hθcQ M) (hhalf M) (hcapc M)
  refine ⟨θ, ρ₀, levels, ℓIn, rIn, d, Θ, mm, cA, cq, cIn, hlevdef, hcA, hcq, hcIn, hmm, hΘstep,
    hΘunb, hθ, hρ₀, ?_, haddr, ?_⟩
  · intro M
    have := hfam M
    rwa [(hγspec M).2.2] at this
  · intro q₀ hq₀pos hq₀poly hq₀land
    -- the last level is always the terminal's: `mainConstructBranch` asks for `i + 1 < levels`
    have hterm : ∀ M b, d M (levels M - 1) b ≤
        terminalQueryCount cQ (θ M ^ (levels M - 1) * ρ₀ M) (γ M) := by
      intro M b
      refine (htermrec M (levels M - 1) b ?_).2
      rintro ⟨-, hlt, -⟩
      have := hlevels M
      omega
    refine ⟨?_, ?_, ?_⟩
    · intro M
      have hl := hlevels M
      obtain ⟨j, hj⟩ : ∃ j, levels M = j + 1 := ⟨levels M - 1, by omega⟩
      rw [hj]
      simpa using hdpos M j (chainQuery (d M) (q₀ M) j)
    · exact hsum rIn d ⟨hdpos, hMCrec, htermrec⟩ q₀ hq₀pos hq₀poly hq₀land
    · filter_upwards [hqterm] with M hM
      refine le_trans ?_ hM
      exact_mod_cast chainQuery_le_of_terminal
        (Q := terminalQueryCount cQ (θ M ^ (levels M - 1) * ρ₀ M) (γ M)) (hlevels M) (hterm M)

/-! ## The level-0 half

### How wide may the robustness parameter be?

`exists_theorem26_basicVerifierData` quantifies its robustness parameter `ρ` over `(0, 1/2]`.  The
lemmas below show why the range cannot extend to `1`: at `ρ = 1` the statement is false, for every
language with a single `δ`-far pair.  This is not the empty-fibre failure
`not_robustSoundnessProb_of_acceptLocal_empty` records: it applies to verifiers all of whose local
accepting sets are nonempty, and is a statement about the normalization of
`RobustLTC.relativeDistance`. -/

/-- **No verifier is robustly sound at robustness `1`.**

Immediate from `PCP.BGHSV04.PCPPVerifier.localDistToAccept_le_one`, which
says the local distance to acceptance is a relative distance and so never exceeds `1`: the
`ρ`-closeness event at `ρ = 1` is the whole probability space, so robust soundness would give
`1 ≤ s`.  One `δ`-far pair is all it takes, and the conclusion is insensitive to every other
parameter of the verifier. -/
theorem not_robustSoundnessProb_one {X : Type} {K proofLen answerBits queryCount : ℕ}
    {Rand : Type} [Fintype Rand] [Nonempty Rand]
    {L : PCP.BGHSV04.PairLanguage X K answerBits} {δ s : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (x : X) (y : PCP.BGHSV04.ImplicitInput K answerBits)
    (hfar : PCP.BGHSV04.IsFarFromLanguage L x y δ) (hs : s < 1) :
    ¬ V.RobustSoundnessProb 1 s := by
  intro hrob
  set π : Fin proofLen → Fin (2 ^ answerBits) :=
    fun _ => ⟨0, Nat.two_pow_pos answerBits⟩ with hπ
  have hconst : Probability.eventProb (fun _ : Rand => True) = 1 := by
    rw [Probability.eventProb_const]
    simp [Probability.propIndicator]
  have hev : (fun R : Rand => V.localDistToAccept x (PCP.BGHSV04.combineProof y π) R ≤ 1) =
      (fun _ : Rand => True) :=
    funext fun R =>
      propext ⟨fun _ => trivial, fun _ => V.localDistToAccept_le_one x _ R⟩
  have hprob := hrob x y hfar π
  rw [hev, hconst] at hprob
  linarith

/-- **The level-`0` datum is unsatisfiable at robustness `1`.**

So a robustness range `(0, 1]` for `exists_theorem26_basicVerifierData` would be too wide: its right
endpoint is refuted for every language admitting a single `δ`-far pair.  The statement therefore
caps `ρ` at `1/2`, the value the chain needs (it asks for robustness `2·ρ₀` with `ρ₀ ≤ 1/4`). -/
theorem isEmpty_presentedRobustVerifierSpec_robustness_one
    {cIn : ℕ} {X : Type} {K proofLen queryCount : ℕ} {Rand : Type} [Fintype Rand] [Nonempty Rand]
    {L : PCP.BGHSV04.PairLanguage X K 1} {δ γ : ℝ}
    (x : X) (y : PCP.BGHSV04.ImplicitInput K 1) (hfar : PCP.BGHSV04.IsFarFromLanguage L x y δ) (hγ : γ < 1) :
    IsEmpty (PresentedRobustVerifierSpec cIn X K proofLen queryCount Rand L δ γ 1 1 1) := by
  refine ⟨fun V => ?_⟩
  exact not_robustSoundnessProb_one V.toSpec.toPCPPVerifier x y hfar hγ V.robust

/-- **The `γ` lower-bound class the chain's own `theorem26Gamma s (levels ·)` satisfies.**

This discharges the hypothesis `∃ A B, 0 < A ∧ ∀ m, 1/A ≤ γ m · (theorem25LogLog T m + B)` of
`exists_theorem26_basicVerifierData` at the `γ` the chain passes.
`levels = theorem26ChainLevels mm (mm·dq₀+1) 2 ε` (from `exists_theorem26_chainAccounting_levels_eq`)
gives, via `theorem26ChainLevels_le_clog` and `Nat.clog 2 n ≤ n` (`Nat.clog_le_of_le_pow` at
`n ≤ 2^n`, `Nat.lt_two_pow_self`), `levels M ≤ C · theorem25LogLog T M + 3` for the fixed constant
`C := 2·(mm·dq₀+1)`, fixed because `mm, dq₀` are chosen once, before this bound is applied at a
specific `M`.  Since `theorem26Gamma s (levels M) = s/(levels M + 2)`, an upper bound on the
denominator gives a lower bound on `theorem26Gamma`, and `C·(LL+3) ≤ C·(LL+5)` folds the `+2` in:
`theorem26Gamma s (levels M) · (theorem25LogLog T M + 5) ≥ s / C`, which is the class membership at
`A := ⌈C/s⌉₊ + 1`, `B := 5`. -/
theorem theorem26Gamma_lowerBoundClass {mm dq₀ : ℕ} (hmm : 2 ≤ mm) {T : ℕ → ℕ} {ε : ℕ → ℝ}
    (hε : Theorem26EpsilonAdmissible T ε) {s : ℝ} (hs0 : 0 < s)
    {levels : ℕ → ℕ} (hlevdef : levels = theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε) :
    ∃ A B : ℕ, 0 < A ∧
      ∀ M, (1 : ℝ) / A ≤ theorem26Gamma s (levels M) * ((theorem25LogLog T M : ℝ) + B) := by
  classical
  have hCpos : 0 < 2 * (mm * dq₀ + 1) := by positivity
  refine ⟨⌈(2 * (mm * dq₀ + 1) : ℝ) / s⌉₊ + 1, 5, by omega, ?_⟩
  intro M
  have hlevM : levels M ≤ 2 * (mm * dq₀ + 1) * theorem25LogLog T M + 3 := by
    rw [hlevdef]
    have h1 := theorem26ChainLevels_le_clog (mm := mm) (dq₀ := mm * dq₀ + 1) (k := 2) hmm hε M
    have h2 : Nat.clog 2 (2 * (mm * dq₀ + 1) * theorem25LogLog T M + 1) ≤
        2 * (mm * dq₀ + 1) * theorem25LogLog T M + 1 :=
      Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    omega
  have hlevMR : (levels M : ℝ) ≤
      (2 * (mm * dq₀ + 1) : ℝ) * (theorem25LogLog T M : ℝ) + 3 := by exact_mod_cast hlevM
  have hLLnn : (0 : ℝ) ≤ (theorem25LogLog T M : ℝ) := Nat.cast_nonneg _
  have hCR : (0 : ℝ) < (2 * (mm * dq₀ + 1) : ℝ) := by exact_mod_cast hCpos
  have hC1 : (1 : ℝ) ≤ (2 * (mm * dq₀ + 1) : ℝ) := by exact_mod_cast hCpos
  have hden_le : (levels M : ℝ) + 2 ≤
      (2 * (mm * dq₀ + 1) : ℝ) * ((theorem25LogLog T M : ℝ) + 5) := by nlinarith [hlevMR, hC1]
  have hden_pos : (0 : ℝ) < (levels M : ℝ) + 2 := by positivity
  have hbig_pos : (0 : ℝ) < (2 * (mm * dq₀ + 1) : ℝ) * ((theorem25LogLog T M : ℝ) + 5) := by
    positivity
  have hgamma_ge : s / ((2 * (mm * dq₀ + 1) : ℝ) * ((theorem25LogLog T M : ℝ) + 5)) ≤
      theorem26Gamma s (levels M) := by
    rw [theorem26Gamma]
    exact div_le_div_of_nonneg_left hs0.le hden_pos hden_le
  have hAgeC : (2 * (mm * dq₀ + 1) : ℝ) / s ≤
      (⌈(2 * (mm * dq₀ + 1) : ℝ) / s⌉₊ : ℝ) + 1 := le_trans (Nat.le_ceil _) (by linarith)
  have hApos : (0 : ℝ) < (⌈(2 * (mm * dq₀ + 1) : ℝ) / s⌉₊ : ℝ) + 1 := by positivity
  have hinvA_le : (1 : ℝ) / ((⌈(2 * (mm * dq₀ + 1) : ℝ) / s⌉₊ : ℕ) + 1 : ℝ) ≤
      s / (2 * (mm * dq₀ + 1) : ℝ) := by
    rw [div_le_div_iff₀ hApos hCR]
    have hthis := hAgeC
    rw [div_le_iff₀ hs0] at hthis
    nlinarith
  have hfinal : s / (2 * (mm * dq₀ + 1) : ℝ) ≤
      theorem26Gamma s (levels M) * ((theorem25LogLog T M : ℝ) + 5) := by
    rw [theorem26Gamma,
      show (s / ((levels M : ℝ) + 2)) * ((theorem25LogLog T M : ℝ) + 5) =
        (s * ((theorem25LogLog T M : ℝ) + 5)) / ((levels M : ℝ) + 2) from by ring,
      div_le_div_iff₀ hCR hden_pos]
    nlinarith [mul_le_mul_of_nonneg_left hden_le hs0.le]
  push_cast
  linarith [hinvA_le, hfinal]

/-- **`weakenProximity`, lifted to `PresentedRobustVerifierSpec`.**

`RobustVerifierSpec.weakenProximity` (in `PCP.BGHSV05.Theorem26.MultiCSP`) only changes the
soundness/robustness hypothesis and reuses `toQueryVerifier`, hence
`PCP.BGHSV04.compositionInnerLang` and the statement of `decisionPresented`, unchanged, so the
extra field transfers as is.  There is no cost in `ρ`, since `weakenProximity`'s proof reuses
`V.robust` unchanged. -/
def PresentedRobustVerifierSpec.weakenProximity {cIn : ℕ} {X : Type}
    {K proofLen queryCount : ℕ} {Rand : Type} [Fintype Rand] {L : PCP.BGHSV04.PairLanguage X K 1}
    {δ δ' s ρ : ℝ} {perQ dec : ℕ}
    (V : PresentedRobustVerifierSpec cIn X K proofLen queryCount Rand L δ' s ρ perQ dec)
    (hδ : δ' ≤ δ) :
    PresentedRobustVerifierSpec cIn X K proofLen queryCount Rand L δ s ρ perQ dec where
  toRobustVerifierSpec := V.toRobustVerifierSpec.weakenProximity hδ
  decisionPresented := V.decisionPresented

end

end PCP.BGHSV05
