import PCP.MRTwoQuery.Section9.GridAsymptotics

/-!
# §9.6 grid size bounds at the relaxed error scale

The size analysis of the §9.6 grid construction of Moshkovitz–Raz, "Two Query PCP with
Sub-Constant Error", splits `log` of the output size into six terms `b0, …, b5`; the lemma
`section96_bᵢ_budget_grid` of `PCP.MRTwoQuery.Section9.GridAsymptotics` bounds the term `bᵢ`
by `(ov/6)·log R` for large `n` (for `b0`, by `log n + (ov/6)·log R`).  Those lemmas take
the `ε`-dependent grid quantities in their `loglog n` form: `log Δ ≤ Kd · loglog n`,
`log |𝕂| ≤ KK · loglog n`, `log |F| ≤ KF · loglog n + (log n) ^ α`.  These shapes come from
`section96_errorLog_le_loglog` applied to Theorem 14's error floor `ε ≥ 1 / (log n) ^ α`,
which makes `errorLogScale ε` `O(loglog n)`.

The scaled parameter range `section96ScaledParameterRange`
(`PCP.MRTwoQuery.Theorem14.LowRegimeRange`), which reaches the low-error regime of Theorem 5,
replaces that floor by the cap `errorLogScale ε ≤ (logInputSize n) ^ Bs` on the error scale.
Each of the bounds above then holds in a `(log n) ^ Bs` form, and this module proves the
corresponding size bounds `section96_bᵢ_budget_grid_scaled`.

Each scaled lemma is an instance of the single-term bound `section96_singleTerm_budget_grid`
(`K · (loglog n) ^ P · (log n) ^ B`, any `B < 1`), at a different `(P, B)` than its `loglog`
counterpart:

| term | loglog form | scaled form | condition |
|---|---|---|---|
| `b3` (`4 log Δ`) | `P=1, B=0` | `P=0, B=Bs` | `Bs < 1` |
| `b2` (`2m log |𝕂|`) | `P=1, B=1-α` | `P=0, B=1-α+Bs` | `Bs < α` |
| `b1` (`cOuter log |F|`) | `P=2, B=α` | `P=1, B=max α Bs` | `max α Bs < 1` |
| `b1` poly | `P=1, B=B1+α` | `P=0, B=B1 + max α Bs` | `B1 + max α Bs < 1` |
| `b4` (`(w+1) log |F|`) | `P=2, B=α` | `P=1, B=max α Bs` | `max α Bs < 1` |

`b0` and `b5` need no scaled variant: `section96_b0_budget_grid` and `section96_b5_budget_grid`
are stated for arbitrary `(P, B)`.

The condition `Bs < α` on `b2` is the restrictive one: it comes from the subfield factor
`|𝕂| ^ (2m)` with `|𝕂| ≥ p² ⌈(1/ε) ^ 1574⌉` and `m ≍ (log n) ^ (1-α)`.  The last section
proves the regime comparison `section96_regime_logPow_le` with `loglog n` replaced by
`(log n) ^ Bs`.

These bounds are used in `PCP.MRTwoQuery.Theorem14.RelaxedSize`, `PCP.MRTwoQuery.Theorem14.Chain`
and `PCP.MRTwoQuery.Theorem14.Envelopes`.  The conditions on the exponents are hypotheses of the
lemmas.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

/-- Fold the two-term scaled field bound `log |F| ≤ KF·(log n)^Bs + (log n)^α` into the single
term `(KF + 1)·(log n)^(max α Bs)`. -/
theorem section96_logF_fold_scaled {KF α Bs : ℝ} {n fF : ℕ}
    (hn16 : 16 ≤ n) (hKF : 0 ≤ KF)
    (hlogFB : Real.log (fF : ℝ) ≤ KF * (Real.log n) ^ Bs + (Real.log n) ^ α) :
    Real.log (fF : ℝ) ≤ (KF + 1) * (Real.log n) ^ (max α Bs) := by
  have hL1 : (1 : ℝ) ≤ Real.log (n : ℝ) := section96_logn_ge_one_nat hn16
  have hBs_le : (Real.log (n : ℝ)) ^ Bs ≤ (Real.log (n : ℝ)) ^ (max α Bs) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)
  have hα_le : (Real.log (n : ℝ)) ^ α ≤ (Real.log (n : ℝ)) ^ (max α Bs) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  nlinarith [hlogFB, mul_le_mul_of_nonneg_left hBs_le hKF]

/-- `(log n)^a * (log n)^b = (log n)^(a+b)` for `n ≥ 16`. -/
theorem section96_logn_rpow_add {a b : ℝ} {n : ℕ} (hn16 : 16 ≤ n) :
    (Real.log (n : ℝ)) ^ a * (Real.log (n : ℝ)) ^ b = (Real.log (n : ℝ)) ^ (a + b) :=
  (Real.rpow_add (lt_of_lt_of_le one_pos (section96_logn_ge_one_nat hn16)) a b).symm

/-- **Scaled `b3` grid bound (`4·log Δ ≤ (ov/6)·log R`).**  The scaled-range counterpart of
`section96_b3_budget_grid`: for `Bs < 1`, there is `n₀` such that for `n ≥ n₀`, if
`log Δ ≤ Kd·(log n)^Bs` and `log n / loglog n ≤ ov·log R` then `4·log Δ ≤ (ov/6)·log R`.
Single-term at `P = 0`, `B = Bs`. -/
theorem section96_b3_budget_grid_scaled {Kd Bs : ℝ} (hKd : 0 ≤ Kd) (hBs1 : Bs < 1) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ {Δ : ℕ} {ov logR : ℝ},
      1 ≤ Δ →
      Real.log (Δ : ℝ) ≤ Kd * (Real.log n) ^ Bs →
      Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ ov * logR →
      ((4 : ℕ) : ℝ) * Real.log (Δ : ℝ) ≤ (ov / 6) * logR := by
  obtain ⟨n₀, h⟩ := section96_singleTerm_budget_grid (K := 4 * Kd) (B := Bs) 0
    (by linarith) hBs1
  refine ⟨n₀, fun n hn Δ ov logR hΔ1 hΔ hroom => ?_⟩
  have hlogΔ_nonneg : 0 ≤ Real.log (Δ : ℝ) := Real.log_nonneg (by exact_mod_cast hΔ1)
  refine h n hn (exp := ((4 : ℕ) : ℝ)) (cap := ((4 : ℕ) : ℝ)) (logBase := Real.log (Δ : ℝ))
    (by norm_num) le_rfl hlogΔ_nonneg ?_ hroom
  rw [pow_zero, mul_one]
  push_cast
  nlinarith [hΔ]

/-- **Scaled `b2` grid bound (`2m·log|𝕂| ≤ (ov/6)·log R`).**  The scaled-range counterpart of
`section96_b2_budget_grid`, with the subfield bound `KK·(log n)^Bs`.  Single-term at `P = 0`,
`B = 1 - α + Bs`, so the condition is exactly `Bs < α`, the restrictive one for the scaled
range. -/
theorem section96_b2_budget_grid_scaled {Km KK α Bs : ℝ} (hKm : 0 ≤ Km) (hKK : 0 ≤ KK)
    (hBs_lt : Bs < α) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ {m kK : ℕ} {ov logR : ℝ},
      1 ≤ kK →
      (m : ℝ) ≤ Km * (Real.log n) ^ (1 - α) →
      Real.log (kK : ℝ) ≤ KK * (Real.log n) ^ Bs →
      Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ ov * logR →
      (2 * (m : ℝ)) * Real.log (kK : ℝ) ≤ (ov / 6) * logR := by
  obtain ⟨n₀, h⟩ := section96_singleTerm_budget_grid (K := 2 * Km * KK) (B := 1 - α + Bs) 0
    (by positivity) (by linarith)
  refine ⟨max 16 n₀, fun n hn m kK ov logR hkK1 hm hK hroom => ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hn₀ : n₀ ≤ n := le_trans (le_max_right _ _) hn
  have hlogK_nonneg : 0 ≤ Real.log (kK : ℝ) := Real.log_nonneg (by exact_mod_cast hkK1)
  have hMb_nonneg : 0 ≤ Km * (Real.log (n : ℝ)) ^ (1 - α) :=
    le_trans (by positivity : (0 : ℝ) ≤ (m : ℝ)) hm
  refine h n hn₀ (exp := 2 * (m : ℝ)) (cap := 2 * (m : ℝ)) (logBase := Real.log (kK : ℝ))
    (by positivity) le_rfl hlogK_nonneg ?_ hroom
  rw [pow_zero, mul_one]
  have hprod : (m : ℝ) * Real.log (kK : ℝ)
      ≤ (Km * (Real.log (n : ℝ)) ^ (1 - α)) * (KK * (Real.log (n : ℝ)) ^ Bs) :=
    mul_le_mul hm hK hlogK_nonneg hMb_nonneg
  have hcomb : (Real.log (n : ℝ)) ^ (1 - α) * (Real.log (n : ℝ)) ^ Bs
      = (Real.log (n : ℝ)) ^ (1 - α + Bs) := section96_logn_rpow_add hn16
  calc (2 * (m : ℝ)) * Real.log (kK : ℝ) = 2 * ((m : ℝ) * Real.log (kK : ℝ)) := by ring
    _ ≤ 2 * ((Km * (Real.log (n : ℝ)) ^ (1 - α)) * (KK * (Real.log (n : ℝ)) ^ Bs)) := by
        linarith [hprod]
    _ = 2 * Km * KK * ((Real.log (n : ℝ)) ^ (1 - α) * (Real.log (n : ℝ)) ^ Bs) := by ring
    _ = 2 * Km * KK * (Real.log (n : ℝ)) ^ (1 - α + Bs) := by rw [hcomb]

/-- **Scaled `b1` grid bound (`cOuter·log|F| ≤ (ov/6)·log R`).**  The scaled-range counterpart
of `section96_b1_budget_grid`: `cOuter` still has the `ε`-independent `loglog n` cap, but the
field bound is `KF·(log n)^Bs + (log n)^α`.  Single-term at `P = 1`, `B = max α Bs`. -/
theorem section96_b1_budget_grid_scaled {Kw KF α Bs : ℝ} (hKw : 0 ≤ Kw) (hKF : 0 ≤ KF)
    (hmax1 : max α Bs < 1) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ {fF : ℕ} {cOuter ov logR : ℝ},
      0 ≤ cOuter →
      cOuter ≤ 6 + 6 * (Kw * Real.log (Real.log n)) →
      0 ≤ Real.log (fF : ℝ) →
      Real.log (fF : ℝ) ≤ KF * (Real.log n) ^ Bs + (Real.log n) ^ α →
      Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ ov * logR →
      cOuter * Real.log (fF : ℝ) ≤ (ov / 6) * logR := by
  obtain ⟨n₀, h⟩ := section96_singleTerm_budget_grid (K := (6 + 6 * Kw) * (KF + 1))
    (B := max α Bs) 1 (by positivity) hmax1
  refine ⟨max 16 n₀, fun n hn fF cOuter ov logR hc0 hcB hlogF0 hlogFB hroom => ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hn₀ : n₀ ≤ n := le_trans (le_max_right _ _) hn
  have hL1 : 1 ≤ Real.log (Real.log (n : ℝ)) := section96_loglog_ge_one_nat hn16
  have hcoeff : cOuter ≤ (6 + 6 * Kw) * Real.log (Real.log (n : ℝ)) := by
    have h6 : (6 : ℝ) ≤ 6 * Real.log (Real.log (n : ℝ)) := by nlinarith [hL1]
    nlinarith [hcB, h6]
  have hlogF := section96_logF_fold_scaled (KF := KF) (α := α) (Bs := Bs) hn16 hKF hlogFB
  refine h n hn₀ (exp := cOuter) (cap := cOuter) (logBase := Real.log (fF : ℝ))
    hc0 le_rfl hlogF0 ?_ hroom
  rw [pow_one]
  have hbig : cOuter * Real.log (fF : ℝ)
      ≤ ((6 + 6 * Kw) * Real.log (Real.log (n : ℝ)))
        * ((KF + 1) * (Real.log (n : ℝ)) ^ (max α Bs)) :=
    mul_le_mul hcoeff hlogF hlogF0 (le_trans hc0 hcoeff)
  nlinarith [hbig]

/-- **Scaled poly `b1` grid bound.**  The scaled-range counterpart of
`section96_b1_budget_grid_poly` (the §9.4 inner-arity variant, whose `cOuter` cap is polylog rather
than loglog).  Single-term at `P = 0`, `B = B1 + max α Bs`. -/
theorem section96_b1_budget_grid_poly_scaled {Kc KF α B1 Bs : ℝ} (hKc : 0 ≤ Kc) (hKF : 0 ≤ KF)
    (hsum : B1 + max α Bs < 1) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ {fF : ℕ} {cOuter ov logR : ℝ},
      0 ≤ cOuter →
      cOuter ≤ Kc * (Real.log n) ^ B1 →
      0 ≤ Real.log (fF : ℝ) →
      Real.log (fF : ℝ) ≤ KF * (Real.log n) ^ Bs + (Real.log n) ^ α →
      Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ ov * logR →
      cOuter * Real.log (fF : ℝ) ≤ (ov / 6) * logR := by
  obtain ⟨n₀, h⟩ := section96_singleTerm_budget_grid (K := Kc * (KF + 1))
    (B := B1 + max α Bs) 0 (by positivity) hsum
  refine ⟨max 16 n₀, fun n hn fF cOuter ov logR hc0 hcB hlogF0 hlogFB hroom => ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hn₀ : n₀ ≤ n := le_trans (le_max_right _ _) hn
  have hcap_nn : 0 ≤ Kc * (Real.log (n : ℝ)) ^ B1 := by positivity
  have hlogF := section96_logF_fold_scaled (KF := KF) (α := α) (Bs := Bs) hn16 hKF hlogFB
  refine h n hn₀ (exp := cOuter) (cap := Kc * (Real.log (n : ℝ)) ^ B1)
    (logBase := Real.log (fF : ℝ)) hc0 hcB hlogF0 ?_ hroom
  rw [pow_zero, mul_one]
  have hcomb : (Real.log (n : ℝ)) ^ B1 * (Real.log (n : ℝ)) ^ (max α Bs)
      = (Real.log (n : ℝ)) ^ (B1 + max α Bs) := section96_logn_rpow_add hn16
  have hbig : (Kc * (Real.log (n : ℝ)) ^ B1) * Real.log (fF : ℝ)
      ≤ (Kc * (Real.log (n : ℝ)) ^ B1) * ((KF + 1) * (Real.log (n : ℝ)) ^ (max α Bs)) :=
    mul_le_mul_of_nonneg_left hlogF hcap_nn
  calc (Kc * (Real.log (n : ℝ)) ^ B1) * Real.log (fF : ℝ)
      ≤ (Kc * (Real.log (n : ℝ)) ^ B1) * ((KF + 1) * (Real.log (n : ℝ)) ^ (max α Bs)) := hbig
    _ = Kc * (KF + 1) * ((Real.log (n : ℝ)) ^ B1 * (Real.log (n : ℝ)) ^ (max α Bs)) := by ring
    _ = Kc * (KF + 1) * (Real.log (n : ℝ)) ^ (B1 + max α Bs) := by rw [hcomb]

/-- **Scaled `b4` grid bound (`(w+1)·log|F| ≤ (ov/6)·log R`).**  The scaled-range counterpart
of `section96_b4_budget_grid`.  Single-term at `P = 1`, `B = max α Bs`. -/
theorem section96_b4_budget_grid_scaled {Kw KF α Bs : ℝ} (hKw : 0 ≤ Kw) (hKF : 0 ≤ KF)
    (hmax1 : max α Bs < 1) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ {fF wexp : ℕ} {ov logR : ℝ},
      (wexp : ℝ) ≤ Kw * Real.log (Real.log n) →
      0 ≤ Real.log (fF : ℝ) →
      Real.log (fF : ℝ) ≤ KF * (Real.log n) ^ Bs + (Real.log n) ^ α →
      Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ ov * logR →
      ((wexp + 1 : ℕ) : ℝ) * Real.log (fF : ℝ) ≤ (ov / 6) * logR := by
  obtain ⟨n₀, h⟩ := section96_singleTerm_budget_grid (K := (1 + Kw) * (KF + 1))
    (B := max α Bs) 1 (by positivity) hmax1
  refine ⟨max 16 n₀, fun n hn fF wexp ov logR hw hlogF0 hlogFB hroom => ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hn₀ : n₀ ≤ n := le_trans (le_max_right _ _) hn
  have hL1 : 1 ≤ Real.log (Real.log (n : ℝ)) := section96_loglog_ge_one_nat hn16
  have hcoeff : ((wexp + 1 : ℕ) : ℝ) ≤ (1 + Kw) * Real.log (Real.log (n : ℝ)) := by
    have hwcast : ((wexp + 1 : ℕ) : ℝ) = (wexp : ℝ) + 1 := by push_cast; ring
    rw [hwcast]; nlinarith [hw, hL1]
  have hlogF := section96_logF_fold_scaled (KF := KF) (α := α) (Bs := Bs) hn16 hKF hlogFB
  have hc0 : 0 ≤ ((wexp + 1 : ℕ) : ℝ) := by positivity
  refine h n hn₀ (exp := ((wexp + 1 : ℕ) : ℝ)) (cap := ((wexp + 1 : ℕ) : ℝ))
    (logBase := Real.log (fF : ℝ)) hc0 le_rfl hlogF0 ?_ hroom
  rw [pow_one]
  have hbig : ((wexp + 1 : ℕ) : ℝ) * Real.log (fF : ℝ)
      ≤ ((1 + Kw) * Real.log (Real.log (n : ℝ)))
        * ((KF + 1) * (Real.log (n : ℝ)) ^ (max α Bs)) :=
    mul_le_mul hcoeff hlogF hlogF0 (le_trans hc0 hcoeff)
  nlinarith [hbig]


/-- **The six-term grid size bound at the relaxed error scale.**  The scaled-range counterpart
of `section96_sixBudget_grid_assembled_polyB1`: the three `ε`-dependent parameter bounds
(`log |F|`, `log |𝕂|`, `log Δ`) are assumed at `(log n) ^ Bs` rather than `loglog n`, while the
`ε`-independent ones (`w`, `m`, the `b0`/`b5` bounds) are unchanged.

The only new condition is `Bs < α`.  It also settles the `b1`/`b4` conditions: `Bs < α` gives
`max α Bs = α`, so those terms are bounded under the same `α < 1` / `B1 + α < 1` conditions as
in the `loglog` version.  The proof assembles the six terms as in the `loglog` version, with the
four `ε`-dependent bounds replaced by their scaled forms. -/
theorem section96_sixBudget_grid_assembled_polyB1_scaled
    (Kw KF KK Kd Km α Bs : ℝ)
    (hKw : 0 ≤ Kw) (hKF : 0 ≤ KF) (hKK : 0 ≤ KK) (hKd : 0 ≤ Kd) (hKm : 0 ≤ Km)
    (hα1 : α < 1) (hBs_lt : Bs < α)
    (Kc B1 : ℝ) (hKc : 0 ≤ Kc) (hB1sum : B1 + α < 1)
    (P0 : ℕ) (K0 B0 : ℝ) (hK0 : 0 ≤ K0) (hB0 : B0 < 1)
    (P5 : ℕ) (K5 B5 : ℝ) (hK5 : 0 ≤ K5) (hB5 : B5 < 1) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ {fF kK Δ m wexp : ℕ}
        {R ov cOuter cInner binomExp logh tail cap5 logFBd logΔBd : ℝ},
        1 < R → 0 ≤ ov →
        1 ≤ fF → 1 ≤ kK → 1 ≤ Δ →
        0 ≤ cOuter → 0 ≤ cInner → 0 ≤ binomExp →
        Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ ov * Real.log R →
        (m : ℝ) * logh ≤ Real.log (n : ℝ) + tail →
        tail + (m : ℝ) * (Real.log (fF : ℝ) - logh)
          ≤ K0 * (Real.log (Real.log n)) ^ P0 * (Real.log n) ^ B0 →
        cOuter ≤ Kc * (Real.log n) ^ B1 →
        Real.log (fF : ℝ) ≤ KF * (Real.log n) ^ Bs + (Real.log n) ^ α →
        (wexp : ℝ) ≤ Kw * Real.log (Real.log n) →
        (m : ℝ) ≤ Km * (Real.log n) ^ (1 - α) →
        Real.log (kK : ℝ) ≤ KK * (Real.log n) ^ Bs →
        Real.log (Δ : ℝ) ≤ Kd * (Real.log n) ^ Bs →
        cInner * binomExp ≤ cap5 →
        Real.log (fF : ℝ) ≤ logFBd →
        Real.log (Δ : ℝ) ≤ logΔBd →
        cap5 * logFBd + logΔBd ≤ K5 * (Real.log (Real.log n)) ^ P5 * (Real.log n) ^ B5 →
        ∃ b0 b1 b2 b3 b4 b5 : ℝ,
          b0 + b1 + b2 + b3 + b4 + b5 ≤ ov ∧
          ((fF ^ m : ℕ) : ℝ) ≤ (n : ℝ) * Real.rpow R b0 ∧
          Real.rpow (fF : ℝ) cOuter ≤ Real.rpow R b1 ∧
          Real.rpow (kK : ℝ) (2 * (m : ℝ)) ≤ Real.rpow R b2 ∧
          ((Δ : ℝ) ^ (4 : ℕ)) ≤ Real.rpow R b3 ∧
          ((fF : ℝ) ^ (wexp + 1)) ≤ Real.rpow R b4 ∧
          Real.rpow (fF : ℝ) (cInner * binomExp) * (Δ : ℝ) ≤ Real.rpow R b5 := by
  have hmax : max α Bs = α := max_eq_left hBs_lt.le
  obtain ⟨nb0, h0⟩ := section96_b0_budget_grid P0 hK0 hB0
  obtain ⟨nb1, h1⟩ := section96_b1_budget_grid_poly_scaled (Kc := Kc) (KF := KF) (α := α)
    (B1 := B1) (Bs := Bs) hKc hKF (by rw [hmax]; exact hB1sum)
  obtain ⟨nb2, h2⟩ := section96_b2_budget_grid_scaled (Km := Km) (KK := KK) (α := α) (Bs := Bs)
    hKm hKK hBs_lt
  obtain ⟨nb3, h3⟩ := section96_b3_budget_grid_scaled (Kd := Kd) (Bs := Bs) hKd
    (lt_trans hBs_lt hα1)
  obtain ⟨nb4, h4⟩ := section96_b4_budget_grid_scaled (Kw := Kw) (KF := KF) (α := α) (Bs := Bs)
    hKw hKF (by rw [hmax]; exact hα1)
  obtain ⟨nb5, h5⟩ := section96_b5_budget_grid P5 hK5 hB5
  refine ⟨max nb0 (max nb1 (max nb2 (max nb3 (max nb4 (max nb5 1))))), fun n hn => ?_⟩
  intro fF kK Δ m wexp R ov cOuter cInner binomExp logh tail cap5 logFBd logΔBd
    hR hov hfF hkK hΔ hcO hcI hbinom hroom hnear hb0dom hcOcap hlogFB hw hm hlogK hlogΔ
    hcap5 hFbd hΔbd hb5dom
  obtain ⟨hn0, hr⟩ := Nat.max_le.mp hn
  obtain ⟨hn1, hr⟩ := Nat.max_le.mp hr
  obtain ⟨hn2, hr⟩ := Nat.max_le.mp hr
  obtain ⟨hn3, hr⟩ := Nat.max_le.mp hr
  obtain ⟨hn4, hr⟩ := Nat.max_le.mp hr
  obtain ⟨hn5, hn1le⟩ := Nat.max_le.mp hr
  have hlogF0 : 0 ≤ Real.log (fF : ℝ) := Real.log_nonneg (by exact_mod_cast hfF)
  have hlog0 := h0 n hn0 hnear hb0dom hroom
  have hlog1 := h1 n hn1 hcO hcOcap hlogF0 hlogFB hroom
  have hlog2 := h2 n hn2 hkK hm hlogK hroom
  have hlog3 := h3 n hn3 hΔ hlogΔ hroom
  have hlog4 := h4 n hn4 hw hlogF0 hlogFB hroom
  have hexp5nn : 0 ≤ cInner * binomExp := mul_nonneg hcI hbinom
  have hlog5 := h5 n hn5 hexp5nn hcap5 hlogF0 hFbd hΔbd hb5dom hroom
  exact section96_sixFactorBudget hfF hkK hΔ hR n hn1le hlog0 hlog1 hlog2 hlog3 hlog4 hlog5

/-! ### The §9.6 regime comparison at the scaled bound

`section96_regime_loglog_le` proves the regime cap `M·loglog n + log 2 ≤ (logb 2 n)^α · log 2`.
On the scaled range the counterpart has `loglog n` replaced by `(log n)^Bs`; here the condition
`Bs < α` enters the parameter choice rather than a size bound.
-/

/-- Threshold for `section96_regime_logPow_le`: `max 65536 ⌈exp (A ^ (1/(α-Bs)))⌉` with
`A = (M + 2 log 2)/log 2`; past it, `(log n)^(α-Bs) ≥ A`. -/
noncomputable def section96ScaledRegimeThreshold (M α Bs : ℝ) : ℕ :=
  max 65536
    (Nat.ceil (Real.exp (Real.rpow ((M + 2 * Real.log 2) / Real.log 2) (1 / (α - Bs)))))

theorem section96ScaledRegimeThreshold_ge_65536 (M α Bs : ℝ) :
    65536 ≤ section96ScaledRegimeThreshold M α Bs := le_max_left _ _

/-- **Regime comparison at the scaled bound.**  For `0 < Bs < α ≤ 1` and `0 ≤ M`, past
`section96ScaledRegimeThreshold M α Bs`,
`M · (log n)^Bs + log 2 ≤ (logb 2 n)^α · log 2`.

This is `section96_regime_loglog_le` with `loglog n` replaced by `(log n)^Bs`; the proof uses
only that `(log n)^(α-Bs) ≥ A` past the threshold. -/
theorem section96_regime_logPow_le {M α Bs : ℝ} {n : ℕ}
    (hα1 : α ≤ 1) (hM : 0 ≤ M) (hBs0 : 0 < Bs) (hBs_lt : Bs < α)
    (hn : section96ScaledRegimeThreshold M α Bs ≤ n) :
    M * Real.rpow (Real.log (n : ℝ)) Bs + Real.log 2 ≤
      Real.rpow (Real.logb 2 (n : ℝ)) α * Real.log 2 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt_one : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hn16 : 16 ≤ n := le_trans (by norm_num) (le_trans (section96ScaledRegimeThreshold_ge_65536 M α Bs) hn)
  have hL1 : (1 : ℝ) ≤ Real.log (n : ℝ) := section96_logn_ge_one_nat hn16
  have hL0 : (0 : ℝ) < Real.log (n : ℝ) := lt_of_lt_of_le one_pos hL1
  have hgap : (0 : ℝ) < α - Bs := by linarith
  set A : ℝ := (M + 2 * Real.log 2) / Real.log 2 with hA
  have hA0 : (0 : ℝ) ≤ A := by rw [hA]; positivity
  -- the threshold gives `exp (A ^ (1/(α-Bs))) ≤ n`, hence `A ^ (1/(α-Bs)) ≤ log n`
  have hWL : Real.rpow A (1 / (α - Bs)) ≤ Real.log (n : ℝ) := by
    have hceil : Nat.ceil (Real.exp (Real.rpow A (1 / (α - Bs)))) ≤ n :=
      le_trans (le_max_right _ _) hn
    have hexp_le : Real.exp (Real.rpow A (1 / (α - Bs))) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
    calc Real.rpow A (1 / (α - Bs))
        = Real.log (Real.exp (Real.rpow A (1 / (α - Bs)))) := (Real.log_exp _).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hexp_le
  -- hence `A ≤ (log n) ^ (α - Bs)`
  have hAle : A ≤ Real.rpow (Real.log (n : ℝ)) (α - Bs) := by
    have hstep : Real.rpow (Real.rpow A (1 / (α - Bs))) (α - Bs) ≤
        Real.rpow (Real.log (n : ℝ)) (α - Bs) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hA0 _) hWL hgap.le
    have hid : Real.rpow (Real.rpow A (1 / (α - Bs))) (α - Bs) = A := by
      show (A ^ (1 / (α - Bs))) ^ (α - Bs) = A
      rw [← Real.rpow_mul hA0, one_div, inv_mul_cancel₀ hgap.ne', Real.rpow_one]
    rwa [hid] at hstep
  -- `(log n)^α = (log n)^Bs · (log n)^(α-Bs) ≥ (log n)^Bs · A`
  have hBs1 : (1 : ℝ) ≤ Real.rpow (Real.log (n : ℝ)) Bs := Real.one_le_rpow hL1 hBs0.le
  have hsplit : Real.rpow (Real.log (n : ℝ)) α =
      Real.rpow (Real.log (n : ℝ)) Bs * Real.rpow (Real.log (n : ℝ)) (α - Bs) := by
    show (Real.log (n : ℝ)) ^ α = (Real.log (n : ℝ)) ^ Bs * (Real.log (n : ℝ)) ^ (α - Bs)
    rw [section96_logn_rpow_add (a := Bs) (b := α - Bs) hn16]
    congr 1
    ring
  have hprod : Real.rpow (Real.log (n : ℝ)) Bs * A ≤ Real.rpow (Real.log (n : ℝ)) α := by
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hAle (by linarith)
  -- `M·L^Bs + log 2 ≤ L^α · log 2`
  have hkey : M * Real.rpow (Real.log (n : ℝ)) Bs + Real.log 2 ≤
      Real.rpow (Real.log (n : ℝ)) α * Real.log 2 := by
    have hexpand : Real.rpow (Real.log (n : ℝ)) Bs * A * Real.log 2
        = Real.rpow (Real.log (n : ℝ)) Bs * (M + 2 * Real.log 2) := by
      rw [hA]; field_simp
    nlinarith [mul_le_mul_of_nonneg_right hprod hlog2.le, hexpand, hBs1, hlog2]
  -- finally `L^α · log 2 ≤ (logb 2 n)^α · log 2`, since `(logb 2 n)^α = L^α · (log 2)^(-α)`
  have hlogb : Real.rpow (Real.logb 2 (n : ℝ)) α * Real.log 2
      = Real.rpow (Real.log (n : ℝ)) α * Real.rpow (Real.log 2) (1 - α) := by
    have hdiv : Real.logb 2 (n : ℝ) = Real.log (n : ℝ) / Real.log 2 := rfl
    rw [hdiv]
    show (Real.log (n : ℝ) / Real.log 2) ^ α * Real.log 2
      = Real.log (n : ℝ) ^ α * Real.log 2 ^ (1 - α)
    rw [Real.div_rpow hL0.le hlog2.le, Real.rpow_sub hlog2, Real.rpow_one]
    field_simp
  have hlow : Real.log 2 ≤ Real.rpow (Real.log 2) (1 - α) := by
    have h : (Real.log 2) ^ (1 : ℝ) ≤ (Real.log 2) ^ (1 - α) :=
      Real.rpow_le_rpow_of_exponent_ge hlog2 hlog2_lt_one.le (by linarith)
    rwa [Real.rpow_one] at h
  have hLα0 : (0 : ℝ) ≤ Real.rpow (Real.log (n : ℝ)) α := Real.rpow_nonneg hL0.le _
  rw [hlogb]
  calc M * Real.rpow (Real.log (n : ℝ)) Bs + Real.log 2
      ≤ Real.rpow (Real.log (n : ℝ)) α * Real.log 2 := hkey
    _ ≤ Real.rpow (Real.log (n : ℝ)) α * Real.rpow (Real.log 2) (1 - α) :=
        mul_le_mul_of_nonneg_left hlow hLα0


end

end
end PCP.MRTwoQuery
