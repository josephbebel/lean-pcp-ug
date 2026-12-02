import PCP.MRTwoQuery.Theorem14.ListMax

/-!
# Theorem 14: logarithmic bounds on budget terms, and degree and alphabet constants

Auxiliary bounds for the size and error analysis of Theorem 14 of Moshkovitz–Raz (MR),
*Two Query PCP with Sub-Constant Error*. A *budget* is a lower bound on a parameter (field size,
prime, degree `Δ`) of the construction that makes one error term at most `ε`; the parameters are
chosen as maxima of such budgets.

* Logarithmic bounds `log(term) ≤ K · loglog n` for the individual terms of the field budget
  `theorem14FieldBudgetScale`, and the envelope constant
  `theorem14BudgetScaleEnvelopeConstant_abstract`.
* Bounds on the §9.6 choice of `Δ` (`theorem14_log_Delta_le`), on the §18 inner arity
  (`theorem14_innerArity_le_poly`, `theorem14_fact1_capOuter_assembled`) and on the right degree
  `T(Δ)^3` (`theorem14_T_cube_le_errorPolyScale_of_logDelta`).
* Lemmas showing that a parameter at least its budget makes the corresponding §9, §16 or §18 error
  term at most `ε` (`theorem14_primeBudget_rpow_le`, `theorem14_fieldBudget_rpow_le`, ...).
* The constants depending only on the expander family in the right/left degree and alphabet bounds
  of Theorem 14 (`theorem14RightDegreeConstant`, `theorem14LeftAlphabetConstant`, ...).
-/

namespace PCP.MRTwoQuery
section

noncomputable section
/-! ### Logarithms of ceiling-power budget terms

The terms of `theorem14FieldBudgetScale` have the form `⌈(C/ε')^r⌉ · num` with a plain
`Nat.ceil` (rather than the form `⌈num·(C/ε')^r⌉` of `theorem14ScaledFieldRealRpowBudgetMin`).
These lemmas bound the `Real.log` of one such term by `Ksum · loglog n`; they are used in
`theorem14_log_fieldBudgetScale_loglog_le`. -/

/-- Variant of `theorem14_realRpowBudget_log_le_of_pos` for `⌈(C/ε)^r⌉` with an exponent
`r ≥ 0` (rather than `e⁻¹`) and `0 < C`. -/
theorem theorem14_logNatSize_ceil_rpow_div_le_errorLogScale_of_pos
    {ε C r : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hC : 0 < C) (hr : 0 ≤ r) :
    PCP.logNatSize (Nat.ceil (Real.rpow (C / ε) r)) ≤
      theorem14LogBudgetConstant (max C 1) r * errorLogScale ε := by
  have hCmax : 1 ≤ max C 1 := le_max_right _ _
  have hbase_le : C / ε ≤ max C 1 / ε :=
    div_le_div_of_nonneg_right (le_max_left _ _) (le_of_lt hε0)
  have hpow_le : Real.rpow (C / ε) r ≤ Real.rpow (max C 1 / ε) r :=
    Real.rpow_le_rpow (le_of_lt (div_pos hC hε0)) hbase_le hr
  exact le_trans (logNatSize_mono (Nat.ceil_mono hpow_le))
    (theorem14_logNatSize_ceil_rpow_div_le_errorLogScale hε0 hε1 hCmax hr)

/-- `log ⌈(C/ε')^r⌉ ≤ Ksum·S`, given `errorLogScale ε' ≤ ELS·S` and
`theorem14LogBudgetConstant (max C 1) r · ELS ≤ Ksum`. -/
theorem theorem14_log_ceilRpow_scaled_le {ε' C r ELS Ksum S : ℝ}
    (hε0 : 0 < ε') (hε1 : ε' < 1) (hC : 0 < C) (hr : 0 ≤ r) (hS0 : 0 ≤ S)
    (hErr : errorLogScale ε' ≤ ELS * S)
    (hc : theorem14LogBudgetConstant (max C 1) r * ELS ≤ Ksum) :
    Real.log ((Nat.ceil (Real.rpow (C / ε') r) : ℕ) : ℝ) ≤ Ksum * S := by
  have h1 : 1 ≤ Nat.ceil (Real.rpow (C / ε') r) :=
    Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos (div_pos hC hε0) r)
  have hlog := logNatSize_nat_log_le h1
  have hb := theorem14_logNatSize_ceil_rpow_div_le_errorLogScale_of_pos hε0 hε1 hC hr
  have hK0 : 0 ≤ theorem14LogBudgetConstant (max C 1) r :=
    theorem14LogBudgetConstant_nonneg (le_max_right _ _) hr
  have hKErr : theorem14LogBudgetConstant (max C 1) r * errorLogScale ε' ≤
      theorem14LogBudgetConstant (max C 1) r * ELS * S := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hErr hK0
  have hfin := mul_le_mul_of_nonneg_right hc hS0
  linarith

/-- The `S := loglog n` instance of `theorem14_log_ceilRpow_scaled_le`. -/
theorem theorem14_log_ceilRpow_loglog_le {ε' C r ELS Ksum : ℝ} {n : ℕ}
    (hε0 : 0 < ε') (hε1 : ε' < 1) (hC : 0 < C) (hr : 0 ≤ r) (hn16 : 16 ≤ n)
    (hErr : errorLogScale ε' ≤ ELS * Real.log (Real.log (n : ℝ)))
    (hc : theorem14LogBudgetConstant (max C 1) r * ELS ≤ Ksum) :
    Real.log ((Nat.ceil (Real.rpow (C / ε') r) : ℕ) : ℝ) ≤
      Ksum * Real.log (Real.log (n : ℝ)) :=
  theorem14_log_ceilRpow_scaled_le hε0 hε1 hC hr
    (le_trans (zero_le_one : (0 : ℝ) ≤ 1) (section96_loglog_ge_one_nat hn16)) hErr hc

/-- `log(⌈(C/ε')^r⌉·num) ≤ Ksum·S`, given `errorLogScale ε' ≤ ELS·S`, `log num ≤ Cnum·S`, and
`theorem14LogBudgetConstant (max C 1) r · ELS + Cnum ≤ Ksum`. -/
theorem theorem14_log_ceilRpow_mul_scaled_le {ε' C r ELS Cnum Ksum S : ℝ} {num : ℕ}
    (hε0 : 0 < ε') (hε1 : ε' < 1) (hC : 0 < C) (hr : 0 ≤ r) (hnum : 1 ≤ num) (hS0 : 0 ≤ S)
    (hErr : errorLogScale ε' ≤ ELS * S)
    (hnumb : Real.log ((num : ℕ) : ℝ) ≤ Cnum * S)
    (hc : theorem14LogBudgetConstant (max C 1) r * ELS + Cnum ≤ Ksum) :
    Real.log ((Nat.ceil (Real.rpow (C / ε') r) * num : ℕ) : ℝ) ≤ Ksum * S := by
  have h1 : 1 ≤ Nat.ceil (Real.rpow (C / ε') r) :=
    Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos (div_pos hC hε0) r)
  have hceilR : (0 : ℝ) < ((Nat.ceil (Real.rpow (C / ε') r) : ℕ) : ℝ) := by exact_mod_cast h1
  have hnumR : (0 : ℝ) < ((num : ℕ) : ℝ) := by exact_mod_cast hnum
  rw [Nat.cast_mul, Real.log_mul (ne_of_gt hceilR) (ne_of_gt hnumR)]
  have hceil := theorem14_log_ceilRpow_scaled_le hε0 hε1 hC hr hS0 hErr
    (le_refl (theorem14LogBudgetConstant (max C 1) r * ELS))
  have hfin := mul_le_mul_of_nonneg_right hc hS0
  have hexp : (theorem14LogBudgetConstant (max C 1) r * ELS + Cnum) * S
      = theorem14LogBudgetConstant (max C 1) r * ELS * S + Cnum * S := by ring
  linarith [hceil, hnumb, hfin, hexp.le, hexp.ge]

/-- The `S := loglog n` instance of `theorem14_log_ceilRpow_mul_scaled_le`. -/
theorem theorem14_log_ceilRpow_mul_loglog_le {ε' C r ELS Cnum Ksum : ℝ} {num n : ℕ}
    (hε0 : 0 < ε') (hε1 : ε' < 1) (hC : 0 < C) (hr : 0 ≤ r) (hnum : 1 ≤ num) (hn16 : 16 ≤ n)
    (hErr : errorLogScale ε' ≤ ELS * Real.log (Real.log (n : ℝ)))
    (hnumb : Real.log ((num : ℕ) : ℝ) ≤ Cnum * Real.log (Real.log (n : ℝ)))
    (hc : theorem14LogBudgetConstant (max C 1) r * ELS + Cnum ≤ Ksum) :
    Real.log ((Nat.ceil (Real.rpow (C / ε') r) * num : ℕ) : ℝ) ≤
      Ksum * Real.log (Real.log (n : ℝ)) :=
  theorem14_log_ceilRpow_mul_scaled_le hε0 hε1 hC hr hnum
    (le_trans (zero_le_one : (0 : ℝ) ≤ 1) (section96_loglog_ge_one_nat hn16)) hErr hnumb hc

/-- `log(C·(D0+1)+2) ≤ head + (3·log 2 + KC + Cd)·LL`, given `log C ≤ KC·LL` and
`log D0 ≤ head + Cd·LL` (the second argument `C·(D0+1)+2` of the aligned field target). -/
theorem theorem14_log_scale_mul_succ_le {C D0 : ℕ} {KC Cd head LL : ℝ}
    (hC1 : 1 ≤ C) (hD1 : 1 ≤ D0) (hLL1 : 1 ≤ LL)
    (hlogC : Real.log ((C : ℕ) : ℝ) ≤ KC * LL)
    (hlogD : Real.log ((D0 : ℕ) : ℝ) ≤ head + Cd * LL) :
    Real.log ((C * (D0 + 1) + 2 : ℕ) : ℝ) ≤ head + (3 * Real.log 2 + KC + Cd) * LL := by
  have hM1 : 1 ≤ C * (D0 + 1) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hadd := section96_log_add_two_le_of_one_le hM1
  have hCR : (0 : ℝ) < ((C : ℕ) : ℝ) := by exact_mod_cast hC1
  have hD1R : (0 : ℝ) < ((D0 + 1 : ℕ) : ℝ) := by positivity
  have hmul : Real.log ((C * (D0 + 1) : ℕ) : ℝ)
      = Real.log ((C : ℕ) : ℝ) + Real.log ((D0 + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (ne_of_gt hCR) (ne_of_gt hD1R)]
  have hsucc := section96_log_add_one_le hD1
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hexp : head + (3 * Real.log 2 + KC + Cd) * LL
      = head + 3 * Real.log 2 * LL + KC * LL + Cd * LL := by ring
  rw [hexp]
  have h3 : 3 * Real.log 2 ≤ 3 * Real.log 2 * LL := le_mul_of_one_le_right (by linarith) hLL1
  linarith [hadd, hmul.le, hmul.ge, hsucc, hlogC, hlogD, h3]

/-- The log-envelope constant of `theorem14FieldBudgetScale`: the nested maximum of the 12
coefficients in `theorem14_log_fieldBudgetScale_loglog_le`, in the same nested-`max` shape as
`theorem14FieldBudgetEnvelopeConstant_abstract`. Arguments: `ELS0` the coefficient bounding
`errorLogScale` by `loglog n`, `Ca` the grid-atom coefficient, `Kd` the coefficient of `log Δ`,
`Cinner/Crp/Car/Cad` the inner/outer power constants, `Stgt/Sabs` the outer target/absorption
scales. -/
noncomputable def theorem14BudgetScaleEnvelopeConstant_abstract
    (ELS0 Ca Kd Cinner Crp Car Cad Stgt Sabs : ℝ) : ℝ :=
  max (Real.log 17)
  (max (theorem14LogBudgetConstant (max 1 1) ((787 : ℕ) : ℝ) * ELS0)
  (max (theorem14LogBudgetConstant (max 1 1) ((787 : ℕ) : ℝ)
      * (Real.log ((theorem14CodeAbsorptionConstant : ℕ) : ℝ) + ELS0) + (Ca + Kd))
  (max (theorem14LogBudgetConstant (max Cinner 1) ((1 : ℝ))⁻¹ * ELS0 + (Ca + Kd))
  (max (theorem14LogBudgetConstant (max 4 1) (((1 : ℝ) / (32 * 787)))⁻¹ * ELS0)
  (max (theorem14LogBudgetConstant (max 4 1) (((1 : ℝ) / (32 * 787)))⁻¹ * (Real.log Stgt + ELS0))
  (max (theorem14LogBudgetConstant (max Crp 1) ((((1 : ℝ) / 16) * ((1 : ℝ) / 787)))⁻¹ * ELS0 + Ca)
  (max (theorem14LogBudgetConstant (max Crp 1) ((((1 : ℝ) / 16) * ((1 : ℝ) / 787)))⁻¹
      * (Real.log Stgt + ELS0) + Ca)
  (max (theorem14LogBudgetConstant (max Car 1) ((((1 : ℝ) / 16) * ((1 : ℝ) / 25971)))⁻¹
      * (Real.log Sabs + ELS0) + Ca)
  (max (theorem14LogBudgetConstant (max Car 1) ((((1 : ℝ) / 16) * ((1 : ℝ) / 25971)))⁻¹
      * (Real.log Sabs + (Real.log Stgt + ELS0)) + Ca)
  (max (theorem14LogBudgetConstant (max Cad 1) ((((1 : ℝ) / 32) * ((1 : ℝ) / 25971)))⁻¹
      * (Real.log Sabs + ELS0) + 5 * Ca)
      (theorem14LogBudgetConstant (max Cad 1) ((((1 : ℝ) / 32) * ((1 : ℝ) / 25971)))⁻¹
      * (Real.log Sabs + (Real.log Stgt + ELS0)) + 5 * Ca)))))))))))

/-- The envelope constant is nonnegative (it is at least `log 17`). -/
theorem theorem14BudgetScaleEnvelopeConstant_abstract_nonneg
    (ELS0 Ca Kd Cinner Crp Car Cad Stgt Sabs : ℝ) :
    0 ≤ theorem14BudgetScaleEnvelopeConstant_abstract ELS0 Ca Kd Cinner Crp Car Cad Stgt Sabs :=
  le_trans (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 17)) (le_max_left _ _)

/-- `log(innerDec ^ p) ≤ p·Cid·loglog n`, from `log innerDec ≤ Cid·loglog n`. -/
theorem theorem14_log_innerDecPow_loglog_le {n innerDec p : ℕ} {Cid : ℝ}
    (hlogID : Real.log (innerDec : ℝ) ≤ Cid * Real.log (Real.log (n : ℝ))) :
    Real.log ((innerDec ^ p : ℕ) : ℝ) ≤
      (0 : ℝ) + ((p : ℝ) * Cid) * Real.log (Real.log (n : ℝ)) := by
  rw [Nat.cast_pow, Real.log_pow]
  have hp : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.zero_le p)
  simpa using log_inner_power_arith hlogID hp

/-- A bound on `log(16·d' + 1 + 2)` (a term of `theorem14FieldBudgetCoreT14`), using
`16·d'+3 ≤ 19·d'`. -/
theorem theorem14_log_sixteenDecAddThree_loglog_le {n d' : ℕ} {head Cd : ℝ}
    (hn16 : 16 ≤ n) (hd'1 : 1 ≤ d')
    (hlogD : Real.log (d' : ℝ) ≤ head + Cd * Real.log (Real.log (n : ℝ))) :
    Real.log ((16 * d' + 1 + 2 : ℕ) : ℝ) ≤
      head + (Real.log 19 + Cd) * Real.log (Real.log (n : ℝ)) := by
  have hll1 : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := section96_loglog_ge_one_nat hn16
  have hd'R : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast hd'1
  have hle : (16 * d' + 1 + 2 : ℕ) ≤ 19 * d' := by omega
  have hstep : Real.log ((16 * d' + 1 + 2 : ℕ) : ℝ) ≤ Real.log ((19 * d' : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hle)
  rw [Nat.cast_mul] at hstep
  rw [Real.log_mul (by norm_num) (ne_of_gt hd'R)] at hstep
  have hlog19 : (0 : ℝ) ≤ Real.log ((19 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
  have h19eq : Real.log ((19 : ℕ) : ℝ) = Real.log 19 := by norm_num
  rw [h19eq] at hstep hlog19
  exact log_shifted_decoding_arith hstep hlogD hll1 hlog19

/-- A bound on `log(d' · k)`, using `log k ≤ log 2 + loglog n` (from `k ≤ 2·log n`). -/
theorem theorem14_log_decodingMulPrime_loglog_le {n k d' : ℕ} {head Cd : ℝ}
    (hn16 : 16 ≤ n) (hd'1 : 1 ≤ d') (hk1 : 1 ≤ k)
    (hk_logn : (k : ℝ) ≤ 2 * Real.log (n : ℝ))
    (hlogD : Real.log (d' : ℝ) ≤ head + Cd * Real.log (Real.log (n : ℝ))) :
    Real.log ((d' * k : ℕ) : ℝ) ≤
      head + (Cd + (Real.log 2 + 1)) * Real.log (Real.log (n : ℝ)) := by
  have hll1 : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := section96_loglog_ge_one_nat hn16
  have hd'R : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast hd'1
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hLpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogk : Real.log (k : ℝ) ≤ Real.log 2 + Real.log (Real.log (n : ℝ)) := by
    calc Real.log (k : ℝ) ≤ Real.log (2 * Real.log (n : ℝ)) := Real.log_le_log hkR hk_logn
      _ = Real.log 2 + Real.log (Real.log (n : ℝ)) := Real.log_mul (by norm_num) (ne_of_gt hLpos)
  rw [Nat.cast_mul, Real.log_mul (ne_of_gt hd'R) (ne_of_gt hkR)]
  exact log_prime_factor_arith hlogD hlogk hll1 hlog2pos

/-- A bound on `log(d' · k · Δ)`: the `d'·k` bound plus `log Δ ≤ Kd·loglog n`. -/
theorem theorem14_log_decodingMulPrimeDelta_loglog_le {n k Δ d' : ℕ} {head Cd Kd : ℝ}
    (hn16 : 16 ≤ n) (hd'1 : 1 ≤ d') (hk1 : 1 ≤ k) (hΔ1 : 1 ≤ Δ)
    (hk_logn : (k : ℝ) ≤ 2 * Real.log (n : ℝ))
    (hlogD : Real.log (d' : ℝ) ≤ head + Cd * Real.log (Real.log (n : ℝ)))
    (hlogDelta : Real.log (Δ : ℝ) ≤ Kd * Real.log (Real.log (n : ℝ))) :
    Real.log ((d' * k * Δ : ℕ) : ℝ) ≤
      head + (Cd + (Real.log 2 + 1) + Kd) * Real.log (Real.log (n : ℝ)) := by
  have hll1 : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := section96_loglog_ge_one_nat hn16
  have hd'R : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast hd'1
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hΔR : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ1
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hLpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogk : Real.log (k : ℝ) ≤ Real.log 2 + Real.log (Real.log (n : ℝ)) := by
    calc Real.log (k : ℝ) ≤ Real.log (2 * Real.log (n : ℝ)) := Real.log_le_log hkR hk_logn
      _ = Real.log 2 + Real.log (Real.log (n : ℝ)) := Real.log_mul (by norm_num) (ne_of_gt hLpos)
  have hlogk' : Real.log (k : ℝ) ≤ (Real.log 2 + 1) * Real.log (Real.log (n : ℝ)) := by
    exact log_prime_factor_to_loglog_arith hlogk hll1 hlog2pos
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (ne_of_gt hΔR),
    Real.log_mul (by positivity) (ne_of_gt hkR)]
  linarith [log_prime_delta_arith hlogD hlogk' hlogDelta]

/-- A bound on `log(gridDim ^ 5 · d')` (outer-absorption decoding term), from
`log gridDim ≤ Cg·loglog n` and `log d' ≤ head + Cd·loglog n`. -/
theorem theorem14_log_gridPowMulDecoding_loglog_le {n gridDim d' : ℕ} {head Cd Cg : ℝ}
    (hd'1 : 1 ≤ d') (hgd1 : 1 ≤ gridDim)
    (hLogGrid : Real.log (gridDim : ℝ) ≤ Cg * Real.log (Real.log (n : ℝ)))
    (hlogD : Real.log (d' : ℝ) ≤ head + Cd * Real.log (Real.log (n : ℝ))) :
    Real.log ((gridDim ^ (5 : ℕ) * d' : ℕ) : ℝ) ≤
      head + (5 * Cg + Cd) * Real.log (Real.log (n : ℝ)) := by
  have hd'R : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast hd'1
  have hgdR : (0 : ℝ) < (gridDim : ℝ) := by exact_mod_cast hgd1
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (ne_of_gt hd'R), Real.log_pow]
  push_cast
  exact log_grid_pow_mul_arith hLogGrid hlogD

/-- A bound on `log(d' · (k + T Δ))` (outer Reed–Muller right-reader field budget). Uses
`T Δ ≤ Cup·Δ` (`theorem14ProfileT_le_upper_mul`) and `k + T Δ ≤ 2·max (2 log n) (Cup·Δ)`, giving
`log(k + T Δ) ≤ 2·log 2 + loglog n + max 0 (log Cup) + Kd·loglog n`. -/
theorem theorem14_log_decodingMulPrimeAddT_loglog_le
    (family : BipartiteExpanderFamily) {n k Δ d' : ℕ} {head Cd Kd Cup : ℝ}
    (hn16 : 16 ≤ n) (hd'1 : 1 ≤ d') (hk1 : 1 ≤ k) (hΔ1 : 1 ≤ Δ) (hCup0 : 0 < Cup)
    (hk_logn : (k : ℝ) ≤ 2 * Real.log (n : ℝ))
    (hTΔ : ((family.toRightDegreeReductionProfile.T Δ : ℕ) : ℝ) ≤ Cup * (Δ : ℝ))
    (hlogD : Real.log (d' : ℝ) ≤ head + Cd * Real.log (Real.log (n : ℝ)))
    (hlogDelta : Real.log (Δ : ℝ) ≤ Kd * Real.log (Real.log (n : ℝ))) :
    Real.log ((d' * (k + family.toRightDegreeReductionProfile.T Δ) : ℕ) : ℝ) ≤
      head + (Cd + (Real.log 2 + (Real.log 2 + 1) + max 0 (Real.log Cup) + Kd))
        * Real.log (Real.log (n : ℝ)) := by
  have hll1 : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := section96_loglog_ge_one_nat hn16
  have hLLnn : (0 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by linarith [hll1]
  have hd'R : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast hd'1
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hΔR : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ1
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hLpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogn1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have h16 : Real.log (16 : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn16)
    have : (1 : ℝ) ≤ Real.log (16 : ℝ) := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
      push_cast
      exact one_le_four_mul_log_two
    linarith
  set j : ℝ := ((family.toRightDegreeReductionProfile.T Δ : ℕ) : ℝ) with hj
  have hj0 : 0 ≤ j := by rw [hj]; exact_mod_cast (Nat.zero_le _)
  have hsum : ((k + family.toRightDegreeReductionProfile.T Δ : ℕ) : ℝ) ≤
      2 * Real.log (n : ℝ) + Cup * (Δ : ℝ) := by
    push_cast
    rw [← hj]
    exact add_le_add_of_le_le hk_logn hTΔ
  have hsumpos : (0 : ℝ) < ((k + family.toRightDegreeReductionProfile.T Δ : ℕ) : ℝ) := by
    push_cast
    rw [← hj]
    exact add_pos_of_pos_nonneg hkR hj0
  have hmax : 2 * Real.log (n : ℝ) + Cup * (Δ : ℝ) ≤
      2 * max (2 * Real.log (n : ℝ)) (Cup * (Δ : ℝ)) := by
    rcases le_total (2 * Real.log (n : ℝ)) (Cup * (Δ : ℝ)) with h | h
    · exact add_le_two_mul_max_of_le_right h
    · exact add_le_two_mul_max_of_le_left h
  have hCupΔpos : 0 < Cup * (Δ : ℝ) := mul_pos hCup0 hΔR
  have hmaxpos : 0 < max (2 * Real.log (n : ℝ)) (Cup * (Δ : ℝ)) :=
    lt_of_lt_of_le hCupΔpos (le_max_right _ _)
  have hlogsum : Real.log ((k + family.toRightDegreeReductionProfile.T Δ : ℕ) : ℝ) ≤
      Real.log 2 + Real.log (max (2 * Real.log (n : ℝ)) (Cup * (Δ : ℝ))) := by
    calc Real.log ((k + family.toRightDegreeReductionProfile.T Δ : ℕ) : ℝ)
        ≤ Real.log (2 * max (2 * Real.log (n : ℝ)) (Cup * (Δ : ℝ))) :=
          Real.log_le_log hsumpos (le_trans hsum hmax)
      _ = Real.log 2 + Real.log (max (2 * Real.log (n : ℝ)) (Cup * (Δ : ℝ))) :=
          Real.log_mul (by norm_num) (ne_of_gt hmaxpos)
  have hlogmax : Real.log (max (2 * Real.log (n : ℝ)) (Cup * (Δ : ℝ))) ≤
      (Real.log 2 + Real.log (Real.log (n : ℝ)))
        + (max 0 (Real.log Cup) + Kd * Real.log (Real.log (n : ℝ))) := by
    rcases le_total (2 * Real.log (n : ℝ)) (Cup * (Δ : ℝ)) with h | h
    · rw [max_eq_right h, Real.log_mul (ne_of_gt hCup0) (ne_of_gt hΔR)]
      have h2 : Real.log Cup ≤ max 0 (Real.log Cup) := le_max_right _ _
      have h3 : (0 : ℝ) ≤ Real.log 2 + Real.log (Real.log (n : ℝ)) := by
        have := Real.log_nonneg hlogn1
        exact log_two_add_loglog_nonneg hlog2pos hLLnn
      exact logmax_cup_delta_branch_arith hlogDelta h2 h3
    · rw [max_eq_left h, Real.log_mul (by norm_num) (ne_of_gt hLpos)]
      have h4 : (0 : ℝ) ≤ max 0 (Real.log Cup) := le_max_left _ _
      have hlogΔnn : (0 : ℝ) ≤ Real.log (Δ : ℝ) := Real.log_nonneg (by exact_mod_cast hΔ1)
      have h5 : (0 : ℝ) ≤ Kd * Real.log (Real.log (n : ℝ)) := by
        linarith [hlogDelta, hlogΔnn]
      exact logmax_logn_branch_arith h4 h5
  rw [Nat.cast_mul, Real.log_mul (ne_of_gt hd'R) (ne_of_gt hsumpos)]
  have hlog2le : Real.log 2 ≤ Real.log 2 * Real.log (Real.log (n : ℝ)) :=
    le_mul_of_one_le_right (le_of_lt hlog2pos) hll1
  have hmaxCuple : max 0 (Real.log Cup) ≤ max 0 (Real.log Cup) * Real.log (Real.log (n : ℝ)) :=
    le_mul_of_one_le_right (le_max_left _ _) hll1
  exact log_decoding_addT_arith hlogD hlogsum hlogmax hlog2le hmaxCuple

/-- An upper constant `C` with `T Δ ≤ C·Δ` for all `Δ ≥ 1`, chosen from the profile's
linear-growth hypothesis `T_theta_linear`. -/
noncomputable def theorem14ProfileTUpper (profile : RightDegreeReductionProfile) : ℝ :=
  Classical.choose (Classical.choose_spec profile.T_theta_linear)

theorem theorem14ProfileTUpper_pos (profile : RightDegreeReductionProfile) :
    0 < theorem14ProfileTUpper profile := by
  let cT : ℝ := Classical.choose profile.T_theta_linear
  let hCexists :
      ∃ C : ℝ, 0 < cT ∧ 0 < C ∧
        ∀ Δ : ℕ, 1 ≤ Δ →
          cT * (Δ : ℝ) ≤ (profile.T Δ : ℝ) ∧
            (profile.T Δ : ℝ) ≤ C * (Δ : ℝ) :=
    Classical.choose_spec profile.T_theta_linear
  have hspec : 0 < cT ∧ 0 < theorem14ProfileTUpper profile ∧
      ∀ Δ : ℕ, 1 ≤ Δ →
        cT * (Δ : ℝ) ≤ (profile.T Δ : ℝ) ∧
          (profile.T Δ : ℝ) ≤ theorem14ProfileTUpper profile * (Δ : ℝ) := by
    unfold theorem14ProfileTUpper
    exact Classical.choose_spec hCexists
  exact hspec.2.1

theorem theorem14ProfileT_le_upper_mul
    (profile : RightDegreeReductionProfile) {Delta : ℕ} (hDelta : 1 ≤ Delta) :
    ((profile.T Delta : ℕ) : ℝ) ≤ theorem14ProfileTUpper profile * (Delta : ℝ) := by
  let cT : ℝ := Classical.choose profile.T_theta_linear
  let hCexists :
      ∃ C : ℝ, 0 < cT ∧ 0 < C ∧
        ∀ Δ : ℕ, 1 ≤ Δ →
          cT * (Δ : ℝ) ≤ (profile.T Δ : ℝ) ∧
            (profile.T Δ : ℝ) ≤ C * (Δ : ℝ) :=
    Classical.choose_spec profile.T_theta_linear
  have hspec : 0 < cT ∧ 0 < theorem14ProfileTUpper profile ∧
      ∀ Δ : ℕ, 1 ≤ Δ →
        cT * (Δ : ℝ) ≤ (profile.T Δ : ℝ) ∧
          (profile.T Δ : ℝ) ≤ theorem14ProfileTUpper profile * (Δ : ℝ) := by
    unfold theorem14ProfileTUpper
    exact Classical.choose_spec hCexists
  exact (hspec.2.2 Delta hDelta).2

/-- The exponent `R` with `T(Δ)^3 ≤ errorPolyScale ε ^ R` when `log Δ ≤ A·errorLogScale ε`
(`theorem14_T_cube_le_errorPolyScale_of_logDelta`). -/
noncomputable def theorem14RightDegreeFromDeltaLogConstant
    (profile : RightDegreeReductionProfile) (A : ℝ) : ℝ :=
  1
    + max 0 ((3 * Real.log (theorem14ProfileTUpper profile)) / Real.log 2)
    + 3 * max 0 A

theorem theorem14RightDegreeFromDeltaLogConstant_pos
    (profile : RightDegreeReductionProfile) (A : ℝ) :
    0 < theorem14RightDegreeFromDeltaLogConstant profile A := by
  unfold theorem14RightDegreeFromDeltaLogConstant
  have hK : 0 ≤ max 0 ((3 * Real.log (theorem14ProfileTUpper profile)) / Real.log 2) :=
    le_max_left _ _
  have hA : 0 ≤ max 0 A := le_max_left _ _
  exact one_add_three_nonneg_pos hK hA

theorem theorem14_errorPolyScale_gt_two {ε : ℝ} (hε0 : 0 < ε) :
    2 < errorPolyScale ε := by
  unfold errorPolyScale PCP.inverseErrorScale
  have hrec : 0 < (1 : ℝ) / ε := by positivity
  linarith

theorem theorem14_errorLogScale_le_errorPolyScale {ε : ℝ} (hε0 : 0 < ε) :
    errorLogScale ε ≤ errorPolyScale ε := by
  unfold errorLogScale errorPolyScale PCP.inverseErrorScale
  have hBpos : 0 < (1 : ℝ) / ε + 2 := by positivity
  have hlog := Real.log_le_sub_one_of_pos hBpos
  linarith

theorem theorem14_errorPolyScale_le_three_inverseErrorScale
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    errorPolyScale ε ≤ 3 * PCP.inverseErrorScale ε := by
  unfold errorPolyScale PCP.inverseErrorScale
  have hrec_ge_one : 1 ≤ (1 : ℝ) / ε := by
    rw [le_div_iff₀ hε0]
    linarith
  exact inv_add_two_le_three_mul_of_one_le (le_refl ((1 : ℝ) / ε)) hrec_ge_one

theorem theorem14_errorPolyScale_rpow_le_three_inverseErrorScale_rpow
    {ε p : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hp : 0 ≤ p) :
    Real.rpow (errorPolyScale ε) p ≤
      Real.rpow (3 : ℝ) p * Real.rpow (PCP.inverseErrorScale ε) p := by
  have hBpos : 0 < errorPolyScale ε := by
    exact lt_trans zero_lt_two (theorem14_errorPolyScale_gt_two hε0)
  have hXpos : 0 < PCP.inverseErrorScale ε := by
    unfold PCP.inverseErrorScale
    positivity
  have hB_le : errorPolyScale ε ≤ 3 * PCP.inverseErrorScale ε :=
    theorem14_errorPolyScale_le_three_inverseErrorScale hε0 hε1
  calc
    Real.rpow (errorPolyScale ε) p
        ≤ Real.rpow (3 * PCP.inverseErrorScale ε) p :=
          Real.rpow_le_rpow (le_of_lt hBpos) hB_le hp
    _ = Real.rpow (3 : ℝ) p * Real.rpow (PCP.inverseErrorScale ε) p :=
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (le_of_lt hXpos)

theorem theorem14_T_eight_le_errorPolyScale_of_T_cube
    (profile : RightDegreeReductionProfile) {ε R : ℝ} {Delta : ℕ}
    (hε0 : 0 < ε)
    (hTcube :
      (((profile.T Delta ^ (3 : ℕ) : ℕ) : ℝ) ≤ Real.rpow (errorPolyScale ε) R)) :
    (((profile.T Delta ^ (8 : ℕ) : ℕ) : ℝ) ≤
      Real.rpow (errorPolyScale ε) (3 * R)) := by
  let T : ℝ := profile.T Delta
  let B : ℝ := errorPolyScale ε
  have hBpos : 0 < B := by
    dsimp [B]
    exact lt_trans zero_lt_two (theorem14_errorPolyScale_gt_two hε0)
  have hTone : 1 ≤ T := by
    dsimp [T]
    exact_mod_cast profile.T_pos Delta
  have hTnonneg : 0 ≤ T := le_trans (by norm_num) hTone
  have hT8le9 : T ^ (8 : ℕ) ≤ T ^ (9 : ℕ) := by
    calc
      T ^ (8 : ℕ) = T ^ (8 : ℕ) * 1 := by ring
      _ ≤ T ^ (8 : ℕ) * T :=
          mul_le_mul_of_nonneg_left hTone (pow_nonneg hTnonneg _)
      _ = T ^ (9 : ℕ) := by ring
  have hTcubeReal : T ^ (3 : ℕ) ≤ Real.rpow B R := by
    dsimp [T, B]
    simpa [Nat.cast_pow] using hTcube
  have hcube_pow :
      (T ^ (3 : ℕ)) ^ (3 : ℕ) ≤ (Real.rpow B R) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (pow_nonneg hTnonneg _) hTcubeReal 3
  have hBpow :
      (Real.rpow B R) ^ (3 : ℕ) = Real.rpow B (3 * R) := by
    calc
      (Real.rpow B R) ^ (3 : ℕ) = Real.rpow (Real.rpow B R) (3 : ℝ) :=
        (Real.rpow_natCast (Real.rpow B R) 3).symm
      _ = Real.rpow B (R * 3) :=
        (Real.rpow_mul (le_of_lt hBpos) R (3 : ℝ)).symm
      _ = Real.rpow B (3 * R) := by ring_nf
  calc
    (((profile.T Delta ^ (8 : ℕ) : ℕ) : ℝ) : ℝ)
        = T ^ (8 : ℕ) := by
          dsimp [T]
          norm_num [Nat.cast_pow]
    _ ≤ T ^ (9 : ℕ) := hT8le9
    _ = (T ^ (3 : ℕ)) ^ (3 : ℕ) := by ring
    _ ≤ (Real.rpow B R) ^ (3 : ℕ) := hcube_pow
    _ = Real.rpow B (3 * R) := hBpow

/-- The `ε`-independent threshold in the §9.6 choice of `Δ` (`section96DeltaChoice`): the maximum
of the floor `⌈1/c⌉+1` ensuring `T(Δ) > 1` and the absorption floor `⌈(1/c)·(2B)^{1/(1-α)}⌉+1`,
with `B = section96AbsorbBase`. Both depend only on the profile, so they do not affect the bound
`Δ ≤ poly(1/ε)`. -/
noncomputable def theorem14Section96DeltaThreshold
    (profile : RightDegreeReductionProfile) : ℕ :=
  max (Nat.ceil ((1 : ℝ) / profile.T_theta_linear.choose) + 1)
    (Nat.ceil ((1 : ℝ) / profile.T_theta_linear.choose *
      Real.rpow (2 * section96AbsorbBase) (1 / (1 - profile.alpha))) + 1)

/-- The coefficient `P` with `logNatSize (section96DeltaChoice profile DeltaMin) ≤
P·errorLogScale ε` when `logNatSize DeltaMin ≤ A·errorLogScale ε`. -/
noncomputable def theorem14Section96DeltaChoiceLogConstant
    (profile : RightDegreeReductionProfile) (A : ℝ) : ℝ :=
  1
    + max 0 (Real.log (theorem14Section96DeltaThreshold profile : ℝ) / Real.log 2)
    + max 0 A

theorem theorem14Section96DeltaChoiceLogConstant_pos
    (profile : RightDegreeReductionProfile) (A : ℝ) :
    0 < theorem14Section96DeltaChoiceLogConstant profile A := by
  unfold theorem14Section96DeltaChoiceLogConstant
  have hK :
      0 ≤ max 0
        (Real.log (theorem14Section96DeltaThreshold profile : ℝ) / Real.log 2) :=
    le_max_left _ _
  have hA : 0 ≤ max 0 A := le_max_left _ _
  exact one_add_two_nonneg_pos hK hA

theorem theorem14_section96DeltaChoice_log_le
    (profile : RightDegreeReductionProfile) {ε A : ℝ} {DeltaMin : ℕ}
    (hε0 : 0 < ε)
    (hDeltaMin :
      PCP.logNatSize DeltaMin ≤ A * errorLogScale ε) :
    PCP.logNatSize (section96DeltaChoice profile DeltaMin) ≤
      theorem14Section96DeltaChoiceLogConstant profile A * errorLogScale ε := by
  let threshold : ℕ := theorem14Section96DeltaThreshold profile
  let M : ℕ := Nat.max DeltaMin 2
  have hthreshold_one : 1 ≤ threshold := by
    dsimp [threshold, theorem14Section96DeltaThreshold]
    exact le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_left _ _)
  have hthreshold_pos_real : 0 < (threshold : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hthreshold_one
  have hMpos_real : 0 < (M : ℝ) := by
    dsimp [M]
    positivity
  have hproduct_ge_two : 2 ≤ threshold * M := by
    have hMtwo : 2 ≤ M := by dsimp [M]; exact le_max_right _ _
    calc
      2 ≤ M := hMtwo
      _ ≤ threshold * M :=
        Nat.le_mul_of_pos_left M (lt_of_lt_of_le Nat.zero_lt_one hthreshold_one)
  have hchoice_le_product :
      section96DeltaChoice profile DeltaMin ≤ threshold * M := by
    have hM_ge_one : 1 ≤ M := by dsimp [M]; exact le_trans (by norm_num) (le_max_right _ _)
    have hthr_le : threshold ≤ threshold * M := Nat.le_mul_of_pos_right _ (by omega)
    -- `section96DeltaChoice = max (max DeltaMin A1) τ1`; `threshold = max A1 τ1`.
    set A1 : ℕ := Nat.ceil ((1 : ℝ) / profile.T_theta_linear.choose) + 1 with hA1
    set τ1 : ℕ := Nat.ceil ((1 : ℝ) / profile.T_theta_linear.choose *
      Real.rpow (2 * section96AbsorbBase) (1 / (1 - profile.alpha))) + 1 with hτ1
    have hthr_eq : threshold = max A1 τ1 := rfl
    have hchoice_eq : section96DeltaChoice profile DeltaMin = max (max DeltaMin A1) τ1 := rfl
    rw [hchoice_eq]
    refine max_le (max_le ?_ ?_) ?_
    · -- DeltaMin ≤ threshold * M (since M ≥ DeltaMin, threshold ≥ 1)
      calc DeltaMin ≤ M := by dsimp [M]; exact le_max_left _ _
        _ ≤ threshold * M := Nat.le_mul_of_pos_left M (by omega)
    · -- A1 ≤ threshold ≤ threshold * M
      exact le_trans (le_trans (le_max_left _ _) (le_of_eq hthr_eq.symm)) hthr_le
    · -- τ1 ≤ threshold ≤ threshold * M
      exact le_trans (le_trans (le_max_right _ _) (le_of_eq hthr_eq.symm)) hthr_le
  have hlog_choice :
      PCP.logNatSize (section96DeltaChoice profile DeltaMin) ≤
        Real.log ((threshold * M : ℕ) : ℝ) := by
    unfold PCP.logNatSize
    apply Real.log_le_log
    · have h2 : (2 : ℕ) ≤ Nat.max (section96DeltaChoice profile DeltaMin) 2 :=
        le_max_right _ _
      have h2r : (2 : ℝ) ≤ ((Nat.max (section96DeltaChoice profile DeltaMin) 2 : ℕ) : ℝ) :=
        by exact_mod_cast h2
      linarith
    · rw [Nat.cast_max]
      exact max_le (by exact_mod_cast hchoice_le_product) (by exact_mod_cast hproduct_ge_two)
  have hlog_product :
      Real.log ((threshold * M : ℕ) : ℝ) =
        Real.log (threshold : ℝ) + Real.log (M : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (ne_of_gt hthreshold_pos_real) (ne_of_gt hMpos_real)]
  have hlogM :
      Real.log (M : ℝ) ≤ A * errorLogScale ε := by
    dsimp [M] at hDeltaMin ⊢
    simpa [PCP.logNatSize] using hDeltaMin
  have hscale_pos : 0 < errorLogScale ε := errorLogScale_pos hε0
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le_scale : Real.log 2 ≤ errorLogScale ε := log_two_le_errorLogScale hε0
  let K : ℝ := max 0 (Real.log (threshold : ℝ) / Real.log 2)
  let Apos : ℝ := max 0 A
  have hK_nonneg : 0 ≤ K := by
    dsimp [K]
    exact le_max_left _ _
  have hK_div : Real.log (threshold : ℝ) / Real.log 2 ≤ K := by
    dsimp [K]
    exact le_max_right _ _
  have hthreshold_log_le_Klog2 : Real.log (threshold : ℝ) ≤ K * Real.log 2 := by
    have hmul := mul_le_mul_of_nonneg_right hK_div (le_of_lt hlog2_pos)
    have hrewrite :
        (Real.log (threshold : ℝ) / Real.log 2) * Real.log 2 =
          Real.log (threshold : ℝ) := by
      field_simp [ne_of_gt hlog2_pos]
    calc
      Real.log (threshold : ℝ) =
          (Real.log (threshold : ℝ) / Real.log 2) * Real.log 2 := hrewrite.symm
      _ ≤ K * Real.log 2 := hmul
  have hthreshold_log_le_Kscale :
      Real.log (threshold : ℝ) ≤ K * errorLogScale ε :=
    hthreshold_log_le_Klog2.trans
      (mul_le_mul_of_nonneg_left hlog2_le_scale hK_nonneg)
  have hA_le_Apos : A ≤ Apos := by
    dsimp [Apos]
    exact le_max_right _ _
  have hlogM_Apos : Real.log (M : ℝ) ≤ Apos * errorLogScale ε :=
    hlogM.trans (mul_le_mul_of_nonneg_right hA_le_Apos (le_of_lt hscale_pos))
  calc
    PCP.logNatSize (section96DeltaChoice profile DeltaMin)
        ≤ Real.log ((threshold * M : ℕ) : ℝ) := hlog_choice
    _ = Real.log (threshold : ℝ) + Real.log (M : ℝ) := hlog_product
    _ ≤ K * errorLogScale ε + Apos * errorLogScale ε :=
        add_le_add hthreshold_log_le_Kscale hlogM_Apos
    _ = (K + Apos) * errorLogScale ε := by ring
    _ ≤ theorem14Section96DeltaChoiceLogConstant profile A * errorLogScale ε := by
        unfold theorem14Section96DeltaChoiceLogConstant
        dsimp [K, Apos, threshold]
        exact delta_choice_log_coef_absorb hscale_pos


/-- Tight error-log bound: `log(1/ε + 2) ≤ α·loglog n + (log 3 − α·log(log 2))`.
The constant `log 3 − α·log(log 2)` is additive (not multiplied by `loglog n`); this is what
`section96_errorLog_le_loglog` loses when it folds the constant into `(·)·loglog n`. -/
theorem section96_errorLog_le_loglog_tight {α ε : ℝ} {n : ℕ}
    (hα0 : 0 < α) (hn : 16 ≤ n) (hε : 0 < ε)
    (hεS : 1 / ε ≤ section96TupleScale α n) :
    Real.log (1 / ε + 2) ≤
      α * Real.log (Real.log (n : ℝ)) + (Real.log 3 - α * Real.log (Real.log 2)) := by
  have hn2 : 2 ≤ n := by omega
  have hmax : Nat.max n 2 = n := Nat.max_eq_left hn2
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hLpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hℓ : Real.logb 2 (n : ℝ) = Real.log (n : ℝ) / Real.log 2 := rfl
  have hℓpos : 0 < Real.logb 2 (n : ℝ) := by rw [hℓ]; positivity
  have hℓ1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn2)
  have hSdef : section96TupleScale α n = Real.rpow (Real.logb 2 (n : ℝ)) α := by
    rw [section96TupleScale]
    have hℓdef : PCP.logInputSize n = Real.logb 2 (n : ℝ) := by
      show Real.log ((Nat.max n 2 : ℕ) : ℝ) / Real.log 2 = Real.logb 2 (n : ℝ)
      rw [hmax]; rfl
    rw [hℓdef]
  have hSge1 : (1 : ℝ) ≤ section96TupleScale α n := by
    rw [hSdef]; exact Real.one_le_rpow hℓ1 (le_of_lt hα0)
  have hlogrpow : Real.log (Real.rpow (Real.logb 2 (n : ℝ)) α)
      = α * Real.log (Real.logb 2 (n : ℝ)) := Real.log_rpow hℓpos α
  have hlogS : Real.log (section96TupleScale α n)
      = α * (Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2)) := by
    rw [hSdef, hlogrpow, hℓ,
      Real.log_div (ne_of_gt hLpos) (ne_of_gt hlog2pos)]
  have hinvε : 0 < 1 / ε := by positivity
  have hstep : 1 / ε + 2 ≤ 3 * section96TupleScale α n :=
    inv_add_two_le_three_mul_of_one_le hεS hSge1
  have hlogchain :
      Real.log (1 / ε + 2)
        ≤ Real.log 3 + α * (Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2)) := by
    have h := Real.log_le_log (by positivity) hstep
    rwa [Real.log_mul (by norm_num) (by positivity), hlogS] at h
  -- The RHS is exactly `α·loglog + (log3 - α·loglog2)`.
  have : Real.log 3 + α * (Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2))
      = α * Real.log (Real.log (n : ℝ)) + (Real.log 3 - α * Real.log (Real.log 2)) := by ring
  linarith [hlogchain, this.le, this.ge]

/-- Tight `α`-separated bound on `log Δ`.  For the §9.6 grid Δ-choice `Δ = section96DeltaChoice
profile DeltaMin`, given the `DeltaMin` log budget `logNatSize DeltaMin ≤ A·errorLogScale ε`, we get
`log Δ ≤ P·α·loglog n + Cδ` where `P = Cδlc = theorem14Section96DeltaChoiceLogConstant profile A`
(the §9.6 choice log constant) and `Cδ = Cδlc·(log 3 − α·log(log 2))` is an additive constant
(not multiplied by `loglog n`).  The looser form `log Δ ≤ Cδlc·ELSLC·loglog n` would hide the
proportionality to `α` that the `b1`/`b5` size conditions need. -/
theorem theorem14_log_Delta_le
    (profile : RightDegreeReductionProfile) {α ε : ℝ} {n : ℕ} {A : ℝ} {DeltaMin : ℕ}
    (hα0 : 0 < α) (hn : 16 ≤ n) (hε : 0 < ε)
    (hεS : 1 / ε ≤ section96TupleScale α n)
    (hDeltaMinLog : PCP.logNatSize DeltaMin ≤ A * errorLogScale ε) :
    Real.log ((section96DeltaChoice profile DeltaMin : ℕ) : ℝ) ≤
      theorem14Section96DeltaChoiceLogConstant profile A
          * α * Real.log (Real.log (n : ℝ))
        + theorem14Section96DeltaChoiceLogConstant profile A
            * (Real.log 3 - α * Real.log (Real.log 2)) := by
  set Cδlc : ℝ := theorem14Section96DeltaChoiceLogConstant profile A with hCδlc
  have hCδlc_pos : 0 < Cδlc :=
    theorem14Section96DeltaChoiceLogConstant_pos profile A
  -- `1 ≤ section96DeltaChoice` so `log ≤ logNatSize`.
  have hΔ1 : 1 ≤ section96DeltaChoice profile DeltaMin := by
    dsimp [section96DeltaChoice]
    -- `section96DeltaChoice = max (max DeltaMin _) _`; the τ-floor `+1` ≥ 1.
    exact le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_right _ _)
  have hlogle :
      Real.log ((section96DeltaChoice profile DeltaMin : ℕ) : ℝ) ≤
        PCP.logNatSize (section96DeltaChoice profile DeltaMin) :=
    logNatSize_nat_log_le hΔ1
  -- `logNatSize(choice) ≤ Cδlc · errorLogScale ε`.
  have hchoice :
      PCP.logNatSize (section96DeltaChoice profile DeltaMin) ≤
        Cδlc * errorLogScale ε := by
    rw [hCδlc]
    exact theorem14_section96DeltaChoice_log_le profile hε hDeltaMinLog
  -- tight errorLog bound.
  have hErr :
      errorLogScale ε ≤
        α * Real.log (Real.log (n : ℝ)) + (Real.log 3 - α * Real.log (Real.log 2)) := by
    unfold errorLogScale PCP.inverseErrorScale
    exact section96_errorLog_le_loglog_tight hα0 hn hε hεS
  -- combine: log Δ ≤ Cδlc·errorLogScale ≤ Cδlc·(α·loglog + const).
  have hmul :
      Cδlc * errorLogScale ε ≤
        Cδlc * (α * Real.log (Real.log (n : ℝ)) + (Real.log 3 - α * Real.log (Real.log 2))) :=
    mul_le_mul_of_nonneg_left hErr (le_of_lt hCδlc_pos)
  calc
    Real.log ((section96DeltaChoice profile DeltaMin : ℕ) : ℝ)
        ≤ PCP.logNatSize (section96DeltaChoice profile DeltaMin) := hlogle
    _ ≤ Cδlc * errorLogScale ε := hchoice
    _ ≤ Cδlc * (α * Real.log (Real.log (n : ℝ))
          + (Real.log 3 - α * Real.log (Real.log 2))) := hmul
    _ = Cδlc * α * Real.log (Real.log (n : ℝ))
          + Cδlc * (Real.log 3 - α * Real.log (Real.log 2)) := by ring

/-- Polynomial bound on the §18 inner arity, used for size fact 1 of
`PCP.MRTwoQuery.Theorem14.Envelopes`. From `log Δ ≤ P·α·loglog n + Cδ`
(`theorem14_log_Delta_le`), `T ≤ Cup·Δ` and `k ≤ (log n)^α`, the inner arity factor `T(Δ)^4·k` is at
most `(Cup^4·e^{4Cδ})·(log n)^{(4P+1)·α}`. The exponent `(4P+1)·α = Q·α` is that of
`theorem14InnerArityExponent`, so the size factor `n^{b1}` is controlled when `(Q+1)·α < 1`. The
constant `Cδ` enters only through the factor `e^{4Cδ}`, not the exponent; this is why the bound on
`log Δ` is stated with an additive `Cδ` rather than in the form `Kd·loglog n`. -/
theorem theorem14_innerArity_le_poly
    {α P Cδ Cup : ℝ} {n T k Δ : ℕ}
    (hn : 16 ≤ n) (hCup : 0 < Cup)
    (hΔ1 : 1 ≤ Δ)
    (hlogΔ : Real.log (Δ : ℝ) ≤ P * α * Real.log (Real.log (n : ℝ)) + Cδ)
    (hT : (T : ℝ) ≤ Cup * (Δ : ℝ))
    (hk : (k : ℝ) ≤ (Real.log (n : ℝ)) ^ α) :
    ((T ^ 4 * k : ℕ) : ℝ) ≤
      (Cup ^ 4 * Real.exp (4 * Cδ)) * (Real.log (n : ℝ)) ^ ((4 * P + 1) * α) := by
  set L : ℝ := Real.log (n : ℝ) with hLdef
  have hL0 : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLL : Real.exp (P * α * Real.log L) = L ^ (P * α) := by
    rw [Real.rpow_def_of_pos hL0]; ring_nf
  -- Δ ≤ e^{Cδ}·L^{Pα}
  have hΔr0 : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hΔbound : (Δ : ℝ) ≤ Real.exp Cδ * L ^ (P * α) := by
    have hmono : (Δ : ℝ) ≤ Real.exp (P * α * Real.log L + Cδ) := by
      calc (Δ : ℝ) = Real.exp (Real.log (Δ : ℝ)) := (Real.exp_log hΔr0).symm
        _ ≤ Real.exp (P * α * Real.log L + Cδ) := Real.exp_le_exp.mpr hlogΔ
    rwa [Real.exp_add, hLL, mul_comm] at hmono
  have hLa : 0 ≤ L ^ α := Real.rpow_nonneg hL0.le _
  have hΔnn : (0 : ℝ) ≤ (Δ : ℝ) := hΔr0.le
  -- Δ^4 ≤ e^{4Cδ}·L^{4Pα}
  have hΔ4 : (Δ : ℝ) ^ (4 : ℕ) ≤ Real.exp (4 * Cδ) * L ^ (4 * (P * α)) := by
    have hpow : (Δ : ℝ) ^ (4 : ℕ) ≤ (Real.exp Cδ * L ^ (P * α)) ^ (4 : ℕ) :=
      pow_le_pow_left₀ hΔnn hΔbound 4
    have hrhs : (Real.exp Cδ * L ^ (P * α)) ^ (4 : ℕ)
        = Real.exp (4 * Cδ) * L ^ (4 * (P * α)) := by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast (L ^ (P * α)) 4,
        ← Real.rpow_mul hL0.le]
      push_cast; ring_nf
    rwa [hrhs] at hpow
  -- T^4 ≤ Cup^4·Δ^4
  have hTnn : (0 : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.zero_le T
  have hT4 : (T : ℝ) ^ (4 : ℕ) ≤ Cup ^ 4 * (Δ : ℝ) ^ (4 : ℕ) := by
    have := pow_le_pow_left₀ hTnn hT 4
    rwa [mul_pow] at this
  -- combine: T^4·k ≤ Cup^4·e^{4Cδ}·L^{4Pα}·L^α = Cup^4·e^{4Cδ}·L^{(4P+1)α}
  have hkpos : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.zero_le k
  have hLcombine : L ^ (4 * (P * α)) * L ^ α = L ^ ((4 * P + 1) * α) := by
    rw [← Real.rpow_add hL0]; ring_nf
  have hCup4nn : 0 ≤ Cup ^ 4 := by positivity
  calc ((T ^ 4 * k : ℕ) : ℝ)
      = (T : ℝ) ^ (4 : ℕ) * (k : ℝ) := by push_cast; ring
    _ ≤ (Cup ^ 4 * (Δ : ℝ) ^ (4 : ℕ)) * (L ^ α) :=
        mul_le_mul hT4 hk hkpos (by positivity)
    _ ≤ (Cup ^ 4 * (Real.exp (4 * Cδ) * L ^ (4 * (P * α)))) * (L ^ α) := by
        apply mul_le_mul_of_nonneg_right _ hLa
        exact mul_le_mul_of_nonneg_left hΔ4 hCup4nn
    _ = (Cup ^ 4 * Real.exp (4 * Cδ)) * (L ^ (4 * (P * α)) * L ^ α) := by ring
    _ = (Cup ^ 4 * Real.exp (4 * Cδ)) * (L ^ ((4 * P + 1) * α)) := by rw [hLcombine]

/-- `log t ≤ t^α/α` for `t ≥ 1`, `α > 0`.  Standard: `α·log t = log(t^α) ≤ t^α - 1 ≤ t^α`. -/
theorem log_le_rpow_div {t α : ℝ} (ht : 1 ≤ t) (hα : 0 < α) :
    Real.log t ≤ t ^ α / α := by
  have htpos : 0 < t := lt_of_lt_of_le one_pos ht
  have hrpos : 0 < t ^ α := Real.rpow_pos_of_pos htpos α
  have hlog : Real.log (t ^ α) = α * Real.log t := Real.log_rpow htpos α
  have hsub : Real.log (t ^ α) ≤ t ^ α - 1 := Real.log_le_sub_one_of_pos hrpos
  rw [hlog] at hsub
  rw [le_div_iff₀ hα]
  rw [mul_comm] at hsub
  exact le_of_le_sub_one hsub

/-- `loglog n ≤ (log n)^α / α` for `n ≥ 3`, `α > 0`. -/
theorem loglog_le_rpow_div {α : ℝ} {n : ℕ} (hn : 3 ≤ n) (hα : 0 < α) :
    Real.log (Real.log (n : ℝ)) ≤ (Real.log (n : ℝ)) ^ α / α := by
  have he3 : Real.exp 1 ≤ (3 : ℝ) := by have := Real.exp_one_lt_d9; linarith
  have h1log3 : (1 : ℝ) ≤ Real.log 3 := by
    have := Real.log_le_log (Real.exp_pos 1) he3
    rwa [Real.log_exp] at this
  have hlogn1 : (1 : ℝ) ≤ Real.log (n : ℝ) :=
    le_trans h1log3 (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  exact log_le_rpow_div hlogn1 hα

/-- The §9.2 inner-dimension clog poly constant `KB` for sub-bound (B) (with `k ≤ Ck·(log n)^α`). -/
noncomputable def theorem14GridInnerClogConstant (α Ck : ℝ) : ℝ :=
  4 * ((Real.log 2 + Real.log (Ck + 1)
        + (1 + (2 * (1 - Real.log (Real.log 2)) + Real.log 2) / α)
        + (Real.log 2) ^ (1 - α)) / Real.log 2 + 1)

/-- **Sub-bound (B): the §9.2 inner-dimension clog is `(log n)^α`-poly.**
`4·clog₂((k+1)·(gridDim·(gridAlpha−1))+1) ≤ KB·(log n)^α`, with `k ≤ Ck·(log n)^α`. -/
theorem section96_gridInnerDim_clog_le_poly {α Ck : ℝ} {n k gridDim gridAlpha : ℕ}
    (hn : 65536 ≤ n) (hα0 : 0 < α) (hα4 : α ≤ 1 / 4) (hCk0 : 0 ≤ Ck)
    (hgd1 : 1 ≤ gridDim) (hga2 : 2 ≤ gridAlpha)
    (hk : (k : ℝ) ≤ Ck * (Real.log (n : ℝ)) ^ α)
    (hGridDimBound : (gridDim : ℝ) ≤ Real.rpow (Real.logb 2 (n : ℝ)) (1 - α) + 6)
    (hGridAlphaLogBound :
      Real.logb 2 (gridAlpha : ℝ) ≤ Real.rpow (Real.logb 2 (n : ℝ)) α + 1) :
    ((4 * Nat.clog 2 ((k + 1) * (gridDim * (gridAlpha - 1)) + 1) : ℕ) : ℝ)
      ≤ theorem14GridInnerClogConstant α Ck * (Real.log (n : ℝ)) ^ α := by
  have hn3 : 3 ≤ n := by omega
  set L : ℝ := Real.log (n : ℝ) with hLdef
  have hL1 : (1 : ℝ) ≤ L := by
    rw [hLdef]
    have he65536 : Real.exp 1 ≤ (65536 : ℝ) := by have := Real.exp_one_lt_d9; linarith
    have h1 : (1 : ℝ) ≤ Real.log (65536 : ℝ) := by
      have := Real.log_le_log (Real.exp_pos 1) he65536
      rwa [Real.log_exp] at this
    exact le_trans h1 (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL1
  have hLapos : 0 < L ^ α := Real.rpow_pos_of_pos hL0 α
  have hLa1 : (1 : ℝ) ≤ L ^ α := Real.one_le_rpow hL1 hα0.le
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2ne : Real.log 2 ≠ 0 := ne_of_gt hlog2pos
  set d : ℕ := gridDim * (gridAlpha - 1) with hddef
  have hd1 : 1 ≤ d := by
    rw [hddef]; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  set X : ℕ := (k + 1) * d + 1 with hXdef
  have hkd1 : 1 ≤ (k + 1) * d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hX2 : 2 ≤ X := by rw [hXdef]; omega
  have hXR0 : (0 : ℝ) < (X : ℝ) := by have : 0 < X := by omega
                                      exact_mod_cast this
  have hclog : ((Nat.clog 2 X : ℕ) : ℝ) ≤ Real.logb 2 (X : ℝ) + 1 := section96_clog_le_logb hX2
  have hlogbX : Real.logb 2 (X : ℝ) = Real.log (X : ℝ) / Real.log 2 := by rw [Real.logb]
  have hXle : (X : ℝ) ≤ 2 * (((k + 1) * d : ℕ) : ℝ) := by
    have : X ≤ 2 * ((k + 1) * d) := by rw [hXdef]; omega
    exact_mod_cast this
  have hk1R : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hkdR0 : (0 : ℝ) < (((k + 1) * d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < (k + 1) * d)
  have hlogXsplit : Real.log (X : ℝ) ≤ Real.log 2 + Real.log ((k + 1 : ℕ) : ℝ) + Real.log (d : ℝ) := by
    calc Real.log (X : ℝ) ≤ Real.log (2 * (((k + 1) * d : ℕ) : ℝ)) := Real.log_le_log hXR0 hXle
      _ = Real.log 2 + Real.log (((k + 1) * d : ℕ) : ℝ) := by
          rw [Real.log_mul (by norm_num) (ne_of_gt hkdR0)]
      _ = Real.log 2 + (Real.log ((k + 1 : ℕ) : ℝ) + Real.log (d : ℝ)) := by
          rw [Nat.cast_mul, Real.log_mul (ne_of_gt hk1R) (by exact_mod_cast (by omega : d ≠ 0))]
      _ = Real.log 2 + Real.log ((k + 1 : ℕ) : ℝ) + Real.log (d : ℝ) := by ring
  have hCk1pos : (0 : ℝ) < Ck + 1 := by linarith [hCk0]
  have hk1le : ((k + 1 : ℕ) : ℝ) ≤ (Ck + 1) * L ^ α := by
    push_cast
    exact succ_le_add_one_mul_of_le_mul hk hLa1
  have hlogk1 : Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log (Ck + 1) + α * Real.log L := by
    calc Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log ((Ck + 1) * L ^ α) := Real.log_le_log hk1R hk1le
      _ = Real.log (Ck + 1) + α * Real.log L := by
          rw [Real.log_mul (ne_of_gt hCk1pos) (ne_of_gt hLapos), Real.log_rpow hL0]
  have hlogd : Real.log (d : ℝ) ≤
      (Real.log 2) ^ (1 - α) * L ^ α
        + (2 * (1 - Real.log (Real.log 2)) + Real.log 2) * Real.log L := by
    rw [hddef, hLdef]
    exact section96_log_gridEncDeg_le hn hα0 hα4 hgd1 hga2 hGridDimBound hGridAlphaLogBound
  have hloglog : Real.log L ≤ L ^ α / α := by rw [hLdef]; exact loglog_le_rpow_div hn3 hα0
  set Cd : ℝ := 2 * (1 - Real.log (Real.log 2)) + Real.log 2 with hCddef
  have hloglog2neg : Real.log (Real.log 2) < 0 :=
    Real.log_neg hlog2pos (by have := Real.log_two_lt_d9; linarith)
  have hCd0 : 0 ≤ Cd := by
    rw [hCddef]
    exact grid_inner_cd_nonneg hloglog2neg hlog2pos
  have hαCd0 : 0 ≤ α + Cd := by linarith [hα0.le, hCd0]
  have habs : (α + Cd) * Real.log L ≤ (1 + Cd / α) * L ^ α := by
    have h1 := mul_le_mul_of_nonneg_left hloglog hαCd0
    calc (α + Cd) * Real.log L ≤ (α + Cd) * (L ^ α / α) := h1
      _ = (1 + Cd / α) * L ^ α := by field_simp
  set M : ℝ := Real.log 2 + Real.log (Ck + 1) + (1 + Cd / α) + (Real.log 2) ^ (1 - α) with hMdef
  have hlogCk1nn : 0 ≤ Real.log (Ck + 1) := Real.log_nonneg (by linarith [hCk0])
  have h2log2 : (Real.log 2 + Real.log (Ck + 1)) ≤ (Real.log 2 + Real.log (Ck + 1)) * L ^ α := by
    exact add_nonneg_absorb_by_ge_one (by linarith [hlog2pos, hlogCk1nn]) hLa1
  have hsum : Real.log (X : ℝ) ≤
      (Real.log 2 + Real.log (Ck + 1)) + (α + Cd) * Real.log L
        + (Real.log 2) ^ (1 - α) * L ^ α := by
    have hd' : Real.log (d : ℝ) ≤ (Real.log 2) ^ (1 - α) * L ^ α + Cd * Real.log L := by
      rw [hCddef]; exact hlogd
    calc Real.log (X : ℝ)
        ≤ Real.log 2 + Real.log ((k + 1 : ℕ) : ℝ) + Real.log (d : ℝ) := hlogXsplit
      _ ≤ Real.log 2 + (Real.log (Ck + 1) + α * Real.log L)
            + ((Real.log 2) ^ (1 - α) * L ^ α + Cd * Real.log L) := by linarith [hlogk1, hd']
      _ = (Real.log 2 + Real.log (Ck + 1)) + (α + Cd) * Real.log L
            + (Real.log 2) ^ (1 - α) * L ^ α := by ring
  have hlogXM : Real.log (X : ℝ) ≤ M * L ^ α := by
    have hexpand : M * L ^ α
        = (Real.log 2 + Real.log (Ck + 1)) * L ^ α + (1 + Cd / α) * L ^ α
          + (Real.log 2) ^ (1 - α) * L ^ α := by
      rw [hMdef]; ring
    rw [hexpand]; linarith [hsum, habs, h2log2]
  have hKB : theorem14GridInnerClogConstant α Ck = 4 * (M / Real.log 2 + 1) := by
    rw [theorem14GridInnerClogConstant, hMdef, hCddef]
  clear_value M Cd
  have hlogbXle : Real.logb 2 (X : ℝ) ≤ (M / Real.log 2) * L ^ α := by
    rw [hlogbX, div_le_iff₀ hlog2pos]
    have heq : M / Real.log 2 * L ^ α * Real.log 2 = M * L ^ α := by field_simp
    rw [heq]; exact hlogXM
  have hclog2 : ((Nat.clog 2 X : ℕ) : ℝ) ≤ (M / Real.log 2 + 1) * L ^ α := by
    calc ((Nat.clog 2 X : ℕ) : ℝ) ≤ Real.logb 2 (X : ℝ) + 1 := hclog
      _ ≤ (M / Real.log 2) * L ^ α + 1 := by linarith [hlogbXle]
      _ ≤ (M / Real.log 2) * L ^ α + 1 * L ^ α := by
            have h1 : (1 : ℝ) ≤ 1 * L ^ α := by rw [one_mul]; exact hLa1
            linarith
      _ = (M / Real.log 2 + 1) * L ^ α := by ring
  rw [Nat.cast_mul, hKB]
  calc (((4 : ℕ) : ℝ)) * ((Nat.clog 2 X : ℕ) : ℝ)
      ≤ ((4 : ℕ) : ℝ) * ((M / Real.log 2 + 1) * L ^ α) := by
        apply mul_le_mul_of_nonneg_left hclog2; norm_num
    _ = 4 * (M / Real.log 2 + 1) * L ^ α := by push_cast; ring

/-- **Scaled inner-arity poly bound.**  `theorem14_innerArity_le_poly` generalized to allow
`k ≤ Ck·(log n)^α` (the `logb`→`log` conversion factor `Ck = (log 2)^{-α}`); the constant gains a
factor `Ck`. -/
theorem theorem14_innerArity_le_poly_scaled
    {α P Cδ Cup Ck : ℝ} {n T k Δ : ℕ}
    (hn : 16 ≤ n) (hCup : 0 < Cup) (hCk : 0 ≤ Ck)
    (hΔ1 : 1 ≤ Δ)
    (hlogΔ : Real.log (Δ : ℝ) ≤ P * α * Real.log (Real.log (n : ℝ)) + Cδ)
    (hT : (T : ℝ) ≤ Cup * (Δ : ℝ))
    (hk : (k : ℝ) ≤ Ck * (Real.log (n : ℝ)) ^ α) :
    ((T ^ 4 * k : ℕ) : ℝ) ≤
      (Cup ^ 4 * Real.exp (4 * Cδ) * Ck) * (Real.log (n : ℝ)) ^ ((4 * P + 1) * α) := by
  set L : ℝ := Real.log (n : ℝ) with hLdef
  have hL0 : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLL : Real.exp (P * α * Real.log L) = L ^ (P * α) := by
    rw [Real.rpow_def_of_pos hL0]; ring_nf
  have hΔr0 : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hΔbound : (Δ : ℝ) ≤ Real.exp Cδ * L ^ (P * α) := by
    have hmono : (Δ : ℝ) ≤ Real.exp (P * α * Real.log L + Cδ) := by
      calc (Δ : ℝ) = Real.exp (Real.log (Δ : ℝ)) := (Real.exp_log hΔr0).symm
        _ ≤ Real.exp (P * α * Real.log L + Cδ) := Real.exp_le_exp.mpr hlogΔ
    rwa [Real.exp_add, hLL, mul_comm] at hmono
  have hLa : 0 ≤ L ^ α := Real.rpow_nonneg hL0.le _
  have hΔnn : (0 : ℝ) ≤ (Δ : ℝ) := hΔr0.le
  have hΔ4 : (Δ : ℝ) ^ (4 : ℕ) ≤ Real.exp (4 * Cδ) * L ^ (4 * (P * α)) := by
    have hpow : (Δ : ℝ) ^ (4 : ℕ) ≤ (Real.exp Cδ * L ^ (P * α)) ^ (4 : ℕ) :=
      pow_le_pow_left₀ hΔnn hΔbound 4
    have hrhs : (Real.exp Cδ * L ^ (P * α)) ^ (4 : ℕ)
        = Real.exp (4 * Cδ) * L ^ (4 * (P * α)) := by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast (L ^ (P * α)) 4,
        ← Real.rpow_mul hL0.le]
      push_cast; ring_nf
    rwa [hrhs] at hpow
  have hTnn : (0 : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.zero_le T
  have hT4 : (T : ℝ) ^ (4 : ℕ) ≤ Cup ^ 4 * (Δ : ℝ) ^ (4 : ℕ) := by
    have := pow_le_pow_left₀ hTnn hT 4
    rwa [mul_pow] at this
  have hkpos : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.zero_le k
  have hLcombine : L ^ (4 * (P * α)) * L ^ α = L ^ ((4 * P + 1) * α) := by
    rw [← Real.rpow_add hL0]; ring_nf
  have hCup4nn : 0 ≤ Cup ^ 4 := by positivity
  calc ((T ^ 4 * k : ℕ) : ℝ)
      = (T : ℝ) ^ (4 : ℕ) * (k : ℝ) := by push_cast; ring
    _ ≤ (Cup ^ 4 * (Δ : ℝ) ^ (4 : ℕ)) * (Ck * L ^ α) :=
        mul_le_mul hT4 hk hkpos (by positivity)
    _ ≤ (Cup ^ 4 * (Real.exp (4 * Cδ) * L ^ (4 * (P * α)))) * (Ck * L ^ α) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hΔ4 hCup4nn
    _ = (Cup ^ 4 * Real.exp (4 * Cδ) * Ck) * (L ^ (4 * (P * α)) * L ^ α) := by ring
    _ = (Cup ^ 4 * Real.exp (4 * Cδ) * Ck) * (L ^ ((4 * P + 1) * α)) := by rw [hLcombine]

/-- `(logb 2 n)^α = (log 2)^{-α}·(log n)^α`. -/
theorem rpow_logb_eq_scale_mul_rpow_log {α : ℝ} {n : ℕ} (hn : 1 < n) :
    (Real.logb 2 (n : ℝ)) ^ α = (Real.log 2) ^ (-α) * (Real.log (n : ℝ)) ^ α := by
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, Real.div_rpow hlogn.le hlog2.le, Real.rpow_neg hlog2.le]
  rw [div_eq_mul_inv, mul_comm]

/-- Size fact 1 of `PCP.MRTwoQuery.Theorem14.Envelopes`, the cap on the §18 outer arity:
`6 + 6·(4·clog₂((k+1)·d+1)) + (Ai+6) ≤ KC·(log n)^{(4P+1)α}`, where `d = gridDim·(gridAlpha−1)`,
`Ai = T(Δ)^4·k+3`, and `Ck = (log 2)^{−α}` converts `logb 2` to `log`. It combines the inner-arity
bound `theorem14_innerArity_le_poly_scaled` with the bound
`section96_gridInnerDim_clog_le_poly` on the §9.2 inner dimension. -/
theorem theorem14_fact1_capOuter_assembled
    {α P Cδ Cup : ℝ} {n k Δ gridDim gridAlpha T Ai : ℕ}
    (hn : 65536 ≤ n) (hα0 : 0 < α) (hα4 : α ≤ 1 / 4) (hP0 : 0 ≤ P)
    (hCup : 0 < Cup) (hΔ1 : 1 ≤ Δ)
    (hgd1 : 1 ≤ gridDim) (hga2 : 2 ≤ gridAlpha)
    (hAi : Ai = T ^ 4 * k + 3)
    (hlogΔ : Real.log (Δ : ℝ) ≤ P * α * Real.log (Real.log (n : ℝ)) + Cδ)
    (hT : (T : ℝ) ≤ Cup * (Δ : ℝ))
    (hk : (k : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ α)
    (hGridDimBound : (gridDim : ℝ) ≤ Real.rpow (Real.logb 2 (n : ℝ)) (1 - α) + 6)
    (hGridAlphaLogBound :
      Real.logb 2 (gridAlpha : ℝ) ≤ Real.rpow (Real.logb 2 (n : ℝ)) α + 1) :
    (6 + 6 * ((4 * Nat.clog 2 ((k + 1) * (gridDim * (gridAlpha - 1)) + 1) : ℕ) : ℝ)
        + ((Ai : ℝ) + 6))
      ≤ (Cup ^ 4 * Real.exp (4 * Cδ) * (Real.log 2) ^ (-α)
            + 6 * theorem14GridInnerClogConstant α ((Real.log 2) ^ (-α)) + 15)
          * (Real.log (n : ℝ)) ^ ((4 * P + 1) * α) := by
  have hn1 : 1 < n := by omega
  set L : ℝ := Real.log (n : ℝ) with hLdef
  have hL1 : (1 : ℝ) ≤ L := by
    rw [hLdef]
    have he65536 : Real.exp 1 ≤ (65536 : ℝ) := by have := Real.exp_one_lt_d9; linarith
    have h1 : (1 : ℝ) ≤ Real.log (65536 : ℝ) := by
      have := Real.log_le_log (Real.exp_pos 1) he65536
      rwa [Real.log_exp] at this
    exact le_trans h1 (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  set Ck : ℝ := (Real.log 2) ^ (-α) with hCkdef
  have hCk0 : 0 ≤ Ck := Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _
  -- convert the `logb`-bound on `k` to a `log`-bound.
  have hk' : (k : ℝ) ≤ Ck * L ^ α := by
    rw [hCkdef, hLdef]
    rw [← rpow_logb_eq_scale_mul_rpow_log hn1]; exact hk
  -- sub-bound (A): `T^4·k ≤ A_const·L^{(4P+1)α}`.
  have hA : ((T ^ 4 * k : ℕ) : ℝ) ≤
      (Cup ^ 4 * Real.exp (4 * Cδ) * Ck) * L ^ ((4 * P + 1) * α) := by
    rw [hLdef]
    exact theorem14_innerArity_le_poly_scaled (by omega) hCup hCk0 hΔ1 hlogΔ hT (by rw [hLdef] at hk'; exact hk')
  -- sub-bound (B): `4·clog ≤ KB·L^α`.
  have hB : ((4 * Nat.clog 2 ((k + 1) * (gridDim * (gridAlpha - 1)) + 1) : ℕ) : ℝ) ≤
      theorem14GridInnerClogConstant α Ck * L ^ α := by
    rw [hLdef]
    exact section96_gridInnerDim_clog_le_poly hn hα0 hα4 hCk0 hgd1 hga2
      (by rw [hLdef] at hk'; exact hk') hGridDimBound hGridAlphaLogBound
  have hE0 : 0 ≤ (4 * P + 1) * α :=
    theorem14_fact1_exponent_nonneg hP0 hα0.le
  have hLE1 : (1 : ℝ) ≤ L ^ ((4 * P + 1) * α) := Real.one_le_rpow hL1 hE0
  have hαE : α ≤ (4 * P + 1) * α :=
    theorem14_fact1_alpha_le_exponent hP0 hα0.le
  have hLαLE : L ^ α ≤ L ^ ((4 * P + 1) * α) := Real.rpow_le_rpow_of_exponent_le hL1 hαE
  have hKB0 : 0 ≤ theorem14GridInnerClogConstant α Ck := by
    rw [theorem14GridInnerClogConstant]
    have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hloglog2neg : Real.log (Real.log 2) < 0 :=
      Real.log_neg hlog2pos (by have := Real.log_two_lt_d9; linarith)
    have hlogCk1 : 0 ≤ Real.log (Ck + 1) := Real.log_nonneg (by linarith [hCk0])
    have hrp : (0 : ℝ) ≤ (Real.log 2) ^ (1 - α) := Real.rpow_nonneg hlog2pos.le _
    have hnum : 0 ≤ Real.log 2 + Real.log (Ck + 1)
        + (1 + (2 * (1 - Real.log (Real.log 2)) + Real.log 2) / α)
        + (Real.log 2) ^ (1 - α) := by
      have hCdα : 0 ≤ (2 * (1 - Real.log (Real.log 2)) + Real.log 2) / α := by
        apply div_nonneg _ hα0.le
        exact grid_inner_cd_nonneg hloglog2neg hlog2pos
      linarith [hlog2pos, hlogCk1, hrp, hCdα]
    positivity
  have hAreal : ((T ^ 4 * k : ℕ) : ℝ) = (T ^ 4 * k : ℕ) := rfl
  rw [hAi]
  have hAicast : (((T ^ 4 * k + 3 : ℕ)) : ℝ) = ((T ^ 4 * k : ℕ) : ℝ) + 3 := by push_cast; ring
  rw [hAicast]
  -- 6·(4·clog) ≤ 6·KB·L^E
  have hB6 : 6 * ((4 * Nat.clog 2 ((k + 1) * (gridDim * (gridAlpha - 1)) + 1) : ℕ) : ℝ) ≤
      6 * (theorem14GridInnerClogConstant α Ck * L ^ ((4 * P + 1) * α)) := by
    have : theorem14GridInnerClogConstant α Ck * L ^ α
        ≤ theorem14GridInnerClogConstant α Ck * L ^ ((4 * P + 1) * α) :=
      mul_le_mul_of_nonneg_left hLαLE hKB0
    linarith [hB, this]
  have hexpand : (Cup ^ 4 * Real.exp (4 * Cδ) * Ck
        + 6 * theorem14GridInnerClogConstant α Ck + 15) * L ^ ((4 * P + 1) * α)
      = (Cup ^ 4 * Real.exp (4 * Cδ) * Ck) * L ^ ((4 * P + 1) * α)
        + 6 * (theorem14GridInnerClogConstant α Ck * L ^ ((4 * P + 1) * α))
        + 15 * L ^ ((4 * P + 1) * α) := by ring
  rw [hexpand]
  have h15 : (15 : ℝ) ≤ 15 * L ^ ((4 * P + 1) * α) :=
    fifteen_le_fifteen_mul_of_one_le hLE1
  linarith [hA, hB6, h15]



/-- If `log Δ ≤ A·errorLogScale ε`, then the right degree `T(Δ)^3` is at most
`errorPolyScale ε ^ theorem14RightDegreeFromDeltaLogConstant profile A`. -/
theorem theorem14_T_cube_le_errorPolyScale_of_logDelta
    (profile : RightDegreeReductionProfile) {ε A : ℝ} {Delta : ℕ}
    (hε0 : 0 < ε) (hDelta : 0 < Delta)
    (hlogDelta : PCP.logNatSize Delta ≤ A * errorLogScale ε) :
    (((profile.T Delta ^ (3 : ℕ) : ℕ) : ℝ) ≤
      Real.rpow (errorPolyScale ε) (theorem14RightDegreeFromDeltaLogConstant profile A)) := by
  let CT : ℝ := theorem14ProfileTUpper profile
  let M : ℕ := Nat.max Delta 2
  let B : ℝ := errorPolyScale ε
  let K : ℝ := max 0 ((3 * Real.log CT) / Real.log 2)
  let Apos : ℝ := max 0 A
  have hCTpos : 0 < CT := by
    dsimp [CT]
    exact theorem14ProfileTUpper_pos profile
  have hMpos : 0 < (M : ℝ) := by
    dsimp [M]
    positivity
  have hBgt2 : 2 < B := by
    dsimp [B]
    exact theorem14_errorPolyScale_gt_two hε0
  have hBpos : 0 < B := by linarith
  have hlogB_pos : 0 < Real.log B := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hTleDelta :
      ((profile.T Delta : ℕ) : ℝ) ≤ CT * (Delta : ℝ) := by
    dsimp [CT]
    exact theorem14ProfileT_le_upper_mul profile (Nat.succ_le_of_lt hDelta)
  have hDelta_le_M : (Delta : ℝ) ≤ (M : ℝ) := by
    dsimp [M]
    exact_mod_cast le_max_left Delta 2
  have hTleM :
      ((profile.T Delta : ℕ) : ℝ) ≤ CT * (M : ℝ) := by
    calc
      ((profile.T Delta : ℕ) : ℝ) ≤ CT * (Delta : ℝ) := hTleDelta
      _ ≤ CT * (M : ℝ) :=
        mul_le_mul_of_nonneg_left hDelta_le_M (le_of_lt hCTpos)
  have hTnn : 0 ≤ ((profile.T Delta : ℕ) : ℝ) := by positivity
  have hcube_le :
      (((profile.T Delta ^ (3 : ℕ) : ℕ) : ℝ) ≤ (CT * (M : ℝ)) ^ (3 : ℕ)) := by
    have hpow :
        ((profile.T Delta : ℕ) : ℝ) ^ (3 : ℕ) ≤
          (CT * (M : ℝ)) ^ (3 : ℕ) :=
      pow_le_pow_left₀ hTnn hTleM 3
    calc
      ((profile.T Delta ^ (3 : ℕ) : ℕ) : ℝ) =
          ((profile.T Delta : ℕ) : ℝ) ^ (3 : ℕ) := by norm_num [Nat.cast_pow]
      _ ≤ (CT * (M : ℝ)) ^ (3 : ℕ) := hpow
  have hleft_pos : 0 < ((profile.T Delta ^ (3 : ℕ) : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (profile.T_pos Delta) 3
  apply Real.le_rpow_of_log_le hBpos
  have hlog_left_le :
      Real.log (((profile.T Delta ^ (3 : ℕ) : ℕ) : ℝ)) ≤
        Real.log ((CT * (M : ℝ)) ^ (3 : ℕ)) :=
    Real.log_le_log hleft_pos hcube_le
  have hlogM :
      Real.log (M : ℝ) ≤ A * Real.log B := by
    dsimp [M, B] at hlogDelta ⊢
    simpa [PCP.logNatSize, errorLogScale, errorPolyScale] using hlogDelta
  have hlog2_le_logB : Real.log 2 ≤ Real.log B := by
    exact Real.log_le_log (by norm_num : (0 : ℝ) < 2) (le_of_lt hBgt2)
  have hK_nonneg : 0 ≤ K := by
    dsimp [K]
    exact le_max_left _ _
  have hK_div :
      (3 * Real.log CT) / Real.log 2 ≤ K := by
    dsimp [K]
    exact le_max_right _ _
  have hCT_log_le_Klog2 : 3 * Real.log CT ≤ K * Real.log 2 := by
    have hmul := mul_le_mul_of_nonneg_right hK_div (le_of_lt hlog2_pos)
    have hrewrite : ((3 * Real.log CT) / Real.log 2) * Real.log 2 =
        3 * Real.log CT := by
      field_simp [ne_of_gt hlog2_pos]
    calc
      3 * Real.log CT = ((3 * Real.log CT) / Real.log 2) * Real.log 2 := hrewrite.symm
      _ ≤ K * Real.log 2 := hmul
  have hCT_log_le_KlogB : 3 * Real.log CT ≤ K * Real.log B := by
    exact hCT_log_le_Klog2.trans
      (mul_le_mul_of_nonneg_left hlog2_le_logB hK_nonneg)
  have hA_le_Apos : A ≤ Apos := by
    dsimp [Apos]
    exact le_max_right _ _
  have hlogM_Apos : Real.log (M : ℝ) ≤ Apos * Real.log B :=
    hlogM.trans (mul_le_mul_of_nonneg_right hA_le_Apos (le_of_lt hlogB_pos))
  have hthree_logM : 3 * Real.log (M : ℝ) ≤ 3 * Apos * Real.log B := by
    simpa [mul_assoc] using three_mul_le_three_mul_of_le hlogM_Apos
  have hlog_bound :
      Real.log ((CT * (M : ℝ)) ^ (3 : ℕ)) ≤
        theorem14RightDegreeFromDeltaLogConstant profile A * Real.log B := by
    have hlog_expand :
        Real.log ((CT * (M : ℝ)) ^ (3 : ℕ)) =
          3 * Real.log CT + 3 * Real.log (M : ℝ) := by
      rw [Real.log_pow, Real.log_mul (ne_of_gt hCTpos) (ne_of_gt hMpos)]
      ring
    rw [hlog_expand]
    have hsum :
        3 * Real.log CT + 3 * Real.log (M : ℝ) ≤
          (K + 3 * Apos) * Real.log B := by
      calc
        3 * Real.log CT + 3 * Real.log (M : ℝ)
            ≤ K * Real.log B + 3 * Apos * Real.log B :=
              add_le_add hCT_log_le_KlogB hthree_logM
        _ = (K + 3 * Apos) * Real.log B := by ring
    have hcoef :
        (K + 3 * Apos) * Real.log B ≤
          theorem14RightDegreeFromDeltaLogConstant profile A * Real.log B := by
      unfold theorem14RightDegreeFromDeltaLogConstant
      dsimp [K, Apos, CT]
      exact right_degree_log_coef_absorb hlogB_pos
    exact hsum.trans hcoef
  exact hlog_left_le.trans hlog_bound

theorem theorem14_budget_inverse_root (x : ℝ) (hx : 0 ≤ x) :
    Real.rpow (1 / Real.rpow x 787) (1 / 787) = 1 / x := by
  change (1 / x ^ (787 : ℝ)) ^ (1 / 787 : ℝ) = 1 / x
  simp only [one_div]
  rw [Real.inv_rpow (Real.rpow_nonneg hx _), ← Real.rpow_mul hx]
  norm_num

/-- If `p ≥ theorem14PrimeBudgetMin ε`, then the §18 alphabet term `(1 / p)^(1/787)` is at
most `ε`. -/
theorem theorem14_primeBudget_rpow_le
    {ε : ℝ} (hε : 0 < ε) {p : ℕ}
    (hp : theorem14PrimeBudgetMin ε ≤ p) :
    Real.rpow ((1 : ℝ) / (p : ℝ)) ((1 : ℝ) / 787) ≤ ε := by
  have hscale_pos : 0 < (1 : ℝ) / ε := by positivity
  have hceil :
      Real.rpow ((1 : ℝ) / ε) (787 : ℕ) ≤
        (theorem14PrimeBudgetMin ε : ℝ) := by
    unfold theorem14PrimeBudgetMin
    exact Nat.le_ceil _
  have hp_real :
      Real.rpow ((1 : ℝ) / ε) (787 : ℕ) ≤ (p : ℝ) :=
    hceil.trans (by exact_mod_cast hp)
  have hpow_pos := Real.rpow_pos_of_pos hscale_pos 787
  have hbase :
      (1 : ℝ) / (p : ℝ) ≤ (1 : ℝ) / Real.rpow ((1 : ℝ) / ε) 787 :=
    one_div_le_one_div_of_le hpow_pos hp_real
  have hp_nonneg : 0 ≤ (1 : ℝ) / (p : ℝ) := by
    have hp_pos : 0 < (p : ℝ) := lt_of_lt_of_le hpow_pos hp_real
    positivity
  calc
    Real.rpow ((1 : ℝ) / (p : ℝ)) ((1 : ℝ) / 787)
        ≤ Real.rpow ((1 : ℝ) / Real.rpow ((1 : ℝ) / ε) 787) ((1 : ℝ) / 787) :=
          Real.rpow_le_rpow hp_nonneg hbase (by norm_num)
    _ = (1 : ℝ) / ((1 : ℝ) / ε) := theorem14_budget_inverse_root _ hscale_pos.le
    _ = ε := by field_simp [ne_of_gt hε]

/-- If `|F| ≥ theorem14FieldBudgetMin ε d'` (essentially `d' · ε⁻⁷⁸⁷`), then the §18
field-distance term `(d' / |F|)^(1/787)` is at most `ε`. -/
theorem theorem14_fieldBudget_rpow_le
    {ε : ℝ} (hε : 0 < ε) {d' F : ℕ}
    (hd' : 0 < d')
    (hF : theorem14FieldBudgetMin ε d' ≤ F) :
    Real.rpow ((d' : ℝ) / (F : ℝ)) ((1 : ℝ) / 787) ≤ ε := by
  have hscale_pos : 0 < (1 : ℝ) / ε := by positivity
  have hceil :
      (d' : ℝ) * Real.rpow ((1 : ℝ) / ε) (787 : ℕ) ≤
        (theorem14FieldBudgetMin ε d' : ℝ) := by
    unfold theorem14FieldBudgetMin
    exact Nat.le_ceil _
  have hbudget_real :
      (d' : ℝ) * Real.rpow ((1 : ℝ) / ε) (787 : ℕ) ≤ (F : ℝ) :=
    hceil.trans (by exact_mod_cast hF)
  have hpow_pos := Real.rpow_pos_of_pos hscale_pos 787
  have hd'_real : 0 < (d' : ℝ) := by exact_mod_cast hd'
  have hF_pos : 0 < (F : ℝ) := by
    exact lt_of_lt_of_le (mul_pos hd'_real hpow_pos) hbudget_real
  have hbase :
      (d' : ℝ) / (F : ℝ) ≤ (1 : ℝ) / Real.rpow ((1 : ℝ) / ε) 787 := by
    rw [div_le_iff₀ hF_pos]
    calc
      (d' : ℝ) ≤ (F : ℝ) / Real.rpow ((1 : ℝ) / ε) 787 :=
        (le_div_iff₀ hpow_pos).2 hbudget_real
      _ = (1 : ℝ) / Real.rpow ((1 : ℝ) / ε) 787 * (F : ℝ) := by
        exact (div_eq_inv_mul _ _).trans (congrArg (fun x : ℝ => x * F) (one_div _).symm)
  have hbase_nonneg : 0 ≤ (d' : ℝ) / (F : ℝ) := by positivity
  calc
    Real.rpow ((d' : ℝ) / (F : ℝ)) ((1 : ℝ) / 787)
        ≤ Real.rpow ((1 : ℝ) / Real.rpow ((1 : ℝ) / ε) 787) ((1 : ℝ) / 787) :=
          Real.rpow_le_rpow hbase_nonneg hbase (by norm_num)
    _ = (1 : ℝ) / ((1 : ℝ) / ε) := theorem14_budget_inverse_root _ hscale_pos.le
    _ = ε := by field_simp [ne_of_gt hε]

/-- If `p ≥ theorem14PrimeCodeBudgetMin ε`, then
`(1 / p)^(1/787) ≤ ε / theorem14CodeAbsorptionConstant`. -/
theorem theorem14_primeCodeBudget_rpow_le
    {ε : ℝ} (hε : 0 < ε) {p : ℕ}
    (hp : theorem14PrimeCodeBudgetMin ε ≤ p) :
    Real.rpow ((1 : ℝ) / (p : ℝ)) ((1 : ℝ) / 787) ≤
      ε / theorem14CodeAbsorptionConstant := by
  have hscaled : 0 < ε / theorem14CodeAbsorptionConstant := by
    exact div_pos hε (by norm_num [theorem14CodeAbsorptionConstant])
  exact theorem14_primeBudget_rpow_le
    hscaled hp

/-- If `|F| ≥ theorem14FieldCodeBudgetMin ε num`, then
`(num / |F|)^(1/787) ≤ ε / theorem14CodeAbsorptionConstant`. -/
theorem theorem14_fieldCodeBudget_rpow_le
    {ε : ℝ} (hε : 0 < ε) {num F : ℕ}
    (hnum : 0 < num)
    (hF : theorem14FieldCodeBudgetMin ε num ≤ F) :
    Real.rpow ((num : ℝ) / (F : ℝ)) ((1 : ℝ) / 787) ≤
      ε / theorem14CodeAbsorptionConstant := by
  have hscaled : 0 < ε / theorem14CodeAbsorptionConstant := by
    exact div_pos hε (by norm_num [theorem14CodeAbsorptionConstant])
  exact theorem14_fieldBudget_rpow_le
    hscaled hnum hF

/-- If `δ^c ≤ ε / T^c`, then `(δ·S)^c ≤ ε` for every `0 ≤ S ≤ T`. Applied to the two §18
outer-threshold terms, with the outer §9.3/§16 bound proved at the largest scale `T`. -/
theorem theorem14_scaledBranch_rpow_le_of_raw
    {ε δ S T c : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) (hS : 0 ≤ S) (hT : 0 < T)
    (hc : 0 < c) (hST : S ≤ T)
    (hraw : Real.rpow δ c ≤ ε / Real.rpow T c) :
    Real.rpow (δ * S) c ≤ ε := by
  have hTc_pos : 0 < Real.rpow T c := Real.rpow_pos_of_pos hT c
  have hSc_nonneg : 0 ≤ Real.rpow S c := Real.rpow_nonneg hS c
  have hSTc : Real.rpow S c ≤ Real.rpow T c :=
    Real.rpow_le_rpow hS hST (le_of_lt hc)
  calc
    Real.rpow (δ * S) c =
        Real.rpow δ c * Real.rpow S c := Real.mul_rpow hδ hS
    _ ≤ (ε / Real.rpow T c) * Real.rpow S c :=
        mul_le_mul_of_nonneg_right hraw hSc_nonneg
    _ ≤ (ε / Real.rpow T c) * Real.rpow T c := by
        exact mul_le_mul_of_nonneg_left hSTc (by positivity)
    _ = ε := by
        rw [div_mul_cancel₀]
        exact ne_of_gt hTc_pos

/-- The reciprocal code budget makes `1 / M ≤ ε / theorem14CodeAbsorptionConstant`. -/
theorem theorem14_reciprocalCodeBudget_le
    {ε : ℝ} (hε : 0 < ε) {M : ℕ}
    (hM : theorem14ReciprocalCodeBudgetMin ε ≤ M) :
    (1 : ℝ) / (M : ℝ) ≤ ε / theorem14CodeAbsorptionConstant := by
  have hCpos : (0 : ℝ) < theorem14CodeAbsorptionConstant := by
    norm_num [theorem14CodeAbsorptionConstant]
  have hceil :
      (theorem14CodeAbsorptionConstant : ℝ) / ε ≤
        (theorem14ReciprocalCodeBudgetMin ε : ℝ) := by
    unfold theorem14ReciprocalCodeBudgetMin
    exact Nat.le_ceil _
  have hMreal : (theorem14CodeAbsorptionConstant : ℝ) / ε ≤ (M : ℝ) :=
    hceil.trans (by exact_mod_cast hM)
  have hMpos : 0 < (M : ℝ) :=
    lt_of_lt_of_le (div_pos hCpos hε) hMreal
  rw [div_le_div_iff₀ hMpos hCpos]
  have hmul : (theorem14CodeAbsorptionConstant : ℝ) ≤ ε * (M : ℝ) := by
    rw [div_le_iff₀ hε] at hMreal
    simpa [mul_comm] using hMreal
  simpa using hmul

/-- Exact real-exponent reciprocal budget: `M ≥ (C / ε)^(1/e)` implies
`(1 / M)^e ≤ ε / C`. -/
theorem theorem14_realReciprocalBudget_rpow_le
    {ε C e : ℝ} (hε : 0 < ε) (hC : 0 < C) (he : 0 < e) {M : ℕ}
    (hM : theorem14RealRpowBudgetMin ε C e ≤ M) :
    Real.rpow ((1 : ℝ) / (M : ℝ)) e ≤ ε / C := by
  have hscale_pos : 0 < C / ε := div_pos hC hε
  have hceil :
      Real.rpow (C / ε) e⁻¹ ≤ (theorem14RealRpowBudgetMin ε C e : ℝ) := by
    unfold theorem14RealRpowBudgetMin
    exact Nat.le_ceil _
  have hM_real : Real.rpow (C / ε) e⁻¹ ≤ (M : ℝ) :=
    hceil.trans (by exact_mod_cast hM)
  have hroot_pos : 0 < Real.rpow (C / ε) e⁻¹ :=
    Real.rpow_pos_of_pos hscale_pos _
  have hM_pos : 0 < (M : ℝ) := lt_of_lt_of_le hroot_pos hM_real
  have hbase :
      (1 : ℝ) / (M : ℝ) ≤ (1 : ℝ) / Real.rpow (C / ε) e⁻¹ :=
    one_div_le_one_div_of_le hroot_pos hM_real
  have hbase_nonneg : 0 ≤ (1 : ℝ) / (M : ℝ) := by positivity
  have hroot_pow :
      Real.rpow (Real.rpow (C / ε) e⁻¹) e = C / ε := by
    exact Real.rpow_inv_rpow (le_of_lt hscale_pos) (ne_of_gt he)
  have hinv_pow :
      Real.rpow ((Real.rpow (C / ε) e⁻¹)⁻¹) e =
        (Real.rpow (Real.rpow (C / ε) e⁻¹) e)⁻¹ := by
    exact Real.inv_rpow (le_of_lt hroot_pos) e
  have htarget :
      Real.rpow ((1 : ℝ) / Real.rpow (C / ε) e⁻¹) e = ε / C := by
    rw [one_div, hinv_pow, hroot_pow]
    field_simp [ne_of_gt hC, ne_of_gt hε]
  calc
    Real.rpow ((1 : ℝ) / (M : ℝ)) e
        ≤ Real.rpow ((1 : ℝ) / Real.rpow (C / ε) e⁻¹) e :=
          Real.rpow_le_rpow hbase_nonneg hbase (le_of_lt he)
    _ = ε / C := htarget

/-- Exact real-exponent full-field budget: `F ≥ num * (C / ε)^(1/e)` implies
`(num / F)^e ≤ ε / C`. -/
theorem theorem14_scaledFieldRealBudget_rpow_le
    {ε C e : ℝ} (hε : 0 < ε) (hC : 0 < C) (he : 0 < e) {num F : ℕ}
    (hnum : 0 < num)
    (hF : theorem14ScaledFieldRealRpowBudgetMin ε C e num ≤ F) :
    Real.rpow ((num : ℝ) / (F : ℝ)) e ≤ ε / C := by
  have hscale_pos : 0 < C / ε := div_pos hC hε
  have hceil :
      (num : ℝ) * Real.rpow (C / ε) e⁻¹ ≤
        (theorem14ScaledFieldRealRpowBudgetMin ε C e num : ℝ) := by
    unfold theorem14ScaledFieldRealRpowBudgetMin
    exact Nat.le_ceil _
  have hF_real :
      (num : ℝ) * Real.rpow (C / ε) e⁻¹ ≤ (F : ℝ) :=
    hceil.trans (by exact_mod_cast hF)
  have hroot_pos : 0 < Real.rpow (C / ε) e⁻¹ :=
    Real.rpow_pos_of_pos hscale_pos _
  have hnum_real : 0 < (num : ℝ) := by exact_mod_cast hnum
  have hF_pos : 0 < (F : ℝ) := lt_of_lt_of_le (mul_pos hnum_real hroot_pos) hF_real
  have hbase :
      (num : ℝ) / (F : ℝ) ≤ (1 : ℝ) / Real.rpow (C / ε) e⁻¹ := by
    rw [div_le_iff₀ hF_pos]
    calc
      (num : ℝ) ≤ (F : ℝ) / Real.rpow (C / ε) e⁻¹ :=
        (le_div_iff₀ hroot_pos).2 hF_real
      _ = (1 : ℝ) / Real.rpow (C / ε) e⁻¹ * (F : ℝ) := by ring
  have hbase_nonneg : 0 ≤ (num : ℝ) / (F : ℝ) := by positivity
  have hroot_pow :
      Real.rpow (Real.rpow (C / ε) e⁻¹) e = C / ε := by
    exact Real.rpow_inv_rpow (le_of_lt hscale_pos) (ne_of_gt he)
  have hinv_pow :
      Real.rpow ((Real.rpow (C / ε) e⁻¹)⁻¹) e =
        (Real.rpow (Real.rpow (C / ε) e⁻¹) e)⁻¹ := by
    exact Real.inv_rpow (le_of_lt hroot_pos) e
  have htarget :
      Real.rpow ((1 : ℝ) / Real.rpow (C / ε) e⁻¹) e = ε / C := by
    rw [one_div, hinv_pow, hroot_pow]
    field_simp [ne_of_gt hC, ne_of_gt hε]
  calc
    Real.rpow ((num : ℝ) / (F : ℝ)) e
        ≤ Real.rpow ((1 : ℝ) / Real.rpow (C / ε) e⁻¹) e :=
          Real.rpow_le_rpow hbase_nonneg hbase (le_of_lt he)
    _ = ε / C := htarget

/-- If `F ≥ theorem14ScaledFieldRealRpowBudgetMin ε (C^c) (a·c) num`, then
`(C · (num/F)^a)^c ≤ ε`. -/
theorem theorem14_scaledFieldMulRpowBudget_rpow_le
    {ε C a c : ℝ} (hε : 0 < ε) (hC : 0 < C) (ha : 0 < a) (hc : 0 < c)
    {num F : ℕ} (hnum : 0 < num)
    (hF : theorem14ScaledFieldRealRpowBudgetMin ε (Real.rpow C c) (a * c) num ≤ F) :
    Real.rpow
      (C * Real.rpow ((num : ℝ) / (F : ℝ)) a) c ≤ ε := by
  have hCpow : 0 < Real.rpow C c := Real.rpow_pos_of_pos hC _
  have hterm :
      Real.rpow ((num : ℝ) / (F : ℝ)) (a * c) ≤ ε / Real.rpow C c :=
    theorem14_scaledFieldRealBudget_rpow_le hε hCpow (mul_pos ha hc) hnum hF
  have hbase_nonneg : 0 ≤ (num : ℝ) / (F : ℝ) := by positivity
  have hinner_nonneg : 0 ≤ Real.rpow ((num : ℝ) / (F : ℝ)) a :=
    Real.rpow_nonneg hbase_nonneg _
  calc
    Real.rpow (C * Real.rpow ((num : ℝ) / (F : ℝ)) a) c
        = Real.rpow C c * Real.rpow (Real.rpow ((num : ℝ) / (F : ℝ)) a) c :=
          Real.mul_rpow (le_of_lt hC) hinner_nonneg
    _ = Real.rpow C c * Real.rpow ((num : ℝ) / (F : ℝ)) (a * c) := by
          congr 1
          exact (Real.rpow_mul hbase_nonneg a c).symm
    _ ≤ Real.rpow C c * (ε / Real.rpow C c) :=
          mul_le_mul_of_nonneg_left hterm (le_of_lt hCpow)
    _ = ε := by
          rw [mul_div_cancel₀]
          exact ne_of_gt hCpow

/-- If `M ≥ theorem14RealRpowBudgetMin ε (C^c) (a·c)`, then `(C · (1/M)^a)^c ≤ ε`. -/
theorem theorem14_reciprocalMulRpowBudget_rpow_le
    {ε C a c : ℝ} (hε : 0 < ε) (hC : 0 < C) (ha : 0 < a) (hc : 0 < c)
    {M : ℕ}
    (hM : theorem14RealRpowBudgetMin ε (Real.rpow C c) (a * c) ≤ M) :
    Real.rpow (C * Real.rpow ((1 : ℝ) / (M : ℝ)) a) c ≤ ε := by
  have hCpow : 0 < Real.rpow C c := Real.rpow_pos_of_pos hC _
  have hterm :
      Real.rpow ((1 : ℝ) / (M : ℝ)) (a * c) ≤ ε / Real.rpow C c :=
    theorem14_realReciprocalBudget_rpow_le hε hCpow (mul_pos ha hc) hM
  have hbase_nonneg : 0 ≤ (1 : ℝ) / (M : ℝ) := by positivity
  have hinner_nonneg : 0 ≤ Real.rpow ((1 : ℝ) / (M : ℝ)) a :=
    Real.rpow_nonneg hbase_nonneg _
  calc
    Real.rpow (C * Real.rpow ((1 : ℝ) / (M : ℝ)) a) c
        = Real.rpow C c * Real.rpow (Real.rpow ((1 : ℝ) / (M : ℝ)) a) c :=
          Real.mul_rpow (le_of_lt hC) hinner_nonneg
    _ = Real.rpow C c * Real.rpow ((1 : ℝ) / (M : ℝ)) (a * c) := by
          congr 1
          exact (Real.rpow_mul hbase_nonneg a c).symm
    _ ≤ Real.rpow C c * (ε / Real.rpow C c) :=
          mul_le_mul_of_nonneg_left hterm (le_of_lt hCpow)
    _ = ε := by
          rw [mul_div_cancel₀]
          exact ne_of_gt hCpow

/-- Algebra for the §9.2 middle subfield term:
`(D^10/F)^(1/64) = D^(5/32) * (1/F)^(1/64)`. -/
theorem theorem14_dimensionSubfieldRatio_eq (D F : ℕ) :
    Real.rpow (((D ^ (10 : ℕ) : ℕ) : ℝ) / (F : ℝ)) ((1 : ℝ) / 64) =
      Real.rpow (D : ℝ) ((5 : ℝ) / 32) *
        Real.rpow ((1 : ℝ) / (F : ℝ)) ((1 : ℝ) / 64) := by
  have hquot :
      Real.rpow (((D ^ (10 : ℕ) : ℕ) : ℝ) / (F : ℝ)) ((1 : ℝ) / 64) =
        Real.rpow (((D ^ (10 : ℕ) : ℕ) : ℝ)) ((1 : ℝ) / 64) /
          Real.rpow (F : ℝ) ((1 : ℝ) / 64) := by
    exact Real.div_rpow (by positivity) (by positivity) _
  rw [hquot]
  have hcast : (((D ^ (10 : ℕ) : ℕ) : ℝ)) = (D : ℝ) ^ (10 : ℕ) := by
    norm_num
  rw [hcast]
  have hD10 : (D : ℝ) ^ (10 : ℕ) = Real.rpow (D : ℝ) (10 : ℝ) :=
    (Real.rpow_natCast (D : ℝ) 10).symm
  rw [hD10]
  have hpow :
      Real.rpow (Real.rpow (D : ℝ) (10 : ℝ)) ((1 : ℝ) / 64) =
        Real.rpow (D : ℝ) ((5 : ℝ) / 32) := by
    have hmul :=
      (Real.rpow_mul (by positivity : 0 ≤ (D : ℝ)) (10 : ℝ) ((1 : ℝ) / 64)).symm
    calc
      Real.rpow (Real.rpow (D : ℝ) (10 : ℝ)) ((1 : ℝ) / 64)
          = Real.rpow (D : ℝ) (10 * ((1 : ℝ) / 64)) := hmul
      _ = Real.rpow (D : ℝ) ((5 : ℝ) / 32) := by norm_num
  rw [hpow]
  have hquot2 :
      Real.rpow ((1 : ℝ) / (F : ℝ)) ((1 : ℝ) / 64) =
        Real.rpow (1 : ℝ) ((1 : ℝ) / 64) / Real.rpow (F : ℝ) ((1 : ℝ) / 64) := by
    exact Real.div_rpow (by positivity) (by positivity) _
  rw [hquot2]
  simp [div_eq_mul_inv]

/-- Algebra for the §9.2 middle decoding term:
`(D^6/F)^(1/32) = D^(5/32) * (D/F)^(1/32)`. -/
theorem theorem14_dimensionDecodingRatio_eq (D F : ℕ) (hD : 0 < D) :
    Real.rpow (((D ^ (6 : ℕ) : ℕ) : ℝ) / (F : ℝ)) ((1 : ℝ) / 32) =
      Real.rpow (D : ℝ) ((5 : ℝ) / 32) *
        Real.rpow ((D : ℝ) / (F : ℝ)) ((1 : ℝ) / 32) := by
  have hDreal : 0 < (D : ℝ) := by
    exact_mod_cast hD
  have hquot :
      Real.rpow (((D ^ (6 : ℕ) : ℕ) : ℝ) / (F : ℝ)) ((1 : ℝ) / 32) =
        Real.rpow (((D ^ (6 : ℕ) : ℕ) : ℝ)) ((1 : ℝ) / 32) /
          Real.rpow (F : ℝ) ((1 : ℝ) / 32) := by
    exact Real.div_rpow (by positivity) (by positivity) _
  rw [hquot]
  have hcast : (((D ^ (6 : ℕ) : ℕ) : ℝ)) = (D : ℝ) ^ (6 : ℕ) := by
    norm_num
  rw [hcast]
  have hD6 : (D : ℝ) ^ (6 : ℕ) = Real.rpow (D : ℝ) (6 : ℝ) :=
    (Real.rpow_natCast (D : ℝ) 6).symm
  rw [hD6]
  have hpow :
      Real.rpow (Real.rpow (D : ℝ) (6 : ℝ)) ((1 : ℝ) / 32) =
        Real.rpow (D : ℝ) ((3 : ℝ) / 16) := by
    have hmul :=
      (Real.rpow_mul (le_of_lt hDreal) (6 : ℝ) ((1 : ℝ) / 32)).symm
    calc
      Real.rpow (Real.rpow (D : ℝ) (6 : ℝ)) ((1 : ℝ) / 32)
          = Real.rpow (D : ℝ) (6 * ((1 : ℝ) / 32)) := hmul
      _ = Real.rpow (D : ℝ) ((3 : ℝ) / 16) := by norm_num
  rw [hpow]
  have hquot2 :
      Real.rpow ((D : ℝ) / (F : ℝ)) ((1 : ℝ) / 32) =
        Real.rpow (D : ℝ) ((1 : ℝ) / 32) / Real.rpow (F : ℝ) ((1 : ℝ) / 32) := by
    exact Real.div_rpow (le_of_lt hDreal) (by positivity) _
  rw [hquot2]
  have hsplit :
      Real.rpow (D : ℝ) ((3 : ℝ) / 16) =
        Real.rpow (D : ℝ) ((5 : ℝ) / 32) * Real.rpow (D : ℝ) ((1 : ℝ) / 32) := by
    rw [show ((3 : ℝ) / 16) = (5 : ℝ) / 32 + (1 : ℝ) / 32 by norm_num]
    exact Real.rpow_add hDreal ((5 : ℝ) / 32) ((1 : ℝ) / 32)
  rw [hsplit]
  ring

/-- The §9.2 middle subfield term: if `m ≤ D` and `F` is at least the field budget with
numerator `D^10`, then `((2C)·m^(5/32)·(1/F)^(1/64))^c ≤ ε`. -/
theorem theorem14_dimensionSubfieldBudget_rpow_le
    {ε C c : ℝ} (hε : 0 < ε) (hC : 0 < C) (hc : 0 < c)
    {m D F : ℕ} (hmD : m ≤ D) (hD : 0 < D)
    (hF : theorem14ScaledFieldRealRpowBudgetMin ε (Real.rpow (2 * C) c)
        (((1 : ℝ) / 64) * c) (D ^ (10 : ℕ)) ≤ F) :
    Real.rpow
      ((2 * C) * Real.rpow (m : ℝ) ((5 : ℝ) / 32) *
        Real.rpow ((1 : ℝ) / (F : ℝ)) ((1 : ℝ) / 64)) c ≤ ε := by
  have hscale_pos : 0 < 2 * C := mul_pos (by norm_num) hC
  have hscale_nonneg : 0 ≤ 2 * C := le_of_lt hscale_pos
  have hbig := theorem14_scaledFieldMulRpowBudget_rpow_le hε hscale_pos
    (by norm_num : (0 : ℝ) < (1 / 64)) hc (Nat.pow_pos hD) hF
  have hmPow_le :
      Real.rpow (m : ℝ) ((5 : ℝ) / 32) ≤ Real.rpow (D : ℝ) ((5 : ℝ) / 32) := by
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hmD) (by norm_num)
  have hbase_le :
      (2 * C) * Real.rpow (m : ℝ) ((5 : ℝ) / 32) *
          Real.rpow ((1 : ℝ) / (F : ℝ)) ((1 : ℝ) / 64) ≤
        (2 * C) * Real.rpow (((D ^ (10 : ℕ) : ℕ) : ℝ) / (F : ℝ)) ((1 : ℝ) / 64) := by
    calc
      (2 * C) * Real.rpow (m : ℝ) ((5 : ℝ) / 32) *
          Real.rpow ((1 : ℝ) / (F : ℝ)) ((1 : ℝ) / 64)
          ≤ (2 * C) * Real.rpow (D : ℝ) ((5 : ℝ) / 32) *
              Real.rpow ((1 : ℝ) / (F : ℝ)) ((1 : ℝ) / 64) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmPow_le hscale_nonneg)
              (Real.rpow_nonneg (by positivity) _)
      _ = (2 * C) * Real.rpow (((D ^ (10 : ℕ) : ℕ) : ℝ) / (F : ℝ)) ((1 : ℝ) / 64) := by
            rw [theorem14_dimensionSubfieldRatio_eq D F]
            ring
  have hbase_nonneg :
      0 ≤ (2 * C) * Real.rpow (m : ℝ) ((5 : ℝ) / 32) *
        Real.rpow ((1 : ℝ) / (F : ℝ)) ((1 : ℝ) / 64) :=
    mul_nonneg (mul_nonneg hscale_nonneg (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg (by positivity) _)
  exact (Real.rpow_le_rpow hbase_nonneg hbase_le (le_of_lt hc)).trans hbig

/-- The §9.2 middle decoding term: if `m, d ≤ D` and `F` is at least the field budget with
numerator `D^6`, then `((2C)·m^(5/32)·(d/F)^(1/32))^c ≤ ε`. -/
theorem theorem14_dimensionDecodingBudget_rpow_le
    {ε C c : ℝ} (hε : 0 < ε) (hC : 0 < C) (hc : 0 < c)
    {m d D F : ℕ} (hmD : m ≤ D) (hdD : d ≤ D) (hD : 0 < D)
    (hF : theorem14ScaledFieldRealRpowBudgetMin ε (Real.rpow (2 * C) c)
        (((1 : ℝ) / 32) * c) (D ^ (6 : ℕ)) ≤ F) :
    Real.rpow
      ((2 * C) * Real.rpow (m : ℝ) ((5 : ℝ) / 32) *
        Real.rpow ((d : ℝ) / (F : ℝ)) ((1 : ℝ) / 32)) c ≤ ε := by
  have hscale_pos : 0 < 2 * C := mul_pos (by norm_num) hC
  have hscale_nonneg : 0 ≤ 2 * C := le_of_lt hscale_pos
  have hbig := theorem14_scaledFieldMulRpowBudget_rpow_le hε hscale_pos
    (by norm_num : (0 : ℝ) < (1 / 32)) hc (Nat.pow_pos hD) hF
  have hmPow_le :
      Real.rpow (m : ℝ) ((5 : ℝ) / 32) ≤ Real.rpow (D : ℝ) ((5 : ℝ) / 32) := by
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hmD) (by norm_num)
  have hratio_le : (d : ℝ) / (F : ℝ) ≤ (D : ℝ) / (F : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hdD) (by positivity)
  have hratio_nonneg : 0 ≤ (d : ℝ) / (F : ℝ) := by
    positivity
  have hratioPow_le :
      Real.rpow ((d : ℝ) / (F : ℝ)) ((1 : ℝ) / 32) ≤
        Real.rpow ((D : ℝ) / (F : ℝ)) ((1 : ℝ) / 32) :=
    Real.rpow_le_rpow hratio_nonneg hratio_le (by norm_num)
  have hbase_le :
      (2 * C) * Real.rpow (m : ℝ) ((5 : ℝ) / 32) *
          Real.rpow ((d : ℝ) / (F : ℝ)) ((1 : ℝ) / 32) ≤
        (2 * C) * Real.rpow (((D ^ (6 : ℕ) : ℕ) : ℝ) / (F : ℝ)) ((1 : ℝ) / 32) := by
    calc
      (2 * C) * Real.rpow (m : ℝ) ((5 : ℝ) / 32) *
          Real.rpow ((d : ℝ) / (F : ℝ)) ((1 : ℝ) / 32)
          ≤ (2 * C) * Real.rpow (D : ℝ) ((5 : ℝ) / 32) *
              Real.rpow ((d : ℝ) / (F : ℝ)) ((1 : ℝ) / 32) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmPow_le hscale_nonneg)
              (Real.rpow_nonneg hratio_nonneg _)
      _ ≤ (2 * C) * Real.rpow (D : ℝ) ((5 : ℝ) / 32) *
              Real.rpow ((D : ℝ) / (F : ℝ)) ((1 : ℝ) / 32) := by
            exact mul_le_mul_of_nonneg_left hratioPow_le
              (mul_nonneg hscale_nonneg (Real.rpow_nonneg (by positivity) _))
      _ = (2 * C) * Real.rpow (((D ^ (6 : ℕ) : ℕ) : ℝ) / (F : ℝ)) ((1 : ℝ) / 32) := by
            rw [theorem14_dimensionDecodingRatio_eq D F hD]
            ring
  have hbase_nonneg :
      0 ≤ (2 * C) * Real.rpow (m : ℝ) ((5 : ℝ) / 32) *
        Real.rpow ((d : ℝ) / (F : ℝ)) ((1 : ℝ) / 32) :=
    mul_nonneg (mul_nonneg hscale_nonneg (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg hratio_nonneg _)
  exact (Real.rpow_le_rpow hbase_nonneg hbase_le (le_of_lt hc)).trans hbig

/-- The middle §9.2 term: if `F` is at least both field budgets (numerators `D^10` and `D^6`),
then `(C · m^(5/32) · ((1/F)^(1/64) + (d/F)^(1/32)))^c ≤ ε`. -/
theorem theorem14_outerRMRRDimensionBranchBudget_rpow_le
    {ε C c : ℝ} (hε : 0 < ε) (hC : 0 < C) (hc : 0 < c)
    {m d D F : ℕ} (hmD : m ≤ D) (hdD : d ≤ D) (hD : 0 < D)
    (hSubfield : theorem14ScaledFieldRealRpowBudgetMin ε (Real.rpow (2 * C) c)
        (((1 : ℝ) / 64) * c) (D ^ (10 : ℕ)) ≤ F)
    (hDecoding : theorem14ScaledFieldRealRpowBudgetMin ε (Real.rpow (2 * C) c)
        (((1 : ℝ) / 32) * c) (D ^ (6 : ℕ)) ≤ F) :
    Real.rpow
      (C * Real.rpow (m : ℝ) ((5 : ℝ) / 32) *
        (Real.rpow ((1 : ℝ) / (F : ℝ)) ((1 : ℝ) / 64) +
          Real.rpow ((d : ℝ) / (F : ℝ)) ((1 : ℝ) / 32))) c ≤ ε := by
  let x : ℝ := Real.rpow ((1 : ℝ) / (F : ℝ)) ((1 : ℝ) / 64)
  let y : ℝ := Real.rpow ((d : ℝ) / (F : ℝ)) ((1 : ℝ) / 32)
  let dim : ℝ := Real.rpow (m : ℝ) ((5 : ℝ) / 32)
  have hx_nonneg : 0 ≤ x := by
    dsimp [x]
    exact Real.rpow_nonneg (by positivity) _
  have hy_nonneg : 0 ≤ y := by
    dsimp [y]
    exact Real.rpow_nonneg (by positivity) _
  have hdim_nonneg : 0 ≤ dim := by
    dsimp [dim]
    exact Real.rpow_nonneg (by positivity) _
  have hleft_nonneg : 0 ≤ C * dim * (x + y) :=
    mul_nonneg (mul_nonneg (le_of_lt hC) hdim_nonneg) (add_nonneg hx_nonneg hy_nonneg)
  by_cases hxy : x ≤ y
  · have hsum : x + y ≤ 2 * y := by
      linarith
    have hbase_le : C * dim * (x + y) ≤ (2 * C) * dim * y := by
      calc
        C * dim * (x + y) ≤ C * dim * (2 * y) := by
          exact mul_le_mul_of_nonneg_left hsum (mul_nonneg (le_of_lt hC) hdim_nonneg)
        _ = (2 * C) * dim * y := by ring
    have hsmall :=
      theorem14_dimensionDecodingBudget_rpow_le hε hC hc hmD hdD hD hDecoding
    refine le_trans ?_ hsmall
    apply Real.rpow_le_rpow hleft_nonneg hbase_le (le_of_lt hc)
  · have hyx : y ≤ x := le_of_not_ge hxy
    have hsum : x + y ≤ 2 * x := by
      linarith
    have hbase_le : C * dim * (x + y) ≤ (2 * C) * dim * x := by
      calc
        C * dim * (x + y) ≤ C * dim * (2 * x) := by
          exact mul_le_mul_of_nonneg_left hsum (mul_nonneg (le_of_lt hC) hdim_nonneg)
        _ = (2 * C) * dim * x := by ring
    have hsmall :=
      theorem14_dimensionSubfieldBudget_rpow_le hε hC hc hmD hD hSubfield
    refine le_trans ?_ hsmall
    apply Real.rpow_le_rpow hleft_nonneg hbase_le (le_of_lt hc)

/-- The §9.1 middle term: `(C · m^(5/32) · ((1/|K|)^(1/64) + (d/|F|)^(1/32)))^c ≤ ε`, given
that the subfield size `|K|` is at least the budget with numerator `M^10` and the field size `|F|`
at least the budget with numerator `D^6`.

This is the analogue of `theorem14_outerRMRRDimensionBranchBudget_rpow_le` in which the subfield
summand uses the subfield cardinality `|K|` while the decoding summand uses the full field
cardinality `|F|`. -/
theorem theorem14_outerRMRRMixedDimensionBranchBudget_rpow_le
    {ε C c : ℝ} (hε : 0 < ε) (hC : 0 < C) (hc : 0 < c)
    {m d M D K F : ℕ} (hmM : m ≤ M) (hmD : m ≤ D) (hdD : d ≤ D)
    (hM : 0 < M) (hD : 0 < D)
    (hSubfield : theorem14ScaledFieldRealRpowBudgetMin ε (Real.rpow (2 * C) c)
        (((1 : ℝ) / 64) * c) (M ^ (10 : ℕ)) ≤ K)
    (hDecoding : theorem14ScaledFieldRealRpowBudgetMin ε (Real.rpow (2 * C) c)
        (((1 : ℝ) / 32) * c) (D ^ (6 : ℕ)) ≤ F) :
    Real.rpow
      (C * Real.rpow (m : ℝ) ((5 : ℝ) / 32) *
        (Real.rpow ((1 : ℝ) / (K : ℝ)) ((1 : ℝ) / 64) +
          Real.rpow ((d : ℝ) / (F : ℝ)) ((1 : ℝ) / 32))) c ≤ ε := by
  let x : ℝ := Real.rpow ((1 : ℝ) / (K : ℝ)) ((1 : ℝ) / 64)
  let y : ℝ := Real.rpow ((d : ℝ) / (F : ℝ)) ((1 : ℝ) / 32)
  let dim : ℝ := Real.rpow (m : ℝ) ((5 : ℝ) / 32)
  have hx_nonneg : 0 ≤ x := by
    dsimp [x]
    exact Real.rpow_nonneg (by positivity) _
  have hy_nonneg : 0 ≤ y := by
    dsimp [y]
    exact Real.rpow_nonneg (by positivity) _
  have hdim_nonneg : 0 ≤ dim := by
    dsimp [dim]
    exact Real.rpow_nonneg (by positivity) _
  have hleft_nonneg : 0 ≤ C * dim * (x + y) :=
    mul_nonneg (mul_nonneg (le_of_lt hC) hdim_nonneg) (add_nonneg hx_nonneg hy_nonneg)
  by_cases hxy : x ≤ y
  · have hsum : x + y ≤ 2 * y := by
      linarith
    have hbase_le : C * dim * (x + y) ≤ (2 * C) * dim * y := by
      calc
        C * dim * (x + y) ≤ C * dim * (2 * y) := by
          exact mul_le_mul_of_nonneg_left hsum (mul_nonneg (le_of_lt hC) hdim_nonneg)
        _ = (2 * C) * dim * y := by ring
    have hsmall :=
      theorem14_dimensionDecodingBudget_rpow_le hε hC hc hmD hdD hD hDecoding
    refine le_trans ?_ hsmall
    apply Real.rpow_le_rpow hleft_nonneg hbase_le (le_of_lt hc)
  · have hyx : y ≤ x := le_of_not_ge hxy
    have hsum : x + y ≤ 2 * x := by
      linarith
    have hbase_le : C * dim * (x + y) ≤ (2 * C) * dim * x := by
      calc
        C * dim * (x + y) ≤ C * dim * (2 * x) := by
          exact mul_le_mul_of_nonneg_left hsum (mul_nonneg (le_of_lt hC) hdim_nonneg)
        _ = (2 * C) * dim * x := by ring
    have hsmall :=
      theorem14_dimensionSubfieldBudget_rpow_le hε hC hc hmM hM hSubfield
    refine le_trans ?_ hsmall
    apply Real.rpow_le_rpow hleft_nonneg hbase_le (le_of_lt hc)

/-- Algebra for the §9.1 absorption decoding term with separate dimension `m` and decoding
degree `d`: `((m^5·d)/F)^(1/32) = m^(5/32) · (d/F)^(1/32)`.  This keeps the field floor at the
almost-linear `m^5·d` (here `m = gridDim` is polylog and `d = d'`) rather than the larger
`D^6 = max(m,d)^6 ≈ d'^6`. -/
theorem theorem14_dimensionDecodingMulRatio_eq (m d F : ℕ) :
    Real.rpow (((m ^ 5 * d : ℕ) : ℝ) / (F : ℝ)) ((1 : ℝ) / 32) =
      Real.rpow (m : ℝ) ((5 : ℝ) / 32) *
        Real.rpow ((d : ℝ) / (F : ℝ)) ((1 : ℝ) / 32) := by
  have hcast : ((m ^ 5 * d : ℕ) : ℝ) = (m : ℝ) ^ (5 : ℕ) * (d : ℝ) := by push_cast; ring
  rw [hcast]
  have hstep1 :
      Real.rpow ((m : ℝ) ^ (5 : ℕ) * (d : ℝ) / (F : ℝ)) ((1 : ℝ) / 32) =
        Real.rpow ((m : ℝ) ^ (5 : ℕ)) ((1 : ℝ) / 32) *
          Real.rpow ((d : ℝ) / (F : ℝ)) ((1 : ℝ) / 32) := by
    rw [mul_div_assoc]
    exact Real.mul_rpow (by positivity) (by positivity)
  rw [hstep1]
  congr 1
  have hm5 : (m : ℝ) ^ (5 : ℕ) = Real.rpow (m : ℝ) (5 : ℝ) :=
    (Real.rpow_natCast (m : ℝ) 5).symm
  rw [hm5]
  have hmul := (Real.rpow_mul (by positivity : (0 : ℝ) ≤ (m : ℝ)) (5 : ℝ) ((1 : ℝ) / 32)).symm
  calc
    Real.rpow (Real.rpow (m : ℝ) (5 : ℝ)) ((1 : ℝ) / 32)
        = Real.rpow (m : ℝ) (5 * ((1 : ℝ) / 32)) := hmul
    _ = Real.rpow (m : ℝ) ((5 : ℝ) / 32) := by norm_num

/-- The §9.1 absorption decoding term: if `F` is at least the field budget with numerator
`m^5·d`, then `((2C)·m^(5/32)·(d/F)^(1/32))^c ≤ ε`. -/
theorem theorem14_dimensionDecodingMulBudget_rpow_le
    {ε C c : ℝ} (hε : 0 < ε) (hC : 0 < C) (hc : 0 < c)
    {m d F : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hF : theorem14ScaledFieldRealRpowBudgetMin ε (Real.rpow (2 * C) c)
        (((1 : ℝ) / 32) * c) (m ^ 5 * d) ≤ F) :
    Real.rpow
      ((2 * C) * Real.rpow (m : ℝ) ((5 : ℝ) / 32) *
        Real.rpow ((d : ℝ) / (F : ℝ)) ((1 : ℝ) / 32)) c ≤ ε := by
  have hscale_pos : 0 < 2 * C := mul_pos (by norm_num) hC
  have hnum : 0 < m ^ 5 * d := Nat.mul_pos (pow_pos hm 5) hd
  have hbig := theorem14_scaledFieldMulRpowBudget_rpow_le hε hscale_pos
    (by norm_num : (0 : ℝ) < (1 / 32)) hc hnum hF
  -- `(2C)·m^{5/32}·(d/F)^{1/32} = (2C)·((m^5·d)/F)^{1/32}`.
  have heq :
      (2 * C) * Real.rpow (m : ℝ) ((5 : ℝ) / 32) *
          Real.rpow ((d : ℝ) / (F : ℝ)) ((1 : ℝ) / 32) =
        (2 * C) * Real.rpow (((m ^ 5 * d : ℕ) : ℝ) / (F : ℝ)) ((1 : ℝ) / 32) := by
    rw [theorem14_dimensionDecodingMulRatio_eq m d F]; ring
  rw [heq]
  exact hbig

/-- The §9.1 absorption term `(C · m^(5/32) · ((1/K)^(1/64) + (d/F)^(1/32)))^c ≤ ε`, given that
`K` is at least the budget with numerator `M^10` (for `m ≤ M`) and `F` at least the budget with the
almost-linear numerator `m^5·d` (instead of `D^6`). This is the analogue of
`theorem14_outerRMRRMixedDimensionBranchBudget_rpow_le` with separate dimension and decoding
numerators. -/
theorem theorem14_outerRMRRMixedDimensionMulBranchBudget_rpow_le
    {ε C c : ℝ} (hε : 0 < ε) (hC : 0 < C) (hc : 0 < c)
    {m d M K F : ℕ} (hmM : m ≤ M) (hm : 0 < m) (hd : 0 < d) (hM : 0 < M)
    (hSubfield : theorem14ScaledFieldRealRpowBudgetMin ε (Real.rpow (2 * C) c)
        (((1 : ℝ) / 64) * c) (M ^ (10 : ℕ)) ≤ K)
    (hDecoding : theorem14ScaledFieldRealRpowBudgetMin ε (Real.rpow (2 * C) c)
        (((1 : ℝ) / 32) * c) (m ^ 5 * d) ≤ F) :
    Real.rpow
      (C * Real.rpow (m : ℝ) ((5 : ℝ) / 32) *
        (Real.rpow ((1 : ℝ) / (K : ℝ)) ((1 : ℝ) / 64) +
          Real.rpow ((d : ℝ) / (F : ℝ)) ((1 : ℝ) / 32))) c ≤ ε := by
  let x : ℝ := Real.rpow ((1 : ℝ) / (K : ℝ)) ((1 : ℝ) / 64)
  let y : ℝ := Real.rpow ((d : ℝ) / (F : ℝ)) ((1 : ℝ) / 32)
  let dim : ℝ := Real.rpow (m : ℝ) ((5 : ℝ) / 32)
  have hx_nonneg : 0 ≤ x := by dsimp [x]; exact Real.rpow_nonneg (by positivity) _
  have hy_nonneg : 0 ≤ y := by dsimp [y]; exact Real.rpow_nonneg (by positivity) _
  have hdim_nonneg : 0 ≤ dim := by dsimp [dim]; exact Real.rpow_nonneg (by positivity) _
  have hleft_nonneg : 0 ≤ C * dim * (x + y) :=
    mul_nonneg (mul_nonneg (le_of_lt hC) hdim_nonneg) (add_nonneg hx_nonneg hy_nonneg)
  by_cases hxy : x ≤ y
  · have hsum : x + y ≤ 2 * y := by linarith
    have hbase_le : C * dim * (x + y) ≤ (2 * C) * dim * y := by
      calc
        C * dim * (x + y) ≤ C * dim * (2 * y) :=
          mul_le_mul_of_nonneg_left hsum (mul_nonneg (le_of_lt hC) hdim_nonneg)
        _ = (2 * C) * dim * y := by ring
    have hsmall :=
      theorem14_dimensionDecodingMulBudget_rpow_le hε hC hc hm hd hDecoding
    refine le_trans ?_ hsmall
    apply Real.rpow_le_rpow hleft_nonneg hbase_le (le_of_lt hc)
  · have hyx : y ≤ x := le_of_not_ge hxy
    have hsum : x + y ≤ 2 * x := by linarith
    have hbase_le : C * dim * (x + y) ≤ (2 * C) * dim * x := by
      calc
        C * dim * (x + y) ≤ C * dim * (2 * x) :=
          mul_le_mul_of_nonneg_left hsum (mul_nonneg (le_of_lt hC) hdim_nonneg)
        _ = (2 * C) * dim * x := by ring
    have hsmall :=
      theorem14_dimensionSubfieldBudget_rpow_le hε hC hc hmM hM hSubfield
    refine le_trans ?_ hsmall
    apply Real.rpow_le_rpow hleft_nonneg hbase_le (le_of_lt hc)

/-- Absorb the explicit §16 outer factor `8`: if `δ^(1/(33·787))` is small enough
after dividing the target error by `8^(1/(33·787))`, then
`((8δ)^(1/33))^(1/787)` is at most the original target error. -/
theorem theorem14_section16OuterAbsorptionBudget_rpow_le
    {ε δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall :
      Real.rpow δ (((1 : ℝ) / 33) * ((1 : ℝ) / 787)) ≤
        ε / Real.rpow 8 (((1 : ℝ) / 33) * ((1 : ℝ) / 787))) :
    Real.rpow (Real.rpow (8 * δ) ((1 : ℝ) / 33)) ((1 : ℝ) / 787) ≤ ε := by
  let c : ℝ := ((1 : ℝ) / 33) * ((1 : ℝ) / 787)
  have hc_pos : 0 < c := by
    dsimp [c]
    norm_num
  have hscale_pos : 0 < Real.rpow 8 c :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hbase_nonneg : 0 ≤ 8 * δ :=
    mul_nonneg (by norm_num) hδ
  have hpowpow :
      Real.rpow (Real.rpow (8 * δ) ((1 : ℝ) / 33)) ((1 : ℝ) / 787) =
        Real.rpow (8 * δ) c := by
    calc
      Real.rpow (Real.rpow (8 * δ) ((1 : ℝ) / 33)) ((1 : ℝ) / 787)
          = Real.rpow (8 * δ) (((1 : ℝ) / 33) * ((1 : ℝ) / 787)) :=
            (Real.rpow_mul hbase_nonneg ((1 : ℝ) / 33) ((1 : ℝ) / 787)).symm
      _ = Real.rpow (8 * δ) c := by rfl
  calc
    Real.rpow (Real.rpow (8 * δ) ((1 : ℝ) / 33)) ((1 : ℝ) / 787)
        = Real.rpow (8 * δ) c := hpowpow
    _ = Real.rpow (8 : ℝ) c * Real.rpow δ c :=
          Real.mul_rpow (by norm_num) hδ
    _ ≤ Real.rpow (8 : ℝ) c * (ε / Real.rpow 8 c) :=
          mul_le_mul_of_nonneg_left hsmall (le_of_lt hscale_pos)
    _ = ε := by
          rw [mul_div_cancel₀]
          exact ne_of_gt hscale_pos

/-- The §16 field-distance term in the error bound of Theorem 14:
`((4 * sqrt(d / |F|))^(1 / 16))^(1 / 787) ≤ ε` whenever `d ≤ D` and
`|F| ≥ theorem14ScaledFieldRealRpowBudgetMin ε 4 (1/(32·787)) D` (essentially
`D · (4 / ε)^(32·787)`). -/
theorem theorem14_section16DistanceBudget_rpow_le
    {ε : ℝ} (hε : 0 < ε) {d D F : ℕ}
    (hd : 0 < d) (hdD : d ≤ D)
    (hF : theorem14ScaledFieldRealRpowBudgetMin ε 4 ((1 : ℝ) / (32 * 787)) D ≤ F) :
    Real.rpow
        (Real.rpow (4 * Real.sqrt ((d : ℝ) / (F : ℝ))) ((1 : ℝ) / 16))
        ((1 : ℝ) / 787) ≤ ε := by
  let x : ℝ := (d : ℝ) / (F : ℝ)
  let X : ℝ := (D : ℝ) / (F : ℝ)
  let eRoot : ℝ := (1 : ℝ) / (16 * 787)
  let eDist : ℝ := (1 : ℝ) / (32 * 787)
  have heRoot_le_one : eRoot ≤ 1 := by
    dsimp [eRoot]
    norm_num
  have heDist_pos : 0 < eDist := by
    dsimp [eDist]
    norm_num
  have hDpos : 0 < D := lt_of_lt_of_le hd hdD
  have hX :
      Real.rpow X eDist ≤ ε / 4 :=
    theorem14_scaledFieldRealBudget_rpow_le hε (by norm_num) heDist_pos hDpos hF
  have hx_nonneg : 0 ≤ x := by
    dsimp [x]
    positivity
  have hx_le_X : x ≤ X := by
    dsimp [x, X]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hdD) (by positivity)
  have hx :
      Real.rpow x eDist ≤ ε / 4 :=
    le_trans (Real.rpow_le_rpow hx_nonneg hx_le_X (le_of_lt heDist_pos)) hX
  have hbase_nonneg : 0 ≤ 4 * Real.sqrt x := by positivity
  have hpowpow :
      Real.rpow (Real.rpow (4 * Real.sqrt x) ((1 : ℝ) / 16)) ((1 : ℝ) / 787) =
        Real.rpow (4 * Real.sqrt x) eRoot := by
    calc
      Real.rpow (Real.rpow (4 * Real.sqrt x) ((1 : ℝ) / 16)) ((1 : ℝ) / 787)
          = Real.rpow (4 * Real.sqrt x) (((1 : ℝ) / 16) * ((1 : ℝ) / 787)) :=
            (Real.rpow_mul hbase_nonneg ((1 : ℝ) / 16) ((1 : ℝ) / 787)).symm
      _ = Real.rpow (4 * Real.sqrt x) eRoot := by
            congr 1
            dsimp [eRoot]
            norm_num
  have hsqrt :
      Real.rpow (Real.sqrt x) eRoot = Real.rpow x eDist := by
    rw [Real.sqrt_eq_rpow]
    change Real.rpow (Real.rpow x ((1 : ℝ) / 2)) eRoot = Real.rpow x eDist
    calc
      Real.rpow (Real.rpow x ((1 : ℝ) / 2)) eRoot =
          Real.rpow x (((1 : ℝ) / 2) * eRoot) :=
            (Real.rpow_mul hx_nonneg ((1 : ℝ) / 2) eRoot).symm
      _ = Real.rpow x eDist := by
            congr 1
            dsimp [eRoot, eDist]
            norm_num
  have hfactor :
      Real.rpow (4 : ℝ) eRoot ≤ 4 :=
    Real.rpow_le_self_of_one_le (by norm_num) heRoot_le_one
  calc
    Real.rpow
          (Real.rpow (4 * Real.sqrt ((d : ℝ) / (F : ℝ))) ((1 : ℝ) / 16))
          ((1 : ℝ) / 787)
        = Real.rpow (4 * Real.sqrt x) eRoot := by
          dsimp [x]
          exact hpowpow
    _ = Real.rpow (4 : ℝ) eRoot * Real.rpow (Real.sqrt x) eRoot := by
          exact Real.mul_rpow (by norm_num) (Real.sqrt_nonneg x)
    _ = Real.rpow (4 : ℝ) eRoot * Real.rpow x eDist := by rw [hsqrt]
    _ ≤ 4 * Real.rpow x eDist := by
          exact mul_le_mul_of_nonneg_right hfactor (Real.rpow_nonneg hx_nonneg eDist)
    _ ≤ 4 * (ε / 4) := by
          exact mul_le_mul_of_nonneg_left hx (by norm_num)
    _ = ε := by ring

/-- The constant `4·max(√2, (1/c)^{1-α})`, where `c` is the lower linear constant of `T`, that
bounds the two §18 inner error terms after the §9.4 bound on `δ_min` is raised to the exponent of
Lemma 18.1. It depends only on the profile. -/
noncomputable def theorem14InnerAbsorptionConstant (profile : RightDegreeReductionProfile) : ℝ :=
  4 * max (Real.sqrt 2)
    (Real.rpow (1 / profile.T_theta_linear.choose) (1 - profile.alpha))

theorem theorem14InnerAbsorptionConstant_pos (profile : RightDegreeReductionProfile) :
    0 < theorem14InnerAbsorptionConstant profile := by
  unfold theorem14InnerAbsorptionConstant
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hmax_pos :
      0 < max (Real.sqrt 2)
        (Real.rpow (1 / profile.T_theta_linear.choose) (1 - profile.alpha)) :=
    lt_of_lt_of_le hsqrt_pos (le_max_left _ _)
  positivity

theorem theorem14InnerAbsorptionConstant_one_le (profile : RightDegreeReductionProfile) :
    1 ≤ theorem14InnerAbsorptionConstant profile := by
  unfold theorem14InnerAbsorptionConstant
  have hsqrt_one : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.one_le_sqrt]
    norm_num
  have hmax_one :
      (1 : ℝ) ≤ max (Real.sqrt 2)
        (Real.rpow (1 / profile.T_theta_linear.choose) (1 - profile.alpha)) :=
    le_trans hsqrt_one (le_max_left _ _)
  simpa [show ((2 : ℝ) + 2) = 4 by norm_num] using four_mul_one_le hmax_one

/-- The exponent `(1 - α)/787` of `Δ` in the inner error terms, after the §18 exponent
`1/787`. -/
noncomputable def theorem14InnerDeltaExponent (profile : RightDegreeReductionProfile) : ℝ :=
  (1 - profile.alpha) * ((1 : ℝ) / 787)

/-- The constant `max(64^{1/16}, c^{-(1-α)/4})` of the §9.1 outer Reed–Muller right-reader
(RMRR) error term, where `c` is the lower linear constant of `T`; it depends only on the
profile. -/
noncomputable def theorem14OuterRMRRConst (profile : RightDegreeReductionProfile) : ℝ :=
  max (Real.rpow 64 (1 / 16))
    (Real.rpow (Classical.choose profile.T_theta_linear) (-((1 - profile.alpha) / 4)))

/-- The outer RMRR constant after applying the §18 exponent `1/787`. -/
noncomputable def theorem14OuterRMRRRpowConst (profile : RightDegreeReductionProfile) : ℝ :=
  Real.rpow (theorem14OuterRMRRConst profile) ((1 : ℝ) / 787)

/-- The exponent `((1 - α)/4)/787` of `Δ` in the outer RMRR error term after the §18
exponent `1/787`. -/
noncomputable def theorem14OuterRMRRDeltaExponent (profile : RightDegreeReductionProfile) : ℝ :=
  ((1 - profile.alpha) / 4) * ((1 : ℝ) / 787)

/-- The fixed §16 outer-absorption exponent `1/25971 = (1/33)·(1/787)`. -/
noncomputable def theorem14OuterAbsorptionExponent : ℝ := (1 : ℝ) / 25971

/-- The scale `8^{1/25971}` of the §16 outer-absorption term. -/
noncomputable def theorem14OuterAbsorptionScale : ℝ :=
  Real.rpow 8 theorem14OuterAbsorptionExponent

/-- The scale `theorem14OuterTargetScaleConstant^{1/787}` of the §18 target-threshold term. -/
noncomputable def theorem14OuterTargetScale : ℝ :=
  Real.rpow (theorem14OuterTargetScaleConstant : ℝ) ((1 : ℝ) / 787)

/-- The outer RMRR constant after applying the §16 absorption exponent. -/
noncomputable def theorem14OuterAbsorptionRMRRConst
    (profile : RightDegreeReductionProfile) : ℝ :=
  Real.rpow (theorem14OuterRMRRConst profile) theorem14OuterAbsorptionExponent

/-- The exponent `((1 - α)/4)·(1/25971)` of `Δ` in the outer-absorption term. -/
noncomputable def theorem14OuterAbsorptionDeltaExponent
    (profile : RightDegreeReductionProfile) : ℝ :=
  ((1 - profile.alpha) / 4) * theorem14OuterAbsorptionExponent

/-- The outer-absorption dimension constant `(2·theorem14OuterRMRRConst)^{1/25971}`, used in
the §9.6 subfield budgets. -/
noncomputable def theorem14OuterAbsorptionDimensionConst
    (profile : RightDegreeReductionProfile) : ℝ :=
  Real.rpow (2 * theorem14OuterRMRRConst profile) theorem14OuterAbsorptionExponent

/-- The outer-absorption subfield exponent `(1/64)·(1/25971)`. -/
noncomputable def theorem14OuterAbsorptionSubfieldExponent : ℝ :=
  ((1 : ℝ) / 64) * theorem14OuterAbsorptionExponent

/-- The coefficient `C` with `logNatSize (theorem14DeltaMinT14 family ε) ≤ C·errorLogScale ε`:
one plus the log-budget coefficients of the six `Δ` budgets whose maximum is `δ_min`. -/
noncomputable def theorem14DeltaMinLogConstant
    (profile : RightDegreeReductionProfile) : ℝ :=
  1
    + max 0 (theorem14LogBudgetConstant theorem14CodeAbsorptionConstant 1)
    + max 0
        (theorem14LogBudgetConstant
          (max (theorem14InnerAbsorptionConstant profile) 1)
          (theorem14InnerDeltaExponent profile)⁻¹)
    + max 0
        (theorem14LogBudgetConstant
          (max (theorem14OuterRMRRRpowConst profile) 1)
          (theorem14OuterRMRRDeltaExponent profile)⁻¹)
    + max 0
        (theorem14LogBudgetConstant
          (max (theorem14OuterRMRRRpowConst profile * theorem14OuterTargetScale) 1)
          (theorem14OuterRMRRDeltaExponent profile)⁻¹)
    + max 0
        (theorem14LogBudgetConstant
          (max (theorem14OuterAbsorptionRMRRConst profile * theorem14OuterAbsorptionScale) 1)
          (theorem14OuterAbsorptionDeltaExponent profile)⁻¹)
    + max 0
        (theorem14LogBudgetConstant
          (max
            (theorem14OuterAbsorptionRMRRConst profile *
              theorem14OuterTargetScale * theorem14OuterAbsorptionScale) 1)
          (theorem14OuterAbsorptionDeltaExponent profile)⁻¹)

/-- The coefficient of `errorLogScale ε` in the bound on
`logNatSize (theorem14SubfieldMinT14 family ε gridDim)`, the §9.6 maximum of four subfield
budgets; the additive `log` term coming from the numerator `gridDim^10` of the two scaled-field
budgets is not included. The four budgets are the reciprocal-code budget `⌈262144/ε⌉`, the inner
budget `⌈(innerConst/ε)^1⌉`, and the two §16 outer-absorption subfield budgets with numerator
`gridDim^10`. Built like `theorem14DeltaMinLogConstant`. -/
noncomputable def theorem14SubfieldMinLogConstant
    (profile : RightDegreeReductionProfile) : ℝ :=
  1
    + max 0 (theorem14LogBudgetConstant theorem14CodeAbsorptionConstant 1)
    + max 0
        (theorem14LogBudgetConstant
          (max (theorem14InnerAbsorptionConstant profile) 1) (1 : ℝ)⁻¹)
    + max 0
        (theorem14LogBudgetConstant
          (max (theorem14OuterAbsorptionDimensionConst profile *
            theorem14OuterAbsorptionScale) 1)
          theorem14OuterAbsorptionSubfieldExponent⁻¹)
    + max 0
        (theorem14LogBudgetConstant
          (max (theorem14OuterAbsorptionDimensionConst profile *
            theorem14OuterTargetScale * theorem14OuterAbsorptionScale) 1)
          theorem14OuterAbsorptionSubfieldExponent⁻¹)

theorem theorem14SubfieldMinLogConstant_nonneg (profile : RightDegreeReductionProfile) :
    0 ≤ theorem14SubfieldMinLogConstant profile := by
  unfold theorem14SubfieldMinLogConstant
  have h1 := le_max_left (0 : ℝ) (theorem14LogBudgetConstant theorem14CodeAbsorptionConstant 1)
  have h2 := le_max_left (0 : ℝ)
    (theorem14LogBudgetConstant (max (theorem14InnerAbsorptionConstant profile) 1) (1 : ℝ)⁻¹)
  have h3 := le_max_left (0 : ℝ)
    (theorem14LogBudgetConstant
      (max (theorem14OuterAbsorptionDimensionConst profile * theorem14OuterAbsorptionScale) 1)
      theorem14OuterAbsorptionSubfieldExponent⁻¹)
  have h4 := le_max_left (0 : ℝ)
    (theorem14LogBudgetConstant
      (max (theorem14OuterAbsorptionDimensionConst profile *
        theorem14OuterTargetScale * theorem14OuterAbsorptionScale) 1)
      theorem14OuterAbsorptionSubfieldExponent⁻¹)
  linarith

/-- The exponent `R`, depending only on the expander family, in the right-degree bound
`T(Δ)^3 ≤ errorPolyScale ε ^ R` of Theorem 14. -/
noncomputable def theorem14RightDegreeConstant (family : BipartiteExpanderFamily) : ℝ :=
  theorem14RightDegreeFromDeltaLogConstant family.toRightDegreeReductionProfile
    (theorem14Section96DeltaChoiceLogConstant family.toRightDegreeReductionProfile
      (theorem14DeltaMinLogConstant family.toRightDegreeReductionProfile))

theorem theorem14RightDegreeConstant_pos (family : BipartiteExpanderFamily) :
    0 < theorem14RightDegreeConstant family := by
  unfold theorem14RightDegreeConstant
  exact theorem14RightDegreeFromDeltaLogConstant_pos _ _

/-- The logarithmic constant, depending only on the expander family, in the right-alphabet bound
of Theorem 14. -/
noncomputable def theorem14RightAlphabetConstant (family : BipartiteExpanderFamily) : ℝ :=
  1
    + max 0 (Real.log (2 * 65 : ℝ) / Real.log 2)
    + max 0 (theorem14LogBudgetConstant 1 787)
    + max 0 (theorem14LogBudgetConstant theorem14CodeAbsorptionConstant 787)
    + max 0
        (theorem14LogBudgetConstant
          (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile)
          (((1 : ℝ) / 12) * ((1 : ℝ) / 787))⁻¹)

theorem theorem14RightAlphabetConstant_pos (family : BipartiteExpanderFamily) :
    0 < theorem14RightAlphabetConstant family := by
  unfold theorem14RightAlphabetConstant
  have h0a : 0 ≤ max 0 (Real.log (2 * 65 : ℝ) / Real.log 2) := le_max_left _ _
  have h0b : 0 ≤ max 0 (theorem14LogBudgetConstant 1 787) := le_max_left _ _
  have h0c :
      0 ≤ max 0 (theorem14LogBudgetConstant theorem14CodeAbsorptionConstant 787) :=
    le_max_left _ _
  have h0d :
      0 ≤ max 0
        (theorem14LogBudgetConstant
          (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile)
          (((1 : ℝ) / 12) * ((1 : ℝ) / 787))⁻¹) := le_max_left _ _
  linarith

/-- The exponent `3R + 1` (with `R = theorem14RightDegreeConstant family`) in the left-alphabet
bound of Theorem 14. -/
noncomputable def theorem14LeftAlphabetExponent (family : BipartiteExpanderFamily) : ℝ :=
  3 * theorem14RightDegreeConstant family + 1

theorem theorem14LeftAlphabetExponent_pos (family : BipartiteExpanderFamily) :
    0 < theorem14LeftAlphabetExponent family := by
  unfold theorem14LeftAlphabetExponent
  exact three_mul_add_one_pos (theorem14RightDegreeConstant_pos family)

theorem theorem14LeftAlphabetExponent_nonneg (family : BipartiteExpanderFamily) :
    0 ≤ theorem14LeftAlphabetExponent family :=
  le_of_lt (theorem14LeftAlphabetExponent_pos family)

/-- The constant `16·theorem14RightAlphabetConstant family·3^{3R+1}` in the left-alphabet bound of
Theorem 14. -/
noncomputable def theorem14LeftAlphabetConstant (family : BipartiteExpanderFamily) : ℝ :=
  16 * theorem14RightAlphabetConstant family *
    Real.rpow 3 (theorem14LeftAlphabetExponent family)

theorem theorem14LeftAlphabetConstant_pos (family : BipartiteExpanderFamily) :
    0 < theorem14LeftAlphabetConstant family := by
  unfold theorem14LeftAlphabetConstant
  exact mul_pos (mul_pos (by norm_num) (theorem14RightAlphabetConstant_pos family))
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _)

/-- The exponent `2R + 1` in the left-degree bound `2^(k · poly(1/ε))` of Theorem 14. -/
noncomputable def theorem14LeftDegreeExponent (family : BipartiteExpanderFamily) : ℝ :=
  2 * theorem14RightDegreeConstant family + 1

theorem theorem14LeftDegreeExponent_pos (family : BipartiteExpanderFamily) :
    0 < theorem14LeftDegreeExponent family := by
  unfold theorem14LeftDegreeExponent
  exact two_mul_add_one_pos (theorem14RightDegreeConstant_pos family)

theorem theorem14LeftDegreeExponent_nonneg (family : BipartiteExpanderFamily) :
    0 ≤ theorem14LeftDegreeExponent family :=
  le_of_lt (theorem14LeftDegreeExponent_pos family)

/-- The constant in the left-degree bound `2^(k · poly(1/ε))` of Theorem 14, depending only on
the expander family. -/
noncomputable def theorem14LeftDegreeConstant (family : BipartiteExpanderFamily) : ℝ :=
  1 + (2 * theorem14RightDegreeConstant family +
    6 * theorem14RightAlphabetConstant family) / Real.log 2

theorem theorem14LeftDegreeConstant_pos (family : BipartiteExpanderFamily) :
    0 < theorem14LeftDegreeConstant family := by
  unfold theorem14LeftDegreeConstant
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnum :
      0 < 2 * theorem14RightDegreeConstant family +
        6 * theorem14RightAlphabetConstant family := by
    exact positive_linear_combo_pos (theorem14RightDegreeConstant_pos family)
      (theorem14RightAlphabetConstant_pos family)
  have hdiv :
      0 < (2 * theorem14RightDegreeConstant family +
        6 * theorem14RightAlphabetConstant family) / Real.log 2 :=
    div_pos hnum hlog2
  linarith


end

end
end PCP.MRTwoQuery
