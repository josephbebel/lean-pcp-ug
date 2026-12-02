import PCP.MRTwoQuery.Theorem10.Statement
import PCP.MRTwoQuery.Section9.GridAsymptotics

/-!
# A scaled parameter range for Theorem 14

Theorem 14 of Moshkovitz–Raz (MR), *Two Query PCP with Sub-Constant Error*, is stated on the
parameter range `theorem14ParameterRange α n k ε`, which includes the error floor
`theorem14ErrorLowerBound α n = 1 / (logInputSize n) ^ α ≤ ε`. The proof of Theorem 14 uses this
floor only through the implication

  floor  ⇒  `1 / ε ≤ section96TupleScale α n`  ⇒  `errorLogScale ε ≤ C · loglog n`

(`section96_errorLog_le_loglog`, stated with a free exponent), which bounds `log (1/ε)` inside the
size bounds of the construction. None of the §9.4/§9.6 side conditions on the parameters (the
`hMD` window, `(32m)^8 ≤ |F|`, `D·(k+1) < |F| - k`, the lower bound on the inner prime) fails as `ε`
shrinks: each of them only forces a larger field, which costs size but not validity.

This module defines a range with a cap on the error scale in place of the floor on the error,
`errorLogScale ε ≤ (logInputSize n) ^ Bs` for a fixed `0 < Bs ≤ 1`, and proves that past a
threshold it contains the original range (`theorem14ParameterRange_le_scaled`). With `Bs < α` this
range allows errors `ε ≈ 2 ^ (-(log n) ^ Bs)` (the low-error regime of Theorem 5); the size factor
that then dominates is the subfield factor `|𝕂| ^ (2m)` with `|𝕂| ≥ p² ⌈(1/ε) ^ 1574⌉` and
`m ≍ (log n) ^ (1-α)`. The file also proves the comparisons `C · loglog n ≤ (log n) ^ Bs` past a
threshold, in base 2 and in the natural base.

The file defines the scaled range and relates it to the original one; it does not prove
Theorem 14 on the scaled range.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

open DHK

/--
The scaled §9.6 parameter range: `section96ParameterRange` with the error floor
`1 / (logInputSize n) ^ α ≤ ε` replaced by the cap `errorLogScale ε ≤ (logInputSize n) ^ Bs` on
the error scale. It asserts `2 ≤ n`, `1 ≤ k ≤ section96TupleScale α n`, `0 < ε < 1` and the cap.
-/
def section96ScaledParameterRange (α Bs : ℝ) (n k : ℕ) (ε : ℝ) : Prop :=
  2 ≤ n ∧
    1 ≤ k ∧
      (k : ℝ) ≤ section96TupleScale α n ∧
        0 < ε ∧ errorLogScale ε ≤ Real.rpow (PCP.logInputSize n) Bs ∧ ε < 1

/-- The scaled parameter range for Theorem 14; by definition equal to
`section96ScaledParameterRange`, as `theorem14ParameterRange` is to `section96ParameterRange`. -/
def theorem14ScaledParameterRange (α Bs : ℝ) (n k : ℕ) (ε : ℝ) : Prop :=
  section96ScaledParameterRange α Bs n k ε

theorem theorem14ScaledParameterRange_iff_section96ScaledParameterRange
    (α Bs : ℝ) (n k : ℕ) (ε : ℝ) :
    theorem14ScaledParameterRange α Bs n k ε ↔ section96ScaledParameterRange α Bs n k ε :=
  Iff.rfl

/-- `logInputSize n` is `logb 2 n` once `n ≥ 2`. -/
theorem theorem14lr_logInputSize_eq_logb {n : ℕ} (hn : 2 ≤ n) :
    PCP.logInputSize n = Real.logb 2 (n : ℝ) := by
  have hmax : Nat.max n 2 = n := Nat.max_eq_left hn
  show Real.log ((Nat.max n 2 : ℕ) : ℝ) / Real.log 2 = Real.logb 2 (n : ℝ)
  rw [hmax]
  rfl

/--
The threshold past which `C · loglog n ≤ (logb 2 n) ^ Bs`
(`theorem14lr_const_loglog_le_rpow_logb`): `section96RegimeThreshold` at the rescaled constant
`C / log 2`.
-/
def theorem14lrLoglogThreshold (C Bs : ℝ) : ℕ :=
  section96RegimeThreshold (C / Real.log 2) Bs

/--
`loglog n = o((log n) ^ Bs)`, in the concrete form the scaled range needs.  For any
`0 < Bs ≤ 1` and any nonnegative constant `C`, past `theorem14lrLoglogThreshold C Bs` we have
`C · loglog n ≤ (logb 2 n) ^ Bs`.

Derived from `section96_regime_loglog_le` at `M := C / log 2`: that gives
`(C / log 2) · loglog n + log 2 ≤ (logb 2 n) ^ Bs · log 2`, and multiplying by `log 2 > 0`
turns the additive `log 2` slack into the `(log 2) ^ 2` headroom that absorbs the rescaling.
-/
theorem theorem14lr_const_loglog_le_rpow_logb
    {C Bs : ℝ} {n : ℕ} (hBs0 : 0 < Bs) (hBs1 : Bs ≤ 1) (hC : 0 ≤ C)
    (hn : theorem14lrLoglogThreshold C Bs ≤ n) :
    C * Real.log (Real.log (n : ℝ)) ≤ Real.rpow (Real.logb 2 (n : ℝ)) Bs := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt_one : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hM : 0 ≤ C / Real.log 2 := div_nonneg hC hlog2.le
  have hbase := section96_regime_loglog_le (M := C / Real.log 2) (α := Bs) (n := n)
    hBs0 hBs1 hM hn
  set L : ℝ := Real.log (Real.log (n : ℝ)) with hL
  set S : ℝ := Real.rpow (Real.logb 2 (n : ℝ)) Bs with hS
  have hn1 : (1 : ℕ) ≤ n :=
    le_trans (le_trans (by norm_num) (section96RegimeThreshold_ge_65536
      (C / Real.log 2) Bs)) hn
  have hS0 : 0 ≤ S := by
    refine Real.rpow_nonneg (Real.logb_nonneg (by norm_num) ?_) Bs
    exact_mod_cast hn1
  -- Multiply the base inequality by `log 2 > 0`; the additive `log 2` slack becomes the
  -- `(log 2) ^ 2` headroom that pays for the rescaling by `1 / log 2`.
  have hprod := mul_le_mul_of_nonneg_right hbase hlog2.le
  have hCL : C / Real.log 2 * L * Real.log 2 = C * L := by
    field_simp
  have hkey : C * L ≤ (S - 1) * (Real.log 2 * Real.log 2) := by nlinarith [hprod, hCL]
  have ht0 : 0 < Real.log 2 * Real.log 2 := mul_pos hlog2 hlog2
  have ht1 : Real.log 2 * Real.log 2 < 1 := by nlinarith
  have hSt : S * (Real.log 2 * Real.log 2) ≤ S := by nlinarith [hS0, ht0, ht1]
  have hfin : (S - 1) * (Real.log 2 * Real.log 2) ≤ S := by nlinarith [hSt, ht0]
  linarith

/--
The scaled range contains the original one: for every `0 < Bs ≤ 1` there is a threshold `N` such
that for `n ≥ N`, `theorem14ParameterRange α n k ε` implies
`theorem14ScaledParameterRange α Bs n k ε`. Hence a proof of Theorem 14 on the scaled range would
extend `theorem14_bipartiteLDRC_construction` without weakening its statement.
-/
theorem theorem14ParameterRange_le_scaled
    {α Bs : ℝ} (hα0 : 0 < α) (hBs0 : 0 < Bs) (hBs1 : Bs ≤ 1) :
    ∃ N : ℕ, ∀ (n k : ℕ) (ε : ℝ), N ≤ n →
      theorem14ParameterRange α n k ε → theorem14ScaledParameterRange α Bs n k ε := by
  set C : ℝ := Real.log 3 + α * (1 - Real.log (Real.log 2)) with hC
  have hlog2_lt_one : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hloglog2_neg : Real.log (Real.log 2) < 0 :=
    Real.log_neg (Real.log_pos (by norm_num)) hlog2_lt_one
  have hC0 : 0 ≤ C := by
    have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    nlinarith
  refine ⟨max 16 (theorem14lrLoglogThreshold C Bs), fun n k ε hn hrange => ?_⟩
  obtain ⟨hn2, hk1, hkscale, hε0, hfloor, hε1⟩ := hrange
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hnthr : theorem14lrLoglogThreshold C Bs ≤ n := le_trans (le_max_right _ _) hn
  refine ⟨hn2, hk1, hkscale, hε0, ?_, hε1⟩
  -- Step 1: the floor gives `1 / ε ≤ section96TupleScale α n`.
  have hlogInput_pos : (0 : ℝ) < PCP.logInputSize n := by
    have hmax : Nat.max n 2 = n := Nat.max_eq_left hn2
    show 0 < Real.log ((Nat.max n 2 : ℕ) : ℝ) / Real.log 2
    rw [hmax]
    have hn1R : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    exact div_pos (Real.log_pos hn1R) (Real.log_pos (by norm_num))
  have hεS : 1 / ε ≤ section96TupleScale α n := by
    have hscale_pos : 0 < section96TupleScale α n := Real.rpow_pos_of_pos hlogInput_pos α
    have hfloor' : 1 / section96TupleScale α n ≤ ε := hfloor
    calc 1 / ε ≤ 1 / (1 / section96TupleScale α n) :=
          one_div_le_one_div_of_le (by positivity) hfloor'
      _ = section96TupleScale α n := one_div_one_div _
  -- Step 2: `errorLogScale ε ≤ C * loglog n`, then `≤ (logb 2 n) ^ Bs`.
  have hstep1 : errorLogScale ε ≤ C * Real.log (Real.log (n : ℝ)) :=
    section96_errorLog_le_loglog hα0 hn16 hε0 hεS
  have hstep2 := theorem14lr_const_loglog_le_rpow_logb (C := C) (Bs := Bs) hBs0 hBs1 hC0 hnthr
  rw [theorem14lr_logInputSize_eq_logb hn2]
  exact le_trans hstep1 hstep2

/-- The threshold for `theorem14lr_const_loglog_le_rpow_log`: `theorem14lrLoglogThreshold` at the
constant `C / (log 2) ^ Bs`. -/
noncomputable def theorem14lrLogThreshold (C Bs : ℝ) : ℕ :=
  theorem14lrLoglogThreshold (C / Real.rpow (Real.log 2) Bs) Bs

/--
`loglog n = o((log n) ^ Bs)` in the natural-log base: for `0 < Bs ≤ 1` and `C ≥ 0`, past
`theorem14lrLogThreshold C Bs` we have `C · loglog n ≤ (log n) ^ Bs`. This is
`theorem14lr_const_loglog_le_rpow_logb` with `(log n) ^ Bs` on the right instead of
`(logb 2 n) ^ Bs`. Since `logb 2 n = log n / log 2` and `log 2 < 1`, the `logb` form is the
weaker bound; rescaling the constant by `(log 2) ^ Bs` converts one into the other.

This form is needed in the low-error regime: the subfield and field-size bounds of §9.6 contain
`ε`-independent `loglog n` terms (from `log gridDim`) besides the `errorLogScale ε` terms, and both
must be bounded by multiples of `(log n) ^ Bs`.
-/
theorem theorem14lr_const_loglog_le_rpow_log
    {C Bs : ℝ} {n : ℕ} (hBs0 : 0 < Bs) (hBs1 : Bs ≤ 1) (hC : 0 ≤ C)
    (hn : theorem14lrLogThreshold C Bs ≤ n) :
    C * Real.log (Real.log (n : ℝ)) ≤ Real.rpow (Real.log (n : ℝ)) Bs := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hl2pow : (0 : ℝ) < Real.rpow (Real.log 2) Bs := Real.rpow_pos_of_pos hlog2 Bs
  have hC' : 0 ≤ C / Real.rpow (Real.log 2) Bs := div_nonneg hC hl2pow.le
  have hbase := theorem14lr_const_loglog_le_rpow_logb (C := C / Real.rpow (Real.log 2) Bs)
    (Bs := Bs) hBs0 hBs1 hC' hn
  have hn1 : (1 : ℕ) ≤ n :=
    le_trans (le_trans (by norm_num) (section96RegimeThreshold_ge_65536
      (C / Real.rpow (Real.log 2) Bs / Real.log 2) Bs)) hn
  have hL0 : (0 : ℝ) ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  -- `(logb 2 n) ^ Bs = (log n) ^ Bs / (log 2) ^ Bs`
  have hsplit : Real.rpow (Real.logb 2 (n : ℝ)) Bs
      = Real.rpow (Real.log (n : ℝ)) Bs / Real.rpow (Real.log 2) Bs := by
    show (Real.logb 2 (n : ℝ)) ^ Bs = (Real.log (n : ℝ)) ^ Bs / (Real.log 2) ^ Bs
    rw [show Real.logb 2 (n : ℝ) = Real.log (n : ℝ) / Real.log 2 from rfl,
      Real.div_rpow hL0 hlog2.le]
  rw [hsplit] at hbase
  -- multiply through by `(log 2) ^ Bs > 0`
  have hmul := mul_le_mul_of_nonneg_right hbase hl2pow.le
  have hsimpL : C / Real.rpow (Real.log 2) Bs * Real.log (Real.log (n : ℝ))
      * Real.rpow (Real.log 2) Bs = C * Real.log (Real.log (n : ℝ)) := by
    field_simp
  have hsimpR : Real.rpow (Real.log (n : ℝ)) Bs / Real.rpow (Real.log 2) Bs
      * Real.rpow (Real.log 2) Bs = Real.rpow (Real.log (n : ℝ)) Bs := by
    field_simp
  rw [hsimpL, hsimpR] at hmul
  exact hmul


/--
Base conversion for the cap of the scaled range: `section96ScaledParameterRange` bounds
`errorLogScale ε` by `(logInputSize n) ^ Bs = (logb 2 n) ^ Bs`, while the §9.6 size bounds are
stated with `(log n) ^ Bs`. For `n ≥ 2` the two differ by the constant factor `(log 2) ^ (-Bs)`:

  `(logInputSize n) ^ Bs = (log n) ^ Bs / (log 2) ^ Bs`.

The size lemmas take their coefficients (`KF`, `KK`, `Kd`) as parameters, so this factor goes
into those coefficients.
-/
theorem theorem14lr_rpow_logInputSize_eq {n : ℕ} (hn : 2 ≤ n) (Bs : ℝ) :
    Real.rpow (PCP.logInputSize n) Bs
      = Real.rpow (Real.log (n : ℝ)) Bs / Real.rpow (Real.log 2) Bs := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 : (0 : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [theorem14lr_logInputSize_eq_logb hn]
  show (Real.logb 2 (n : ℝ)) ^ Bs = (Real.log (n : ℝ)) ^ Bs / (Real.log 2) ^ Bs
  rw [show Real.logb 2 (n : ℝ) = Real.log (n : ℝ) / Real.log 2 from rfl,
    Real.div_rpow hL0 hlog2.le]

/--
The error bound of the scaled range in the natural-log base:
`errorLogScale ε ≤ (log 2) ^ (-Bs) · (log n) ^ Bs`. On the scaled range this replaces the
derivation of `section96_errorLog_le_loglog` from the error floor.
-/
theorem section96ScaledParameterRange_errorLogScale_le
    {α Bs : ℝ} {n k : ℕ} {ε : ℝ} (h : section96ScaledParameterRange α Bs n k ε) :
    errorLogScale ε ≤
      Real.rpow (Real.log 2) (-Bs) * Real.rpow (Real.log (n : ℝ)) Bs := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hl2pow : (0 : ℝ) < Real.rpow (Real.log 2) Bs := Real.rpow_pos_of_pos hlog2 Bs
  have hbound := h.2.2.2.2.1
  rw [theorem14lr_rpow_logInputSize_eq h.1 Bs] at hbound
  have hneg : Real.rpow (Real.log 2) (-Bs) = (Real.rpow (Real.log 2) Bs)⁻¹ :=
    Real.rpow_neg hlog2.le Bs
  rw [hneg]
  calc errorLogScale ε
      ≤ Real.rpow (Real.log (n : ℝ)) Bs / Real.rpow (Real.log 2) Bs := hbound
    _ = (Real.rpow (Real.log 2) Bs)⁻¹ * Real.rpow (Real.log (n : ℝ)) Bs := by
        rw [div_eq_inv_mul]


end

end
end PCP.MRTwoQuery
