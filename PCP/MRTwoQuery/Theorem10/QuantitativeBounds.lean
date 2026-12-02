import PCP.MRTwoQuery.Theorem10.ParameterChoice

/-!
# Size and alphabet bounds for Theorem 10 of Moshkovitz–Raz in the high-error regime

This file proves the quantitative bounds of the high-error case of Theorem 10 of Moshkovitz and
Raz (MR), "Two Query PCP with Sub-Constant Error", for the parameter choices
`δ := theorem10hrChoiceDelta T14 ε` and `η := theorem10hrChoiceEta T14 ε` of
`PCP.MRTwoQuery.Theorem10.ParameterChoice`, and assembles them into
`theorem10hrChoiceAssemblyData : Theorem10AssemblyData (theorem10hrEps ...)`.

* For `n ≥ H.N₁` the soundness term `T14.soundnessConstant * δ n` and the list-size term
  `envelope n * η n` are each at most `ε n / 2`, so `theorem10hrEps n ≤ ε n`
  (`theorem10hrqEps_le`). Since `δ n = ε n / (2 * T14.soundnessConstant + 1)`, the reciprocal
  error scales of `δ` and `ε` differ by a constant factor.
* Right alphabet (`theorem10hrqRightAlphabet_bound`): Theorem 14's bound at error `δ n`,
  transported to `theorem10hrEps n` through these comparisons.
* Left alphabet (`theorem10hrqLeftAlphabet_bound`): Theorem 7's query and answer bounds depend on
  `errorLogScale (η n)`, and `1/η n` is polynomial in `1/ε n`, so the composed arity is polynomial
  in `inverseErrorScale (ε n)`.
* Size (`theorem10hrqSize_bound`): with `size_p := 0`, all error dependence is put in the
  overhead exponent `theorem10hrqOverhead`, which is `o(logInputSize n)`
  (`theorem10hrqOverhead_sublog`).
-/

namespace PCP.MRTwoQuery
section

open DHK Section15QueryAlignment Filter

noncomputable section

variable (T14 : Theorem14BipartiteLDRCConstruction) (ε : ℕ → ℝ)

/-!
## Antitonicity of `inverseErrorScale` and `errorLogScale`
-/

/-- `inverseErrorScale` is antitone on positive reals: `x ≤ y` (both positive) gives
`inverseErrorScale y ≤ inverseErrorScale x`. -/
theorem theorem10hrq_inverseErrorScale_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    PCP.inverseErrorScale y ≤ PCP.inverseErrorScale x := by
  unfold PCP.inverseErrorScale
  exact one_div_le_one_div_of_le hx hxy

/-- `errorLogScale` is antitone on positive reals, directly from
`theorem10hrq_inverseErrorScale_anti` and monotonicity of `Real.log`. -/
theorem theorem10hrq_errorLogScale_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    errorLogScale y ≤ errorLogScale x := by
  unfold errorLogScale
  have hxy' := theorem10hrq_inverseErrorScale_anti hx hxy
  have hy_pos : (0 : ℝ) < PCP.inverseErrorScale y + 2 := by
    unfold PCP.inverseErrorScale
    have : (0:ℝ) < x := hx
    have : (0:ℝ) < y := lt_of_lt_of_le hx hxy
    positivity
  exact Real.log_le_log hy_pos (by linarith)

/-!
## Comparing the error scales of `δ` and `ε`

Since `theorem10hrChoiceDelta T14 ε n = ε n / (2 * T14.soundnessConstant + 1)`, the values of
`inverseErrorScale` at `δ n` and at `ε n` differ by the factor `2 * T14.soundnessConstant + 1`,
for every `n` with `ε n ≠ 0`.
-/

/-- `inverseErrorScale (theorem10hrChoiceDelta T14 ε n) = (2 * T14.soundnessConstant + 1) *
inverseErrorScale (ε n)`, for `ε n ≠ 0`. -/
theorem theorem10hrq_inverseErrorScale_choiceDelta_eq (n : ℕ) (hεn : ε n ≠ 0) :
    PCP.inverseErrorScale (theorem10hrChoiceDelta T14 ε n) =
      (2 * T14.soundnessConstant + 1) * PCP.inverseErrorScale (ε n) := by
  unfold PCP.inverseErrorScale theorem10hrChoiceDelta
  have hS : (2 * T14.soundnessConstant + 1 : ℝ) ≠ 0 := by
    have := T14.soundnessConstant_pos; linarith
  field_simp

/-- The constant `K_B := Real.log (2 * T14.soundnessConstant + 1) / Real.log 2 + 1`, with
`errorLogScale (theorem10hrChoiceDelta T14 ε n) ≤ K_B * errorLogScale (ε n)`
(`theorem10hrq_errorLogScale_choiceDelta_le`). -/
def theorem10hrqKB (T14 : Theorem14BipartiteLDRCConstruction) : ℝ :=
  Real.log (2 * T14.soundnessConstant + 1) / Real.log 2 + 1

theorem theorem10hrqKB_pos : 0 < theorem10hrqKB T14 := by
  unfold theorem10hrqKB
  have hS_pos := T14.soundnessConstant_pos
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogS : (0:ℝ) ≤ Real.log (2 * T14.soundnessConstant + 1) :=
    Real.log_nonneg (by linarith)
  have : (0:ℝ) ≤ Real.log (2 * T14.soundnessConstant + 1) / Real.log 2 := div_nonneg hlogS hlog2.le
  linarith

/-- For `A ≥ 1` and `x > 0`,
`Real.log (A * x + 2) ≤ (Real.log A / Real.log 2 + 1) * Real.log (x + 2)`. -/
theorem theorem10hrq_logMul_le_KB (A x : ℝ) (hA : 1 ≤ A) (hx : 0 < x) :
    Real.log (A * x + 2) ≤ (Real.log A / Real.log 2 + 1) * Real.log (x + 2) := by
  have hx2_pos : (0:ℝ) < x + 2 := by linarith
  have hAx2_le : A * x + 2 ≤ A * (x + 2) := by nlinarith
  have hAx2_pos : (0:ℝ) < A * (x + 2) := by positivity
  have hAx_pos : (0:ℝ) < A * x + 2 := by nlinarith
  have hstep1 : Real.log (A * x + 2) ≤ Real.log (A * (x + 2)) :=
    Real.log_le_log hAx_pos hAx2_le
  have hA_pos : (0:ℝ) < A := by linarith
  have hstep2 : Real.log (A * (x + 2)) = Real.log A + Real.log (x + 2) :=
    Real.log_mul (by linarith) (by linarith)
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx2 : Real.log 2 ≤ Real.log (x + 2) := Real.log_le_log (by norm_num) (by linarith)
  have hlogA_nonneg : (0:ℝ) ≤ Real.log A := Real.log_nonneg hA
  have hratio_nonneg : (0:ℝ) ≤ Real.log A / Real.log 2 := div_nonneg hlogA_nonneg hlog2.le
  have hstep3 := mul_le_mul_of_nonneg_left hlogx2 hratio_nonneg
  rw [div_mul_cancel₀ (Real.log A) hlog2.ne'] at hstep3
  have hfinal : Real.log A ≤ (Real.log A / Real.log 2) * Real.log (x + 2) := hstep3
  calc Real.log (A * x + 2) ≤ Real.log (A * (x + 2)) := hstep1
    _ = Real.log A + Real.log (x + 2) := hstep2
    _ ≤ (Real.log A / Real.log 2) * Real.log (x + 2) + Real.log (x + 2) := by linarith
    _ = (Real.log A / Real.log 2 + 1) * Real.log (x + 2) := by ring

/-- `errorLogScale (theorem10hrChoiceDelta T14 ε n) ≤ theorem10hrqKB T14 * errorLogScale (ε n)`,
for `ε n > 0`: `theorem10hrq_logMul_le_KB` with `A := 2 * T14.soundnessConstant + 1` and
`x := inverseErrorScale (ε n)`. -/
theorem theorem10hrq_errorLogScale_choiceDelta_le (n : ℕ) (hεn_pos : 0 < ε n) :
    errorLogScale (theorem10hrChoiceDelta T14 ε n) ≤ theorem10hrqKB T14 * errorLogScale (ε n) := by
  unfold errorLogScale
  rw [theorem10hrq_inverseErrorScale_choiceDelta_eq T14 ε n (ne_of_gt hεn_pos)]
  have hA : (1:ℝ) ≤ 2 * T14.soundnessConstant + 1 := by
    have := T14.soundnessConstant_pos; linarith
  have hx : (0:ℝ) < PCP.inverseErrorScale (ε n) := by
    unfold PCP.inverseErrorScale; positivity
  exact theorem10hrq_logMul_le_KB (2 * T14.soundnessConstant + 1) (PCP.inverseErrorScale (ε n))
    hA hx

/-!
## `theorem10hrEps ≤ ε` for `n ≥ H.N₁`

The bounds `theorem10hrChoiceDelta_soundnessTerm_le_half` and
`theorem10hrChoiceEta_listMaxTerm_le_half` hold for every `n`, so their sum bounds
`theorem10hrEps n` by `ε n` for every `n ≥ H.N₁`. -/

variable {T7 : Theorem7LowErrorPCPFamily (theorem10hrChoiceEta T14 ε)}

/-- `theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n ≤ ε n`, for `n ≥ H.N₁` and
`ε n > 0`. -/
theorem theorem10hrqEps_le
    (H : Theorem10HighRegimeCompositionHypotheses T7 T14 (theorem10hrChoiceDelta T14 ε))
    (n : ℕ) (hn : H.N₁ ≤ n) (hεn_pos : 0 < ε n) :
    theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n ≤ ε n := by
  unfold theorem10hrEps
  rw [ite_eq_left hn]
  have h1 := theorem10hrChoiceDelta_soundnessTerm_le_half T14 ε n hεn_pos
  have h2 := theorem10hrChoiceEta_listMaxTerm_le_half T14 ε n hεn_pos
  linarith

/-- `0 < theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n` for `n ≥ H.N₁` and `ε n > 0`:
the soundness term is positive and the list-size term is nonnegative. -/
theorem theorem10hrqEps_pos
    (H : Theorem10HighRegimeCompositionHypotheses T7 T14 (theorem10hrChoiceDelta T14 ε))
    (n : ℕ) (hn : H.N₁ ≤ n) (hεn_pos : 0 < ε n) :
    0 < theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n := by
  unfold theorem10hrEps
  rw [ite_eq_left hn]
  have hδ_pos := theorem10hrChoiceDelta_pos T14 ε n hεn_pos
  have hS_pos := T14.soundnessConstant_pos
  have hη_pos : 0 < theorem10hrChoiceEta T14 ε n := theorem10hrChoiceEta_pos T14 ε n hεn_pos
  have henv_nonneg :=
    theorem10hrListMaxEnvelope_nonneg T14 (theorem10hrChoiceDelta T14 ε) n hδ_pos.le
  have hterm1_pos : 0 < T14.soundnessConstant * theorem10hrChoiceDelta T14 ε n :=
    mul_pos hS_pos hδ_pos
  have hterm2_nonneg :
      0 ≤ theorem10hrListMaxEnvelope T14 (theorem10hrChoiceDelta T14 ε) n * theorem10hrChoiceEta T14 ε n :=
    mul_nonneg henv_nonneg hη_pos.le
  linarith

/-- `errorLogScale (ε n) ≤
errorLogScale (theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n)`, for `n ≥ H.N₁` and
`ε n > 0`, by `theorem10hrqEps_le` and antitonicity. -/
theorem theorem10hrq_errorLogScale_eps_le_eps_of_theorem10hrEps
    (H : Theorem10HighRegimeCompositionHypotheses T7 T14 (theorem10hrChoiceDelta T14 ε))
    (n : ℕ) (hn : H.N₁ ≤ n) (hεn_pos : 0 < ε n) :
    errorLogScale (ε n) ≤
      errorLogScale (theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n) :=
  theorem10hrq_errorLogScale_anti (theorem10hrqEps_pos T14 ε H n hn hεn_pos)
    (theorem10hrqEps_le T14 ε H n hn hεn_pos)

/-- `inverseErrorScale (ε n) ≤
inverseErrorScale (theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n)`, for `n ≥ H.N₁` and
`ε n > 0`, by `theorem10hrqEps_le` and antitonicity. -/
theorem theorem10hrq_inverseErrorScale_eps_le_eps_of_theorem10hrEps
    (H : Theorem10HighRegimeCompositionHypotheses T7 T14 (theorem10hrChoiceDelta T14 ε))
    (n : ℕ) (hn : H.N₁ ≤ n) (hεn_pos : 0 < ε n) :
    PCP.inverseErrorScale (ε n) ≤
      PCP.inverseErrorScale (theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n) :=
  theorem10hrq_inverseErrorScale_anti (theorem10hrqEps_pos T14 ε H n hn hεn_pos)
    (theorem10hrqEps_le T14 ε H n hn hεn_pos)

/-!
## The right-alphabet bound
-/

/-- The right-alphabet bound: if `ε n > 0` for all `n`, there is `C > 0` such that for all `n ≥ 2`
and all `φ`, the logarithm of the right alphabet size of `theorem10hrBundle` at `(n, φ)` is at
most `C * errorLogScale (theorem10hrEps n)`.

For `n ≥ H.N₁` this combines Theorem 14's `rightAlphabet_bound` at error `δ n` with
`theorem10hrq_errorLogScale_choiceDelta_le` and
`theorem10hrq_errorLogScale_eps_le_eps_of_theorem10hrEps`. Below `H.N₁` the instance is trivial,
and `errorLogScale 1 = Real.log 3 ≥ Real.log 2 = logNatSize 1`, so adding `1` to the constant
covers it. -/
theorem theorem10hrqRightAlphabet_bound
    (H : Theorem10HighRegimeCompositionHypotheses T7 T14 (theorem10hrChoiceDelta T14 ε))
    (hε_pos : ∀ n, 0 < ε n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (φ : PCP.SizedThreeSAT n), 2 ≤ n →
        PCP.logNatSize
            (@Fintype.card (theorem10hrBundle T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ).SigmaB
              (theorem10hrBundle T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ).fintypeSigmaB) ≤
          C * errorLogScale (theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n) := by
  obtain ⟨C_T14, hC_T14_pos, hC_T14⟩ := T14.rightAlphabet_bound
  set K := theorem10hrqKB T14 with hK_def
  have hK_pos := theorem10hrqKB_pos T14
  refine ⟨C_T14 * K + 1, by positivity, fun n φ hn2 => ?_⟩
  by_cases hn : H.N₁ ≤ n
  · have hbound :
        PCP.logNatSize
            (@Fintype.card (theorem10hrCinst T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn).SigmaB
              (theorem10hrCinst T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn).fintypeSigmaB) ≤
          C_T14 * errorLogScale (theorem10hrChoiceDelta T14 ε n) :=
      hC_T14 (theorem10hrTuple T7 n φ) (H.hrange n hn) (H.hn₀ n hn)
    have hδ_le : errorLogScale (theorem10hrChoiceDelta T14 ε n) ≤ K * errorLogScale (ε n) :=
      theorem10hrq_errorLogScale_choiceDelta_le T14 ε n (hε_pos n)
    have heps_le :
        errorLogScale (ε n) ≤
          errorLogScale (theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n) :=
      theorem10hrq_errorLogScale_eps_le_eps_of_theorem10hrEps T14 ε H n hn (hε_pos n)
    have hX_nonneg :
        0 ≤ errorLogScale (theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n) := by
      have hEps_pos := theorem10hrqEps_pos T14 ε H n hn (hε_pos n)
      unfold errorLogScale
      apply Real.log_nonneg
      unfold PCP.inverseErrorScale
      have : (0:ℝ) < 1 / theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n := by positivity
      linarith
    have hfinal :
        PCP.logNatSize
            (@Fintype.card (theorem10hrCinst T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn).SigmaB
              (theorem10hrCinst T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn).fintypeSigmaB) ≤
          (C_T14 * K + 1) *
            errorLogScale (theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n) := by
      have hstep1 : C_T14 * errorLogScale (theorem10hrChoiceDelta T14 ε n) ≤
          C_T14 * (K * errorLogScale (ε n)) := mul_le_mul_of_nonneg_left hδ_le hC_T14_pos.le
      have hstep2 : C_T14 * (K * errorLogScale (ε n)) ≤
          C_T14 * (K * errorLogScale (theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n)) := by
        gcongr
      nlinarith [hbound, hstep1, hstep2]
    unfold theorem10hrBundle
    rw [dite_eq_left hn]
    exact hfinal
  · unfold theorem10hrBundle
    rw [dite_eq_right hn]
    have hEps_eq : theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n = 1 := by
      unfold theorem10hrEps
      rw [ite_eq_right hn]
    conv_rhs => rw [hEps_eq]
    have hcard1 : (@Fintype.card PUnit inferInstance : ℕ) = 1 := Fintype.card_unique
    have hlog23 : PCP.logNatSize (@Fintype.card PUnit inferInstance) ≤
        (C_T14 * K + 1) * errorLogScale (1 : ℝ) := by
      rw [hcard1]
      unfold PCP.logNatSize errorLogScale PCP.inverseErrorScale
      have hCK1 : (1:ℝ) ≤ C_T14 * K + 1 := by nlinarith
      nlinarith [Real.log_nonneg (show (1:ℝ) ≤ 1/(1:ℝ)+2 by norm_num),
        Real.log_le_log (show (0:ℝ) < ((Nat.max 1 2 : ℕ):ℝ) by norm_num)
          (show ((Nat.max 1 2 : ℕ):ℝ) ≤ 1/(1:ℝ)+2 by norm_num)]
    exact hlog23

/-!
## The left-alphabet bound

This needs a bound on the composed LDRC arity `k_LDRC = theorem10hrKLDRC T7 n` in terms of
`inverseErrorScale (ε n)`. The bounds `T7.queryCount_bound` and `T7.answerBits_bound` depend on
`n` only through `errorLogScale (η n)`, and `1/η n` is an explicit polynomial in
`inverseErrorScale (ε n)` by the formulas for `theorem10hrChoiceEta` and
`theorem10hrListMaxEnvelope`. This holds for every `n`, unlike the bound
`theorem10hrChoiceKLDRC_le_tupleScale_eventual` in terms of `log n`, which is used for the
parameter range of Theorem 14.
-/

/-- The constant `K1 := T14.listMax_C * (2 * T14.soundnessConstant + 1) ^ T14.listMax_p`, with
`theorem10hrListMaxEnvelope T14 δ n = K1 * (inverseErrorScale (ε n)) ^ T14.listMax_p` for
`δ := theorem10hrChoiceDelta T14 ε` and `ε n > 0` (`theorem10hrq_envelope_delta_eq`). -/
def theorem10hrqK1 (T14 : Theorem14BipartiteLDRCConstruction) : ℝ :=
  T14.listMax_C * (2 * T14.soundnessConstant + 1) ^ T14.listMax_p

theorem theorem10hrqK1_nonneg : 0 ≤ theorem10hrqK1 T14 := by
  unfold theorem10hrqK1
  have hS_pos := T14.soundnessConstant_pos
  exact mul_nonneg T14.listMax_C_pos.le (Real.rpow_nonneg (by linarith) _)

/-- The constant `K2 := 2 * K1 + 1`, with `inverseErrorScale (η n) ≤
K2 * (inverseErrorScale (ε n)) ^ (T14.listMax_p + 1)` for `0 < ε n < 1`
(`theorem10hrq_inverseErrorScale_choiceEta_le`). -/
def theorem10hrqK2 (T14 : Theorem14BipartiteLDRCConstruction) : ℝ := 2 * theorem10hrqK1 T14 + 1

theorem theorem10hrqK2_pos : 0 < theorem10hrqK2 T14 := by
  unfold theorem10hrqK2; have := theorem10hrqK1_nonneg T14; linarith

/-- The constant `K3 := K2 + 2`, with `errorLogScale (η n) ≤
K3 * (inverseErrorScale (ε n)) ^ (T14.listMax_p + 1)` for `0 < ε n < 1`
(`theorem10hrq_errorLogScale_choiceEta_le`). -/
def theorem10hrqK3 (T14 : Theorem14BipartiteLDRCConstruction) : ℝ := theorem10hrqK2 T14 + 2

theorem theorem10hrqK3_pos : 0 < theorem10hrqK3 T14 := by
  unfold theorem10hrqK3; have := theorem10hrqK2_pos T14; linarith

/-- `theorem10hrListMaxEnvelope T14 (theorem10hrChoiceDelta T14 ε) n = theorem10hrqK1 T14 *
(inverseErrorScale (ε n)) ^ T14.listMax_p`, for `0 < ε n`. -/
theorem theorem10hrq_envelope_delta_eq (n : ℕ) (hεn_pos : 0 < ε n) :
    theorem10hrListMaxEnvelope T14 (theorem10hrChoiceDelta T14 ε) n =
      theorem10hrqK1 T14 * (PCP.inverseErrorScale (ε n)) ^ T14.listMax_p := by
  unfold theorem10hrListMaxEnvelope theorem10hrqK1
  rw [theorem10hrq_inverseErrorScale_choiceDelta_eq T14 ε n (ne_of_gt hεn_pos)]
  have hS_nonneg : (0:ℝ) ≤ 2 * T14.soundnessConstant + 1 := by
    have := T14.soundnessConstant_pos; linarith
  have hinv_nonneg : (0:ℝ) ≤ PCP.inverseErrorScale (ε n) := by
    unfold PCP.inverseErrorScale; positivity
  rw [show ((2 * T14.soundnessConstant + 1) * PCP.inverseErrorScale (ε n)).rpow T14.listMax_p =
      ((2 * T14.soundnessConstant + 1) * PCP.inverseErrorScale (ε n)) ^ T14.listMax_p from rfl,
    Real.mul_rpow hS_nonneg hinv_nonneg]
  ring

/-- `inverseErrorScale (theorem10hrChoiceEta T14 ε n) = (2 * theorem10hrListMaxEnvelope T14
(theorem10hrChoiceDelta T14 ε) n + 1) * inverseErrorScale (ε n)`, for `0 < ε n`. -/
theorem theorem10hrq_inverseErrorScale_choiceEta_eq (n : ℕ) (hεn_pos : 0 < ε n) :
    PCP.inverseErrorScale (theorem10hrChoiceEta T14 ε n) =
      (2 * theorem10hrListMaxEnvelope T14 (theorem10hrChoiceDelta T14 ε) n + 1) *
        PCP.inverseErrorScale (ε n) := by
  unfold PCP.inverseErrorScale theorem10hrChoiceEta
  have hδ_pos := theorem10hrChoiceDelta_pos T14 ε n hεn_pos
  have henv_nonneg : 0 ≤ theorem10hrListMaxEnvelope T14 (theorem10hrChoiceDelta T14 ε) n :=
    theorem10hrListMaxEnvelope_nonneg T14 (theorem10hrChoiceDelta T14 ε) n hδ_pos.le
  have hd : (2 * theorem10hrListMaxEnvelope T14 (theorem10hrChoiceDelta T14 ε) n + 1 : ℝ) ≠ 0 := by
    linarith
  field_simp

/-- `1 ≤ inverseErrorScale (ε n)`, for `0 < ε n < 1`. -/
theorem theorem10hrq_inverseErrorScale_ge_one (n : ℕ) (hεn_pos : 0 < ε n) (hεn_lt1 : ε n < 1) :
    (1:ℝ) ≤ PCP.inverseErrorScale (ε n) := by
  unfold PCP.inverseErrorScale
  rw [le_div_iff₀ hεn_pos]
  linarith

/-- `inverseErrorScale (theorem10hrChoiceEta T14 ε n) ≤ theorem10hrqK2 T14 *
(inverseErrorScale (ε n)) ^ (T14.listMax_p + 1)`, for `0 < ε n < 1`. -/
theorem theorem10hrq_inverseErrorScale_choiceEta_le (n : ℕ) (hεn_pos : 0 < ε n)
    (hεn_lt1 : ε n < 1) :
    PCP.inverseErrorScale (theorem10hrChoiceEta T14 ε n) ≤
      theorem10hrqK2 T14 * (PCP.inverseErrorScale (ε n)) ^ (T14.listMax_p + 1) := by
  set x := PCP.inverseErrorScale (ε n) with hx_def
  have hx_ge1 : (1:ℝ) ≤ x := theorem10hrq_inverseErrorScale_ge_one ε n hεn_pos hεn_lt1
  have hx_pos : (0:ℝ) < x := by linarith
  have heq1 := theorem10hrq_inverseErrorScale_choiceEta_eq T14 ε n hεn_pos
  rw [theorem10hrq_envelope_delta_eq T14 ε n hεn_pos] at heq1
  have hpow_split : x ^ (T14.listMax_p + 1) = x ^ T14.listMax_p * x := by
    rw [Real.rpow_add hx_pos, Real.rpow_one]
  have hexpand : (2 * (theorem10hrqK1 T14 * x ^ T14.listMax_p) + 1) * x =
      2 * theorem10hrqK1 T14 * x ^ (T14.listMax_p + 1) + x := by
    rw [hpow_split]; ring
  rw [heq1, hexpand]
  have hx_pow_ge1 : (1:ℝ) ≤ x ^ (T14.listMax_p + 1) := by
    have hp_nonneg : (0:ℝ) ≤ T14.listMax_p + 1 := by linarith [T14.listMax_p_nonneg]
    exact Real.one_le_rpow hx_ge1 hp_nonneg
  have hx_le_pow : x ≤ x ^ (T14.listMax_p + 1) := by
    have := Real.rpow_le_rpow_of_exponent_le hx_ge1
      (show (1:ℝ) ≤ T14.listMax_p + 1 by linarith [T14.listMax_p_nonneg])
    rwa [Real.rpow_one] at this
  have hK1_nonneg := theorem10hrqK1_nonneg T14
  unfold theorem10hrqK2
  nlinarith

/-- `errorLogScale (theorem10hrChoiceEta T14 ε n) ≤ theorem10hrqK3 T14 *
(inverseErrorScale (ε n)) ^ (T14.listMax_p + 1)`, for `0 < ε n < 1`. -/
theorem theorem10hrq_errorLogScale_choiceEta_le (n : ℕ) (hεn_pos : 0 < ε n)
    (hεn_lt1 : ε n < 1) :
    errorLogScale (theorem10hrChoiceEta T14 ε n) ≤
      theorem10hrqK3 T14 * (PCP.inverseErrorScale (ε n)) ^ (T14.listMax_p + 1) := by
  set x := PCP.inverseErrorScale (ε n) with hx_def
  have hbound := theorem10hrq_inverseErrorScale_choiceEta_le T14 ε n hεn_pos hεn_lt1
  have hx_ge1 : (1:ℝ) ≤ x := theorem10hrq_inverseErrorScale_ge_one ε n hεn_pos hεn_lt1
  have hx_pow_ge1 : (1:ℝ) ≤ x ^ (T14.listMax_p + 1) := by
    have hp_nonneg : (0:ℝ) ≤ T14.listMax_p + 1 := by linarith [T14.listMax_p_nonneg]
    exact Real.one_le_rpow hx_ge1 hp_nonneg
  have hK2_pos := theorem10hrqK2_pos T14
  have hEtaInv_pos : (0:ℝ) < 1 / theorem10hrChoiceEta T14 ε n :=
    div_pos one_pos (theorem10hrChoiceEta_pos T14 ε n hεn_pos)
  unfold errorLogScale
  have hy_pos : (0:ℝ) < PCP.inverseErrorScale (theorem10hrChoiceEta T14 ε n) + 2 := by
    unfold PCP.inverseErrorScale; linarith
  have hlog_le : Real.log (PCP.inverseErrorScale (theorem10hrChoiceEta T14 ε n) + 2) ≤
      PCP.inverseErrorScale (theorem10hrChoiceEta T14 ε n) + 2 - 1 :=
    Real.log_le_sub_one_of_pos hy_pos
  unfold theorem10hrqK3
  nlinarith [hbound, hlog_le, hx_pow_ge1, hK2_pos]

/-- The composed LDRC arity satisfies `theorem10hrKLDRC T7 n ≤ (Cq * Ca * theorem10hrqK3 T14) *
(inverseErrorScale (ε n)) ^ (T14.listMax_p + 1)` for `2 ≤ n` and `0 < ε n < 1`, where `Cq`, `Ca`
are constants in the query-count and answer-length bounds of `T7`. -/
theorem theorem10hrq_kLDRC_le (T7 : Theorem7LowErrorPCPFamily (theorem10hrChoiceEta T14 ε))
    {Cq Ca : ℝ} (hCq_pos : 0 < Cq) (hCa_pos : 0 < Ca)
    (hCq : ∀ n : ℕ, 2 ≤ n → (T7.queryCount n : ℝ) ≤ Cq * errorLogScale (theorem10hrChoiceEta T14 ε n))
    (hCa : ∀ n : ℕ, 2 ≤ n → (T7.answerBits n : ℝ) ≤ Ca)
    (n : ℕ) (hn2 : 2 ≤ n) (hεn_pos : 0 < ε n) (hεn_lt1 : ε n < 1) :
    (theorem10hrKLDRC T7 n : ℝ) ≤
      (Cq * Ca * theorem10hrqK3 T14) * (PCP.inverseErrorScale (ε n)) ^ (T14.listMax_p + 1) := by
  unfold theorem10hrKLDRC
  push_cast
  have h1 := hCq n hn2
  have h2 := hCa n hn2
  have h3 := theorem10hrq_errorLogScale_choiceEta_le T14 ε n hεn_pos hεn_lt1
  have hAB_nonneg : (0:ℝ) ≤ (T7.answerBits n : ℝ) := Nat.cast_nonneg _
  have hCqLog_nonneg : (0:ℝ) ≤ Cq * errorLogScale (theorem10hrChoiceEta T14 ε n) := by
    have herrLog_nonneg : 0 ≤ errorLogScale (theorem10hrChoiceEta T14 ε n) := by
      unfold errorLogScale
      apply Real.log_nonneg
      unfold PCP.inverseErrorScale
      have : (0:ℝ) < 1 / theorem10hrChoiceEta T14 ε n :=
        div_pos one_pos (theorem10hrChoiceEta_pos T14 ε n hεn_pos)
      linarith
    exact mul_nonneg hCq_pos.le herrLog_nonneg
  have hpow_nonneg : (0:ℝ) ≤ (PCP.inverseErrorScale (ε n)) ^ (T14.listMax_p + 1) :=
    Real.rpow_nonneg (by unfold PCP.inverseErrorScale; positivity) _
  calc (T7.queryCount n : ℝ) * (T7.answerBits n : ℝ) ≤
      (Cq * errorLogScale (theorem10hrChoiceEta T14 ε n)) * Ca :=
        mul_le_mul h1 h2 hAB_nonneg hCqLog_nonneg
    _ = Cq * Ca * errorLogScale (theorem10hrChoiceEta T14 ε n) := by ring
    _ ≤ Cq * Ca * (theorem10hrqK3 T14 * (PCP.inverseErrorScale (ε n)) ^ (T14.listMax_p + 1)) := by
        apply mul_le_mul_of_nonneg_left h3
        positivity
    _ = (Cq * Ca * theorem10hrqK3 T14) *
          (PCP.inverseErrorScale (ε n)) ^ (T14.listMax_p + 1) := by ring

/-- The left-alphabet bound: if `0 < ε n < 1` for all `n`, there are `C > 0` and `p ≥ 0` such that
for all `n ≥ 2` and all `φ`, the logarithm of the left alphabet size of `theorem10hrBundle` at
`(n, φ)` is at most `C * (inverseErrorScale (theorem10hrEps n)) ^ p`.

For `n ≥ H.N₁` this combines Theorem 14's `leftAlphabet_bound` at error `δ n` and arity `k_LDRC`
with the comparison of `δ` and `ε`, the arity bound `theorem10hrq_kLDRC_le`, and
`theorem10hrqEps_le`. Below `H.N₁` the instance is trivial, and adding `1` to the constant covers
it. -/
theorem theorem10hrqLeftAlphabet_bound
    (H : Theorem10HighRegimeCompositionHypotheses T7 T14 (theorem10hrChoiceDelta T14 ε))
    (hε_pos : ∀ n, 0 < ε n) (hε_lt_one : ∀ n, ε n < 1) :
    ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ (n : ℕ) (φ : PCP.SizedThreeSAT n), 2 ≤ n →
        PCP.logNatSize
            (@Fintype.card (theorem10hrBundle T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ).SigmaA
              (theorem10hrBundle T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ).fintypeSigmaA) ≤
          C * (PCP.inverseErrorScale
            (theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n)) ^ p := by
  obtain ⟨C_T14, p_T14, hC_T14_pos, hp_T14_nonneg, hC_T14⟩ := T14.leftAlphabet_bound
  obtain ⟨Cq, hCq_pos, hCq⟩ := T7.queryCount_bound
  obtain ⟨Ca, hCa_pos, hCa⟩ := T7.answerBits_bound
  set K4 := Cq * Ca * theorem10hrqK3 T14 with hK4_def
  have hK4_pos : 0 < K4 := by
    have := theorem10hrqK3_pos T14; positivity
  set S := T14.soundnessConstant with hS_def
  have hS_pos := T14.soundnessConstant_pos
  set leftC0 := C_T14 * K4 * (2 * S + 1) ^ p_T14 with hleftC0_def
  have hleftC0_pos : 0 < leftC0 := by
    have : (0:ℝ) < (2 * S + 1) ^ p_T14 := Real.rpow_pos_of_pos (by linarith) _
    positivity
  set p0 := (T14.listMax_p + 1) + p_T14 with hp0_def
  have hp0_nonneg : 0 ≤ p0 := by
    have := T14.listMax_p_nonneg
    rw [hp0_def]
    linarith
  refine ⟨leftC0 + 1, p0, by positivity, hp0_nonneg, fun n φ hn2 => ?_⟩
  have hεn_pos := hε_pos n
  have hεn_lt1 := hε_lt_one n
  by_cases hn : H.N₁ ≤ n
  · have hbound :
        PCP.logNatSize
            (@Fintype.card (theorem10hrCinst T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn).SigmaA
              (theorem10hrCinst T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn).fintypeSigmaA) ≤
          C_T14 * (theorem10hrKLDRC T7 n : ℝ) *
            (PCP.inverseErrorScale (theorem10hrChoiceDelta T14 ε n)) ^ p_T14 :=
      hC_T14 (theorem10hrTuple T7 n φ) (H.hrange n hn) (H.hn₀ n hn)
    have hkLDRC_le := theorem10hrq_kLDRC_le T14 ε T7 hCq_pos hCa_pos hCq hCa n hn2 hεn_pos hεn_lt1
    have hδ_eq := theorem10hrq_inverseErrorScale_choiceDelta_eq T14 ε n (ne_of_gt hεn_pos)
    have hS_nonneg : (0:ℝ) ≤ 2 * S + 1 := by linarith
    have hinv_nonneg : (0:ℝ) ≤ PCP.inverseErrorScale (ε n) := by
      unfold PCP.inverseErrorScale; positivity
    have hdelta_pow_eq :
        (PCP.inverseErrorScale (theorem10hrChoiceDelta T14 ε n)) ^ p_T14 =
          (2 * S + 1) ^ p_T14 * (PCP.inverseErrorScale (ε n)) ^ p_T14 := by
      rw [hδ_eq, Real.mul_rpow hS_nonneg hinv_nonneg]
    have hkLDRC_nonneg : (0:ℝ) ≤ (theorem10hrKLDRC T7 n : ℝ) := Nat.cast_nonneg _
    have hpow_p_T14_nonneg : (0:ℝ) ≤ (PCP.inverseErrorScale (ε n)) ^ p_T14 :=
      Real.rpow_nonneg hinv_nonneg _
    have hpow_p2_nonneg :
        (0:ℝ) ≤ (PCP.inverseErrorScale (ε n)) ^ (T14.listMax_p + 1) :=
      Real.rpow_nonneg hinv_nonneg _
    have hpow_add :
        (PCP.inverseErrorScale (ε n)) ^ (T14.listMax_p + 1) *
            (PCP.inverseErrorScale (ε n)) ^ p_T14 =
          (PCP.inverseErrorScale (ε n)) ^ p0 := by
      have hinv_pos : (0:ℝ) < PCP.inverseErrorScale (ε n) := by
        unfold PCP.inverseErrorScale; positivity
      rw [show (PCP.inverseErrorScale (ε n)) ^ (T14.listMax_p + 1) *
              (PCP.inverseErrorScale (ε n)) ^ p_T14 =
            (PCP.inverseErrorScale (ε n)) ^ ((T14.listMax_p + 1) + p_T14) from
          (Real.rpow_add hinv_pos _ _).symm]
    have hstep_combined :
        C_T14 * (theorem10hrKLDRC T7 n : ℝ) *
            (PCP.inverseErrorScale (theorem10hrChoiceDelta T14 ε n)) ^ p_T14 ≤
          leftC0 * (PCP.inverseErrorScale (ε n)) ^ p0 := by
      rw [hdelta_pow_eq]
      have hchain :
          C_T14 * (theorem10hrKLDRC T7 n : ℝ) *
              ((2 * S + 1) ^ p_T14 * (PCP.inverseErrorScale (ε n)) ^ p_T14) ≤
            C_T14 * (K4 * (PCP.inverseErrorScale (ε n)) ^ (T14.listMax_p + 1)) *
              ((2 * S + 1) ^ p_T14 * (PCP.inverseErrorScale (ε n)) ^ p_T14) := by
        have hrhs_factor_nonneg :
            (0:ℝ) ≤ (2 * S + 1) ^ p_T14 * (PCP.inverseErrorScale (ε n)) ^ p_T14 := by
          have : (0:ℝ) ≤ (2 * S + 1) ^ p_T14 := Real.rpow_nonneg hS_nonneg _
          positivity
        have hCK : (0:ℝ) ≤ C_T14 := hC_T14_pos.le
        nlinarith [mul_le_mul_of_nonneg_left hkLDRC_le hCK,
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkLDRC_le hCK) hrhs_factor_nonneg]
      calc C_T14 * (theorem10hrKLDRC T7 n : ℝ) *
          ((2 * S + 1) ^ p_T14 * (PCP.inverseErrorScale (ε n)) ^ p_T14) ≤
            C_T14 * (K4 * (PCP.inverseErrorScale (ε n)) ^ (T14.listMax_p + 1)) *
              ((2 * S + 1) ^ p_T14 * (PCP.inverseErrorScale (ε n)) ^ p_T14) := hchain
        _ = leftC0 * ((PCP.inverseErrorScale (ε n)) ^ (T14.listMax_p + 1) *
              (PCP.inverseErrorScale (ε n)) ^ p_T14) := by
              rw [hleftC0_def]; ring
        _ = leftC0 * (PCP.inverseErrorScale (ε n)) ^ p0 := by rw [hpow_add]
    have heps_le := theorem10hrq_inverseErrorScale_eps_le_eps_of_theorem10hrEps T14 ε H n hn hεn_pos
    have hfinal_pow_le :
        (PCP.inverseErrorScale (ε n)) ^ p0 ≤
          (PCP.inverseErrorScale (theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n)) ^
            p0 :=
      Real.rpow_le_rpow hinv_nonneg heps_le hp0_nonneg
    have hfinal :
        PCP.logNatSize
            (@Fintype.card (theorem10hrCinst T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn).SigmaA
              (theorem10hrCinst T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn).fintypeSigmaA) ≤
          (leftC0 + 1) *
            (PCP.inverseErrorScale
              (theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n)) ^ p0 := by
      have hEpsPos := theorem10hrqEps_pos T14 ε H n hn hεn_pos
      have hpow_theorem10hrEps_nonneg :
          (0:ℝ) ≤
            (PCP.inverseErrorScale
              (theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n)) ^ p0 :=
        Real.rpow_nonneg (by
          unfold PCP.inverseErrorScale
          exact (div_pos one_pos hEpsPos).le) _
      nlinarith [hbound, hstep_combined, hfinal_pow_le, hpow_theorem10hrEps_nonneg]
    unfold theorem10hrBundle
    rw [dite_eq_left hn]
    exact hfinal
  · unfold theorem10hrBundle
    rw [dite_eq_right hn]
    have hEps_eq : theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n = 1 := by
      unfold theorem10hrEps
      rw [ite_eq_right hn]
    conv_rhs => rw [hEps_eq]
    have hcard1 : (@Fintype.card PUnit inferInstance : ℕ) = 1 := Fintype.card_unique
    have hlog2 : PCP.logNatSize (@Fintype.card PUnit inferInstance) ≤
        (leftC0 + 1) * (PCP.inverseErrorScale (1:ℝ)) ^ p0 := by
      rw [hcard1]
      have hinvE1 : PCP.inverseErrorScale (1:ℝ) = 1 := by
        unfold PCP.inverseErrorScale; norm_num
      rw [hinvE1, Real.one_rpow]
      unfold PCP.logNatSize
      have hCK1 : (1:ℝ) ≤ leftC0 + 1 := by linarith [hleftC0_pos.le]
      have hlog2' : Real.log ((Nat.max 1 2 : ℕ) : ℝ) ≤ 1 := by
        norm_num
        exact Real.log_le_sub_one_of_pos (by norm_num) |>.trans (by norm_num)
      linarith
    exact hlog2

/-!
## Nonnegativity and a change of base
-/

/-- `PCP.logInputSize` is nonnegative. -/
theorem theorem10hrq_logInputSize_nonneg (n : ℕ) : 0 ≤ PCP.logInputSize n := by
  unfold PCP.logInputSize
  have h1 : (0 : ℝ) ≤ Real.log (((Nat.max n 2 : ℕ) : ℝ)) :=
    Real.log_nonneg (by
      have : (2 : ℝ) ≤ ((Nat.max n 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_max_right n 2
      linarith)
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  exact div_nonneg h1 h2.le

/-- `theorem7LogLogScale` is nonnegative. -/
theorem theorem10hrq_theorem7LogLogScale_nonneg (n : ℕ) : 0 ≤ theorem7LogLogScale n := by
  unfold theorem7LogLogScale
  have := theorem10hrq_logInputSize_nonneg n
  apply Real.log_nonneg; linarith

/-- `errorLogScale` is nonnegative at any positive argument. -/
theorem theorem10hrq_errorLogScale_pos_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ errorLogScale x := by
  unfold errorLogScale PCP.inverseErrorScale
  apply Real.log_nonneg
  have : (0 : ℝ) < 1 / x := by positivity
  linarith

/-- For `m ≥ 2`, `(m : ℝ) ^ x = 2 ^ (x * logInputSize m)`. This converts the factor
`(max n 2) ^ overhead n` of Theorem 14's `size_bound` into the form `2 ^ (...)` of
`Theorem10AssemblyData.size_bound`. -/
theorem theorem10hrq_pow_eq_rpow2 {m : ℕ} (hm2 : 2 ≤ m) (x : ℝ) :
    ((m : ℝ)) ^ x = (2:ℝ) ^ (x * PCP.logInputSize m) := by
  have hmax : (((Nat.max m 2 : ℕ) : ℝ)) = (m : ℝ) := by exact_mod_cast Nat.max_eq_left hm2
  have hlogb : PCP.logInputSize m = Real.logb 2 (m : ℝ) := by
    unfold PCP.logInputSize Real.logb
    rw [hmax]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  show (m : ℝ) ^ x = (2 : ℝ) ^ (x * PCP.logInputSize m)
  rw [hlogb, mul_comm x (Real.logb 2 (m : ℝ)), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (by norm_num) (by norm_num) hm_pos]

/-!
## The overhead and the size bound

The size bound is proved with `size_p := 0` and the overhead exponent

```
overhead n := B * theorem7LogLogScale n + B * errorLogScale (theorem10hrChoiceEta T14 ε n)
  + D₁ + D₂ + T14.overhead (theorem10hrNLDRC T7 n) * PCP.logInputSize (theorem10hrNLDRC T7 n)
```

(`theorem10hrqOverhead`), where `B := theorem10hrqSizeB T14 ε T7` is the sum of the constants in
`T7.proofSize_bound` and `T7.randomBits_bound`, `D₁ := theorem10hrqSizeD T14 ε T7` absorbs the
constant of `T7.answerBits_bound`, and `D₂ := theorem10hrqSizeCgsD T14` absorbs the constant of
`T14.size_bound`.

`T14.size_bound` holds above its own size threshold `n₀` (distinct from `T14.regime_n₀`) on the
composed LDRC size `n_LDRC = theorem10hrNLDRC T7 n`. Since `n ≤ n_LDRC`
(`T7.ldrcInputSize_lower`), the hypothesis `n₀ ≤ H.N₁` of `theorem10hrqSize_bound` makes it apply
for every `n ≥ H.N₁`; for `theorem10hrChoiceCompositionHypotheses` this hypothesis is
`theorem10hrChoiceCompositionHypotheses_N₁_ge_sizeN₀`.

That the overhead is `o(logInputSize n)` is `theorem10hrqOverhead_sublog` below.
-/

/-- The constant `B := C_ps + C_rb`, the sum of the constants in `T7.proofSize_bound` and
`T7.randomBits_bound`; both bound quantities grow like
`theorem7LogLogScale n + errorLogScale (η n)` with positive constants. -/
noncomputable def theorem10hrqSizeB (T7 : Theorem7LowErrorPCPFamily (theorem10hrChoiceEta T14 ε)) :
    ℝ :=
  T7.proofSize_bound.choose + T7.randomBits_bound.choose

theorem theorem10hrqSizeB_pos (T7 : Theorem7LowErrorPCPFamily (theorem10hrChoiceEta T14 ε)) :
    0 < theorem10hrqSizeB T14 ε T7 := by
  have h1 := T7.proofSize_bound.choose_spec.1
  have h2 := T7.randomBits_bound.choose_spec.1
  unfold theorem10hrqSizeB; linarith

theorem theorem10hrqSizeB_ge_ps (T7 : Theorem7LowErrorPCPFamily (theorem10hrChoiceEta T14 ε)) :
    T7.proofSize_bound.choose ≤ theorem10hrqSizeB T14 ε T7 := by
  have h2 := T7.randomBits_bound.choose_spec.1
  unfold theorem10hrqSizeB; linarith

theorem theorem10hrqSizeB_ge_rb (T7 : Theorem7LowErrorPCPFamily (theorem10hrChoiceEta T14 ε)) :
    T7.randomBits_bound.choose ≤ theorem10hrqSizeB T14 ε T7 := by
  have h1 := T7.proofSize_bound.choose_spec.1
  unfold theorem10hrqSizeB; linarith

/-- The constant `Cgs` of `T14.size_bound`. -/
noncomputable def theorem10hrqSizeCgs (T14 : Theorem14BipartiteLDRCConstruction) : ℝ :=
  T14.size_bound.choose

theorem theorem10hrqSizeCgs_pos : 0 < theorem10hrqSizeCgs T14 :=
  T14.size_bound.choose_spec.choose_spec.1

/-- The constant `D₁ := log₂ (2 + Cab)`, where `Cab` is the constant of `T7.answerBits_bound`;
the `2` comes from adding the bounds `N_LDRC ≤ n * 2 ^ (B * X)` (`theorem10hrq_NLDRC_le`) and
`n_LDRC ≤ n * (1 + Cab) * 2 ^ (B * X)` (`theorem10hrq_nLDRC_le`) in `theorem10hrq_NplusNLDRC_le`. -/
noncomputable def theorem10hrqSizeD (T7 : Theorem7LowErrorPCPFamily (theorem10hrChoiceEta T14 ε)) :
    ℝ :=
  Real.logb 2 (2 + T7.answerBits_bound.choose)

theorem theorem10hrqSizeD_nonneg (T7 : Theorem7LowErrorPCPFamily (theorem10hrChoiceEta T14 ε)) :
    0 ≤ theorem10hrqSizeD T14 ε T7 := by
  unfold theorem10hrqSizeD
  have hCab_pos := T7.answerBits_bound.choose_spec.1
  exact Real.logb_nonneg (by norm_num) (by linarith)

/-- The constant `D₂ := log₂ (max Cgs 1)`, which is nonnegative and satisfies `Cgs ≤ 2 ^ D₂`,
where `Cgs` is the constant of `T14.size_bound`. -/
noncomputable def theorem10hrqSizeCgsD (T14 : Theorem14BipartiteLDRCConstruction) : ℝ :=
  Real.logb 2 (max (theorem10hrqSizeCgs T14) 1)

theorem theorem10hrqSizeCgsD_nonneg : 0 ≤ theorem10hrqSizeCgsD T14 :=
  Real.logb_nonneg (by norm_num) (le_max_right _ _)

/-- The overhead exponent `B * theorem7LogLogScale n + B * errorLogScale (η n) + D₁ + D₂ +
T14.overhead n_LDRC * logInputSize n_LDRC` of the size bound, with
`n_LDRC = theorem10hrNLDRC T7 n`. -/
noncomputable def theorem10hrqOverhead (T7 : Theorem7LowErrorPCPFamily (theorem10hrChoiceEta T14 ε))
    (n : ℕ) : ℝ :=
  theorem10hrqSizeB T14 ε T7 * theorem7LogLogScale n
    + theorem10hrqSizeB T14 ε T7 * errorLogScale (theorem10hrChoiceEta T14 ε n)
    + theorem10hrqSizeD T14 ε T7 + theorem10hrqSizeCgsD T14
    + T14.overhead (theorem10hrNLDRC T7 n) * PCP.logInputSize (theorem10hrNLDRC T7 n)

/-- `theorem10hrqOverhead` is nonnegative for `ε n > 0`: each of its five summands is. -/
theorem theorem10hrqOverhead_nonneg
    (T7 : Theorem7LowErrorPCPFamily (theorem10hrChoiceEta T14 ε)) {n : ℕ} (hεn_pos : 0 < ε n) :
    0 ≤ theorem10hrqOverhead T14 ε T7 n := by
  unfold theorem10hrqOverhead
  have hB := (theorem10hrqSizeB_pos T14 ε T7).le
  have h1 := theorem10hrq_theorem7LogLogScale_nonneg n
  have h2 := theorem10hrq_errorLogScale_pos_nonneg (theorem10hrChoiceEta_pos T14 ε n hεn_pos)
  have h3 := theorem10hrqSizeD_nonneg T14 ε T7
  have h3' := theorem10hrqSizeCgsD_nonneg T14
  have h4 := T14.overhead_nonneg (theorem10hrNLDRC T7 n)
  have h5 := theorem10hrq_logInputSize_nonneg (theorem10hrNLDRC T7 n)
  have h6 := mul_nonneg h4 h5
  have h7 := mul_nonneg hB h1
  have h8 := mul_nonneg hB h2
  linarith

/-- `(n : ℝ) = 2 ^ (logInputSize n)`, for `n ≥ 2`: the special case `x := 1` of
`theorem10hrq_pow_eq_rpow2`. -/
theorem theorem10hrq_n_eq_rpow2_logInputSize {n : ℕ} (hn2 : 2 ≤ n) :
    (n : ℝ) = (2:ℝ) ^ (PCP.logInputSize n) := by
  have h := theorem10hrq_pow_eq_rpow2 hn2 (1 : ℝ)
  rwa [Real.rpow_one, one_mul] at h

/-- `theorem10hrNLDRC T7 n ≤ n * (1 + Cab) * 2 ^ (B * X)` for `n ≥ 2` and `ε n > 0`, where
`Cab` is the constant of `T7.answerBits_bound`, `B := theorem10hrqSizeB T14 ε T7`, and
`X := theorem7LogLogScale n + errorLogScale (theorem10hrChoiceEta T14 ε n)`. Since
`n_LDRC = proofSize n * answerBits n`, this follows from `T7.proofSize_bound` and
`T7.answerBits_bound`. -/
theorem theorem10hrq_nLDRC_le (T7 : Theorem7LowErrorPCPFamily (theorem10hrChoiceEta T14 ε))
    (n : ℕ) (hn2 : 2 ≤ n) (hεn_pos : 0 < ε n) :
    (theorem10hrNLDRC T7 n : ℝ) ≤
      (n : ℝ) * (1 + T7.answerBits_bound.choose) *
        (2:ℝ) ^ (theorem10hrqSizeB T14 ε T7 *
          (theorem7LogLogScale n + errorLogScale (theorem10hrChoiceEta T14 ε n))) := by
  have hps := T7.proofSize_bound.choose_spec.2 n hn2
  have hab := T7.answerBits_bound.choose_spec.2 n hn2
  have hCab_pos := T7.answerBits_bound.choose_spec.1
  have hB_ge := theorem10hrqSizeB_ge_ps T14 ε T7
  set X := theorem7LogLogScale n + errorLogScale (theorem10hrChoiceEta T14 ε n) with hX_def
  have hX_nonneg : 0 ≤ X := by
    have h1 := theorem10hrq_theorem7LogLogScale_nonneg n
    have h2 := theorem10hrq_errorLogScale_pos_nonneg (theorem10hrChoiceEta_pos T14 ε n hεn_pos)
    rw [hX_def]; linarith
  have hpow_mono : (2:ℝ) ^ (T7.proofSize_bound.choose * X) ≤
      (2:ℝ) ^ (theorem10hrqSizeB T14 ε T7 * X) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hB_ge hX_nonneg)
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hexp_eq : T7.proofSize_bound.choose * theorem7LogLogScale n +
      T7.proofSize_bound.choose * errorLogScale (theorem10hrChoiceEta T14 ε n) =
      T7.proofSize_bound.choose * X := by rw [hX_def]; ring
  have hps2 : (T7.proofSize n : ℝ) ≤ (n : ℝ) * (2:ℝ) ^ (T7.proofSize_bound.choose * X) := by
    rw [← hexp_eq]; exact hps
  have hps' : (T7.proofSize n : ℝ) ≤ (n : ℝ) * (2:ℝ) ^ (theorem10hrqSizeB T14 ε T7 * X) :=
    hps2.trans (mul_le_mul_of_nonneg_left hpow_mono hn_nonneg)
  have hab_nonneg : (0 : ℝ) ≤ (T7.answerBits n : ℝ) := Nat.cast_nonneg _
  have hpow_nonneg : (0 : ℝ) ≤ (2:ℝ) ^ (theorem10hrqSizeB T14 ε T7 * X) :=
    Real.rpow_nonneg (by norm_num) _
  unfold theorem10hrNLDRC
  push_cast
  calc (T7.proofSize n : ℝ) * (T7.answerBits n : ℝ)
      ≤ ((n : ℝ) * (2:ℝ) ^ (theorem10hrqSizeB T14 ε T7 * X)) * T7.answerBits_bound.choose :=
        mul_le_mul hps' hab hab_nonneg (by positivity)
    _ = (n : ℝ) * (2:ℝ) ^ (theorem10hrqSizeB T14 ε T7 * X) * T7.answerBits_bound.choose := by
        ring
    _ ≤ (n : ℝ) * (2:ℝ) ^ (theorem10hrqSizeB T14 ε T7 * X) *
          (1 + T7.answerBits_bound.choose) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (n : ℝ) * (1 + T7.answerBits_bound.choose) *
          (2:ℝ) ^ (theorem10hrqSizeB T14 ε T7 * X) := by ring

/-- `theorem10hrNTuples T7 n ≤ n * 2 ^ (B * X)` for `n ≥ 2` and `ε n > 0`, with `B` and `X` as in
`theorem10hrq_nLDRC_le`. This is `T7.randomBits_bound`
(`log₂ (card (Rand n)) ≤ logInputSize n + C_rb * X`) exponentiated. -/
theorem theorem10hrq_NLDRC_le (T7 : Theorem7LowErrorPCPFamily (theorem10hrChoiceEta T14 ε))
    (n : ℕ) (hn2 : 2 ≤ n) (hεn_pos : 0 < ε n) :
    (theorem10hrNTuples T7 n : ℝ) ≤
      (n : ℝ) * (2:ℝ) ^ (theorem10hrqSizeB T14 ε T7 *
        (theorem7LogLogScale n + errorLogScale (theorem10hrChoiceEta T14 ε n))) := by
  have hrb := T7.randomBits_bound.choose_spec.2 n hn2
  have hB_ge := theorem10hrqSizeB_ge_rb T14 ε T7
  set X := theorem7LogLogScale n + errorLogScale (theorem10hrChoiceEta T14 ε n) with hX_def
  have hX_nonneg : 0 ≤ X := by
    have h1 := theorem10hrq_theorem7LogLogScale_nonneg n
    have h2 := theorem10hrq_errorLogScale_pos_nonneg (theorem10hrChoiceEta_pos T14 ε n hεn_pos)
    rw [hX_def]; linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hN_pos : (0 : ℝ) < (Fintype.card (T7.Rand n) : ℝ) := by
    exact_mod_cast T7.randCard_pos n
  have hlogN_le : Real.log ((Fintype.card (T7.Rand n) : ℝ)) ≤
      (PCP.logInputSize n + T7.randomBits_bound.choose * X) * Real.log 2 := by
    have h := (div_le_iff₀ hlog2_pos).mp hrb
    rw [hX_def]; nlinarith [h]
  have hrpow_pos : (0 : ℝ) < (2:ℝ) ^ (PCP.logInputSize n + T7.randomBits_bound.choose * X) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hlogN_le2 : Real.log ((Fintype.card (T7.Rand n) : ℝ)) ≤
      Real.log ((2:ℝ) ^ (PCP.logInputSize n + T7.randomBits_bound.choose * X)) := by
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    linarith [hlogN_le]
  have hcard_le : (Fintype.card (T7.Rand n) : ℝ) ≤
      (2:ℝ) ^ (PCP.logInputSize n + T7.randomBits_bound.choose * X) :=
    (Real.log_le_log_iff hN_pos hrpow_pos).mp hlogN_le2
  have hn_eq := theorem10hrq_n_eq_rpow2_logInputSize (n := n) hn2
  have hsplit : (2:ℝ) ^ (PCP.logInputSize n + T7.randomBits_bound.choose * X) =
      (n : ℝ) * (2:ℝ) ^ (T7.randomBits_bound.choose * X) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← hn_eq]
  have hpow_mono : (2:ℝ) ^ (T7.randomBits_bound.choose * X) ≤
      (2:ℝ) ^ (theorem10hrqSizeB T14 ε T7 * X) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hB_ge hX_nonneg)
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  unfold theorem10hrNTuples
  calc (Fintype.card (T7.Rand n) : ℝ)
      ≤ (2:ℝ) ^ (PCP.logInputSize n + T7.randomBits_bound.choose * X) := hcard_le
    _ = (n : ℝ) * (2:ℝ) ^ (T7.randomBits_bound.choose * X) := hsplit
    _ ≤ (n : ℝ) * (2:ℝ) ^ (theorem10hrqSizeB T14 ε T7 * X) :=
        mul_le_mul_of_nonneg_left hpow_mono hn_nonneg

/-- `theorem10hrNTuples T7 n + theorem10hrNLDRC T7 n ≤ n * 2 ^ (B * X + D₁)` for `n ≥ 2` and
`ε n > 0`, using `2 + Cab = 2 ^ D₁` (`theorem10hrqSizeD`). -/
theorem theorem10hrq_NplusNLDRC_le (T7 : Theorem7LowErrorPCPFamily (theorem10hrChoiceEta T14 ε))
    (n : ℕ) (hn2 : 2 ≤ n) (hεn_pos : 0 < ε n) :
    ((theorem10hrNTuples T7 n : ℝ) + (theorem10hrNLDRC T7 n : ℝ)) ≤
      (n : ℝ) * (2:ℝ) ^ (theorem10hrqSizeB T14 ε T7 *
        (theorem7LogLogScale n + errorLogScale (theorem10hrChoiceEta T14 ε n)) +
          theorem10hrqSizeD T14 ε T7) := by
  set X := theorem7LogLogScale n + errorLogScale (theorem10hrChoiceEta T14 ε n) with hX_def
  set P := (2:ℝ) ^ (theorem10hrqSizeB T14 ε T7 * X) with hP_def
  have hP_pos : 0 < P := Real.rpow_pos_of_pos (by norm_num) _
  have hN_le := theorem10hrq_NLDRC_le T14 ε T7 n hn2 hεn_pos
  have hnLDRC_le := theorem10hrq_nLDRC_le T14 ε T7 n hn2 hεn_pos
  rw [← hX_def, ← hP_def] at hN_le hnLDRC_le
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hsum_le : (theorem10hrNTuples T7 n : ℝ) + (theorem10hrNLDRC T7 n : ℝ) ≤
      (n : ℝ) * P * (2 + T7.answerBits_bound.choose) := by nlinarith [hN_le, hnLDRC_le]
  have hCab_pos := T7.answerBits_bound.choose_spec.1
  have hDge : Real.logb 2 (2 + T7.answerBits_bound.choose) ≤ theorem10hrqSizeD T14 ε T7 :=
    le_of_eq (by unfold theorem10hrqSizeD; rfl)
  have h2Cab_eq : (2 + T7.answerBits_bound.choose : ℝ) =
      (2:ℝ) ^ (Real.logb 2 (2 + T7.answerBits_bound.choose)) :=
    (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
  have hCab_pow_mono : (2:ℝ) ^ (Real.logb 2 (2 + T7.answerBits_bound.choose)) ≤
      (2:ℝ) ^ (theorem10hrqSizeD T14 ε T7) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hDge
  have hCab_le : (2 + T7.answerBits_bound.choose : ℝ) ≤ (2:ℝ) ^ (theorem10hrqSizeD T14 ε T7) := by
    rw [h2Cab_eq]; exact hCab_pow_mono
  have hnP_nonneg : (0 : ℝ) ≤ (n : ℝ) * P := mul_nonneg hn_nonneg hP_pos.le
  have hfinal_step :
      (n : ℝ) * P * (2 + T7.answerBits_bound.choose) ≤
        (n : ℝ) * P * (2:ℝ) ^ (theorem10hrqSizeD T14 ε T7) :=
    mul_le_mul_of_nonneg_left hCab_le hnP_nonneg
  have hexp_eq : (n : ℝ) * P * (2:ℝ) ^ (theorem10hrqSizeD T14 ε T7) =
      (n : ℝ) * (2:ℝ) ^ (theorem10hrqSizeB T14 ε T7 * X + theorem10hrqSizeD T14 ε T7) := by
    rw [hP_def, mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  linarith [hsum_le, hfinal_step, hexp_eq]

/-- The size bound: if `ε n > 0` for all `n` and `T14.size_bound`'s threshold is at most `H.N₁`,
then for all `n ≥ 2` and all `φ`, the vertex count of `theorem10hrBundle` at `(n, φ)` is at most
`n * 2 ^ (theorem10hrqOverhead n) * (inverseErrorScale (theorem10hrEps n)) ^ 0`.

Below `H.N₁` the instance is trivial with `2` vertices, and `n * 2 ^ (overhead n) ≥ n ≥ 2`. For
`n ≥ H.N₁`: the vertex count is at most the graph size; `T14.size_bound` bounds that by
`Cgs * (N_LDRC + n_LDRC) * (max n_LDRC 2) ^ (T14.overhead n_LDRC)`; the last factor is
`2 ^ (T14.overhead n_LDRC * logInputSize n_LDRC)` (`theorem10hrq_pow_eq_rpow2`);
`Cgs ≤ 2 ^ D₂`; and `N_LDRC + n_LDRC ≤ n * 2 ^ (B * X + D₁)` (`theorem10hrq_NplusNLDRC_le`).
Multiplying gives `n * 2 ^ (overhead n)`. -/
theorem theorem10hrqSize_bound
    (H : Theorem10HighRegimeCompositionHypotheses T7 T14 (theorem10hrChoiceDelta T14 ε))
    (hε_pos : ∀ n, 0 < ε n) (hSizeThresh : T14.size_bound.choose_spec.choose ≤ H.N₁) :
    ∀ (n : ℕ) (φ : PCP.SizedThreeSAT n), 2 ≤ n →
      ((@PCP.ProjectionLabelCoverMultigraph.vertexSize
          (theorem10hrBundle T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ).A
          (theorem10hrBundle T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ).B
          (theorem10hrBundle T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ).Edge
          (theorem10hrBundle T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ).SigmaA
          (theorem10hrBundle T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ).SigmaB
          (theorem10hrBundle T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ).fintypeA
          (theorem10hrBundle T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ).fintypeB
          (theorem10hrBundle T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ).graph : ℕ) : ℝ) ≤
        (n : ℝ) * Real.rpow 2 (theorem10hrqOverhead T14 ε T7 n) *
          Real.rpow (PCP.inverseErrorScale
            (theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n)) (0 : ℝ) := by
  intro n φ hn2
  have hpow0 : Real.rpow (PCP.inverseErrorScale
      (theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n)) (0 : ℝ) = 1 := Real.rpow_zero _
  rw [hpow0, mul_one]
  show ((@PCP.ProjectionLabelCoverMultigraph.vertexSize
      (theorem10hrBundle T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ).A
      (theorem10hrBundle T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ).B
      (theorem10hrBundle T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ).Edge
      (theorem10hrBundle T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ).SigmaA
      (theorem10hrBundle T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ).SigmaB
      (theorem10hrBundle T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ).fintypeA
      (theorem10hrBundle T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ).fintypeB
      (theorem10hrBundle T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ).graph : ℕ) : ℝ) ≤
    (n : ℝ) * (2 : ℝ) ^ (theorem10hrqOverhead T14 ε T7 n)
  by_cases hn : H.N₁ ≤ n
  · have hεn_pos := hε_pos n
    have hnLDRC_ge_n : n ≤ theorem10hrNLDRC T7 n := T7.ldrcInputSize_lower n
    have hnLDRC_ge2 : 2 ≤ theorem10hrNLDRC T7 n := le_trans hn2 hnLDRC_ge_n
    have hregime := H.hn₀ n hn
    have hrange := H.hrange n hn
    have hsizeN₀_le : T14.size_bound.choose_spec.choose ≤ theorem10hrNLDRC T7 n :=
      (hSizeThresh.trans hn).trans hnLDRC_ge_n
    have hgs := T14.size_bound.choose_spec.choose_spec.2
      (theorem10hrTuple T7 n φ) hrange hregime hsizeN₀_le
    -- `hgs : graphSize ≤ Cgs * (NTuples + nLDRC) * (max nLDRC 2) ^ overhead`.
    -- The conversions `hmax_eq`, `hpoweq` are applied to the goal after `hgs.trans`, not by
    -- `rw ... at hgs`: rewriting `hgs` would transport it along a non-`rfl` motive, after which its
    -- constant is no longer definitionally `T14.size_bound.choose`.
    have hmax_eq : ((Nat.max (theorem10hrNLDRC T7 n) 2 : ℕ) : ℝ) = ((theorem10hrNLDRC T7 n : ℕ) : ℝ) := by
      exact_mod_cast Nat.max_eq_left hnLDRC_ge2
    have hpoweq : (((theorem10hrNLDRC T7 n : ℕ) : ℝ)).rpow (T14.overhead (theorem10hrNLDRC T7 n)) =
        (2 : ℝ) ^ (T14.overhead (theorem10hrNLDRC T7 n) *
          PCP.logInputSize (theorem10hrNLDRC T7 n)) :=
      theorem10hrq_pow_eq_rpow2 hnLDRC_ge2 (T14.overhead (theorem10hrNLDRC T7 n))
    -- vertexSize ≤ graphSize
    unfold theorem10hrBundle
    rw [dite_eq_left hn]
    have hvertex_eq :
        (@PCP.ProjectionLabelCoverMultigraph.vertexSize
            (theorem10hrCinst T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn).A
            (theorem10hrCinst T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn).B
            (theorem10hrCinst T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn).Edge
            (theorem10hrCinst T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn).SigmaA
            (theorem10hrCinst T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn).SigmaB
            (theorem10hrCinst T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn).fintypeA
            (theorem10hrCinst T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn).fintypeB
            (theorem10hrFilteredInstance T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn) : ℕ) =
          @Fintype.card (theorem10hrCinst T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn).A
              (theorem10hrCinst T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn).fintypeA +
            @Fintype.card (theorem10hrCinst T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn).B
              (theorem10hrCinst T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn).fintypeB := rfl
    have hvertex_le_graph :
        (@Fintype.card (theorem10hrCinst T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn).A
              (theorem10hrCinst T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn).fintypeA +
            @Fintype.card (theorem10hrCinst T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn).B
              (theorem10hrCinst T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn).fintypeB) ≤
          BinaryBipartiteLDRC.graphSize
            (theorem10hrCinst T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn) := by
      unfold BinaryBipartiteLDRC.graphSize; omega
    rw [hvertex_eq]
    have hvertex_le_graph' :
        ((@Fintype.card (theorem10hrCinst T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn).A
              (theorem10hrCinst T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn).fintypeA +
            @Fintype.card (theorem10hrCinst T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn).B
              (theorem10hrCinst T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn).fintypeB : ℕ) : ℝ) ≤
          ((BinaryBipartiteLDRC.graphSize
              (theorem10hrCinst T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ hn) : ℕ) : ℝ) := by
      exact_mod_cast hvertex_le_graph
    refine hvertex_le_graph'.trans (hgs.trans ?_)
    -- `Cgs * (NTuples + nLDRC) * 2 ^ (T14.overhead nLDRC * logInputSize nLDRC) ≤
    --    n * 2 ^ (overhead n)`
    rw [hmax_eq, hpoweq]
    push_cast
    have hNplus := theorem10hrq_NplusNLDRC_le T14 ε T7 n hn2 hεn_pos
    have hCgs_le : (T14.size_bound.choose : ℝ) ≤ (2 : ℝ) ^ (theorem10hrqSizeCgsD T14) := by
      have hCgs_le' : theorem10hrqSizeCgs T14 ≤ (2 : ℝ) ^ (theorem10hrqSizeCgsD T14) := by
        unfold theorem10hrqSizeCgsD
        rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
        exact le_max_left _ _
      exact hCgs_le'
    have hpow_nlogInput_nonneg :
        (0 : ℝ) ≤ (2 : ℝ) ^ (T14.overhead (theorem10hrNLDRC T7 n) *
          PCP.logInputSize (theorem10hrNLDRC T7 n)) :=
      Real.rpow_nonneg (by norm_num) _
    have hNplus_nonneg : (0 : ℝ) ≤ (theorem10hrNTuples T7 n : ℝ) + (theorem10hrNLDRC T7 n : ℝ) :=
      add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hcombined_le :
        (T14.size_bound.choose : ℝ) * ((theorem10hrNTuples T7 n : ℝ) + (theorem10hrNLDRC T7 n : ℝ)) *
            (2 : ℝ) ^ (T14.overhead (theorem10hrNLDRC T7 n) *
              PCP.logInputSize (theorem10hrNLDRC T7 n)) ≤
          (2 : ℝ) ^ (theorem10hrqSizeCgsD T14) *
            ((n : ℝ) * (2 : ℝ) ^ (theorem10hrqSizeB T14 ε T7 *
              (theorem7LogLogScale n + errorLogScale (theorem10hrChoiceEta T14 ε n)) +
                theorem10hrqSizeD T14 ε T7)) *
            (2 : ℝ) ^ (T14.overhead (theorem10hrNLDRC T7 n) *
              PCP.logInputSize (theorem10hrNLDRC T7 n)) := by
      gcongr
    have hexp_eq : theorem10hrqSizeCgsD T14 +
        (theorem10hrqSizeB T14 ε T7 * (theorem7LogLogScale n +
            errorLogScale (theorem10hrChoiceEta T14 ε n)) + theorem10hrqSizeD T14 ε T7) +
          T14.overhead (theorem10hrNLDRC T7 n) * PCP.logInputSize (theorem10hrNLDRC T7 n) =
        theorem10hrqOverhead T14 ε T7 n := by
      unfold theorem10hrqOverhead; ring
    have hcombined_eq :
        (2 : ℝ) ^ (theorem10hrqSizeCgsD T14) *
            ((n : ℝ) * (2 : ℝ) ^ (theorem10hrqSizeB T14 ε T7 *
              (theorem7LogLogScale n + errorLogScale (theorem10hrChoiceEta T14 ε n)) +
                theorem10hrqSizeD T14 ε T7)) *
            (2 : ℝ) ^ (T14.overhead (theorem10hrNLDRC T7 n) *
              PCP.logInputSize (theorem10hrNLDRC T7 n)) =
          (n : ℝ) * (2 : ℝ) ^ (theorem10hrqOverhead T14 ε T7 n) := by
      rw [← hexp_eq]
      calc (2 : ℝ) ^ (theorem10hrqSizeCgsD T14) *
            ((n : ℝ) * (2 : ℝ) ^ (theorem10hrqSizeB T14 ε T7 *
              (theorem7LogLogScale n + errorLogScale (theorem10hrChoiceEta T14 ε n)) +
                theorem10hrqSizeD T14 ε T7)) *
            (2 : ℝ) ^ (T14.overhead (theorem10hrNLDRC T7 n) *
              PCP.logInputSize (theorem10hrNLDRC T7 n))
          = (n : ℝ) * ((2 : ℝ) ^ (theorem10hrqSizeCgsD T14) *
              (2 : ℝ) ^ (theorem10hrqSizeB T14 ε T7 *
                (theorem7LogLogScale n + errorLogScale (theorem10hrChoiceEta T14 ε n)) +
                  theorem10hrqSizeD T14 ε T7) *
              (2 : ℝ) ^ (T14.overhead (theorem10hrNLDRC T7 n) *
                PCP.logInputSize (theorem10hrNLDRC T7 n))) := by ring
        _ = (n : ℝ) * (2 : ℝ) ^ (theorem10hrqSizeCgsD T14 +
              (theorem10hrqSizeB T14 ε T7 * (theorem7LogLogScale n +
                  errorLogScale (theorem10hrChoiceEta T14 ε n)) + theorem10hrqSizeD T14 ε T7) +
                T14.overhead (theorem10hrNLDRC T7 n) *
                  PCP.logInputSize (theorem10hrNLDRC T7 n)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rw [← hcombined_eq]
    convert hcombined_le using 10;
      first
        | rfl
        | (constructor <;> intro hAll <;> intro _ tuple _ h hn hle <;>
            have := hAll tuple h hn hle <;> push_cast at this ⊢ <;> linarith [this])
  · unfold theorem10hrBundle
    rw [dite_eq_right hn]
    have hcard1 : (@Fintype.card PUnit inferInstance : ℕ) = 1 := Fintype.card_unique
    have hvertex_eq : (@PCP.ProjectionLabelCoverMultigraph.vertexSize PUnit PUnit PUnit PUnit
        PUnit inferInstance inferInstance theorem10TrivialFallback : ℕ) = 2 := by
      unfold PCP.ProjectionLabelCoverMultigraph.vertexSize
      rw [hcard1]
    rw [hvertex_eq]
    push_cast
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (theorem10hrqOverhead T14 ε T7 n) := by
      have hnn := theorem10hrqOverhead_nonneg T14 ε T7 (n := n) (hε_pos n)
      calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
        _ ≤ (2 : ℝ) ^ (theorem10hrqOverhead T14 ε T7 n) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hnn
    have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hstep : (n : ℝ) * 1 ≤ (n : ℝ) * (2 : ℝ) ^ (theorem10hrqOverhead T14 ε T7 n) :=
      mul_le_mul_of_nonneg_left hpow_ge1 hn_nonneg
    rw [mul_one] at hstep
    linarith [hstep, hn2']

/-!
## The overhead is sublogarithmic

Each summand of `theorem10hrqOverhead` is `o(logInputSize n)`: the constants because
`logInputSize n → ∞`, the other summands by the growth-rate lemmas of
`PCP.MRTwoQuery.Theorem10.ParameterChoice` (`theorem10hrChoiceLogLog_le_logPow`,
`theorem10hrChoiceEtaInv_le`).
-/

/-- For every `c' > 0`, eventually `Real.log (Real.log n) ≤ c' * logInputSize n`: the case
`r := 1` of `theorem10hrChoiceLogLog_le_logPow`. -/
theorem theorem10hrq_logLog_le_c_logInputSize {c' : ℝ} (hc'_pos : 0 < c') :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Real.log (Real.log n) ≤ c' * PCP.logInputSize n := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N, hN⟩ := theorem10hrChoiceLogLog_le_logPow (r := 1) one_pos (div_pos hc'_pos hlog2_pos)
  refine ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have h := hN n hnN
  rw [Real.rpow_one] at h
  have hlogInput_eq : PCP.logInputSize n = Real.log n / Real.log 2 := by
    unfold PCP.logInputSize
    congr 2
    exact_mod_cast Nat.max_eq_left hn2
  rw [hlogInput_eq, show c' * (Real.log n / Real.log 2) = c' / Real.log 2 * Real.log n from by
    ring]
  exact h

/-- Eventually `theorem7LogLogScale n ≤ 2 * Real.log (Real.log n)`. Here
`theorem7LogLogScale n = Real.log (logInputSize n + 2)` and
`logInputSize n + 2 ≤ (1/log 2 + 1) * Real.log n` once `Real.log n ≥ 2`, so
`theorem7LogLogScale n ≤ Real.log (1/log 2 + 1) + Real.log (Real.log n)`; the constant is
eventually at most `Real.log (Real.log n)`. -/
theorem theorem10hrq_theorem7LogLogScale_le_loglog_eventual :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → theorem7LogLogScale n ≤ 2 * Real.log (Real.log n) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have htendsto : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (htendsto.eventually_ge_atTop 2)
  obtain ⟨N2, hN2⟩ := theorem10hrChoiceLogLog_ge_eventual (Real.log (1 / Real.log 2 + 1))
  refine ⟨max 2 (max N1 N2), fun n hn => ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hn1' : N1 ≤ n := by omega
  have hn2' : N2 ≤ n := by omega
  have hlogn2 : (2 : ℝ) ≤ Real.log n := hN1 n hn1'
  have hlogInput_eq : PCP.logInputSize n = Real.log n / Real.log 2 := by
    unfold PCP.logInputSize
    congr 2
    exact_mod_cast Nat.max_eq_left hn2
  have hbound1 : PCP.logInputSize n + 2 ≤ (1 / Real.log 2 + 1) * Real.log n := by
    rw [hlogInput_eq]
    have hid : (1 / Real.log 2 + 1) * Real.log n - (Real.log n / Real.log 2 + 2) =
        Real.log n - 2 := by field_simp; ring
    linarith [hid, hlogn2]
  have hpos1 : (0 : ℝ) < PCP.logInputSize n + 2 := by
    have := theorem10hrq_logInputSize_nonneg n; linarith
  have hpos2 : (0 : ℝ) < (1 / Real.log 2 + 1) * Real.log n := by positivity
  unfold theorem7LogLogScale
  have hstep : Real.log (PCP.logInputSize n + 2) ≤
      Real.log (1 / Real.log 2 + 1) + Real.log (Real.log n) := by
    calc Real.log (PCP.logInputSize n + 2) ≤ Real.log ((1 / Real.log 2 + 1) * Real.log n) :=
          Real.log_le_log hpos1 hbound1
      _ = Real.log (1 / Real.log 2 + 1) + Real.log (Real.log n) :=
          Real.log_mul (by positivity) (by linarith)
  have hconst_le : Real.log (1 / Real.log 2 + 1) ≤ Real.log (Real.log n) := hN2 n hn2'
  linarith [hstep, hconst_le]

/-- Suppose `ε n > 0` for all `n` and `c / (log n)^β ≤ ε n` for all `n ≥ N₀`, with `β > 0` and
`c > 0`. Then eventually `errorLogScale (theorem10hrChoiceEta T14 ε n) ≤
(1 + β * (T14.listMax_p + 1)) * Real.log (Real.log n)`. The same bound appears inside the proof of
`theorem10hrChoiceKLDRC_le_tupleScale_eventual`. -/
theorem theorem10hrqErrorLogScaleEta_le_loglog_eventual (T14 : Theorem14BipartiteLDRCConstruction)
    (ε : ℕ → ℝ) {β c : ℝ} (hβ_pos : 0 < β) (hc_pos : 0 < c) (N₀ : ℕ)
    (hε_floor : ∀ n : ℕ, N₀ ≤ n → c / Real.log n ^ β ≤ ε n) (hε_pos : ∀ n, 0 < ε n) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      errorLogScale (theorem10hrChoiceEta T14 ε n) ≤
        (1 + β * (T14.listMax_p + 1)) * Real.log (Real.log n) := by
  set p := T14.listMax_p with hp_def
  set S := T14.soundnessConstant with hS_def
  set K1 : ℝ := T14.listMax_C * ((2 * S + 1) / c) ^ p with hK1_def
  set γ : ℝ := β * (p + 1) with hγ_def
  have hγ_pos : 0 < γ := mul_pos hβ_pos (by linarith [T14.listMax_p_nonneg])
  set K2 : ℝ := (2 * K1 + 1) / c with hK2_def
  have hK2_pos : 0 < K2 := by
    have hK1_nonneg : 0 ≤ K1 := by
      have : (0 : ℝ) ≤ ((2 * S + 1) / c) ^ p := Real.rpow_nonneg (by
        have := T14.soundnessConstant_pos; positivity) _
      exact mul_nonneg T14.listMax_C_pos.le this
    positivity
  obtain ⟨N_b, hN_b⟩ := theorem10hrChoiceLogPow_ge_one_eventual
    (e := β * p) (mul_nonneg hβ_pos.le T14.listMax_p_nonneg)
  obtain ⟨N_c, hN_c⟩ := Filter.eventually_atTop.mp
    ((theorem10hrChoiceRawLogPow_tendsto_atTop hγ_pos).eventually_ge_atTop (2 / K2))
  obtain ⟨N_d, hN_d⟩ := theorem10hrChoiceLogLog_ge_eventual (Real.log (2 * K2))
  refine ⟨max N₀ (max 2 (max N_b (max N_c N_d))), fun n hn => ?_⟩
  have hN₀ : N₀ ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hnb : N_b ≤ n := by omega
  have hnc : N_c ≤ n := by omega
  have hnd : N_d ≤ n := by omega
  have hεn : c / Real.log n ^ β ≤ ε n := hε_floor n hN₀
  have hεn_pos : 0 < ε n := hε_pos n
  have hlogn_pos : (0 : ℝ) < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  have hEtaInv_le := theorem10hrChoiceEtaInv_le T14 ε n hn2 hc_pos hεn_pos hεn
  have h_oneLe : (1 : ℝ) ≤ Real.log n ^ (β * p) := hN_b n hnb
  have hK1_nonneg : 0 ≤ K1 := by
    have : (0 : ℝ) ≤ ((2 * S + 1) / c) ^ p := Real.rpow_nonneg (by
      have := T14.soundnessConstant_pos; positivity) _
    exact mul_nonneg T14.listMax_C_pos.le this
  have hEnvBoundStep :
      2 * (T14.listMax_C * ((2 * S + 1) / c) ^ p * Real.log n ^ (β * p)) + 1 ≤
        (2 * K1 + 1) * Real.log n ^ (β * p) := by
    rw [← hK1_def]; nlinarith
  have hpow_split : Real.log n ^ (β * p) * Real.log n ^ β = Real.log n ^ γ := by
    rw [← Real.rpow_add hlogn_pos]; congr 1; rw [hγ_def]; ring
  have hEtaInv_le2 : 1 / theorem10hrChoiceEta T14 ε n ≤ K2 * Real.log n ^ γ := by
    have hlogpow_nonneg : (0 : ℝ) ≤ Real.log n ^ β := (Real.rpow_pos_of_pos hlogn_pos β).le
    calc 1 / theorem10hrChoiceEta T14 ε n
        ≤ (2 * (T14.listMax_C * ((2 * S + 1) / c) ^ p * Real.log n ^ (β * p)) + 1) *
            Real.log n ^ β / c := hEtaInv_le
      _ ≤ ((2 * K1 + 1) * Real.log n ^ (β * p)) * Real.log n ^ β / c := by gcongr
      _ = (2 * K1 + 1) * (Real.log n ^ (β * p) * Real.log n ^ β) / c := by ring
      _ = (2 * K1 + 1) * Real.log n ^ γ / c := by rw [hpow_split]
      _ = K2 * Real.log n ^ γ := by rw [hK2_def]; ring
  have hη_pos : 0 < theorem10hrChoiceEta T14 ε n := by
    have hδ_pos := theorem10hrChoiceDelta_pos T14 ε n hεn_pos
    have henv_nonneg :=
      theorem10hrListMaxEnvelope_nonneg T14 (theorem10hrChoiceDelta T14 ε) n hδ_pos.le
    unfold theorem10hrChoiceEta
    exact div_pos hεn_pos (by linarith)
  have hlogpow_γ_pos : (0 : ℝ) < Real.log n ^ γ := Real.rpow_pos_of_pos hlogn_pos γ
  have hK2logpow_ge2 : (2 : ℝ) ≤ K2 * Real.log n ^ γ := by
    have h := hN_c n hnc
    rw [div_le_iff₀ hK2_pos] at h
    linarith [h]
  have hInv_add2_le : 1 / theorem10hrChoiceEta T14 ε n + 2 ≤ 2 * (K2 * Real.log n ^ γ) := by
    linarith
  have hInv_add2_pos : (0 : ℝ) < 1 / theorem10hrChoiceEta T14 ε n + 2 := by positivity
  have herrorLogScale_le :
      errorLogScale (theorem10hrChoiceEta T14 ε n) ≤
        Real.log (2 * K2) + γ * Real.log (Real.log n) := by
    unfold errorLogScale PCP.inverseErrorScale
    calc Real.log (1 / theorem10hrChoiceEta T14 ε n + 2)
        ≤ Real.log (2 * (K2 * Real.log n ^ γ)) :=
          Real.log_le_log hInv_add2_pos (by linarith)
      _ = Real.log (2 * K2) + Real.log (Real.log n ^ γ) := by
          rw [← mul_assoc]; exact Real.log_mul (by positivity) (by positivity)
      _ = Real.log (2 * K2) + γ * Real.log (Real.log n) := by rw [Real.log_rpow hlogn_pos]
  have hlogK2_le : Real.log (2 * K2) ≤ Real.log (Real.log n) := hN_d n hnd
  nlinarith [herrorLogScale_le, hlogK2_le]

/-- The summands `B * theorem7LogLogScale n + B * errorLogScale (η n)` of the overhead are
`o(logInputSize n)`: for every `c₀ > 0` they are eventually at most `c₀ * logInputSize n`, by
`theorem10hrq_theorem7LogLogScale_le_loglog_eventual`,
`theorem10hrqErrorLogScaleEta_le_loglog_eventual` and `theorem10hrq_logLog_le_c_logInputSize`. -/
theorem theorem10hrqBX_sublog (T14 : Theorem14BipartiteLDRCConstruction) (ε : ℕ → ℝ)
    (T7 : Theorem7LowErrorPCPFamily (theorem10hrChoiceEta T14 ε)) {β c c₀ : ℝ} (hβ_pos : 0 < β)
    (hc_pos : 0 < c) (hc₀_pos : 0 < c₀) (N₀ : ℕ)
    (hε_floor : ∀ n : ℕ, N₀ ≤ n → c / Real.log n ^ β ≤ ε n) (hε_pos : ∀ n, 0 < ε n) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      theorem10hrqSizeB T14 ε T7 * theorem7LogLogScale n +
          theorem10hrqSizeB T14 ε T7 * errorLogScale (theorem10hrChoiceEta T14 ε n) ≤
        c₀ * PCP.logInputSize n := by
  set B := theorem10hrqSizeB T14 ε T7 with hB_def
  have hB_pos := theorem10hrqSizeB_pos T14 ε T7
  set γ' := 1 + β * (T14.listMax_p + 1) with hγ'_def
  have hγ'_pos : 0 < γ' := by
    have := T14.listMax_p_nonneg
    rw [hγ'_def]
    positivity
  obtain ⟨N1, hN1⟩ := theorem10hrq_theorem7LogLogScale_le_loglog_eventual
  obtain ⟨N2, hN2⟩ := theorem10hrqErrorLogScaleEta_le_loglog_eventual T14 ε hβ_pos hc_pos N₀
    hε_floor hε_pos
  obtain ⟨N3, hN3⟩ := theorem10hrq_logLog_le_c_logInputSize
    (c' := c₀ / (B * (2 + γ'))) (by positivity)
  refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
  have hn1 : N1 ≤ n := by omega
  have hn2 : N2 ≤ n := by omega
  have hn3 : N3 ≤ n := by omega
  have h1 := hN1 n hn1
  have h2 := hN2 n hn2
  have h3 := hN3 n hn3
  have hloglog_nonneg : (0 : ℝ) ≤ Real.log (Real.log n) := by
    have h0 := theorem10hrq_theorem7LogLogScale_nonneg n
    linarith [h1, h0]
  have hcombined : B * theorem7LogLogScale n + B * errorLogScale (theorem10hrChoiceEta T14 ε n) ≤
      B * (2 + γ') * Real.log (Real.log n) := by nlinarith [hB_pos.le, hloglog_nonneg]
  have hBγ'_pos : (0 : ℝ) < B * (2 + γ') := by positivity
  calc B * theorem7LogLogScale n + B * errorLogScale (theorem10hrChoiceEta T14 ε n)
      ≤ B * (2 + γ') * Real.log (Real.log n) := hcombined
    _ ≤ B * (2 + γ') * (c₀ / (B * (2 + γ')) * PCP.logInputSize n) := by
        apply mul_le_mul_of_nonneg_left h3
        positivity
    _ = c₀ * PCP.logInputSize n := by
        rw [← mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ c₀ hBγ'_pos.ne']

/-- For every constant `E` and every `c' > 0`, eventually `E ≤ c' * logInputSize n`. -/
theorem theorem10hrq_const_le_c_logInputSize {E c' : ℝ} (hc'_pos : 0 < c') :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → E ≤ c' * PCP.logInputSize n := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have htendsto : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (htendsto.eventually_ge_atTop (E / c' * Real.log 2))
  refine ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have h : E / c' * Real.log 2 ≤ Real.log n := hN n hnN
  have hlogInput_eq : PCP.logInputSize n = Real.log n / Real.log 2 := by
    unfold PCP.logInputSize
    congr 2
    exact_mod_cast Nat.max_eq_left hn2
  rw [div_mul_eq_mul_div, div_le_iff₀ hc'_pos] at h
  rw [hlogInput_eq, ← mul_div_assoc, le_div_iff₀ hlog2_pos]
  linarith [h]

/-- Eventually `logInputSize (theorem10hrNLDRC T7 n) ≤ 2 * logInputSize n`. This takes
`logInputSize` of `theorem10hrq_nLDRC_le` (`n_LDRC ≤ n * (1 + Cab) * 2 ^ (B * X)`) and absorbs
the constant and the term `B * X` (`theorem10hrqBX_sublog` with `c₀ := 1/2`). -/
theorem theorem10hrqLogInputSize_nLDRC_le (T14 : Theorem14BipartiteLDRCConstruction) (ε : ℕ → ℝ)
    (T7 : Theorem7LowErrorPCPFamily (theorem10hrChoiceEta T14 ε)) {β c : ℝ} (hβ_pos : 0 < β)
    (hc_pos : 0 < c) (N₀ : ℕ) (hε_floor : ∀ n : ℕ, N₀ ≤ n → c / Real.log n ^ β ≤ ε n)
    (hε_pos : ∀ n, 0 < ε n) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      PCP.logInputSize (theorem10hrNLDRC T7 n) ≤ 2 * PCP.logInputSize n := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N1, hN1⟩ := theorem10hrqBX_sublog T14 ε T7 hβ_pos hc_pos
    (c₀ := 1 / 2) (by norm_num) N₀ hε_floor hε_pos
  obtain ⟨N2, hN2⟩ := theorem10hrq_const_le_c_logInputSize
    (E := Real.log (1 + T7.answerBits_bound.choose) / Real.log 2) (c' := 1 / 2) (by norm_num)
  refine ⟨max N₀ (max 2 (max N1 N2)), fun n hn => ?_⟩
  have hN₀ : N₀ ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn1 : N1 ≤ n := by omega
  have hn2' : N2 ≤ n := by omega
  have hεn_pos := hε_pos n
  have hnLDRC_le := theorem10hrq_nLDRC_le T14 ε T7 n hn2 hεn_pos
  have hnLDRC_ge_n : n ≤ theorem10hrNLDRC T7 n := T7.ldrcInputSize_lower n
  have hnLDRC_ge2 : 2 ≤ theorem10hrNLDRC T7 n := le_trans hn2 hnLDRC_ge_n
  have hCab_pos := T7.answerBits_bound.choose_spec.1
  have hnLDRC_pos : (0:ℝ) < (theorem10hrNLDRC T7 n : ℝ) := by exact_mod_cast (by omega : 0 < theorem10hrNLDRC T7 n)
  have hRHS_pos : (0:ℝ) < (n:ℝ) * (1 + T7.answerBits_bound.choose) *
      (2:ℝ) ^ (theorem10hrqSizeB T14 ε T7 *
        (theorem7LogLogScale n + errorLogScale (theorem10hrChoiceEta T14 ε n))) := by positivity
  have hlog_le : Real.log (theorem10hrNLDRC T7 n : ℝ) ≤
      Real.log ((n : ℝ) * (1 + T7.answerBits_bound.choose) *
        (2:ℝ) ^ (theorem10hrqSizeB T14 ε T7 *
          (theorem7LogLogScale n + errorLogScale (theorem10hrChoiceEta T14 ε n)))) :=
    Real.log_le_log hnLDRC_pos hnLDRC_le
  have hn_pos : (0:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hCab1_pos : (0:ℝ) < 1 + T7.answerBits_bound.choose := by linarith
  have hpow_pos : (0:ℝ) < (2:ℝ) ^ (theorem10hrqSizeB T14 ε T7 *
      (theorem7LogLogScale n + errorLogScale (theorem10hrChoiceEta T14 ε n))) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hlogRHS_eq : Real.log ((n : ℝ) * (1 + T7.answerBits_bound.choose) *
      (2:ℝ) ^ (theorem10hrqSizeB T14 ε T7 *
        (theorem7LogLogScale n + errorLogScale (theorem10hrChoiceEta T14 ε n)))) =
      Real.log n + Real.log (1 + T7.answerBits_bound.choose) +
        theorem10hrqSizeB T14 ε T7 *
          (theorem7LogLogScale n + errorLogScale (theorem10hrChoiceEta T14 ε n)) *
            Real.log 2 := by
    rw [Real.log_mul (by positivity) hpow_pos.ne', Real.log_mul hn_pos.ne' hCab1_pos.ne',
      Real.log_rpow (by norm_num : (0:ℝ) < 2)]
  have hlogInput_eq : PCP.logInputSize n = Real.log n / Real.log 2 := by
    unfold PCP.logInputSize
    congr 2
    exact_mod_cast Nat.max_eq_left hn2
  have hlogInputLDRC_eq : PCP.logInputSize (theorem10hrNLDRC T7 n) =
      Real.log (theorem10hrNLDRC T7 n : ℝ) / Real.log 2 := by
    unfold PCP.logInputSize
    congr 2
    exact_mod_cast Nat.max_eq_left hnLDRC_ge2
  have hBX_le := hN1 n hn1
  have hconst_le := hN2 n hn2'
  rw [hlogRHS_eq] at hlog_le
  rw [hlogInput_eq] at hBX_le hconst_le
  have hcancel : Real.log n / Real.log 2 * Real.log 2 = Real.log n :=
    div_mul_cancel₀ _ hlog2_pos.ne'
  have hBX_mul_eq : (1 / 2 * (Real.log n / Real.log 2)) * Real.log 2 = 1 / 2 * Real.log n := by
    rw [mul_assoc, hcancel]
  have hconst_cancel : Real.log (1 + T7.answerBits_bound.choose) / Real.log 2 * Real.log 2 =
      Real.log (1 + T7.answerBits_bound.choose) := div_mul_cancel₀ _ hlog2_pos.ne'
  have hBX_mul := mul_le_mul_of_nonneg_right hBX_le hlog2_pos.le
  have hconst_mul := mul_le_mul_of_nonneg_right hconst_le hlog2_pos.le
  rw [hBX_mul_eq] at hBX_mul
  rw [hconst_cancel, hBX_mul_eq] at hconst_mul
  have hfin : Real.log (theorem10hrNLDRC T7 n : ℝ) ≤ 2 * Real.log n := by
    linarith [hlog_le, hBX_mul, hconst_mul]
  rw [hlogInputLDRC_eq, hlogInput_eq, ← mul_div_assoc]
  gcongr

/-- For every `c₂ > 0`, eventually `T14.overhead (theorem10hrNLDRC T7 n) *
logInputSize (theorem10hrNLDRC T7 n) ≤ c₂ * logInputSize n`, by
`theorem10hrqLogInputSize_nLDRC_le` and `T14.overhead_subconstant` (applicable since
`n_LDRC ≥ n`). -/
theorem theorem10hrqOverheadNLDRC_sublog (T14 : Theorem14BipartiteLDRCConstruction) (ε : ℕ → ℝ)
    (T7 : Theorem7LowErrorPCPFamily (theorem10hrChoiceEta T14 ε)) {β c c₂ : ℝ} (hβ_pos : 0 < β)
    (hc_pos : 0 < c) (hc₂_pos : 0 < c₂) (N₀ : ℕ)
    (hε_floor : ∀ n : ℕ, N₀ ≤ n → c / Real.log n ^ β ≤ ε n) (hε_pos : ∀ n, 0 < ε n) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      T14.overhead (theorem10hrNLDRC T7 n) * PCP.logInputSize (theorem10hrNLDRC T7 n) ≤
        c₂ * PCP.logInputSize n := by
  obtain ⟨N1, hN1⟩ := theorem10hrqLogInputSize_nLDRC_le T14 ε T7 hβ_pos hc_pos N₀ hε_floor hε_pos
  obtain ⟨N2, hN2⟩ := T14.overhead_subconstant (c₂ / 2) (by positivity)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := by omega
  have hn2 : N2 ≤ n := by omega
  have hnLDRC_ge_n : n ≤ theorem10hrNLDRC T7 n := T7.ldrcInputSize_lower n
  have hoverhead_le : T14.overhead (theorem10hrNLDRC T7 n) ≤ c₂ / 2 :=
    hN2 (theorem10hrNLDRC T7 n) (le_trans hn2 hnLDRC_ge_n)
  have hoverhead_nonneg := T14.overhead_nonneg (theorem10hrNLDRC T7 n)
  have hlogInput_le := hN1 n hn1
  have hlogInput_nonneg := theorem10hrq_logInputSize_nonneg n
  calc T14.overhead (theorem10hrNLDRC T7 n) * PCP.logInputSize (theorem10hrNLDRC T7 n)
      ≤ (c₂ / 2) * (2 * PCP.logInputSize n) := by
        apply mul_le_mul hoverhead_le hlogInput_le
          (theorem10hrq_logInputSize_nonneg (theorem10hrNLDRC T7 n)) (by positivity)
    _ = c₂ * PCP.logInputSize n := by ring

/-- The overhead `theorem10hrqOverhead` is `o(logInputSize n)`: under the hypotheses of
`theorem10hrqErrorLogScaleEta_le_loglog_eventual`, for every `c > 0` it is eventually at most
`c * logInputSize n`. The proof bounds three groups of summands by `c / 3 * logInputSize n` each,
with `theorem10hrqBX_sublog`, `theorem10hrq_const_le_c_logInputSize` and
`theorem10hrqOverheadNLDRC_sublog`. -/
theorem theorem10hrqOverhead_sublog (T14 : Theorem14BipartiteLDRCConstruction) (ε : ℕ → ℝ)
    (T7 : Theorem7LowErrorPCPFamily (theorem10hrChoiceEta T14 ε)) {β c₉ : ℝ} (hβ_pos : 0 < β)
    (hc₉_pos : 0 < c₉) (N₀ : ℕ) (hε_floor : ∀ n : ℕ, N₀ ≤ n → c₉ / Real.log n ^ β ≤ ε n)
    (hε_pos : ∀ n, 0 < ε n) :
    ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      theorem10hrqOverhead T14 ε T7 n ≤ c * PCP.logInputSize n := by
  intro c hc_pos
  obtain ⟨N1, hN1⟩ := theorem10hrqBX_sublog T14 ε T7 hβ_pos hc₉_pos (c₀ := c / 3)
    (by linarith) N₀ hε_floor hε_pos
  obtain ⟨N2, hN2⟩ := theorem10hrq_const_le_c_logInputSize
    (E := theorem10hrqSizeD T14 ε T7 + theorem10hrqSizeCgsD T14) (c' := c / 3) (by linarith)
  obtain ⟨N3, hN3⟩ := theorem10hrqOverheadNLDRC_sublog T14 ε T7 hβ_pos hc₉_pos (c₂ := c / 3)
    (by linarith) N₀ hε_floor hε_pos
  refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
  have hn1 : N1 ≤ n := by omega
  have hn2 : N2 ≤ n := by omega
  have hn3 : N3 ≤ n := by omega
  have h1 := hN1 n hn1
  have h2 := hN2 n hn2
  have h3 := hN3 n hn3
  unfold theorem10hrqOverhead
  linarith [h1, h2, h3]

/-- The `Theorem10AssemblyData` of the high-error case of Theorem 10, for error schedule
`theorem10hrEps` at `δ := theorem10hrChoiceDelta T14 ε` and
`H := theorem10hrChoiceCompositionHypotheses ...`, under the hypotheses `0 < ε n < 1` and
`c / (log n)^β ≤ ε n` for `n ≥ N₀`, with `0 < β < T14.α`. The overhead is
`theorem10hrqOverhead` with `size_C := 1` and `size_p := 0`, the size bound is
`theorem10hrqSize_bound`, and the alphabet constants are those of
`theorem10hrqRightAlphabet_bound` and `theorem10hrqLeftAlphabet_bound` (chosen with
`Exists.choose`, since the structure is data). -/
noncomputable def theorem10hrChoiceAssemblyData (T14 : Theorem14BipartiteLDRCConstruction)
    (ε : ℕ → ℝ) (T7 : Theorem7LowErrorPCPFamily (theorem10hrChoiceEta T14 ε)) {β c : ℝ}
    (hβ_pos : 0 < β) (hβ_small : β < T14.α) (hc_pos : 0 < c) (N₀ : ℕ)
    (hε_floor : ∀ n : ℕ, N₀ ≤ n → c / Real.log n ^ β ≤ ε n) (hε_pos : ∀ n, 0 < ε n)
    (hε_lt_one : ∀ n, ε n < 1) :
    Theorem10AssemblyData (theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε)
      (theorem10hrChoiceCompositionHypotheses T14 ε T7 hβ_pos hβ_small hc_pos N₀ hε_floor hε_pos
        hε_lt_one)) :=
  let H := theorem10hrChoiceCompositionHypotheses T14 ε T7 hβ_pos hβ_small hc_pos N₀ hε_floor
    hε_pos hε_lt_one
  let hR := theorem10hrqRightAlphabet_bound T14 ε H hε_pos
  let hL := theorem10hrqLeftAlphabet_bound T14 ε H hε_pos hε_lt_one
  { output := theorem10hrBundle T7 T14 (theorem10hrChoiceDelta T14 ε) H
    overhead := theorem10hrqOverhead T14 ε T7
    overhead_nonneg := fun n => theorem10hrqOverhead_nonneg T14 ε T7 (n := n) (hε_pos n)
    overhead_sublog := theorem10hrqOverhead_sublog T14 ε T7 hβ_pos hc_pos N₀ hε_floor hε_pos
    size_C := 1
    size_p := 0
    size_C_pos := one_pos
    size_p_nonneg := le_refl 0
    size_bound := by
      intro n φ hn2
      simpa [one_mul] using
        theorem10hrqSize_bound T14 ε H hε_pos
          (theorem10hrChoiceCompositionHypotheses_N₁_ge_sizeN₀ T14 ε T7 hβ_pos hβ_small hc_pos N₀
            hε_floor hε_pos hε_lt_one) n φ hn2
    leftAlphabet_C := hL.choose
    leftAlphabet_p := hL.choose_spec.choose
    leftAlphabet_C_pos := hL.choose_spec.choose_spec.1
    leftAlphabet_p_nonneg := hL.choose_spec.choose_spec.2.1
    leftAlphabet_bound := hL.choose_spec.choose_spec.2.2
    rightAlphabet_C := hR.choose
    rightAlphabet_C_pos := hR.choose_spec.1
    rightAlphabet_bound := hR.choose_spec.2 }

end

end
end PCP.MRTwoQuery
