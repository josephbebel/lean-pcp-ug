import PCP.MRTwoQuery.Theorem14.BudgetLeaves

/-!
# Theorem 14: size, degree and alphabet bounds, and the almost-linear size core

Bounds on the parameters of the composed construction in the proof of Theorem 14 of
Moshkovitz–Raz (MR), *Two Query PCP with Sub-Constant Error*:

* the left-alphabet and left-degree bounds `theorem14_composed_leftAlphabet_le` and
  `theorem14_composed_leftDegree_le`, and the bound `theorem14_rightAlphabetPrime_log_le` on the
  logarithm of the alphabet prime;
* the constants of the code-small and inner terms of the `δ_min` bound, and the §9.4 conditions
  `theorem14_innerDelta_prime_branch`, `theorem14_innerDelta_delta_branch` and
  `theorem14_innerCode_pmin_floor`;
* the family-uniform raw-size constant `theorem14_balancedRawSize_capped_uniform`;
* the almost-linear size bound: `theorem14_almostLinearSize_grid_residual`,
  `theorem14_almostLinearSize_factorExponents_grid` and `theorem14_almostLinearSize_core`, with
  the algebraic parts `theorem14_size_productAssembly` and `theorem14_almostLinearSize_core_pure`;
* the fact-2 bound `theorem14_log_fieldBudgetT14_loglog_le` on the logarithm of the field budget,
  and its combination `theorem14_fact2_combine` into `log |F| ≤ KF·loglog n + (log n)^α`.

The eight numbered size facts are listed in the module docstring of `Theorem14.Envelopes`.
-/

namespace PCP.MRTwoQuery
section

noncomputable section
/-- The left-alphabet bound of Theorem 14: for `0 < ε < 1`, if `T(Δ)^3 ≤ errorPolyScale ε ^ R`
(`R = theorem14RightDegreeConstant`) and `logNatSize |L| ≤ A·errorLogScale ε`
(`A = theorem14RightAlphabetConstant`), then
`degLeft_out · block_in · 2·logNatSize |L| ≤ theorem14LeftAlphabetConstant · k ·
inverseErrorScale ε ^ theorem14LeftAlphabetExponent`. -/
theorem theorem14_composed_leftAlphabet_le
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hTcube :
      (((family.toRightDegreeReductionProfile.T input.input.Delta ^ (3 : ℕ) : ℕ) : ℝ) ≤
        Real.rpow (errorPolyScale ε) (theorem14RightDegreeConstant family)))
    (hlogL :
      PCP.logNatSize input.input.source.subfieldCard ≤
        theorem14RightAlphabetConstant family * errorLogScale ε) :
    (data.composition.outer.params.degLeft : ℝ) *
        (data.composition.inner.params.block : ℝ) *
          (2 * PCP.logNatSize input.input.source.subfieldCard) ≤
      theorem14LeftAlphabetConstant family * (input.input.tupleArity : ℝ) *
        Real.rpow (PCP.inverseErrorScale ε) (theorem14LeftAlphabetExponent family) := by
  let A : ℝ := theorem14RightAlphabetConstant family
  let P : ℝ := theorem14LeftAlphabetExponent family
  let B : ℝ := errorPolyScale ε
  let X : ℝ := PCP.inverseErrorScale ε
  let T8 : ℝ :=
    ((family.toRightDegreeReductionProfile.T input.input.Delta ^ (8 : ℕ) : ℕ) : ℝ)
  let kR : ℝ := input.input.tupleArity
  have hApos : 0 < A := by
    dsimp [A]
    exact theorem14RightAlphabetConstant_pos family
  have hAnonneg : 0 ≤ A := le_of_lt hApos
  have hPnonneg : 0 ≤ P := by
    dsimp [P]
    exact theorem14LeftAlphabetExponent_nonneg family
  have hBpos : 0 < B := by
    dsimp [B]
    exact lt_trans zero_lt_two (theorem14_errorPolyScale_gt_two hε0)
  have hXpos : 0 < X := by
    dsimp [X]
    unfold PCP.inverseErrorScale
    positivity
  have hkR_nonneg : 0 ≤ kR := by
    dsimp [kR]
    positivity
  have hlogL_nonneg :
      0 ≤ PCP.logNatSize input.input.source.subfieldCard :=
    le_of_lt (logNatSize_pos _)
  have hcore := data.composed_leftAlphabet_factor_le_T_eight
  have hlog_to_B :
      PCP.logNatSize input.input.source.subfieldCard ≤ A * B := by
    have hscale : errorLogScale ε ≤ B := by
      dsimp [B]
      exact theorem14_errorLogScale_le_errorPolyScale hε0
    calc
      PCP.logNatSize input.input.source.subfieldCard
          ≤ A * errorLogScale ε := by
            exact hlogL
      _ ≤ A * B := mul_le_mul_of_nonneg_left hscale hAnonneg
  have htwoLog :
      2 * PCP.logNatSize input.input.source.subfieldCard ≤ 2 * A * B := by
    simpa [mul_assoc] using two_mul_le_two_mul_right hlog_to_B
  have hT8 :
      T8 ≤ Real.rpow B (3 * theorem14RightDegreeConstant family) := by
    dsimp [T8, B]
    exact theorem14_T_eight_le_errorPolyScale_of_T_cube
      family.toRightDegreeReductionProfile hε0 hTcube
  have hcore_nonneg_right : 0 ≤ 8 * T8 * kR := by
    dsimp [T8, kR]
    positivity
  have htwoLog_nonneg : 0 ≤ 2 * PCP.logNatSize input.input.source.subfieldCard :=
    two_mul_nonneg_of_nonneg hlogL_nonneg
  have hfirst :
      (data.composition.outer.params.degLeft : ℝ) *
          (data.composition.inner.params.block : ℝ) *
            (2 * PCP.logNatSize input.input.source.subfieldCard) ≤
        (8 * T8 * kR) * (2 * A * B) := by
    exact mul_le_mul hcore htwoLog htwoLog_nonneg hcore_nonneg_right
  have hfactor_nonneg : 0 ≤ 16 * A * kR * B := by positivity
  have hBpow :
      Real.rpow B (3 * theorem14RightDegreeConstant family) * B =
        Real.rpow B P := by
    calc
      Real.rpow B (3 * theorem14RightDegreeConstant family) * B =
          Real.rpow B (3 * theorem14RightDegreeConstant family) * Real.rpow B 1 := by
            simp [Real.rpow_one]
      _ = Real.rpow B (3 * theorem14RightDegreeConstant family + 1) := by
            show B ^ (3 * theorem14RightDegreeConstant family) * B ^ (1 : ℝ) =
              B ^ (3 * theorem14RightDegreeConstant family + 1)
            rw [← Real.rpow_add hBpos]
      _ = Real.rpow B P := by
            dsimp [P, theorem14LeftAlphabetExponent]
  have hpoly :
      (8 * T8 * kR) * (2 * A * B) ≤ 16 * A * kR * Real.rpow B P := by
    calc
      (8 * T8 * kR) * (2 * A * B) = T8 * (16 * A * kR * B) := by ring
      _ ≤ Real.rpow B (3 * theorem14RightDegreeConstant family) *
            (16 * A * kR * B) :=
          mul_le_mul_of_nonneg_right hT8 hfactor_nonneg
      _ = 16 * A * kR * (Real.rpow B (3 * theorem14RightDegreeConstant family) * B) := by
          ring
      _ = 16 * A * kR * Real.rpow B P := by rw [hBpow]
  have hB_to_X :
      Real.rpow B P ≤ Real.rpow 3 P * Real.rpow X P := by
    dsimp [B, X, P]
    exact theorem14_errorPolyScale_rpow_le_three_inverseErrorScale_rpow
      hε0 hε1 (theorem14LeftAlphabetExponent_nonneg family)
  calc
    (data.composition.outer.params.degLeft : ℝ) *
        (data.composition.inner.params.block : ℝ) *
          (2 * PCP.logNatSize input.input.source.subfieldCard)
        ≤ (8 * T8 * kR) * (2 * A * B) := hfirst
    _ ≤ 16 * A * kR * Real.rpow B P := hpoly
    _ ≤ 16 * A * kR * (Real.rpow 3 P * Real.rpow X P) := by
          exact mul_le_mul_of_nonneg_left hB_to_X (by positivity)
    _ = theorem14LeftAlphabetConstant family * (input.input.tupleArity : ℝ) *
          Real.rpow (PCP.inverseErrorScale ε) (theorem14LeftAlphabetExponent family) := by
          dsimp [A, P, X, kR, theorem14LeftAlphabetConstant]
          ring

/-- `leftDegree` helper: squaring the cube bound gives `T^6 ≤ B^(2R)`. -/
theorem theorem14_leftDegree_T6_le
    {T B R : ℝ} (hTnonneg : 0 ≤ T) (hBpos : 0 < B)
    (hTcubeReal : T ^ (3 : ℕ) ≤ Real.rpow B R) :
    T ^ (6 : ℕ) ≤ Real.rpow B (2 * R) := by
  have hcube_sq :
      (T ^ (3 : ℕ)) ^ (2 : ℕ) ≤
        (Real.rpow B R) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (pow_nonneg hTnonneg _) hTcubeReal 2
  have hBsq :
      (Real.rpow B R) ^ (2 : ℕ) = Real.rpow B (2 * R) := by
    calc
      (Real.rpow B R) ^ (2 : ℕ) = Real.rpow (Real.rpow B R) (2 : ℝ) :=
        (Real.rpow_natCast (Real.rpow B R) 2).symm
      _ = Real.rpow B (R * 2) :=
        (Real.rpow_mul (le_of_lt hBpos) R (2 : ℝ)).symm
      _ = Real.rpow B (2 * R) := by ring_nf
  calc
    T ^ (6 : ℕ) = (T ^ (3 : ℕ)) ^ (2 : ℕ) := by ring
    _ ≤ (Real.rpow B R) ^ (2 : ℕ) := hcube_sq
    _ = Real.rpow B (2 * R) := hBsq

/-- `leftDegree` helper: `T^4 ≤ B^(2R)` (pad `T^4` up to `T^6` with `T^2 ≥ 1`). -/
theorem theorem14_leftDegree_T4_le
    {T : ℕ} {B R : ℝ} (hTposNat : 0 < T) (hBpos : 0 < B)
    (hTcubeReal : ((T : ℝ)) ^ (3 : ℕ) ≤ Real.rpow B R) :
    (((T ^ (4 : ℕ) : ℕ) : ℝ)) ≤ Real.rpow B (2 * R) := by
  have hTone : (1 : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hTposNat
  have hTnonneg : 0 ≤ (T : ℝ) := by positivity
  have hT6le := theorem14_leftDegree_T6_le hTnonneg hBpos hTcubeReal
  have hpow : (T : ℝ) ^ (4 : ℕ) ≤ (T : ℝ) ^ (6 : ℕ) := by
    calc
      (T : ℝ) ^ (4 : ℕ) = (T : ℝ) ^ (4 : ℕ) * 1 := by ring
      _ ≤ (T : ℝ) ^ (4 : ℕ) * ((T : ℝ) ^ (2 : ℕ)) := by
            exact mul_le_mul_of_nonneg_left
              (by
                have hT2 : (1 : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) :=
                  one_le_pow₀ hTone
                exact hT2)
              (pow_nonneg hTnonneg _)
      _ = (T : ℝ) ^ (6 : ℕ) := by ring
  calc
    (((T ^ (4 : ℕ) : ℕ) : ℝ)) = (T : ℝ) ^ (4 : ℕ) := by
      norm_num [Nat.cast_pow]
    _ ≤ (T : ℝ) ^ (6 : ℕ) := hpow
    _ ≤ Real.rpow B (2 * R) := hT6le

/-- `leftDegree` helper: `T^5 ≤ B^(2R)` (pad `T^5` up to `T^6` with `T ≥ 1`). -/
theorem theorem14_leftDegree_T5_le
    {T : ℕ} {B R : ℝ} (hTposNat : 0 < T) (hBpos : 0 < B)
    (hTcubeReal : ((T : ℝ)) ^ (3 : ℕ) ≤ Real.rpow B R) :
    (((T ^ (5 : ℕ) : ℕ) : ℝ)) ≤ Real.rpow B (2 * R) := by
  have hTone : (1 : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hTposNat
  have hTnonneg : 0 ≤ (T : ℝ) := by positivity
  have hT6le := theorem14_leftDegree_T6_le hTnonneg hBpos hTcubeReal
  have hpow : (T : ℝ) ^ (5 : ℕ) ≤ (T : ℝ) ^ (6 : ℕ) := by
    calc
      (T : ℝ) ^ (5 : ℕ) = (T : ℝ) ^ (5 : ℕ) * 1 := by ring
      _ ≤ (T : ℝ) ^ (5 : ℕ) * (T : ℝ) := by
            exact mul_le_mul_of_nonneg_left hTone (pow_nonneg hTnonneg _)
      _ = (T : ℝ) ^ (6 : ℕ) := by ring
  calc
    (((T ^ (5 : ℕ) : ℕ) : ℝ)) = (T : ℝ) ^ (5 : ℕ) := by
      norm_num [Nat.cast_pow]
    _ ≤ (T : ℝ) ^ (6 : ℕ) := hpow
    _ ≤ Real.rpow B (2 * R) := hT6le

/-- `leftDegree` helper: `log(T^5) ≤ 2·R·kR·B^P` (log of the `T^5` factor, absorbed into the
`kR`-scaled `B^P` envelope via `log B ≤ B ≤ B^P`). -/
theorem theorem14_leftDegree_logT5_le
    {T : ℕ} {B R P kR : ℝ} (hTposNat : 0 < T) (hRpos : 0 < R) (hBgt2 : 2 < B)
    (hP_eq : P = 2 * R + 1) (hkR_one : 1 ≤ kR)
    (hTcubeReal : ((T : ℝ)) ^ (3 : ℕ) ≤ Real.rpow B R) :
    Real.log (((T ^ (5 : ℕ) : ℕ) : ℝ)) ≤ 2 * R * kR * Real.rpow B P := by
  have hBpos : 0 < B := by linarith
  have hBone : 1 ≤ B := by linarith
  have hlogB_le_B : Real.log B ≤ B := by
    have hlog := Real.log_le_sub_one_of_pos hBpos
    linarith
  have hT5le := theorem14_leftDegree_T5_le hTposNat hBpos hTcubeReal
  have hT5pos : 0 < (((T ^ (5 : ℕ) : ℕ) : ℝ)) := by
    exact_mod_cast pow_pos hTposNat 5
  have hlogT5 :
      Real.log (((T ^ (5 : ℕ) : ℕ) : ℝ)) ≤ (2 * R) * Real.log B := by
    calc
      Real.log (((T ^ (5 : ℕ) : ℕ) : ℝ))
          ≤ Real.log (Real.rpow B (2 * R)) :=
            Real.log_le_log hT5pos hT5le
      _ = (2 * R) * Real.log B := by
            exact Real.log_rpow hBpos (2 * R)
  have hB_le_Bp : B ≤ Real.rpow B P := by
    calc
      B = Real.rpow B (1 : ℝ) := (Real.rpow_one B).symm
      _ ≤ Real.rpow B P := by
            apply Real.rpow_le_rpow_of_exponent_le hBone
            rw [hP_eq]
            exact one_le_two_mul_add_one_of_pos hRpos
  have hkR_nonneg : 0 ≤ kR := le_trans (by norm_num) hkR_one
  have hlog_step : (2 * R) * Real.log B ≤ (2 * R) * B := by
    exact mul_le_mul_of_nonneg_left hlogB_le_B (two_mul_nonneg_of_pos hRpos)
  have hB_step : (2 * R) * B ≤ (2 * R) * Real.rpow B P :=
    mul_le_mul_of_nonneg_left hB_le_Bp (two_mul_nonneg_of_pos hRpos)
  calc
    Real.log (((T ^ (5 : ℕ) : ℕ) : ℝ)) ≤ (2 * R) * Real.log B := hlogT5
    _ ≤ (2 * R) * B := hlog_step
    _ ≤ (2 * R) * Real.rpow B P := hB_step
    _ ≤ 2 * R * kR * Real.rpow B P := by
          have hfactor_nonneg : 0 ≤ 2 * R * Real.rpow B P := by
            exact mul_nonneg (two_mul_nonneg_of_pos hRpos)
              (Real.rpow_nonneg (le_of_lt hBpos) P)
          calc
            (2 * R) * Real.rpow B P =
                (2 * R * Real.rpow B P) * 1 := by ring
            _ ≤ (2 * R * Real.rpow B P) * kR :=
                  mul_le_mul_of_nonneg_left hkR_one hfactor_nonneg
            _ = 2 * R * kR * Real.rpow B P := by ring

/-- `leftDegree` helper: the exponent `E = T^4·kR + 5` is at most `6·kR·B^(2R)`. -/
theorem theorem14_leftDegree_E_le
    {T : ℕ} {B R E kR : ℝ}
    (hE_shape : E = (((T ^ (4 : ℕ) : ℕ) : ℝ) * kR + 5))
    (hTk_one : (1 : ℝ) ≤ ((T ^ (4 : ℕ) : ℕ) : ℝ) * kR)
    (hT4le : (((T ^ (4 : ℕ) : ℕ) : ℝ)) ≤ Real.rpow B (2 * R))
    (hkR_nonneg : 0 ≤ kR) :
    E ≤ 6 * kR * Real.rpow B (2 * R) := by
  have hcore :
      (((T ^ (4 : ℕ) : ℕ) : ℝ) * kR + 5) ≤
        6 * (((T ^ (4 : ℕ) : ℕ) : ℝ) * kR) :=
    six_mul_core_bound hTk_one
  have hmul :
      ((T ^ (4 : ℕ) : ℕ) : ℝ) * kR ≤ Real.rpow B (2 * R) * kR :=
    mul_le_mul_of_nonneg_right hT4le hkR_nonneg
  calc
    E = ((T ^ (4 : ℕ) : ℕ) : ℝ) * kR + 5 := hE_shape
    _ ≤ 6 * (((T ^ (4 : ℕ) : ℕ) : ℝ) * kR) := hcore
    _ ≤ 6 * (Real.rpow B (2 * R) * kR) := by
          exact mul_le_mul_of_nonneg_left hmul (by norm_num)
    _ = 6 * kR * Real.rpow B (2 * R) := by ring

/-- `leftDegree` helper: `E·log L ≤ 6·A·kR·B^P` from `E ≤ 6·kR·B^(2R)`, `log L ≤ A·B`, and
`B^(2R)·B = B^P`. -/
theorem theorem14_leftDegree_ElogL_le
    {B R P A E kR L : ℝ}
    (hBpos : 0 < B) (hP_eq : P = 2 * R + 1) (hkR_nonneg : 0 ≤ kR)
    (hE_le : E ≤ 6 * kR * Real.rpow B (2 * R))
    (hlogL_to_B : Real.log L ≤ A * B)
    (hlogL_nonneg : 0 ≤ Real.log L) :
    E * Real.log L ≤ 6 * A * kR * Real.rpow B P := by
  have hE_rhs_nonneg : 0 ≤ 6 * kR * Real.rpow B (2 * R) := by
    exact mul_nonneg (mul_nonneg (by norm_num) hkR_nonneg)
      (Real.rpow_nonneg (le_of_lt hBpos) (2 * R))
  have hmul := mul_le_mul hE_le hlogL_to_B hlogL_nonneg hE_rhs_nonneg
  have hpow_add :
      Real.rpow B (2 * R) * B = Real.rpow B P := by
    calc
      Real.rpow B (2 * R) * B =
          Real.rpow B (2 * R) * Real.rpow B (1 : ℝ) := by
            simp [Real.rpow_one]
      _ = Real.rpow B (2 * R + 1) :=
            (Real.rpow_add hBpos (2 * R) (1 : ℝ)).symm
      _ = Real.rpow B P := by rw [hP_eq]
  calc
    E * Real.log L
        ≤ (6 * kR * Real.rpow B (2 * R)) * (A * B) := hmul
    _ = 6 * A * kR * (Real.rpow B (2 * R) * B) := by ring
    _ = 6 * A * kR * Real.rpow B P := by rw [hpow_add]

/-- `leftDegree` helper: total log bound `log(T^5·L^E) ≤ (2R + 6A)·kR·B^P`. -/
theorem theorem14_leftDegree_log_total
    {T : ℕ} {B R P A E kR L : ℝ}
    (hT5pos : 0 < (((T ^ (5 : ℕ) : ℕ) : ℝ)))
    (hLpos : 0 < L)
    (hlogT5_final : Real.log (((T ^ (5 : ℕ) : ℕ) : ℝ)) ≤ 2 * R * kR * Real.rpow B P)
    (hElogL : E * Real.log L ≤ 6 * A * kR * Real.rpow B P) :
    Real.log ((((T ^ (5 : ℕ) : ℕ) : ℝ)) * Real.rpow L E) ≤
      (2 * R + 6 * A) * kR * Real.rpow B P := by
  calc
    Real.log
        (((T ^ (5 : ℕ) : ℕ) : ℝ) *
          Real.rpow L E)
        = Real.log (((T ^ (5 : ℕ) : ℕ) : ℝ)) + E * Real.log L := by
          have hmul_log :
              Real.log
                  (((T ^ (5 : ℕ) : ℕ) : ℝ) *
                    Real.rpow L E) =
                Real.log (((T ^ (5 : ℕ) : ℕ) : ℝ)) +
                  Real.log (Real.rpow L E) :=
            Real.log_mul hT5pos.ne' (Real.rpow_pos_of_pos hLpos E).ne'
          have hrpow_log :
              Real.log (Real.rpow L E) = E * Real.log L :=
            Real.log_rpow hLpos E
          rw [hmul_log, hrpow_log]
    _ ≤ 2 * R * kR * Real.rpow B P + 6 * A * kR * Real.rpow B P :=
          add_le_add hlogT5_final hElogL
    _ = (2 * R + 6 * A) * kR * Real.rpow B P := by ring

/-- `leftDegree` helper: the family coefficient gate `2R + 6A ≤ C·log 2` for
`C = theorem14LeftDegreeConstant`. -/
theorem theorem14_leftDegree_coeff_le (family : BipartiteExpanderFamily) :
    2 * theorem14RightDegreeConstant family + 6 * theorem14RightAlphabetConstant family ≤
      theorem14LeftDegreeConstant family * Real.log 2 := by
  dsimp [theorem14LeftDegreeConstant]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrewrite :
      (1 + (2 * theorem14RightDegreeConstant family +
          6 * theorem14RightAlphabetConstant family) / Real.log 2) * Real.log 2 =
        Real.log 2 +
          (2 * theorem14RightDegreeConstant family +
            6 * theorem14RightAlphabetConstant family) := by
    field_simp [ne_of_gt hlog2]
  rw [hrewrite]
  linarith [hlog2]

/-- `leftDegree` helper: rescale the total log bound through the coefficient gate to reach the
`(C·kR·B^P)·log 2` exponent shape. -/
theorem theorem14_leftDegree_log_to_exp
    {B P C A R kR x : ℝ}
    (hBpos : 0 < B) (hkR_nonneg : 0 ≤ kR)
    (hlog_total : x ≤ (2 * R + 6 * A) * kR * Real.rpow B P)
    (hCoeff : 2 * R + 6 * A ≤ C * Real.log 2) :
    x ≤ (C * kR * Real.rpow B P) * Real.log 2 := by
  have hscale_nonneg : 0 ≤ kR * Real.rpow B P :=
    mul_nonneg hkR_nonneg (Real.rpow_nonneg (le_of_lt hBpos) P)
  have hCoeff_scaled :
      (2 * R + 6 * A) * kR * Real.rpow B P ≤
        (C * Real.log 2) * kR * Real.rpow B P := by
    calc
      (2 * R + 6 * A) * kR * Real.rpow B P =
          (2 * R + 6 * A) * (kR * Real.rpow B P) := by ring
      _ ≤ (C * Real.log 2) * (kR * Real.rpow B P) :=
          mul_le_mul_of_nonneg_right hCoeff hscale_nonneg
      _ = (C * Real.log 2) * kR * Real.rpow B P := by ring
  calc
    x ≤ (2 * R + 6 * A) * kR * Real.rpow B P := hlog_total
    _ ≤ (C * Real.log 2) * kR * Real.rpow B P := hCoeff_scaled
    _ = (C * kR * Real.rpow B P) * Real.log 2 := by ring

/-- The exact §9.5/§18 left-degree product is bounded by the Theorem-14 paper shape
`2^(k * poly(1/ε))`. -/
theorem theorem14_composed_leftDegree_le
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input)
    {ε : ℝ} (hε0 : 0 < ε)
    (hTcube :
      (((family.toRightDegreeReductionProfile.T input.input.Delta ^ (3 : ℕ) : ℕ) : ℝ) ≤
        Real.rpow (errorPolyScale ε) (theorem14RightDegreeConstant family)))
    (hlogL :
      PCP.logNatSize input.input.source.subfieldCard ≤
        theorem14RightAlphabetConstant family * errorLogScale ε) :
    ((data.toR2Data.composed.algorithm.params.degLeft : ℕ) : ℝ) ≤
      Real.rpow (2 : ℝ)
        (theorem14LeftDegreeConstant family * (input.input.tupleArity : ℝ) *
          Real.rpow (errorPolyScale ε) (theorem14LeftDegreeExponent family)) := by
  let R : ℝ := theorem14RightDegreeConstant family
  let A : ℝ := theorem14RightAlphabetConstant family
  let C : ℝ := theorem14LeftDegreeConstant family
  let P : ℝ := theorem14LeftDegreeExponent family
  let B : ℝ := errorPolyScale ε
  let T : ℕ := family.toRightDegreeReductionProfile.T input.input.Delta
  let L : ℕ := input.input.source.subfieldCard
  let kR : ℝ := input.input.tupleArity
  let E : ℝ := (((T ^ (4 : ℕ) * input.input.tupleArity + 2 + 1 : ℕ) : ℝ) + 2)
  have hproduct :
      ((data.toR2Data.composed.algorithm.params.degLeft : ℕ) : ℝ) ≤
        ((T ^ (5 : ℕ) : ℕ) : ℝ) * Real.rpow (L : ℝ) E := by
    dsimp [T, L, E]
    simpa using Lemma95R2ProducerData.composed_degLeft_le_T_five_mul_subfield_pow data
  have hRpos : 0 < R := by
    dsimp [R]
    exact theorem14RightDegreeConstant_pos family
  have hApos : 0 < A := by
    dsimp [A]
    exact theorem14RightAlphabetConstant_pos family
  have hAnonneg : 0 ≤ A := le_of_lt hApos
  have hP_eq : P = 2 * R + 1 := by
    dsimp [P, R, theorem14LeftDegreeExponent]
  have hBgt2 : 2 < B := by
    dsimp [B]
    exact theorem14_errorPolyScale_gt_two hε0
  have hBpos : 0 < B := by linarith
  have hTposNat : 0 < T := by
    dsimp [T]
    exact family.toRightDegreeReductionProfile.T_pos input.input.Delta
  have hLone_nat : 1 ≤ L := by
    dsimp [L]
    exact le_of_lt input.input.source.one_lt_subfieldCard
  have hLgt1 : (1 : ℝ) < (L : ℝ) := by
    dsimp [L]
    exact_mod_cast input.input.source.one_lt_subfieldCard
  have hLpos : 0 < (L : ℝ) := by linarith
  have hkR_one : 1 ≤ kR := by
    dsimp [kR]
    exact_mod_cast input.input.one_le_tupleArity
  have hkR_nonneg : 0 ≤ kR := le_trans (by norm_num) hkR_one
  have hTcubeReal : (T : ℝ) ^ (3 : ℕ) ≤ Real.rpow B R := by
    dsimp [T, B, R]
    simpa [Nat.cast_pow] using hTcube
  have hT4le := theorem14_leftDegree_T4_le hTposNat hBpos hTcubeReal
  have hT5pos : 0 < (((T ^ (5 : ℕ) : ℕ) : ℝ)) := by
    exact_mod_cast pow_pos hTposNat 5
  have hlogT5_final :=
    theorem14_leftDegree_logT5_le hTposNat hRpos hBgt2 hP_eq hkR_one hTcubeReal
  have hE_shape :
      E = (((T ^ (4 : ℕ) : ℕ) : ℝ) * kR + 5) := by
    dsimp [E, kR]
    norm_num [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    ring
  have hTk_nat_pos : 0 < T ^ (4 : ℕ) * input.input.tupleArity :=
    Nat.mul_pos (pow_pos hTposNat 4)
      (lt_of_lt_of_le Nat.zero_lt_one input.input.one_le_tupleArity)
  have hTk_one :
      (1 : ℝ) ≤ (((T ^ (4 : ℕ) * input.input.tupleArity : ℕ) : ℝ)) := by
    exact_mod_cast Nat.succ_le_of_lt hTk_nat_pos
  have hsame :
      (((T ^ (4 : ℕ) * input.input.tupleArity : ℕ) : ℝ)) =
        ((T ^ (4 : ℕ) : ℕ) : ℝ) * kR := by
    dsimp [kR]
    norm_num [Nat.cast_mul]
  have hE_le := theorem14_leftDegree_E_le hE_shape (hsame ▸ hTk_one) hT4le hkR_nonneg
  have hlogL_to_B : Real.log (L : ℝ) ≤ A * B := by
    have hscale : errorLogScale ε ≤ B := by
      dsimp [B]
      exact theorem14_errorLogScale_le_errorPolyScale hε0
    calc
      Real.log (L : ℝ) ≤ PCP.logNatSize L :=
        logNatSize_nat_log_le hLone_nat
      _ ≤ A * errorLogScale ε := hlogL
      _ ≤ A * B := mul_le_mul_of_nonneg_left hscale hAnonneg
  have hlogL_nonneg : 0 ≤ Real.log (L : ℝ) :=
    le_of_lt (Real.log_pos hLgt1)
  have hElogL :=
    theorem14_leftDegree_ElogL_le hBpos hP_eq hkR_nonneg hE_le hlogL_to_B hlogL_nonneg
  have hlog_total :=
    theorem14_leftDegree_log_total hT5pos hLpos hlogT5_final hElogL
  have hCoeff :
      2 * R + 6 * A ≤ C * Real.log 2 := by
    dsimp [C, R, A]
    exact theorem14_leftDegree_coeff_le family
  have hlog_to_exp :=
    theorem14_leftDegree_log_to_exp hBpos hkR_nonneg hlog_total hCoeff
  exact le_trans hproduct (by
    apply Real.le_rpow_of_log_le (by norm_num : (0 : ℝ) < 2)
    exact hlog_to_exp)

/-- The alphabet prime `p` satisfies `logNatSize p ≤ theorem14RightAlphabetConstant ·
errorLogScale ε` whenever `p` is at most twice the prime budget (the maximum of `65`, the two
prime budgets and the inner prime budget). -/
theorem theorem14_rightAlphabetPrime_log_le
    (family : BipartiteExpanderFamily) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {p : ℕ}
    (hpUpper :
      p ≤ 2 * max 1
        (max 65
          (max
            (max (theorem14PrimeBudgetMin ε) (theorem14PrimeCodeBudgetMin ε))
            (theorem14RealRpowBudgetMin ε
              (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile)
              (((1 : ℝ) / 12) * ((1 : ℝ) / 787)))))) :
    PCP.logNatSize p ≤ theorem14RightAlphabetConstant family * errorLogScale ε := by
  let B1 : ℕ := theorem14PrimeBudgetMin ε
  let B2 : ℕ := theorem14PrimeCodeBudgetMin ε
  let eL : ℝ := ((1 : ℝ) / 12) * ((1 : ℝ) / 787)
  let B3 : ℕ :=
    theorem14RealRpowBudgetMin ε
      (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile) eL
  have hB1 : 1 ≤ B1 := by
    dsimp [B1, theorem14PrimeBudgetMin]
    rw [Nat.one_le_ceil_iff]
    positivity
  have hB2 : 1 ≤ B2 := by
    dsimp [B2, theorem14PrimeCodeBudgetMin, theorem14PrimeBudgetMin,
      theorem14CodeAbsorptionConstant]
    rw [Nat.one_le_ceil_iff]
    positivity
  have hB3 : 1 ≤ B3 := by
    dsimp [B3, theorem14RealRpowBudgetMin]
    rw [Nat.one_le_ceil_iff]
    have hCpos := theorem14InnerAbsorptionConstant_pos family.toRightDegreeReductionProfile
    positivity
  have hB12 : max B1 B2 ≤ B1 * B2 := max_le_mul_of_one_le hB1 hB2
  have hB12_one : 1 ≤ max B1 B2 := le_trans hB1 (le_max_left _ _)
  have hB123 :
      max (max B1 B2) B3 ≤ (B1 * B2) * B3 := by
    calc
      max (max B1 B2) B3 ≤ (max B1 B2) * B3 :=
        max_le_mul_of_one_le hB12_one hB3
      _ ≤ (B1 * B2) * B3 := Nat.mul_le_mul_right _ hB12
  have hB123_one : 1 ≤ max (max B1 B2) B3 := le_trans hB12_one (le_max_left _ _)
  have hpmin_prod :
      max 65 (max (max B1 B2) B3) ≤ 65 * ((B1 * B2) * B3) := by
    calc
      max 65 (max (max B1 B2) B3) ≤ 65 * max (max B1 B2) B3 :=
        max_le_mul_of_one_le (by norm_num : 1 ≤ 65) hB123_one
      _ ≤ 65 * ((B1 * B2) * B3) := Nat.mul_le_mul_left _ hB123
  have hpmin_one : 1 ≤ max 65 (max (max B1 B2) B3) :=
    le_trans (by norm_num : 1 ≤ 65) (le_max_left _ _)
  let P : ℕ := 2 * (65 * ((B1 * B2) * B3))
  have hp_prod : p ≤ P := by
    dsimp [P, B1, B2, B3, eL] at hpUpper ⊢
    calc
      p ≤ 2 * max 1
          (max 65
            (max
              (max (theorem14PrimeBudgetMin ε) (theorem14PrimeCodeBudgetMin ε))
              (theorem14RealRpowBudgetMin ε
                (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile)
                (((1 : ℝ) / 12) * ((1 : ℝ) / 787))))) := hpUpper
      _ = 2 * max 65
          (max
            (max (theorem14PrimeBudgetMin ε) (theorem14PrimeCodeBudgetMin ε))
            (theorem14RealRpowBudgetMin ε
              (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile)
              (((1 : ℝ) / 12) * ((1 : ℝ) / 787)))) := by
        rw [Nat.max_eq_right hpmin_one]
      _ ≤ 2 * (65 *
          (((theorem14PrimeBudgetMin ε) * (theorem14PrimeCodeBudgetMin ε)) *
            theorem14RealRpowBudgetMin ε
              (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile)
              (((1 : ℝ) / 12) * ((1 : ℝ) / 787)))) := by
        exact Nat.mul_le_mul_left _ hpmin_prod
  have hP_ge_two : 2 ≤ P := by
    dsimp [P]
    exact Nat.le_mul_of_pos_right 2 (Nat.mul_pos (by norm_num) (Nat.mul_pos
      (Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one hB1) (lt_of_lt_of_le Nat.zero_lt_one hB2))
      (lt_of_lt_of_le Nat.zero_lt_one hB3)))
  have hlogP :
      PCP.logNatSize p ≤ Real.log (P : ℝ) := by
    unfold PCP.logNatSize
    apply Real.log_le_log
    · have h2 : (2 : ℕ) ≤ Nat.max p 2 := le_max_right _ _
      have h2r : (2 : ℝ) ≤ ((Nat.max p 2 : ℕ) : ℝ) := by exact_mod_cast h2
      linarith
    · rw [Nat.cast_max]
      exact max_le (by exact_mod_cast hp_prod) (by exact_mod_cast hP_ge_two)
  have hB1pos : 0 < (B1 : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hB1
  have hB2pos : 0 < (B2 : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hB2
  have hB3pos : 0 < (B3 : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hB3
  have hlogP_expand :
      Real.log (P : ℝ) ≤
        Real.log (2 * 65 : ℝ)
          + PCP.logNatSize B1 + PCP.logNatSize B2 + PCP.logNatSize B3 := by
    have hcast :
        (P : ℝ) = (2 * 65 : ℝ) * (B1 : ℝ) * (B2 : ℝ) * (B3 : ℝ) := by
      dsimp [P]
      norm_num
      ring
    rw [hcast]
    rw [show (2 * 65 : ℝ) * (B1 : ℝ) * (B2 : ℝ) * (B3 : ℝ) =
        (((2 * 65 : ℝ) * (B1 : ℝ)) * (B2 : ℝ)) * (B3 : ℝ) by ring]
    rw [Real.log_mul
      (mul_ne_zero
        (mul_ne_zero (by norm_num : (2 * 65 : ℝ) ≠ 0) (ne_of_gt hB1pos))
        (ne_of_gt hB2pos))
      (ne_of_gt hB3pos)]
    rw [Real.log_mul
      (mul_ne_zero (by norm_num : (2 * 65 : ℝ) ≠ 0) (ne_of_gt hB1pos))
      (ne_of_gt hB2pos)]
    rw [Real.log_mul (by norm_num : (2 * 65 : ℝ) ≠ 0) (ne_of_gt hB1pos)]
    have hL1 := logNatSize_nat_log_le hB1
    have hL2 := logNatSize_nat_log_le hB2
    have hL3 := logNatSize_nat_log_le hB3
    linarith
  have hB1log :
      PCP.logNatSize B1 ≤ theorem14LogBudgetConstant 1 787 * errorLogScale ε := by
    dsimp [B1]
    exact theorem14_primeBudget_log_le hε0 hε1
  have hB2log :
      PCP.logNatSize B2 ≤
        theorem14LogBudgetConstant theorem14CodeAbsorptionConstant 787 * errorLogScale ε := by
    dsimp [B2]
    exact theorem14_primeCodeBudget_log_le hε0 hε1
  have heL_pos : 0 < eL := by
    dsimp [eL]
    norm_num
  have hB3log :
      PCP.logNatSize B3 ≤
        theorem14LogBudgetConstant
            (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile) eL⁻¹ *
          errorLogScale ε := by
    dsimp [B3]
    exact theorem14_realRpowBudget_log_le hε0 hε1
      (theorem14InnerAbsorptionConstant_one_le family.toRightDegreeReductionProfile) heL_pos
  have hscale_pos : 0 < errorLogScale ε := errorLogScale_pos hε0
  have hconstLog :
      Real.log (2 * 65 : ℝ) ≤
        (Real.log (2 * 65 : ℝ) / Real.log 2) * errorLogScale ε := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_const_nonneg : 0 ≤ Real.log (2 * 65 : ℝ) :=
      Real.log_nonneg (by norm_num)
    have hlog2_le : Real.log 2 ≤ errorLogScale ε := log_two_le_errorLogScale hε0
    exact log_le_div_log_two_mul_scale hlog_const_nonneg hlog2_le hlog2_pos
  have hcoeff_le :
      Real.log (2 * 65 : ℝ) / Real.log 2
        + theorem14LogBudgetConstant 1 787
        + theorem14LogBudgetConstant theorem14CodeAbsorptionConstant 787
        + theorem14LogBudgetConstant
            (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile) eL⁻¹
        ≤ theorem14RightAlphabetConstant family := by
    unfold theorem14RightAlphabetConstant
    have hA : Real.log (2 * 65 : ℝ) / Real.log 2 ≤
        max 0 (Real.log (2 * 65 : ℝ) / Real.log 2) := le_max_right _ _
    have hB : theorem14LogBudgetConstant 1 787 ≤
        max 0 (theorem14LogBudgetConstant 1 787) := le_max_right _ _
    have hC : theorem14LogBudgetConstant theorem14CodeAbsorptionConstant 787 ≤
        max 0 (theorem14LogBudgetConstant theorem14CodeAbsorptionConstant 787) :=
      le_max_right _ _
    have hD :
        theorem14LogBudgetConstant
            (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile) eL⁻¹ ≤
          max 0
            (theorem14LogBudgetConstant
              (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile)
              (((1 : ℝ) / 12) * ((1 : ℝ) / 787))⁻¹) := by
      dsimp [eL]
      exact le_max_right _ _
    linarith
  calc
    PCP.logNatSize p ≤ Real.log (P : ℝ) := hlogP
    _ ≤ Real.log (2 * 65 : ℝ)
          + PCP.logNatSize B1 + PCP.logNatSize B2 + PCP.logNatSize B3 :=
        hlogP_expand
    _ ≤ (Real.log (2 * 65 : ℝ) / Real.log 2
          + theorem14LogBudgetConstant 1 787
          + theorem14LogBudgetConstant theorem14CodeAbsorptionConstant 787
          + theorem14LogBudgetConstant
              (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile) eL⁻¹)
          * errorLogScale ε := by
        exact four_log_budget_sum_le hconstLog hB1log hB2log hB3log
    _ ≤ theorem14RightAlphabetConstant family * errorLogScale ε :=
        mul_le_mul_of_nonneg_right hcoeff_le (le_of_lt hscale_pos)

/-- The constant of the code-small (BAD₂) witness of the balanced Theorem 14 construction is at
most `theorem14CodeAbsorptionConstant`. -/
theorem theorem14_innerCodeSmall_constant_le
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    (Lemma95R2ProducerData.innerCodeSmallFinalWitness_fromLemma93TargetBound
      (lemma95_r2ProducerData_balanced_def family input externals)).constant ≤
      theorem14CodeAbsorptionConstant := by
  let pd := lemma95_r2ProducerData_balanced_def family input externals
  have hc : lemma181ExplicitExponent pd.composition.toLemma181Input = 1 / 787 :=
    pd_c_eq family input externals
  have hconst :
      pd.composition.toLemma181Input.inner_list_polynomial.constant = 2 :=
    pd_composition_inner_list_constant_eq family input externals
  have hexp :
      pd.composition.toLemma181Input.inner_list_polynomial.exponent = 7 :=
    pd_composition_inner_list_exponent_eq family input externals
  change Real.rpow
      (2 * ((pd.composition.toLemma181Input.inner_list_polynomial.constant + 2) *
        (pd.composition.toLemma181Input.inner_list_polynomial.constant *
          Real.rpow (pd.composition.toLemma181Input.inner_list_polynomial.constant + 2)
            pd.composition.toLemma181Input.inner_list_polynomial.exponent)))
      (lemma181ExplicitExponent pd.composition.toLemma181Input) ≤
    theorem14CodeAbsorptionConstant
  rw [hconst, hexp, hc]
  rw [show Real.rpow (2 + 2 : ℝ) (7 : ℝ) = ((4 : ℝ) ^ (7 : ℕ)) by
    norm_num [Real.rpow_natCast]]
  norm_num [theorem14CodeAbsorptionConstant]
  exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)

/-- The constant of the raw inner §18 term of the `δ_min` bound is at most a constant depending
only on the family. -/
theorem theorem14_innerDeltaMinRpow_constant_le
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    (Lemma95R2ProducerData.innerDeltaMinRpowFinalWitness
      (lemma95_r2ProducerData_balanced_def family input externals)).constant ≤
      theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile := by
  let pd := lemma95_r2ProducerData_balanced_def family input externals
  let Cval : ℝ :=
    max (Real.sqrt 2)
      (Real.rpow (1 / family.toRightDegreeReductionProfile.T_theta_linear.choose)
        (1 - family.toRightDegreeReductionProfile.alpha))
  have hc : lemma181ExplicitExponent pd.composition.toLemma181Input = 1 / 787 :=
    pd_c_eq family input externals
  have hconst : pd.innerOutput.deltaMin_bound.constant = Cval := by
    unfold Cval
    exact pd_innerOutput_deltaMin_constant_eq family input externals
  have hCval_ge_one : (1 : ℝ) ≤ Cval := by
    unfold Cval
    exact le_trans (le_of_lt Real.one_lt_sqrt_two) (le_max_left _ _)
  change Real.rpow (1 * pd.innerOutput.deltaMin_bound.constant)
      (lemma181ExplicitExponent pd.composition.toLemma181Input) ≤
    theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile
  rw [one_mul, hconst, hc]
  unfold theorem14InnerAbsorptionConstant
  change Real.rpow Cval ((1 : ℝ) / 787) ≤ 4 * Cval
  have hinnerExp_le_one : ((1 : ℝ) / 787) ≤ 1 := by norm_num
  calc
    Real.rpow Cval ((1 : ℝ) / 787) ≤ Cval :=
      Real.rpow_le_self_of_one_le (x := Cval) (y := (1 : ℝ) / 787) hCval_ge_one
        hinnerExp_le_one
    _ ≤ 4 * Cval := four_mul_le_of_one_le hCval_ge_one

/-- The constant of the inner-threshold §18 term of the `δ_min` bound is at most a constant
depending only on the family. -/
theorem theorem14_innerSmall_constant_le
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    (Lemma95R2ProducerData.innerSmallFinalWitness
      (lemma95_r2ProducerData_balanced_def family input externals)).constant ≤
      theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile := by
  let pd := lemma95_r2ProducerData_balanced_def family input externals
  let Cval : ℝ :=
    max (Real.sqrt 2)
      (Real.rpow (1 / family.toRightDegreeReductionProfile.T_theta_linear.choose)
        (1 - family.toRightDegreeReductionProfile.alpha))
  have hc : lemma181ExplicitExponent pd.composition.toLemma181Input = 1 / 787 :=
    pd_c_eq family input externals
  have hlist :
      pd.composition.toLemma181Input.inner_list_polynomial.constant = 2 :=
    pd_composition_inner_list_constant_eq family input externals
  have hconst : pd.innerOutput.deltaMin_bound.constant = Cval := by
    unfold Cval
    exact pd_innerOutput_deltaMin_constant_eq family input externals
  have hCval_ge_one : (1 : ℝ) ≤ Cval := by
    unfold Cval
    exact le_trans (le_of_lt Real.one_lt_sqrt_two) (le_max_left _ _)
  change Real.rpow
      ((pd.composition.toLemma181Input.inner_list_polynomial.constant + 2) *
        pd.innerOutput.deltaMin_bound.constant)
      (lemma181ExplicitExponent pd.composition.toLemma181Input) ≤
    theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile
  rw [hlist, hconst, hc]
  unfold theorem14InnerAbsorptionConstant
  change Real.rpow ((2 + 2) * Cval) ((1 : ℝ) / 787) ≤ 4 * Cval
  have hbase_ge_one : (1 : ℝ) ≤ (2 + 2) * Cval :=
    four_mul_one_le hCval_ge_one
  have hinnerExp_le_one : ((1 : ℝ) / 787) ≤ 1 := by norm_num
  calc
    Real.rpow ((2 + 2) * Cval) ((1 : ℝ) / 787) ≤ (2 + 2) * Cval :=
      Real.rpow_le_self_of_one_le (x := (2 + 2) * Cval) (y := (1 : ℝ) / 787)
        hbase_ge_one hinnerExp_le_one
    _ = 4 * Cval := by ring

/-- The prime case of the §9.4 inner `δ_min` condition: for `1 ≤ Cval` and `0 < ε < 1`, every `M`
at least the §9.6 inner prime budget `⌈(4Cval/ε)^{9444}⌉` satisfies `Cval·(1/M)^{1/12} < 1/4`.
The budget gives `(1/M)^{(1/12)(1/787)} ≤ ε/(4Cval)`; raising the base (`≤ 1`) to the larger
exponent `1/12 ≥ (1/12)(1/787)` only shrinks it, so `Cval·(1/M)^{1/12} ≤ ε/4 < 1/4`. -/
theorem theorem14_innerDelta_prime_branch
    (family : BipartiteExpanderFamily) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hCval : 1 ≤ max (Real.sqrt 2)
      (Real.rpow (1 / family.toRightDegreeReductionProfile.T_theta_linear.choose)
        (1 - family.toRightDegreeReductionProfile.alpha)))
    {M : ℕ}
    (hM : theorem14RealRpowBudgetMin ε
        (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile)
        ((1 / 12) * (1 / 787)) ≤ M) :
    (max (Real.sqrt 2)
        (Real.rpow (1 / family.toRightDegreeReductionProfile.T_theta_linear.choose)
          (1 - family.toRightDegreeReductionProfile.alpha))) *
      Real.rpow (1 / (M : ℝ)) (1 / 12) < 1 / 4 := by
  set Cval : ℝ := max (Real.sqrt 2)
    (Real.rpow (1 / family.toRightDegreeReductionProfile.T_theta_linear.choose)
      (1 - family.toRightDegreeReductionProfile.alpha)) with hCvalDef
  have hC4 : theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile = 4 * Cval :=
    rfl
  have h4Cval_pos : 0 < 4 * Cval := by linarith
  -- Budget spec at exponent `e₀ = (1/12)(1/787)`: `(1/M)^{e₀} ≤ ε/(4Cval)`.
  have hbudget : Real.rpow (1 / (M : ℝ)) ((1 / 12) * (1 / 787)) ≤ ε / (4 * Cval) := by
    have := theorem14_realReciprocalBudget_rpow_le (ε := ε)
      (C := 4 * Cval) (e := (1 / 12) * (1 / 787)) hε0 h4Cval_pos (by norm_num)
      (M := M) (by rw [← hC4]; exact hM)
    exact this
  -- `M ≥ 1` from the budget (`(4Cval/ε)^{9444} > 0`).
  have hMpos : 1 ≤ M := by
    have hge : 1 ≤ theorem14RealRpowBudgetMin ε
        (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile)
        ((1 / 12) * (1 / 787)) := by
      unfold theorem14RealRpowBudgetMin
      rw [Nat.one_le_ceil_iff]
      apply Real.rpow_pos_of_pos
      rw [hC4]; positivity
    omega
  have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMpos
  have hbase_le_one : (1 : ℝ) / (M : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]; exact hMR
  have hbase_pos : (0 : ℝ) < 1 / (M : ℝ) := by positivity
  -- Exponent antitone (base `≤ 1`): `(1/M)^{1/12} ≤ (1/M)^{(1/12)(1/787)}`.
  have hexp : Real.rpow (1 / (M : ℝ)) (1 / 12) ≤
      Real.rpow (1 / (M : ℝ)) ((1 / 12) * (1 / 787)) :=
    Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le_one (by norm_num)
  have hCval_pos : 0 < Cval := by linarith
  calc Cval * Real.rpow (1 / (M : ℝ)) (1 / 12)
      ≤ Cval * Real.rpow (1 / (M : ℝ)) ((1 / 12) * (1 / 787)) :=
        mul_le_mul_of_nonneg_left hexp (le_of_lt hCval_pos)
    _ ≤ Cval * (ε / (4 * Cval)) := mul_le_mul_of_nonneg_left hbudget (le_of_lt hCval_pos)
    _ = ε / 4 := by
        rw [mul_div_assoc', mul_comm Cval ε, mul_div_mul_right _ _ (ne_of_gt hCval_pos)]
    _ < 1 / 4 := by linarith

/-- The `Δ` case of the §9.4 inner `δ_min` condition: for `1 ≤ Cval` and `0 < ε < 1`, every `M`
at least the §9.6 inner `Δ` budget `⌈(4Cval/ε)^{787/(1-α)}⌉` satisfies `Cval·(1/M)^{1-α} < 1/4`.
The proof is that of the prime case with `e₀ = (1-α)(1/787)` and target exponent `1-α`. -/
theorem theorem14_innerDelta_delta_branch
    (family : BipartiteExpanderFamily) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hCval : 1 ≤ max (Real.sqrt 2)
      (Real.rpow (1 / family.toRightDegreeReductionProfile.T_theta_linear.choose)
        (1 - family.toRightDegreeReductionProfile.alpha)))
    {M : ℕ}
    (hM : theorem14RealRpowBudgetMin ε
        (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile)
        ((1 - family.toRightDegreeReductionProfile.alpha) * (1 / 787)) ≤ M) :
    (max (Real.sqrt 2)
        (Real.rpow (1 / family.toRightDegreeReductionProfile.T_theta_linear.choose)
          (1 - family.toRightDegreeReductionProfile.alpha))) *
      Real.rpow (1 / (M : ℝ)) (1 - family.toRightDegreeReductionProfile.alpha) < 1 / 4 := by
  set Cval : ℝ := max (Real.sqrt 2)
    (Real.rpow (1 / family.toRightDegreeReductionProfile.T_theta_linear.choose)
      (1 - family.toRightDegreeReductionProfile.alpha)) with hCvalDef
  have hαlt1 : family.toRightDegreeReductionProfile.alpha < 1 :=
    family.toRightDegreeReductionProfile.alpha_lt_one
  have hαpos : 0 < 1 - family.toRightDegreeReductionProfile.alpha := by linarith
  have hC4 : theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile = 4 * Cval :=
    rfl
  have h4Cval_pos : 0 < 4 * Cval :=
    mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one hCval)
  have hbudget : Real.rpow (1 / (M : ℝ))
      ((1 - family.toRightDegreeReductionProfile.alpha) * (1 / 787)) ≤ ε / (4 * Cval) := by
    have := theorem14_realReciprocalBudget_rpow_le (ε := ε)
      (C := 4 * Cval) (e := (1 - family.toRightDegreeReductionProfile.alpha) * (1 / 787))
      hε0 h4Cval_pos (by positivity) (M := M) (by rw [← hC4]; exact hM)
    exact this
  have hMpos : 1 ≤ M := by
    have hge : 1 ≤ theorem14RealRpowBudgetMin ε
        (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile)
        ((1 - family.toRightDegreeReductionProfile.alpha) * (1 / 787)) := by
      unfold theorem14RealRpowBudgetMin
      rw [Nat.one_le_ceil_iff]
      apply Real.rpow_pos_of_pos
      rw [hC4]; positivity
    omega
  have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMpos
  have hbase_le_one : (1 : ℝ) / (M : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]; exact hMR
  have hbase_pos : (0 : ℝ) < 1 / (M : ℝ) := by positivity
  -- `1-α ≥ (1-α)(1/787)` since `0 < 1-α` and `1 ≥ 1/787`.
  have hexp : Real.rpow (1 / (M : ℝ)) (1 - family.toRightDegreeReductionProfile.alpha) ≤
      Real.rpow (1 / (M : ℝ))
        ((1 - family.toRightDegreeReductionProfile.alpha) * (1 / 787)) := by
    apply Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le_one
    exact one_minus_mul_one_div_pos hαpos
  have hCval_pos : 0 < Cval := by linarith
  calc Cval * Real.rpow (1 / (M : ℝ)) (1 - family.toRightDegreeReductionProfile.alpha)
      ≤ Cval * Real.rpow (1 / (M : ℝ))
          ((1 - family.toRightDegreeReductionProfile.alpha) * (1 / 787)) :=
        mul_le_mul_of_nonneg_left hexp (le_of_lt hCval_pos)
    _ ≤ Cval * (ε / (4 * Cval)) := mul_le_mul_of_nonneg_left hbudget (le_of_lt hCval_pos)
    _ = ε / 4 := by
        rw [mul_div_assoc', mul_comm Cval ε, mul_div_mul_right _ _ (ne_of_gt hCval_pos)]
    _ < 1 / 4 := by linarith

/-- §9.4 inner code-distance prime floor: the §9.6 inner prime budget
`⌈(4Cval/ε)^{9444}⌉` exceeds `262145`, because its base `4Cval/ε ≥ 4√2 > 5` raised to the
`9444 ≥ 8` power dominates `5^8 = 390625 > 262145`. -/
theorem theorem14_innerCode_pmin_floor
    (family : BipartiteExpanderFamily) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    262145 ≤ theorem14RealRpowBudgetMin ε
      (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile)
      ((1 / 12) * (1 / 787)) := by
  set Cval : ℝ := max (Real.sqrt 2)
    (Real.rpow (1 / family.toRightDegreeReductionProfile.T_theta_linear.choose)
      (1 - family.toRightDegreeReductionProfile.alpha)) with hCvalDef
  have hCval_ge : Real.sqrt 2 ≤ Cval := le_max_left _ _
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := Real.one_lt_sqrt_two
  have hC4 : theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile = 4 * Cval :=
    rfl
  rw [hC4]
  unfold theorem14RealRpowBudgetMin
  -- `(4Cval/ε)^{9444} ≥ (4√2)^{9444} ≥ (4√2)^8 = 1048576 > 262145`.
  have hbase_ge : (4 : ℝ) * Real.sqrt 2 ≤ 4 * Cval / ε :=
    four_sqrt_two_le_four_mul_div hε0 hε1 hCval_ge
  have hexp : ((1 / 12) * (1 / 787))⁻¹ = (9444 : ℝ) := by norm_num
  have hx : (262145 : ℝ) ≤
      Real.rpow (4 * Cval / ε) (((1 / 12) * (1 / 787))⁻¹) := by
    rw [hexp]
    have hstep : (262145 : ℝ) ≤ Real.rpow (4 * Cval / ε) 9444 := by
      calc (262145 : ℝ)
          ≤ Real.rpow (4 * Real.sqrt 2) 8 := by
            have he8 : Real.rpow (4 * Real.sqrt 2) 8 = (4 * Real.sqrt 2) ^ (8 : ℕ) := by
              rw [← Real.rpow_natCast (4 * Real.sqrt 2) 8]; norm_num
            rw [he8]
            have : (4 * Real.sqrt 2) ^ (8 : ℕ) = 4 ^ 8 * (Real.sqrt 2 ^ 2) ^ 4 := by ring
            rw [this, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
            norm_num
        _ ≤ Real.rpow (4 * Real.sqrt 2) 9444 :=
            Real.rpow_le_rpow_of_exponent_le (one_lt_four_sqrt_two hsqrt2) (by norm_num)
        _ ≤ Real.rpow (4 * Cval / ε) 9444 :=
            Real.rpow_le_rpow (by positivity) hbase_ge (by norm_num)
    exact hstep
  -- `262145 ≤ x ≤ ⌈x⌉₊`.
  have hceil : Real.rpow (4 * Cval / ε) (((1 / 12) * (1 / 787))⁻¹) ≤
      (Nat.ceil (Real.rpow (4 * Cval / ε) (((1 / 12) * (1 / 787))⁻¹)) : ℝ) :=
    Nat.le_ceil _
  have hfin : (262145 : ℝ) ≤
      (Nat.ceil (Real.rpow (4 * Cval / ε) (((1 / 12) * (1 / 787))⁻¹)) : ℝ) :=
    le_trans hx hceil
  exact_mod_cast hfin


/-- Size product assembly.

Given per-factor `(max n 2)`-power domination of the six "non-`(N+·)`" raw factors, with the
dominant term `fF^m ≤ n·(max n 2)^{b0}` and the remaining five factors `≤ (max n 2)^{bi}`, and the
exponent budget `b0+b1+b2+b3+b4+b5 ≤ ov`, the full product `C·fF^m·P` is `≤ C·n·(max n 2)^{ov}`.

This is the multiplicative assembly only, with no asymptotics: it collects the per-factor
`rpow` bounds and the exponent budget (`R = max n 2 ≥ 1` lets the exponent budget `∑bi ≤ ov`
lift to `R^{∑bi} ≤ R^{ov}`).  The per-factor bounds and their exponent sum are supplied by
`theorem14_almostLinearSize_factorExponents_grid`. -/
theorem theorem14_size_productAssembly
    (n m fF kK Δ w e : ℕ) (C cOuter cInner ov b0 b1 b2 b3 b4 b5 : ℝ)
    (hC : 0 ≤ C) (h2n : 2 ≤ n)
    (hbudget : b0 + b1 + b2 + b3 + b4 + b5 ≤ ov)
    (hfF_pos : (0 : ℝ) < (fF : ℝ))
    (hf0 : ((fF ^ m : ℕ) : ℝ) ≤ (n : ℝ) * Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b0)
    (hf1 : Real.rpow (fF : ℝ) cOuter ≤ Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b1)
    (hf2 : Real.rpow (kK : ℝ) (2 * (m : ℝ)) ≤ Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b2)
    (hf3 : (Δ : ℝ) ^ (4 : ℕ) ≤ Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b3)
    (hf4 : (fF : ℝ) ^ (w + 1) ≤ Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b4)
    (hf5 :
      Real.rpow (fF : ℝ) (cInner * ((Nat.choose (w + e) w : ℕ) : ℝ)) * (Δ : ℝ) ≤
        Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b5) :
    C *
        ((fF ^ m : ℕ) : ℝ) *
        Real.rpow (fF : ℝ) cOuter *
        Real.rpow (kK : ℝ) (2 * (m : ℝ)) *
        (Δ : ℝ) ^ (4 : ℕ) *
        (fF : ℝ) ^ (w + 1) *
        Real.rpow (fF : ℝ) (cInner * ((Nat.choose (w + e) w : ℕ) : ℝ)) *
        (Δ : ℝ) ≤
      C * (n : ℝ) * Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) ov := by
  set R : ℝ := ((Nat.max n 2 : ℕ) : ℝ) with hR
  have hR1 : (1 : ℝ) ≤ R := by
    rw [hR]; exact_mod_cast (le_trans (by norm_num) (Nat.le_max_right n 2))
  have hRpos : (0 : ℝ) < R := lt_of_lt_of_le (by norm_num) hR1
  -- nonnegativity of factors and rpow bounds
  have hf1n : 0 ≤ Real.rpow (fF : ℝ) cOuter := le_of_lt (Real.rpow_pos_of_pos hfF_pos _)
  have hf2n : 0 ≤ Real.rpow (kK : ℝ) (2 * (m : ℝ)) := Real.rpow_nonneg (by positivity) _
  have hf3n : 0 ≤ (Δ : ℝ) ^ (4 : ℕ) := by positivity
  have hf4n : 0 ≤ (fF : ℝ) ^ (w + 1) := by positivity
  have hf5n :
      0 ≤ Real.rpow (fF : ℝ) (cInner * ((Nat.choose (w + e) w : ℕ) : ℝ)) * (Δ : ℝ) := by
    have : 0 ≤ Real.rpow (fF : ℝ) (cInner * ((Nat.choose (w + e) w : ℕ) : ℝ)) :=
      le_of_lt (Real.rpow_pos_of_pos hfF_pos _)
    positivity
  have hRb0 : 0 ≤ Real.rpow R b0 := le_of_lt (Real.rpow_pos_of_pos hRpos _)
  have hRb1 : 0 ≤ Real.rpow R b1 := le_of_lt (Real.rpow_pos_of_pos hRpos _)
  have hRb2 : 0 ≤ Real.rpow R b2 := le_of_lt (Real.rpow_pos_of_pos hRpos _)
  have hRb3 : 0 ≤ Real.rpow R b3 := le_of_lt (Real.rpow_pos_of_pos hRpos _)
  have hRb4 : 0 ≤ Real.rpow R b4 := le_of_lt (Real.rpow_pos_of_pos hRpos _)
  have hf0n : 0 ≤ ((fF ^ m : ℕ) : ℝ) := by positivity
  have hnpos : (0 : ℝ) ≤ (n : ℝ) := by positivity
  -- Multiply the per-factor bounds together (all factors nonneg).
  have hstep :
      C *
          ((fF ^ m : ℕ) : ℝ) *
          Real.rpow (fF : ℝ) cOuter *
          Real.rpow (kK : ℝ) (2 * (m : ℝ)) *
          (Δ : ℝ) ^ (4 : ℕ) *
          (fF : ℝ) ^ (w + 1) *
          (Real.rpow (fF : ℝ) (cInner * ((Nat.choose (w + e) w : ℕ) : ℝ)) *
          (Δ : ℝ)) ≤
        C * ((n : ℝ) * Real.rpow R b0) * Real.rpow R b1 * Real.rpow R b2 *
          Real.rpow R b3 * Real.rpow R b4 * Real.rpow R b5 := by
    gcongr
  -- Collapse the `R`-powers: `R^{b0}···R^{b5} = R^{∑bi} ≤ R^{ov}`.
  have hadd : ∀ x y : ℝ, Real.rpow R (x + y) = Real.rpow R x * Real.rpow R y :=
    fun x y => Real.rpow_add hRpos x y
  have hcollapse :
      Real.rpow R b0 * Real.rpow R b1 * Real.rpow R b2 * Real.rpow R b3 *
          Real.rpow R b4 * Real.rpow R b5 =
        Real.rpow R (b0 + b1 + b2 + b3 + b4 + b5) := by
    rw [hadd, hadd, hadd, hadd, hadd]
  have hsum_le : Real.rpow R (b0 + b1 + b2 + b3 + b4 + b5) ≤ Real.rpow R ov :=
    Real.rpow_le_rpow_of_exponent_le hR1 hbudget
  -- Reassemble.  Regroup the goal's LHS to match `hstep`'s parenthesization.
  have hgoalLHS :
      C *
          ((fF ^ m : ℕ) : ℝ) *
          Real.rpow (fF : ℝ) cOuter *
          Real.rpow (kK : ℝ) (2 * (m : ℝ)) *
          (Δ : ℝ) ^ (4 : ℕ) *
          (fF : ℝ) ^ (w + 1) *
          Real.rpow (fF : ℝ) (cInner * ((Nat.choose (w + e) w : ℕ) : ℝ)) *
          (Δ : ℝ)
        = C *
          ((fF ^ m : ℕ) : ℝ) *
          Real.rpow (fF : ℝ) cOuter *
          Real.rpow (kK : ℝ) (2 * (m : ℝ)) *
          (Δ : ℝ) ^ (4 : ℕ) *
          (fF : ℝ) ^ (w + 1) *
          (Real.rpow (fF : ℝ) (cInner * ((Nat.choose (w + e) w : ℕ) : ℝ)) *
          (Δ : ℝ)) := by ring
  rw [hgoalLHS]
  refine le_trans hstep ?_
  have hrhs_eq :
      C * ((n : ℝ) * Real.rpow R b0) * Real.rpow R b1 * Real.rpow R b2 *
          Real.rpow R b3 * Real.rpow R b4 * Real.rpow R b5 =
        C * (n : ℝ) *
          (Real.rpow R b0 * Real.rpow R b1 * Real.rpow R b2 * Real.rpow R b3 *
            Real.rpow R b4 * Real.rpow R b5) := by ring
  rw [hrhs_eq, hcollapse]
  have hCn : 0 ≤ C * (n : ℝ) := mul_nonneg hC hnpos
  exact mul_le_mul_of_nonneg_left hsum_le hCn

/-- Raw-size `|F|`-absorption algebra.

The factor-wise monotonicity behind the `|F|`-power absorption: if the leading constant satisfies
`C ≤ Cr·Fpow` and the displaced exponent factor splits `rpowO' = Fpow·rpowO`, then the eight-factor
raw-size product with `(C, rpowO)` is dominated by the one with `(Cr, rpowO')`.  Pure algebra over
`mul_le_mul_of_nonneg_right`. -/
theorem theorem14_rawSize_absorb_helper
    (C Cr Fpow rpowO rpowO' Qa Qb Qc Qd Qe Qf : ℝ)
    (hC : C ≤ Cr * Fpow)
    (hrpow : rpowO' = Fpow * rpowO)
    (hQa : 0 ≤ Qa) (hrpowO : 0 ≤ rpowO) (hQb : 0 ≤ Qb) (hQc : 0 ≤ Qc)
    (hQd : 0 ≤ Qd) (hQe : 0 ≤ Qe) (hQf : 0 ≤ Qf) :
    C * Qa * rpowO * Qb * Qc * Qd * Qe * Qf ≤
      Cr * Qa * rpowO' * Qb * Qc * Qd * Qe * Qf := by
  have hP : 0 ≤ Qa * rpowO * Qb * Qc * Qd * Qe * Qf := by positivity
  calc
    C * Qa * rpowO * Qb * Qc * Qd * Qe * Qf
        = C * (Qa * rpowO * Qb * Qc * Qd * Qe * Qf) := by ring
      _ ≤ (Cr * Fpow) * (Qa * rpowO * Qb * Qc * Qd * Qe * Qf) :=
          mul_le_mul_of_nonneg_right hC hP
      _ = Cr * Qa * rpowO' * Qb * Qc * Qd * Qe * Qf := by rw [hrpow]; ring

/-- The family-uniform raw-size constant (capped).

For every balanced §9.5 instance `(input, externals)`, the capped raw size bound
`lemma95_r2ProducerData_balanced_def_output_size_paperRawBound_capped` of the balanced
construction gives a size constant `C = Couter·size_C`, exponent caps and the raw size product
bound. Write `r = rightDegreeReductionSizeConst`. The §9.3 outer constant satisfies
`Couter ≤ Bouter·|F|⁴` with `Bouter = (r²·3)·(r²·4)`, and the §9.4 inner constant satisfies
`size_C ≤ size_uniformC·|F|^{A+2}` with `size_uniformC = 4·r` and `A` the inner tuple arity;
neither `Bouter` nor `size_uniformC` depends on `|F|`. Hence `C ≤ (Bouter·size_uniformC)·|F|^{A+6}`.
The factor `|F|^{A+6}` is absorbed into the outer exponent (raising its cap by `A+6`, via
`|F|^(cOuter+(A+6)) = |F|^{A+6}·|F|^cOuter`), which leaves the constant `Cfam = Bouter·(4·r)`,
independent of `|F|`, `k`, `m` and `N`; the returned witness has `C = Cfam`, and the widened cap
is `cOuter ≤ 6 + 6·w + (A+6)`. `Cfam` depends on the family through `r` only. -/
theorem theorem14_balancedRawSize_capped_uniform
    (family : BipartiteExpanderFamily) :
    ∃ Cfam : ℝ, 0 < Cfam ∧
      ∀ (input : Lemma95FinalRMHadLRConstructionInputRealized
          family.toRightDegreeReductionProfile lemma93PolyQ)
        (externals : Lemma95R2Externals_balanced family input),
        ∃ C cOuter cInner : ℝ, 0 < C ∧ 0 ≤ cOuter ∧ 0 ≤ cInner ∧
          C ≤ Cfam ∧
          cOuter ≤ 6 + 6 *
            ((4 * Nat.clog 2
              ((externals.section96.outer.selected.tupleArity + 1) *
                externals.section96.outer.selected.source.encodingDegree + 1) : ℕ) : ℝ) +
            (((lemma95_r2ProducerData_balanced_def family input externals).innerInput.tupleArity
              : ℝ) + 6) ∧
          cInner ≤ 2 ∧
          (((lemma95_output_of_producerData family input
              (lemma95_r2ProducerData_balanced_def family input externals)).algorithm.params.size
              : ℕ) : ℝ) ≤
            C *
              (((input.input.tupleCount +
                input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ)) *
              Real.rpow (input.input.source.rm.fieldCard : ℝ) cOuter *
              Real.rpow (input.input.subfieldKCard : ℝ)
                (2 * (input.input.source.rm.dimension : ℝ)) *
              (input.input.Delta : ℝ) ^ (4 : ℕ) *
              (input.input.source.rm.fieldCard : ℝ) ^
                ((lemma95_r2ProducerData_balanced_def family input
                  externals).toR2Data.composition.outer.target.dimension + 1) *
              Real.rpow (input.input.source.rm.fieldCard : ℝ)
                (cInner *
                  (Nat.choose
                    ((lemma95_r2ProducerData_balanced_def family input
                      externals).toR2Data.composition.outer.target.dimension +
                      (lemma95_r2ProducerData_balanced_def family input
                        externals).toR2Data.composition.outer.target.encodingDegree)
                    (lemma95_r2ProducerData_balanced_def family input
                      externals).toR2Data.composition.outer.target.dimension : ℝ)) *
              (input.input.Delta : ℝ) := by
  -- `C = Couter·size_C ≤ (Bouter·size_uniformC)·|F|^{A+6}`; the factor `|F|^{A+6}` is absorbed
  -- into `cOuter`, leaving `Cfam = Bouter·(4·r)` with `r = rightDegreeReductionSizeConst`.
  have hrpos : 0 < rightDegreeReductionSizeConst family.toRightDegreeReductionProfile :=
    rightDegreeReductionSizeConst_pos _
  refine ⟨(rightDegreeReductionSizeConst family.toRightDegreeReductionProfile *
        rightDegreeReductionSizeConst family.toRightDegreeReductionProfile * 3) *
      (rightDegreeReductionSizeConst family.toRightDegreeReductionProfile *
        rightDegreeReductionSizeConst family.toRightDegreeReductionProfile * 4) *
      (4 * rightDegreeReductionSizeConst family.toRightDegreeReductionProfile),
    by positivity, ?_⟩
  intro input externals
  obtain ⟨C, cOuter, cInner, hC, hcOuter, hcInner, hcOuterCap, hcInnerCap, hCabsorb, hraw⟩ :=
    lemma95_r2ProducerData_balanced_def_output_size_paperRawBound_capped family input externals
  set data := lemma95_r2ProducerData_balanced_def family input externals with hdata
  -- `size_uniformC` of the balanced inner construction is `4·r` (by `rfl`).
  have huniform : data.innerOutput.size_uniformC =
      4 * rightDegreeReductionSizeConst family.toRightDegreeReductionProfile := rfl
  have hupos : 0 < data.innerOutput.size_uniformC := data.innerOutput.size_uniformC_pos
  have hF : 0 < (input.input.source.rm.fieldCard : ℝ) := by
    exact_mod_cast Nat.lt_trans Nat.zero_lt_one input.input.source.rm.one_lt_fieldCard
  -- The per-instance raw constant `C_returned = Bouter·size_uniformC` (= `Cfam` since
  -- `size_uniformC = 4·r`), and the absorbed exponent `cOuter + (A+6)`.
  refine ⟨(rightDegreeReductionSizeConst family.toRightDegreeReductionProfile *
        rightDegreeReductionSizeConst family.toRightDegreeReductionProfile * 3) *
      (rightDegreeReductionSizeConst family.toRightDegreeReductionProfile *
        rightDegreeReductionSizeConst family.toRightDegreeReductionProfile * 4) *
      data.innerOutput.size_uniformC,
    cOuter + ((data.innerInput.tupleArity : ℝ) + 6), cInner, ?_, ?_, hcInner, ?_, ?_, hcInnerCap, ?_⟩
  · -- `0 < C_returned`.
    positivity
  · -- `0 ≤ cOuter + (A+6)`.
    have : (0 : ℝ) ≤ (data.innerInput.tupleArity : ℝ) + 6 := by positivity
    linarith [hcOuter]
  · -- `C_returned ≤ Cfam` (equality, since `size_uniformC = 4·r`).
    exact le_of_eq (by rw [huniform])
  · -- `cOuter + (A+6) ≤ (6+6W) + (A+6)`.
    have := add_le_add_right hcOuterCap ((data.innerInput.tupleArity : ℝ) + 6)
    linarith [this]
  · -- The absorbed raw size bound: replace `C` by `C_returned = Bouter·size_uniformC` and absorb
    -- `|F|^{A+6}` into `cOuter` via `|F|^(cOuter+(A+6)) = |F|^{A+6}·|F|^cOuter`.
    have hfold :
        Real.rpow (input.input.source.rm.fieldCard : ℝ)
            (cOuter + ((data.innerInput.tupleArity : ℝ) + 6)) =
          (input.input.source.rm.fieldCard : ℝ) ^ (data.innerInput.tupleArity + 6) *
            Real.rpow (input.input.source.rm.fieldCard : ℝ) cOuter := by
      have hAdd :
          Real.rpow (input.input.source.rm.fieldCard : ℝ) cOuter *
              Real.rpow (input.input.source.rm.fieldCard : ℝ)
                ((data.innerInput.tupleArity : ℝ) + 6) =
            Real.rpow (input.input.source.rm.fieldCard : ℝ)
              (cOuter + ((data.innerInput.tupleArity : ℝ) + 6)) :=
        (Real.rpow_add hF cOuter ((data.innerInput.tupleArity : ℝ) + 6)).symm
      have hNat :
          Real.rpow (input.input.source.rm.fieldCard : ℝ)
              ((data.innerInput.tupleArity : ℝ) + 6) =
            (input.input.source.rm.fieldCard : ℝ) ^ (data.innerInput.tupleArity + 6) := by
        rw [show ((data.innerInput.tupleArity : ℝ) + 6) =
            ((data.innerInput.tupleArity + 6 : ℕ) : ℝ) by push_cast; ring]
        exact Real.rpow_natCast _ (data.innerInput.tupleArity + 6)
      rw [← hAdd, hNat]; ring
    -- `C ≤ C_returned · |F|^{A+6}` is `hCabsorb`.
    refine le_trans hraw ?_
    exact theorem14_rawSize_absorb_helper _ _ _ _ _ _ _ _ _ _ _
      hCabsorb hfold
      (by positivity)
      (le_of_lt (Real.rpow_pos_of_pos hF cOuter))
      (Real.rpow_nonneg (by positivity) _)
      (by positivity)
      (by positivity)
      (Real.rpow_nonneg (by positivity) _)
      (by positivity)

/-- The size residual: a family-level threshold `sizeN₀` and the six grid log-budgets.

There is a large-`n` threshold `sizeN₀`, depending on the family and the constants, such that for
every §9.6 grid instance with `sizeN₀ ≤ n` and capped raw size exponents of the balanced
construction (`cOuter`, `cInner`, taken as hypotheses), the six raw factors other than the
`(N+·)` factor are bounded by powers `(max n 2)^{b0}, …, (max n 2)^{b5}` with `∑bᵢ ≤ ov`. The
existential form is the paper's "for sufficiently large `n`".

The statement does not bound the size constant `C`; that is
`theorem14_balancedRawSize_capped_uniform`, whose `Cfam` bounds the construction's own `C`. The
size estimate is the only asymptotic clause of Theorem 14: the construction, soundness, alphabet
and degree bounds hold for every instance in the parameter range. The hypothesis `sizeN₀ ≤ n`
reappears in the field `Theorem14InstanceData.size_bound` through
`theorem14_almostLinearSize_core`.

The proof combines the eight §9.6 selector facts (hypotheses here), the grid near-tightness
`section96_grid_near_tight_log` and the identity `theorem14Overhead n = 1/loglog n` in
`section96_sixBudget_grid_assembled_polyB1`, which gives exactly this `∃ b0..b5` conjunction
with `sizeN₀ := max n₀ 3`. The exponent `α` and the constants in facts 7 and 8 are fixed before
`sizeN₀`, which diverges as `α → 0`, so `sizeN₀` cannot be uniform in `α`.

The eight facts hold in the §9.6 grid regime but not for an arbitrary
`Section96SelectedGridParametersFor` (whose `fieldBound` and other fields are free); they are
proved for the grid instance `selGrid` in `theorem14InstanceData_of_chain`. -/
theorem theorem14_almostLinearSize_grid_residual
    (family : BipartiteExpanderFamily)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (Kw KF KK Kd Km : ℝ)
    (hKw : 0 ≤ Kw) (hKF : 0 ≤ KF) (hKK : 0 ≤ KK) (hKd : 0 ≤ Kd) (hKm : 0 ≤ Km)
    (Kc B1 : ℝ) (hKc : 0 ≤ Kc) (hB1 : 0 ≤ B1) (hB1sum : B1 + α < 1)
    (P0 : ℕ) (K0 B0 : ℝ) (hK0 : 0 ≤ K0) (hB0 : B0 < 1)
    (P5 : ℕ) (K5 B5 : ℝ) (hK5 : 0 ≤ K5) (hB5 : B5 < 1) :
    ∃ sizeN₀ : ℕ,
      ∀ {ε : ℝ} {n k N : ℕ}
        (selGrid : Section96SelectedGridParametersFor
          family.toRightDegreeReductionProfile α n k N ε),
        section96ParameterRange α n k ε →
        sizeN₀ ≤ n →
        ∀ (input : Lemma95FinalRMHadLRConstructionInputRealized
            family.toRightDegreeReductionProfile lemma93PolyQ)
          (externals : Lemma95R2Externals_balanced family input)
          {cOuter cInner : ℝ},
          0 ≤ cOuter → 0 ≤ cInner →
          input.input.source.rm.fieldCard = selGrid.toSel.selected.source.fieldCard →
          input.input.source.rm.dimension = selGrid.toSel.selected.source.dimension →
          input.input.subfieldKCard =
            selGrid.toSel.selected.fieldPrime ^ selGrid.toSel.selected.subfieldDegree →
          input.input.Delta = selGrid.toSel.selected.Delta →
          input.input.tupleCount = N →
          let data := lemma95_r2ProducerData_balanced_def family input externals
          -- The §9.6 grid selector facts, as hypotheses (they hold for the grid selector).  The
          -- cap on `cOuter` (the §18 inner arity) has the polynomial form `cOuter ≤ Kc·(log n)^{B1}`
          -- (`B1 = Q·α`, with the condition `B1+α<1`), not a `loglog n` form:
          cOuter ≤ Kc * (Real.log n) ^ B1 →
          Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
              ≤ KF * Real.log (Real.log n) + (Real.log n) ^ α →
          Real.log ((selGrid.toSel.selected.fieldPrime ^
              selGrid.toSel.selected.subfieldDegree : ℕ) : ℝ) ≤ KK * Real.log (Real.log n) →
          Real.log (selGrid.toSel.selected.Delta : ℝ) ≤ Kd * Real.log (Real.log n) →
          (selGrid.toSel.selected.source.dimension : ℝ) ≤ Km * (Real.log n) ^ (1 - α) →
          (data.toR2Data.composition.outer.target.dimension : ℝ)
              ≤ Kw * Real.log (Real.log n) →
          (Real.rpow (Real.logb 2 (n : ℝ)) (1 - α) +
                6 * Real.rpow (Real.logb 2 (n : ℝ)) α + 6) * Real.log 2
              + (selGrid.toSel.selected.source.dimension : ℝ) *
                  (Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
                    - Real.log (selGrid.gridAlpha : ℝ))
              ≤ K0 * (Real.log (Real.log n)) ^ P0 * (Real.log n) ^ B0 →
          (cInner *
                ((Nat.choose
                  (data.toR2Data.composition.outer.target.dimension +
                    data.toR2Data.composition.outer.target.encodingDegree)
                  data.toR2Data.composition.outer.target.dimension : ℕ) : ℝ)) *
                Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
              + Real.log (selGrid.toSel.selected.Delta : ℝ)
              ≤ K5 * (Real.log (Real.log n)) ^ P5 * (Real.log n) ^ B5 →
          ∃ b0 b1 b2 b3 b4 b5 : ℝ,
            b0 + b1 + b2 + b3 + b4 + b5 ≤ theorem14Overhead n ∧
            ((selGrid.toSel.selected.source.fieldCard ^
                selGrid.toSel.selected.source.dimension : ℕ) : ℝ) ≤
              (n : ℝ) * Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b0 ∧
            Real.rpow (selGrid.toSel.selected.source.fieldCard : ℝ) cOuter ≤
              Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b1 ∧
            Real.rpow
                ((selGrid.toSel.selected.fieldPrime ^
                  selGrid.toSel.selected.subfieldDegree : ℕ) : ℝ)
                (2 * (selGrid.toSel.selected.source.dimension : ℝ)) ≤
              Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b2 ∧
            (selGrid.toSel.selected.Delta : ℝ) ^ (4 : ℕ) ≤
              Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b3 ∧
            (selGrid.toSel.selected.source.fieldCard : ℝ) ^
                (data.toR2Data.composition.outer.target.dimension + 1) ≤
              Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b4 ∧
            Real.rpow (selGrid.toSel.selected.source.fieldCard : ℝ)
                (cInner *
                  ((Nat.choose
                    (data.toR2Data.composition.outer.target.dimension +
                      data.toR2Data.composition.outer.target.encodingDegree)
                    data.toR2Data.composition.outer.target.dimension : ℕ) : ℝ)) *
                (selGrid.toSel.selected.Delta : ℝ) ≤
              Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b5 := by
  -- The eight §9.6-selector `loglog n` facts are hypotheses.  Together with the grid
  -- near-tightness (`section96_grid_near_tight_log`) and the identity
  -- `theorem14Overhead n = 1/loglog n`, `section96_sixBudget_grid_assembled_polyB1` gives this
  -- `∃ b0..b5` conjunction.
  obtain ⟨n₀, hass⟩ := section96_sixBudget_grid_assembled_polyB1 Kw KF KK Kd Km α
    hKw hKF hKK hKd hKm hα0 hα1 Kc B1 hKc hB1 hB1sum P0 K0 B0 hK0 hB0 P5 K5 B5 hK5 hB5
  refine ⟨max n₀ 3, ?_⟩
  intro ε n k N selGrid hrange hn input externals cOuter cInner hcOuter hcInner
    hfF hdim hkK hΔ hN data hcOuterCap hlogF hlogK hlogΔ hmBd hwBd hb0dom hb5dom
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  -- floor positivity (`1 ≤ |F|, |𝕂|, Δ`)
  have hfF1 : 1 ≤ selGrid.toSel.selected.source.fieldCard := by
    have h2 := selGrid.two_le_gridAlpha
    have hle := selGrid.gridAlpha_le_fieldCard
    omega
  have hkK1 : 1 ≤ selGrid.toSel.selected.fieldPrime ^ selGrid.toSel.selected.subfieldDegree :=
    Nat.one_le_pow _ _ selGrid.toSel.selected.fieldPrime_prime.pos
  have hΔ1 : 1 ≤ selGrid.toSel.selected.Delta := selGrid.toSel.selected.Delta_pos
  -- `1 < R = max n 2`
  have hRgt : (1 : ℝ) < ((Nat.max n 2 : ℕ) : ℝ) := by
    have h2 : (2 : ℕ) ≤ Nat.max n 2 := le_max_right _ _
    have : (2 : ℝ) ≤ ((Nat.max n 2 : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  -- `0 ≤ ov`
  have hov : (0 : ℝ) ≤ theorem14Overhead n := theorem14Overhead_nonneg n
  -- room: `log n / loglog n ≤ ov · log(max n 2)` (equality at `ov = 1/loglog n`, `max n 2 = n`)
  have hroom : Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤
      theorem14Overhead n * Real.log ((Nat.max n 2 : ℕ) : ℝ) := by
    have hmaxn : ((Nat.max n 2 : ℕ) : ℝ) = (n : ℝ) := by
      have hm : Nat.max n 2 = n := Nat.max_eq_left (by omega)
      rw [hm]
    have hov_eq : theorem14Overhead n = 1 / Real.log (Real.log (n : ℝ)) := by
      unfold theorem14Overhead; rw [ite_eq_left hn3]
    rw [hmaxn, hov_eq, div_mul_eq_mul_div, one_mul]
  -- grid near-tightness in natural log, with `m = source.dimension`
  have hnear : (selGrid.toSel.selected.source.dimension : ℝ) * Real.log (selGrid.gridAlpha : ℝ)
      ≤ Real.log (n : ℝ) +
        (Real.rpow (Real.logb 2 (n : ℝ)) (1 - α) +
          6 * Real.rpow (Real.logb 2 (n : ℝ)) α + 6) * Real.log 2 := by
    have h := section96_grid_near_tight_log selGrid
    rw [← selGrid.dimension_eq] at h
    exact h
  exact hass n hn0 hRgt hov hfF1 hkK1 hΔ1 hcOuter hcInner
    (by positivity : (0 : ℝ) ≤ ((Nat.choose
      (data.toR2Data.composition.outer.target.dimension +
        data.toR2Data.composition.outer.target.encodingDegree)
      data.toR2Data.composition.outer.target.dimension : ℕ) : ℝ))
    hroom hnear hb0dom hcOuterCap hlogF hwBd hmBd hlogK hlogΔ le_rfl le_rfl le_rfl hb5dom

/-- Almost-linear size: the per-factor exponents and the bound on the raw constant, for the
grid instance.

The asymptotic part of the size estimate, for each instance. The statement would be false with
the quantities left free: quantifying over arbitrary `(fF kK Δ w e : ℕ) (C cOuter cInner : ℝ)`
tied to `n` only by `n ≤ h^m, h ≤ fF, 2 ≤ h` fails (take a huge `|F|`: `n = 100, h = 2, m = 7,
fF = 2^100` forces `b0 ≥ 104` while `∑bi ≤ overhead(100) ≈ 0.655`; or take a huge `C` or
`cOuter`). Here each such quantity is that of the §9.6 grid instance `selGrid`:
* `fF := selGrid.toSel.selected.source.fieldCard` (the selected field size),
* `m  := selGrid.toSel.selected.source.dimension = gridDim`,
* `kK := |𝕂| = selGrid.toSel.selected.fieldPrime ^ selGrid.toSel.selected.subfieldDegree`,
* `Δ  := selGrid.toSel.selected.Delta`,
* `(w, e)` = the `(dimension, encodingDegree)` of the §9.3-output outer target of the balanced
  construction `data`, and
* the raw size constants `C, cOuter, cInner` are given existentially together with the §9.5
  raw size bound, so they are the construction's own constants.

The statement asserts a family-level `sizeC > 0` and threshold `sizeN₀` such that for every grid
instance with `sizeN₀ ≤ n` the §9.5 raw constants exist (with `C ≤ sizeC`), and there are
exponents `b0..b5` with `∑bi ≤ ov` such that the six raw factors other than the `(N+·)` factor
are at most the corresponding powers of `max n 2`.

Since `fF = |F|` is the selected field size, `selGrid.fieldCard_le` gives `|F| ≤ |𝕂|³·(B_F+2)`
with `B_K, B_F = poly(m, k, …)` and the prime `p = poly(1/ε)`, all tied to `n` via
`section96ParameterRange`. Likewise `C, cOuter, cInner` are the construction's own
`2^{O(loglog n)}` constants. So `b0..b5` exist with `b0 = o(1)` (grid tightness
`m·log₂h ≈ log₂n`, `log₂|F| = (1+o(1))log₂h`) and `b1..b5 = o(1)` (the other `2^{O(loglog n)}`
factors), with sum `≤ ov` for `n ≥ n₀`; the finite range `n < n₀` and the raw constants are
absorbed into `sizeC`. As in `theorem14_almostLinearSize_grid_residual`, the eight §9.6 selector
facts are hypotheses, proved in `theorem14InstanceData_of_chain`. -/
theorem theorem14_almostLinearSize_factorExponents_grid
    (family : BipartiteExpanderFamily)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (Kw KF KK Kd Km : ℝ)
    (hKw : 0 ≤ Kw) (hKF : 0 ≤ KF) (hKK : 0 ≤ KK) (hKd : 0 ≤ Kd) (hKm : 0 ≤ Km)
    (Kc B1 : ℝ) (hKc : 0 ≤ Kc) (hB1 : 0 ≤ B1) (hB1sum : B1 + α < 1)
    (P0 : ℕ) (K0 B0 : ℝ) (hK0 : 0 ≤ K0) (hB0 : B0 < 1)
    (P5 : ℕ) (K5 B5 : ℝ) (hK5 : 0 ≤ K5) (hB5 : B5 < 1) :
    ∃ sizeC : ℝ, ∃ sizeN₀ : ℕ, 0 < sizeC ∧
      ∀ {ε : ℝ} {n k N : ℕ}
        (selGrid : Section96SelectedGridParametersFor
          family.toRightDegreeReductionProfile α n k N ε),
        section96ParameterRange α n k ε →
        sizeN₀ ≤ n →
        ∀ (input : Lemma95FinalRMHadLRConstructionInputRealized
            family.toRightDegreeReductionProfile lemma93PolyQ)
          (externals : Lemma95R2Externals_balanced family input),
          -- Specialized to the balanced construction, so that the §9.3/§9.4 size-exponent caps
          -- apply:
          -- `data := lemma95_r2ProducerData_balanced_def family input externals`.
          let data := lemma95_r2ProducerData_balanced_def family input externals
          -- The §9.5 input's RM/subfield/Δ data is that of the `selGrid` instance (`rfl` at the
          -- call site).
          input.input.source.rm.fieldCard = selGrid.toSel.selected.source.fieldCard →
          input.input.source.rm.dimension = selGrid.toSel.selected.source.dimension →
          input.input.subfieldKCard =
            selGrid.toSel.selected.fieldPrime ^ selGrid.toSel.selected.subfieldDegree →
          input.input.Delta = selGrid.toSel.selected.Delta →
          input.input.tupleCount = N →
          -- §9.6 grid `loglog n` facts (they hold for the grid selector and are proved in
          -- `theorem14InstanceData_of_chain`):
          (6 + 6 * ((4 * Nat.clog 2
                ((externals.section96.outer.selected.tupleArity + 1) *
                  externals.section96.outer.selected.source.encodingDegree + 1) : ℕ) : ℝ) +
              ((data.innerInput.tupleArity : ℝ) + 6))
            ≤ Kc * (Real.log n) ^ B1 →
          Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
              ≤ KF * Real.log (Real.log n) + (Real.log n) ^ α →
          Real.log ((selGrid.toSel.selected.fieldPrime ^
              selGrid.toSel.selected.subfieldDegree : ℕ) : ℝ) ≤ KK * Real.log (Real.log n) →
          Real.log (selGrid.toSel.selected.Delta : ℝ) ≤ Kd * Real.log (Real.log n) →
          (selGrid.toSel.selected.source.dimension : ℝ) ≤ Km * (Real.log n) ^ (1 - α) →
          (data.toR2Data.composition.outer.target.dimension : ℝ)
              ≤ Kw * Real.log (Real.log n) →
          (Real.rpow (Real.logb 2 (n : ℝ)) (1 - α) +
                6 * Real.rpow (Real.logb 2 (n : ℝ)) α + 6) * Real.log 2
              + (selGrid.toSel.selected.source.dimension : ℝ) *
                  (Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
                    - Real.log (selGrid.gridAlpha : ℝ))
              ≤ K0 * (Real.log (Real.log n)) ^ P0 * (Real.log n) ^ B0 →
          (2 *
                ((Nat.choose
                  (data.toR2Data.composition.outer.target.dimension +
                    data.toR2Data.composition.outer.target.encodingDegree)
                  data.toR2Data.composition.outer.target.dimension : ℕ) : ℝ)) *
                Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
              + Real.log (selGrid.toSel.selected.Delta : ℝ)
              ≤ K5 * (Real.log (Real.log n)) ^ P5 * (Real.log n) ^ B5 →
          ∃ C cOuter cInner : ℝ, 0 < C ∧ 0 ≤ cOuter ∧ 0 ≤ cInner ∧
            C ≤ sizeC ∧
            (((lemma95_output_of_producerData family input data).algorithm.params.size : ℕ) : ℝ) ≤
              C *
                (((input.input.tupleCount +
                  input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ)) *
                Real.rpow (input.input.source.rm.fieldCard : ℝ) cOuter *
                Real.rpow (input.input.subfieldKCard : ℝ)
                  (2 * (input.input.source.rm.dimension : ℝ)) *
                (input.input.Delta : ℝ) ^ (4 : ℕ) *
                (input.input.source.rm.fieldCard : ℝ) ^
                  (data.toR2Data.composition.outer.target.dimension + 1) *
                Real.rpow (input.input.source.rm.fieldCard : ℝ)
                  (cInner *
                    (Nat.choose
                      (data.toR2Data.composition.outer.target.dimension +
                        data.toR2Data.composition.outer.target.encodingDegree)
                      data.toR2Data.composition.outer.target.dimension : ℝ)) *
                (input.input.Delta : ℝ) ∧
            ∃ b0 b1 b2 b3 b4 b5 : ℝ,
              b0 + b1 + b2 + b3 + b4 + b5 ≤ theorem14Overhead n ∧
              ((selGrid.toSel.selected.source.fieldCard ^
                  selGrid.toSel.selected.source.dimension : ℕ) : ℝ) ≤
                (n : ℝ) * Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b0 ∧
              Real.rpow (selGrid.toSel.selected.source.fieldCard : ℝ) cOuter ≤
                Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b1 ∧
              Real.rpow
                  ((selGrid.toSel.selected.fieldPrime ^
                    selGrid.toSel.selected.subfieldDegree : ℕ) : ℝ)
                  (2 * (selGrid.toSel.selected.source.dimension : ℝ)) ≤
                Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b2 ∧
              (selGrid.toSel.selected.Delta : ℝ) ^ (4 : ℕ) ≤
                Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b3 ∧
              (selGrid.toSel.selected.source.fieldCard : ℝ) ^
                  (data.toR2Data.composition.outer.target.dimension + 1) ≤
                Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b4 ∧
              Real.rpow (selGrid.toSel.selected.source.fieldCard : ℝ)
                  (cInner *
                    ((Nat.choose
                      (data.toR2Data.composition.outer.target.dimension +
                        data.toR2Data.composition.outer.target.encodingDegree)
                      data.toR2Data.composition.outer.target.dimension : ℕ) : ℝ)) *
                  (selGrid.toSel.selected.Delta : ℝ) ≤
                Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b5 := by
  classical
  -- The construction is the balanced one,
  -- `data := lemma95_r2ProducerData_balanced_def family input externals`, so the §9.3/§9.4
  -- size-exponent caps apply (`cOuter ≤ 6 + 6·w`, `cInner ≤ 2`, from
  -- `lemma95_r2ProducerData_balanced_def_output_size_paperRawBound_capped`).  The family-level
  -- `sizeC` is the uniform raw-size constant `Cfam` of `theorem14_balancedRawSize_capped_uniform`,
  -- which bounds the construction's own `C` (`C = Couter·size_C_inner`, a product of fixed
  -- §10/§8.3/§16 step constants).  It remains to bound the six grid log-budgets `b0..b5`, with the
  -- capped raw exponents `cOuter, cInner` as hypotheses.
  obtain ⟨Cfam, hCfam_pos, hUniform⟩ := theorem14_balancedRawSize_capped_uniform family
  obtain ⟨sizeN₀, hresidual⟩ := theorem14_almostLinearSize_grid_residual family hα0 hα1
    Kw KF KK Kd Km hKw hKF hKK hKd hKm Kc B1 hKc hB1 hB1sum P0 K0 B0 hK0 hB0 P5 K5 B5 hK5 hB5
  refine ⟨Cfam, sizeN₀, hCfam_pos, ?_⟩
  intro ε n k N selGrid hrange hn₀ input externals data hfF hdim hkK hΔ hN
    hcOuterWiden hlogF hlogK hlogΔ hmBd hwBd hb0dom hb5widen
  -- The uniform witness supplies the construction's own `C, cOuter, cInner` with
  -- `C ≤ Cfam`, the caps `cOuter ≤ 6 + 6·w + (A+6)`, `cInner ≤ 2`, and the §9.5
  -- raw size product bound.
  obtain ⟨C, cOuter, cInner, hC, hcOuter, hcInner, hCle, hcOuterCap, hcInnerCap, hraw⟩ :=
    hUniform input externals
  -- The residual's cap `cOuter ≤ Kc·(log n)^{B1}`, from the construction's own cap and
  -- the hypothesis `hcOuterWiden`.
  have hcOuterCap' : cOuter ≤ Kc * (Real.log n) ^ B1 :=
    le_trans hcOuterCap hcOuterWiden
  -- `1 ≤ |F|` ⇒ `log |F| ≥ 0`.
  have hlogF0 : (0 : ℝ) ≤ Real.log (selGrid.toSel.selected.source.fieldCard : ℝ) := by
    apply Real.log_nonneg
    have h2 := selGrid.two_le_gridAlpha
    have hle := selGrid.gridAlpha_le_fieldCard
    have h1 : (1 : ℕ) ≤ selGrid.toSel.selected.source.fieldCard := by omega
    exact_mod_cast h1
  -- Residual's `b5` domination from the `2·binom` widened form, using `cInner ≤ 2`.
  have hb5dom' :
      (cInner * ((Nat.choose
          (data.toR2Data.composition.outer.target.dimension +
            data.toR2Data.composition.outer.target.encodingDegree)
          data.toR2Data.composition.outer.target.dimension : ℕ) : ℝ)) *
          Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
        + Real.log (selGrid.toSel.selected.Delta : ℝ)
        ≤ K5 * (Real.log (Real.log n)) ^ P5 * (Real.log n) ^ B5 := by
    refine le_trans ?_ hb5widen
    have hbinom : (0 : ℝ) ≤ ((Nat.choose
        (data.toR2Data.composition.outer.target.dimension +
          data.toR2Data.composition.outer.target.encodingDegree)
        data.toR2Data.composition.outer.target.dimension : ℕ) : ℝ) := by positivity
    have hstep : cInner * ((Nat.choose
        (data.toR2Data.composition.outer.target.dimension +
          data.toR2Data.composition.outer.target.encodingDegree)
        data.toR2Data.composition.outer.target.dimension : ℕ) : ℝ) ≤
        2 * ((Nat.choose
          (data.toR2Data.composition.outer.target.dimension +
            data.toR2Data.composition.outer.target.encodingDegree)
          data.toR2Data.composition.outer.target.dimension : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hcInnerCap hbinom
    have := mul_le_mul_of_nonneg_right hstep hlogF0
    linarith
  -- The grid residual supplies the six `b0..b5` budgets from the caps and grid facts.
  obtain ⟨b0, b1, b2, b3, b4, b5, hbudget, hb0, hb1, hb2, hb3, hb4, hb5⟩ :=
    hresidual selGrid hrange hn₀ input externals hcOuter hcInner
      hfF hdim hkK hΔ hN hcOuterCap' hlogF hlogK hlogΔ hmBd hwBd hb0dom hb5dom'
  exact ⟨C, cOuter, cInner, hC, hcOuter, hcInner, hCle, hraw,
    b0, b1, b2, b3, b4, b5, hbudget, hb0, hb1, hb2, hb3, hb4, hb5⟩

/-- Almost-linear size: the pure product bound.

The dominant term `C·fF^m·P ≤ sizeC·n·(max n 2)^{overhead n}`, given the per-factor exponent
bounds and the constant absorption `C ≤ sizeC` as hypotheses.  This is pure algebra over
`theorem14_size_productAssembly` followed by `C ≤ sizeC`; the grid asymptotics are in
`theorem14_almostLinearSize_factorExponents_grid`.  Here `fFm := fF^m` is supplied as a natural
number (so the call site can pass `n ≤ fFm`). -/
theorem theorem14_almostLinearSize_productBound_pure
    (n m fF kK Δ w e : ℕ) (C cOuter cInner sizeC : ℝ)
    (hC : 0 ≤ C) (h2n : 2 ≤ n) (hCle : C ≤ sizeC)
    (hfF_pos : (0 : ℝ) < (fF : ℝ))
    {b0 b1 b2 b3 b4 b5 : ℝ}
    (hbudget : b0 + b1 + b2 + b3 + b4 + b5 ≤ theorem14Overhead n)
    (hf0 : ((fF ^ m : ℕ) : ℝ) ≤ (n : ℝ) * Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b0)
    (hf1 : Real.rpow (fF : ℝ) cOuter ≤ Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b1)
    (hf2 : Real.rpow (kK : ℝ) (2 * (m : ℝ)) ≤ Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b2)
    (hf3 : (Δ : ℝ) ^ (4 : ℕ) ≤ Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b3)
    (hf4 : (fF : ℝ) ^ (w + 1) ≤ Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b4)
    (hf5 :
      Real.rpow (fF : ℝ) (cInner * ((Nat.choose (w + e) w : ℕ) : ℝ)) * (Δ : ℝ) ≤
        Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b5) :
    C *
        ((fF ^ m : ℕ) : ℝ) *
        Real.rpow (fF : ℝ) cOuter *
        Real.rpow (kK : ℝ) (2 * (m : ℝ)) *
        (Δ : ℝ) ^ (4 : ℕ) *
        (fF : ℝ) ^ (w + 1) *
        Real.rpow (fF : ℝ) (cInner * ((Nat.choose (w + e) w : ℕ) : ℝ)) *
        (Δ : ℝ) ≤
      sizeC * (n : ℝ) * Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) (theorem14Overhead n) := by
  have hassembly :=
    theorem14_size_productAssembly n m fF kK Δ w e C cOuter cInner (theorem14Overhead n)
      b0 b1 b2 b3 b4 b5 hC h2n hbudget hfF_pos hf0 hf1 hf2 hf3 hf4 hf5
  refine le_trans hassembly ?_
  have hRpow_nonneg : 0 ≤ Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) (theorem14Overhead n) :=
    le_of_lt (Real.rpow_pos_of_pos (by positivity) _)
  have hnpos : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have : C * (n : ℝ) ≤ sizeC * (n : ℝ) := mul_le_mul_of_nonneg_right hCle hnpos
  exact mul_le_mul_of_nonneg_right this hRpow_nonneg

/-- Almost-linear size core algebra.

The `N`-split assembly, given the per-factor bounds, the raw size bound `hraw`, and `C ≤ sizeC` as
hypotheses.  Writing `P` for the non-`(N+·)` product, `size ≤ C·(N+fF^m)·P = C·N·P + C·fF^m·P`,
with `C·fF^m·P ≤ sizeC·n·M` (the product bound) and `C·P ≤ sizeC·M` (divide by `fF^m ≥ n`), so the
sum is `≤ sizeC·(N+n)·M`. -/
theorem theorem14_almostLinearSize_core_pure
    (size N n m fF kK Δ w e : ℕ) (C cOuter cInner sizeC : ℝ)
    (hC : 0 < C) (h2n : 2 ≤ n) (hCle : C ≤ sizeC) (hsizeC : 0 < sizeC)
    (hfF_pos : (0 : ℝ) < (fF : ℝ)) (hn_le_fFm : (n : ℝ) ≤ ((fF ^ m : ℕ) : ℝ))
    {b0 b1 b2 b3 b4 b5 : ℝ}
    (hbudget : b0 + b1 + b2 + b3 + b4 + b5 ≤ theorem14Overhead n)
    (hf0 : ((fF ^ m : ℕ) : ℝ) ≤ (n : ℝ) * Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b0)
    (hf1 : Real.rpow (fF : ℝ) cOuter ≤ Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b1)
    (hf2 : Real.rpow (kK : ℝ) (2 * (m : ℝ)) ≤ Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b2)
    (hf3 : (Δ : ℝ) ^ (4 : ℕ) ≤ Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b3)
    (hf4 : (fF : ℝ) ^ (w + 1) ≤ Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b4)
    (hf5 :
      Real.rpow (fF : ℝ) (cInner * ((Nat.choose (w + e) w : ℕ) : ℝ)) * (Δ : ℝ) ≤
        Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b5)
    (hraw :
      (size : ℝ) ≤
        C *
          (((N + fF ^ m : ℕ) : ℝ)) *
          Real.rpow (fF : ℝ) cOuter *
          Real.rpow (kK : ℝ) (2 * (m : ℝ)) *
          (Δ : ℝ) ^ (4 : ℕ) *
          (fF : ℝ) ^ (w + 1) *
          Real.rpow (fF : ℝ) (cInner * ((Nat.choose (w + e) w : ℕ) : ℝ)) *
          (Δ : ℝ)) :
    (size : ℝ) ≤
      sizeC * (((N + n : ℕ) : ℝ)) * Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) (theorem14Overhead n) := by
  set P : ℝ :=
    Real.rpow (fF : ℝ) cOuter *
      Real.rpow (kK : ℝ) (2 * (m : ℝ)) *
      (Δ : ℝ) ^ (4 : ℕ) *
      (fF : ℝ) ^ (w + 1) *
      Real.rpow (fF : ℝ) (cInner * ((Nat.choose (w + e) w : ℕ) : ℝ)) *
      (Δ : ℝ) with hP
  set M : ℝ := Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) (theorem14Overhead n) with hM
  have hP_nonneg : 0 ≤ P := by
    rw [hP]
    have h1 : 0 ≤ Real.rpow (fF : ℝ) cOuter := le_of_lt (Real.rpow_pos_of_pos hfF_pos _)
    have h2 : 0 ≤ Real.rpow (kK : ℝ) (2 * (m : ℝ)) := Real.rpow_nonneg (by positivity) _
    have h5 : 0 ≤ Real.rpow (fF : ℝ) (cInner * ((Nat.choose (w + e) w : ℕ) : ℝ)) :=
      le_of_lt (Real.rpow_pos_of_pos hfF_pos _)
    positivity
  have hM_nonneg : 0 ≤ M := by
    rw [hM]; exact le_of_lt (Real.rpow_pos_of_pos (by positivity) _)
  have hsizeC_nonneg : 0 ≤ sizeC := le_of_lt hsizeC
  -- The pure-product bound, applied.
  have hprodApplied :
      C * ((fF ^ m : ℕ) : ℝ) * P ≤ sizeC * (n : ℝ) * M := by
    have := theorem14_almostLinearSize_productBound_pure n m fF kK Δ w e C cOuter cInner sizeC
      (le_of_lt hC) h2n hCle hfF_pos hbudget hf0 hf1 hf2 hf3 hf4 hf5
    simpa only [hP, hM, mul_assoc] using this
  have hfFm_pos : (0 : ℝ) < ((fF ^ m : ℕ) : ℝ) := by
    have hfFpos : 0 < fF := by exact_mod_cast hfF_pos
    have : 0 < fF ^ m := Nat.pow_pos hfFpos
    exact_mod_cast this
  -- `C·P ≤ sizeC·M`: divide the product residual by `fF^m ≥ n`.
  have hCP_le : C * P ≤ sizeC * M := by
    have hkey : C * ((fF ^ m : ℕ) : ℝ) * P ≤ sizeC * ((fF ^ m : ℕ) : ℝ) * M := by
      refine le_trans hprodApplied ?_
      have : sizeC * (n : ℝ) * M ≤ sizeC * ((fF ^ m : ℕ) : ℝ) * M :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hn_le_fFm hsizeC_nonneg) hM_nonneg
      exact this
    have hcancel := mul_le_mul_of_nonneg_right hkey (le_of_lt (inv_pos.mpr hfFm_pos))
    rw [mul_comm (C * ((fF ^ m : ℕ) : ℝ)) P] at hcancel
    rw [mul_comm (sizeC * ((fF ^ m : ℕ) : ℝ)) M] at hcancel
    rw [mul_assoc P, mul_assoc M] at hcancel
    rw [mul_inv_cancel_right₀ (ne_of_gt hfFm_pos) C, mul_inv_cancel_right₀ (ne_of_gt hfFm_pos) sizeC]
      at hcancel
    rw [mul_comm P C, mul_comm M sizeC] at hcancel
    exact hcancel
  have hrawP :
      (size : ℝ) ≤ C * (((N + fF ^ m : ℕ) : ℝ)) * P := by
    have heq :
        C * (((N + fF ^ m : ℕ) : ℝ)) *
            Real.rpow (fF : ℝ) cOuter *
            Real.rpow (kK : ℝ) (2 * (m : ℝ)) *
            (Δ : ℝ) ^ (4 : ℕ) *
            (fF : ℝ) ^ (w + 1) *
            Real.rpow (fF : ℝ) (cInner * ((Nat.choose (w + e) w : ℕ) : ℝ)) *
            (Δ : ℝ)
          = C * (((N + fF ^ m : ℕ) : ℝ)) * P := by rw [hP]; ring
    rw [← heq]; exact hraw
  refine le_trans hrawP ?_
  have hsplit :
      C * (((N + fF ^ m : ℕ) : ℝ)) * P = ((N : ℝ) * (C * P)) + (C * ((fF ^ m : ℕ) : ℝ) * P) := by
    push_cast; ring
  have hNterm : (N : ℝ) * (C * P) ≤ (N : ℝ) * (sizeC * M) :=
    mul_le_mul_of_nonneg_left hCP_le (by positivity)
  have hgoalRHS :
      sizeC * (((N + n : ℕ) : ℝ)) * M = ((N : ℝ) * (sizeC * M)) + (sizeC * (n : ℝ) * M) := by
    push_cast; ring
  rw [hsplit, hgoalRHS]
  exact add_le_add hNterm hprodApplied

/-- Almost-linear size core for the grid instance.

The almost-linear size bound for each instance, over the §9.6 grid instance `selGrid` and the
§9.5 construction `data`. It combines `theorem14_almostLinearSize_factorExponents_grid` (which
gives the family constant `sizeC`, the raw §9.5 size constants `C, cOuter, cInner` of the
construction with `C ≤ sizeC`, the raw bound, and the per-factor exponents) with the algebra
`theorem14_almostLinearSize_core_pure`. The conclusion bounds the size of the §9.5 output graph
by `sizeC·(N+n)·(max n 2)^{overhead n}`. Every factor is read off `selGrid` and `data`, so the
large-`|F|` and large-`C` counterexamples to a free-variable version do not apply
(`selGrid.fieldCard_le`, and `C` is the construction's own constant). -/
theorem theorem14_almostLinearSize_core (family : BipartiteExpanderFamily)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (Kw KF KK Kd Km : ℝ)
    (hKw : 0 ≤ Kw) (hKF : 0 ≤ KF) (hKK : 0 ≤ KK) (hKd : 0 ≤ Kd) (hKm : 0 ≤ Km)
    (Kc B1 : ℝ) (hKc : 0 ≤ Kc) (hB1 : 0 ≤ B1) (hB1sum : B1 + α < 1)
    (P0 : ℕ) (K0 B0 : ℝ) (hK0 : 0 ≤ K0) (hB0 : B0 < 1)
    (P5 : ℕ) (K5 B5 : ℝ) (hK5 : 0 ≤ K5) (hB5 : B5 < 1) :
    ∃ sizeC : ℝ, ∃ sizeN₀ : ℕ, 0 < sizeC ∧
      ∀ {ε : ℝ} {n k N : ℕ}
        (selGrid : Section96SelectedGridParametersFor
          family.toRightDegreeReductionProfile α n k N ε),
        section96ParameterRange α n k ε →
        sizeN₀ ≤ n →
        ∀ (input : Lemma95FinalRMHadLRConstructionInputRealized
            family.toRightDegreeReductionProfile lemma93PolyQ)
          (externals : Lemma95R2Externals_balanced family input),
          let data := lemma95_r2ProducerData_balanced_def family input externals
          input.input.source.rm.fieldCard = selGrid.toSel.selected.source.fieldCard →
          input.input.source.rm.dimension = selGrid.toSel.selected.source.dimension →
          input.input.subfieldKCard =
            selGrid.toSel.selected.fieldPrime ^ selGrid.toSel.selected.subfieldDegree →
          input.input.Delta = selGrid.toSel.selected.Delta →
          input.input.tupleCount = N →
          (6 + 6 * ((4 * Nat.clog 2
                ((externals.section96.outer.selected.tupleArity + 1) *
                  externals.section96.outer.selected.source.encodingDegree + 1) : ℕ) : ℝ) +
              ((data.innerInput.tupleArity : ℝ) + 6))
            ≤ Kc * (Real.log n) ^ B1 →
          Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
              ≤ KF * Real.log (Real.log n) + (Real.log n) ^ α →
          Real.log ((selGrid.toSel.selected.fieldPrime ^
              selGrid.toSel.selected.subfieldDegree : ℕ) : ℝ) ≤ KK * Real.log (Real.log n) →
          Real.log (selGrid.toSel.selected.Delta : ℝ) ≤ Kd * Real.log (Real.log n) →
          (selGrid.toSel.selected.source.dimension : ℝ) ≤ Km * (Real.log n) ^ (1 - α) →
          (data.toR2Data.composition.outer.target.dimension : ℝ)
              ≤ Kw * Real.log (Real.log n) →
          (Real.rpow (Real.logb 2 (n : ℝ)) (1 - α) +
                6 * Real.rpow (Real.logb 2 (n : ℝ)) α + 6) * Real.log 2
              + (selGrid.toSel.selected.source.dimension : ℝ) *
                  (Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
                    - Real.log (selGrid.gridAlpha : ℝ))
              ≤ K0 * (Real.log (Real.log n)) ^ P0 * (Real.log n) ^ B0 →
          (2 *
                ((Nat.choose
                  (data.toR2Data.composition.outer.target.dimension +
                    data.toR2Data.composition.outer.target.encodingDegree)
                  data.toR2Data.composition.outer.target.dimension : ℕ) : ℝ)) *
                Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
              + Real.log (selGrid.toSel.selected.Delta : ℝ)
              ≤ K5 * (Real.log (Real.log n)) ^ P5 * (Real.log n) ^ B5 →
          (((lemma95_output_of_producerData family input data).algorithm.params.size : ℕ) : ℝ) ≤
            sizeC * (((N + n : ℕ) : ℝ)) *
              Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) (theorem14Overhead n) := by
  obtain ⟨sizeC, sizeN₀, hsizeC_pos, hfac⟩ :=
    theorem14_almostLinearSize_factorExponents_grid family hα0 hα1
      Kw KF KK Kd Km hKw hKF hKK hKd hKm Kc B1 hKc hB1 hB1sum P0 K0 B0 hK0 hB0 P5 K5 B5 hK5 hB5
  refine ⟨sizeC, sizeN₀, hsizeC_pos, ?_⟩
  intro ε n k N selGrid hrange hn₀ input externals data hfF hdim hkK hΔ hN
    hcOuterWiden hlogF hlogK hlogΔ hmBd hwBd hb0dom hb5widen
  -- The grid residual supplies the raw size witnesses and the per-factor exponents.
  obtain ⟨C, cOuter, cInner, hC, hcOuter, hcInner, hCle, hraw, b0, b1, b2, b3, b4, b5,
      hbudget, hf0, hf1, hf2, hf3, hf4, hf5⟩ :=
    hfac selGrid hrange hn₀ input externals hfF hdim hkK hΔ hN
      hcOuterWiden hlogF hlogK hlogΔ hmBd hwBd hb0dom hb5widen
  -- Rewrite the per-factor bounds and the raw bound off `selGrid` onto the §9.5 `input`/`data`
  -- quantities by the linking equalities (`rfl` at the call site).
  have h2n : 2 ≤ n := hrange.1
  have hfF_pos : (0 : ℝ) < (input.input.source.rm.fieldCard : ℝ) := by
    rw [hfF]
    have h1 : (1 : ℕ) < selGrid.toSel.selected.source.fieldCard := by
      have := selGrid.two_le_gridAlpha
      have hle := selGrid.gridAlpha_le_fieldCard
      omega
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_of_lt h1)
  -- `n ≤ fF^m` from grid capacity `n ≤ h^m` and `h ≤ |F|`.
  have hn_le_fFm : (n : ℝ) ≤ ((input.input.source.rm.fieldCard ^
      input.input.source.rm.dimension : ℕ) : ℝ) := by
    rw [hfF, hdim]
    have h1 : n ≤ selGrid.toSel.selected.source.fieldCard ^
        selGrid.toSel.selected.source.dimension := by
      rw [selGrid.dimension_eq]
      exact le_trans selGrid.gridCapacity
        (Nat.pow_le_pow_left selGrid.gridAlpha_le_fieldCard _)
    exact_mod_cast h1
  -- Transport the per-factor exponent bounds onto the `input`/`data` factors.
  have hf0' : ((input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ) ≤
      (n : ℝ) * Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b0 := by rw [hfF, hdim]; exact hf0
  have hf1' : Real.rpow (input.input.source.rm.fieldCard : ℝ) cOuter ≤
      Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b1 := by rw [hfF]; exact hf1
  have hf2' : Real.rpow (input.input.subfieldKCard : ℝ)
      (2 * (input.input.source.rm.dimension : ℝ)) ≤
      Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b2 := by rw [hkK, hdim]; exact hf2
  have hf3' : (input.input.Delta : ℝ) ^ (4 : ℕ) ≤
      Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b3 := by rw [hΔ]; exact hf3
  have hf4' : (input.input.source.rm.fieldCard : ℝ) ^
      (data.toR2Data.composition.outer.target.dimension + 1) ≤
      Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b4 := by rw [hfF]; exact hf4
  have hf5' :
      Real.rpow (input.input.source.rm.fieldCard : ℝ)
        (cInner *
          ((Nat.choose
            (data.toR2Data.composition.outer.target.dimension +
              data.toR2Data.composition.outer.target.encodingDegree)
            data.toR2Data.composition.outer.target.dimension : ℕ) : ℝ)) *
        (input.input.Delta : ℝ) ≤
      Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b5 := by rw [hfF, hΔ]; exact hf5
  -- Apply `theorem14_almostLinearSize_core_pure` (`w := target.dimension`, `e := encodingDegree`).
  have hcore := theorem14_almostLinearSize_core_pure
    (lemma95_output_of_producerData family input data).algorithm.params.size N n
    input.input.source.rm.dimension input.input.source.rm.fieldCard
    input.input.subfieldKCard input.input.Delta
    data.toR2Data.composition.outer.target.dimension
    data.toR2Data.composition.outer.target.encodingDegree
    C cOuter cInner sizeC hC h2n hCle hsizeC_pos hfF_pos hn_le_fFm
    hbudget hf0' hf1' hf2' hf3' hf4' hf5' (by rw [hN] at hraw; exact hraw)
  exact hcore


open Real in
/-- Weakening of a bound `log (x + 2) ≤ headx + c·loglog n` to a larger head and coefficient. -/
theorem fb_weaken {x n : ℕ} {headx head c C₂ : ℝ}
    (hn16 : 16 ≤ n) (hheadx : headx ≤ head) (hc : c ≤ C₂)
    (h : Real.log ((x + 2 : ℕ) : ℝ) ≤ headx + c * Real.log (Real.log (n : ℝ))) :
    Real.log ((x + 2 : ℕ) : ℝ) ≤ head + C₂ * Real.log (Real.log (n : ℝ)) := by
  have hLL : (0 : ℝ) ≤ Real.log (Real.log (n : ℝ)) :=
    le_trans zero_le_one (section96_loglog_ge_one_nat hn16)
  have := mul_le_mul_of_nonneg_right hc hLL
  linarith [h, this, hheadx]

/-- A bound `log (M + 2) ≤ head + C₂·loglog n` for one scaled-field budget `M`, given a bound on
its numerator and an inequality between the coefficients. -/
theorem fb_scaledLeaf_le {ε' C e ELS Cnum headx head C₂ : ℝ} {num n : ℕ}
    (hε0 : 0 < ε') (hε1 : ε' < 1) (hC : 0 < C) (he : 0 < e) (hnum : 1 ≤ num) (hn16 : 16 ≤ n)
    (hheadx : headx ≤ head)
    (hErr : errorLogScale ε' ≤ ELS * Real.log (Real.log (n : ℝ)))
    (hnumb : Real.log (num : ℝ) ≤ headx + Cnum * Real.log (Real.log (n : ℝ)))
    (hc : 2 * Real.log 2 + theorem14LogBudgetConstant (max C 1) e⁻¹ * ELS + Cnum ≤ C₂) :
    Real.log ((theorem14ScaledFieldRealRpowBudgetMin ε' C e num + 2 : ℕ) : ℝ) ≤
      head + C₂ * Real.log (Real.log (n : ℝ)) := by
  have hw := theorem14_log_scaledFieldBudget_loglog_le hε0 hε1 hC he hnum hn16 hErr hnumb
  exact fb_weaken hn16 hheadx hc hw

/-- The coefficient in the fact-2 bound on `log fieldBudgetT14`: the nested maximum of the
coefficients of its 16 terms. Here `LS = log Stgt`, `LA = log Sabs`, `L262 = log 262144`. -/
noncomputable def theorem14FieldBudgetEnvelopeConstant_abstract
    (ELS0 Cd Cid Kd Cg Cup Cinner Crp Crd Car Cad Stgt Sabs : ℝ) : ℝ :=
  max (Real.log 19 + Cd)
   (max (2 * Real.log 2 + theorem14LogBudgetConstant (max 1 1) ((1 : ℝ) / 787)⁻¹ * ELS0 + Cd)
    (max (2 * Real.log 2 + theorem14LogBudgetConstant (max 1 1) ((1 : ℝ) / 787)⁻¹ *
            (Real.log ((theorem14CodeAbsorptionConstant : ℕ) : ℝ) + ELS0)
          + (Cd + (Real.log 2 + 1) + Kd))
     (max (2 * Real.log 2 + theorem14LogBudgetConstant (max Cinner 1) ((1 : ℝ))⁻¹ * ELS0
            + (Cd + (Real.log 2 + 1) + Kd))
      (max (2 * Real.log 2 + theorem14LogBudgetConstant (max 4 1) ((1 : ℝ) / (32 * 787))⁻¹ * ELS0 + Cd)
       (max (2 * Real.log 2 + theorem14LogBudgetConstant (max 4 1) ((1 : ℝ) / (32 * 787))⁻¹ *
               (Real.log Stgt + ELS0) + Cd)
        (max (2 * Real.log 2 + theorem14LogBudgetConstant (max Crp 1)
                (((1 : ℝ) / 16) * ((1 : ℝ) / 787))⁻¹ * ELS0
              + (Cd + (Real.log 2 + (Real.log 2 + 1) + max 0 (Real.log Cup) + Kd)))
         (max (2 * Real.log 2 + theorem14LogBudgetConstant (max Crp 1)
                 (((1 : ℝ) / 16) * ((1 : ℝ) / 787))⁻¹ * (Real.log Stgt + ELS0)
               + (Cd + (Real.log 2 + (Real.log 2 + 1) + max 0 (Real.log Cup) + Kd)))
          (max (2 * Real.log 2 + theorem14LogBudgetConstant (max Crd 1)
                  (((1 : ℝ) / 64) * ((1 : ℝ) / 787))⁻¹ * ELS0 + ((10 : ℕ) : ℝ) * Cid)
           (max (2 * Real.log 2 + theorem14LogBudgetConstant (max Crd 1)
                   (((1 : ℝ) / 64) * ((1 : ℝ) / 787))⁻¹ * (Real.log Stgt + ELS0)
                 + ((10 : ℕ) : ℝ) * Cid)
            (max (2 * Real.log 2 + theorem14LogBudgetConstant (max Crd 1)
                    (((1 : ℝ) / 32) * ((1 : ℝ) / 787))⁻¹ * ELS0 + ((6 : ℕ) : ℝ) * Cid)
             (max (2 * Real.log 2 + theorem14LogBudgetConstant (max Crd 1)
                     (((1 : ℝ) / 32) * ((1 : ℝ) / 787))⁻¹ * (Real.log Stgt + ELS0)
                   + ((6 : ℕ) : ℝ) * Cid)
              (max (2 * Real.log 2 + theorem14LogBudgetConstant (max Car 1)
                      (((1 : ℝ) / 16) * ((1 : ℝ) / 25971))⁻¹ * (Real.log Sabs + ELS0)
                    + (Cd + (Real.log 2 + 1)))
               (max (2 * Real.log 2 + theorem14LogBudgetConstant (max Car 1)
                       (((1 : ℝ) / 16) * ((1 : ℝ) / 25971))⁻¹ * (Real.log Sabs + (Real.log Stgt + ELS0))
                     + (Cd + (Real.log 2 + 1)))
                (max (2 * Real.log 2 + theorem14LogBudgetConstant (max Cad 1)
                        (((1 : ℝ) / 32) * ((1 : ℝ) / 25971))⁻¹ * (Real.log Sabs + ELS0)
                      + (5 * Cg + Cd))
                 (2 * Real.log 2 + theorem14LogBudgetConstant (max Cad 1)
                         (((1 : ℝ) / 32) * ((1 : ℝ) / 25971))⁻¹ * (Real.log Sabs + (Real.log Stgt + ELS0))
                       + (5 * Cg + Cd))))))))))))))))

/-- The fact-2 bound on the field budget: the logarithm of the 16-term maximum `fieldBudgetT14`
(plus 2) that floors `|F|` in the §9.6 grid is at most `head + C₂·loglog n`, with
`C₂ = theorem14FieldBudgetEnvelopeConstant_abstract`. The hypotheses are bounds on the atoms,
the error scale and the decoding degrees; in `theorem14InstanceData_of_chain` they come from
`section96_log_gridFieldData` (`hlogD`, `hlogID`), `hlogDelta`, `hLogGrid`, `hErr0`, `hk_logn`
and `hTΔ`. -/
theorem theorem14_log_fieldBudgetT14_loglog_le
    (family : BipartiteExpanderFamily)
    {ε head ELS0 Cd Cid Kd Cg Cup Cinner Crp Crd Car Cad Stgt Sabs : ℝ}
    {n k d' Δ innerDec gridDim : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hn16 : 16 ≤ n)
    (hd'1 : 1 ≤ d') (hk1 : 1 ≤ k) (hΔ1 : 1 ≤ Δ) (hid1 : 1 ≤ innerDec) (hgd1 : 1 ≤ gridDim)
    (hheadnn : 0 ≤ head)
    (hCinner : 0 < Cinner) (hCrp : 0 < Crp) (hCrd : 0 < Crd) (hCar : 0 < Car) (hCad : 0 < Cad)
    (hStgt : 1 ≤ Stgt) (hSabs : 1 ≤ Sabs) (hCup0 : 0 < Cup)
    (hErr0 : errorLogScale ε ≤ ELS0 * Real.log (Real.log (n : ℝ)))
    (hk_logn : (k : ℝ) ≤ 2 * Real.log (n : ℝ))
    (hTΔ : ((family.toRightDegreeReductionProfile.T Δ : ℕ) : ℝ) ≤ Cup * (Δ : ℝ))
    (hlogD : Real.log (d' : ℝ) ≤ head + Cd * Real.log (Real.log (n : ℝ)))
    (hlogID : Real.log (innerDec : ℝ) ≤ Cid * Real.log (Real.log (n : ℝ)))
    (hlogDelta : Real.log (Δ : ℝ) ≤ Kd * Real.log (Real.log (n : ℝ)))
    (hLogGrid : Real.log (gridDim : ℝ) ≤ Cg * Real.log (Real.log (n : ℝ))) :
    Real.log ((
      max (max (16 * d' + 1)
        (max (theorem14FieldBudgetMin ε d')
          (max (theorem14FieldCodeBudgetMin ε (d' * k * Δ))
            (max (theorem14ScaledFieldRealRpowBudgetMin ε Cinner 1 (d' * k * Δ))
              (max
                (max (theorem14ScaledFieldRealRpowBudgetMin ε 4 ((1 : ℝ) / (32 * 787)) d')
                     (theorem14ScaledFieldRealRpowBudgetMin (ε / Stgt) 4 ((1 : ℝ) / (32 * 787)) d'))
                (max
                  (max (theorem14ScaledFieldRealRpowBudgetMin ε Crp (((1 : ℝ) / 16) * ((1 : ℝ) / 787))
                          (d' * (k + family.toRightDegreeReductionProfile.T Δ)))
                       (theorem14ScaledFieldRealRpowBudgetMin (ε / Stgt) Crp
                          (((1 : ℝ) / 16) * ((1 : ℝ) / 787))
                          (d' * (k + family.toRightDegreeReductionProfile.T Δ))))
                  (max
                    (max (theorem14ScaledFieldRealRpowBudgetMin ε Crd (((1 : ℝ) / 64) * ((1 : ℝ) / 787))
                            (innerDec ^ 10))
                         (theorem14ScaledFieldRealRpowBudgetMin (ε / Stgt) Crd
                            (((1 : ℝ) / 64) * ((1 : ℝ) / 787)) (innerDec ^ 10)))
                    (max (theorem14ScaledFieldRealRpowBudgetMin ε Crd (((1 : ℝ) / 32) * ((1 : ℝ) / 787))
                            (innerDec ^ 6))
                         (theorem14ScaledFieldRealRpowBudgetMin (ε / Stgt) Crd
                            (((1 : ℝ) / 32) * ((1 : ℝ) / 787)) (innerDec ^ 6))))))))))
        (max
          (max (theorem14ScaledFieldRealRpowBudgetMin (ε / Sabs) Car
                  (((1 : ℝ) / 16) * ((1 : ℝ) / 25971)) (d' * k))
               (theorem14ScaledFieldRealRpowBudgetMin ((ε / Stgt) / Sabs) Car
                  (((1 : ℝ) / 16) * ((1 : ℝ) / 25971)) (d' * k)))
          (max (theorem14ScaledFieldRealRpowBudgetMin (ε / Sabs) Cad
                  (((1 : ℝ) / 32) * ((1 : ℝ) / 25971)) (gridDim ^ 5 * d'))
               (theorem14ScaledFieldRealRpowBudgetMin ((ε / Stgt) / Sabs) Cad
                  (((1 : ℝ) / 32) * ((1 : ℝ) / 25971)) (gridDim ^ 5 * d'))))
      + 2 : ℕ) : ℝ) ≤
      head + theorem14FieldBudgetEnvelopeConstant_abstract
        ELS0 Cd Cid Kd Cg Cup Cinner Crp Crd Car Cad Stgt Sabs
        * Real.log (Real.log (n : ℝ)) := by
  -- scaled error positivity / `< 1`
  have hStgtpos : 0 < Stgt := lt_of_lt_of_le one_pos hStgt
  have hSabspos : 0 < Sabs := lt_of_lt_of_le one_pos hSabs
  have hεStgt0 : 0 < ε / Stgt := div_pos hε0 hStgtpos
  have hεStgt1 : ε / Stgt < 1 := by rw [div_lt_one hStgtpos]; linarith
  have hεSabs0 : 0 < ε / Sabs := div_pos hε0 hSabspos
  have hεSabs1 : ε / Sabs < 1 := by rw [div_lt_one hSabspos]; linarith
  have hεSS0 : 0 < ε / Stgt / Sabs := div_pos hεStgt0 hSabspos
  have hεSS1 : ε / Stgt / Sabs < 1 :=
    div_div_lt_one_of_lt_one_of_one_le hεStgt1 hSabs hSabspos
  have h262 : (1 : ℝ) ≤ ((theorem14CodeAbsorptionConstant : ℕ) : ℝ) := by
    unfold theorem14CodeAbsorptionConstant; norm_num
  have hε2620 : 0 < ε / ((theorem14CodeAbsorptionConstant : ℕ) : ℝ) := div_pos hε0 (by linarith)
  have hε2621 : ε / ((theorem14CodeAbsorptionConstant : ℕ) : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  -- error-log bounds
  have hErrStgt : errorLogScale (ε / Stgt) ≤
      (Real.log Stgt + ELS0) * Real.log (Real.log (n : ℝ)) :=
    theorem14_errorLogScale_div_loglog_le hε0 hn16 hStgt hErr0
  have hErrSabs : errorLogScale (ε / Sabs) ≤
      (Real.log Sabs + ELS0) * Real.log (Real.log (n : ℝ)) :=
    theorem14_errorLogScale_div_loglog_le hε0 hn16 hSabs hErr0
  have hErrSS : errorLogScale (ε / Stgt / Sabs) ≤
      (Real.log Sabs + (Real.log Stgt + ELS0)) * Real.log (Real.log (n : ℝ)) :=
    theorem14_errorLogScale_div_loglog_le hεStgt0 hn16 hSabs hErrStgt
  have hErr262 : errorLogScale (ε / ((theorem14CodeAbsorptionConstant : ℕ) : ℝ)) ≤
      (Real.log ((theorem14CodeAbsorptionConstant : ℕ) : ℝ) + ELS0) * Real.log (Real.log (n : ℝ)) :=
    theorem14_errorLogScale_div_loglog_le hε0 hn16 h262 hErr0
  -- numerator `≥ 1`
  have hmul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ a * b := fun a b ha hb =>
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hdkD : 1 ≤ d' * k * Δ := hmul _ _ (hmul _ _ hd'1 hk1) hΔ1
  have hdk : 1 ≤ d' * k := hmul _ _ hd'1 hk1
  have hdkT : 1 ≤ d' * (k + family.toRightDegreeReductionProfile.T Δ) := hmul _ _ hd'1 (by omega)
  have hid10 : 1 ≤ innerDec ^ 10 := Nat.one_le_pow _ _ (by omega)
  have hid6 : 1 ≤ innerDec ^ 6 := Nat.one_le_pow _ _ (by omega)
  have hgd5d : 1 ≤ gridDim ^ 5 * d' := hmul _ _ (Nat.one_le_pow _ _ (by omega)) hd'1
  -- numerator log bounds
  have hnumDelta := theorem14_log_decodingMulPrimeDelta_loglog_le hn16 hd'1 hk1 hΔ1 hk_logn hlogD hlogDelta
  have hnumPrime := theorem14_log_decodingMulPrime_loglog_le hn16 hd'1 hk1 hk_logn hlogD
  have hnumAddT := theorem14_log_decodingMulPrimeAddT_loglog_le family hn16 hd'1 hk1 hΔ1 hCup0 hk_logn hTΔ hlogD hlogDelta
  have hnumGrid := theorem14_log_gridPowMulDecoding_loglog_le hd'1 hgd1 hLogGrid hlogD
  have hnumID10 := theorem14_log_innerDecPow_loglog_le (n := n) (innerDec := innerDec) (p := 10) hlogID
  have hnumID6 := theorem14_log_innerDecPow_loglog_le (n := n) (innerDec := innerDec) (p := 6) hlogID
  -- the common right-hand side
  set LL : ℝ := Real.log (Real.log (n : ℝ)) with hLLdef
  -- bounds on the individual terms, each with coefficient at most `C₂`
  have h16d : Real.log ((16 * d' + 1 + 2 : ℕ) : ℝ) ≤
      head + theorem14FieldBudgetEnvelopeConstant_abstract
        ELS0 Cd Cid Kd Cg Cup Cinner Crp Crd Car Cad Stgt Sabs * LL := by
    refine fb_weaken hn16 le_rfl ?_ (theorem14_log_sixteenDecAddThree_loglog_le hn16 hd'1 hlogD)
    unfold theorem14FieldBudgetEnvelopeConstant_abstract
    solve_by_elim (maxDepth := 26) [le_max_of_le_left, le_max_of_le_right, le_refl]
  have hFBM : Real.log ((theorem14FieldBudgetMin ε d' + 2 : ℕ) : ℝ) ≤
      head + theorem14FieldBudgetEnvelopeConstant_abstract
        ELS0 Cd Cid Kd Cg Cup Cinner Crp Crd Car Cad Stgt Sabs * LL := by
    rw [theorem14_fieldBudgetMin_eq]
    refine fb_scaledLeaf_le hε0 hε1 (by norm_num) (by norm_num) hd'1 hn16 le_rfl hErr0 hlogD ?_
    unfold theorem14FieldBudgetEnvelopeConstant_abstract
    solve_by_elim (maxDepth := 26) [le_max_of_le_left, le_max_of_le_right, le_refl]
  have hFCBM : Real.log ((theorem14FieldCodeBudgetMin ε (d' * k * Δ) + 2 : ℕ) : ℝ) ≤
      head + theorem14FieldBudgetEnvelopeConstant_abstract
        ELS0 Cd Cid Kd Cg Cup Cinner Crp Crd Car Cad Stgt Sabs * LL := by
    unfold theorem14FieldCodeBudgetMin
    rw [theorem14_fieldBudgetMin_eq]
    refine fb_scaledLeaf_le hε2620 hε2621 (by norm_num) (by norm_num) hdkD hn16 le_rfl hErr262 hnumDelta ?_
    unfold theorem14FieldBudgetEnvelopeConstant_abstract
    solve_by_elim (maxDepth := 26) [le_max_of_le_left, le_max_of_le_right, le_refl]
  have hinnerC : Real.log ((theorem14ScaledFieldRealRpowBudgetMin ε Cinner 1 (d' * k * Δ) + 2 : ℕ) : ℝ) ≤
      head + theorem14FieldBudgetEnvelopeConstant_abstract
        ELS0 Cd Cid Kd Cg Cup Cinner Crp Crd Car Cad Stgt Sabs * LL := by
    refine fb_scaledLeaf_le hε0 hε1 hCinner (by norm_num) hdkD hn16 le_rfl hErr0 hnumDelta ?_
    unfold theorem14FieldBudgetEnvelopeConstant_abstract
    solve_by_elim (maxDepth := 26) [le_max_of_le_left, le_max_of_le_right, le_refl]
  have hd1 : Real.log ((theorem14ScaledFieldRealRpowBudgetMin ε 4 ((1 : ℝ) / (32 * 787)) d' + 2 : ℕ) : ℝ) ≤
      head + theorem14FieldBudgetEnvelopeConstant_abstract
        ELS0 Cd Cid Kd Cg Cup Cinner Crp Crd Car Cad Stgt Sabs * LL := by
    refine fb_scaledLeaf_le hε0 hε1 (by norm_num) (by norm_num) hd'1 hn16 le_rfl hErr0 hlogD ?_
    unfold theorem14FieldBudgetEnvelopeConstant_abstract
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_left _ _))))
  have hd2 : Real.log ((theorem14ScaledFieldRealRpowBudgetMin (ε / Stgt) 4 ((1 : ℝ) / (32 * 787)) d' + 2 : ℕ) : ℝ) ≤
      head + theorem14FieldBudgetEnvelopeConstant_abstract
        ELS0 Cd Cid Kd Cg Cup Cinner Crp Crd Car Cad Stgt Sabs * LL := by
    refine fb_scaledLeaf_le hεStgt0 hεStgt1 (by norm_num) (by norm_num) hd'1 hn16 le_rfl hErrStgt hlogD ?_
    unfold theorem14FieldBudgetEnvelopeConstant_abstract
    iterate 5 (apply le_max_of_le_right)
    exact le_max_left _ _
  have ho1 : Real.log ((theorem14ScaledFieldRealRpowBudgetMin ε Crp (((1 : ℝ) / 16) * ((1 : ℝ) / 787))
        (d' * (k + family.toRightDegreeReductionProfile.T Δ)) + 2 : ℕ) : ℝ) ≤
      head + theorem14FieldBudgetEnvelopeConstant_abstract
        ELS0 Cd Cid Kd Cg Cup Cinner Crp Crd Car Cad Stgt Sabs * LL := by
    refine fb_scaledLeaf_le hε0 hε1 hCrp (by norm_num) hdkT hn16 le_rfl hErr0 hnumAddT ?_
    unfold theorem14FieldBudgetEnvelopeConstant_abstract
    iterate 6 (apply le_max_of_le_right)
    exact le_max_left _ _
  have ho2 : Real.log ((theorem14ScaledFieldRealRpowBudgetMin (ε / Stgt) Crp (((1 : ℝ) / 16) * ((1 : ℝ) / 787))
        (d' * (k + family.toRightDegreeReductionProfile.T Δ)) + 2 : ℕ) : ℝ) ≤
      head + theorem14FieldBudgetEnvelopeConstant_abstract
        ELS0 Cd Cid Kd Cg Cup Cinner Crp Crd Car Cad Stgt Sabs * LL := by
    refine fb_scaledLeaf_le hεStgt0 hεStgt1 hCrp (by norm_num) hdkT hn16 le_rfl hErrStgt hnumAddT ?_
    unfold theorem14FieldBudgetEnvelopeConstant_abstract
    iterate 7 (apply le_max_of_le_right)
    exact le_max_left _ _
  have hs1 : Real.log ((theorem14ScaledFieldRealRpowBudgetMin ε Crd (((1 : ℝ) / 64) * ((1 : ℝ) / 787))
        (innerDec ^ 10) + 2 : ℕ) : ℝ) ≤
      head + theorem14FieldBudgetEnvelopeConstant_abstract
        ELS0 Cd Cid Kd Cg Cup Cinner Crp Crd Car Cad Stgt Sabs * LL := by
    refine fb_scaledLeaf_le hε0 hε1 hCrd (by norm_num) hid10 hn16 hheadnn hErr0 hnumID10 ?_
    unfold theorem14FieldBudgetEnvelopeConstant_abstract
    iterate 8 (apply le_max_of_le_right)
    exact le_max_left _ _
  have hs2 : Real.log ((theorem14ScaledFieldRealRpowBudgetMin (ε / Stgt) Crd (((1 : ℝ) / 64) * ((1 : ℝ) / 787))
        (innerDec ^ 10) + 2 : ℕ) : ℝ) ≤
      head + theorem14FieldBudgetEnvelopeConstant_abstract
        ELS0 Cd Cid Kd Cg Cup Cinner Crp Crd Car Cad Stgt Sabs * LL := by
    refine fb_scaledLeaf_le hεStgt0 hεStgt1 hCrd (by norm_num) hid10 hn16 hheadnn hErrStgt hnumID10 ?_
    unfold theorem14FieldBudgetEnvelopeConstant_abstract
    iterate 9 (apply le_max_of_le_right)
    exact le_max_left _ _
  have hde1 : Real.log ((theorem14ScaledFieldRealRpowBudgetMin ε Crd (((1 : ℝ) / 32) * ((1 : ℝ) / 787))
        (innerDec ^ 6) + 2 : ℕ) : ℝ) ≤
      head + theorem14FieldBudgetEnvelopeConstant_abstract
        ELS0 Cd Cid Kd Cg Cup Cinner Crp Crd Car Cad Stgt Sabs * LL := by
    refine fb_scaledLeaf_le hε0 hε1 hCrd (by norm_num) hid6 hn16 hheadnn hErr0 hnumID6 ?_
    unfold theorem14FieldBudgetEnvelopeConstant_abstract
    iterate 10 (apply le_max_of_le_right)
    exact le_max_left _ _
  have hde2 : Real.log ((theorem14ScaledFieldRealRpowBudgetMin (ε / Stgt) Crd (((1 : ℝ) / 32) * ((1 : ℝ) / 787))
        (innerDec ^ 6) + 2 : ℕ) : ℝ) ≤
      head + theorem14FieldBudgetEnvelopeConstant_abstract
        ELS0 Cd Cid Kd Cg Cup Cinner Crp Crd Car Cad Stgt Sabs * LL := by
    refine fb_scaledLeaf_le hεStgt0 hεStgt1 hCrd (by norm_num) hid6 hn16 hheadnn hErrStgt hnumID6 ?_
    unfold theorem14FieldBudgetEnvelopeConstant_abstract
    iterate 11 (apply le_max_of_le_right)
    exact le_max_left _ _
  have habsF1 : Real.log ((theorem14ScaledFieldRealRpowBudgetMin (ε / Sabs) Car
        (((1 : ℝ) / 16) * ((1 : ℝ) / 25971)) (d' * k) + 2 : ℕ) : ℝ) ≤
      head + theorem14FieldBudgetEnvelopeConstant_abstract
        ELS0 Cd Cid Kd Cg Cup Cinner Crp Crd Car Cad Stgt Sabs * LL := by
    refine fb_scaledLeaf_le hεSabs0 hεSabs1 hCar (by norm_num) hdk hn16 le_rfl hErrSabs hnumPrime ?_
    unfold theorem14FieldBudgetEnvelopeConstant_abstract
    iterate 12 (apply le_max_of_le_right)
    exact le_max_left _ _
  have habsF2 : Real.log ((theorem14ScaledFieldRealRpowBudgetMin (ε / Stgt / Sabs) Car
        (((1 : ℝ) / 16) * ((1 : ℝ) / 25971)) (d' * k) + 2 : ℕ) : ℝ) ≤
      head + theorem14FieldBudgetEnvelopeConstant_abstract
        ELS0 Cd Cid Kd Cg Cup Cinner Crp Crd Car Cad Stgt Sabs * LL := by
    refine fb_scaledLeaf_le hεSS0 hεSS1 hCar (by norm_num) hdk hn16 le_rfl hErrSS hnumPrime ?_
    unfold theorem14FieldBudgetEnvelopeConstant_abstract
    iterate 13 (apply le_max_of_le_right)
    exact le_max_left _ _
  have habsD1 : Real.log ((theorem14ScaledFieldRealRpowBudgetMin (ε / Sabs) Cad
        (((1 : ℝ) / 32) * ((1 : ℝ) / 25971)) (gridDim ^ 5 * d') + 2 : ℕ) : ℝ) ≤
      head + theorem14FieldBudgetEnvelopeConstant_abstract
        ELS0 Cd Cid Kd Cg Cup Cinner Crp Crd Car Cad Stgt Sabs * LL := by
    refine fb_scaledLeaf_le hεSabs0 hεSabs1 hCad (by norm_num) hgd5d hn16 le_rfl hErrSabs hnumGrid ?_
    unfold theorem14FieldBudgetEnvelopeConstant_abstract
    iterate 14 (apply le_max_of_le_right)
    exact le_max_left _ _
  have habsD2 : Real.log ((theorem14ScaledFieldRealRpowBudgetMin (ε / Stgt / Sabs) Cad
        (((1 : ℝ) / 32) * ((1 : ℝ) / 25971)) (gridDim ^ 5 * d') + 2 : ℕ) : ℝ) ≤
      head + theorem14FieldBudgetEnvelopeConstant_abstract
        ELS0 Cd Cid Kd Cg Cup Cinner Crp Crd Car Cad Stgt Sabs * LL := by
    refine fb_scaledLeaf_le hεSS0 hεSS1 hCad (by norm_num) hgd5d hn16 le_rfl hErrSS hnumGrid ?_
    unfold theorem14FieldBudgetEnvelopeConstant_abstract
    iterate 14 (apply le_max_of_le_right)
    exact le_max_right _ _
  -- combine the bounds over the tree of maxima
  exact section96_log_add_two_max_le
    (section96_log_add_two_max_le h16d
      (section96_log_add_two_max_le hFBM
        (section96_log_add_two_max_le hFCBM
          (section96_log_add_two_max_le hinnerC
            (section96_log_add_two_max_le (section96_log_add_two_max_le hd1 hd2)
              (section96_log_add_two_max_le (section96_log_add_two_max_le ho1 ho2)
                (section96_log_add_two_max_le (section96_log_add_two_max_le hs1 hs2)
                                              (section96_log_add_two_max_le hde1 hde2))))))))
    (section96_log_add_two_max_le (section96_log_add_two_max_le habsF1 habsF2)
                                  (section96_log_add_two_max_le habsD1 habsD2))


open Real in
/-- The fact-2 bound on `log |F|`. From the §9.6 grid decomposition `fieldBound = max gfb fbt`,
`Bᵟ = 0`, the subfield bound `hlogKenv`, and bounds of the form `head + C·S` on the two terms
(`hAfield` for the grid field bound, `hlogFB2` for `fieldBudgetT14`), it gives
`log|F| ≤ (3·KK + max C₁ C₂)·S + (log n)^α`. -/
theorem theorem14_fact2_combine_scaled
    {profile : RightDegreeReductionProfile} {α : ℝ} {n k N : ℕ} {ε : ℝ}
    (selGrid : Section96SelectedGridParametersFor profile α n k N ε)
    (hp_prime : 1 ≤ selGrid.toSel.selected.fieldPrime)
    (hα1 : α < 1) (hn16 : 16 ≤ n)
    {gfb fbt : ℕ} {KK C₁ C₂ S : ℝ} (hS0 : (0 : ℝ) ≤ S)
    (hFieldBoundVal : selGrid.fieldBound = max gfb fbt)
    (hDeltaFieldDegreeBudgetVal : selGrid.deltaFieldDegreeBudget = 0)
    (hlogKenv : Real.log ((selGrid.toSel.selected.fieldPrime ^
          selGrid.toSel.selected.subfieldDegree : ℕ) : ℝ) ≤
        KK * S)
    (hAfield : Real.log ((gfb + 2 : ℕ) : ℝ) ≤
        (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α + C₁ * S)
    (hlogFB2 : Real.log ((fbt + 2 : ℕ) : ℝ) ≤
        (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α + C₂ * S) :
    Real.log (selGrid.toSel.selected.source.fieldCard : ℝ) ≤
      (3 * KK + max C₁ C₂) * S + (Real.log (n : ℝ)) ^ α := by
  have hd := section96_logF_decomp selGrid hp_prime
  rw [hDeltaFieldDegreeBudgetVal, hFieldBoundVal] at hd
  -- `log((max gfb fbt) + 2) ≤ max (log(gfb+2)) (log(fbt+2))`
  have hmaxlog : Real.log ((max gfb fbt + 2 : ℕ) : ℝ) ≤
      max (Real.log ((gfb + 2 : ℕ) : ℝ)) (Real.log ((fbt + 2 : ℕ) : ℝ)) := by
    rcases le_total gfb fbt with hle | hle
    · rw [Nat.max_eq_right hle]; exact le_max_right _ _
    · rw [Nat.max_eq_left hle]; exact le_max_left _ _
  have hF : Real.log (selGrid.toSel.selected.source.fieldCard : ℝ) ≤
      3 * Real.log ((selGrid.toSel.selected.fieldPrime ^
          selGrid.toSel.selected.subfieldDegree : ℕ) : ℝ)
        + max (Real.log ((gfb + 2 : ℕ) : ℝ)) (Real.log ((fbt + 2 : ℕ) : ℝ)) := by
    have hcoef : (3 + ((0 : ℕ) : ℝ)) = 3 := by norm_num
    rw [hcoef] at hd
    linarith [hd, hmaxlog]
  exact section96_log_fieldCard_combine_scaled hα1 hn16 hS0 hlogKenv hAfield hlogFB2 hF



/-- The `S := loglog n` instance of `theorem14_fact2_combine_scaled`. -/
theorem theorem14_fact2_combine
    {profile : RightDegreeReductionProfile} {α : ℝ} {n k N : ℕ} {ε : ℝ}
    (selGrid : Section96SelectedGridParametersFor profile α n k N ε)
    (hp_prime : 1 ≤ selGrid.toSel.selected.fieldPrime)
    (hα1 : α < 1) (hn16 : 16 ≤ n)
    {gfb fbt : ℕ} {KK C₁ C₂ : ℝ}
    (hFieldBoundVal : selGrid.fieldBound = max gfb fbt)
    (hDeltaFieldDegreeBudgetVal : selGrid.deltaFieldDegreeBudget = 0)
    (hlogKenv : Real.log ((selGrid.toSel.selected.fieldPrime ^
          selGrid.toSel.selected.subfieldDegree : ℕ) : ℝ) ≤
        KK * Real.log (Real.log (n : ℝ)))
    (hAfield : Real.log ((gfb + 2 : ℕ) : ℝ) ≤
        (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α + C₁ * Real.log (Real.log (n : ℝ)))
    (hlogFB2 : Real.log ((fbt + 2 : ℕ) : ℝ) ≤
        (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α + C₂ * Real.log (Real.log (n : ℝ))) :
    Real.log (selGrid.toSel.selected.source.fieldCard : ℝ) ≤
      (3 * KK + max C₁ C₂) * Real.log (Real.log (n : ℝ)) + (Real.log (n : ℝ)) ^ α :=
  theorem14_fact2_combine_scaled selGrid hp_prime hα1 hn16
    (le_trans (zero_le_one : (0 : ℝ) ≤ 1) (section96_loglog_ge_one_nat hn16))
    hFieldBoundVal hDeltaFieldDegreeBudgetVal hlogKenv hAfield hlogFB2
end

end
end PCP.MRTwoQuery
