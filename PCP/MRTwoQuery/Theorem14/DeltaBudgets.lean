import PCP.MRTwoQuery.Theorem14.Budgets

/-!
# Theorem 14: the Δ, prime and subfield budgets

The lower bounds (budgets) on the selected parameters used in `theorem14InstanceData_of_chain`,
other than the §18 field budgets of `Theorem14.Budgets`: the prime budget `pmin`
(`theorem14PminT14`), the §9.4 inner witness constant `Cval` (`theorem14CvalT14`), the `Δ` budget
`δ_min` (`theorem14DeltaMinT14`) and the subfield budget (`theorem14SubfieldMinT14`). The file
also proves the facts derived from them:

* the four admissibility conditions required by `section96AlignedGridSelection`;
* `theorem14_deltaMinT14_logNatSize_le`, the bound `log δ_min ≤ C · log(1/ε)`;
* `theorem14_logSection96DeltaChoice_le_of_bridge`, a bound on `log Δ` in terms of any upper
  bound `B` on `errorLogScale ε`.

None of these mentions `n`, `k`, `α` or the parameter range: they are bounds in `ε` alone, so the
Theorem 14 regime and the low-error regime of Theorem 5 share them.
-/

noncomputable section
open scoped BigOperators

namespace PCP.MRTwoQuery
section

variable (family : BipartiteExpanderFamily) (ε : ℝ)

/-! ### Two outer-absorption exponents -/

/-- The outer-absorption subfield exponent `theorem14OuterAbsorptionSubfieldExponent`. -/
def theorem14OuterAbsorptionSubfieldExponentT14 : ℝ :=
  theorem14OuterAbsorptionSubfieldExponent

/-- The outer-absorption `Δ` exponent `((1 - α)/4) · theorem14OuterAbsorptionExponent` of the
family's right-degree reduction profile. -/
def theorem14OuterAbsorptionDeltaExponentT14 : ℝ :=
  theorem14OuterAbsorptionDeltaExponent family.toRightDegreeReductionProfile

/-! ### The prime budget `pmin` -/

/-- The larger of the two alphabet prime budgets: `theorem14PrimeBudgetMin ε` (for the §18
alphabet term) and `theorem14PrimeCodeBudgetMin ε` (for the code-small term). -/
def theorem14PBaseBudgetT14 : ℕ :=
  max (theorem14PrimeBudgetMin ε) (theorem14PrimeCodeBudgetMin ε)

/-- The prime budget `⌈(C/ε)^(12·787)⌉`, with `C = theorem14InnerConstT14 family`: for `p` at least
this value, `(1/p)^(1/(12·787)) ≤ ε / C`. -/
def theorem14PInnerBudgetT14 : ℕ :=
  theorem14RealRpowBudgetMin ε (theorem14InnerConstT14 family) theorem14InnerLExponentT14

/-- §9.4 inner δ_min witness constant `Cval = max(√2, (1/c_T)^{1-α})` (field-independent). -/
def theorem14CvalT14 : ℝ :=
  max (Real.sqrt 2)
    (Real.rpow (1 / family.toRightDegreeReductionProfile.T_theta_linear.choose)
      (1 - family.toRightDegreeReductionProfile.alpha))

/-- The prime budget `pmin = max(65, theorem14PBaseBudgetT14 ε, theorem14PInnerBudgetT14 family ε)`
imposed on the selected field characteristic. -/
def theorem14PminT14 : ℕ :=
  max 65 (max (theorem14PBaseBudgetT14 ε) (theorem14PInnerBudgetT14 family ε))

/-! ### The `Δ` budget `δ_min` -/

/-- The `Δ` budget for the §16 outer-RMRR `Δ` term, at error `ε` and at the rescaled error
`ε / theorem14OuterTargetScale`. -/
def theorem14OuterRawDeltaBudgetT14 : ℕ :=
  max
    (theorem14RealRpowBudgetMin ε (theorem14OuterRMRRRpowConstT14 family)
      (theorem14OuterRMRRDeltaExponentT14 family))
    (theorem14RealRpowBudgetMin (theorem14OuterScaledErrorT14 ε)
      (theorem14OuterRMRRRpowConstT14 family) (theorem14OuterRMRRDeltaExponentT14 family))

/-- The `Δ` budgets for the code-small, inner `δ_min` and outer-RMRR terms, combined by `max`. -/
def theorem14DeltaMinCoreT14 : ℕ :=
  max
    (max (theorem14ReciprocalCodeBudgetMin ε)
      (theorem14RealRpowBudgetMin ε (theorem14InnerConstT14 family)
        (theorem14InnerDeltaExponentT14 family)))
    (theorem14OuterRawDeltaBudgetT14 family ε)

/-- The `Δ` budget for the §16 outer-absorption term, at error `ε / S` and `ε / (T·S)`, where `S`
and `T` are the outer absorption and target scales. -/
def theorem14OuterAbsorptionDeltaBudgetT14 : ℕ :=
  max
    (theorem14RealRpowBudgetMin (theorem14OuterAbsorptionErrorT14 ε)
      (theorem14OuterAbsorptionRMRRConstT14 family)
      (theorem14OuterAbsorptionDeltaExponentT14 family))
    (theorem14RealRpowBudgetMin (theorem14OuterScaledAbsorptionErrorT14 ε)
      (theorem14OuterAbsorptionRMRRConstT14 family)
      (theorem14OuterAbsorptionDeltaExponentT14 family))

/-- The `Δ` budget `δ_min`: the maximum of all six `Δ` budgets of the `δ_min ≤ ε` argument.  The
selected `Δ` is at least this value. -/
def theorem14DeltaMinT14 : ℕ :=
  max (theorem14DeltaMinCoreT14 family ε) (theorem14OuterAbsorptionDeltaBudgetT14 family ε)

/-! ### The subfield budget -/

/-- The subfield budgets for the code-small term (`⌈C_code/ε⌉`) and the inner term
(`⌈C/ε⌉`), combined by `max`. -/
def theorem14SubfieldBaseMinT14 : ℕ :=
  max (theorem14ReciprocalCodeBudgetMin ε)
    (theorem14RealRpowBudgetMin ε (theorem14InnerConstT14 family) 1)

/-- The subfield budget for the §16 outer-absorption dimension term, `⌈gridDim^10 · (C/ε')^(1/e)⌉`,
at both rescaled errors `ε' = ε / S` and `ε' = ε / (T·S)`. -/
def theorem14SubfieldOuterAbsorptionBudgetT14 (gridDim : ℕ) : ℕ :=
  max
    (theorem14ScaledFieldRealRpowBudgetMin (theorem14OuterAbsorptionErrorT14 ε)
      (theorem14OuterAbsorptionDimensionConstT14 family)
      theorem14OuterAbsorptionSubfieldExponentT14 (gridDim ^ (10 : ℕ)))
    (theorem14ScaledFieldRealRpowBudgetMin (theorem14OuterScaledAbsorptionErrorT14 ε)
      (theorem14OuterAbsorptionDimensionConstT14 family)
      theorem14OuterAbsorptionSubfieldExponentT14 (gridDim ^ (10 : ℕ)))

/-- The subfield budget: a lower bound on the subfield size `p^subfieldDegree`, the maximum of
`theorem14SubfieldBaseMinT14` and `theorem14SubfieldOuterAbsorptionBudgetT14`. -/
def theorem14SubfieldMinT14 (gridDim : ℕ) : ℕ :=
  max (theorem14SubfieldBaseMinT14 family ε)
    (theorem14SubfieldOuterAbsorptionBudgetT14 family ε gridDim)

/-! ### Positivity of the constants and exponents -/

theorem theorem14CvalT14_nonneg : 0 ≤ theorem14CvalT14 family :=
  le_trans (Real.sqrt_nonneg 2) (le_max_left _ _)

theorem theorem14CvalT14_ge_one : 1 ≤ theorem14CvalT14 family :=
  le_trans (le_of_lt Real.one_lt_sqrt_two) (le_max_left _ _)

theorem theorem14InnerDeltaExponentT14_pos : 0 < theorem14InnerDeltaExponentT14 family := by
  have hα : 0 < 1 - family.toRightDegreeReductionProfile.alpha :=
    sub_pos.mpr family.toRightDegreeReductionProfile.alpha_lt_one
  unfold theorem14InnerDeltaExponentT14 theorem14InnerDeltaExponent
  positivity

theorem theorem14OuterRMRRDeltaExponentT14_pos :
    0 < theorem14OuterRMRRDeltaExponentT14 family := by
  have hα : 0 < 1 - family.toRightDegreeReductionProfile.alpha :=
    sub_pos.mpr family.toRightDegreeReductionProfile.alpha_lt_one
  unfold theorem14OuterRMRRDeltaExponentT14 theorem14OuterRMRRDeltaExponent
  positivity

theorem theorem14OuterAbsorptionExponentT14_pos : (0 : ℝ) < theorem14OuterAbsorptionExponentT14 := by
  unfold theorem14OuterAbsorptionExponentT14 theorem14OuterAbsorptionExponent
  norm_num

theorem theorem14OuterAbsorptionDeltaExponentT14_pos :
    0 < theorem14OuterAbsorptionDeltaExponentT14 family := by
  have hα : 0 < 1 - family.toRightDegreeReductionProfile.alpha :=
    sub_pos.mpr family.toRightDegreeReductionProfile.alpha_lt_one
  have he : (0 : ℝ) < theorem14OuterAbsorptionExponent :=
    theorem14OuterAbsorptionExponentT14_pos
  unfold theorem14OuterAbsorptionDeltaExponentT14 theorem14OuterAbsorptionDeltaExponent
  positivity

theorem theorem14OuterAbsorptionScale_pos : (0 : ℝ) < theorem14OuterAbsorptionScale := by
  unfold theorem14OuterAbsorptionScale theorem14OuterAbsorptionExponent
  exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 8) _

theorem theorem14OuterTargetScale_pos : (0 : ℝ) < theorem14OuterTargetScale := by
  unfold theorem14OuterTargetScale
  exact Real.rpow_pos_of_pos
    (by norm_num [theorem14OuterTargetScaleConstant] :
      (0 : ℝ) < theorem14OuterTargetScaleConstant) _

/-! ### The four admissibility conditions of the grid selector

`section96AlignedGridSelection` needs `262145 ≤ pmin`, `1 ≤ δ_min`, and the two strict §9.4
inner-δ bounds `Cval · (1/pmin)^(1/12) < 1/4` and `Cval · (1/δ_min)^(1-α) < 1/4`. They follow
from `theorem14_innerCode_pmin_floor`, `theorem14_innerDelta_prime_branch` and
`theorem14_innerDelta_delta_branch`, applied to the corresponding component of the `max`. -/

theorem theorem14PInnerBudgetT14_le_pmin :
    theorem14PInnerBudgetT14 family ε ≤ theorem14PminT14 family ε :=
  le_trans (le_max_right _ _) (le_max_right _ _)

theorem theorem14_pminT14_innerCode (hε0 : 0 < ε) (hε1 : ε < 1) :
    262145 ≤ theorem14PminT14 family ε :=
  le_trans (theorem14_innerCode_pmin_floor family ε hε0 hε1)
    (theorem14PInnerBudgetT14_le_pmin family ε)

theorem theorem14_pminT14_innerDelta (hε0 : 0 < ε) (hε1 : ε < 1) :
    theorem14CvalT14 family * Real.rpow (1 / (theorem14PminT14 family ε : ℝ)) (1 / 12) < 1 / 4 :=
  theorem14_innerDelta_prime_branch family ε hε0 hε1 (theorem14CvalT14_ge_one family)
    (theorem14PInnerBudgetT14_le_pmin family ε)

theorem theorem14_innerDeltaBudget_le_deltaMin :
    theorem14RealRpowBudgetMin ε (theorem14InnerConstT14 family)
        (theorem14InnerDeltaExponentT14 family) ≤
      theorem14DeltaMinT14 family ε :=
  le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)

theorem theorem14_deltaMinT14_innerDelta (hε0 : 0 < ε) (hε1 : ε < 1) :
    theorem14CvalT14 family *
        Real.rpow (1 / (theorem14DeltaMinT14 family ε : ℝ))
          (1 - family.toRightDegreeReductionProfile.alpha) < 1 / 4 :=
  theorem14_innerDelta_delta_branch family ε hε0 hε1 (theorem14CvalT14_ge_one family)
    (theorem14_innerDeltaBudget_le_deltaMin family ε)

theorem theorem14_deltaMinT14_pos (hε0 : 0 < ε) : 1 ≤ theorem14DeltaMinT14 family ε := by
  have hbge :
      1 ≤ theorem14RealRpowBudgetMin ε (theorem14InnerConstT14 family)
        (theorem14InnerDeltaExponentT14 family) := by
    unfold theorem14RealRpowBudgetMin
    rw [Nat.one_le_ceil_iff]
    apply Real.rpow_pos_of_pos
    exact div_pos (theorem14InnerConstT14_pos family) hε0
  exact le_trans hbge (theorem14_innerDeltaBudget_le_deltaMin family ε)

/-! ### The bound on `log δ_min`

`log δ_min ≤ theorem14DeltaMinLogConstant · log(1/ε)`: `δ_min` is a six-fold `max` of budgets
`⌈(C/ε')^{1/e}⌉` with `ε'` one of `ε`, `ε/T`, `ε/S`, `ε/(T·S)` (the §9.3 outer target and
absorption rescalings), so each term's `logNatSize` is at most
`theorem14LogBudgetConstant C e · log(1/ε)` by `theorem14_realRpowBudget_log_le_of_pos`, and
`logNatSize_max_le_add` combines the `max`es. -/
/-- For `0 < ε < 1`, `logNatSize δ_min ≤ theorem14DeltaMinLogConstant · errorLogScale ε`, where
`δ_min = theorem14DeltaMinT14 ε` is the `Δ` budget. -/
theorem theorem14_deltaMinT14_logNatSize_le (hε0 : 0 < ε) (hε1 : ε < 1) :
    PCP.logNatSize (theorem14DeltaMinT14 family ε) ≤
      theorem14DeltaMinLogConstant family.toRightDegreeReductionProfile * errorLogScale ε := by
  let c1 : ℝ := theorem14LogBudgetConstant theorem14CodeAbsorptionConstant 1
  let c2 : ℝ :=
    theorem14LogBudgetConstant (max (theorem14InnerConstT14 family) 1) (theorem14InnerDeltaExponentT14 family)⁻¹
  let c3 : ℝ :=
    theorem14LogBudgetConstant (max (theorem14OuterRMRRRpowConstT14 family) 1)
      (theorem14OuterRMRRDeltaExponentT14 family)⁻¹
  let c4 : ℝ :=
    theorem14LogBudgetConstant (max ((theorem14OuterRMRRRpowConstT14 family) * theorem14OuterTargetScale) 1)
      (theorem14OuterRMRRDeltaExponentT14 family)⁻¹
  let c5 : ℝ :=
    theorem14LogBudgetConstant
      (max ((theorem14OuterAbsorptionRMRRConstT14 family) * theorem14OuterAbsorptionScale) 1)
      (theorem14OuterAbsorptionDeltaExponentT14 family)⁻¹
  let c6 : ℝ :=
    theorem14LogBudgetConstant
      (max
        ((theorem14OuterAbsorptionRMRRConstT14 family) * theorem14OuterTargetScale *
          theorem14OuterAbsorptionScale) 1)
      (theorem14OuterAbsorptionDeltaExponentT14 family)⁻¹
  have hscale_pos : 0 < errorLogScale ε := errorLogScale_pos hε0
  have hOneMinusAlpha :
      0 < 1 - family.toRightDegreeReductionProfile.alpha :=
    sub_pos.mpr family.toRightDegreeReductionProfile.alpha_lt_one
  have hInnerDeltaExponentPos := theorem14InnerDeltaExponentT14_pos family
  have hOuterRMRRConstPos := theorem14OuterRMRRConstT14_pos family
  have hOuterRMRRRpowConstPos := theorem14OuterRMRRRpowConstT14_pos family
  have hOuterRMRRDeltaExponentPos := theorem14OuterRMRRDeltaExponentT14_pos family
  have hOuterAbsorptionScalePos := theorem14OuterAbsorptionScale_pos
  have hOuterTargetScalePos := theorem14OuterTargetScale_pos
  have hOuterAbsorptionRMRRConstPos := theorem14OuterAbsorptionRMRRConstT14_pos family
  have hOuterAbsorptionDeltaExponentPos := theorem14OuterAbsorptionDeltaExponentT14_pos family
  have hB1log :
      PCP.logNatSize (theorem14ReciprocalCodeBudgetMin ε) ≤
        c1 * errorLogScale ε := by
    dsimp [c1]
    exact theorem14_reciprocalCodeBudget_log_le hε0 hε1
  have hB2log :
      PCP.logNatSize
          (theorem14RealRpowBudgetMin ε (theorem14InnerConstT14 family) (theorem14InnerDeltaExponentT14 family)) ≤
        c2 * errorLogScale ε := by
    dsimp [c2]
    exact theorem14_realRpowBudget_log_le_of_pos hε0 hε1
      (theorem14InnerAbsorptionConstant_pos family.toRightDegreeReductionProfile)
      hInnerDeltaExponentPos
  have hB3log :
      PCP.logNatSize
          (theorem14RealRpowBudgetMin ε (theorem14OuterRMRRRpowConstT14 family)
            (theorem14OuterRMRRDeltaExponentT14 family)) ≤
        c3 * errorLogScale ε := by
    dsimp [c3]
    exact theorem14_realRpowBudget_log_le_of_pos hε0 hε1
      hOuterRMRRRpowConstPos hOuterRMRRDeltaExponentPos
  have hB4log :
      PCP.logNatSize
          (theorem14RealRpowBudgetMin (theorem14OuterScaledErrorT14 ε) (theorem14OuterRMRRRpowConstT14 family)
            (theorem14OuterRMRRDeltaExponentT14 family)) ≤
        c4 * errorLogScale ε := by
    dsimp [theorem14OuterScaledErrorT14]
    unfold theorem14RealRpowBudgetMin
    have hrewrite :
        (theorem14OuterRMRRRpowConstT14 family) / (ε / theorem14OuterTargetScale) =
          ((theorem14OuterRMRRRpowConstT14 family) * theorem14OuterTargetScale) / ε := by
      field_simp [ne_of_gt hε0, ne_of_gt hOuterTargetScalePos]
    rw [hrewrite]
    dsimp [c4]
    simpa [theorem14RealRpowBudgetMin] using
      theorem14_realRpowBudget_log_le_of_pos (ε := ε)
        (C := (theorem14OuterRMRRRpowConstT14 family) * theorem14OuterTargetScale)
        (e := (theorem14OuterRMRRDeltaExponentT14 family))
        hε0 hε1
        (mul_pos hOuterRMRRRpowConstPos hOuterTargetScalePos)
        hOuterRMRRDeltaExponentPos
  have hB5log :
      PCP.logNatSize
          (theorem14RealRpowBudgetMin (theorem14OuterAbsorptionErrorT14 ε)
            (theorem14OuterAbsorptionRMRRConstT14 family) (theorem14OuterAbsorptionDeltaExponentT14 family)) ≤
        c5 * errorLogScale ε := by
    dsimp [theorem14OuterAbsorptionErrorT14]
    unfold theorem14RealRpowBudgetMin
    have hrewrite :
        (theorem14OuterAbsorptionRMRRConstT14 family) / (ε / theorem14OuterAbsorptionScale) =
          ((theorem14OuterAbsorptionRMRRConstT14 family) * theorem14OuterAbsorptionScale) / ε := by
      field_simp [ne_of_gt hε0, ne_of_gt hOuterAbsorptionScalePos]
    rw [hrewrite]
    dsimp [c5]
    simpa [theorem14RealRpowBudgetMin] using
      theorem14_realRpowBudget_log_le_of_pos (ε := ε)
        (C := (theorem14OuterAbsorptionRMRRConstT14 family) * theorem14OuterAbsorptionScale)
        (e := (theorem14OuterAbsorptionDeltaExponentT14 family))
        hε0 hε1
        (mul_pos hOuterAbsorptionRMRRConstPos hOuterAbsorptionScalePos)
        hOuterAbsorptionDeltaExponentPos
  have hB6log :
      PCP.logNatSize
          (theorem14RealRpowBudgetMin (theorem14OuterScaledAbsorptionErrorT14 ε)
            (theorem14OuterAbsorptionRMRRConstT14 family) (theorem14OuterAbsorptionDeltaExponentT14 family)) ≤
        c6 * errorLogScale ε := by
    dsimp [theorem14OuterScaledAbsorptionErrorT14, theorem14OuterScaledErrorT14]
    unfold theorem14RealRpowBudgetMin
    have hrewrite :
        (theorem14OuterAbsorptionRMRRConstT14 family) / ((ε / theorem14OuterTargetScale) /
            theorem14OuterAbsorptionScale) =
          ((theorem14OuterAbsorptionRMRRConstT14 family) * theorem14OuterTargetScale *
            theorem14OuterAbsorptionScale) / ε := by
      field_simp [ne_of_gt hε0, ne_of_gt hOuterTargetScalePos,
        ne_of_gt hOuterAbsorptionScalePos]
    rw [hrewrite]
    dsimp [c6]
    simpa [theorem14RealRpowBudgetMin, mul_assoc] using
      theorem14_realRpowBudget_log_le_of_pos (ε := ε)
        (C := (theorem14OuterAbsorptionRMRRConstT14 family) * theorem14OuterTargetScale *
          theorem14OuterAbsorptionScale)
        (e := (theorem14OuterAbsorptionDeltaExponentT14 family))
        hε0 hε1
        (mul_pos (mul_pos hOuterAbsorptionRMRRConstPos hOuterTargetScalePos)
          hOuterAbsorptionScalePos)
        hOuterAbsorptionDeltaExponentPos
  have hDeltaCoreLog :
      PCP.logNatSize (theorem14DeltaMinCoreT14 family ε) ≤
        (c1 + c2 + c3 + c4) * errorLogScale ε := by
    dsimp [theorem14DeltaMinCoreT14, theorem14OuterRawDeltaBudgetT14]
    calc
      PCP.logNatSize
          (max
            (max (theorem14ReciprocalCodeBudgetMin ε)
              (theorem14RealRpowBudgetMin ε (theorem14InnerConstT14 family) (theorem14InnerDeltaExponentT14 family)))
            (max
              (theorem14RealRpowBudgetMin ε (theorem14OuterRMRRRpowConstT14 family)
                (theorem14OuterRMRRDeltaExponentT14 family))
              (theorem14RealRpowBudgetMin (theorem14OuterScaledErrorT14 ε)
                (theorem14OuterRMRRRpowConstT14 family) (theorem14OuterRMRRDeltaExponentT14 family))))
          ≤
            PCP.logNatSize
              (max (theorem14ReciprocalCodeBudgetMin ε)
                (theorem14RealRpowBudgetMin ε (theorem14InnerConstT14 family) (theorem14InnerDeltaExponentT14 family))) +
            PCP.logNatSize
              (max
                (theorem14RealRpowBudgetMin ε (theorem14OuterRMRRRpowConstT14 family)
                  (theorem14OuterRMRRDeltaExponentT14 family))
                (theorem14RealRpowBudgetMin (theorem14OuterScaledErrorT14 ε)
                  (theorem14OuterRMRRRpowConstT14 family) (theorem14OuterRMRRDeltaExponentT14 family))) :=
          logNatSize_max_le_add _ _
      _ ≤
            (PCP.logNatSize (theorem14ReciprocalCodeBudgetMin ε) +
              PCP.logNatSize
                (theorem14RealRpowBudgetMin ε (theorem14InnerConstT14 family) (theorem14InnerDeltaExponentT14 family))) +
            (PCP.logNatSize
                (theorem14RealRpowBudgetMin ε (theorem14OuterRMRRRpowConstT14 family)
                  (theorem14OuterRMRRDeltaExponentT14 family)) +
              PCP.logNatSize
                (theorem14RealRpowBudgetMin (theorem14OuterScaledErrorT14 ε)
                  (theorem14OuterRMRRRpowConstT14 family) (theorem14OuterRMRRDeltaExponentT14 family))) := by
          exact add_le_add (logNatSize_max_le_add _ _) (logNatSize_max_le_add _ _)
      _ ≤ (c1 + c2 + c3 + c4) * errorLogScale ε := by
          have h12 :
              PCP.logNatSize (theorem14ReciprocalCodeBudgetMin ε) +
                PCP.logNatSize
                  (theorem14RealRpowBudgetMin ε (theorem14InnerConstT14 family) (theorem14InnerDeltaExponentT14 family)) ≤
                c1 * errorLogScale ε + c2 * errorLogScale ε :=
            add_le_add hB1log hB2log
          have h34 :
              PCP.logNatSize
                  (theorem14RealRpowBudgetMin ε (theorem14OuterRMRRRpowConstT14 family)
                    (theorem14OuterRMRRDeltaExponentT14 family)) +
                PCP.logNatSize
                  (theorem14RealRpowBudgetMin (theorem14OuterScaledErrorT14 ε)
                    (theorem14OuterRMRRRpowConstT14 family) (theorem14OuterRMRRDeltaExponentT14 family)) ≤
                c3 * errorLogScale ε + c4 * errorLogScale ε :=
            add_le_add hB3log hB4log
          calc
            (PCP.logNatSize (theorem14ReciprocalCodeBudgetMin ε) +
                PCP.logNatSize
                  (theorem14RealRpowBudgetMin ε (theorem14InnerConstT14 family) (theorem14InnerDeltaExponentT14 family))) +
              (PCP.logNatSize
                  (theorem14RealRpowBudgetMin ε (theorem14OuterRMRRRpowConstT14 family)
                    (theorem14OuterRMRRDeltaExponentT14 family)) +
                PCP.logNatSize
                  (theorem14RealRpowBudgetMin (theorem14OuterScaledErrorT14 ε)
                    (theorem14OuterRMRRRpowConstT14 family) (theorem14OuterRMRRDeltaExponentT14 family)))
                ≤ (c1 * errorLogScale ε + c2 * errorLogScale ε) +
                    (c3 * errorLogScale ε + c4 * errorLogScale ε) :=
                  add_le_add h12 h34
            _ = (c1 + c2 + c3 + c4) * errorLogScale ε := by ring
  have hDeltaAbsLog :
      PCP.logNatSize (theorem14OuterAbsorptionDeltaBudgetT14 family ε) ≤
        (c5 + c6) * errorLogScale ε := by
    dsimp [theorem14OuterAbsorptionDeltaBudgetT14]
    calc
      PCP.logNatSize
          (max
            (theorem14RealRpowBudgetMin (theorem14OuterAbsorptionErrorT14 ε)
              (theorem14OuterAbsorptionRMRRConstT14 family) (theorem14OuterAbsorptionDeltaExponentT14 family))
            (theorem14RealRpowBudgetMin (theorem14OuterScaledAbsorptionErrorT14 ε)
              (theorem14OuterAbsorptionRMRRConstT14 family) (theorem14OuterAbsorptionDeltaExponentT14 family)))
          ≤
            PCP.logNatSize
              (theorem14RealRpowBudgetMin (theorem14OuterAbsorptionErrorT14 ε)
                (theorem14OuterAbsorptionRMRRConstT14 family) (theorem14OuterAbsorptionDeltaExponentT14 family)) +
            PCP.logNatSize
              (theorem14RealRpowBudgetMin (theorem14OuterScaledAbsorptionErrorT14 ε)
                (theorem14OuterAbsorptionRMRRConstT14 family) (theorem14OuterAbsorptionDeltaExponentT14 family)) :=
          logNatSize_max_le_add _ _
      _ ≤ (c5 + c6) * errorLogScale ε := by
          calc
            PCP.logNatSize
                (theorem14RealRpowBudgetMin (theorem14OuterAbsorptionErrorT14 ε)
                  (theorem14OuterAbsorptionRMRRConstT14 family) (theorem14OuterAbsorptionDeltaExponentT14 family)) +
              PCP.logNatSize
                (theorem14RealRpowBudgetMin (theorem14OuterScaledAbsorptionErrorT14 ε)
                  (theorem14OuterAbsorptionRMRRConstT14 family) (theorem14OuterAbsorptionDeltaExponentT14 family))
                ≤ c5 * errorLogScale ε + c6 * errorLogScale ε :=
                  add_le_add hB5log hB6log
            _ = (c5 + c6) * errorLogScale ε := by ring
  have hsumCoeff :
      c1 + c2 + c3 + c4 + (c5 + c6) ≤
        theorem14DeltaMinLogConstant family.toRightDegreeReductionProfile := by
    unfold theorem14DeltaMinLogConstant
    change c1 + c2 + c3 + c4 + (c5 + c6) ≤
      1 + max 0 c1 + max 0 c2 + max 0 c3 + max 0 c4 + max 0 c5 + max 0 c6
    linarith [le_max_right (0 : ℝ) c1, le_max_right (0 : ℝ) c2,
      le_max_right (0 : ℝ) c3, le_max_right (0 : ℝ) c4,
      le_max_right (0 : ℝ) c5, le_max_right (0 : ℝ) c6]
  calc
    PCP.logNatSize (theorem14DeltaMinT14 family ε)
        ≤ PCP.logNatSize (theorem14DeltaMinCoreT14 family ε) +
            PCP.logNatSize (theorem14OuterAbsorptionDeltaBudgetT14 family ε) := by
          dsimp [theorem14DeltaMinT14]
          exact logNatSize_max_le_add _ _
    _ ≤ (c1 + c2 + c3 + c4 + (c5 + c6)) * errorLogScale ε := by
          calc
            PCP.logNatSize (theorem14DeltaMinCoreT14 family ε) +
                PCP.logNatSize (theorem14OuterAbsorptionDeltaBudgetT14 family ε)
                ≤ (c1 + c2 + c3 + c4) * errorLogScale ε +
                    (c5 + c6) * errorLogScale ε :=
                  add_le_add hDeltaCoreLog hDeltaAbsLog
            _ = (c1 + c2 + c3 + c4 + (c5 + c6)) * errorLogScale ε := by ring
    _ ≤ theorem14DeltaMinLogConstant family.toRightDegreeReductionProfile *
          errorLogScale ε :=
          mul_le_mul_of_nonneg_right hsumCoeff (le_of_lt hscale_pos)

/-! ### The bound on `log Δ`, given a bound on the error scale

`log Δ ≤ D · errorLogScale ε` holds for every `ε ∈ (0,1)`, with
`D = theorem14Section96DeltaChoiceLogConstant`; combined with an upper bound `B` on
`errorLogScale ε` it gives `log Δ ≤ D · B`. Keeping `B` abstract lets the Theorem 14 regime
(`B = C · log log n`, from the range's lower bound on `ε`) and the low-error regime of
Theorem 5 (`B = (log 2)^(-Bs) · (log n)^Bs`, from the scaled range's cap) share one proof. -/

/-- The selected `Δ = section96DeltaChoice (theorem14DeltaMinT14 ε)` satisfies
`log Δ ≤ theorem14Section96DeltaChoiceLogConstant · B` whenever `errorLogScale ε ≤ B`. -/
theorem theorem14_logSection96DeltaChoice_le_of_bridge (hε0 : 0 < ε) (hε1 : ε < 1) {B : ℝ}
    (hbridge : errorLogScale ε ≤ B) :
    Real.log ((section96DeltaChoice family.toRightDegreeReductionProfile
        (theorem14DeltaMinT14 family ε) : ℕ) : ℝ) ≤
      theorem14Section96DeltaChoiceLogConstant family.toRightDegreeReductionProfile
          (theorem14DeltaMinLogConstant family.toRightDegreeReductionProfile) * B := by
  have hΔpos : (0 : ℝ) <
      ((section96DeltaChoice family.toRightDegreeReductionProfile
        (theorem14DeltaMinT14 family ε) : ℕ) : ℝ) := by
    exact_mod_cast (section96DeltaChoice_bounds family.toRightDegreeReductionProfile
      (theorem14DeltaMinT14 family ε)).2.1
  have hDCLC_pos : 0 < theorem14Section96DeltaChoiceLogConstant
      family.toRightDegreeReductionProfile
      (theorem14DeltaMinLogConstant family.toRightDegreeReductionProfile) :=
    theorem14Section96DeltaChoiceLogConstant_pos _ _
  have hlogle :
      Real.log ((section96DeltaChoice family.toRightDegreeReductionProfile
          (theorem14DeltaMinT14 family ε) : ℕ) : ℝ) ≤
        PCP.logNatSize (section96DeltaChoice family.toRightDegreeReductionProfile
          (theorem14DeltaMinT14 family ε)) := by
    unfold PCP.logNatSize
    exact Real.log_le_log hΔpos (by exact_mod_cast Nat.le_max_left _ _)
  refine le_trans hlogle (le_trans (theorem14_section96DeltaChoice_log_le
    family.toRightDegreeReductionProfile hε0
    (theorem14_deltaMinT14_logNatSize_le family ε hε0 hε1)) ?_)
  exact mul_le_mul_of_nonneg_left hbridge (le_of_lt hDCLC_pos)


end
end PCP.MRTwoQuery

end
