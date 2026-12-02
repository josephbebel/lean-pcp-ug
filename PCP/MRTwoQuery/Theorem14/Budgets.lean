import PCP.MRTwoQuery.Theorem14.AlignedSelector

/-!
# Field-size budgets for Theorem 14

Lower bounds on the field size used in the §18 error analysis of the Theorem 14 construction
(`theorem14InstanceData_of_chain` in `PCP.MRTwoQuery.Theorem14.Chain`) of Moshkovitz–Raz (MR),
*Two-query PCP with subconstant error*. Each budget is a natural number such that a field of at
least that size makes one error term of the analysis at most `ε`. They are `def`s parametrized by
the expander family, `ε` and `k`.

## Main results

* `theorem14FieldBudgetT14_le`: the combined budget is at most `max budgetCap (budgetScale · d')`.
* `theorem14_capCeil_log_le`: `log capCeil ≤ CapB · errorLogScale ε`.
* `theorem14_log_fieldBudgetScale_loglog_le`: `log budgetScale = O(log log n)` under logarithmic
  bounds on `ε`, `k`, `Δ` and the grid dimension.
-/

noncomputable section
open scoped BigOperators

namespace PCP.MRTwoQuery
section

variable (family : BipartiteExpanderFamily) (ε : ℝ) (k : ℕ)

/-! ### §18 field-budget constants (family/ε-derived) -/

/-- `theorem14InnerAbsorptionConstant` of the family's right-degree-reduction profile: the constant
of the inner §18 error term. -/
def theorem14InnerConstT14 : ℝ :=
  theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile
/-- The exponent `(1/12)·(1/787)` of `1/p`, for `p` the field characteristic, in the inner §18
error term (see `theorem14PInnerBudgetT14`). -/
def theorem14InnerLExponentT14 : ℝ := ((1 : ℝ) / 12) * ((1 : ℝ) / 787)
/-- `theorem14InnerDeltaExponent` of the family's profile: the exponent of `Δ` in the inner §18
error term. -/
def theorem14InnerDeltaExponentT14 : ℝ :=
  theorem14InnerDeltaExponent family.toRightDegreeReductionProfile
/-- The exponent `1/(32·787)` of the outer distance error term. -/
def theorem14OuterDistanceExponentT14 : ℝ := (1 : ℝ) / (32 * 787)
/-- `theorem14OuterRMRRConst` of the family's profile: the constant of the outer Reed–Muller
right-reader (RMRR) error term. -/
def theorem14OuterRMRRConstT14 : ℝ :=
  theorem14OuterRMRRConst family.toRightDegreeReductionProfile
/-- `theorem14OuterRMRRConst ^ (1/787)` for the family's profile. -/
def theorem14OuterRMRRRpowConstT14 : ℝ :=
  theorem14OuterRMRRRpowConst family.toRightDegreeReductionProfile
/-- The exponent `(1/16)·(1/787)` of the field size in the outer RMRR error term. -/
def theorem14OuterRMRRFieldExponentT14 : ℝ := ((1 : ℝ) / 16) * ((1 : ℝ) / 787)
/-- `theorem14OuterRMRRDeltaExponent` of the family's profile: the exponent of `Δ` in the outer RMRR
error term. -/
def theorem14OuterRMRRDeltaExponentT14 : ℝ :=
  theorem14OuterRMRRDeltaExponent family.toRightDegreeReductionProfile
/-- The exponent `(1/64)·(1/787)` of the outer RMRR subfield-dimension error term. -/
def theorem14OuterRMRRDimensionSubfieldExponentT14 : ℝ := ((1 : ℝ) / 64) * ((1 : ℝ) / 787)
/-- The exponent `(1/32)·(1/787)` of the outer RMRR decoding-dimension error term. -/
def theorem14OuterRMRRDimensionDecodingExponentT14 : ℝ := ((1 : ℝ) / 32) * ((1 : ℝ) / 787)
/-- The constant `(2·theorem14OuterRMRRConst)^(1/787)` of the outer RMRR dimension error terms. -/
def theorem14OuterRMRRDimensionConstT14 : ℝ :=
  Real.rpow (2 * theorem14OuterRMRRConst family.toRightDegreeReductionProfile) ((1 : ℝ) / 787)
/-- The §16 outer-absorption exponent `theorem14OuterAbsorptionExponent = 1/25971`. -/
def theorem14OuterAbsorptionExponentT14 : ℝ := theorem14OuterAbsorptionExponent
/-- The §16 outer-absorption scale `theorem14OuterAbsorptionScale = 8^(1/25971)`. -/
def theorem14OuterAbsorptionScaleT14 : ℝ := theorem14OuterAbsorptionScale
/-- The error `ε / theorem14OuterAbsorptionScale` allotted to the §16 outer-absorption terms. -/
def theorem14OuterAbsorptionErrorT14 : ℝ := ε / theorem14OuterAbsorptionScale
/-- The §18 target scale `theorem14OuterTargetScale`. -/
def theorem14OuterTargetScaleT14 : ℝ := theorem14OuterTargetScale
/-- The error `ε / theorem14OuterTargetScale` allotted to the §18 target-threshold terms. -/
def theorem14OuterScaledErrorT14 : ℝ := ε / theorem14OuterTargetScale
/-- The error `ε / theorem14OuterTargetScale / theorem14OuterAbsorptionScale`, for terms that
are rescaled by both. -/
def theorem14OuterScaledAbsorptionErrorT14 : ℝ :=
  theorem14OuterScaledErrorT14 ε / theorem14OuterAbsorptionScale
/-- `theorem14OuterAbsorptionRMRRConst` of the family's profile: the outer RMRR constant raised to
the §16 absorption exponent. -/
def theorem14OuterAbsorptionRMRRConstT14 : ℝ :=
  theorem14OuterAbsorptionRMRRConst family.toRightDegreeReductionProfile
/-- `theorem14OuterAbsorptionDimensionConst` of the family's profile. -/
def theorem14OuterAbsorptionDimensionConstT14 : ℝ :=
  theorem14OuterAbsorptionDimensionConst family.toRightDegreeReductionProfile
/-- The exponent `(1/16)·theorem14OuterAbsorptionExponent` of the field size in the outer-absorption
RMRR error term. -/
def theorem14OuterAbsorptionFieldExponentT14 : ℝ :=
  ((1 : ℝ) / 16) * theorem14OuterAbsorptionExponent
/-- The exponent `(1/32)·theorem14OuterAbsorptionExponent` of the outer-absorption
decoding-dimension error term. -/
def theorem14OuterAbsorptionDecodingExponentT14 : ℝ :=
  ((1 : ℝ) / 32) * theorem14OuterAbsorptionExponent

/-! ### Positivity of the budget constants -/

theorem theorem14InnerConstT14_pos : 0 < theorem14InnerConstT14 family :=
  theorem14InnerAbsorptionConstant_pos _

theorem theorem14OuterRMRRConstT14_pos : 0 < theorem14OuterRMRRConstT14 family := by
  unfold theorem14OuterRMRRConstT14
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (le_max_left _ _)

theorem theorem14OuterRMRRRpowConstT14_pos : 0 < theorem14OuterRMRRRpowConstT14 family := by
  unfold theorem14OuterRMRRRpowConstT14
  exact Real.rpow_pos_of_pos (theorem14OuterRMRRConstT14_pos family) _

theorem theorem14OuterRMRRDimensionConstT14_pos : 0 < theorem14OuterRMRRDimensionConstT14 family := by
  unfold theorem14OuterRMRRDimensionConstT14
  exact Real.rpow_pos_of_pos (mul_pos (by norm_num) (theorem14OuterRMRRConstT14_pos family)) _

theorem theorem14OuterAbsorptionRMRRConstT14_pos :
    0 < theorem14OuterAbsorptionRMRRConstT14 family := by
  unfold theorem14OuterAbsorptionRMRRConstT14
  exact Real.rpow_pos_of_pos (theorem14OuterRMRRConstT14_pos family) _

theorem theorem14OuterAbsorptionDimensionConstT14_pos :
    0 < theorem14OuterAbsorptionDimensionConstT14 family := by
  unfold theorem14OuterAbsorptionDimensionConstT14
  exact Real.rpow_pos_of_pos (mul_pos (by norm_num) (theorem14OuterRMRRConstT14_pos family)) _

theorem theorem14OuterTargetScaleT14_ge_one : 1 ≤ theorem14OuterTargetScaleT14 := by
  unfold theorem14OuterTargetScaleT14 theorem14OuterTargetScale
  exact Real.one_le_rpow (by norm_num [theorem14OuterTargetScaleConstant]) (by norm_num)

theorem theorem14OuterAbsorptionScaleT14_ge_one : 1 ≤ theorem14OuterAbsorptionScaleT14 := by
  unfold theorem14OuterAbsorptionScaleT14 theorem14OuterAbsorptionScale
    theorem14OuterAbsorptionExponent
  exact Real.one_le_rpow (by norm_num) (by norm_num)

/-! ### §18 field-budget component functions -/

/-- Field budget for the outer distance error term `4·(d'/|F|)^{1/(32·787)}`, at both `ε` and
the rescaled error `ε / theorem14OuterTargetScale`. -/
def theorem14OuterDistanceBudgetT14 (d' : ℕ) : ℕ :=
  max
    (theorem14ScaledFieldRealRpowBudgetMin ε 4 (theorem14OuterDistanceExponentT14) d')
    (theorem14ScaledFieldRealRpowBudgetMin (theorem14OuterScaledErrorT14 ε) 4
      (theorem14OuterDistanceExponentT14) d')

/-- Field budget for the outer RMRR field term, with numerator `d'·(k + T Δ)`, at both `ε` and the
rescaled error. -/
def theorem14OuterRMRRFieldBudgetT14 (d' Delta : ℕ) : ℕ :=
  max
    (theorem14ScaledFieldRealRpowBudgetMin ε (theorem14OuterRMRRRpowConstT14 family)
      (theorem14OuterRMRRFieldExponentT14)
      (d' * (k + family.toRightDegreeReductionProfile.T Delta)))
    (theorem14ScaledFieldRealRpowBudgetMin (theorem14OuterScaledErrorT14 ε)
      (theorem14OuterRMRRRpowConstT14 family) (theorem14OuterRMRRFieldExponentT14)
      (d' * (k + family.toRightDegreeReductionProfile.T Delta)))

/-- Field budget for the outer RMRR subfield-dimension term, with numerator `d'^10`, at both `ε`
and the rescaled error. -/
def theorem14OuterRMRRDimensionSubfieldBudgetT14 (d' : ℕ) : ℕ :=
  max
    (theorem14ScaledFieldRealRpowBudgetMin ε (theorem14OuterRMRRDimensionConstT14 family)
      (theorem14OuterRMRRDimensionSubfieldExponentT14) (d' ^ (10 : ℕ)))
    (theorem14ScaledFieldRealRpowBudgetMin (theorem14OuterScaledErrorT14 ε)
      (theorem14OuterRMRRDimensionConstT14 family)
      (theorem14OuterRMRRDimensionSubfieldExponentT14) (d' ^ (10 : ℕ)))

/-- Field budget for the outer RMRR decoding-dimension term, with numerator `d'^6`, at both `ε`
and the rescaled error. -/
def theorem14OuterRMRRDimensionDecodingBudgetT14 (d' : ℕ) : ℕ :=
  max
    (theorem14ScaledFieldRealRpowBudgetMin ε (theorem14OuterRMRRDimensionConstT14 family)
      (theorem14OuterRMRRDimensionDecodingExponentT14) (d' ^ (6 : ℕ)))
    (theorem14ScaledFieldRealRpowBudgetMin (theorem14OuterScaledErrorT14 ε)
      (theorem14OuterRMRRDimensionConstT14 family)
      (theorem14OuterRMRRDimensionDecodingExponentT14) (d' ^ (6 : ℕ)))

/-- The §18 field budget without the §16 outer-absorption terms: the maximum of `16·d' + 1`, the
raw and code-small field budgets, the inner budget, and the four outer budgets above (the
dimension budgets evaluated at `innerDec`). -/
def theorem14FieldBudgetCoreT14 (d' Delta innerDec : ℕ) : ℕ :=
  max (16 * d' + 1)
    (max (theorem14FieldBudgetMin ε d')
      (max (theorem14FieldCodeBudgetMin ε (d' * k * Delta))
        (max
          (theorem14ScaledFieldRealRpowBudgetMin ε (theorem14InnerConstT14 family) 1 (d' * k * Delta))
          (max
            (theorem14OuterDistanceBudgetT14 ε d')
            (max
              (theorem14OuterRMRRFieldBudgetT14 family ε k d' Delta)
              (max
                (theorem14OuterRMRRDimensionSubfieldBudgetT14 family ε innerDec)
                (theorem14OuterRMRRDimensionDecodingBudgetT14 family ε innerDec)))))))

/-- Field budget for the §16 outer-absorption RMRR term, with numerator `d'·k`, at both rescaled
errors. -/
def theorem14OuterAbsorptionFieldBudgetT14 (d' : ℕ) : ℕ :=
  max
    (theorem14ScaledFieldRealRpowBudgetMin (theorem14OuterAbsorptionErrorT14 ε)
      (theorem14OuterAbsorptionRMRRConstT14 family) (theorem14OuterAbsorptionFieldExponentT14)
      (d' * k))
    (theorem14ScaledFieldRealRpowBudgetMin (theorem14OuterScaledAbsorptionErrorT14 ε)
      (theorem14OuterAbsorptionRMRRConstT14 family) (theorem14OuterAbsorptionFieldExponentT14)
      (d' * k))

/-- Field budget for the §16 outer-absorption decoding-dimension term, with numerator
`gridDim^5·d'`, at both rescaled errors. -/
def theorem14OuterAbsorptionDimensionDecodingBudgetT14 (d' gridDim : ℕ) : ℕ :=
  max
    (theorem14ScaledFieldRealRpowBudgetMin (theorem14OuterAbsorptionErrorT14 ε)
      (theorem14OuterAbsorptionDimensionConstT14 family)
      (theorem14OuterAbsorptionDecodingExponentT14) (gridDim ^ (5 : ℕ) * d'))
    (theorem14ScaledFieldRealRpowBudgetMin (theorem14OuterScaledAbsorptionErrorT14 ε)
      (theorem14OuterAbsorptionDimensionConstT14 family)
      (theorem14OuterAbsorptionDecodingExponentT14) (gridDim ^ (5 : ℕ) * d'))

/-- The full §18 field budget: `theorem14FieldBudgetCoreT14` together with the two §16
outer-absorption budgets. -/
def theorem14FieldBudgetT14 (d' Delta innerDec gridDim : ℕ) : ℕ :=
  max (theorem14FieldBudgetCoreT14 family ε k d' Delta innerDec)
    (max
      (theorem14OuterAbsorptionFieldBudgetT14 family ε k d')
      (theorem14OuterAbsorptionDimensionDecodingBudgetT14 family ε d' gridDim))

/-! ### Field-budget fold (`fieldBudgetT14 ≤ max budgetCap (budgetScale·d')`)

`theorem14FieldBudgetT14` is a nested maximum of sixteen terms. Twelve of them are linear in `d'`:
each is at most `⌈(C/ε)^{1/e}⌉ · m · d'` for a monomial `m` in `k`, `Δ`, `gridDim`, and
`theorem14FieldBudgetScale` is the maximum of these coefficients. The other four depend on
`innerDec` through `innerDec^10` or `innerDec^6`, and `theorem14FieldBudgetCap` bounds them at a
cap `innerDec ≤ innerDecCap`. `theorem14FieldBudgetT14_le` combines the sixteen bounds with
`fieldBudgetT14_fold_template`.
-/

/-- The coefficient `budgetScale`: each of the twelve terms of `theorem14FieldBudgetT14` that
are linear in `d'` is at most `budgetScale · d'` (for `d' ≥ 1`). -/
def theorem14FieldBudgetScale (Delta gridDim : ℕ) : ℕ :=
  max 17
  (max (Nat.ceil (Real.rpow ((1 : ℝ) / ε) (787 : ℕ)))
  (max (Nat.ceil (Real.rpow ((1 : ℝ) / (ε / theorem14CodeAbsorptionConstant)) (787 : ℕ)) * (k * Delta))
  (max (Nat.ceil (Real.rpow (theorem14InnerConstT14 family / ε) (1 : ℝ)⁻¹) * (k * Delta))
  (max (Nat.ceil (Real.rpow (4 / ε) (theorem14OuterDistanceExponentT14)⁻¹))
  (max (Nat.ceil (Real.rpow (4 / theorem14OuterScaledErrorT14 ε) (theorem14OuterDistanceExponentT14)⁻¹))
  (max (Nat.ceil (Real.rpow (theorem14OuterRMRRRpowConstT14 family / ε)
          (theorem14OuterRMRRFieldExponentT14)⁻¹) * (k + family.toRightDegreeReductionProfile.T Delta))
  (max (Nat.ceil (Real.rpow (theorem14OuterRMRRRpowConstT14 family / theorem14OuterScaledErrorT14 ε)
          (theorem14OuterRMRRFieldExponentT14)⁻¹) * (k + family.toRightDegreeReductionProfile.T Delta))
  (max (Nat.ceil (Real.rpow (theorem14OuterAbsorptionRMRRConstT14 family / theorem14OuterAbsorptionErrorT14 ε)
          (theorem14OuterAbsorptionFieldExponentT14)⁻¹) * k)
  (max (Nat.ceil (Real.rpow (theorem14OuterAbsorptionRMRRConstT14 family / theorem14OuterScaledAbsorptionErrorT14 ε)
          (theorem14OuterAbsorptionFieldExponentT14)⁻¹) * k)
  (max (Nat.ceil (Real.rpow (theorem14OuterAbsorptionDimensionConstT14 family / theorem14OuterAbsorptionErrorT14 ε)
          (theorem14OuterAbsorptionDecodingExponentT14)⁻¹) * gridDim ^ (5 : ℕ))
       (Nat.ceil (Real.rpow (theorem14OuterAbsorptionDimensionConstT14 family / theorem14OuterScaledAbsorptionErrorT14 ε)
          (theorem14OuterAbsorptionDecodingExponentT14)⁻¹) * gridDim ^ (5 : ℕ))))))))))))

/-- The bound `budgetCap` on the four terms of `theorem14FieldBudgetT14` that depend on `innerDec`
(through `innerDec^10` and `innerDec^6`), evaluated at a cap `innerDecCap ≥ innerDec`. -/
def theorem14FieldBudgetCap (innerDecCap : ℕ) : ℕ :=
  max (Nat.ceil (Real.rpow (theorem14OuterRMRRDimensionConstT14 family / ε)
        (theorem14OuterRMRRDimensionSubfieldExponentT14)⁻¹) * innerDecCap ^ (10 : ℕ))
  (max (Nat.ceil (Real.rpow (theorem14OuterRMRRDimensionConstT14 family / theorem14OuterScaledErrorT14 ε)
        (theorem14OuterRMRRDimensionSubfieldExponentT14)⁻¹) * innerDecCap ^ (10 : ℕ))
  (max (Nat.ceil (Real.rpow (theorem14OuterRMRRDimensionConstT14 family / ε)
        (theorem14OuterRMRRDimensionDecodingExponentT14)⁻¹) * innerDecCap ^ (6 : ℕ))
       (Nat.ceil (Real.rpow (theorem14OuterRMRRDimensionConstT14 family / theorem14OuterScaledErrorT14 ε)
        (theorem14OuterRMRRDimensionDecodingExponentT14)⁻¹) * innerDecCap ^ (6 : ℕ))))

/-- The combined field budget satisfies `fieldBudgetT14 ≤ max budgetCap (budgetScale·d')`, with
`budgetScale = theorem14FieldBudgetScale` and `budgetCap = theorem14FieldBudgetCap` at any cap
`innerDec ≤ innerDecCap`, for `d' ≥ 1`. The proof of Theorem 14 applies it with
`innerDecCap = |𝕂|³·Q`, where `budgetCap` is polylogarithmic, together with the bounds
`budgetCap ≤ C·(D0+1)` and `budgetScale ≤ C`. -/
theorem theorem14FieldBudgetT14_le (d' Delta innerDec gridDim innerDecCap : ℕ)
    (hd1 : 1 ≤ d') (hinner : innerDec ≤ innerDecCap) :
    theorem14FieldBudgetT14 family ε k d' Delta innerDec gridDim ≤
      max (theorem14FieldBudgetCap family ε innerDecCap)
          (theorem14FieldBudgetScale family ε k Delta gridDim * d') := by
  unfold theorem14FieldBudgetT14 theorem14FieldBudgetCoreT14
  refine fieldBudgetT14_fold_template ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · calc 16 * d' + 1 ≤ 17 * d' := sixteen_mul_succ_le d' hd1
      _ ≤ _ * d' := by gcongr; unfold theorem14FieldBudgetScale; exact le_max_left _ _
  · refine le_trans (theorem14FieldBudgetMin_le_linear ε d') ?_
    gcongr; unfold theorem14FieldBudgetScale; exact le_max_of_le_right (le_max_left _ _)
  · rw [show d' * k * Delta = k * Delta * d' from by ring]
    refine le_trans (theorem14FieldCodeBudgetMin_monomial_le ε (k * Delta) d') ?_
    gcongr; unfold theorem14FieldBudgetScale
    exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  · rw [show d' * k * Delta = k * Delta * d' from by ring]
    refine le_trans (theorem14ScaledFieldRealRpowBudgetMin_monomial_le ε _ 1 (k * Delta) d') ?_
    gcongr; unfold theorem14FieldBudgetScale
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  · unfold theorem14OuterDistanceBudgetT14
    refine max_le ?_ ?_
    · refine le_trans (theorem14ScaledFieldRealRpowBudgetMin_le_linear ε 4 _ d') ?_
      gcongr; unfold theorem14FieldBudgetScale
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_left _ _))))
    · refine le_trans (theorem14ScaledFieldRealRpowBudgetMin_le_linear _ 4 _ d') ?_
      gcongr; unfold theorem14FieldBudgetScale
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_left _ _)))))
  · unfold theorem14OuterRMRRFieldBudgetT14
    rw [show d' * (k + family.toRightDegreeReductionProfile.T Delta)
      = (k + family.toRightDegreeReductionProfile.T Delta) * d' from by ring]
    refine two_scaled_monomial_le ε _ _ _ (k + family.toRightDegreeReductionProfile.T Delta) d' _
      ?_ ?_
    · unfold theorem14FieldBudgetScale
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))))
    · unfold theorem14FieldBudgetScale
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))))
  · unfold theorem14OuterRMRRDimensionSubfieldBudgetT14
    refine two_scaled_pow_le_cap ε _ _ _ 10 hinner _ ?_ ?_
    · unfold theorem14FieldBudgetCap; exact le_max_left _ _
    · unfold theorem14FieldBudgetCap; exact le_max_of_le_right (le_max_left _ _)
  · unfold theorem14OuterRMRRDimensionDecodingBudgetT14
    refine two_scaled_pow_le_cap ε _ _ _ 6 hinner _ ?_ ?_
    · unfold theorem14FieldBudgetCap
      exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
    · unfold theorem14FieldBudgetCap
      exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  · unfold theorem14OuterAbsorptionFieldBudgetT14
    rw [show d' * k = k * d' from by ring]
    refine two_scaled_monomial_le _ _ _ _ k d' _ ?_ ?_
    · unfold theorem14FieldBudgetScale
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
          (le_max_left _ _))))))))
    · unfold theorem14FieldBudgetScale
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
          (le_max_of_le_right (le_max_left _ _)))))))))
  · unfold theorem14OuterAbsorptionDimensionDecodingBudgetT14
    refine two_scaled_monomial_le _ _ _ _ (gridDim ^ (5 : ℕ)) d' _ ?_ ?_
    · unfold theorem14FieldBudgetScale
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
          (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))))))))
    · unfold theorem14FieldBudgetScale
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
          (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))))))))

/-! ### The asymptotic bound `budgetCap ≤ C·(D0+1)`

Reduced in two steps: (1) `theorem14FieldBudgetCap_le_ceil_mul` collapses the four terms of
`budgetCap` to a single `capCeil · innerDecCap^{10}` (`innerDecCap^{6} ≤ innerDecCap^{10}` for
`innerDecCap ≥ 1`); then (2) the asymptotic comparison `capCeil · innerDecCap^{10} ≤ C·(D0+1)`:
both `capCeil` and `innerDecCap = |𝕂|³·Q` are polylogarithmic, `= 2^{O(loglog n)}`, while
`C·(D0+1) ≥ gridEncDeg ≈ 2^{(log n)^α}`. This loglog-versus-power comparison is proved from the
parameter range `n ≥ n₀` by `theorem14_aligned_capCeil_le`. -/

/-- The single ceiling coefficient `capCeil` bounding all four terms of `budgetCap`. -/
def theorem14FieldBudgetCapCeil : ℕ :=
  max (Nat.ceil (Real.rpow (theorem14OuterRMRRDimensionConstT14 family / ε)
        (theorem14OuterRMRRDimensionSubfieldExponentT14)⁻¹))
  (max (Nat.ceil (Real.rpow (theorem14OuterRMRRDimensionConstT14 family / theorem14OuterScaledErrorT14 ε)
        (theorem14OuterRMRRDimensionSubfieldExponentT14)⁻¹))
  (max (Nat.ceil (Real.rpow (theorem14OuterRMRRDimensionConstT14 family / ε)
        (theorem14OuterRMRRDimensionDecodingExponentT14)⁻¹))
       (Nat.ceil (Real.rpow (theorem14OuterRMRRDimensionConstT14 family / theorem14OuterScaledErrorT14 ε)
        (theorem14OuterRMRRDimensionDecodingExponentT14)⁻¹))))

/-- `budgetCap ≤ capCeil · innerDecCap^{10}` for `innerDecCap ≥ 1` (natural numbers, no
asymptotics). -/
theorem theorem14FieldBudgetCap_le_ceil_mul (innerDecCap : ℕ) (hB1 : 1 ≤ innerDecCap) :
    theorem14FieldBudgetCap family ε innerDecCap ≤
      theorem14FieldBudgetCapCeil family ε * innerDecCap ^ 10 := by
  have hpow : innerDecCap ^ 6 ≤ innerDecCap ^ 10 := Nat.pow_le_pow_right hB1 (by norm_num)
  unfold theorem14FieldBudgetCap theorem14FieldBudgetCapCeil
  refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
  · exact Nat.mul_le_mul (le_max_left _ _) (le_refl _)
  · exact Nat.mul_le_mul (le_max_of_le_right (le_max_left _ _)) (le_refl _)
  · exact Nat.mul_le_mul (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) hpow
  · exact Nat.mul_le_mul (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) hpow

/-- `budgetCap ≤ C·(D0+1)`, given `innerDecCap ≥ 1` and the asymptotic comparison
`hasympt : capCeil · innerDecCap^{10} ≤ C·(D0+1)`. `hasympt` is the loglog-versus-power fact
(both `capCeil` and `innerDecCap = |𝕂|³·Q` are `2^{O(loglog n)}`, `C·(D0+1) ≥
gridEncDeg ≈ 2^{(log n)^α}`), proved from the parameter range `n ≥ n₀` by
`theorem14_aligned_capCeil_le`. -/
theorem theorem14FieldBudgetCap_le_target (innerDecCap C D0 : ℕ) (hB1 : 1 ≤ innerDecCap)
    (hasympt : theorem14FieldBudgetCapCeil family ε * innerDecCap ^ 10 ≤ C * (D0 + 1)) :
    theorem14FieldBudgetCap family ε innerDecCap ≤ C * (D0 + 1) :=
  le_trans (theorem14FieldBudgetCap_le_ceil_mul family ε innerDecCap hB1) hasympt

/-! ### The log envelope of `capCeil`

`log capCeil ≤ CapB · errorLogScale ε` (each of the four terms is a `⌈(C'/ε')^{1/e}⌉` budget). -/

theorem one_le_theorem14FieldBudgetCapCeil (hε0 : 0 < ε) :
    1 ≤ theorem14FieldBudgetCapCeil family ε := by
  refine le_trans ?_ (le_max_left _ _)
  exact Nat.one_le_ceil_iff.mpr
    (Real.rpow_pos_of_pos (div_pos (theorem14OuterRMRRDimensionConstT14_pos family) hε0) _)

/-- The coefficient `CapB` in `log capCeil ≤ CapB · errorLogScale ε`: the maximum of the
`theorem14LogBudgetConstant`s of the four terms of `theorem14FieldBudgetCapCeil`. -/
noncomputable def theorem14CapCeilLogBudget : ℝ :=
  max (theorem14LogBudgetConstant (max (theorem14OuterRMRRDimensionConstT14 family) 1)
        (theorem14OuterRMRRDimensionSubfieldExponentT14)⁻¹)
  (max (theorem14LogBudgetConstant
        (max (theorem14OuterRMRRDimensionConstT14 family * theorem14OuterTargetScaleT14) 1)
        (theorem14OuterRMRRDimensionSubfieldExponentT14)⁻¹)
  (max (theorem14LogBudgetConstant (max (theorem14OuterRMRRDimensionConstT14 family) 1)
        (theorem14OuterRMRRDimensionDecodingExponentT14)⁻¹)
       (theorem14LogBudgetConstant
        (max (theorem14OuterRMRRDimensionConstT14 family * theorem14OuterTargetScaleT14) 1)
        (theorem14OuterRMRRDimensionDecodingExponentT14)⁻¹)))

theorem theorem14CapCeilLogBudget_nonneg : 0 ≤ theorem14CapCeilLogBudget family := by
  refine le_trans ?_ (le_max_left _ _)
  exact theorem14LogBudgetConstant_nonneg (le_max_right _ _)
    (inv_nonneg.mpr (by norm_num [theorem14OuterRMRRDimensionSubfieldExponentT14]))

/-- The log envelope of `capCeil`: `log capCeil ≤ CapB · errorLogScale ε`. -/
theorem theorem14_capCeil_log_le (hε0 : 0 < ε) (hε1 : ε < 1) :
    Real.log ((theorem14FieldBudgetCapCeil family ε : ℕ) : ℝ) ≤
      theorem14CapCeilLogBudget family * errorLogScale ε := by
  have hCd : 0 < theorem14OuterRMRRDimensionConstT14 family :=
    theorem14OuterRMRRDimensionConstT14_pos family
  have hStgt0 : 0 < theorem14OuterTargetScaleT14 :=
    lt_of_lt_of_le one_pos theorem14OuterTargetScaleT14_ge_one
  have hCdS : 0 < theorem14OuterRMRRDimensionConstT14 family * theorem14OuterTargetScaleT14 :=
    mul_pos hCd hStgt0
  have hsub : (0 : ℝ) < theorem14OuterRMRRDimensionSubfieldExponentT14 := by
    norm_num [theorem14OuterRMRRDimensionSubfieldExponentT14]
  have hdec : (0 : ℝ) < theorem14OuterRMRRDimensionDecodingExponentT14 := by
    norm_num [theorem14OuterRMRRDimensionDecodingExponentT14]
  have hELS : 0 ≤ errorLogScale ε := le_of_lt (errorLogScale_pos hε0)
  -- rewrite the two scaled-error leaves: Cd / (ε / Stgt) = Cd·Stgt / ε
  have hdivrw : theorem14OuterRMRRDimensionConstT14 family / theorem14OuterScaledErrorT14 ε =
      theorem14OuterRMRRDimensionConstT14 family * theorem14OuterTargetScaleT14 / ε := by
    unfold theorem14OuterScaledErrorT14 theorem14OuterTargetScaleT14
    rw [div_div_eq_mul_div]
  -- per-leaf `log ≤ budget·ELS` bound
  have hleaf : ∀ (C' e : ℝ), 0 < C' → 0 < e →
      Real.log ((Nat.ceil (Real.rpow (C' / ε) e⁻¹) : ℕ) : ℝ) ≤
        theorem14LogBudgetConstant (max C' 1) e⁻¹ * errorLogScale ε := by
    intro C' e hC' he
    have h1 : 1 ≤ Nat.ceil (Real.rpow (C' / ε) e⁻¹) :=
      Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos (div_pos hC' hε0) _)
    exact le_trans (logNatSize_nat_log_le h1)
      (theorem14_realRpowBudget_log_le_of_pos hε0 hε1 hC' he)
  unfold theorem14FieldBudgetCapCeil
  rw [hdivrw]
  refine section96_log_max_le ?_ (section96_log_max_le ?_ (section96_log_max_le ?_ ?_))
  · exact le_trans (hleaf _ _ hCd hsub) (mul_le_mul_of_nonneg_right
      (le_max_left _ _) hELS)
  · exact le_trans (hleaf _ _ hCdS hsub) (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left _ _) (le_max_right _ _)) hELS)
  · exact le_trans (hleaf _ _ hCd hdec) (mul_le_mul_of_nonneg_right
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hELS)
  · exact le_trans (hleaf _ _ hCdS hdec) (mul_le_mul_of_nonneg_right
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hELS)

/-! ### The log envelope of `theorem14FieldBudgetScale`

In the proof of Theorem 14 the field scale is
`C = max (section96FieldScale …) (theorem14FieldBudgetScale …)`, and the field-size comparisons
need `log C = O(loglog n)`. `section96_log_fieldScale_le` bounds the first term; this section
bounds the second: the logarithms of the twelve `⌈(C'/ε')^r⌉·monomial` terms of
`theorem14FieldBudgetScale` are at most the nested-max constant
`theorem14BudgetScaleEnvelopeConstant_abstract` at the Theorem 14 constants, times `loglog n`. -/

set_option maxHeartbeats 1000000 in
/-- `log budgetScale ≤ K · S`, with `K = theorem14BudgetScaleEnvelopeConstant_abstract` at the
Theorem 14 constants, for any `S ≥ 1` with `errorLogScale ε ≤ ELS0·S`, `log (k+1)`,
`log (k + T Δ + 1)`, `log gridDim ≤ Ca·S` and `log Δ ≤ Kd·S`. -/
theorem theorem14_log_fieldBudgetScale_scaled_le
    {Δ gridDim : ℕ} {ELS0 Ca Kd S : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hS1 : 1 ≤ S)
    (hk1 : 1 ≤ k) (hΔ1 : 1 ≤ Δ) (hgd1 : 1 ≤ gridDim)
    (hErr0 : errorLogScale ε ≤ ELS0 * S)
    (hA1 : Real.log ((k + 1 : ℕ) : ℝ) ≤ Ca * S)
    (hAj : Real.log ((k + family.toRightDegreeReductionProfile.T Δ + 1 : ℕ) : ℝ) ≤
      Ca * S)
    (hAgd : Real.log ((gridDim : ℕ) : ℝ) ≤ Ca * S)
    (hlogΔ : Real.log ((Δ : ℕ) : ℝ) ≤ Kd * S) :
    Real.log ((theorem14FieldBudgetScale family ε k Δ gridDim : ℕ) : ℝ) ≤
      theorem14BudgetScaleEnvelopeConstant_abstract ELS0 Ca Kd
        (theorem14InnerConstT14 family) (theorem14OuterRMRRRpowConstT14 family)
        (theorem14OuterAbsorptionRMRRConstT14 family)
        (theorem14OuterAbsorptionDimensionConstT14 family)
        theorem14OuterTargetScaleT14 theorem14OuterAbsorptionScaleT14
        * S := by
  have hLL1 : (1 : ℝ) ≤ S := hS1
  have hLL0 : (0 : ℝ) ≤ S := le_trans zero_le_one hLL1
  set K : ℝ := theorem14BudgetScaleEnvelopeConstant_abstract ELS0 Ca Kd
    (theorem14InnerConstT14 family) (theorem14OuterRMRRRpowConstT14 family)
    (theorem14OuterAbsorptionRMRRConstT14 family)
    (theorem14OuterAbsorptionDimensionConstT14 family)
    theorem14OuterTargetScaleT14 theorem14OuterAbsorptionScaleT14 with hKdef
  have hK0 : 0 ≤ K := by
    rw [hKdef]; exact theorem14BudgetScaleEnvelopeConstant_abstract_nonneg _ _ _ _ _ _ _ _ _
  -- scaled-error positivity / `< 1`
  have hStgt : 1 ≤ theorem14OuterTargetScaleT14 := theorem14OuterTargetScaleT14_ge_one
  have hSabs : 1 ≤ theorem14OuterAbsorptionScaleT14 := theorem14OuterAbsorptionScaleT14_ge_one
  have hStgtpos : 0 < theorem14OuterTargetScaleT14 := lt_of_lt_of_le one_pos hStgt
  have hSabspos : 0 < theorem14OuterAbsorptionScaleT14 := lt_of_lt_of_le one_pos hSabs
  have hεStgt0 : 0 < ε / theorem14OuterTargetScaleT14 := div_pos hε0 hStgtpos
  have hεStgt1 : ε / theorem14OuterTargetScaleT14 < 1 := by
    rw [div_lt_one hStgtpos]; linarith
  have hεSabs0 : 0 < ε / theorem14OuterAbsorptionScaleT14 := div_pos hε0 hSabspos
  have hεSabs1 : ε / theorem14OuterAbsorptionScaleT14 < 1 := by
    rw [div_lt_one hSabspos]; linarith
  have hεSS0 : 0 < ε / theorem14OuterTargetScaleT14 / theorem14OuterAbsorptionScaleT14 :=
    div_pos hεStgt0 hSabspos
  have hεSS1 : ε / theorem14OuterTargetScaleT14 / theorem14OuterAbsorptionScaleT14 < 1 := by
    rw [div_lt_one hSabspos]; nlinarith [hεStgt1, hSabs]
  have h262 : (1 : ℝ) ≤ ((theorem14CodeAbsorptionConstant : ℕ) : ℝ) := by
    norm_num [theorem14CodeAbsorptionConstant]
  have hε2620 : 0 < ε / ((theorem14CodeAbsorptionConstant : ℕ) : ℝ) := div_pos hε0 (by linarith)
  have hε2621 : ε / ((theorem14CodeAbsorptionConstant : ℕ) : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  -- `errorLogScale` at the rescaled errors
  have hErrStgt : errorLogScale (ε / theorem14OuterTargetScaleT14) ≤
      (Real.log theorem14OuterTargetScaleT14 + ELS0) * S :=
    theorem14_errorLogScale_div_scaled_le hε0 hS1 hStgt hErr0
  have hErrSabs : errorLogScale (ε / theorem14OuterAbsorptionScaleT14) ≤
      (Real.log theorem14OuterAbsorptionScaleT14 + ELS0) * S :=
    theorem14_errorLogScale_div_scaled_le hε0 hS1 hSabs hErr0
  have hErrSS : errorLogScale
      (ε / theorem14OuterTargetScaleT14 / theorem14OuterAbsorptionScaleT14) ≤
      (Real.log theorem14OuterAbsorptionScaleT14
          + (Real.log theorem14OuterTargetScaleT14 + ELS0)) * S :=
    theorem14_errorLogScale_div_scaled_le hεStgt0 hS1 hSabs hErrStgt
  have hErr262 : errorLogScale (ε / ((theorem14CodeAbsorptionConstant : ℕ) : ℝ)) ≤
      (Real.log ((theorem14CodeAbsorptionConstant : ℕ) : ℝ) + ELS0)
        * S :=
    theorem14_errorLogScale_div_scaled_le hε0 hS1 h262 hErr0
  -- monomial log bounds
  have hkR : (0 : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast hk1
  have hΔR : (0 : ℝ) < ((Δ : ℕ) : ℝ) := by exact_mod_cast hΔ1
  have hnumk : Real.log ((k : ℕ) : ℝ) ≤ Ca * S :=
    le_trans (Real.log_le_log hkR (by exact_mod_cast Nat.le_succ k)) hA1
  have hnumkΔ : Real.log ((k * Δ : ℕ) : ℝ) ≤ (Ca + Kd) * S := by
    rw [Nat.cast_mul, Real.log_mul (ne_of_gt hkR) (ne_of_gt hΔR),
      show (Ca + Kd) * S
        = Ca * S + Kd * S from by ring]
    exact add_le_add hnumk hlogΔ
  have hjpos : 0 < k + family.toRightDegreeReductionProfile.T Δ := by omega
  have hnumj : Real.log ((k + family.toRightDegreeReductionProfile.T Δ : ℕ) : ℝ) ≤
      Ca * S :=
    le_trans (Real.log_le_log (by exact_mod_cast hjpos)
      (by exact_mod_cast Nat.le_succ (k + family.toRightDegreeReductionProfile.T Δ))) hAj
  have hnumgd5 : Real.log ((gridDim ^ 5 : ℕ) : ℝ) ≤
      (5 * Ca) * S := by
    rw [Nat.cast_pow, Real.log_pow, show ((5 : ℕ) : ℝ) = (5 : ℝ) from by norm_num]
    nlinarith [hAgd]
  -- numerator `≥ 1`
  have hkΔ1 : 1 ≤ k * Δ := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hj1 : 1 ≤ k + family.toRightDegreeReductionProfile.T Δ := by omega
  have hgd51 : 1 ≤ gridDim ^ 5 := Nat.one_le_pow _ _ (by omega)
  -- split the 12-leaf max tree
  unfold theorem14FieldBudgetScale theorem14OuterScaledErrorT14 theorem14OuterAbsorptionErrorT14
    theorem14OuterScaledAbsorptionErrorT14 theorem14OuterDistanceExponentT14
    theorem14OuterRMRRFieldExponentT14 theorem14OuterAbsorptionFieldExponentT14
    theorem14OuterAbsorptionDecodingExponentT14 theorem14OuterAbsorptionExponent
  refine section96_log_max_le ?_ (section96_log_max_le ?_ (section96_log_max_le ?_
    (section96_log_max_le ?_ (section96_log_max_le ?_ (section96_log_max_le ?_
    (section96_log_max_le ?_ (section96_log_max_le ?_ (section96_log_max_le ?_
    (section96_log_max_le ?_ (section96_log_max_le ?_ ?_))))))))))
  · -- L1: 17
    calc Real.log ((17 : ℕ) : ℝ) = Real.log 17 := by norm_num
      _ ≤ K := by
          rw [hKdef]; unfold theorem14BudgetScaleEnvelopeConstant_abstract
          exact le_max_left _ _
      _ ≤ K * S := le_mul_of_one_le_right hK0 hLL1
  · -- L2: ⌈(1/ε)^787⌉
    refine theorem14_log_ceilRpow_scaled_le hε0 hε1 one_pos (by positivity) hLL0 hErr0 ?_
    rw [hKdef]; unfold theorem14BudgetScaleEnvelopeConstant_abstract
    iterate 1 (apply le_max_of_le_right)
    exact le_max_left _ _
  · -- L3: ⌈(1/(ε/262144))^787⌉·(k·Δ)
    refine theorem14_log_ceilRpow_mul_scaled_le hε2620 hε2621 one_pos (by positivity) hkΔ1 hLL0
      hErr262 hnumkΔ ?_
    rw [hKdef]; unfold theorem14BudgetScaleEnvelopeConstant_abstract
    iterate 2 (apply le_max_of_le_right)
    exact le_max_left _ _
  · -- L4: ⌈(Cinner/ε)^1⌉·(k·Δ)
    refine theorem14_log_ceilRpow_mul_scaled_le hε0 hε1 (theorem14InnerConstT14_pos family)
      (by norm_num) hkΔ1 hLL0 hErr0 hnumkΔ ?_
    rw [hKdef]; unfold theorem14BudgetScaleEnvelopeConstant_abstract
    iterate 3 (apply le_max_of_le_right)
    exact le_max_left _ _
  · -- L5: ⌈(4/ε)^{ODE⁻¹}⌉
    refine theorem14_log_ceilRpow_scaled_le hε0 hε1 (by norm_num) (by norm_num) hLL0 hErr0 ?_
    rw [hKdef]; unfold theorem14BudgetScaleEnvelopeConstant_abstract
    iterate 4 (apply le_max_of_le_right)
    exact le_max_left _ _
  · -- L6: ⌈(4/(ε/Stgt))^{ODE⁻¹}⌉
    refine theorem14_log_ceilRpow_scaled_le hεStgt0 hεStgt1 (by norm_num) (by norm_num) hLL0
      hErrStgt ?_
    rw [hKdef]; unfold theorem14BudgetScaleEnvelopeConstant_abstract
    iterate 5 (apply le_max_of_le_right)
    exact le_max_left _ _
  · -- L7: ⌈(Crp/ε)^{RFE⁻¹}⌉·(k+TΔ)
    refine theorem14_log_ceilRpow_mul_scaled_le hε0 hε1
      (theorem14OuterRMRRRpowConstT14_pos family) (by norm_num) hj1 hLL0 hErr0 hnumj ?_
    rw [hKdef]; unfold theorem14BudgetScaleEnvelopeConstant_abstract
    iterate 6 (apply le_max_of_le_right)
    exact le_max_left _ _
  · -- L8: ⌈(Crp/(ε/Stgt))^{RFE⁻¹}⌉·(k+TΔ)
    refine theorem14_log_ceilRpow_mul_scaled_le hεStgt0 hεStgt1
      (theorem14OuterRMRRRpowConstT14_pos family) (by norm_num) hj1 hLL0 hErrStgt hnumj ?_
    rw [hKdef]; unfold theorem14BudgetScaleEnvelopeConstant_abstract
    iterate 7 (apply le_max_of_le_right)
    exact le_max_left _ _
  · -- L9: ⌈(Car/(ε/Sabs))^{AFE⁻¹}⌉·k
    refine theorem14_log_ceilRpow_mul_scaled_le hεSabs0 hεSabs1
      (theorem14OuterAbsorptionRMRRConstT14_pos family) (by norm_num) hk1 hLL0 hErrSabs hnumk ?_
    rw [hKdef]; unfold theorem14BudgetScaleEnvelopeConstant_abstract
    iterate 8 (apply le_max_of_le_right)
    exact le_max_left _ _
  · -- L10: ⌈(Car/(ε/Stgt/Sabs))^{AFE⁻¹}⌉·k
    refine theorem14_log_ceilRpow_mul_scaled_le hεSS0 hεSS1
      (theorem14OuterAbsorptionRMRRConstT14_pos family) (by norm_num) hk1 hLL0 hErrSS hnumk ?_
    rw [hKdef]; unfold theorem14BudgetScaleEnvelopeConstant_abstract
    iterate 9 (apply le_max_of_le_right)
    exact le_max_left _ _
  · -- L11: ⌈(Cad/(ε/Sabs))^{ADE⁻¹}⌉·gridDim⁵
    refine theorem14_log_ceilRpow_mul_scaled_le hεSabs0 hεSabs1
      (theorem14OuterAbsorptionDimensionConstT14_pos family) (by norm_num) hgd51 hLL0 hErrSabs
      hnumgd5 ?_
    rw [hKdef]; unfold theorem14BudgetScaleEnvelopeConstant_abstract
    iterate 10 (apply le_max_of_le_right)
    exact le_max_left _ _
  · -- L12: ⌈(Cad/(ε/Stgt/Sabs))^{ADE⁻¹}⌉·gridDim⁵
    refine theorem14_log_ceilRpow_mul_scaled_le hεSS0 hεSS1
      (theorem14OuterAbsorptionDimensionConstT14_pos family) (by norm_num) hgd51 hLL0 hErrSS
      hnumgd5 ?_
    rw [hKdef]; unfold theorem14BudgetScaleEnvelopeConstant_abstract
    iterate 10 (apply le_max_of_le_right)
    exact le_max_right _ _


/-- The `S := loglog n` instance of `theorem14_log_fieldBudgetScale_scaled_le`. -/
theorem theorem14_log_fieldBudgetScale_loglog_le
    {n Δ gridDim : ℕ} {ELS0 Ca Kd : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hn16 : 16 ≤ n)
    (hk1 : 1 ≤ k) (hΔ1 : 1 ≤ Δ) (hgd1 : 1 ≤ gridDim)
    (hErr0 : errorLogScale ε ≤ ELS0 * Real.log (Real.log (n : ℝ)))
    (hA1 : Real.log ((k + 1 : ℕ) : ℝ) ≤ Ca * Real.log (Real.log (n : ℝ)))
    (hAj : Real.log ((k + family.toRightDegreeReductionProfile.T Δ + 1 : ℕ) : ℝ) ≤
      Ca * Real.log (Real.log (n : ℝ)))
    (hAgd : Real.log ((gridDim : ℕ) : ℝ) ≤ Ca * Real.log (Real.log (n : ℝ)))
    (hlogΔ : Real.log ((Δ : ℕ) : ℝ) ≤ Kd * Real.log (Real.log (n : ℝ))) :
    Real.log ((theorem14FieldBudgetScale family ε k Δ gridDim : ℕ) : ℝ) ≤
      theorem14BudgetScaleEnvelopeConstant_abstract ELS0 Ca Kd
        (theorem14InnerConstT14 family) (theorem14OuterRMRRRpowConstT14 family)
        (theorem14OuterAbsorptionRMRRConstT14 family)
        (theorem14OuterAbsorptionDimensionConstT14 family)
        theorem14OuterTargetScaleT14 theorem14OuterAbsorptionScaleT14
        * Real.log (Real.log (n : ℝ)) :=
  theorem14_log_fieldBudgetScale_scaled_le family ε k hε0 hε1 (section96_loglog_ge_one_nat hn16)
    hk1 hΔ1 hgd1 hErr0 hA1 hAj hAgd hlogΔ
end
end PCP.MRTwoQuery
