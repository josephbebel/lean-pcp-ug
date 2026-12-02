import PCP.MRTwoQuery.Statements.Producers
import PCP.MRTwoQuery.Section9.GridAsymptotics
import PCP.MRTwoQuery.Section9.GridAsymptoticsScaled
import PCP.MRTwoQuery.Theorem14.Budgets

/-!
# Theorem 14: envelope constants

The family-dependent constants used in the size bound of Theorem 14 of Moshkovitz–Raz (MR),
*Two Query PCP with Sub-Constant Error*, with their `nonneg`/`pos`/`ge` bounds: the
binomial-growth constant `Cκ`, the grid exponent `theorem14GridAlpha`, the coefficients of the
eight size facts, the `log C`, `log Q` and `log |𝕂|` envelopes of the aligned §9.6 selector, and
the large-`n` threshold `theorem14AlignedN0`.

The size lemmas of `Theorem14.SizeBounds` take eight bounds on the §9.6-selected parameters as
hypotheses, numbered as follows (`n` is the input size, `F` the field, `𝕂` the subfield, `Δ` the
degree, `m` the source dimension, `w` the §9.3-output target dimension, `e` its encoding degree):

1. `cOuter ≤ Kc · (log n)^B1`, a bound on the §18 inner arity;
2. `log |F| ≤ KF · loglog n + (log n)^α`;
3. `log |𝕂| ≤ KK · loglog n`;
4. `log Δ ≤ Kd · loglog n`;
5. `m ≤ Km · (log n)^(1-α)`;
6. `w ≤ Kw · loglog n`;
7. the `b0` budget `T1 + m·(log |F| − log h) ≤ K0 · (loglog n)^2 · (log n)^B0`;
8. the `b5` budget `cInner·binom(w+e, w)·log |F| + log Δ ≤ K5 · (loglog n)^2 · (log n)^B5`.

The lemmas conclude that the size factors are at most `n^{b0}, …, n^{b5}` with
`b0 + ⋯ + b5 ≤ 1/loglog n`. They need the exponent conditions `B1 + α < 1` (the `b1` gate) and
`B5 < 1` (the `b5` gate), which `theorem14GridAlpha` is chosen to satisfy.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

/-- The family-dependent binomial-growth constant
`Cκ = max (48·(log₂(4·(Ct+1)) + 2)) (8·(P+1))`, where `Ct` is the lower constant `c` of
`RightDegreeReductionProfile.T_theta_linear` (`c·Δ ≤ T(Δ)`) and
`P = theorem14Section96DeltaChoiceLogConstant`. Neither is uniform across families.

The first argument bounds the §9.4 binomial-growth exponent: the size factor
`|F|^{cInner·binom(2w,w)}` has exponent `κ = 2w/loglog n` with `w ≤ Kw·loglog n` and
`Kw = O(log₂(4(Ct+1)))`, so `κ ≤ Cκ·α`, and the `b5` gate `κ + α < 1` holds only for `α` small
enough depending on the family.

The second argument is needed for fact 8. The §9.3 power-reduction dimension satisfies
`w ≤ Cw·α·loglog n + Dw` with `Cw = 4·(P+1)/log 2`. Since `binom(2w,w) ≤ 2^{2w}`, its
`(log n)`-exponent is `2·Cw·log 2·α = 8·(P+1)·α`, and `B5 = (Cκ+1)·α` dominates
`(8(P+1)+1)·α` exactly when `Cκ ≥ 8·(P+1)`. -/
noncomputable def theorem14GridCkappa (family : BipartiteExpanderFamily) : ℝ :=
  max
    (48 * (Real.logb 2
      (4 * (family.toRightDegreeReductionProfile.T_theta_linear.choose + 1)) + 2))
    (8 * (theorem14Section96DeltaChoiceLogConstant family.toRightDegreeReductionProfile
            (theorem14DeltaMinLogConstant family.toRightDegreeReductionProfile) + 1))

/-- `96 ≤ Cκ`: the lower constant `Ct` of `T_theta_linear` is positive, so `log₂(4·(Ct+1)) ≥ 0`
and the first argument of the `max` defining `Cκ` is at least `48·2 = 96`. -/
theorem theorem14GridCkappa_ge (family : BipartiteExpanderFamily) :
    96 ≤ theorem14GridCkappa family := by
  unfold theorem14GridCkappa
  have hCt : 0 < family.toRightDegreeReductionProfile.T_theta_linear.choose :=
    family.toRightDegreeReductionProfile.T_theta_linear.choose_spec.choose_spec.1
  have hlog : 0 ≤ Real.logb 2
      (4 * (family.toRightDegreeReductionProfile.T_theta_linear.choose + 1)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  exact le_trans (by linarith) (le_max_left _ _)

/-- `8·(P+1) ≤ Cκ`, with `P = theorem14Section96DeltaChoiceLogConstant`. This makes the `b5`
exponent `B5 = (Cκ+1)·α` dominate the central-binomial `(log n)`-exponent `(8(P+1)+1)·α`
(fact 8). -/
theorem theorem14GridCkappa_ge_binom (family : BipartiteExpanderFamily) :
    8 * (theorem14Section96DeltaChoiceLogConstant family.toRightDegreeReductionProfile
          (theorem14DeltaMinLogConstant family.toRightDegreeReductionProfile) + 1)
      ≤ theorem14GridCkappa family := by
  unfold theorem14GridCkappa
  exact le_max_right _ _

theorem theorem14GridCkappa_pos (family : BipartiteExpanderFamily) :
    0 < theorem14GridCkappa family :=
  lt_of_lt_of_le (by norm_num) (theorem14GridCkappa_ge family)

/-- The §9.4 inner-reader arity exponent `Q = 4·P + 1`, where
`P = theorem14Section96DeltaChoiceLogConstant profile (theorem14DeltaMinLogConstant profile)` is
the family constant for which `theorem14_log_Delta_le` gives `log Δ ≤ P·α·loglog n + Cδ`.

The §18 composed inner arity is `A_in = degLeft_out·tupleArity_out + depth_out + 1 =
T(Δ)^4·k + 3` (`inner_tupleArity_eq` and `outerOutput_degLeft_eq_input_T_four`; the exponent is
`4`). With `T(Δ) ≤ Cup·Δ`, `Δ ≤ e^{Cδ}·(log n)^{P·α}` and `k ≤ (log n)^α`,
`theorem14_innerArity_le_poly` gives `T(Δ)^4·k ≤ Kc·(log n)^{(4P+1)·α} = Kc·(log n)^{Q·α}`. The
additive constant `Cδ` enters only through the factor `e^{4Cδ}`, not the exponent, which is why
the bound on `log Δ` keeps the `α`-proportional part separate from the additive constant. So
`cOuter ≈ A_in` has `(log n)`-exponent `Q·α`, and the `b1` gate needs `(Q+1)·α < 1`; since `P` is
a fixed positive family constant, this holds for `α` small enough. -/
noncomputable def theorem14InnerArityExponent (family : BipartiteExpanderFamily) : ℝ :=
  4 * theorem14Section96DeltaChoiceLogConstant family.toRightDegreeReductionProfile
      (theorem14DeltaMinLogConstant family.toRightDegreeReductionProfile) + 1

theorem theorem14InnerArityExponent_pos (family : BipartiteExpanderFamily) :
    0 < theorem14InnerArityExponent family := by
  unfold theorem14InnerArityExponent
  have hDCLC : 0 < theorem14Section96DeltaChoiceLogConstant
      family.toRightDegreeReductionProfile
      (theorem14DeltaMinLogConstant family.toRightDegreeReductionProfile) :=
    theorem14Section96DeltaChoiceLogConstant_pos _ _
  linarith

/-- The family-dependent grid exponent `α = 1/(max Cκ (Q+1) + 2)`.

No fixed rational works for all families: at `α = 1/4`, for instance, the `b5` gate `κ + α < 1`
fails when `κ ≥ 8α = 2`. A denominator `≥ Cκ+2` gives the `b5` gate `(Cκ+1)·α < 1`, and a
denominator `≥ (Q+1)+2` gives the `b1` gate `(Q+1)·α < 1` (`Q = theorem14InnerArityExponent`),
so the size is almost linear at this `α`. See `section96_b5_gate_closes_familyAlpha` and
`theorem14GridAlpha_innerArity`. -/
noncomputable def theorem14GridAlpha (family : BipartiteExpanderFamily) : ℝ :=
  1 / (max (theorem14GridCkappa family) (theorem14InnerArityExponent family + 1) + 2)

theorem theorem14GridAlpha_pos (family : BipartiteExpanderFamily) :
    0 < theorem14GridAlpha family := by
  unfold theorem14GridAlpha
  have hC := theorem14GridCkappa_pos family
  have hmax := le_max_left (theorem14GridCkappa family) (theorem14InnerArityExponent family + 1)
  exact div_pos one_pos (by linarith)

theorem theorem14GridAlpha_lt_half (family : BipartiteExpanderFamily) :
    theorem14GridAlpha family < 1 / 2 := by
  unfold theorem14GridAlpha
  have hge := theorem14GridCkappa_ge family
  have hmax := le_max_left (theorem14GridCkappa family) (theorem14InnerArityExponent family + 1)
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

theorem theorem14GridAlpha_le_quarter (family : BipartiteExpanderFamily) :
    theorem14GridAlpha family ≤ 1 / 4 := by
  unfold theorem14GridAlpha
  have hge := theorem14GridCkappa_ge family
  have hmax := le_max_left (theorem14GridCkappa family) (theorem14InnerArityExponent family + 1)
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- The `b5` gate at `α = theorem14GridAlpha`: `(Cκ+1)·α < 1`. -/
theorem theorem14_b5exp_lt_one (family : BipartiteExpanderFamily) :
    (theorem14GridCkappa family + 1) * theorem14GridAlpha family < 1 := by
  have hC := theorem14GridCkappa_pos family
  have hmax := le_max_left (theorem14GridCkappa family) (theorem14InnerArityExponent family + 1)
  unfold theorem14GridAlpha
  rw [mul_one_div, div_lt_one (by linarith)]
  linarith

/-- The `b1` gate at `α = theorem14GridAlpha`: `(Q+1)·α < 1` with
`Q = theorem14InnerArityExponent`. It makes the size factor `|F|^{T(Δ)^4·k}` almost linear. -/
theorem theorem14GridAlpha_innerArity (family : BipartiteExpanderFamily) :
    (theorem14InnerArityExponent family + 1) * theorem14GridAlpha family < 1 := by
  have hQ := theorem14InnerArityExponent_pos family
  have hmax := le_max_right (theorem14GridCkappa family) (theorem14InnerArityExponent family + 1)
  unfold theorem14GridAlpha
  rw [mul_one_div, div_lt_one (by linarith)]
  linarith

/-- The coefficient `log 3 + α·(1 − log(log 2))` converting `errorLogScale ε` into `loglog n`:
the constant of `section96_errorLog_le_loglog` at `α = theorem14GridAlpha family`. It is
positive, since `log(log 2) < 0`. -/
noncomputable def theorem14ErrorLogToLoglogConstant (family : BipartiteExpanderFamily) : ℝ :=
  Real.log 3 + theorem14GridAlpha family * (1 - Real.log (Real.log 2))

theorem theorem14ErrorLogToLoglogConstant_pos (family : BipartiteExpanderFamily) :
    0 < theorem14ErrorLogToLoglogConstant family := by
  unfold theorem14ErrorLogToLoglogConstant
  have hα : 0 < theorem14GridAlpha family := theorem14GridAlpha_pos family
  have hlog3 : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2lt1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hc : Real.log (Real.log 2) < 0 := Real.log_neg hlog2pos hlog2lt1
  nlinarith

/-- The fact-4 coefficient `Kd = P · theorem14ErrorLogToLoglogConstant`, where
`P = theorem14Section96DeltaChoiceLogConstant profile (theorem14DeltaMinLogConstant profile)` is
the family's `Δ`-choice log constant. It gives `log Δ ≤ Kd·loglog n`. -/
noncomputable def theorem14DeltaEnvelopeConstant (family : BipartiteExpanderFamily) : ℝ :=
  theorem14Section96DeltaChoiceLogConstant family.toRightDegreeReductionProfile
      (theorem14DeltaMinLogConstant family.toRightDegreeReductionProfile)
    * theorem14ErrorLogToLoglogConstant family

theorem theorem14DeltaEnvelopeConstant_nonneg (family : BipartiteExpanderFamily) :
    0 ≤ theorem14DeltaEnvelopeConstant family := by
  unfold theorem14DeltaEnvelopeConstant
  have hDCLC : 0 < theorem14Section96DeltaChoiceLogConstant
      family.toRightDegreeReductionProfile
      (theorem14DeltaMinLogConstant family.toRightDegreeReductionProfile) :=
    theorem14Section96DeltaChoiceLogConstant_pos _ _
  have hELSLC : 0 < theorem14ErrorLogToLoglogConstant family :=
    theorem14ErrorLogToLoglogConstant_pos family
  positivity

/-! ### The `log C` envelope of the aligned selector

The aligned selector's combined scale is `C = max (section96FieldScale …)
(theorem14FieldBudgetScale …)`. Facts 2 and 7 and the subfield envelope all use the bound
`log C ≤ theorem14AlignedCLogEnvelope · loglog n` (`theorem14_log_alignedC_le`), and the bound
`log (C·(D0+1)+2) ≤ head + theorem14AlignedFieldTargetScaleConstant · loglog n` on the second
argument of the aligned `fieldTarget` (`theorem14_log_alignedScaleD0_le`). -/

/-- The aligned `log C` envelope coefficient at abstract constants.  `ELS0` is the
error-scale coefficient (`errorLogScale ε ≤ ELS0 · S`), `Ca` the grid-atom budget and
`Kd` the `Δ`-log coefficient, all at whatever scale `S` the caller uses.  The Theorem-14
regime instantiates `S := loglog n` (`theorem14AlignedCLogEnvelope` below); the low-error
regime of Theorem 5 instantiates `S := (log n) ^ Bs`. -/
noncomputable def theorem14AlignedCLogEnvelopeAt (family : BipartiteExpanderFamily)
    (ELS0 Ca Kd : ℝ) : ℝ :=
  max
    (5 * Ca + section96FieldScaleLogConstant)
    (theorem14BudgetScaleEnvelopeConstant_abstract ELS0 Ca Kd
      (theorem14InnerConstT14 family) (theorem14OuterRMRRRpowConstT14 family)
      (theorem14OuterAbsorptionRMRRConstT14 family)
      (theorem14OuterAbsorptionDimensionConstT14 family)
      theorem14OuterTargetScaleT14 theorem14OuterAbsorptionScaleT14)

/-- The Theorem 14 instance of `theorem14AlignedCLogEnvelopeAt`, at scale `S = loglog n`. -/
noncomputable def theorem14AlignedCLogEnvelope (family : BipartiteExpanderFamily) : ℝ :=
  theorem14AlignedCLogEnvelopeAt family
    (theorem14ErrorLogToLoglogConstant family)
    (section96GridAtomBudget (theorem14DeltaEnvelopeConstant family)
      (theorem14ProfileTUpper family.toRightDegreeReductionProfile))
    (theorem14DeltaEnvelopeConstant family)

theorem theorem14AlignedCLogEnvelope_nonneg (family : BipartiteExpanderFamily) :
    0 ≤ theorem14AlignedCLogEnvelope family := by
  unfold theorem14AlignedCLogEnvelope theorem14AlignedCLogEnvelopeAt
  have hAB : 0 ≤ section96GridAtomBudget (theorem14DeltaEnvelopeConstant family)
      (theorem14ProfileTUpper family.toRightDegreeReductionProfile) :=
    section96GridAtomBudget_nonneg (theorem14DeltaEnvelopeConstant_nonneg family)
      (le_of_lt (theorem14ProfileTUpper_pos _))
  have hFS := section96FieldScaleLogConstant_nonneg
  exact le_trans (by linarith) (le_max_left _ _)

/-- The coefficient of the bound on `log (C·(D0+1)+2)` (the second argument of the aligned
`fieldTarget`), at abstract constants; `Cdec` is the decoding-degree envelope coefficient. -/
noncomputable def theorem14AlignedFieldTargetScaleConstantAt (family : BipartiteExpanderFamily)
    (ELS0 Ca Kd Cdec : ℝ) : ℝ :=
  3 * Real.log 2 + theorem14AlignedCLogEnvelopeAt family ELS0 Ca Kd + Cdec

/-- The Theorem 14 instance of `theorem14AlignedFieldTargetScaleConstantAt`, at scale
`S = loglog n`. -/
noncomputable def theorem14AlignedFieldTargetScaleConstant (family : BipartiteExpanderFamily) : ℝ :=
  theorem14AlignedFieldTargetScaleConstantAt family
    (theorem14ErrorLogToLoglogConstant family)
    (section96GridAtomBudget (theorem14DeltaEnvelopeConstant family)
      (theorem14ProfileTUpper family.toRightDegreeReductionProfile))
    (theorem14DeltaEnvelopeConstant family)
    (section96GridDecodeEnvelope (theorem14DeltaEnvelopeConstant family)
        (theorem14ProfileTUpper family.toRightDegreeReductionProfile))

theorem theorem14AlignedFieldTargetScaleConstant_nonneg (family : BipartiteExpanderFamily) :
    0 ≤ theorem14AlignedFieldTargetScaleConstant family := by
  unfold theorem14AlignedFieldTargetScaleConstant theorem14AlignedFieldTargetScaleConstantAt
  have h1 : (0 : ℝ) ≤ theorem14AlignedCLogEnvelopeAt family
      (theorem14ErrorLogToLoglogConstant family)
      (section96GridAtomBudget (theorem14DeltaEnvelopeConstant family)
        (theorem14ProfileTUpper family.toRightDegreeReductionProfile))
      (theorem14DeltaEnvelopeConstant family) := theorem14AlignedCLogEnvelope_nonneg family
  have h2 : 0 ≤ section96GridDecodeEnvelope (theorem14DeltaEnvelopeConstant family)
      (theorem14ProfileTUpper family.toRightDegreeReductionProfile) :=
    section96GridDecodeEnvelope_nonneg (theorem14DeltaEnvelopeConstant_nonneg family)
      (le_of_lt (theorem14ProfileTUpper_pos _))
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  linarith

/-- `log C ≤ theorem14AlignedCLogEnvelopeAt ELS0 Ca Kd · S` for the combined scale `C` of the
aligned selector, at any scale `S ≥ 1`. The atom hypotheses (`hA1`, `hAj`, `hAgd`, `hAid`) are
the `section96_grid_atoms` conjuncts at the aligned grid parameters, `hlogΔc` bounds `log Δ` at
the `Δ`-choice, and `hErr0` bounds `errorLogScale ε`. -/
theorem theorem14_log_alignedC_scaled_le (family : BipartiteExpanderFamily)
    {α ELS0 Ca Kd S : ℝ}
    {n k DeltaMin : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hS1 : 1 ≤ S) (hCa : 0 ≤ Ca) (hk1 : 1 ≤ k)
    (hΔc1 : 1 ≤ section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin)
    (hErr0 : errorLogScale ε ≤ ELS0 * S)
    (hA1 : Real.log ((k + 1 : ℕ) : ℝ) ≤
      Ca * S)
    (hAj : Real.log ((k + family.toRightDegreeReductionProfile.T
          (section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin) + 1 : ℕ) : ℝ) ≤
      Ca * S)
    (hAgd : Real.log ((section96AlignedGridDim α n : ℕ) : ℝ) ≤
      Ca * S)
    (hAid : Real.log ((section96AlignedInnerDim α n k : ℕ) : ℝ) ≤
      Ca * S)
    (hlogΔc : Real.log
        ((section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin : ℕ) : ℝ) ≤
      Kd * S) :
    Real.log ((section96AlignedC family.toRightDegreeReductionProfile α n k DeltaMin
        (theorem14FieldBudgetScale family ε k) : ℕ) : ℝ) ≤
      theorem14AlignedCLogEnvelopeAt family ELS0 Ca Kd * S := by
  have hLL1 : (1 : ℝ) ≤ S := hS1
  have hLL0 : (0 : ℝ) ≤ S := le_trans zero_le_one hLL1
  rw [section96AlignedC_eq]
  refine section96_log_max_le ?_ ?_
  · -- structural `section96FieldScale` arm
    have h := section96_log_fieldScale_le
      (le_trans (by norm_num) (section96AlignedGridDim_ge_five α n))
      (one_le_section96AlignedInnerDim α n k) hCa hLL1 hA1 hAj hAgd hAid
    refine le_trans h (mul_le_mul_of_nonneg_right ?_ hLL0)
    unfold theorem14AlignedCLogEnvelopeAt
    exact le_max_left _ _
  · -- `theorem14FieldBudgetScale` arm
    have h := theorem14_log_fieldBudgetScale_scaled_le family ε k hε0 hε1 hS1 hk1 hΔc1
      (le_trans (by norm_num) (section96AlignedGridDim_ge_five α n))
      hErr0 hA1 hAj hAgd hlogΔc
    refine le_trans h (mul_le_mul_of_nonneg_right ?_ hLL0)
    unfold theorem14AlignedCLogEnvelopeAt
    exact le_max_right _ _


/-- The `S := loglog n` instance of `theorem14_log_alignedC_scaled_le`. -/
theorem theorem14_log_alignedC_le (family : BipartiteExpanderFamily) {α : ℝ}
    {n k DeltaMin : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hn16 : 16 ≤ n) (hk1 : 1 ≤ k)
    (hΔc1 : 1 ≤ section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin)
    (hErr0 : errorLogScale ε ≤
      theorem14ErrorLogToLoglogConstant family * Real.log (Real.log (n : ℝ)))
    (hA1 : Real.log ((k + 1 : ℕ) : ℝ) ≤
      section96GridAtomBudget (theorem14DeltaEnvelopeConstant family)
          (theorem14ProfileTUpper family.toRightDegreeReductionProfile)
        * Real.log (Real.log (n : ℝ)))
    (hAj : Real.log ((k + family.toRightDegreeReductionProfile.T
          (section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin) + 1 : ℕ) : ℝ) ≤
      section96GridAtomBudget (theorem14DeltaEnvelopeConstant family)
          (theorem14ProfileTUpper family.toRightDegreeReductionProfile)
        * Real.log (Real.log (n : ℝ)))
    (hAgd : Real.log ((section96AlignedGridDim α n : ℕ) : ℝ) ≤
      section96GridAtomBudget (theorem14DeltaEnvelopeConstant family)
          (theorem14ProfileTUpper family.toRightDegreeReductionProfile)
        * Real.log (Real.log (n : ℝ)))
    (hAid : Real.log ((section96AlignedInnerDim α n k : ℕ) : ℝ) ≤
      section96GridAtomBudget (theorem14DeltaEnvelopeConstant family)
          (theorem14ProfileTUpper family.toRightDegreeReductionProfile)
        * Real.log (Real.log (n : ℝ)))
    (hlogΔc : Real.log
        ((section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin : ℕ) : ℝ) ≤
      theorem14DeltaEnvelopeConstant family * Real.log (Real.log (n : ℝ))) :
    Real.log ((section96AlignedC family.toRightDegreeReductionProfile α n k DeltaMin
        (theorem14FieldBudgetScale family ε k) : ℕ) : ℝ) ≤
      theorem14AlignedCLogEnvelope family * Real.log (Real.log (n : ℝ)) :=
  theorem14_log_alignedC_scaled_le family hε0 hε1 (section96_loglog_ge_one_nat hn16)
    (section96GridAtomBudget_nonneg (theorem14DeltaEnvelopeConstant_nonneg family)
      (le_of_lt (theorem14ProfileTUpper_pos _))) hk1 hΔc1 hErr0 hA1 hAj hAgd hAid hlogΔc
/-- `log (C·(D0+1)+2) ≤ head + theorem14AlignedFieldTargetScaleConstantAt ELS0 Ca Kd Cdec · S`, the
bound on the second argument of the aligned `fieldTarget`, used by facts 2 and 7. `hlogD0` is the
bound `log D0 ≤ head + Cdec·S` (from `section96_log_gridFieldData` through
`section96AlignedD0_eq_grid`). -/
theorem theorem14_log_alignedScaleD0_scaled_le (family : BipartiteExpanderFamily)
    {α head ELS0 Ca Kd Cdec S : ℝ}
    {n k DeltaMin : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hS1 : 1 ≤ S) (hCa : 0 ≤ Ca) (hk1 : 1 ≤ k)
    (hΔc1 : 1 ≤ section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin)
    (hErr0 : errorLogScale ε ≤ ELS0 * S)
    (hA1 : Real.log ((k + 1 : ℕ) : ℝ) ≤
      Ca * S)
    (hAj : Real.log ((k + family.toRightDegreeReductionProfile.T
          (section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin) + 1 : ℕ) : ℝ) ≤
      Ca * S)
    (hAgd : Real.log ((section96AlignedGridDim α n : ℕ) : ℝ) ≤
      Ca * S)
    (hAid : Real.log ((section96AlignedInnerDim α n k : ℕ) : ℝ) ≤
      Ca * S)
    (hlogΔc : Real.log
        ((section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin : ℕ) : ℝ) ≤
      Kd * S)
    (hlogD0 : Real.log
        ((section96AlignedD0 family.toRightDegreeReductionProfile α n k DeltaMin : ℕ) : ℝ) ≤
      head + Cdec * S) :
    Real.log ((section96AlignedC family.toRightDegreeReductionProfile α n k DeltaMin
          (theorem14FieldBudgetScale family ε k)
        * (section96AlignedD0 family.toRightDegreeReductionProfile α n k DeltaMin + 1)
        + 2 : ℕ) : ℝ) ≤
      head + theorem14AlignedFieldTargetScaleConstantAt family ELS0 Ca Kd Cdec * S := by
  have hlogC := theorem14_log_alignedC_scaled_le family hε0 hε1 hS1 hCa hk1 hΔc1 hErr0 hA1 hAj
    hAgd hAid hlogΔc
  have h := theorem14_log_scale_mul_succ_le
    (one_le_section96AlignedC family.toRightDegreeReductionProfile α n k DeltaMin
      (theorem14FieldBudgetScale family ε k))
    (one_le_section96AlignedD0 family.toRightDegreeReductionProfile α n k DeltaMin)
    hS1 hlogC hlogD0
  unfold theorem14AlignedFieldTargetScaleConstantAt
  exact h

/-! ### The aligned `Q` log envelope and the regime threshold `n₀` -/


/-- The `S := loglog n` instance of `theorem14_log_alignedScaleD0_scaled_le`. -/
theorem theorem14_log_alignedScaleD0_le (family : BipartiteExpanderFamily) {α head : ℝ}
    {n k DeltaMin : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hn16 : 16 ≤ n) (hk1 : 1 ≤ k)
    (hΔc1 : 1 ≤ section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin)
    (hErr0 : errorLogScale ε ≤
      theorem14ErrorLogToLoglogConstant family * Real.log (Real.log (n : ℝ)))
    (hA1 : Real.log ((k + 1 : ℕ) : ℝ) ≤
      section96GridAtomBudget (theorem14DeltaEnvelopeConstant family)
          (theorem14ProfileTUpper family.toRightDegreeReductionProfile)
        * Real.log (Real.log (n : ℝ)))
    (hAj : Real.log ((k + family.toRightDegreeReductionProfile.T
          (section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin) + 1 : ℕ) : ℝ) ≤
      section96GridAtomBudget (theorem14DeltaEnvelopeConstant family)
          (theorem14ProfileTUpper family.toRightDegreeReductionProfile)
        * Real.log (Real.log (n : ℝ)))
    (hAgd : Real.log ((section96AlignedGridDim α n : ℕ) : ℝ) ≤
      section96GridAtomBudget (theorem14DeltaEnvelopeConstant family)
          (theorem14ProfileTUpper family.toRightDegreeReductionProfile)
        * Real.log (Real.log (n : ℝ)))
    (hAid : Real.log ((section96AlignedInnerDim α n k : ℕ) : ℝ) ≤
      section96GridAtomBudget (theorem14DeltaEnvelopeConstant family)
          (theorem14ProfileTUpper family.toRightDegreeReductionProfile)
        * Real.log (Real.log (n : ℝ)))
    (hlogΔc : Real.log
        ((section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin : ℕ) : ℝ) ≤
      theorem14DeltaEnvelopeConstant family * Real.log (Real.log (n : ℝ)))
    (hlogD0 : Real.log
        ((section96AlignedD0 family.toRightDegreeReductionProfile α n k DeltaMin : ℕ) : ℝ) ≤
      head + section96GridDecodeEnvelope (theorem14DeltaEnvelopeConstant family)
          (theorem14ProfileTUpper family.toRightDegreeReductionProfile)
        * Real.log (Real.log (n : ℝ))) :
    Real.log ((section96AlignedC family.toRightDegreeReductionProfile α n k DeltaMin
          (theorem14FieldBudgetScale family ε k)
        * (section96AlignedD0 family.toRightDegreeReductionProfile α n k DeltaMin + 1)
        + 2 : ℕ) : ℝ) ≤
      head + theorem14AlignedFieldTargetScaleConstant family * Real.log (Real.log (n : ℝ)) :=
  theorem14_log_alignedScaleD0_scaled_le family hε0 hε1 (section96_loglog_ge_one_nat hn16)
    (section96GridAtomBudget_nonneg (theorem14DeltaEnvelopeConstant_nonneg family)
      (le_of_lt (theorem14ProfileTUpper_pos _))) hk1 hΔc1 hErr0 hA1 hAj hAgd hAid hlogΔc
    hlogD0

/-- The coefficient of the bound on `log Q` at abstract constants, where `Q = section96AlignedQ`
is the polylogarithmic cofactor `D0/((k+1)·encDeg) + (32·B²·iD)^8 + 2·T(Δc) + 8` of the aligned
selector. -/
noncomputable def theorem14AlignedQLogConstantAt (family : BipartiteExpanderFamily)
    (Ca Kd IDE : ℝ) : ℝ :=
  Real.log 4 + Real.log 2 + IDE
    + 8 * Real.log ((32 * section96AbsorbBase ^ 2 : ℕ) : ℝ)
    + 8 * Ca
    + Real.log 10
    + Real.log (theorem14ProfileTUpper family.toRightDegreeReductionProfile + 1)
    + Kd

/-- The Theorem 14 instance of `theorem14AlignedQLogConstantAt`, at scale `loglog n`. -/
noncomputable def theorem14AlignedQLogConstant (family : BipartiteExpanderFamily) : ℝ :=
  theorem14AlignedQLogConstantAt family
    (section96GridAtomBudget (theorem14DeltaEnvelopeConstant family)
      (theorem14ProfileTUpper family.toRightDegreeReductionProfile))
    (theorem14DeltaEnvelopeConstant family)
    (section96GridInnerDecEnvelope (theorem14DeltaEnvelopeConstant family)
        (theorem14ProfileTUpper family.toRightDegreeReductionProfile))

theorem theorem14AlignedQLogConstant_nonneg (family : BipartiteExpanderFamily) :
    0 ≤ theorem14AlignedQLogConstant family := by
  unfold theorem14AlignedQLogConstant theorem14AlignedQLogConstantAt
  have hIDE : 0 ≤ section96GridInnerDecEnvelope (theorem14DeltaEnvelopeConstant family)
      (theorem14ProfileTUpper family.toRightDegreeReductionProfile) :=
    section96GridInnerDecEnvelope_nonneg (theorem14DeltaEnvelopeConstant_nonneg family)
      (le_of_lt (theorem14ProfileTUpper_pos _))
  have hCA : 0 ≤ section96GridAtomBudget (theorem14DeltaEnvelopeConstant family)
      (theorem14ProfileTUpper family.toRightDegreeReductionProfile) :=
    section96GridAtomBudget_nonneg (theorem14DeltaEnvelopeConstant_nonneg family)
      (le_of_lt (theorem14ProfileTUpper_pos _))
  have hcB : (0 : ℝ) ≤ Real.log ((32 * section96AbsorbBase ^ 2 : ℕ) : ℝ) := by
    apply Real.log_nonneg
    have : (1 : ℕ) ≤ 32 * section96AbsorbBase ^ 2 := by
      have := four_le_section96AbsorbBase; nlinarith [this]
    exact_mod_cast this
  have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog10 : (0 : ℝ) ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  have hCup : 0 < theorem14ProfileTUpper family.toRightDegreeReductionProfile :=
    theorem14ProfileTUpper_pos _
  have hlogCup : (0 : ℝ) ≤
      Real.log (theorem14ProfileTUpper family.toRightDegreeReductionProfile + 1) :=
    Real.log_nonneg (by linarith)
  have hKd : 0 ≤ theorem14DeltaEnvelopeConstant family :=
    theorem14DeltaEnvelopeConstant_nonneg family
  linarith

/-- Generic Nat sum-to-product: `x + y + z ≤ 4·(x·(y·z))` for `x, y, z ≥ 1`. -/
theorem theorem14_nat_add3_le_mul {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    x + y + z ≤ 4 * (x * (y * z)) := by
  have h1 : x ≤ x * (y * z) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
  have h2 : y ≤ x * (y * z) := by
    calc y ≤ y * z := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ x * (y * z) := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : z ≤ x * (y * z) := by
    calc z ≤ y * z := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ x * (y * z) := Nat.le_mul_of_pos_left _ (by omega)
  omega

set_option maxHeartbeats 1000000 in
/-- `log Q ≤ theorem14AlignedQLogConstantAt CA Kd IDE · LL` for `Q = section96AlignedQ` and any
scale `LL ≥ 1`, given the bounds `log q0 ≤ IDE·LL` on `q0 = D0/((k+1)·encDeg)` (`hq0`),
`log iD ≤ CA·LL` on the inner dimension (`hAid`) and `log Δc ≤ Kd·LL` on the `Δ`-choice
(`hlogΔc`). -/
theorem theorem14_log_alignedQ_scaled_le (family : BipartiteExpanderFamily) {α : ℝ}
    {n k DeltaMin : ℕ} {Kd IDE CA LL : ℝ} (hLL1 : 1 ≤ LL)
    (hΔc1 : 1 ≤ section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin)
    (hlogΔc : Real.log
        ((section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin : ℕ) : ℝ) ≤
      Kd * LL)
    (hq0 : Real.log ((section96AlignedD0 family.toRightDegreeReductionProfile α n k DeltaMin /
        ((k + 1) * section96AlignedGridEncDeg α n) : ℕ) : ℝ) ≤
      IDE * LL)
    (hAid : Real.log ((section96AlignedInnerDim α n k : ℕ) : ℝ) ≤
      CA * LL) :
    Real.log ((section96AlignedQ family.toRightDegreeReductionProfile α n k DeltaMin : ℕ) : ℝ) ≤
      theorem14AlignedQLogConstantAt family CA Kd IDE * LL := by
  set Cup := theorem14ProfileTUpper family.toRightDegreeReductionProfile with hCupdef
  set q0 := section96AlignedD0 family.toRightDegreeReductionProfile α n k DeltaMin /
      ((k + 1) * section96AlignedGridEncDeg α n) with hq0def
  set iD := section96AlignedInnerDim α n k with hiDdef
  set q1 := (32 * section96AbsorbBase ^ 2 * iD) ^ 8 with hq1def
  set TΔ := family.toRightDegreeReductionProfile.T
      (section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin) with hTdef
  set Δc := section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin with hΔcdef
  have hCup0 : 0 < Cup := theorem14ProfileTUpper_pos _
  have hq0one : 1 ≤ q0 :=
    one_le_section96AlignedQ0 family.toRightDegreeReductionProfile α n k DeltaMin
  have hB2pos : 0 < 32 * section96AbsorbBase ^ 2 * iD :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos section96AbsorbBase_pos 2))
      (lt_of_lt_of_le one_pos (one_le_section96AlignedInnerDim α n k))
  have hq1one : 1 ≤ q1 := Nat.one_le_pow _ _ hB2pos
  -- Nat bound: Q ≤ 4·((q0+1)·(q1·(2T+8)))
  have hQle : section96AlignedQ family.toRightDegreeReductionProfile α n k DeltaMin ≤
      4 * ((q0 + 1) * (q1 * (2 * TΔ + 8))) := by
    rw [section96AlignedQ_eq, ← hiDdef, ← hq0def, ← hΔcdef, ← hTdef, ← hq1def]
    exact le_trans (by omega)
      (theorem14_nat_add3_le_mul (by omega) hq1one (by omega))
  have hQ1 : 1 ≤ section96AlignedQ family.toRightDegreeReductionProfile α n k DeltaMin :=
    one_le_section96AlignedQ family.toRightDegreeReductionProfile α n k DeltaMin
  have hQR : (0 : ℝ) < ((section96AlignedQ family.toRightDegreeReductionProfile α n k
      DeltaMin : ℕ) : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hQ1
  have hq0R : (0 : ℝ) < ((q0 : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hq0one
  have hq0sR : (0 : ℝ) < ((q0 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos q0
  have hq1R : (0 : ℝ) < ((q1 : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hq1one
  have hzR : (0 : ℝ) < ((2 * TΔ + 8 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 2 * TΔ + 8)
  have hiDR : (0 : ℝ) < ((iD : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (one_le_section96AlignedInnerDim α n k)
  have hBR : (0 : ℝ) < ((32 * section96AbsorbBase ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by norm_num : 0 < (32:ℕ)) (pow_pos section96AbsorbBase_pos 2)
  -- log of the product bound
  have hlogQ : Real.log ((section96AlignedQ family.toRightDegreeReductionProfile α n k
        DeltaMin : ℕ) : ℝ) ≤
      Real.log ((4 * ((q0 + 1) * (q1 * (2 * TΔ + 8))) : ℕ) : ℝ) :=
    Real.log_le_log hQR (by exact_mod_cast hQle)
  have hsplitcast : ((4 * ((q0 + 1) * (q1 * (2 * TΔ + 8))) : ℕ) : ℝ) =
      (4 : ℝ) * (((q0 + 1 : ℕ) : ℝ) * (((q1 : ℕ) : ℝ) * ((2 * TΔ + 8 : ℕ) : ℝ))) := by
    push_cast; ring
  have hsplit : Real.log ((4 * ((q0 + 1) * (q1 * (2 * TΔ + 8))) : ℕ) : ℝ) =
      Real.log 4 + Real.log ((q0 + 1 : ℕ) : ℝ) + Real.log ((q1 : ℕ) : ℝ)
        + Real.log ((2 * TΔ + 8 : ℕ) : ℝ) := by
    rw [hsplitcast, Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (ne_of_gt hq0sR) (by positivity),
      Real.log_mul (ne_of_gt hq1R) (ne_of_gt hzR)]
    ring
  -- first factor: log(q0+1) ≤ log 2 + IDE·LL
  have hq0succ : Real.log ((q0 + 1 : ℕ) : ℝ) ≤ Real.log 2 + IDE * LL := by
    have h2q : ((q0 + 1 : ℕ) : ℝ) ≤ 2 * ((q0 : ℕ) : ℝ) := by
      have : q0 + 1 ≤ 2 * q0 := by omega
      exact_mod_cast this
    calc Real.log ((q0 + 1 : ℕ) : ℝ) ≤ Real.log (2 * ((q0 : ℕ) : ℝ)) :=
          Real.log_le_log hq0sR h2q
      _ = Real.log 2 + Real.log ((q0 : ℕ) : ℝ) :=
          Real.log_mul (by norm_num) (ne_of_gt hq0R)
      _ ≤ Real.log 2 + IDE * LL := by linarith [hq0]
  -- second factor: log q1 ≤ 8·log(32B²) + 8·(CA·LL)
  have hlogq1 : Real.log ((q1 : ℕ) : ℝ) ≤
      8 * Real.log ((32 * section96AbsorbBase ^ 2 : ℕ) : ℝ) + 8 * (CA * LL) := by
    have hcastq1 : ((q1 : ℕ) : ℝ) = (((32 * section96AbsorbBase ^ 2 * iD : ℕ) : ℝ)) ^ (8 : ℕ) := by
      rw [hq1def]; push_cast; ring
    have hfac : ((32 * section96AbsorbBase ^ 2 * iD : ℕ) : ℝ) =
        ((32 * section96AbsorbBase ^ 2 : ℕ) : ℝ) * ((iD : ℕ) : ℝ) := by push_cast; ring
    rw [hcastq1, Real.log_pow, hfac, Real.log_mul (ne_of_gt hBR) (ne_of_gt hiDR)]
    push_cast
    linarith [hAid]
  -- third factor: log(2T+8) ≤ log 10 + log(Cup+1) + Kd·LL
  have hTle : ((TΔ : ℕ) : ℝ) ≤ Cup * ((Δc : ℕ) : ℝ) :=
    theorem14ProfileT_le_upper_mul _ hΔc1
  have hΔcR : (1 : ℝ) ≤ ((Δc : ℕ) : ℝ) := by exact_mod_cast hΔc1
  have hzle : ((2 * TΔ + 8 : ℕ) : ℝ) ≤ 10 * (Cup + 1) * ((Δc : ℕ) : ℝ) := by
    push_cast
    nlinarith [hTle, hΔcR, hCup0]
  have hlogz : Real.log ((2 * TΔ + 8 : ℕ) : ℝ) ≤
      Real.log 10 + Real.log (Cup + 1) + Kd * LL := by
    have hCup1ne : (Cup + 1 : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have hΔcne : ((Δc : ℕ) : ℝ) ≠ 0 := ne_of_gt (by linarith)
    calc Real.log ((2 * TΔ + 8 : ℕ) : ℝ) ≤ Real.log (10 * (Cup + 1) * ((Δc : ℕ) : ℝ)) :=
          Real.log_le_log hzR hzle
      _ = Real.log 10 + Real.log (Cup + 1) + Real.log ((Δc : ℕ) : ℝ) := by
          rw [Real.log_mul (ne_of_gt (mul_pos (by norm_num) (by linarith : (0:ℝ) < Cup + 1)))
            hΔcne, Real.log_mul (by norm_num) hCup1ne]
      _ ≤ Real.log 10 + Real.log (Cup + 1) + Kd * LL := by linarith [hlogΔc]
  have hsum : Real.log ((section96AlignedQ family.toRightDegreeReductionProfile α n k
        DeltaMin : ℕ) : ℝ) ≤
      Real.log 4 + (Real.log 2 + IDE * LL)
        + (8 * Real.log ((32 * section96AbsorbBase ^ 2 : ℕ) : ℝ) + 8 * (CA * LL))
        + (Real.log 10 + Real.log (Cup + 1) + Kd * LL) := by
    rw [hsplit] at hlogQ
    linarith [hq0succ, hlogq1, hlogz]
  -- fold the additive constants via LL ≥ 1
  have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog10 : (0 : ℝ) ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  have hcB : (0 : ℝ) ≤ Real.log ((32 * section96AbsorbBase ^ 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
      (Nat.mul_pos (by norm_num) (pow_pos section96AbsorbBase_pos 2))))
  have hlogCup : (0 : ℝ) ≤ Real.log (Cup + 1) := Real.log_nonneg (by linarith)
  have e1 : 0 ≤ Real.log 4 * (LL - 1) := mul_nonneg hlog4 (by linarith)
  have e2 : 0 ≤ Real.log 2 * (LL - 1) := mul_nonneg hlog2 (by linarith)
  have e3 : 0 ≤ Real.log ((32 * section96AbsorbBase ^ 2 : ℕ) : ℝ) * (LL - 1) :=
    mul_nonneg hcB (by linarith)
  have e4 : 0 ≤ Real.log 10 * (LL - 1) := mul_nonneg hlog10 (by linarith)
  have e5 : 0 ≤ Real.log (Cup + 1) * (LL - 1) := mul_nonneg hlogCup (by linarith)
  have hQCdef : theorem14AlignedQLogConstantAt family CA Kd IDE =
      Real.log 4 + Real.log 2 + IDE + 8 * Real.log ((32 * section96AbsorbBase ^ 2 : ℕ) : ℝ)
        + 8 * CA + Real.log 10 + Real.log (Cup + 1) + Kd := rfl
  rw [hQCdef]
  nlinarith [hsum, e1, e2, e3, e4, e5]



/-- The `S := loglog n` instance of `theorem14_log_alignedQ_scaled_le`. -/
theorem theorem14_log_alignedQ_le (family : BipartiteExpanderFamily) {α : ℝ}
    {n k DeltaMin : ℕ}
    (hn16 : 16 ≤ n)
    (hΔc1 : 1 ≤ section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin)
    (hlogΔc : Real.log
        ((section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin : ℕ) : ℝ) ≤
      theorem14DeltaEnvelopeConstant family * Real.log (Real.log (n : ℝ)))
    (hq0 : Real.log ((section96AlignedD0 family.toRightDegreeReductionProfile α n k DeltaMin /
        ((k + 1) * section96AlignedGridEncDeg α n) : ℕ) : ℝ) ≤
      section96GridInnerDecEnvelope (theorem14DeltaEnvelopeConstant family)
          (theorem14ProfileTUpper family.toRightDegreeReductionProfile)
        * Real.log (Real.log (n : ℝ)))
    (hAid : Real.log ((section96AlignedInnerDim α n k : ℕ) : ℝ) ≤
      section96GridAtomBudget (theorem14DeltaEnvelopeConstant family)
          (theorem14ProfileTUpper family.toRightDegreeReductionProfile)
        * Real.log (Real.log (n : ℝ))) :
    Real.log ((section96AlignedQ family.toRightDegreeReductionProfile α n k DeltaMin : ℕ) : ℝ) ≤
      theorem14AlignedQLogConstant family * Real.log (Real.log (n : ℝ)) :=
  theorem14_log_alignedQ_scaled_le family (section96_loglog_ge_one_nat hn16) hΔc1 hlogΔc hq0 hAid

/-- The coefficient of the bound on `log |𝕂|` at abstract constants: `ELS0` is the error-scale
coefficient, `Ca` the grid-atom budget and `Kd` the `Δ`-log coefficient, all at the caller's
scale `S`. `theorem14SubfieldEnvelopeConstant` is the Theorem 14 instance. -/
noncomputable def theorem14SubfieldEnvelopeConstantAt (family : BipartiteExpanderFamily)
    (ELS0 Ca Kd : ℝ) : ℝ :=
  (theorem14RightAlphabetConstant family
      + theorem14SubfieldMinLogConstant family.toRightDegreeReductionProfile)
    * ELS0
  + 56 * (1 - Real.log (Real.log 2))
  + (4 * Real.log 2 + 8 * Real.log ((32 * section96AbsorbBase ^ 2 : ℕ) : ℝ))
  -- the `4C²` term of the aligned bound (`2·log 2` from the `+2`, `log 4`, `2·log C`)
  + (2 * Real.log 2 + Real.log 4 + 2 * theorem14AlignedCLogEnvelopeAt family ELS0 Ca Kd)
  -- the `p²·⌈(1/ε)^1574⌉` term (`2·log 2` from the `+2`; `2·log p` and the `1574`-power budget)
  + (2 * Real.log 2
      + (2 * theorem14RightAlphabetConstant family
          + theorem14LogBudgetConstant 1 ((1574 : ℕ) : ℝ))
        * ELS0)

/-- The fact-3 coefficient `KK` (`log |𝕂| ≤ KK·loglog n`): the Theorem 14 instance of
`theorem14SubfieldEnvelopeConstantAt`. -/
noncomputable def theorem14SubfieldEnvelopeConstant (family : BipartiteExpanderFamily) : ℝ :=
  theorem14SubfieldEnvelopeConstantAt family
    (theorem14ErrorLogToLoglogConstant family)
    (section96GridAtomBudget (theorem14DeltaEnvelopeConstant family)
      (theorem14ProfileTUpper family.toRightDegreeReductionProfile))
    (theorem14DeltaEnvelopeConstant family)

theorem theorem14SubfieldEnvelopeConstant_nonneg (family : BipartiteExpanderFamily) :
    0 ≤ theorem14SubfieldEnvelopeConstant family := by
  unfold theorem14SubfieldEnvelopeConstant theorem14SubfieldEnvelopeConstantAt
  have hRAC : 0 < theorem14RightAlphabetConstant family :=
    theorem14RightAlphabetConstant_pos family
  have hSMC : 0 ≤ theorem14SubfieldMinLogConstant family.toRightDegreeReductionProfile :=
    theorem14SubfieldMinLogConstant_nonneg _
  have hELSLC : 0 < theorem14ErrorLogToLoglogConstant family :=
    theorem14ErrorLogToLoglogConstant_pos family
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2lt1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hloglog2neg : Real.log (Real.log 2) < 0 := Real.log_neg hlog2pos hlog2lt1
  have hcB : (0 : ℝ) ≤ Real.log ((32 * section96AbsorbBase ^ 2 : ℕ) : ℝ) := by
    apply Real.log_nonneg
    have : (1 : ℕ) ≤ 32 * section96AbsorbBase ^ 2 := by
      have := four_le_section96AbsorbBase; nlinarith [this]
    exact_mod_cast this
  have hprod : 0 ≤ (theorem14RightAlphabetConstant family
      + theorem14SubfieldMinLogConstant family.toRightDegreeReductionProfile)
    * theorem14ErrorLogToLoglogConstant family := by positivity
  have hCLog : (0 : ℝ) ≤ theorem14AlignedCLogEnvelopeAt family
      (theorem14ErrorLogToLoglogConstant family)
      (section96GridAtomBudget (theorem14DeltaEnvelopeConstant family)
        (theorem14ProfileTUpper family.toRightDegreeReductionProfile))
      (theorem14DeltaEnvelopeConstant family) := theorem14AlignedCLogEnvelope_nonneg family
  have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hLBC : 0 ≤ theorem14LogBudgetConstant 1 ((1574 : ℕ) : ℝ) :=
    theorem14LogBudgetConstant_nonneg le_rfl (by positivity)
  have hprod2 : 0 ≤ (2 * theorem14RightAlphabetConstant family
      + theorem14LogBudgetConstant 1 ((1574 : ℕ) : ℝ))
    * theorem14ErrorLogToLoglogConstant family := by positivity
  nlinarith [hprod, hloglog2neg, hlog2pos, hcB, hCLog, hlog4, hLBC, hprod2]

/-- The coefficient `M = theorem14CapCeilLogBudget · ELS0 + 30·KK + 10·QC` of the scale in the
bound on `log (capCeil · (|𝕂|³·Q)^10)`, where `KK` and `QC` are the `log |𝕂|` and `log Q`
coefficients at the abstract scale coefficients `ELS0` and `Kd`. -/
noncomputable def theorem14AlignedRegimeConstantAt (family : BipartiteExpanderFamily)
    (ELS0 Kd : ℝ) : ℝ :=
  theorem14CapCeilLogBudget family * ELS0
    + 30 * theorem14SubfieldEnvelopeConstantAt family ELS0
        (section96GridAtomBudget Kd (theorem14ProfileTUpper family.toRightDegreeReductionProfile))
        Kd
    + 10 * theorem14AlignedQLogConstantAt family
        (section96GridAtomBudget Kd (theorem14ProfileTUpper family.toRightDegreeReductionProfile))
        Kd
        (section96GridInnerDecEnvelope Kd
          (theorem14ProfileTUpper family.toRightDegreeReductionProfile))

theorem theorem14AlignedRegimeConstantAt_nonneg (family : BipartiteExpanderFamily)
    {ELS0 Kd : ℝ} (hELS0 : 0 ≤ ELS0) (hKd : 0 ≤ Kd) :
    0 ≤ theorem14AlignedRegimeConstantAt family ELS0 Kd := by
  have hCup : 0 ≤ theorem14ProfileTUpper family.toRightDegreeReductionProfile :=
    le_of_lt (theorem14ProfileTUpper_pos _)
  have hCa : 0 ≤ section96GridAtomBudget Kd
      (theorem14ProfileTUpper family.toRightDegreeReductionProfile) :=
    section96GridAtomBudget_nonneg hKd hCup
  have hIDE : 0 ≤ section96GridInnerDecEnvelope Kd
      (theorem14ProfileTUpper family.toRightDegreeReductionProfile) :=
    section96GridInnerDecEnvelope_nonneg hKd hCup
  have hRAC : 0 < theorem14RightAlphabetConstant family :=
    theorem14RightAlphabetConstant_pos family
  have hSMC : 0 ≤ theorem14SubfieldMinLogConstant family.toRightDegreeReductionProfile :=
    theorem14SubfieldMinLogConstant_nonneg _
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2lt1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hloglog2neg : Real.log (Real.log 2) < 0 := Real.log_neg hlog2pos hlog2lt1
  have hcB : (0 : ℝ) ≤ Real.log ((32 * section96AbsorbBase ^ 2 : ℕ) : ℝ) := by
    apply Real.log_nonneg
    have : (1 : ℕ) ≤ 32 * section96AbsorbBase ^ 2 := by
      have := four_le_section96AbsorbBase; nlinarith [this]
    exact_mod_cast this
  have hCLog : 0 ≤ theorem14AlignedCLogEnvelopeAt family ELS0
      (section96GridAtomBudget Kd (theorem14ProfileTUpper family.toRightDegreeReductionProfile))
      Kd := by
    unfold theorem14AlignedCLogEnvelopeAt
    have hFS := section96FieldScaleLogConstant_nonneg
    exact le_trans (by linarith) (le_max_left _ _)
  have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlog10 : (0 : ℝ) ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  have hlogCup : (0 : ℝ) ≤ Real.log (theorem14ProfileTUpper
      family.toRightDegreeReductionProfile + 1) := Real.log_nonneg (by linarith)
  have hCap : 0 ≤ theorem14CapCeilLogBudget family := theorem14CapCeilLogBudget_nonneg family
  have hLBC : 0 ≤ theorem14LogBudgetConstant 1 ((1574 : ℕ) : ℝ) :=
    theorem14LogBudgetConstant_nonneg le_rfl (by positivity)
  unfold theorem14AlignedRegimeConstantAt theorem14SubfieldEnvelopeConstantAt
    theorem14AlignedQLogConstantAt
  have hprod : 0 ≤ (theorem14RightAlphabetConstant family
      + theorem14SubfieldMinLogConstant family.toRightDegreeReductionProfile) * ELS0 := by
    positivity
  have hprod2 : 0 ≤ (2 * theorem14RightAlphabetConstant family
      + theorem14LogBudgetConstant 1 ((1574 : ℕ) : ℝ)) * ELS0 := by positivity
  have hCapELS : 0 ≤ theorem14CapCeilLogBudget family * ELS0 := mul_nonneg hCap hELS0
  linarith

/-- The regime coefficient `M` of `theorem14AlignedN0`: the Theorem 14 instance of
`theorem14AlignedRegimeConstantAt`. -/
noncomputable def theorem14AlignedRegimeConstant (family : BipartiteExpanderFamily) : ℝ :=
  theorem14AlignedRegimeConstantAt family (theorem14ErrorLogToLoglogConstant family)
    (theorem14DeltaEnvelopeConstant family)

theorem theorem14AlignedRegimeConstant_nonneg (family : BipartiteExpanderFamily) :
    0 ≤ theorem14AlignedRegimeConstant family :=
  theorem14AlignedRegimeConstantAt_nonneg family
    (le_of_lt (theorem14ErrorLogToLoglogConstant_pos family))
    (theorem14DeltaEnvelopeConstant_nonneg family)

/-- The large-`n` threshold at scale `(log n)^Bs` (the low-error regime of Theorem 5): for `n`
beyond it, both `M·(log n)^Bs + log 2 ≤ (logb 2 n)^α·log 2` (`section96_regime_logPow_le`) and
`loglog n ≤ (log n)^Bs` (`theorem14lr_const_loglog_le_rpow_log` at `C = 1`) hold. -/
noncomputable def theorem14AlignedN0At (family : BipartiteExpanderFamily)
    (ELS0 Kd Bs : ℝ) : ℕ :=
  section96ScaledRegimeThreshold (theorem14AlignedRegimeConstantAt family ELS0 Kd)
    (theorem14GridAlpha family) Bs

theorem theorem14AlignedN0At_ge_65536 (family : BipartiteExpanderFamily) (ELS0 Kd Bs : ℝ) :
    65536 ≤ theorem14AlignedN0At family ELS0 Kd Bs :=
  section96ScaledRegimeThreshold_ge_65536 _ _ _

/-- The Theorem 14 threshold `n₀` (the paper's "for sufficiently large `n`"), explicitly
`max 65536 ⌈exp((max 2 (4(M+1)/(α·log 2)))^{2/α})⌉` at `M = theorem14AlignedRegimeConstant` and
`α = theorem14GridAlpha`. For `n ≥ n₀` the comparison `capCeil·innerDec^10 ≤ C·(D0+1)` holds
(`M·loglog n + log 2 ≤ (logb 2 n)^α·log 2`, `section96_regime_loglog_le`). -/
noncomputable def theorem14AlignedN0 (family : BipartiteExpanderFamily) : ℕ :=
  section96RegimeThreshold (theorem14AlignedRegimeConstant family) (theorem14GridAlpha family)

theorem theorem14AlignedN0_eq (family : BipartiteExpanderFamily) :
    theorem14AlignedN0 family =
      section96RegimeThreshold (theorem14AlignedRegimeConstant family)
        (theorem14GridAlpha family) := rfl

theorem theorem14AlignedN0_ge_65536 (family : BipartiteExpanderFamily) :
    65536 ≤ theorem14AlignedN0 family :=
  section96RegimeThreshold_ge_65536 _ _

/-- The §9.6 outer-RMRR base constant `max (64^(1/16)) (Ct^(-(1-α)/4))`. It is by definition the
local constant `outerRMRRConstT14` of the proof of `theorem14InstanceData_of_chain`, so
`theorem14FieldEnvelopeConstant` matches the fact-2 bound proved there. -/
noncomputable def theorem14OuterRMRRConstantBase (family : BipartiteExpanderFamily) : ℝ :=
  max (Real.rpow 64 (1 / 16))
    (Real.rpow (Classical.choose family.toRightDegreeReductionProfile.T_theta_linear)
      (-((1 - family.toRightDegreeReductionProfile.alpha) / 4)))

/-- The fact-2 coefficient `KF = 3·KK + max C₁ (max C₂ C₃)`, where
`KK = theorem14SubfieldEnvelopeConstant`, `C₁ = section96GridFieldAEnvelope` (the coefficient of
the §9.6 grid field bound), `C₂ = theorem14FieldBudgetEnvelopeConstant_abstract` (the 16-term
`fieldBudgetT14` envelope, at the family's §9.6 atom and scale constants), and
`C₃ = theorem14AlignedFieldTargetScaleConstant` (the aligned `fieldTarget` term `C·(D0+1)+2`).
This is the `KF` of `theorem14_sizeCore`. -/
noncomputable def theorem14FieldEnvelopeConstant (family : BipartiteExpanderFamily) : ℝ :=
  3 * theorem14SubfieldEnvelopeConstant family
    + max
        (section96GridFieldAEnvelope (theorem14DeltaEnvelopeConstant family)
          (theorem14ProfileTUpper family.toRightDegreeReductionProfile))
        (max
          (theorem14FieldBudgetEnvelopeConstant_abstract
            (theorem14ErrorLogToLoglogConstant family)
            (section96GridDecodeEnvelope (theorem14DeltaEnvelopeConstant family)
              (theorem14ProfileTUpper family.toRightDegreeReductionProfile))
            (section96GridInnerDecEnvelope (theorem14DeltaEnvelopeConstant family)
              (theorem14ProfileTUpper family.toRightDegreeReductionProfile))
            (theorem14DeltaEnvelopeConstant family)
            (2 * (1 - Real.log (Real.log 2)))
            (theorem14ProfileTUpper family.toRightDegreeReductionProfile)
            (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile)
            (Real.rpow (theorem14OuterRMRRConstantBase family) ((1 : ℝ) / 787))
            (Real.rpow (2 * theorem14OuterRMRRConstantBase family) ((1 : ℝ) / 787))
            (Real.rpow (theorem14OuterRMRRConstantBase family) ((1 : ℝ) / 25971))
            (Real.rpow (2 * theorem14OuterRMRRConstantBase family) ((1 : ℝ) / 25971))
            (Real.rpow (theorem14OuterTargetScaleConstant : ℝ) ((1 : ℝ) / 787))
            (Real.rpow 8 ((1 : ℝ) / 25971)))
          (theorem14AlignedFieldTargetScaleConstant family))

theorem theorem14FieldEnvelopeConstant_nonneg (family : BipartiteExpanderFamily) :
    0 ≤ theorem14FieldEnvelopeConstant family := by
  unfold theorem14FieldEnvelopeConstant
  have hKK : 0 ≤ theorem14SubfieldEnvelopeConstant family :=
    theorem14SubfieldEnvelopeConstant_nonneg family
  have hC3 : 0 ≤ theorem14AlignedFieldTargetScaleConstant family :=
    theorem14AlignedFieldTargetScaleConstant_nonneg family
  refine add_nonneg (by linarith) (le_trans hC3 ?_)
  exact le_max_of_le_right (le_max_right _ _)

/-- `3·KK + max C₁ C₃ ≤ KF` (with `C₁ = section96GridFieldAEnvelope` and
`C₃ = theorem14AlignedFieldTargetScaleConstant`), the form produced by
`theorem14_fact2_combine`. -/
theorem theorem14FieldEnvelopeConstant_ge_aligned (family : BipartiteExpanderFamily) :
    3 * theorem14SubfieldEnvelopeConstant family
      + max
          (section96GridFieldAEnvelope (theorem14DeltaEnvelopeConstant family)
            (theorem14ProfileTUpper family.toRightDegreeReductionProfile))
          (theorem14AlignedFieldTargetScaleConstant family)
      ≤ theorem14FieldEnvelopeConstant family := by
  unfold theorem14FieldEnvelopeConstant
  have h := max_le_max (le_refl (section96GridFieldAEnvelope
      (theorem14DeltaEnvelopeConstant family)
      (theorem14ProfileTUpper family.toRightDegreeReductionProfile)))
    (le_max_right
      (theorem14FieldBudgetEnvelopeConstant_abstract
        (theorem14ErrorLogToLoglogConstant family)
        (section96GridDecodeEnvelope (theorem14DeltaEnvelopeConstant family)
          (theorem14ProfileTUpper family.toRightDegreeReductionProfile))
        (section96GridInnerDecEnvelope (theorem14DeltaEnvelopeConstant family)
          (theorem14ProfileTUpper family.toRightDegreeReductionProfile))
        (theorem14DeltaEnvelopeConstant family)
        (2 * (1 - Real.log (Real.log 2)))
        (theorem14ProfileTUpper family.toRightDegreeReductionProfile)
        (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile)
        (Real.rpow (theorem14OuterRMRRConstantBase family) ((1 : ℝ) / 787))
        (Real.rpow (2 * theorem14OuterRMRRConstantBase family) ((1 : ℝ) / 787))
        (Real.rpow (theorem14OuterRMRRConstantBase family) ((1 : ℝ) / 25971))
        (Real.rpow (2 * theorem14OuterRMRRConstantBase family) ((1 : ℝ) / 25971))
        (Real.rpow (theorem14OuterTargetScaleConstant : ℝ) ((1 : ℝ) / 787))
        (Real.rpow 8 ((1 : ℝ) / 25971)))
      (theorem14AlignedFieldTargetScaleConstant family))
  linarith

/-- `3·KK + max C₁ C₂ ≤ KF` (with `C₂ = theorem14FieldBudgetEnvelopeConstant_abstract`). -/
theorem theorem14FieldEnvelopeConstant_ge_budget (family : BipartiteExpanderFamily) :
    3 * theorem14SubfieldEnvelopeConstant family
      + max
          (section96GridFieldAEnvelope (theorem14DeltaEnvelopeConstant family)
            (theorem14ProfileTUpper family.toRightDegreeReductionProfile))
          (theorem14FieldBudgetEnvelopeConstant_abstract
            (theorem14ErrorLogToLoglogConstant family)
            (section96GridDecodeEnvelope (theorem14DeltaEnvelopeConstant family)
              (theorem14ProfileTUpper family.toRightDegreeReductionProfile))
            (section96GridInnerDecEnvelope (theorem14DeltaEnvelopeConstant family)
              (theorem14ProfileTUpper family.toRightDegreeReductionProfile))
            (theorem14DeltaEnvelopeConstant family)
            (2 * (1 - Real.log (Real.log 2)))
            (theorem14ProfileTUpper family.toRightDegreeReductionProfile)
            (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile)
            (Real.rpow (theorem14OuterRMRRConstantBase family) ((1 : ℝ) / 787))
            (Real.rpow (2 * theorem14OuterRMRRConstantBase family) ((1 : ℝ) / 787))
            (Real.rpow (theorem14OuterRMRRConstantBase family) ((1 : ℝ) / 25971))
            (Real.rpow (2 * theorem14OuterRMRRConstantBase family) ((1 : ℝ) / 25971))
            (Real.rpow (theorem14OuterTargetScaleConstant : ℝ) ((1 : ℝ) / 787))
            (Real.rpow 8 ((1 : ℝ) / 25971)))
      ≤ theorem14FieldEnvelopeConstant family := by
  unfold theorem14FieldEnvelopeConstant
  have h := max_le_max (le_refl (section96GridFieldAEnvelope
      (theorem14DeltaEnvelopeConstant family)
      (theorem14ProfileTUpper family.toRightDegreeReductionProfile)))
    (le_max_left
      (theorem14FieldBudgetEnvelopeConstant_abstract
        (theorem14ErrorLogToLoglogConstant family)
        (section96GridDecodeEnvelope (theorem14DeltaEnvelopeConstant family)
          (theorem14ProfileTUpper family.toRightDegreeReductionProfile))
        (section96GridInnerDecEnvelope (theorem14DeltaEnvelopeConstant family)
          (theorem14ProfileTUpper family.toRightDegreeReductionProfile))
        (theorem14DeltaEnvelopeConstant family)
        (2 * (1 - Real.log (Real.log 2)))
        (theorem14ProfileTUpper family.toRightDegreeReductionProfile)
        (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile)
        (Real.rpow (theorem14OuterRMRRConstantBase family) ((1 : ℝ) / 787))
        (Real.rpow (2 * theorem14OuterRMRRConstantBase family) ((1 : ℝ) / 787))
        (Real.rpow (theorem14OuterRMRRConstantBase family) ((1 : ℝ) / 25971))
        (Real.rpow (2 * theorem14OuterRMRRConstantBase family) ((1 : ℝ) / 25971))
        (Real.rpow (theorem14OuterTargetScaleConstant : ℝ) ((1 : ℝ) / 787))
        (Real.rpow 8 ((1 : ℝ) / 25971)))
      (theorem14AlignedFieldTargetScaleConstant family))
  linarith

/-- The coefficient `Kw` of fact 6, `w ≤ Kw·loglog n`, for the §9.3-output target dimension. The
§9.2 power-reduction value `w = 4·⌈log₂((k+T(Δ)+1)·4b+1)⌉` is at most
`(8 + 8·(grid atom budget)/log 2)·loglog n` (`theorem14_powerReductionDim_loglog_le`), with the
grid atom budget at `Kd = theorem14DeltaEnvelopeConstant` and `Cupper = theorem14ProfileTUpper`.
The extra summand `Cκ+1000` keeps `Kw ≥ Cκ+1000`; a larger `Kw` only weakens fact 6. -/
noncomputable def theorem14TargetDimEnvelopeConstant (family : BipartiteExpanderFamily) : ℝ :=
  (theorem14GridCkappa family + 1000)
    + (8 + 8 * section96GridAtomBudget (theorem14DeltaEnvelopeConstant family)
        (theorem14ProfileTUpper family.toRightDegreeReductionProfile) / Real.log 2)

theorem theorem14TargetDimEnvelopeConstant_nonneg (family : BipartiteExpanderFamily) :
    0 ≤ theorem14TargetDimEnvelopeConstant family := by
  unfold theorem14TargetDimEnvelopeConstant
  have hCk : 0 < theorem14GridCkappa family := theorem14GridCkappa_pos family
  have hAB : 0 ≤ section96GridAtomBudget (theorem14DeltaEnvelopeConstant family)
      (theorem14ProfileTUpper family.toRightDegreeReductionProfile) :=
    section96GridAtomBudget_nonneg (theorem14DeltaEnvelopeConstant_nonneg family)
      (le_of_lt (theorem14ProfileTUpper_pos _))
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have : (0 : ℝ) ≤ 8 * section96GridAtomBudget (theorem14DeltaEnvelopeConstant family)
      (theorem14ProfileTUpper family.toRightDegreeReductionProfile) / Real.log 2 := by positivity
  linarith

/-- `Kw` dominates `8 + 8·atomBudget/log 2`. -/
theorem theorem14TargetDimEnvelopeConstant_ge (family : BipartiteExpanderFamily) :
    8 + 8 * section96GridAtomBudget (theorem14DeltaEnvelopeConstant family)
        (theorem14ProfileTUpper family.toRightDegreeReductionProfile) / Real.log 2
      ≤ theorem14TargetDimEnvelopeConstant family := by
  unfold theorem14TargetDimEnvelopeConstant
  have hCk : 0 < theorem14GridCkappa family := theorem14GridCkappa_pos family
  linarith

/-- The coefficient `K0` of fact 7, the `b0` budget
`T1 + m·(log|F| − log h) ≤ K0·(loglog n)²·(log n)^{1-α}`. The proof needs
`26 + 24·KK + 8·KF` (`KK = theorem14SubfieldEnvelopeConstant`,
`KF = theorem14FieldEnvelopeConstant`); `K0` adds `Cκ+1000` to this. -/
noncomputable def theorem14B0EnvelopeConstant (family : BipartiteExpanderFamily) : ℝ :=
  (theorem14GridCkappa family + 1000) + 26
    + 24 * theorem14SubfieldEnvelopeConstant family
    + 8 * theorem14FieldEnvelopeConstant family

theorem theorem14B0EnvelopeConstant_nonneg (family : BipartiteExpanderFamily) :
    0 ≤ theorem14B0EnvelopeConstant family := by
  unfold theorem14B0EnvelopeConstant
  have hCk : 0 < theorem14GridCkappa family := theorem14GridCkappa_pos family
  have hKK : 0 ≤ theorem14SubfieldEnvelopeConstant family :=
    theorem14SubfieldEnvelopeConstant_nonneg family
  have hF : 0 ≤ theorem14FieldEnvelopeConstant family :=
    theorem14FieldEnvelopeConstant_nonneg family
  linarith

/-- The fact-1 exponent `B1 = Q·α` (`Q = theorem14InnerArityExponent`,
`α = theorem14GridAlpha`), the `(log n)`-exponent in the bound
`cOuter ≈ T(Δ)^4·k ≤ Kc·(log n)^{Q·α}` on the §18 inner arity. The `b1` gate
`B1 + α = (Q+1)·α < 1` is `theorem14GridAlpha_innerArity`. -/
noncomputable def theorem14CapOuterExponent (family : BipartiteExpanderFamily) : ℝ :=
  theorem14InnerArityExponent family * theorem14GridAlpha family

theorem theorem14CapOuterExponent_nonneg (family : BipartiteExpanderFamily) :
    0 ≤ theorem14CapOuterExponent family := by
  unfold theorem14CapOuterExponent
  exact le_of_lt (mul_pos (theorem14InnerArityExponent_pos family) (theorem14GridAlpha_pos family))

theorem theorem14CapOuterExponent_sum (family : BipartiteExpanderFamily) :
    theorem14CapOuterExponent family + theorem14GridAlpha family < 1 := by
  have h := theorem14GridAlpha_innerArity family
  unfold theorem14CapOuterExponent
  nlinarith [h]

/-- The fact-1 constant `Kc` in `cOuter ≤ Kc·(log n)^{Q·α}`:
`Kc = Cup^4·e^{4Cδ}·(log 2)^{-α} + 6·theorem14GridInnerClogConstant α ((log 2)^{-α}) + 15`, with
`Cδ = P·(log 3 − α·log(log 2))` the additive constant in the bound on `log Δ`
(`P = theorem14Section96DeltaChoiceLogConstant`) and `Cup = theorem14ProfileTUpper`. The first
summand bounds the dominant inner-arity factor `T(Δ)^4·k` (`theorem14_innerArity_le_poly`); the
second bounds the §9.2 inner-dimension term `4b = section96GridInnerDim`. -/
noncomputable def theorem14CapOuterConstant (family : BipartiteExpanderFamily) : ℝ :=
  theorem14ProfileTUpper family.toRightDegreeReductionProfile ^ 4 *
        Real.exp (4 * (theorem14Section96DeltaChoiceLogConstant family.toRightDegreeReductionProfile
            (theorem14DeltaMinLogConstant family.toRightDegreeReductionProfile)
          * (Real.log 3 - theorem14GridAlpha family * Real.log (Real.log 2))))
      * (Real.log 2) ^ (-(theorem14GridAlpha family))
    + 6 * theorem14GridInnerClogConstant (theorem14GridAlpha family)
        ((Real.log 2) ^ (-(theorem14GridAlpha family)))
    + 15

theorem theorem14CapOuterConstant_nonneg (family : BipartiteExpanderFamily) :
    0 ≤ theorem14CapOuterConstant family := by
  unfold theorem14CapOuterConstant
  have hCup : 0 < theorem14ProfileTUpper family.toRightDegreeReductionProfile :=
    theorem14ProfileTUpper_pos _
  have hα0 : 0 < theorem14GridAlpha family := theorem14GridAlpha_pos family
  set Ck : ℝ := (Real.log 2) ^ (-(theorem14GridAlpha family)) with hCkdef
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hCk0 : 0 ≤ Ck := Real.rpow_nonneg hlog2pos.le _
  have hKB0 : 0 ≤ theorem14GridInnerClogConstant (theorem14GridAlpha family) Ck := by
    rw [theorem14GridInnerClogConstant]
    have hloglog2neg : Real.log (Real.log 2) < 0 :=
      Real.log_neg hlog2pos (by have := Real.log_two_lt_d9; linarith)
    have hlogCk1 : 0 ≤ Real.log (Ck + 1) := Real.log_nonneg (by linarith [hCk0])
    have hrp : (0 : ℝ) ≤ (Real.log 2) ^ (1 - theorem14GridAlpha family) :=
      Real.rpow_nonneg hlog2pos.le _
    have hCdα : 0 ≤ (2 * (1 - Real.log (Real.log 2)) + Real.log 2) / theorem14GridAlpha family := by
      apply div_nonneg _ hα0.le; nlinarith [hloglog2neg, hlog2pos]
    have hnum : 0 ≤ Real.log 2 + Real.log (Ck + 1)
        + (1 + (2 * (1 - Real.log (Real.log 2)) + Real.log 2) / theorem14GridAlpha family)
        + (Real.log 2) ^ (1 - theorem14GridAlpha family) := by
      linarith [hlog2pos, hlogCk1, hrp, hCdα]
    positivity
  positivity

/-- The coefficient `K5` of fact 8, the `b5` budget
`2·binom(w+e,w)·log|F| + log Δ ≤ K5·(loglog n)²·(log n)^{(Cκ+1)α}`, as assembled in
`theorem14_fact8_b5_combined`. The central binomial `2^{2w}` contributes the factor `2^{2·Dw}`,
where `Dw` is the additive constant in the bound `w ≤ Cw·α·loglog n + Dw`; the factor
`(KF/α + 1)` comes from `KF·loglog n + (log n)^α ≤ (KF/α+1)(log n)^α`; and `Kd` covers the
`log Δ` term. Here `Dw = 4 + (4/log 2)·(log 2 + log((log 2)^{-α} + Cup·e^{Cδ} + 1) + log KB)`
with `Cδ = P·(log 3 − α·log(log 2))`, `Cup = theorem14ProfileTUpper` and
`KB = theorem14GridInnerClogConstant α ((log 2)^{-α})`. -/
noncomputable def theorem14B5EnvelopeConstant (family : BipartiteExpanderFamily) : ℝ :=
  2 * ((2 : ℝ) ^ (2 * (4 + (4 / Real.log 2) *
        (Real.log 2
          + Real.log ((Real.log 2) ^ (-(theorem14GridAlpha family))
              + theorem14ProfileTUpper family.toRightDegreeReductionProfile
                * Real.exp (theorem14Section96DeltaChoiceLogConstant
                    family.toRightDegreeReductionProfile
                    (theorem14DeltaMinLogConstant family.toRightDegreeReductionProfile)
                  * (Real.log 3 - theorem14GridAlpha family * Real.log (Real.log 2)))
              + 1)
          + Real.log (theorem14GridInnerClogConstant (theorem14GridAlpha family)
              ((Real.log 2) ^ (-(theorem14GridAlpha family))))))))
      * (theorem14FieldEnvelopeConstant family / theorem14GridAlpha family + 1)
    + theorem14DeltaEnvelopeConstant family

theorem theorem14B5EnvelopeConstant_nonneg (family : BipartiteExpanderFamily) :
    0 ≤ theorem14B5EnvelopeConstant family := by
  unfold theorem14B5EnvelopeConstant
  have hα0 : 0 < theorem14GridAlpha family := theorem14GridAlpha_pos family
  have hF : 0 ≤ theorem14FieldEnvelopeConstant family :=
    theorem14FieldEnvelopeConstant_nonneg family
  have hd : 0 ≤ theorem14DeltaEnvelopeConstant family :=
    theorem14DeltaEnvelopeConstant_nonneg family
  positivity

end

end
end PCP.MRTwoQuery
