import PCP.MRTwoQuery.Theorem14.Trivial
import PCP.MRTwoQuery.Theorem14.AlignedSelector
import PCP.MRTwoQuery.Theorem14.Budgets
import PCP.MRTwoQuery.Theorem14.ChainDeltaMin
import PCP.MRTwoQuery.Theorem14.DeltaBudgets

/-!
# Theorem 14: the per-instance chain

The per-instance construction behind Theorem 14 of Moshkovitz–Raz, *Two Query PCP with
Sub-Constant Error*. For a tuple collection in the Theorem-14 parameter range,
`theorem14InstanceData_of_chain` runs the §9.6 aligned grid selector and the §9.5 balanced
construction, converts the resulting edge-reading algorithm into a binary bipartite LDRC with
Corollary 17, and proves its uniform bounds (soundness constant, list size, almost-linear size).

The file also proves the logarithmic envelopes these bounds use: `log(1/ε) ≤ C·loglog n` from the
range's error floor, the `log |𝕂|` envelope of the aligned subfield, and the asymptotic
comparison `capCeil · innerDec^{10} ≤ C·(D0+1)` for `n ≥ theorem14AlignedN0 family`.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

/-- Scalar core of size fact 5.  From `g ≤ b + 6`, the base change `b ≤ 2t` and the floor
`log 2 ≤ t`, the coefficient `C + 1000` (with `C ≥ 96`) absorbs the additive `6`:
`(C+1000)t - g ≥ (C-96)t + 1094t - 6 > 0` since `t ≥ log 2 > 0.69`.

Stated separately to keep this `nlinarith` call out of the main chain. -/
theorem theorem14_fact5_scalar {g b t C : ℝ}
    (hg : g ≤ b + 6) (hb : b ≤ 2 * t) (hlb : Real.log 2 ≤ t)
    (hlog2 : (0.6931471803 : ℝ) < Real.log 2) (hC : 96 ≤ C) :
    g ≤ (C + 1000) * t := by
  have ht : (0 : ℝ) ≤ t := by linarith
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C - 96) ht]

/-! ### The parameter range's error floor, used through exactly two facts

The floor `1/(log n)^α ≤ ε` enters the Theorem-14 chain only via the two lemmas below:
`1/ε ≤ (log n)^α` and, from it, the error-scale bound `log(1/ε) ≤ ELSLC · loglog n`.
All later bounds in this file (the aligned `|𝕂|` and capCeil envelopes, the Δ-log envelope, the
size facts) use the second bound, never the floor itself.  This is what lets the low-error regime of
Theorem 5 reuse the chain with a different error-scale bound
(`log(1/ε) ≤ (log 2)^{-Bs}·(log n)^Bs`, from `section96ScaledParameterRange`). -/

theorem theorem14_range_one_div_le_tupleScale {α : ℝ} {n k : ℕ} {ε : ℝ}
    (h : section96ParameterRange α n k ε) : 1 / ε ≤ section96TupleScale α n := by
  have hScale_pos : 0 < section96TupleScale α n := by
    have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h.2.1
    have hk_le : (k : ℝ) ≤ section96TupleScale α n := h.2.2.1
    linarith
  have hLB : section96ErrorLowerBound α n ≤ ε := h.2.2.2.2.1
  rw [section96ErrorLowerBound] at hLB
  rw [div_le_iff₀ hScale_pos] at hLB
  rw [div_le_iff₀ h.2.2.2.1]; linarith

/-- The error-scale bound `log(1/ε) ≤ C · loglog n`: the single consequence of the range's
error floor that the Theorem-14 chain uses. -/
theorem theorem14_range_errorLog_le_loglog (family : BipartiteExpanderFamily) {n k : ℕ} {ε : ℝ}
    (h : section96ParameterRange (theorem14GridAlpha family) n k ε) (hn16 : 16 ≤ n) :
    errorLogScale ε ≤
      theorem14ErrorLogToLoglogConstant family * Real.log (Real.log (n : ℝ)) := by
  unfold errorLogScale PCP.inverseErrorScale theorem14ErrorLogToLoglogConstant
  exact section96_errorLog_le_loglog (theorem14GridAlpha_pos family) hn16 h.2.2.2.1
    (theorem14_range_one_div_le_tupleScale h)

set_option maxHeartbeats 400000 in
/-- `log |𝕂| ≤ K·S` for the aligned subfield, at any scale `S` with `1 ≤ S`,
`loglog n ≤ S ≤ log n`.

`log|𝕂| ≤ log p + log(alignedSubfieldFloor + 2)` (`section96AlignedSubfieldCard_le`); the four
terms of the floor are bounded by (1) the aligned `log C` envelope (`theorem14_log_alignedC_le`,
for the term `4C²` coming from the window `hMD`), (2) for the term `p²·⌈(1/ε)^1574⌉`, the prime
cap `hlogp` and `theorem14_logNatSize_ceil_rpow_div_le_errorLogScale`, (3) the structural term
`section96GridSubfieldBound`, and (4) the requested budget (`hS1`/`hSubMin`; the proof of
Theorem 14 takes `subfieldBudgetOfGridDim := subfieldMinT14`).  Folding
`errorLogScale ε ≤ ELS0·S` and the bound on `log gridDim` yields the constant
`theorem14SubfieldEnvelopeConstantAt`. -/
theorem theorem14_logK_aligned_scaled_le
    (family : BipartiteExpanderFamily) {n k DeltaMin pmin : ℕ} {ε ELS0 Kd S : ℝ}
    (subfieldBudgetOfGridDim : ℕ → ℕ)
    (hn65536 : 65536 ≤ n) (hk1 : 1 ≤ k) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hScale1 : 1 ≤ S) (hLLS : Real.log (Real.log (n : ℝ)) ≤ S) (hSL : S ≤ Real.log (n : ℝ))
    (hKd0 : 0 ≤ Kd)
    (hErr : errorLogScale ε ≤ ELS0 * S)
    (hks : (k : ℝ) ≤ section96TupleScale (theorem14GridAlpha family) n)
    (hΔc1 : 1 ≤ section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin)
    (hlogDc : Real.log
        ((section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin : ℕ) : ℝ) ≤
      Kd * S)
    (hlogp : Real.log ((2 * max 1 pmin : ℕ) : ℝ) ≤
      theorem14RightAlphabetConstant family * errorLogScale ε)
    (hS1 : 1 ≤ subfieldBudgetOfGridDim (section96AlignedGridDim (theorem14GridAlpha family) n))
    (hSubMin : PCP.logNatSize
        (subfieldBudgetOfGridDim (section96AlignedGridDim (theorem14GridAlpha family) n)) ≤
      theorem14SubfieldMinLogConstant family.toRightDegreeReductionProfile * errorLogScale ε
        + 2 * Real.log
            ((section96AlignedGridDim (theorem14GridAlpha family) n ^ 10 : ℕ) : ℝ)) :
    Real.log ((section96AlignedSubfieldCard family.toRightDegreeReductionProfile
        (theorem14GridAlpha family) n k DeltaMin pmin ε
        (theorem14FieldBudgetScale family ε k) subfieldBudgetOfGridDim : ℕ) : ℝ) ≤
      theorem14SubfieldEnvelopeConstantAt family ELS0
        (section96GridAtomBudget Kd
        (theorem14ProfileTUpper family.toRightDegreeReductionProfile)) Kd * S := by
  classical
  have hn16 : 16 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hα0 : 0 < theorem14GridAlpha family := theorem14GridAlpha_pos family
  have hα4 : theorem14GridAlpha family ≤ 1 / 4 := theorem14GridAlpha_le_quarter family
  have hLL1 : (1 : ℝ) ≤ S := hScale1
  -- ── §9.6 grid atoms at the aligned parameters ──
  have hgd1 : 1 ≤ section96AlignedGridDim (theorem14GridAlpha family) n :=
    le_trans (by norm_num) (section96AlignedGridDim_ge_five _ n)
  have hga2 : 2 ≤ section96AlignedGridAlpha (theorem14GridAlpha family) n :=
    two_le_section96AlignedGridAlpha _ n
  have hKd : 0 ≤ Kd := hKd0
  have hS0 : (0 : ℝ) ≤ S := le_trans zero_le_one hScale1
  have hCup0 : 0 < theorem14ProfileTUpper family.toRightDegreeReductionProfile :=
    theorem14ProfileTUpper_pos _
  have hk_logn : (k : ℝ) ≤ 2 * Real.log (n : ℝ) :=
    le_trans hks (section96_tupleScale_le_two_logn hn16 (le_trans hα4 (by norm_num)))
  have hTΔc := theorem14ProfileT_le_upper_mul family.toRightDegreeReductionProfile hΔc1
  have hGridDimBoundA := section96AlignedGridDim_le_real (theorem14GridAlpha family) n
    (lt_of_le_of_lt hα4 (by norm_num)) hn2
  have hGridAlphaLogBoundA := section96AlignedGridAlpha_logb_le (theorem14GridAlpha family)
    n hα0 hn2
  obtain ⟨hA1, -, hA3, -, hA5, -, -, -, hAgd⟩ := section96_grid_atoms_scaled
    (α := theorem14GridAlpha family) (n := n) (k := k)
    (j := k + family.toRightDegreeReductionProfile.T
      (section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin))
    (TΔ := family.toRightDegreeReductionProfile.T
      (section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin))
    (gridDim := section96AlignedGridDim (theorem14GridAlpha family) n)
    (gridAlpha := section96AlignedGridAlpha (theorem14GridAlpha family) n)
    (Δ := section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin)
    hn65536 hα0 hα4 hk1 hΔc1 hgd1 hga2 hKd (le_of_lt hCup0) rfl hk_logn hScale1 hLLS hSL
    hlogDc hTΔc hGridDimBoundA hGridAlphaLogBoundA
  rw [← section96AlignedInnerDim_eq_grid (theorem14GridAlpha family) n k] at hA5
  -- ── term (1): `4C²`, via the aligned `log C` envelope ──
  have hCaNN : (0 : ℝ) ≤ section96GridAtomBudget Kd
        (theorem14ProfileTUpper family.toRightDegreeReductionProfile) :=
    section96GridAtomBudget_nonneg hKd0 (le_of_lt hCup0)
  have hlogC := theorem14_log_alignedC_scaled_le family hε0 hε1 hScale1 hCaNN hk1 hΔc1 hErr
    hA1 hA3 hAgd hA5 hlogDc
  have hC1 : 1 ≤ section96AlignedC family.toRightDegreeReductionProfile
      (theorem14GridAlpha family) n k DeltaMin (theorem14FieldBudgetScale family ε k) :=
    one_le_section96AlignedC family.toRightDegreeReductionProfile
      (theorem14GridAlpha family) n k DeltaMin (theorem14FieldBudgetScale family ε k)
  have hCR : (0 : ℝ) < ((section96AlignedC family.toRightDegreeReductionProfile
      (theorem14GridAlpha family) n k DeltaMin
      (theorem14FieldBudgetScale family ε k) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hC1)
  have hbr1 : Real.log ((4 * section96AlignedC family.toRightDegreeReductionProfile
      (theorem14GridAlpha family) n k DeltaMin (theorem14FieldBudgetScale family ε k) ^ 2
      + 2 : ℕ) : ℝ) ≤
      2 * Real.log 2 + Real.log 4
        + 2 * (theorem14AlignedCLogEnvelopeAt family ELS0 (section96GridAtomBudget Kd
        (theorem14ProfileTUpper family.toRightDegreeReductionProfile)) Kd * S) := by
    have h4C1 : 1 ≤ 4 * section96AlignedC family.toRightDegreeReductionProfile
        (theorem14GridAlpha family) n k DeltaMin (theorem14FieldBudgetScale family ε k) ^ 2 :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by norm_num) (pow_ne_zero 2 (by omega)))
    have hpeel := section96_log_add_two_le_of_one_le h4C1
    have hexp : Real.log ((4 * section96AlignedC family.toRightDegreeReductionProfile
        (theorem14GridAlpha family) n k DeltaMin (theorem14FieldBudgetScale family ε k) ^ 2
        : ℕ) : ℝ) = Real.log 4
        + 2 * Real.log ((section96AlignedC family.toRightDegreeReductionProfile
            (theorem14GridAlpha family) n k DeltaMin
            (theorem14FieldBudgetScale family ε k) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by norm_num) (ne_of_gt (pow_pos hCR 2)),
        Real.log_pow]
      push_cast; ring
    rw [hexp] at hpeel
    linarith [hlogC]
  -- ── term (2): `p²·⌈(1/ε)^1574⌉` ──
  have hceil1 : 1 ≤ Nat.ceil (Real.rpow ((1 : ℝ) / ε) (1574 : ℕ)) := by
    rw [Nat.one_le_ceil_iff]
    exact Real.rpow_pos_of_pos (div_pos one_pos hε0) _
  have hhead : Real.log ((Nat.ceil (Real.rpow ((1 : ℝ) / ε) (1574 : ℕ)) : ℕ) : ℝ) ≤
      theorem14LogBudgetConstant 1 ((1574 : ℕ) : ℝ) * errorLogScale ε :=
    le_trans (logNatSize_nat_log_le hceil1)
      (theorem14_logNatSize_ceil_rpow_div_le_errorLogScale hε0 hε1 le_rfl (by positivity))
  have hbr2 : Real.log (((2 * max 1 pmin) ^ 2 *
      Nat.ceil (Real.rpow ((1 : ℝ) / ε) (1574 : ℕ)) + 2 : ℕ) : ℝ) ≤
      2 * Real.log 2 + 2 * (theorem14RightAlphabetConstant family * errorLogScale ε)
        + theorem14LogBudgetConstant 1 ((1574 : ℕ) : ℝ) * errorLogScale ε := by
    have hM1 : 1 ≤ (2 * max 1 pmin) ^ 2 *
        Nat.ceil (Real.rpow ((1 : ℝ) / ε) (1574 : ℕ)) :=
      Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (pow_ne_zero 2 (by omega)) (by omega))
    have hpeel := section96_log_add_two_le_of_one_le hM1
    have hpR : (0 : ℝ) < ((2 * max 1 pmin : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    have hceilR : (0 : ℝ) < ((Nat.ceil (Real.rpow ((1 : ℝ) / ε) (1574 : ℕ)) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    have hexp : Real.log (((2 * max 1 pmin) ^ 2 *
        Nat.ceil (Real.rpow ((1 : ℝ) / ε) (1574 : ℕ)) : ℕ) : ℝ)
        = 2 * Real.log ((2 * max 1 pmin : ℕ) : ℝ)
          + Real.log ((Nat.ceil (Real.rpow ((1 : ℝ) / ε) (1574 : ℕ)) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow,
        Real.log_mul (ne_of_gt (pow_pos hpR 2)) (ne_of_gt hceilR), Real.log_pow]
      push_cast; ring
    rw [hexp] at hpeel
    linarith [hlogp, hhead]
  -- ── term (3): the structural `section96GridSubfieldBound` ──
  have hB0 : 0 < section96AbsorbBase := by
    have := four_le_section96AbsorbBase; omega
  have h4B2pos : (0 : ℝ) < ((32 * section96AbsorbBase ^ 2 : ℕ) : ℝ) := by
    have : (0 : ℕ) < 32 * section96AbsorbBase ^ 2 := by positivity
    exact_mod_cast this
  have hgdR : (0 : ℝ) < ((section96AlignedGridDim (theorem14GridAlpha family) n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hG1 : 1 ≤ section96GridSubfieldBound
      (section96AlignedGridDim (theorem14GridAlpha family) n) := by
    unfold section96GridSubfieldBound
    exact Nat.one_le_pow _ _ (by positivity)
  have hbr3 : Real.log ((section96GridSubfieldBound
      (section96AlignedGridDim (theorem14GridAlpha family) n) + 2 : ℕ) : ℝ) ≤
      2 * Real.log 2 + 8 * Real.log ((32 * section96AbsorbBase ^ 2 : ℕ) : ℝ)
        + 8 * Real.log ((section96AlignedGridDim (theorem14GridAlpha family) n : ℕ) : ℝ) := by
    have h1 := section96_log_add_two_le_of_one_le hG1
    have hlogG : Real.log ((section96GridSubfieldBound
        (section96AlignedGridDim (theorem14GridAlpha family) n) : ℕ) : ℝ)
        = 8 * Real.log ((32 * section96AbsorbBase ^ 2 : ℕ) : ℝ)
          + 8 * Real.log ((section96AlignedGridDim (theorem14GridAlpha family) n : ℕ) : ℝ) := by
      unfold section96GridSubfieldBound
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul,
        Real.log_mul (ne_of_gt h4B2pos) (ne_of_gt hgdR)]
      push_cast; ring
    rw [hlogG] at h1; linarith
  -- ── term (4): the requested budget (from `hS1`/`hSubMin`) ──
  have hbr4 : Real.log ((subfieldBudgetOfGridDim
      (section96AlignedGridDim (theorem14GridAlpha family) n) + 2 : ℕ) : ℝ) ≤
      2 * Real.log 2
        + (theorem14SubfieldMinLogConstant family.toRightDegreeReductionProfile
            * errorLogScale ε
          + 2 * Real.log
              ((section96AlignedGridDim (theorem14GridAlpha family) n ^ 10 : ℕ) : ℝ)) := by
    have h1 := section96_log_add_two_le_of_one_le hS1
    have h2 := logNatSize_nat_log_le hS1
    linarith [hSubMin]
  -- ── decomposition `log|𝕂| ≤ log p + Σ term logs` ──
  have hppos : (0 : ℝ) < ((section96AlignedPrime pmin : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (section96AlignedPrime_two_le pmin))
  have hKpos : (0 : ℝ) < ((section96AlignedSubfieldCard family.toRightDegreeReductionProfile
      (theorem14GridAlpha family) n k DeltaMin pmin ε (theorem14FieldBudgetScale family ε k)
      subfieldBudgetOfGridDim : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num)
      (two_le_section96AlignedSubfieldCard family.toRightDegreeReductionProfile
        (theorem14GridAlpha family) n k DeltaMin pmin ε (theorem14FieldBudgetScale family ε k)
        subfieldBudgetOfGridDim))
  have hfloor2pos : (0 : ℝ) <
      ((section96AlignedSubfieldFloor family.toRightDegreeReductionProfile
        (theorem14GridAlpha family) n k DeltaMin pmin ε (theorem14FieldBudgetScale family ε k)
        subfieldBudgetOfGridDim + 2 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hKdecomp : Real.log ((section96AlignedSubfieldCard family.toRightDegreeReductionProfile
      (theorem14GridAlpha family) n k DeltaMin pmin ε (theorem14FieldBudgetScale family ε k)
      subfieldBudgetOfGridDim : ℕ) : ℝ) ≤
      Real.log ((section96AlignedPrime pmin : ℕ) : ℝ)
        + Real.log ((section96AlignedSubfieldFloor family.toRightDegreeReductionProfile
            (theorem14GridAlpha family) n k DeltaMin pmin ε
            (theorem14FieldBudgetScale family ε k) subfieldBudgetOfGridDim + 2 : ℕ) : ℝ) := by
    have hcardR : ((section96AlignedSubfieldCard family.toRightDegreeReductionProfile
        (theorem14GridAlpha family) n k DeltaMin pmin ε (theorem14FieldBudgetScale family ε k)
        subfieldBudgetOfGridDim : ℕ) : ℝ) ≤
        ((section96AlignedPrime pmin *
          (section96AlignedSubfieldFloor family.toRightDegreeReductionProfile
            (theorem14GridAlpha family) n k DeltaMin pmin ε
            (theorem14FieldBudgetScale family ε k) subfieldBudgetOfGridDim + 2) : ℕ) : ℝ) := by
      exact_mod_cast section96AlignedSubfieldCard_le family.toRightDegreeReductionProfile
        (theorem14GridAlpha family) n k DeltaMin pmin ε (theorem14FieldBudgetScale family ε k)
        subfieldBudgetOfGridDim
    refine le_trans (Real.log_le_log hKpos hcardR) (le_of_eq ?_)
    rw [Nat.cast_mul, Real.log_mul (ne_of_gt hppos) (ne_of_gt hfloor2pos)]
  have hsplit : Real.log ((section96AlignedSubfieldFloor family.toRightDegreeReductionProfile
      (theorem14GridAlpha family) n k DeltaMin pmin ε (theorem14FieldBudgetScale family ε k)
      subfieldBudgetOfGridDim + 2 : ℕ) : ℝ) ≤
      Real.log ((4 * section96AlignedC family.toRightDegreeReductionProfile
          (theorem14GridAlpha family) n k DeltaMin
          (theorem14FieldBudgetScale family ε k) ^ 2 + 2 : ℕ) : ℝ)
      + (Real.log (((2 * max 1 pmin) ^ 2 *
            Nat.ceil (Real.rpow ((1 : ℝ) / ε) (1574 : ℕ)) + 2 : ℕ) : ℝ)
        + (Real.log ((section96GridSubfieldBound
              (section96AlignedGridDim (theorem14GridAlpha family) n) + 2 : ℕ) : ℝ)
          + Real.log ((subfieldBudgetOfGridDim
              (section96AlignedGridDim (theorem14GridAlpha family) n) + 2 : ℕ) : ℝ))) := by
    rw [section96AlignedSubfieldFloor_eq]
    have h1 := section96_log_max_add_two_le
      (4 * section96AlignedC family.toRightDegreeReductionProfile
        (theorem14GridAlpha family) n k DeltaMin (theorem14FieldBudgetScale family ε k) ^ 2)
      (max ((2 * max 1 pmin) ^ 2 * Nat.ceil (Real.rpow ((1 : ℝ) / ε) (1574 : ℕ)))
        (max (section96GridSubfieldBound
            (section96AlignedGridDim (theorem14GridAlpha family) n))
          (subfieldBudgetOfGridDim (section96AlignedGridDim (theorem14GridAlpha family) n))))
    have h2 := section96_log_max_add_two_le
      ((2 * max 1 pmin) ^ 2 * Nat.ceil (Real.rpow ((1 : ℝ) / ε) (1574 : ℕ)))
      (max (section96GridSubfieldBound
          (section96AlignedGridDim (theorem14GridAlpha family) n))
        (subfieldBudgetOfGridDim (section96AlignedGridDim (theorem14GridAlpha family) n)))
    have h3 := section96_log_max_add_two_le
      (section96GridSubfieldBound (section96AlignedGridDim (theorem14GridAlpha family) n))
      (subfieldBudgetOfGridDim (section96AlignedGridDim (theorem14GridAlpha family) n))
    linarith
  -- ── the prime cap and the gridDim log fold ──
  have hlogp' : Real.log ((section96AlignedPrime pmin : ℕ) : ℝ) ≤
      theorem14RightAlphabetConstant family * errorLogScale ε :=
    le_trans (Real.log_le_log hppos
      (by exact_mod_cast section96AlignedPrime_le pmin)) hlogp
  have hLogGrid0 : Real.log ((section96AlignedGridDim (theorem14GridAlpha family) n : ℕ) : ℝ) ≤
      2 * (1 - Real.log (Real.log 2)) * Real.log (Real.log (n : ℝ)) :=
    section96_log_le_of_logb2_loglog hn16 (by norm_num)
      (section96_logb2_gridDim_le hn65536 hα0 hα4 hGridDimBoundA)
  have hLogGrid : Real.log ((section96AlignedGridDim (theorem14GridAlpha family) n : ℕ) : ℝ) ≤
      2 * (1 - Real.log (Real.log 2)) * S := by
    have hcnn : (0 : ℝ) ≤ 2 * (1 - Real.log (Real.log 2)) := by
      have h1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      have h2 : Real.log (Real.log 2) < 0 := Real.log_neg (Real.log_pos (by norm_num)) h1
      linarith
    exact le_trans hLogGrid0 (mul_le_mul_of_nonneg_left hLLS hcnn)
  have hgD10 : Real.log ((section96AlignedGridDim (theorem14GridAlpha family) n ^ 10 : ℕ) : ℝ)
      = 10 * Real.log ((section96AlignedGridDim (theorem14GridAlpha family) n : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  -- ── fold `errorLogScale`, `log gridDim`, and the additive constants into `· loglog n` ──
  have hRACnn : 0 ≤ theorem14RightAlphabetConstant family :=
    le_of_lt (theorem14RightAlphabetConstant_pos family)
  have hSMCnn : 0 ≤ theorem14SubfieldMinLogConstant family.toRightDegreeReductionProfile :=
    theorem14SubfieldMinLogConstant_nonneg _
  have hLBCnn : 0 ≤ theorem14LogBudgetConstant 1 ((1574 : ℕ) : ℝ) :=
    theorem14LogBudgetConstant_nonneg le_rfl (by positivity)
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4nn : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hcBnn : (0 : ℝ) ≤ Real.log ((32 * section96AbsorbBase ^ 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by
      have : (1 : ℕ) ≤ 32 * section96AbsorbBase ^ 2 := by
        have := four_le_section96AbsorbBase; nlinarith [this]
      exact_mod_cast this)
  have t1 : theorem14RightAlphabetConstant family * errorLogScale ε ≤
      theorem14RightAlphabetConstant family * ELS0
        * S := by
    have h := mul_le_mul_of_nonneg_left hErr hRACnn
    rw [← mul_assoc] at h; exact h
  have t2 : theorem14SubfieldMinLogConstant family.toRightDegreeReductionProfile
        * errorLogScale ε ≤
      theorem14SubfieldMinLogConstant family.toRightDegreeReductionProfile
        * ELS0 * S := by
    have h := mul_le_mul_of_nonneg_left hErr hSMCnn
    rw [← mul_assoc] at h; exact h
  have t3 : (2 * theorem14RightAlphabetConstant family
        + theorem14LogBudgetConstant 1 ((1574 : ℕ) : ℝ)) * errorLogScale ε ≤
      (2 * theorem14RightAlphabetConstant family
        + theorem14LogBudgetConstant 1 ((1574 : ℕ) : ℝ))
        * ELS0 * S := by
    have h := mul_le_mul_of_nonneg_left hErr
      (by linarith : (0 : ℝ) ≤ 2 * theorem14RightAlphabetConstant family
        + theorem14LogBudgetConstant 1 ((1574 : ℕ) : ℝ))
    rw [← mul_assoc] at h; exact h
  have hb3 : 28 * Real.log ((section96AlignedGridDim (theorem14GridAlpha family) n : ℕ) : ℝ) ≤
      56 * (1 - Real.log (Real.log 2)) * S := by
    nlinarith [hLogGrid]
  have hConstNN : (0 : ℝ) ≤
      8 * Real.log 2 + Real.log 4 + 8 * Real.log ((32 * section96AbsorbBase ^ 2 : ℕ) : ℝ) := by
    linarith
  have hb4 : 8 * Real.log 2 + Real.log 4
        + 8 * Real.log ((32 * section96AbsorbBase ^ 2 : ℕ) : ℝ) ≤
      (8 * Real.log 2 + Real.log 4 + 8 * Real.log ((32 * section96AbsorbBase ^ 2 : ℕ) : ℝ))
        * S :=
    le_mul_of_one_le_right hConstNN hLL1
  calc
    Real.log ((section96AlignedSubfieldCard family.toRightDegreeReductionProfile
        (theorem14GridAlpha family) n k DeltaMin pmin ε
        (theorem14FieldBudgetScale family ε k) subfieldBudgetOfGridDim : ℕ) : ℝ)
        ≤ theorem14RightAlphabetConstant family * errorLogScale ε
          + ((2 * Real.log 2 + Real.log 4
              + 2 * (theorem14AlignedCLogEnvelopeAt family ELS0 (section96GridAtomBudget Kd
        (theorem14ProfileTUpper family.toRightDegreeReductionProfile)) Kd * S))
            + ((2 * Real.log 2 + 2 * (theorem14RightAlphabetConstant family * errorLogScale ε)
                + theorem14LogBudgetConstant 1 ((1574 : ℕ) : ℝ) * errorLogScale ε)
              + ((2 * Real.log 2 + 8 * Real.log ((32 * section96AbsorbBase ^ 2 : ℕ) : ℝ)
                  + 8 * Real.log
                      ((section96AlignedGridDim (theorem14GridAlpha family) n : ℕ) : ℝ))
                + (2 * Real.log 2
                  + (theorem14SubfieldMinLogConstant family.toRightDegreeReductionProfile
                      * errorLogScale ε
                    + 2 * Real.log ((section96AlignedGridDim (theorem14GridAlpha family) n ^ 10
                        : ℕ) : ℝ)))))) :=
        le_trans hKdecomp (add_le_add hlogp' (le_trans hsplit
          (add_le_add hbr1 (add_le_add hbr2 (add_le_add hbr3 hbr4)))))
    _ = theorem14RightAlphabetConstant family * errorLogScale ε
          + theorem14SubfieldMinLogConstant family.toRightDegreeReductionProfile
            * errorLogScale ε
          + (2 * theorem14RightAlphabetConstant family
              + theorem14LogBudgetConstant 1 ((1574 : ℕ) : ℝ)) * errorLogScale ε
          + 28 * Real.log ((section96AlignedGridDim (theorem14GridAlpha family) n : ℕ) : ℝ)
          + (8 * Real.log 2 + Real.log 4
              + 8 * Real.log ((32 * section96AbsorbBase ^ 2 : ℕ) : ℝ))
          + 2 * (theorem14AlignedCLogEnvelopeAt family ELS0 (section96GridAtomBudget Kd
        (theorem14ProfileTUpper family.toRightDegreeReductionProfile)) Kd * S) := by
        rw [hgD10]; ring
    _ ≤ theorem14RightAlphabetConstant family * ELS0
            * S
          + theorem14SubfieldMinLogConstant family.toRightDegreeReductionProfile
            * ELS0 * S
          + (2 * theorem14RightAlphabetConstant family
              + theorem14LogBudgetConstant 1 ((1574 : ℕ) : ℝ))
            * ELS0 * S
          + 56 * (1 - Real.log (Real.log 2)) * S
          + (8 * Real.log 2 + Real.log 4
              + 8 * Real.log ((32 * section96AbsorbBase ^ 2 : ℕ) : ℝ))
            * S
          + 2 * (theorem14AlignedCLogEnvelopeAt family ELS0 (section96GridAtomBudget Kd
        (theorem14ProfileTUpper family.toRightDegreeReductionProfile)) Kd * S) := by
        linarith [t1, t2, t3, hb3, hb4]
    _ = theorem14SubfieldEnvelopeConstantAt family ELS0
          (section96GridAtomBudget Kd
        (theorem14ProfileTUpper family.toRightDegreeReductionProfile)) Kd * S := by
        unfold theorem14SubfieldEnvelopeConstantAt theorem14AlignedCLogEnvelopeAt; ring


/-- The `S := loglog n` instance of `theorem14_logK_aligned_scaled_le`. -/
theorem theorem14_logK_aligned_le
    (family : BipartiteExpanderFamily) {n k DeltaMin pmin : ℕ} {ε : ℝ}
    (subfieldBudgetOfGridDim : ℕ → ℕ)
    (hn65536 : 65536 ≤ n) (hk1 : 1 ≤ k) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hErr : errorLogScale ε ≤
      theorem14ErrorLogToLoglogConstant family * Real.log (Real.log (n : ℝ)))
    (hks : (k : ℝ) ≤ section96TupleScale (theorem14GridAlpha family) n)
    (hΔc1 : 1 ≤ section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin)
    (hlogDc : Real.log
        ((section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin : ℕ) : ℝ) ≤
      theorem14DeltaEnvelopeConstant family * Real.log (Real.log (n : ℝ)))
    (hlogp : Real.log ((2 * max 1 pmin : ℕ) : ℝ) ≤
      theorem14RightAlphabetConstant family * errorLogScale ε)
    (hS1 : 1 ≤ subfieldBudgetOfGridDim (section96AlignedGridDim (theorem14GridAlpha family) n))
    (hSubMin : PCP.logNatSize
        (subfieldBudgetOfGridDim (section96AlignedGridDim (theorem14GridAlpha family) n)) ≤
      theorem14SubfieldMinLogConstant family.toRightDegreeReductionProfile * errorLogScale ε
        + 2 * Real.log
            ((section96AlignedGridDim (theorem14GridAlpha family) n ^ 10 : ℕ) : ℝ)) :
    Real.log ((section96AlignedSubfieldCard family.toRightDegreeReductionProfile
        (theorem14GridAlpha family) n k DeltaMin pmin ε
        (theorem14FieldBudgetScale family ε k) subfieldBudgetOfGridDim : ℕ) : ℝ) ≤
      theorem14SubfieldEnvelopeConstant family * Real.log (Real.log (n : ℝ)) :=
  theorem14_logK_aligned_scaled_le family subfieldBudgetOfGridDim hn65536 hk1 hε0 hε1
    (section96_loglog_ge_one_nat (by omega)) le_rfl (section96_loglog_le_logn (by omega))
    (theorem14DeltaEnvelopeConstant_nonneg family) hErr hks hΔc1 hlogDc hlogp hS1 hSubMin
set_option maxHeartbeats 400000 in
/-- The `logNatSize` envelope of the subfield budget `subfieldMinT14`:
`logNatSize ≤ SMC·errorLogScale ε + 2·log(gridDim^10)`.  The `max` expression in the statement
is definitionally `theorem14SubfieldMinT14 family ε gridDim`.  It is used both for the `|𝕂|`
envelope and for the asymptotic comparison in `theorem14InstanceData_of_chain`. -/
theorem theorem14_subfieldMinT14_logNatSize_le (family : BipartiteExpanderFamily) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {gridDim : ℕ} (hgd1 : 1 ≤ gridDim) :
    PCP.logNatSize
        (max
          (max (theorem14ReciprocalCodeBudgetMin ε)
            (theorem14RealRpowBudgetMin ε
              (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile) 1))
          (max
            (theorem14ScaledFieldRealRpowBudgetMin (ε / theorem14OuterAbsorptionScale)
              (theorem14OuterAbsorptionDimensionConst family.toRightDegreeReductionProfile)
              theorem14OuterAbsorptionSubfieldExponent (gridDim ^ (10 : ℕ)))
            (theorem14ScaledFieldRealRpowBudgetMin
              (ε / theorem14OuterTargetScale / theorem14OuterAbsorptionScale)
              (theorem14OuterAbsorptionDimensionConst family.toRightDegreeReductionProfile)
              theorem14OuterAbsorptionSubfieldExponent (gridDim ^ (10 : ℕ))))) ≤
      theorem14SubfieldMinLogConstant family.toRightDegreeReductionProfile * errorLogScale ε
        + 2 * Real.log ((gridDim ^ 10 : ℕ) : ℝ) := by
  classical
  have hscale_pos : 0 < errorLogScale ε := errorLogScale_pos hε0
  have hOuterRMRRConstPos :
      0 < theorem14OuterRMRRConst family.toRightDegreeReductionProfile := by
    unfold theorem14OuterRMRRConst
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 64) _)
      (le_max_left _ _)
  have hOuterAbsorptionScalePos : 0 < theorem14OuterAbsorptionScale := by
    unfold theorem14OuterAbsorptionScale
    exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 8) _
  have hOuterTargetScalePos : 0 < theorem14OuterTargetScale := by
    unfold theorem14OuterTargetScale
    exact Real.rpow_pos_of_pos
      (by norm_num [theorem14OuterTargetScaleConstant] :
        (0 : ℝ) < theorem14OuterTargetScaleConstant) _
  have hOuterAbsorptionDimensionConstPos :
      0 < theorem14OuterAbsorptionDimensionConst family.toRightDegreeReductionProfile := by
    unfold theorem14OuterAbsorptionDimensionConst
    exact Real.rpow_pos_of_pos (mul_pos (by norm_num) hOuterRMRRConstPos) _
  have hSubfieldExpPos : 0 < theorem14OuterAbsorptionSubfieldExponent := by
    unfold theorem14OuterAbsorptionSubfieldExponent theorem14OuterAbsorptionExponent
    norm_num
  have hgnum : 1 ≤ gridDim ^ 10 := Nat.one_le_pow _ _ hgd1
  let d1 : ℝ := theorem14LogBudgetConstant theorem14CodeAbsorptionConstant 1
  let d2 : ℝ := theorem14LogBudgetConstant
    (max (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile) 1) (1 : ℝ)⁻¹
  let d3 : ℝ := theorem14LogBudgetConstant
    (max (theorem14OuterAbsorptionDimensionConst family.toRightDegreeReductionProfile *
      theorem14OuterAbsorptionScale) 1) theorem14OuterAbsorptionSubfieldExponent⁻¹
  let d4 : ℝ := theorem14LogBudgetConstant
    (max (theorem14OuterAbsorptionDimensionConst family.toRightDegreeReductionProfile *
      theorem14OuterTargetScale * theorem14OuterAbsorptionScale) 1)
    theorem14OuterAbsorptionSubfieldExponent⁻¹
  have hD1log :
      PCP.logNatSize (theorem14ReciprocalCodeBudgetMin ε) ≤ d1 * errorLogScale ε := by
    dsimp [d1]; exact theorem14_reciprocalCodeBudget_log_le hε0 hε1
  have hD2log :
      PCP.logNatSize (theorem14RealRpowBudgetMin ε
          (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile) 1) ≤
        d2 * errorLogScale ε := by
    dsimp [d2]
    exact theorem14_realRpowBudget_log_le_of_pos hε0 hε1
      (theorem14InnerAbsorptionConstant_pos _) (by norm_num)
  have hD3log :
      PCP.logNatSize
          (theorem14ScaledFieldRealRpowBudgetMin (ε / theorem14OuterAbsorptionScale)
            (theorem14OuterAbsorptionDimensionConst family.toRightDegreeReductionProfile)
            theorem14OuterAbsorptionSubfieldExponent (gridDim ^ (10 : ℕ))) ≤
        d3 * errorLogScale ε + Real.log ((gridDim ^ 10 : ℕ) : ℝ) := by
    unfold theorem14ScaledFieldRealRpowBudgetMin
    have hrewrite :
        theorem14OuterAbsorptionDimensionConst family.toRightDegreeReductionProfile /
            (ε / theorem14OuterAbsorptionScale) =
          (theorem14OuterAbsorptionDimensionConst family.toRightDegreeReductionProfile *
            theorem14OuterAbsorptionScale) / ε := by
      field_simp [ne_of_gt hε0, ne_of_gt hOuterAbsorptionScalePos]
    rw [hrewrite]
    dsimp [d3]
    simpa [theorem14ScaledFieldRealRpowBudgetMin] using
      theorem14_scaledFieldBudget_logNatSize_le_of_pos (ε := ε)
        (C := theorem14OuterAbsorptionDimensionConst family.toRightDegreeReductionProfile *
          theorem14OuterAbsorptionScale)
        (e := theorem14OuterAbsorptionSubfieldExponent) (num := gridDim ^ 10)
        hε0 hε1 (mul_pos hOuterAbsorptionDimensionConstPos hOuterAbsorptionScalePos)
        hSubfieldExpPos hgnum
  have hD4log :
      PCP.logNatSize
          (theorem14ScaledFieldRealRpowBudgetMin
            (ε / theorem14OuterTargetScale / theorem14OuterAbsorptionScale)
            (theorem14OuterAbsorptionDimensionConst family.toRightDegreeReductionProfile)
            theorem14OuterAbsorptionSubfieldExponent (gridDim ^ (10 : ℕ))) ≤
        d4 * errorLogScale ε + Real.log ((gridDim ^ 10 : ℕ) : ℝ) := by
    unfold theorem14ScaledFieldRealRpowBudgetMin
    have hrewrite :
        theorem14OuterAbsorptionDimensionConst family.toRightDegreeReductionProfile /
            (ε / theorem14OuterTargetScale / theorem14OuterAbsorptionScale) =
          (theorem14OuterAbsorptionDimensionConst family.toRightDegreeReductionProfile *
            theorem14OuterTargetScale * theorem14OuterAbsorptionScale) / ε := by
      field_simp [ne_of_gt hε0, ne_of_gt hOuterTargetScalePos,
        ne_of_gt hOuterAbsorptionScalePos]
    rw [hrewrite]
    dsimp [d4]
    simpa [theorem14ScaledFieldRealRpowBudgetMin, mul_assoc] using
      theorem14_scaledFieldBudget_logNatSize_le_of_pos (ε := ε)
        (C := theorem14OuterAbsorptionDimensionConst family.toRightDegreeReductionProfile *
          theorem14OuterTargetScale * theorem14OuterAbsorptionScale)
        (e := theorem14OuterAbsorptionSubfieldExponent) (num := gridDim ^ 10)
        hε0 hε1
        (mul_pos (mul_pos hOuterAbsorptionDimensionConstPos hOuterTargetScalePos)
          hOuterAbsorptionScalePos)
        hSubfieldExpPos hgnum
  have hbaseLog :
      PCP.logNatSize
          (max (theorem14ReciprocalCodeBudgetMin ε)
            (theorem14RealRpowBudgetMin ε
              (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile) 1)) ≤
        (d1 + d2) * errorLogScale ε := by
    calc
      PCP.logNatSize
          (max (theorem14ReciprocalCodeBudgetMin ε)
            (theorem14RealRpowBudgetMin ε
              (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile) 1))
          ≤ PCP.logNatSize (theorem14ReciprocalCodeBudgetMin ε) +
              PCP.logNatSize (theorem14RealRpowBudgetMin ε
                (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile) 1) :=
            logNatSize_max_le_add _ _
      _ ≤ d1 * errorLogScale ε + d2 * errorLogScale ε := add_le_add hD1log hD2log
      _ = (d1 + d2) * errorLogScale ε := by ring
  have habsLog :
      PCP.logNatSize
          (max
            (theorem14ScaledFieldRealRpowBudgetMin (ε / theorem14OuterAbsorptionScale)
              (theorem14OuterAbsorptionDimensionConst family.toRightDegreeReductionProfile)
              theorem14OuterAbsorptionSubfieldExponent (gridDim ^ (10 : ℕ)))
            (theorem14ScaledFieldRealRpowBudgetMin
              (ε / theorem14OuterTargetScale / theorem14OuterAbsorptionScale)
              (theorem14OuterAbsorptionDimensionConst family.toRightDegreeReductionProfile)
              theorem14OuterAbsorptionSubfieldExponent (gridDim ^ (10 : ℕ)))) ≤
        (d3 + d4) * errorLogScale ε + 2 * Real.log ((gridDim ^ 10 : ℕ) : ℝ) := by
    calc
      PCP.logNatSize
          (max
            (theorem14ScaledFieldRealRpowBudgetMin (ε / theorem14OuterAbsorptionScale)
              (theorem14OuterAbsorptionDimensionConst family.toRightDegreeReductionProfile)
              theorem14OuterAbsorptionSubfieldExponent (gridDim ^ (10 : ℕ)))
            (theorem14ScaledFieldRealRpowBudgetMin
              (ε / theorem14OuterTargetScale / theorem14OuterAbsorptionScale)
              (theorem14OuterAbsorptionDimensionConst family.toRightDegreeReductionProfile)
              theorem14OuterAbsorptionSubfieldExponent (gridDim ^ (10 : ℕ))))
          ≤ PCP.logNatSize
              (theorem14ScaledFieldRealRpowBudgetMin (ε / theorem14OuterAbsorptionScale)
                (theorem14OuterAbsorptionDimensionConst family.toRightDegreeReductionProfile)
                theorem14OuterAbsorptionSubfieldExponent (gridDim ^ (10 : ℕ))) +
            PCP.logNatSize
              (theorem14ScaledFieldRealRpowBudgetMin
                (ε / theorem14OuterTargetScale / theorem14OuterAbsorptionScale)
                (theorem14OuterAbsorptionDimensionConst family.toRightDegreeReductionProfile)
                theorem14OuterAbsorptionSubfieldExponent (gridDim ^ (10 : ℕ))) :=
            logNatSize_max_le_add _ _
      _ ≤ (d3 * errorLogScale ε + Real.log ((gridDim ^ 10 : ℕ) : ℝ)) +
            (d4 * errorLogScale ε + Real.log ((gridDim ^ 10 : ℕ) : ℝ)) :=
            add_le_add hD3log hD4log
      _ = (d3 + d4) * errorLogScale ε + 2 * Real.log ((gridDim ^ 10 : ℕ) : ℝ) := by ring
  have hsumCoeff :
      d1 + d2 + d3 + d4 ≤
        theorem14SubfieldMinLogConstant family.toRightDegreeReductionProfile := by
    unfold theorem14SubfieldMinLogConstant
    change d1 + d2 + d3 + d4 ≤ 1 + max 0 d1 + max 0 d2 + max 0 d3 + max 0 d4
    linarith [le_max_right (0 : ℝ) d1, le_max_right (0 : ℝ) d2,
      le_max_right (0 : ℝ) d3, le_max_right (0 : ℝ) d4]
  calc
    PCP.logNatSize
        (max
          (max (theorem14ReciprocalCodeBudgetMin ε)
            (theorem14RealRpowBudgetMin ε
              (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile) 1))
          (max
            (theorem14ScaledFieldRealRpowBudgetMin (ε / theorem14OuterAbsorptionScale)
              (theorem14OuterAbsorptionDimensionConst family.toRightDegreeReductionProfile)
              theorem14OuterAbsorptionSubfieldExponent (gridDim ^ (10 : ℕ)))
            (theorem14ScaledFieldRealRpowBudgetMin
              (ε / theorem14OuterTargetScale / theorem14OuterAbsorptionScale)
              (theorem14OuterAbsorptionDimensionConst family.toRightDegreeReductionProfile)
              theorem14OuterAbsorptionSubfieldExponent (gridDim ^ (10 : ℕ)))))
        ≤ PCP.logNatSize
            (max (theorem14ReciprocalCodeBudgetMin ε)
              (theorem14RealRpowBudgetMin ε
                (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile) 1)) +
          PCP.logNatSize
            (max
              (theorem14ScaledFieldRealRpowBudgetMin (ε / theorem14OuterAbsorptionScale)
                (theorem14OuterAbsorptionDimensionConst family.toRightDegreeReductionProfile)
                theorem14OuterAbsorptionSubfieldExponent (gridDim ^ (10 : ℕ)))
              (theorem14ScaledFieldRealRpowBudgetMin
                (ε / theorem14OuterTargetScale / theorem14OuterAbsorptionScale)
                (theorem14OuterAbsorptionDimensionConst family.toRightDegreeReductionProfile)
                theorem14OuterAbsorptionSubfieldExponent (gridDim ^ (10 : ℕ)))) :=
          logNatSize_max_le_add _ _
    _ ≤ ((d1 + d2) * errorLogScale ε) +
          ((d3 + d4) * errorLogScale ε + 2 * Real.log ((gridDim ^ 10 : ℕ) : ℝ)) :=
        add_le_add hbaseLog habsLog
    _ = (d1 + d2 + d3 + d4) * errorLogScale ε + 2 * Real.log ((gridDim ^ 10 : ℕ) : ℝ) := by
        ring
    _ ≤ theorem14SubfieldMinLogConstant family.toRightDegreeReductionProfile
            * errorLogScale ε + 2 * Real.log ((gridDim ^ 10 : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_right hsumCoeff (le_of_lt hscale_pos); linarith

set_option maxHeartbeats 400000 in
/-- The asymptotic comparison `capCeil · innerDec^{10} ≤ C·(D0+1)` at the aligned parameters,
at a general scale `(log n)^Bs` (with `0 < Bs < α`, `Bs ≤ 1`) in place of `loglog n`, for
`n ≥ theorem14AlignedN0At family ELS0 Kd Bs`. Proof: `innerDec ≤ |𝕂|³·Q`
(the `alignedInnerDecodingDegree_le` cancellation with the concrete polylog `Q`), the
capCeil/`|𝕂|`/`Q` log envelopes at scale `(log n)^Bs`, the regime comparison
against `(logb 2 n)^α·log 2` at the explicit threshold, and the natural-number bound
`2^{max 1 ⌈ℓ^α⌉₊ − 1} ≤ D0 ≤ C·(D0+1)` (`section96Aligned_two_pow_le_D0`). -/
theorem theorem14_aligned_capCeil_scaled_le
    (family : BipartiteExpanderFamily) {n k DeltaMin pmin : ℕ} {ε ELS0 Kd Bs : ℝ}
    (subfieldBudgetOfGridDim : ℕ → ℕ)
    (hBs0 : 0 < Bs) (hBs_lt : Bs < theorem14GridAlpha family) (hBs1 : Bs ≤ 1)
    (hn0 : theorem14AlignedN0At family ELS0 Kd Bs ≤ n) (hk1 : 1 ≤ k) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hLLS : Real.log (Real.log (n : ℝ)) ≤ Real.rpow (Real.log (n : ℝ)) Bs)
    (hKd0 : 0 ≤ Kd) (hELS0 : 0 ≤ ELS0)
    (hErr : errorLogScale ε ≤ ELS0 * Real.rpow (Real.log (n : ℝ)) Bs)
    (hks : (k : ℝ) ≤ section96TupleScale (theorem14GridAlpha family) n)
    (hΔc1 : 1 ≤ section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin)
    (hlogDc : Real.log
        ((section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin : ℕ) : ℝ) ≤
      Kd * Real.rpow (Real.log (n : ℝ)) Bs)
    (hlogp : Real.log ((2 * max 1 pmin : ℕ) : ℝ) ≤
      theorem14RightAlphabetConstant family * errorLogScale ε)
    (hS1 : 1 ≤ subfieldBudgetOfGridDim (section96AlignedGridDim (theorem14GridAlpha family) n))
    (hSubMin : PCP.logNatSize
        (subfieldBudgetOfGridDim (section96AlignedGridDim (theorem14GridAlpha family) n)) ≤
      theorem14SubfieldMinLogConstant family.toRightDegreeReductionProfile * errorLogScale ε
        + 2 * Real.log
            ((section96AlignedGridDim (theorem14GridAlpha family) n ^ 10 : ℕ) : ℝ)) :
    theorem14FieldBudgetCapCeil family ε *
        section96AlignedInnerDec family.toRightDegreeReductionProfile
          (theorem14GridAlpha family) n k DeltaMin pmin ε
          (theorem14FieldBudgetScale family ε k) subfieldBudgetOfGridDim ^ 10 ≤
      section96AlignedC family.toRightDegreeReductionProfile (theorem14GridAlpha family) n k
          DeltaMin (theorem14FieldBudgetScale family ε k) *
        (section96AlignedD0 family.toRightDegreeReductionProfile (theorem14GridAlpha family)
            n k DeltaMin + 1) := by
  classical
  have hn65536 : 65536 ≤ n := le_trans (theorem14AlignedN0At_ge_65536 family ELS0 Kd Bs) hn0
  have hn16 : 16 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hα0 : 0 < theorem14GridAlpha family := theorem14GridAlpha_pos family
  have hα4 : theorem14GridAlpha family ≤ 1 / 4 := theorem14GridAlpha_le_quarter family
  have hLLn1 : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := section96_loglog_ge_one_nat hn16
  have hL1 : (1 : ℝ) ≤ Real.log (n : ℝ) := section96_logn_ge_one_nat hn16
  set S : ℝ := Real.rpow (Real.log (n : ℝ)) Bs with hSdef
  have hLL1 : (1 : ℝ) ≤ S := by rw [hSdef]; exact Real.one_le_rpow hL1 hBs0.le
  have hLL0 : (0 : ℝ) ≤ S := le_trans zero_le_one hLL1
  have hSL : S ≤ Real.log (n : ℝ) := by
    rw [hSdef]
    calc Real.rpow (Real.log (n : ℝ)) Bs ≤ Real.rpow (Real.log (n : ℝ)) (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 hBs1
      _ = Real.log (n : ℝ) := Real.rpow_one _
  -- (2) the `|𝕂|` log envelope
  have hlogK := theorem14_logK_aligned_scaled_le family subfieldBudgetOfGridDim hn65536 hk1
    hε0 hε1 hLL1 hLLS hSL hKd0 hErr hks hΔc1 hlogDc hlogp hS1 hSubMin
  -- (3) grid data at the aligned parameters (q0 pure-loglog conjunct + innerDim atom)
  have hgd1 : 1 ≤ section96AlignedGridDim (theorem14GridAlpha family) n :=
    le_trans (by norm_num) (section96AlignedGridDim_ge_five _ n)
  have hga2 : 2 ≤ section96AlignedGridAlpha (theorem14GridAlpha family) n :=
    two_le_section96AlignedGridAlpha _ n
  have hKd : 0 ≤ Kd := hKd0
  have hCup0 : 0 < theorem14ProfileTUpper family.toRightDegreeReductionProfile :=
    theorem14ProfileTUpper_pos _
  have hk_logn : (k : ℝ) ≤ 2 * Real.log (n : ℝ) :=
    le_trans hks (section96_tupleScale_le_two_logn hn16 (le_trans hα4 (by norm_num)))
  have hTΔc := theorem14ProfileT_le_upper_mul family.toRightDegreeReductionProfile hΔc1
  have hGridDimBoundA := section96AlignedGridDim_le_real (theorem14GridAlpha family) n
    (lt_of_le_of_lt hα4 (by norm_num)) hn2
  have hGridAlphaLogBoundA := section96AlignedGridAlpha_logb_le (theorem14GridAlpha family)
    n hα0 hn2
  obtain ⟨-, hq0raw, -⟩ := section96_log_gridFieldData_scaled
    (α := theorem14GridAlpha family) (n := n) (k := k)
    (j := k + family.toRightDegreeReductionProfile.T
      (section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin))
    (TΔ := family.toRightDegreeReductionProfile.T
      (section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin))
    (gridDim := section96AlignedGridDim (theorem14GridAlpha family) n)
    (gridAlpha := section96AlignedGridAlpha (theorem14GridAlpha family) n)
    (Δ := section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin)
    hn65536 hα0 hα4 hk1 hΔc1 hgd1 hga2 hKd (le_of_lt hCup0) rfl hk_logn hLL1 hLLS hSL hlogDc
    hTΔc hGridDimBoundA hGridAlphaLogBoundA
  obtain ⟨-, -, -, -, hA5, -, -, -, -⟩ := section96_grid_atoms_scaled
    (α := theorem14GridAlpha family) (n := n) (k := k)
    (j := k + family.toRightDegreeReductionProfile.T
      (section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin))
    (TΔ := family.toRightDegreeReductionProfile.T
      (section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin))
    (gridDim := section96AlignedGridDim (theorem14GridAlpha family) n)
    (gridAlpha := section96AlignedGridAlpha (theorem14GridAlpha family) n)
    (Δ := section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin)
    hn65536 hα0 hα4 hk1 hΔc1 hgd1 hga2 hKd (le_of_lt hCup0) rfl hk_logn hLL1 hLLS hSL hlogDc
    hTΔc hGridDimBoundA hGridAlphaLogBoundA
  -- (4) fold the grid formulas onto the named aligned defs (`rfl` lemmas)
  rw [← section96AlignedD0_eq_grid family.toRightDegreeReductionProfile
      (theorem14GridAlpha family) n k DeltaMin,
    ← section96AlignedGridEncDeg_eq (theorem14GridAlpha family) n] at hq0raw
  rw [← section96AlignedInnerDim_eq_grid (theorem14GridAlpha family) n k] at hA5
  -- (5) the `Q` and `capCeil` log envelopes
  have hlogQ := theorem14_log_alignedQ_scaled_le family hLL1 hΔc1 hlogDc hq0raw hA5
  have hCapB : 0 ≤ theorem14CapCeilLogBudget family := theorem14CapCeilLogBudget_nonneg family
  have hlogCap : Real.log ((theorem14FieldBudgetCapCeil family ε : ℕ) : ℝ) ≤
      theorem14CapCeilLogBudget family * ELS0 * S := by
    refine le_trans (theorem14_capCeil_log_le family ε hε0 hε1) ?_
    have h := mul_le_mul_of_nonneg_left hErr hCapB
    rw [← mul_assoc] at h; exact h
  -- (6) Nat reduction: `innerDec ≤ |𝕂|³·Q`
  have hIle := section96AlignedInnerDec_le_cube_mul family.toRightDegreeReductionProfile
    (theorem14GridAlpha family) n k DeltaMin pmin ε (theorem14FieldBudgetScale family ε k)
    subfieldBudgetOfGridDim
  have hK2 : 2 ≤ section96AlignedSubfieldCard family.toRightDegreeReductionProfile
      (theorem14GridAlpha family) n k DeltaMin pmin ε (theorem14FieldBudgetScale family ε k)
      subfieldBudgetOfGridDim :=
    two_le_section96AlignedSubfieldCard family.toRightDegreeReductionProfile
      (theorem14GridAlpha family) n k DeltaMin pmin ε (theorem14FieldBudgetScale family ε k)
      subfieldBudgetOfGridDim
  have hQ1 : 1 ≤ section96AlignedQ family.toRightDegreeReductionProfile
      (theorem14GridAlpha family) n k DeltaMin :=
    one_le_section96AlignedQ family.toRightDegreeReductionProfile
      (theorem14GridAlpha family) n k DeltaMin
  have hCap1 : 1 ≤ theorem14FieldBudgetCapCeil family ε :=
    one_le_theorem14FieldBudgetCapCeil family ε hε0
  set K := section96AlignedSubfieldCard family.toRightDegreeReductionProfile
    (theorem14GridAlpha family) n k DeltaMin pmin ε (theorem14FieldBudgetScale family ε k)
    subfieldBudgetOfGridDim with hKdef
  set Q := section96AlignedQ family.toRightDegreeReductionProfile (theorem14GridAlpha family)
    n k DeltaMin with hQdef
  set capC := theorem14FieldBudgetCapCeil family ε with hcapdef
  have hNat1 : capC *
      section96AlignedInnerDec family.toRightDegreeReductionProfile (theorem14GridAlpha family)
        n k DeltaMin pmin ε (theorem14FieldBudgetScale family ε k)
        subfieldBudgetOfGridDim ^ 10 ≤
      capC * (K ^ 3 * Q) ^ 10 :=
    Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hIle 10)
  -- (7) real log of the reduced product `X = capC·(K³·Q)^{10}`
  have hKR : (0 : ℝ) < ((K : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) hK2
  have hQR : (0 : ℝ) < ((Q : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hQ1
  have hcapR : (0 : ℝ) < ((capC : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hCap1
  have hX1 : 1 ≤ capC * (K ^ 3 * Q) ^ 10 :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega)
      (pow_ne_zero _ (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))))
  have hXR : (0 : ℝ) < ((capC * (K ^ 3 * Q) ^ 10 : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hX1
  have hXsplit : Real.log ((capC * (K ^ 3 * Q) ^ 10 : ℕ) : ℝ) =
      Real.log ((capC : ℕ) : ℝ) + 30 * Real.log ((K : ℕ) : ℝ)
        + 10 * Real.log ((Q : ℕ) : ℝ) := by
    have hc : ((capC * (K ^ 3 * Q) ^ 10 : ℕ) : ℝ) =
        ((capC : ℕ) : ℝ) * (((K : ℕ) : ℝ) ^ (3 : ℕ) * ((Q : ℕ) : ℝ)) ^ (10 : ℕ) := by
      push_cast; ring
    rw [hc, Real.log_mul (ne_of_gt hcapR)
        (ne_of_gt (pow_pos (mul_pos (pow_pos hKR 3) hQR) 10)),
      Real.log_pow, Real.log_mul (ne_of_gt (pow_pos hKR 3)) (ne_of_gt hQR), Real.log_pow]
    push_cast; ring
  have hlogX : Real.log ((capC * (K ^ 3 * Q) ^ 10 : ℕ) : ℝ) ≤
      theorem14AlignedRegimeConstantAt family ELS0 Kd * S := by
    rw [hXsplit]
    unfold theorem14AlignedRegimeConstantAt
    linarith [hlogCap, hlogK, hlogQ]
  -- (8) the concrete regime comparison at `n ≥ n₀`
  have hM : 0 ≤ theorem14AlignedRegimeConstantAt family ELS0 Kd :=
    theorem14AlignedRegimeConstantAt_nonneg family hELS0 hKd0
  have hα1 : theorem14GridAlpha family ≤ 1 := le_trans hα4 (by norm_num)
  have hcore := section96_regime_logPow_le
    (M := theorem14AlignedRegimeConstantAt family ELS0 Kd)
    (α := theorem14GridAlpha family) (Bs := Bs) (n := n) hα1 hM hBs0 hBs_lt hn0
  -- (9) pass to the natural-number bound `2^{E−1} ≤ D0`
  set E := max 1 ⌈Real.rpow (Real.logb 2 (n : ℝ)) (theorem14GridAlpha family)⌉₊ with hE
  have hE1 : 1 ≤ E := le_max_left _ _
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hEge' : ⌈Real.rpow (Real.logb 2 (n : ℝ)) (theorem14GridAlpha family)⌉₊ ≤ E := by
    rw [hE]; exact le_max_right _ _
  have hEge : Real.rpow (Real.logb 2 (n : ℝ)) (theorem14GridAlpha family) ≤ (E : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hEge')
  have hEcast : ((E - 1 : ℕ) : ℝ) = (E : ℝ) - 1 := by
    rw [Nat.cast_sub hE1]; norm_num
  have hPpos : (0 : ℝ) < ((2 ^ (E - 1) : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (by norm_num : (0 : ℕ) < 2) (E - 1)
  have hlogP : Real.log ((2 ^ (E - 1) : ℕ) : ℝ) = ((E - 1 : ℕ) : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]; norm_num
  have hlogle : Real.log ((capC * (K ^ 3 * Q) ^ 10 : ℕ) : ℝ) ≤
      Real.log ((2 ^ (E - 1) : ℕ) : ℝ) := by
    rw [hlogP, hEcast]
    have h1 : Real.rpow (Real.logb 2 (n : ℝ)) (theorem14GridAlpha family) * Real.log 2 ≤
        (E : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hEge (le_of_lt hlog2)
    linarith [hlogX, hcore, h1]
  have hXP : capC * (K ^ 3 * Q) ^ 10 ≤ 2 ^ (E - 1) := by
    have h := Real.exp_le_exp.mpr hlogle
    rw [Real.exp_log hXR, Real.exp_log hPpos] at h
    exact_mod_cast h
  -- (10) finish through `D0`
  have hpad := section96Aligned_two_pow_le_D0 family.toRightDegreeReductionProfile
    (theorem14GridAlpha family) n k DeltaMin
  rw [← hE] at hpad
  have hC1 : 1 ≤ section96AlignedC family.toRightDegreeReductionProfile
      (theorem14GridAlpha family) n k DeltaMin (theorem14FieldBudgetScale family ε k) :=
    one_le_section96AlignedC family.toRightDegreeReductionProfile
      (theorem14GridAlpha family) n k DeltaMin (theorem14FieldBudgetScale family ε k)
  refine le_trans hNat1 (le_trans hXP (le_trans hpad (le_trans (Nat.le_succ _) ?_)))
  exact Nat.le_mul_of_pos_left _ (lt_of_lt_of_le one_pos hC1)


set_option maxHeartbeats 400000 in
/-- The asymptotic comparison: for `n ≥ theorem14AlignedN0 family`,
`capCeil · innerDec^{10} ≤ C·(D0+1)` at the aligned parameters. Proof: `innerDec ≤ |𝕂|³·Q`
(the `alignedInnerDecodingDegree_le` cancellation with the concrete polylog `Q`),
`log(capCeil·(|𝕂|³·Q)^{10}) ≤ M·loglog n` (the capCeil/`|𝕂|`/`Q` log envelopes at
`M = theorem14AlignedRegimeConstant`), the regime comparison
`M·loglog n + log 2 ≤ (logb 2 n)^α·log 2` (`section96_regime_loglog_le` at the explicit
threshold `theorem14AlignedN0`), and the natural-number bound
`2^{max 1 ⌈ℓ^α⌉₊ − 1} ≤ D0 ≤ C·(D0+1)` (`section96Aligned_two_pow_le_D0`). -/
theorem theorem14_aligned_capCeil_le
    (family : BipartiteExpanderFamily) {n k DeltaMin pmin : ℕ} {ε : ℝ}
    (subfieldBudgetOfGridDim : ℕ → ℕ)
    (hn0 : theorem14AlignedN0 family ≤ n) (hk1 : 1 ≤ k) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hErr : errorLogScale ε ≤
      theorem14ErrorLogToLoglogConstant family * Real.log (Real.log (n : ℝ)))
    (hks : (k : ℝ) ≤ section96TupleScale (theorem14GridAlpha family) n)
    (hΔc1 : 1 ≤ section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin)
    (hlogDc : Real.log
        ((section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin : ℕ) : ℝ) ≤
      theorem14DeltaEnvelopeConstant family * Real.log (Real.log (n : ℝ)))
    (hlogp : Real.log ((2 * max 1 pmin : ℕ) : ℝ) ≤
      theorem14RightAlphabetConstant family * errorLogScale ε)
    (hS1 : 1 ≤ subfieldBudgetOfGridDim (section96AlignedGridDim (theorem14GridAlpha family) n))
    (hSubMin : PCP.logNatSize
        (subfieldBudgetOfGridDim (section96AlignedGridDim (theorem14GridAlpha family) n)) ≤
      theorem14SubfieldMinLogConstant family.toRightDegreeReductionProfile * errorLogScale ε
        + 2 * Real.log
            ((section96AlignedGridDim (theorem14GridAlpha family) n ^ 10 : ℕ) : ℝ)) :
    theorem14FieldBudgetCapCeil family ε *
        section96AlignedInnerDec family.toRightDegreeReductionProfile
          (theorem14GridAlpha family) n k DeltaMin pmin ε
          (theorem14FieldBudgetScale family ε k) subfieldBudgetOfGridDim ^ 10 ≤
      section96AlignedC family.toRightDegreeReductionProfile (theorem14GridAlpha family) n k
          DeltaMin (theorem14FieldBudgetScale family ε k) *
        (section96AlignedD0 family.toRightDegreeReductionProfile (theorem14GridAlpha family)
            n k DeltaMin + 1) := by
  classical
  have hn65536 : 65536 ≤ n := le_trans (theorem14AlignedN0_ge_65536 family) hn0
  have hn16 : 16 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hα0 : 0 < theorem14GridAlpha family := theorem14GridAlpha_pos family
  have hα4 : theorem14GridAlpha family ≤ 1 / 4 := theorem14GridAlpha_le_quarter family
  have hLL1 : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := section96_loglog_ge_one_nat hn16
  have hLL0 : (0 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := le_trans zero_le_one hLL1
  -- (2) the `|𝕂|` log envelope
  have hlogK := theorem14_logK_aligned_le family subfieldBudgetOfGridDim hn65536 hk1 hε0 hε1
    hErr hks hΔc1 hlogDc hlogp hS1 hSubMin
  -- (3) grid data at the aligned parameters (q0 pure-loglog conjunct + innerDim atom)
  have hgd1 : 1 ≤ section96AlignedGridDim (theorem14GridAlpha family) n :=
    le_trans (by norm_num) (section96AlignedGridDim_ge_five _ n)
  have hga2 : 2 ≤ section96AlignedGridAlpha (theorem14GridAlpha family) n :=
    two_le_section96AlignedGridAlpha _ n
  have hKd : 0 ≤ theorem14DeltaEnvelopeConstant family :=
    theorem14DeltaEnvelopeConstant_nonneg family
  have hCup0 : 0 < theorem14ProfileTUpper family.toRightDegreeReductionProfile :=
    theorem14ProfileTUpper_pos _
  have hk_logn : (k : ℝ) ≤ 2 * Real.log (n : ℝ) :=
    le_trans hks (section96_tupleScale_le_two_logn hn16 (le_trans hα4 (by norm_num)))
  have hTΔc := theorem14ProfileT_le_upper_mul family.toRightDegreeReductionProfile hΔc1
  have hGridDimBoundA := section96AlignedGridDim_le_real (theorem14GridAlpha family) n
    (lt_of_le_of_lt hα4 (by norm_num)) hn2
  have hGridAlphaLogBoundA := section96AlignedGridAlpha_logb_le (theorem14GridAlpha family)
    n hα0 hn2
  obtain ⟨-, hq0raw, -⟩ := section96_log_gridFieldData
    (α := theorem14GridAlpha family) (n := n) (k := k)
    (j := k + family.toRightDegreeReductionProfile.T
      (section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin))
    (TΔ := family.toRightDegreeReductionProfile.T
      (section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin))
    (gridDim := section96AlignedGridDim (theorem14GridAlpha family) n)
    (gridAlpha := section96AlignedGridAlpha (theorem14GridAlpha family) n)
    (Δ := section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin)
    hn65536 hα0 hα4 hk1 hΔc1 hgd1 hga2 hKd (le_of_lt hCup0) rfl hk_logn hlogDc hTΔc
    hGridDimBoundA hGridAlphaLogBoundA
  obtain ⟨-, -, -, -, hA5, -, -, -, -⟩ := section96_grid_atoms
    (α := theorem14GridAlpha family) (n := n) (k := k)
    (j := k + family.toRightDegreeReductionProfile.T
      (section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin))
    (TΔ := family.toRightDegreeReductionProfile.T
      (section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin))
    (gridDim := section96AlignedGridDim (theorem14GridAlpha family) n)
    (gridAlpha := section96AlignedGridAlpha (theorem14GridAlpha family) n)
    (Δ := section96DeltaChoice family.toRightDegreeReductionProfile DeltaMin)
    hn65536 hα0 hα4 hk1 hΔc1 hgd1 hga2 hKd (le_of_lt hCup0) rfl hk_logn hlogDc hTΔc
    hGridDimBoundA hGridAlphaLogBoundA
  -- (4) fold the grid formulas onto the named aligned defs (`rfl` lemmas)
  rw [← section96AlignedD0_eq_grid family.toRightDegreeReductionProfile
      (theorem14GridAlpha family) n k DeltaMin,
    ← section96AlignedGridEncDeg_eq (theorem14GridAlpha family) n] at hq0raw
  rw [← section96AlignedInnerDim_eq_grid (theorem14GridAlpha family) n k] at hA5
  -- (5) the `Q` and `capCeil` log envelopes
  have hlogQ := theorem14_log_alignedQ_le family hn16 hΔc1 hlogDc hq0raw hA5
  have hCapB : 0 ≤ theorem14CapCeilLogBudget family := theorem14CapCeilLogBudget_nonneg family
  have hlogCap : Real.log ((theorem14FieldBudgetCapCeil family ε : ℕ) : ℝ) ≤
      theorem14CapCeilLogBudget family * theorem14ErrorLogToLoglogConstant family
        * Real.log (Real.log (n : ℝ)) := by
    refine le_trans (theorem14_capCeil_log_le family ε hε0 hε1) ?_
    have h := mul_le_mul_of_nonneg_left hErr hCapB
    rw [← mul_assoc] at h; exact h
  -- (6) Nat reduction: `innerDec ≤ |𝕂|³·Q`
  have hIle := section96AlignedInnerDec_le_cube_mul family.toRightDegreeReductionProfile
    (theorem14GridAlpha family) n k DeltaMin pmin ε (theorem14FieldBudgetScale family ε k)
    subfieldBudgetOfGridDim
  have hK2 : 2 ≤ section96AlignedSubfieldCard family.toRightDegreeReductionProfile
      (theorem14GridAlpha family) n k DeltaMin pmin ε (theorem14FieldBudgetScale family ε k)
      subfieldBudgetOfGridDim :=
    two_le_section96AlignedSubfieldCard family.toRightDegreeReductionProfile
      (theorem14GridAlpha family) n k DeltaMin pmin ε (theorem14FieldBudgetScale family ε k)
      subfieldBudgetOfGridDim
  have hQ1 : 1 ≤ section96AlignedQ family.toRightDegreeReductionProfile
      (theorem14GridAlpha family) n k DeltaMin :=
    one_le_section96AlignedQ family.toRightDegreeReductionProfile
      (theorem14GridAlpha family) n k DeltaMin
  have hCap1 : 1 ≤ theorem14FieldBudgetCapCeil family ε :=
    one_le_theorem14FieldBudgetCapCeil family ε hε0
  set K := section96AlignedSubfieldCard family.toRightDegreeReductionProfile
    (theorem14GridAlpha family) n k DeltaMin pmin ε (theorem14FieldBudgetScale family ε k)
    subfieldBudgetOfGridDim with hKdef
  set Q := section96AlignedQ family.toRightDegreeReductionProfile (theorem14GridAlpha family)
    n k DeltaMin with hQdef
  set capC := theorem14FieldBudgetCapCeil family ε with hcapdef
  have hNat1 : capC *
      section96AlignedInnerDec family.toRightDegreeReductionProfile (theorem14GridAlpha family)
        n k DeltaMin pmin ε (theorem14FieldBudgetScale family ε k)
        subfieldBudgetOfGridDim ^ 10 ≤
      capC * (K ^ 3 * Q) ^ 10 :=
    Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hIle 10)
  -- (7) real log of the reduced product `X = capC·(K³·Q)^{10}`
  have hKR : (0 : ℝ) < ((K : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) hK2
  have hQR : (0 : ℝ) < ((Q : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hQ1
  have hcapR : (0 : ℝ) < ((capC : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hCap1
  have hX1 : 1 ≤ capC * (K ^ 3 * Q) ^ 10 :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega)
      (pow_ne_zero _ (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))))
  have hXR : (0 : ℝ) < ((capC * (K ^ 3 * Q) ^ 10 : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hX1
  have hXsplit : Real.log ((capC * (K ^ 3 * Q) ^ 10 : ℕ) : ℝ) =
      Real.log ((capC : ℕ) : ℝ) + 30 * Real.log ((K : ℕ) : ℝ)
        + 10 * Real.log ((Q : ℕ) : ℝ) := by
    have hc : ((capC * (K ^ 3 * Q) ^ 10 : ℕ) : ℝ) =
        ((capC : ℕ) : ℝ) * (((K : ℕ) : ℝ) ^ (3 : ℕ) * ((Q : ℕ) : ℝ)) ^ (10 : ℕ) := by
      push_cast; ring
    rw [hc, Real.log_mul (ne_of_gt hcapR)
        (ne_of_gt (pow_pos (mul_pos (pow_pos hKR 3) hQR) 10)),
      Real.log_pow, Real.log_mul (ne_of_gt (pow_pos hKR 3)) (ne_of_gt hQR), Real.log_pow]
    push_cast; ring
  have hlogX : Real.log ((capC * (K ^ 3 * Q) ^ 10 : ℕ) : ℝ) ≤
      theorem14AlignedRegimeConstant family * Real.log (Real.log (n : ℝ)) := by
    rw [hXsplit]
    unfold theorem14SubfieldEnvelopeConstant at hlogK
    unfold theorem14AlignedQLogConstant at hlogQ
    unfold theorem14AlignedRegimeConstant theorem14AlignedRegimeConstantAt
    linarith [hlogCap, hlogK, hlogQ]
  -- (8) the concrete regime comparison at `n ≥ n₀`
  have hM : 0 ≤ theorem14AlignedRegimeConstant family :=
    theorem14AlignedRegimeConstant_nonneg family
  have hα1 : theorem14GridAlpha family ≤ 1 := le_trans hα4 (by norm_num)
  have hcore := section96_regime_loglog_le (M := theorem14AlignedRegimeConstant family)
    (α := theorem14GridAlpha family) (n := n) hα0 hα1 hM hn0
  -- (9) pass to the natural-number bound `2^{E−1} ≤ D0`
  set E := max 1 ⌈Real.rpow (Real.logb 2 (n : ℝ)) (theorem14GridAlpha family)⌉₊ with hE
  have hE1 : 1 ≤ E := le_max_left _ _
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hEge' : ⌈Real.rpow (Real.logb 2 (n : ℝ)) (theorem14GridAlpha family)⌉₊ ≤ E := by
    rw [hE]; exact le_max_right _ _
  have hEge : Real.rpow (Real.logb 2 (n : ℝ)) (theorem14GridAlpha family) ≤ (E : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hEge')
  have hEcast : ((E - 1 : ℕ) : ℝ) = (E : ℝ) - 1 := by
    rw [Nat.cast_sub hE1]; norm_num
  have hPpos : (0 : ℝ) < ((2 ^ (E - 1) : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (by norm_num : (0 : ℕ) < 2) (E - 1)
  have hlogP : Real.log ((2 ^ (E - 1) : ℕ) : ℝ) = ((E - 1 : ℕ) : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]; norm_num
  have hlogle : Real.log ((capC * (K ^ 3 * Q) ^ 10 : ℕ) : ℝ) ≤
      Real.log ((2 ^ (E - 1) : ℕ) : ℝ) := by
    rw [hlogP, hEcast]
    have h1 : Real.rpow (Real.logb 2 (n : ℝ)) (theorem14GridAlpha family) * Real.log 2 ≤
        (E : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hEge (le_of_lt hlog2)
    linarith [hlogX, hcore, h1]
  have hXP : capC * (K ^ 3 * Q) ^ 10 ≤ 2 ^ (E - 1) := by
    have h := Real.exp_le_exp.mpr hlogle
    rw [Real.exp_log hXR, Real.exp_log hPpos] at h
    exact_mod_cast h
  -- (10) finish through `D0`
  have hpad := section96Aligned_two_pow_le_D0 family.toRightDegreeReductionProfile
    (theorem14GridAlpha family) n k DeltaMin
  rw [← hE] at hpad
  have hC1 : 1 ≤ section96AlignedC family.toRightDegreeReductionProfile
      (theorem14GridAlpha family) n k DeltaMin (theorem14FieldBudgetScale family ε k) :=
    one_le_section96AlignedC family.toRightDegreeReductionProfile
      (theorem14GridAlpha family) n k DeltaMin (theorem14FieldBudgetScale family ε k)
  refine le_trans hNat1 (le_trans hXP (le_trans hpad (le_trans (Nat.le_succ _) ?_)))
  exact Nat.le_mul_of_pos_left _ (lt_of_lt_of_le one_pos hC1)
/-- Theorem 14, one instance: for `α = theorem14GridAlpha family ≤ 1/4`, every tuple collection in
the Theorem-14 parameter range with `n ≥ theorem14AlignedN0 family` has a binary bipartite LDRC
with `δ_min = ε` and the uniform size, alphabet, degree, soundness and list-size bounds at the
Theorem 14 constants.

The proof runs the §9.6 large-prime selector and the §9.5 balanced construction (with the
low-degree-test inputs of Theorem 18 supplied by `theorem14BalancedData`/`theorem14LdDataInner`),
extracts the §9.5 edge-reading algorithm, and converts it to a binary bipartite LDRC via
Corollary 17 (`edgeReadingConstruction_to_binary_with_deltaMin_and_polynomialListMax`). The
uniform bounds come from the selector estimates and the bounds of the §9.5 construction. -/
theorem theorem14InstanceData_of_chain
    (family : BipartiteExpanderFamily)
    {α : ℝ} (hα_pos : 0 < α) (hα_quarter : α ≤ 1 / 4)
    (hαeq : α = theorem14GridAlpha family)
    {n k N : ℕ} (tuple : Fin N → Fin k → Fin n) {ε : ℝ}
    (h : section96ParameterRange α n k ε)
    (hn0 : theorem14AlignedN0 family ≤ n) :
    Nonempty (Theorem14InstanceData α theorem14Overhead
      theorem14SoundnessConstant (theorem14SizeConstant family)
      (theorem14LeftAlphabetConstant family) (theorem14LeftAlphabetExponent family)
      (theorem14RightAlphabetConstant family)
      (theorem14LeftDegreeConstant family) (theorem14LeftDegreeExponent family)
      (theorem14RightDegreeConstant family)
      theorem14ListMaxConstant theorem14ListMaxExponent
      (theorem14SizeThreshold family)
      tuple ε) := by
  -- Dispatch the empty tuple collection (`N = 0`) by the trivial degenerate instance; the
  -- §9.6 construction below handles `N ≥ 1` (and only needs `0 < N` to feed the balanced
  -- curve record's `tupleCount_pos`).
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · subst hN0
    exact ⟨theorem14InstanceData_trivial_zero family tuple h
      theorem14ListMaxConstant theorem14ListMaxExponent
      theorem14ListMaxConstant_ge_one theorem14ListMaxExponent_nonneg⟩
  -- §9.6 large-prime selector.  The prime lower bound combines the admissibility
  -- budget `p ≥ 65` with the Theorem-14 `ε`-budget for the raw `L` term.  The selector floors are
  -- top-level definitions (`Theorem14.Budgets` for the field budgets, `Theorem14.DeltaBudgets` for
  -- the prime, Δ and subfield floors); the local names below abbreviate them.
  let innerConstT14 : ℝ := theorem14InnerConstT14 family
  let innerLExponentT14 : ℝ := theorem14InnerLExponentT14
  let innerDeltaExponentT14 : ℝ := theorem14InnerDeltaExponentT14 family
  let outerDistanceExponentT14 : ℝ := theorem14OuterDistanceExponentT14
  let outerRMRRConstT14 : ℝ := theorem14OuterRMRRConstT14 family
  let outerRMRRRpowConstT14 : ℝ := theorem14OuterRMRRRpowConstT14 family
  let outerRMRRFieldExponentT14 : ℝ := theorem14OuterRMRRFieldExponentT14
  let outerRMRRDeltaExponentT14 : ℝ := theorem14OuterRMRRDeltaExponentT14 family
  let outerRMRRDimensionSubfieldExponentT14 : ℝ := theorem14OuterRMRRDimensionSubfieldExponentT14
  let outerRMRRDimensionDecodingExponentT14 : ℝ := theorem14OuterRMRRDimensionDecodingExponentT14
  let outerRMRRDimensionConstT14 : ℝ := theorem14OuterRMRRDimensionConstT14 family
  let outerAbsorptionExponentT14 : ℝ := theorem14OuterAbsorptionExponentT14
  let outerAbsorptionScaleT14 : ℝ := theorem14OuterAbsorptionScaleT14
  let outerAbsorptionErrorT14 : ℝ := theorem14OuterAbsorptionErrorT14 ε
  let outerTargetScaleT14 : ℝ := theorem14OuterTargetScaleT14
  let outerScaledErrorT14 : ℝ := theorem14OuterScaledErrorT14 ε
  let outerScaledAbsorptionErrorT14 : ℝ := theorem14OuterScaledAbsorptionErrorT14 ε
  let outerAbsorptionRMRRConstT14 : ℝ := theorem14OuterAbsorptionRMRRConstT14 family
  let outerAbsorptionDimensionConstT14 : ℝ := theorem14OuterAbsorptionDimensionConstT14 family
  let outerAbsorptionFieldExponentT14 : ℝ := theorem14OuterAbsorptionFieldExponentT14
  let outerAbsorptionSubfieldExponentT14 : ℝ := theorem14OuterAbsorptionSubfieldExponentT14
  let outerAbsorptionDecodingExponentT14 : ℝ := theorem14OuterAbsorptionDecodingExponentT14
  let outerAbsorptionDeltaExponentT14 : ℝ := theorem14OuterAbsorptionDeltaExponentT14 family
  let pBaseBudgetT14 : ℕ := theorem14PBaseBudgetT14 ε
  let pInnerBudgetT14 : ℕ := theorem14PInnerBudgetT14 family ε
  -- §9.4 inner δ_min witness constant `Cval = max(√2,(1/c_T)^{1-α})` (field-independent).
  let cvalT14 : ℝ := theorem14CvalT14 family
  let pminT14 : ℕ := theorem14PminT14 family ε
  let outerRawDeltaBudgetT14 : ℕ := theorem14OuterRawDeltaBudgetT14 family ε
  let deltaMinCoreT14 : ℕ := theorem14DeltaMinCoreT14 family ε
  let outerAbsorptionDeltaBudgetT14 : ℕ := theorem14OuterAbsorptionDeltaBudgetT14 family ε
  let deltaMinT14 : ℕ := theorem14DeltaMinT14 family ε
  let subfieldBaseMinT14 : ℕ := theorem14SubfieldBaseMinT14 family ε
  let subfieldOuterAbsorptionBudgetT14 : ℕ → ℕ :=
    theorem14SubfieldOuterAbsorptionBudgetT14 family ε
  let subfieldMinT14 : ℕ → ℕ := theorem14SubfieldMinT14 family ε
  let outerDistanceBudgetT14 : ℕ → ℕ := theorem14OuterDistanceBudgetT14 ε
  let outerRMRRFieldBudgetT14 : ℕ → ℕ → ℕ := theorem14OuterRMRRFieldBudgetT14 family ε k
  let outerRMRRDimensionSubfieldBudgetT14 : ℕ → ℕ :=
    theorem14OuterRMRRDimensionSubfieldBudgetT14 family ε
  -- `innerDec` = the §16 inner reader's polylogarithmic decoding degree
  -- (`decodingDegree / ((k+1)·gridEncDeg)`, degree-0 in `h`).  The inner RMRR dimension/decoding
  -- δ_min budgets are scaled to `innerDec` (so `innerDec^{10}`/`innerDec^{6}` are polylog) instead
  -- of the degree-1-in-`h` outer decoding degree `d'`.
  let outerRMRRDimensionDecodingBudgetT14 : ℕ → ℕ :=
    theorem14OuterRMRRDimensionDecodingBudgetT14 family ε
  let fieldBudgetCoreT14 : ℕ → ℕ → ℕ → ℕ := theorem14FieldBudgetCoreT14 family ε k
  let outerAbsorptionFieldBudgetT14 : ℕ → ℕ := theorem14OuterAbsorptionFieldBudgetT14 family ε k
  -- §9.1 outer-absorption decoding summand: the mixed δ_min term is `m^{5/32}·(d'/F)^{1/32}` with
  -- `m = gridDim` (polylog) and `d' = decodingDegree` (degree 1 in `h`).  Its exact field floor is
  -- `gridDim^5·d'` (almost linear), rather than `d'^6 ≈ h^6`.
  let outerAbsorptionDimensionDecodingBudgetT14 : ℕ → ℕ → ℕ :=
    theorem14OuterAbsorptionDimensionDecodingBudgetT14 family ε
  let fieldBudgetT14 : ℕ → ℕ → ℕ → ℕ → ℕ := theorem14FieldBudgetT14 family ε k
  -- The §9.4 inner code / δ_min selector hypotheses follow from `pminT14 ≥ pInnerBudgetT14` and
  -- `deltaMinT14 ≥` the inner Δ budget, so they need no further prime or Δ floor.
  have hε0 : 0 < ε := h.2.2.2.1
  have hε1 : ε < 1 := h.2.2.2.2.2
  -- The floor-free core of the parameter range: everything the §9.6 aligned selector and its
  -- lemmas use. Isolating it lets the Theorem-5 low-error regime, whose range caps `errorLogScale
  -- ε` instead of flooring `ε`, share the whole selector layer.
  have hcore : section96CoreParameterRange α n k ε := h.toCore
  have hcvalT14_nonneg : 0 ≤ cvalT14 := theorem14CvalT14_nonneg family
  have hcvalT14_ge_one : 1 ≤ cvalT14 := theorem14CvalT14_ge_one family
  have hαlt1 : family.toRightDegreeReductionProfile.alpha < 1 :=
    family.toRightDegreeReductionProfile.alpha_lt_one
  -- `262145 ≤ pInnerBudgetT14 ≤ pminT14` (the inner prime budget base `4·Cval/ε ≥ 4√2 > 5` raised
  -- to `1/innerLExponentT14 = 9444 ≥ 8` exceeds `5^8 = 390625 > 262145`).
  have hpInnerBudget_le_pmin : pInnerBudgetT14 ≤ pminT14 :=
    theorem14PInnerBudgetT14_le_pmin family ε
  have hpInnerCode : 262145 ≤ pminT14 := theorem14_pminT14_innerCode family ε hε0 hε1
  have hpmin_innerDelta :
      cvalT14 * Real.rpow (1 / (pminT14 : ℝ)) (1 / 12) < 1 / 4 :=
    theorem14_pminT14_innerDelta family ε hε0 hε1
  have hDeltaInnerBudget_le :
      theorem14RealRpowBudgetMin ε innerConstT14 innerDeltaExponentT14 ≤ deltaMinT14 :=
    theorem14_innerDeltaBudget_le_deltaMin family ε
  have hDeltaMin_innerDelta :
      cvalT14 *
        Real.rpow (1 / (deltaMinT14 : ℝ))
          (1 - family.toRightDegreeReductionProfile.alpha) < 1 / 4 :=
    theorem14_deltaMinT14_innerDelta family ε hε0 hε1
  have hDeltaMin_pos : 1 ≤ deltaMinT14 := theorem14_deltaMinT14_pos family ε hε0
  -- §9.6 aligned grid selector.  The selector is a definition (`section96AlignedGridSelection`, in
  -- `Theorem14.AlignedSelector`) with `rfl`-transparent projections; its properties are separate
  -- lemmas.  It takes `d' := |𝔽|/C`, so the Theorem-18 window `hMD` follows directly from
  -- `section96Aligned_hMD`.
  let budgetScaleFnT14 : ℕ → ℕ → ℕ := theorem14FieldBudgetScale family ε k
  let selGrid : Section96SelectedGridParametersFor family.toRightDegreeReductionProfile
      α n k N ε :=
    section96AlignedGridSelection family.toRightDegreeReductionProfile α hα_pos hα_quarter
      n k N ε hcore pminT14 deltaMinT14 subfieldMinT14 budgetScaleFnT14
      hpInnerCode hDeltaMin_pos hpmin_innerDelta hDeltaMin_innerDelta
  have hpSel : pminT14 ≤ selGrid.toSel.selected.fieldPrime :=
    section96AlignedGridSelection_pmin_le family.toRightDegreeReductionProfile hα_pos
      hα_quarter n k N ε hcore pminT14 deltaMinT14 subfieldMinT14 budgetScaleFnT14 hpInnerCode
      hDeltaMin_pos hpmin_innerDelta hDeltaMin_innerDelta
  have hDeltaBudget :
      deltaMinT14 ≤ selGrid.toSel.selected.Delta :=
    section96AlignedGridSelection_DeltaMin_le family.toRightDegreeReductionProfile hα_pos
      hα_quarter n k N ε hcore pminT14 deltaMinT14 subfieldMinT14 budgetScaleFnT14 hpInnerCode
      hDeltaMin_pos hpmin_innerDelta hDeltaMin_innerDelta
  have hDeltaCoreBudget :
      deltaMinCoreT14 ≤ selGrid.toSel.selected.Delta :=
    le_trans (le_max_left _ _) hDeltaBudget
  have hDeltaCodeBudget :
      theorem14ReciprocalCodeBudgetMin ε ≤ selGrid.toSel.selected.Delta :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hDeltaCoreBudget
  have hDeltaInnerBudget :
      theorem14RealRpowBudgetMin ε innerConstT14 innerDeltaExponentT14 ≤
        selGrid.toSel.selected.Delta :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hDeltaCoreBudget
  have hDeltaOuterRMRRBudget :
      theorem14RealRpowBudgetMin ε outerRMRRRpowConstT14 outerRMRRDeltaExponentT14 ≤
        selGrid.toSel.selected.Delta :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hDeltaCoreBudget)
  have hDeltaOuterRMRRScaledBudget :
      theorem14RealRpowBudgetMin outerScaledErrorT14 outerRMRRRpowConstT14
          outerRMRRDeltaExponentT14 ≤
        selGrid.toSel.selected.Delta :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hDeltaCoreBudget)
  have hDeltaOuterAbsorptionBudget :
      theorem14RealRpowBudgetMin outerAbsorptionErrorT14 outerAbsorptionRMRRConstT14
          outerAbsorptionDeltaExponentT14 ≤
        selGrid.toSel.selected.Delta :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hDeltaBudget)
  have hDeltaOuterAbsorptionScaledBudget :
      theorem14RealRpowBudgetMin outerScaledAbsorptionErrorT14 outerAbsorptionRMRRConstT14
          outerAbsorptionDeltaExponentT14 ≤
        selGrid.toSel.selected.Delta :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hDeltaBudget)
  have hSubfieldBudget :
      subfieldMinT14 selGrid.gridDim ≤
        selGrid.toSel.selected.fieldPrime ^ selGrid.toSel.selected.subfieldDegree :=
    section96AlignedGridSelection_subfieldBudget_le family.toRightDegreeReductionProfile hα_pos
      hα_quarter n k N ε hcore pminT14 deltaMinT14 subfieldMinT14 budgetScaleFnT14 hpInnerCode
      hDeltaMin_pos hpmin_innerDelta hDeltaMin_innerDelta
  have hSubfieldBaseBudget :
      subfieldBaseMinT14 ≤
        selGrid.toSel.selected.fieldPrime ^ selGrid.toSel.selected.subfieldDegree :=
    le_trans (le_max_left _ _) hSubfieldBudget
  have hSubfieldCodeBudget :
      theorem14ReciprocalCodeBudgetMin ε ≤
        selGrid.toSel.selected.fieldPrime ^ selGrid.toSel.selected.subfieldDegree :=
    le_trans (le_max_left _ _) hSubfieldBaseBudget
  have hSubfieldInnerBudget :
      theorem14RealRpowBudgetMin ε innerConstT14 1 ≤
        selGrid.toSel.selected.fieldPrime ^ selGrid.toSel.selected.subfieldDegree :=
    le_trans (le_max_right _ _) hSubfieldBaseBudget
  have hSubfieldOuterAbsorptionBudget :
      theorem14ScaledFieldRealRpowBudgetMin outerAbsorptionErrorT14
          outerAbsorptionDimensionConstT14 outerAbsorptionSubfieldExponentT14
          (selGrid.gridDim ^ (10 : ℕ)) ≤
        selGrid.toSel.selected.fieldPrime ^ selGrid.toSel.selected.subfieldDegree :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hSubfieldBudget)
  have hSubfieldOuterAbsorptionScaledBudget :
      theorem14ScaledFieldRealRpowBudgetMin outerScaledAbsorptionErrorT14
          outerAbsorptionDimensionConstT14 outerAbsorptionSubfieldExponentT14
          (selGrid.gridDim ^ (10 : ℕ)) ≤
        selGrid.toSel.selected.fieldPrime ^ selGrid.toSel.selected.subfieldDegree :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hSubfieldBudget)
  have hDeltaMinLog :
      PCP.logNatSize deltaMinT14 ≤
        theorem14DeltaMinLogConstant family.toRightDegreeReductionProfile * errorLogScale ε :=
    theorem14_deltaMinT14_logNatSize_le family ε hε0 hε1
  -- Aligned field-budget coverage.  The fold `fieldBudgetT14 ≤ max budgetCap (budgetScale·d')`
  -- (`theorem14FieldBudgetT14_le`) and the aligned window (`budgetScale ≤ C`, `C·d' ≤ |𝔽|`, cap ≤
  -- `C·(D0+1) ≤ |𝔽|`) via `section96Aligned_requestedFieldBudget_le`.  The cap side `hasympt` is
  -- the loglog-versus-power comparison, an `n ≥ n₀` parameter-range fact.
  have hasympt :
      theorem14FieldBudgetCapCeil family ε *
          section96AlignedInnerDec family.toRightDegreeReductionProfile α n k deltaMinT14
            pminT14 ε budgetScaleFnT14 subfieldMinT14 ^ 10 ≤
        section96AlignedC family.toRightDegreeReductionProfile α n k deltaMinT14
            budgetScaleFnT14 *
          (section96AlignedD0 family.toRightDegreeReductionProfile α n k deltaMinT14 + 1) := by
    -- The asymptotic comparison, from `hn0 : theorem14AlignedN0 family ≤ n` (the paper's "for
    -- sufficiently large n", with an explicit threshold) via `theorem14_aligned_capCeil_le`
    -- (`innerDec ≤ |𝕂|³·Q`, the capCeil/|𝕂|/Q log envelopes and `section96_regime_loglog_le`).
    have hn65536 : 65536 ≤ n := le_trans (theorem14AlignedN0_ge_65536 family) hn0
    have hn16 : 16 ≤ n := by omega
    have hεS : 1 / ε ≤ section96TupleScale (theorem14GridAlpha family) n := by
      rw [← hαeq]; exact theorem14_range_one_div_le_tupleScale h
    have hks : (k : ℝ) ≤ section96TupleScale (theorem14GridAlpha family) n := by
      have hk_le := h.2.2.1; rw [hαeq] at hk_le; exact hk_le
    have hΔc1 : 1 ≤ section96DeltaChoice family.toRightDegreeReductionProfile deltaMinT14 :=
      (section96DeltaChoice_bounds family.toRightDegreeReductionProfile deltaMinT14).2.1
    have hErrBridge : errorLogScale ε ≤
        theorem14ErrorLogToLoglogConstant family * Real.log (Real.log (n : ℝ)) :=
      theorem14_range_errorLog_le_loglog family (hαeq ▸ h) hn16
    have hΔchain :
        PCP.logNatSize
            (section96DeltaChoice family.toRightDegreeReductionProfile deltaMinT14) ≤
          theorem14Section96DeltaChoiceLogConstant family.toRightDegreeReductionProfile
              (theorem14DeltaMinLogConstant family.toRightDegreeReductionProfile)
            * errorLogScale ε :=
      theorem14_section96DeltaChoice_log_le family.toRightDegreeReductionProfile hε0
        hDeltaMinLog
    have hΔpos : (0 : ℝ) <
        (section96DeltaChoice family.toRightDegreeReductionProfile deltaMinT14 : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hΔc1
    have hlogDc : Real.log
        ((section96DeltaChoice family.toRightDegreeReductionProfile deltaMinT14 : ℕ) : ℝ) ≤
        theorem14DeltaEnvelopeConstant family * Real.log (Real.log (n : ℝ)) := by
      have hlogle : Real.log
          ((section96DeltaChoice family.toRightDegreeReductionProfile deltaMinT14 : ℕ) : ℝ) ≤
          PCP.logNatSize
            (section96DeltaChoice family.toRightDegreeReductionProfile deltaMinT14) := by
        unfold PCP.logNatSize
        exact Real.log_le_log hΔpos (by exact_mod_cast Nat.le_max_left _ _)
      have hDCLC_pos : 0 < theorem14Section96DeltaChoiceLogConstant
          family.toRightDegreeReductionProfile
          (theorem14DeltaMinLogConstant family.toRightDegreeReductionProfile) :=
        theorem14Section96DeltaChoiceLogConstant_pos _ _
      calc
        Real.log
            ((section96DeltaChoice family.toRightDegreeReductionProfile deltaMinT14 : ℕ) : ℝ)
            ≤ PCP.logNatSize
                (section96DeltaChoice family.toRightDegreeReductionProfile deltaMinT14) :=
              hlogle
        _ ≤ theorem14Section96DeltaChoiceLogConstant family.toRightDegreeReductionProfile
                (theorem14DeltaMinLogConstant family.toRightDegreeReductionProfile)
              * errorLogScale ε := hΔchain
        _ ≤ theorem14Section96DeltaChoiceLogConstant family.toRightDegreeReductionProfile
                (theorem14DeltaMinLogConstant family.toRightDegreeReductionProfile)
              * (theorem14ErrorLogToLoglogConstant family * Real.log (Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hErrBridge (le_of_lt hDCLC_pos)
        _ = theorem14DeltaEnvelopeConstant family * Real.log (Real.log (n : ℝ)) := by
            unfold theorem14DeltaEnvelopeConstant; ring
    have hlogp : Real.log ((2 * max 1 pminT14 : ℕ) : ℝ) ≤
        theorem14RightAlphabetConstant family * errorLogScale ε := by
      refine le_trans (logNatSize_nat_log_le (by omega : 1 ≤ 2 * max 1 pminT14)) ?_
      refine theorem14_rightAlphabetPrime_log_le family hε0 hε1 ?_
      change 2 * max 1 pminT14 ≤ 2 * max 1 pminT14
      exact le_refl _
    have hgd1A : 1 ≤ section96AlignedGridDim (theorem14GridAlpha family) n :=
      le_trans (by norm_num) (section96AlignedGridDim_ge_five _ n)
    have hRpow1 : 1 ≤ theorem14RealRpowBudgetMin ε innerConstT14 1 := by
      unfold theorem14RealRpowBudgetMin
      rw [Nat.one_le_ceil_iff]
      exact Real.rpow_pos_of_pos
        (div_pos (theorem14InnerAbsorptionConstant_pos _) hε0) _
    have hS1 : 1 ≤ subfieldMinT14 (section96AlignedGridDim (theorem14GridAlpha family) n) := by
      dsimp only [subfieldMinT14, subfieldBaseMinT14]
      exact le_trans hRpow1 (le_trans (le_max_right _ _) (le_max_left _ _))
    have hSubMin : PCP.logNatSize
        (subfieldMinT14 (section96AlignedGridDim (theorem14GridAlpha family) n)) ≤
        theorem14SubfieldMinLogConstant family.toRightDegreeReductionProfile
            * errorLogScale ε
          + 2 * Real.log
              ((section96AlignedGridDim (theorem14GridAlpha family) n ^ 10 : ℕ) : ℝ) :=
      theorem14_subfieldMinT14_logNatSize_le family hε0 hε1 hgd1A
    rw [hαeq]
    exact theorem14_aligned_capCeil_le family subfieldMinT14 hn0 h.2.1 hε0 hε1 hErrBridge hks hΔc1
      hlogDc hlogp hS1 hSubMin
  have hFieldBudgetAll :
      fieldBudgetT14 selGrid.toSel.selected.source.decodingDegree
          selGrid.toSel.selected.Delta
          (selGrid.toSel.selected.source.decodingDegree /
            ((k + 1) * selGrid.toSel.selected.source.encodingDegree))
          selGrid.toSel.selected.source.dimension ≤
        selGrid.toSel.selected.source.fieldCard := by
    -- Fold the selector projections to the named aligned defs: instantiate the
    -- selector equations locally (unifies through the `selGrid` let), then rewrite: composite
    -- `innerDec` first (its pattern contains the component projections), then the components.
    have eInner :
        selGrid.toSel.selected.source.decodingDegree /
            ((k + 1) * selGrid.toSel.selected.source.encodingDegree) =
          section96AlignedInnerDec family.toRightDegreeReductionProfile α n k deltaMinT14
            pminT14 ε budgetScaleFnT14 subfieldMinT14 :=
      section96AlignedGridSelection_innerDec_eq family.toRightDegreeReductionProfile hα_pos
        hα_quarter n k N ε hcore pminT14 deltaMinT14 subfieldMinT14 budgetScaleFnT14 hpInnerCode
        hDeltaMin_pos hpmin_innerDelta hDeltaMin_innerDelta
    have eDec :
        selGrid.toSel.selected.source.decodingDegree =
          section96AlignedDecodingDegree family.toRightDegreeReductionProfile α n k deltaMinT14
            pminT14 ε budgetScaleFnT14 subfieldMinT14 :=
      section96AlignedGridSelection_source_decodingDegree family.toRightDegreeReductionProfile
        hα_pos hα_quarter n k N ε hcore pminT14 deltaMinT14 subfieldMinT14 budgetScaleFnT14
        hpInnerCode hDeltaMin_pos hpmin_innerDelta hDeltaMin_innerDelta
    have eDim :
        selGrid.toSel.selected.source.dimension = section96AlignedGridDim α n :=
      section96AlignedGridSelection_source_dimension family.toRightDegreeReductionProfile
        hα_pos hα_quarter n k N ε hcore pminT14 deltaMinT14 subfieldMinT14 budgetScaleFnT14
        hpInnerCode hDeltaMin_pos hpmin_innerDelta hDeltaMin_innerDelta
    have eCard :
        selGrid.toSel.selected.source.fieldCard =
          section96AlignedFieldCard family.toRightDegreeReductionProfile α n k deltaMinT14
            pminT14 ε budgetScaleFnT14 subfieldMinT14 :=
      section96AlignedGridSelection_source_fieldCard family.toRightDegreeReductionProfile
        hα_pos hα_quarter n k N ε hcore pminT14 deltaMinT14 subfieldMinT14 budgetScaleFnT14
        hpInnerCode hDeltaMin_pos hpmin_innerDelta hDeltaMin_innerDelta
    have eDelta :
        selGrid.toSel.selected.Delta =
          section96DeltaChoice family.toRightDegreeReductionProfile deltaMinT14 :=
      section96AlignedGridSelection_Delta family.toRightDegreeReductionProfile hα_pos
        hα_quarter n k N ε hcore pminT14 deltaMinT14 subfieldMinT14 budgetScaleFnT14 hpInnerCode
        hDeltaMin_pos hpmin_innerDelta hDeltaMin_innerDelta
    rw [eInner, eDec, eDim, eCard, eDelta]
    exact section96Aligned_requestedFieldBudget_le family.toRightDegreeReductionProfile α n k
      deltaMinT14 pminT14 ε budgetScaleFnT14 subfieldMinT14
      (theorem14FieldBudgetT14_le family ε k _ _ _ _ _
        (one_le_section96AlignedDecodingDegree family.toRightDegreeReductionProfile α n k
          deltaMinT14 pminT14 ε budgetScaleFnT14 subfieldMinT14)
        (le_refl _))
      (theorem14FieldBudgetCap_le_target family ε _ _ _
        (one_le_section96AlignedInnerDec family.toRightDegreeReductionProfile α n k
          deltaMinT14 pminT14 ε budgetScaleFnT14 subfieldMinT14)
        hasympt)
  have hFieldCoreBudget :
      fieldBudgetCoreT14 selGrid.toSel.selected.source.decodingDegree
          selGrid.toSel.selected.Delta
          (selGrid.toSel.selected.source.decodingDegree /
            ((k + 1) * selGrid.toSel.selected.source.encodingDegree)) ≤
        selGrid.toSel.selected.source.fieldCard :=
    le_trans (le_max_left _ _) hFieldBudgetAll
  have hFieldBudget :
      theorem14FieldBudgetMin ε selGrid.toSel.selected.source.decodingDegree ≤
        selGrid.toSel.selected.source.fieldCard := by
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hFieldCoreBudget
  have hDistanceFieldBudget :
      16 * selGrid.toSel.selected.source.decodingDegree + 1 ≤
        selGrid.toSel.selected.source.fieldCard := by
    exact le_trans (le_max_left _ _) hFieldCoreBudget
  have hCodeFieldBudget :
      theorem14FieldCodeBudgetMin ε
          (selGrid.toSel.selected.source.decodingDegree * k * selGrid.toSel.selected.Delta) ≤
        selGrid.toSel.selected.source.fieldCard := by
    exact le_trans
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
      hFieldCoreBudget
  have hInnerFieldBudget :
      theorem14ScaledFieldRealRpowBudgetMin ε innerConstT14 1
          (selGrid.toSel.selected.source.decodingDegree * k * selGrid.toSel.selected.Delta) ≤
        selGrid.toSel.selected.source.fieldCard := by
    exact le_trans
      (le_trans
          (le_trans
            (le_trans (le_max_left _ _) (le_max_right _ _))
            (le_max_right _ _))
          (le_max_right _ _))
      hFieldCoreBudget
  have hOuterDistanceFieldBudgetAll :
      outerDistanceBudgetT14 selGrid.toSel.selected.source.decodingDegree ≤
        selGrid.toSel.selected.source.fieldCard := by
    exact le_trans
      (le_trans
        (le_trans
          (le_trans
            (le_trans (le_max_left _ _) (le_max_right _ _))
            (le_max_right _ _))
          (le_max_right _ _))
        (le_max_right _ _))
      hFieldCoreBudget
  have hOuterDistanceFieldBudget :
      theorem14ScaledFieldRealRpowBudgetMin ε 4 outerDistanceExponentT14
          selGrid.toSel.selected.source.decodingDegree ≤
        selGrid.toSel.selected.source.fieldCard :=
    le_trans (le_max_left _ _) hOuterDistanceFieldBudgetAll
  have hOuterDistanceScaledFieldBudget :
      theorem14ScaledFieldRealRpowBudgetMin outerScaledErrorT14 4 outerDistanceExponentT14
          selGrid.toSel.selected.source.decodingDegree ≤
        selGrid.toSel.selected.source.fieldCard :=
    le_trans (le_max_right _ _) hOuterDistanceFieldBudgetAll
  have hOuterRMRRFieldBudgetAll :
      outerRMRRFieldBudgetT14 selGrid.toSel.selected.source.decodingDegree
          selGrid.toSel.selected.Delta ≤
        selGrid.toSel.selected.source.fieldCard := by
    let d' := selGrid.toSel.selected.source.decodingDegree
    let Δ := selGrid.toSel.selected.Delta
    let innerDec := selGrid.toSel.selected.source.decodingDegree /
      ((k + 1) * selGrid.toSel.selected.source.encodingDegree)
    let bDistance := outerDistanceBudgetT14 d'
    let bOuter := outerRMRRFieldBudgetT14 d' Δ
    let bDimSub := outerRMRRDimensionSubfieldBudgetT14 innerDec
    let bDimDec := outerRMRRDimensionDecodingBudgetT14 innerDec
    change bOuter ≤ selGrid.toSel.selected.source.fieldCard
    calc
      bOuter ≤ max bOuter (max bDimSub bDimDec) := le_max_left _ _
      _ ≤ max bDistance (max bOuter (max bDimSub bDimDec)) := le_max_right _ _
      _ ≤ max (theorem14ScaledFieldRealRpowBudgetMin ε innerConstT14 1 (d' * k * Δ))
            (max bDistance (max bOuter (max bDimSub bDimDec))) := le_max_right _ _
      _ ≤ max (theorem14FieldCodeBudgetMin ε (d' * k * Δ))
            (max (theorem14ScaledFieldRealRpowBudgetMin ε innerConstT14 1 (d' * k * Δ))
              (max bDistance (max bOuter (max bDimSub bDimDec)))) := le_max_right _ _
      _ ≤ max (theorem14FieldBudgetMin ε d')
            (max (theorem14FieldCodeBudgetMin ε (d' * k * Δ))
              (max (theorem14ScaledFieldRealRpowBudgetMin ε innerConstT14 1 (d' * k * Δ))
                (max bDistance (max bOuter (max bDimSub bDimDec))))) := le_max_right _ _
      _ ≤ fieldBudgetCoreT14 d' Δ innerDec := by
            dsimp [fieldBudgetCoreT14, bDistance, bOuter, bDimSub, bDimDec, theorem14FieldBudgetCoreT14]
            exact le_max_right _ _
      _ ≤ selGrid.toSel.selected.source.fieldCard := by
            dsimp [d', Δ, innerDec]
            exact hFieldCoreBudget
  have hOuterRMRRFieldBudget :
      theorem14ScaledFieldRealRpowBudgetMin ε outerRMRRRpowConstT14
          outerRMRRFieldExponentT14
          (selGrid.toSel.selected.source.decodingDegree *
            (k + family.toRightDegreeReductionProfile.T selGrid.toSel.selected.Delta)) ≤
        selGrid.toSel.selected.source.fieldCard :=
    le_trans (le_max_left _ _) hOuterRMRRFieldBudgetAll
  have hOuterRMRRScaledFieldBudget :
      theorem14ScaledFieldRealRpowBudgetMin outerScaledErrorT14 outerRMRRRpowConstT14
          outerRMRRFieldExponentT14
          (selGrid.toSel.selected.source.decodingDegree *
            (k + family.toRightDegreeReductionProfile.T selGrid.toSel.selected.Delta)) ≤
        selGrid.toSel.selected.source.fieldCard :=
    le_trans (le_max_right _ _) hOuterRMRRFieldBudgetAll
  have hOuterRMRRDimensionSubfieldBudgetAll :
      outerRMRRDimensionSubfieldBudgetT14
          (selGrid.toSel.selected.source.decodingDegree /
            ((k + 1) * selGrid.toSel.selected.source.encodingDegree)) ≤
        selGrid.toSel.selected.source.fieldCard := by
    let d' := selGrid.toSel.selected.source.decodingDegree
    let Δ := selGrid.toSel.selected.Delta
    let innerDec := selGrid.toSel.selected.source.decodingDegree /
      ((k + 1) * selGrid.toSel.selected.source.encodingDegree)
    let bDistance := outerDistanceBudgetT14 d'
    let bOuter := outerRMRRFieldBudgetT14 d' Δ
    let bDimSub := outerRMRRDimensionSubfieldBudgetT14 innerDec
    let bDimDec := outerRMRRDimensionDecodingBudgetT14 innerDec
    change bDimSub ≤ selGrid.toSel.selected.source.fieldCard
    calc
      bDimSub ≤ max bDimSub bDimDec := le_max_left _ _
      _ ≤ max bOuter (max bDimSub bDimDec) := le_max_right _ _
      _ ≤ max bDistance (max bOuter (max bDimSub bDimDec)) := le_max_right _ _
      _ ≤ max (theorem14ScaledFieldRealRpowBudgetMin ε innerConstT14 1 (d' * k * Δ))
            (max bDistance (max bOuter (max bDimSub bDimDec))) := le_max_right _ _
      _ ≤ max (theorem14FieldCodeBudgetMin ε (d' * k * Δ))
            (max (theorem14ScaledFieldRealRpowBudgetMin ε innerConstT14 1 (d' * k * Δ))
              (max bDistance (max bOuter (max bDimSub bDimDec)))) := le_max_right _ _
      _ ≤ max (theorem14FieldBudgetMin ε d')
            (max (theorem14FieldCodeBudgetMin ε (d' * k * Δ))
              (max (theorem14ScaledFieldRealRpowBudgetMin ε innerConstT14 1 (d' * k * Δ))
                (max bDistance (max bOuter (max bDimSub bDimDec))))) := le_max_right _ _
      _ ≤ fieldBudgetCoreT14 d' Δ innerDec := by
            dsimp [fieldBudgetCoreT14, bDistance, bOuter, bDimSub, bDimDec, theorem14FieldBudgetCoreT14]
            exact le_max_right _ _
      _ ≤ selGrid.toSel.selected.source.fieldCard := by
            dsimp [d', Δ, innerDec]
            exact hFieldCoreBudget
  have hOuterRMRRDimensionSubfieldBudget :
      theorem14ScaledFieldRealRpowBudgetMin ε outerRMRRDimensionConstT14
          outerRMRRDimensionSubfieldExponentT14
          ((selGrid.toSel.selected.source.decodingDegree /
              ((k + 1) * selGrid.toSel.selected.source.encodingDegree)) ^ (10 : ℕ)) ≤
        selGrid.toSel.selected.source.fieldCard :=
    le_trans (le_max_left _ _) hOuterRMRRDimensionSubfieldBudgetAll
  have hOuterRMRRDimensionSubfieldScaledBudget :
      theorem14ScaledFieldRealRpowBudgetMin outerScaledErrorT14 outerRMRRDimensionConstT14
          outerRMRRDimensionSubfieldExponentT14
          ((selGrid.toSel.selected.source.decodingDegree /
              ((k + 1) * selGrid.toSel.selected.source.encodingDegree)) ^ (10 : ℕ)) ≤
        selGrid.toSel.selected.source.fieldCard :=
    le_trans (le_max_right _ _) hOuterRMRRDimensionSubfieldBudgetAll
  have hOuterRMRRDimensionDecodingBudgetAll :
      outerRMRRDimensionDecodingBudgetT14
          (selGrid.toSel.selected.source.decodingDegree /
            ((k + 1) * selGrid.toSel.selected.source.encodingDegree)) ≤
        selGrid.toSel.selected.source.fieldCard := by
    let d' := selGrid.toSel.selected.source.decodingDegree
    let Δ := selGrid.toSel.selected.Delta
    let innerDec := selGrid.toSel.selected.source.decodingDegree /
      ((k + 1) * selGrid.toSel.selected.source.encodingDegree)
    let bDistance := outerDistanceBudgetT14 d'
    let bOuter := outerRMRRFieldBudgetT14 d' Δ
    let bDimSub := outerRMRRDimensionSubfieldBudgetT14 innerDec
    let bDimDec := outerRMRRDimensionDecodingBudgetT14 innerDec
    change bDimDec ≤ selGrid.toSel.selected.source.fieldCard
    calc
      bDimDec ≤ max bDimSub bDimDec := le_max_right _ _
      _ ≤ max bOuter (max bDimSub bDimDec) := le_max_right _ _
      _ ≤ max bDistance (max bOuter (max bDimSub bDimDec)) := le_max_right _ _
      _ ≤ max (theorem14ScaledFieldRealRpowBudgetMin ε innerConstT14 1 (d' * k * Δ))
            (max bDistance (max bOuter (max bDimSub bDimDec))) := le_max_right _ _
      _ ≤ max (theorem14FieldCodeBudgetMin ε (d' * k * Δ))
            (max (theorem14ScaledFieldRealRpowBudgetMin ε innerConstT14 1 (d' * k * Δ))
              (max bDistance (max bOuter (max bDimSub bDimDec)))) := le_max_right _ _
      _ ≤ max (theorem14FieldBudgetMin ε d')
            (max (theorem14FieldCodeBudgetMin ε (d' * k * Δ))
              (max (theorem14ScaledFieldRealRpowBudgetMin ε innerConstT14 1 (d' * k * Δ))
                (max bDistance (max bOuter (max bDimSub bDimDec))))) := le_max_right _ _
      _ ≤ fieldBudgetCoreT14 d' Δ innerDec := by
            dsimp [fieldBudgetCoreT14, bDistance, bOuter, bDimSub, bDimDec, theorem14FieldBudgetCoreT14]
            exact le_max_right _ _
      _ ≤ selGrid.toSel.selected.source.fieldCard := by
            dsimp [d', Δ, innerDec]
            exact hFieldCoreBudget
  have hOuterRMRRDimensionDecodingBudget :
      theorem14ScaledFieldRealRpowBudgetMin ε outerRMRRDimensionConstT14
          outerRMRRDimensionDecodingExponentT14
          ((selGrid.toSel.selected.source.decodingDegree /
              ((k + 1) * selGrid.toSel.selected.source.encodingDegree)) ^ (6 : ℕ)) ≤
        selGrid.toSel.selected.source.fieldCard :=
    le_trans (le_max_left _ _) hOuterRMRRDimensionDecodingBudgetAll
  have hOuterRMRRDimensionDecodingScaledBudget :
      theorem14ScaledFieldRealRpowBudgetMin outerScaledErrorT14 outerRMRRDimensionConstT14
          outerRMRRDimensionDecodingExponentT14
          ((selGrid.toSel.selected.source.decodingDegree /
              ((k + 1) * selGrid.toSel.selected.source.encodingDegree)) ^ (6 : ℕ)) ≤
        selGrid.toSel.selected.source.fieldCard :=
    le_trans (le_max_right _ _) hOuterRMRRDimensionDecodingBudgetAll
  have hOuterAbsorptionFieldBudgetAll :
      outerAbsorptionFieldBudgetT14 selGrid.toSel.selected.source.decodingDegree ≤
        selGrid.toSel.selected.source.fieldCard := by
    let d' := selGrid.toSel.selected.source.decodingDegree
    let Δ := selGrid.toSel.selected.Delta
    let innerDec := selGrid.toSel.selected.source.decodingDegree /
      ((k + 1) * selGrid.toSel.selected.source.encodingDegree)
    let gridDim := selGrid.toSel.selected.source.dimension
    let bField := outerAbsorptionFieldBudgetT14 d'
    let bDimDec := outerAbsorptionDimensionDecodingBudgetT14 d' gridDim
    change bField ≤ selGrid.toSel.selected.source.fieldCard
    calc
      bField ≤ max bField bDimDec := le_max_left _ _
      _ ≤ fieldBudgetT14 d' Δ innerDec gridDim := by
            dsimp [fieldBudgetT14, bField, bDimDec, theorem14FieldBudgetT14]
            exact le_max_right _ _
      _ ≤ selGrid.toSel.selected.source.fieldCard := by
            dsimp [d', Δ, innerDec, gridDim]
            exact hFieldBudgetAll
  have hOuterAbsorptionFieldBudget :
      theorem14ScaledFieldRealRpowBudgetMin outerAbsorptionErrorT14
          outerAbsorptionRMRRConstT14 outerAbsorptionFieldExponentT14
          (selGrid.toSel.selected.source.decodingDegree * k) ≤
        selGrid.toSel.selected.source.fieldCard :=
    le_trans (le_max_left _ _) hOuterAbsorptionFieldBudgetAll
  have hOuterAbsorptionScaledFieldBudget :
      theorem14ScaledFieldRealRpowBudgetMin outerScaledAbsorptionErrorT14
          outerAbsorptionRMRRConstT14 outerAbsorptionFieldExponentT14
          (selGrid.toSel.selected.source.decodingDegree * k) ≤
        selGrid.toSel.selected.source.fieldCard :=
    le_trans (le_max_right _ _) hOuterAbsorptionFieldBudgetAll
  have hOuterAbsorptionDimensionDecodingBudgetAll :
      outerAbsorptionDimensionDecodingBudgetT14 selGrid.toSel.selected.source.decodingDegree
          selGrid.toSel.selected.source.dimension ≤
        selGrid.toSel.selected.source.fieldCard := by
    let d' := selGrid.toSel.selected.source.decodingDegree
    let Δ := selGrid.toSel.selected.Delta
    let innerDec := selGrid.toSel.selected.source.decodingDegree /
      ((k + 1) * selGrid.toSel.selected.source.encodingDegree)
    let gridDim := selGrid.toSel.selected.source.dimension
    let bField := outerAbsorptionFieldBudgetT14 d'
    let bDimDec := outerAbsorptionDimensionDecodingBudgetT14 d' gridDim
    change bDimDec ≤ selGrid.toSel.selected.source.fieldCard
    calc
      bDimDec ≤ max bField bDimDec := le_max_right _ _
      _ ≤ fieldBudgetT14 d' Δ innerDec gridDim := by
            dsimp [fieldBudgetT14, bField, bDimDec, theorem14FieldBudgetT14]
            exact le_max_right _ _
      _ ≤ selGrid.toSel.selected.source.fieldCard := by
            dsimp [d', Δ, innerDec, gridDim]
            exact hFieldBudgetAll
  have hOuterAbsorptionDimensionDecodingBudget :
      theorem14ScaledFieldRealRpowBudgetMin outerAbsorptionErrorT14
          outerAbsorptionDimensionConstT14 outerAbsorptionDecodingExponentT14
          (selGrid.toSel.selected.source.dimension ^ (5 : ℕ) *
            selGrid.toSel.selected.source.decodingDegree) ≤
        selGrid.toSel.selected.source.fieldCard :=
    le_trans (le_max_left _ _) hOuterAbsorptionDimensionDecodingBudgetAll
  have hOuterAbsorptionDimensionDecodingScaledBudget :
      theorem14ScaledFieldRealRpowBudgetMin outerScaledAbsorptionErrorT14
          outerAbsorptionDimensionConstT14 outerAbsorptionDecodingExponentT14
          (selGrid.toSel.selected.source.dimension ^ (5 : ℕ) *
            selGrid.toSel.selected.source.decodingDegree) ≤
        selGrid.toSel.selected.source.fieldCard :=
    le_trans (le_max_right _ _) hOuterAbsorptionDimensionDecodingBudgetAll
  have hDelta_eq_choice :
      selGrid.toSel.selected.Delta =
        section96DeltaChoice family.toRightDegreeReductionProfile deltaMinT14 :=
    section96AlignedGridSelection_Delta family.toRightDegreeReductionProfile hα_pos hα_quarter
      n k N ε hcore pminT14 deltaMinT14 subfieldMinT14 budgetScaleFnT14 hpInnerCode hDeltaMin_pos
      hpmin_innerDelta hDeltaMin_innerDelta
  have hpUpper :
      selGrid.toSel.selected.fieldPrime ≤ 2 * max 1 pminT14 :=
    section96AlignedGridSelection_prime_le family.toRightDegreeReductionProfile hα_pos
      hα_quarter n k N ε hcore pminT14 deltaMinT14 subfieldMinT14 budgetScaleFnT14 hpInnerCode
      hDeltaMin_pos hpmin_innerDelta hDeltaMin_innerDelta
  -- §9.6 grid floor values, used by the `loglog n` size facts.
  have hGridDimBound :
      (selGrid.gridDim : ℝ) ≤ Real.rpow (Real.logb 2 (n : ℝ)) (1 - α) + 6 :=
    section96AlignedGridSelection_gridDim_le_real family.toRightDegreeReductionProfile hα_pos
      hα_quarter n k N ε hcore pminT14 deltaMinT14 subfieldMinT14 budgetScaleFnT14 hpInnerCode
      hDeltaMin_pos hpmin_innerDelta hDeltaMin_innerDelta
  have hGridAlphaLogBound :
      Real.logb 2 (selGrid.gridAlpha : ℝ) ≤ Real.rpow (Real.logb 2 (n : ℝ)) α + 1 :=
    section96AlignedGridSelection_gridAlpha_logb_le family.toRightDegreeReductionProfile
      hα_pos hα_quarter n k N ε hcore pminT14 deltaMinT14 subfieldMinT14 budgetScaleFnT14
      hpInnerCode hDeltaMin_pos hpmin_innerDelta hDeltaMin_innerDelta
  -- Floor values of the aligned selector: `subfieldFloor = max (4C²) (max
  -- p²⌈(1/ε)^1574⌉ (max structural requested))` and `fieldTarget = max Bindep (C·(D0+1))`.  The
  -- decoding degree `d' = |𝔽|/C` is not given by a grid formula; it is only bounded below by
  -- `section96GridDecodingDegree …` (`hD0_le_sel`).
  have hSubfieldBoundVal :
      selGrid.subfieldBound =
        section96AlignedSubfieldFloor family.toRightDegreeReductionProfile α n k deltaMinT14
          pminT14 ε budgetScaleFnT14 subfieldMinT14 :=
    section96AlignedGridSelection_subfieldBound family.toRightDegreeReductionProfile hα_pos
      hα_quarter n k N ε hcore pminT14 deltaMinT14 subfieldMinT14 budgetScaleFnT14 hpInnerCode
      hDeltaMin_pos hpmin_innerDelta hDeltaMin_innerDelta
  have hDeltaFieldDegreeBudgetVal : selGrid.deltaFieldDegreeBudget = 0 :=
    section96AlignedGridSelection_deltaFieldDegreeBudget family.toRightDegreeReductionProfile
      hα_pos hα_quarter n k N ε hcore pminT14 deltaMinT14 subfieldMinT14 budgetScaleFnT14
      hpInnerCode hDeltaMin_pos hpmin_innerDelta hDeltaMin_innerDelta
  have hD0_le_sel :
      section96GridDecodingDegree k
          (k + family.toRightDegreeReductionProfile.T selGrid.toSel.selected.Delta)
          (selGrid.gridDim * (selGrid.gridAlpha - 1))
          selGrid.toSel.selected.Delta ≤
        selGrid.toSel.selected.source.decodingDegree :=
    section96AlignedGridSelection_D0_le family.toRightDegreeReductionProfile hα_pos hα_quarter
      n k N ε hcore pminT14 deltaMinT14 subfieldMinT14 budgetScaleFnT14 hpInnerCode hDeltaMin_pos
      hpmin_innerDelta hDeltaMin_innerDelta
  have hFieldBoundVal :
      selGrid.fieldBound =
        section96AlignedFieldTarget family.toRightDegreeReductionProfile α n k deltaMinT14
          budgetScaleFnT14 :=
    section96AlignedGridSelection_fieldBound family.toRightDegreeReductionProfile hα_pos
      hα_quarter n k N ε hcore pminT14 deltaMinT14 subfieldMinT14 budgetScaleFnT14 hpInnerCode
      hDeltaMin_pos hpmin_innerDelta hDeltaMin_innerDelta
  have hp65 : 65 ≤ selGrid.toSel.selected.fieldPrime :=
    le_trans (le_max_left _ _) hpSel
  have hpPrimeBudget :
      theorem14PrimeBudgetMin ε ≤ selGrid.toSel.selected.fieldPrime :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
      hpSel
  have hpPrimeCodeBudget :
      theorem14PrimeCodeBudgetMin ε ≤ selGrid.toSel.selected.fieldPrime :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
      hpSel
  have hpPrimeInnerBudget :
      pInnerBudgetT14 ≤ selGrid.toSel.selected.fieldPrime :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpSel
  set sel := selGrid.toSel with hsel
  -- §9.6 low-degree-test field-regularity floors (`hFreg`), from the grid selector's exposed
  -- `section96GridFieldBound` outer/inner degree-root absorption terms.
  have hFregF_sel :
      1048576 * sel.selected.source.dimension * sel.selected.source.decodingDegree ≤
        sel.selected.source.fieldCard := by
    rw [hsel]; exact selGrid.hFregFloor
  have hFregInner_sel :
      1048576 * sel.selected.toInnerRealization.fst.source.dimension *
          sel.selected.toInnerRealization.fst.source.decodingDegree ≤
        sel.selected.source.fieldCard := by
    rw [hsel]; exact selGrid.hFregInnerFloor
  -- §9.6 grid window `|𝔽|² < 8·|𝕂|·d'²` (the `hMD` hypothesis of the balanced Theorem 18), directly
  -- from the aligned selector (`section96Aligned_hMD`: `|𝕂| ≥ 4C²` and `d' = |𝔽|/C`).
  have hMDF_sel :
      sel.selected.source.fieldCard ^ 2 <
        8 * (sel.selected.fieldPrime ^ sel.selected.subfieldDegree) *
          sel.selected.source.decodingDegree ^ 2 := by
    rw [hsel]
    exact section96AlignedGridSelection_hMD family.toRightDegreeReductionProfile hα_pos
      hα_quarter n k N ε hcore pminT14 deltaMinT14 subfieldMinT14 budgetScaleFnT14 hpInnerCode
      hDeltaMin_pos hpmin_innerDelta hDeltaMin_innerDelta
  -- `0 < tupleCount` for the balanced curve record, from the `N ≥ 1` branch and `tupleCount = N`.
  have hNsel : 0 < (lemma91ToLemma82Input sel.selected.toOuterRealization.fst).tupleCount := by
    show 0 < sel.selected.toOuterRealization.fst.tupleCount
    rw [Section96SelectedParameters.toOuterRealization_tupleCount sel.selected,
      sel.tupleCount_eq]
    exact hNpos
  let outerRealizationT14 := lemma91ToLemma82Realization sel.selected.toOuterRealization.snd
  let _ := outerRealizationT14.fieldK
  let _ := outerRealizationT14.fieldF
  let _ := outerRealizationT14.algebraKF
  let _ := outerRealizationT14.fintypeK
  let _ := outerRealizationT14.fintypeF
  let _ := outerRealizationT14.decEqF
  have hpUpperSel : sel.selected.fieldPrime ≤ 2 * max 1 pminT14 := by
    rw [hsel]
    exact hpUpper
  have hpUpperRightAlphabet :
      sel.selected.fieldPrime ≤
        2 * max 1
          (max 65
            (max
              (max (theorem14PrimeBudgetMin ε) (theorem14PrimeCodeBudgetMin ε))
              (theorem14RealRpowBudgetMin ε
                (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile)
                (((1 : ℝ) / 12) * ((1 : ℝ) / 787))))) := by
    change sel.selected.fieldPrime ≤ 2 * max 1 pminT14
    exact hpUpperSel
  -- §9.5 `decoding_condition`/`log_kd_subpower` numerics for the grid selector, from `selGrid`'s
  -- `decoding_condition_poly`/`subpower_*` fields.
  have hdec := section96Grid_decoding_condition family selGrid
  have hsub := section96Grid_subpower family selGrid
  -- The §9.4 Hadamard-arity WLOG budget and the grid-dimension facts, used by
  -- `theorem14_producer_deltaMin_le` (in `Theorem14.ChainDeltaMin`).
  have hadArityBudget := selGrid.hadArity_pow_budget
  rw [← hsel] at hadArityBudget
  have hdimEq : sel.selected.source.dimension = selGrid.gridDim := by
    rw [hsel]; exact selGrid.dimension_eq
  have hgridDimPos : 0 < selGrid.gridDim := by
    by_contra hnot
    have hzero : selGrid.gridDim = 0 := Nat.eq_zero_of_not_pos hnot
    have hcap := selGrid.gridCapacity
    have hn2 : 2 ≤ n := h.1
    rw [hzero, pow_zero] at hcap
    omega
  let input95 := lemma95R2Input_of_selected family sel hdec hsub
  let externals95 : Lemma95R2Externals_balanced family input95 :=
    theorem14Externals95 family sel hdec hsub hFregF_sel hMDF_sel hNsel hFregInner_sel hp65
      hDistanceFieldBudget hadArityBudget
  -- §9.5 balanced construction with the low-degree-test inputs of Theorem 18. Use the transparent
  -- construction (`_def`) so the concrete `δ_min`-exponent caps transport onto `out95`.
  let pd :=
    lemma95_r2ProducerData_balanced_def family input95 externals95
  -- §9.5 edge-reading construction output (transparent `def`, not `Nonempty.some`).
  let out95 :=
    lemma95_output_of_producerData family input95 pd
  -- §9.6 grid binary-associated domain over the §9.5 source domain, transported along
  -- `out95.sourceDomain_eq` onto the algorithm's source domain.
  have assoc : BinaryAssociatedDomain out95.algorithm.sourceDomain n := by
    have a := section96Selected_binaryAssociatedDomain family selGrid
    rw [out95.sourceDomain_eq]
    exact a
  -- Transport `tuple : Fin N → Fin k → Fin n` to the algorithm's (count, arity) indices.
  -- Generalize the algorithm's (count, arity) to opaque nats `Nalg`, `kalg` so they can be
  -- `subst`-ed (they otherwise mention `k`/`N` transitively through `out95`'s index).
  set Nalg := out95.algorithm.tupleCount with hNalg
  set kalg := out95.algorithm.tupleArity with hkalg
  have hcount : Nalg = N := out95.tupleCount_eq
  have harity : kalg = k := out95.tupleArity_eq
  let tupleBin : Fin Nalg → Fin kalg → Fin n :=
    fun i j => tuple (Fin.cast hcount i) (Fin.cast harity j)
  -- §9.6 binary conversion (Corollary 17) with `δ_min = ε` and a polynomial `l_max`.
  obtain ⟨⟨outBin, _hpolyBin⟩⟩ :=
    edgeReadingConstruction_to_binary_with_deltaMin_and_polynomialListMax
      out95.algorithm assoc tupleBin
      -- δ_min ≤ ε absorption (§9.6).  The six-case §18 composition argument is
      -- `theorem14_producer_deltaMin_le` (in `Theorem14.ChainDeltaMin`); it uses only `1 ≤ k`, `0 <
      -- ε` and the selector's budgets, never the parameter range's error floor.
      (theorem14_producer_deltaMin_le family sel hdec hsub hFregF_sel hMDF_sel hNsel
        hFregInner_sel hp65 hDistanceFieldBudget hadArityBudget h.2.1 h.2.2.2.1
        hdimEq hgridDimPos
        hDeltaCodeBudget hDeltaInnerBudget hDeltaOuterRMRRScaledBudget
        hDeltaOuterAbsorptionScaledBudget hSubfieldCodeBudget hSubfieldInnerBudget
        hSubfieldOuterAbsorptionScaledBudget hFieldBudget hCodeFieldBudget hInnerFieldBudget
        hOuterDistanceScaledFieldBudget hOuterRMRRScaledFieldBudget
        hOuterRMRRDimensionSubfieldScaledBudget hOuterRMRRDimensionDecodingScaledBudget
        hOuterAbsorptionScaledFieldBudget hOuterAbsorptionDimensionDecodingScaledBudget
        hpPrimeBudget hpPrimeCodeBudget hpPrimeInnerBudget)
      h.2.2.2.1 h.2.2.2.2.2
      out95.listMax_polynomial
  -- Reindex the binary LDRC from (algorithm arity/count, tupleBin) to (k, N, tuple).
  have htupleHEq : HEq tupleBin tuple :=
    tupleBin_heq harity hcount tuple
  let binaryLDRC : BinaryBipartiteLDRC n k N tuple :=
    binaryBipartiteLDRC_reindex harity hcount htupleHEq outBin.binary
  -- `binaryBipartiteLDRC_reindex` is a `subst`/`rw` transport: it preserves `quality`.
  have hquality : binaryLDRC.quality = outBin.binary.quality :=
    binaryBipartiteLDRC_reindex_quality harity hcount htupleHEq outBin.binary
  have hselectedTCube :
      (((family.toRightDegreeReductionProfile.T input95.input.Delta ^ (3 : ℕ) : ℕ) : ℝ) ≤
        Real.rpow (errorPolyScale ε) (theorem14RightDegreeConstant family)) := by
    have hinputDelta : input95.input.Delta = sel.selected.Delta := by
      rfl
    rw [hinputDelta, hDelta_eq_choice]
    refine theorem14_T_cube_le_errorPolyScale_of_logDelta
      family.toRightDegreeReductionProfile h.2.2.2.1 ?_ ?_
    · exact (section96DeltaChoice_bounds
        family.toRightDegreeReductionProfile deltaMinT14).2.1
    · exact theorem14_section96DeltaChoice_log_le
        family.toRightDegreeReductionProfile h.2.2.2.1 hDeltaMinLog
  refine ⟨{ binary := binaryLDRC
            deltaMin_eq := by rw [hquality]; exact outBin.deltaMin_eq
            listMax_polynomial := by rw [hquality]; exact _hpolyBin
            listMax_bound := ?_
            soundnessConstant_bound := ?_
            size_bound := ?_
            leftAlphabet_bound := ?_
            rightAlphabet_bound := ?_
            leftDegree_bound := ?_
            rightDegree_bound := ?_ }⟩
  · -- The uniform list-size bound: transport `binaryLDRC.quality.listMax.bound` back to the
    -- concrete, transparent `out95.listMax_polynomial` via `outBin.listMax_eq` (a proven `Prop`
    -- field, safe to use post-`obtain` even though `outBin` itself is only known to exist), then
    -- apply the fixed numeral accessors `pd_listMax_constant_eq`/`pd_listMax_exponent_eq`.
    -- (`_hpolyBin.constant`/`.exponent` are not usable here: `_hpolyBin` is an opaque witness
    -- extracted from a `Nonempty`, so its `constant`/`exponent` data fields carry no known value;
    -- only `out95.listMax_polynomial`, a plain `let`-bound term, is transparent enough to compute.)
    intro δ hδ0 hδ1
    have hlm : binaryLDRC.quality.listMax.bound δ = out95.algorithm.quality.listMax.bound δ := by
      rw [hquality]; exact outBin.listMax_eq δ
    rw [hlm]
    have hb := out95.listMax_polynomial.bound δ hδ0 hδ1
    rw [pd_listMax_constant_eq family input95 externals95,
      pd_listMax_exponent_eq family input95 externals95] at hb
    exact hb
  -- Soundness constant: bound the §9.5 output's soundness constant by `theorem14SoundnessConstant`.
  · have hsound :
        binaryLDRC.soundnessConstant = outBin.binary.soundnessConstant :=
      binaryBipartiteLDRC_reindex_soundnessConstant harity hcount htupleHEq outBin.binary
    rw [hsound]
    refine le_trans outBin.soundnessConstant_le ?_
    have h95sound :
        out95.algorithm.soundnessConstant =
          ((2 * pd.geometry.innerSoundnessConstant + 2) + 1) +
            pd.composition.outer.soundnessConstant
              * lemma181TargetThresholdScale pd.composition.toLemma181Input :=
      lemma95_output_algorithm_soundnessConstant_eq family input95 pd
    rw [h95sound]
    have hinner :
        pd.geometry.innerSoundnessConstant ≤ 12 := by
      simpa [pd] using
        lemma95_r2ProducerData_balanced_def_geometry_innerSoundnessConstant_le_twelve
          family input95 externals95
    let outerRealization95 :=
      lemma91ToLemma82Realization externals95.section96.outer.selected.toOuterRealization.snd
    let _ := outerRealization95.fieldK
    let _ := outerRealization95.fieldF
    let _ := outerRealization95.algebraKF
    let _ := outerRealization95.fintypeK
    let _ := outerRealization95.fintypeF
    let _ := outerRealization95.decEqF
    let balance95 : ℝ :=
      externals95.section96.outer.balancedData.regime.balanceConstant
    have houterRaw :
        (lemma95_outerOutput_balanced family input95 externals95.section96).algorithm.soundnessConstant ≤
          (2 * (externals95.section96.outer.ldDataInner.soundnessConstant + 5) + 2) +
            2 * (section10BalancedSoundnessConstant balance95 + 5) := by
      dsimp [balance95]
      exact lemma95_outerOutput_balanced_algorithm_soundnessConstant_le family input95
        externals95.section96
    have hld :
        externals95.section96.outer.ldDataInner.soundnessConstant =
          section10ExactSoundnessConstant := by
      change (theorem14LdDataInner family sel hFregInner_sel).soundnessConstant =
        section10ExactSoundnessConstant
      exact theorem14LdDataInner_soundnessConstant_eq family sel hFregInner_sel
    have hbal :
        balance95 ≤ 1 := by
      dsimp [balance95]
      change (theorem14BalancedData family sel hFregF_sel hMDF_sel hNsel).regime.balanceConstant ≤ 1
      exact theorem14BalancedData_balanceConstant_le family sel hFregF_sel hMDF_sel hNsel
    have houterConst :
        pd.composition.outer.soundnessConstant ≤ theorem14OuterSoundnessConstant := by
      rw [pd.composition_outer_eq]
      rw [lemma95_r2ProducerData_balanced_def_outerOutput]
      refine le_trans houterRaw ?_
      dsimp [theorem14OuterSoundnessConstant, section10BalancedSoundnessConstant]
      rw [hld]
      linarith [hbal]
    -- The list-product scale `Ktarget = theorem14OuterTargetScaleConstant` (a fixed family
    -- constant) multiplies the outer term in the exponent-form soundness constant.
    have hKeq :
        lemma181TargetThresholdScale pd.composition.toLemma181Input =
          (theorem14OuterTargetScaleConstant : ℝ) := by
      simpa [pd] using pd_outerTargetScale_eq family input95 externals95
    have hKnn : (0 : ℝ) ≤ (theorem14OuterTargetScaleConstant : ℝ) := by
      norm_num [theorem14OuterTargetScaleConstant]
    have hmul :
        pd.composition.outer.soundnessConstant * (theorem14OuterTargetScaleConstant : ℝ) ≤
          theorem14OuterSoundnessConstant * (theorem14OuterTargetScaleConstant : ℝ) :=
      mul_le_mul_of_nonneg_right houterConst hKnn
    rw [hKeq]
    dsimp [theorem14SoundnessConstant]
    linarith [hinner, hmul]
  · intro hn₀
    have hsizeReindex :
        BinaryBipartiteLDRC.graphSize binaryLDRC =
          BinaryBipartiteLDRC.graphSize outBin.binary :=
      binaryBipartiteLDRC_reindex_graphSize harity hcount htupleHEq outBin.binary
    rw [hsizeReindex]
    refine le_trans (b := ((out95.algorithm.params.size : ℕ) : ℝ)) ?_ ?_
    · exact_mod_cast outBin.graphSize_le
    · -- Size bound, by reduction to the grid-tied core `theorem14_almostLinearSize_core`.  Every
      -- quantity that could inflate the size (`|F|`, `C`, `cOuter`, `cInner`, `w`, `e`) is pinned
      -- to the §9.6 grid instance `selGrid` and the §9.5 construction `pd` rather than left free;
      -- `selGrid.fieldCard_le` bounds `|F|`.  The linking `(fF, m, kK, Δ, N)` equalities are all
      -- `rfl`:
      --   `fF = input95.input.source.rm.fieldCard = sel.selected.source.fieldCard`,
      --   `m  = input95.input.source.rm.dimension = sel.selected.source.dimension`,
      --   `kK = input95.input.subfieldKCard = p^{g₁}`, `Δ = input95.input.Delta`,
      --   `N  = input95.input.tupleCount`.
      -- The almost-linear accounting is `theorem14_almostLinearSize_factorExponents_grid`, whose
      -- size constant is `theorem14SizeConstant family`, the assembly's `size_C`.  Pin `α =
      -- theorem14GridAlpha family` locally, so the size bound resolves against the family-pinned
      -- `theorem14_sizeCore`.
      subst hαeq
      have hn65536 : 65536 ≤ n := le_trans (le_max_right _ _) hn₀
      have hn16 : 16 ≤ n := le_trans (by norm_num) hn65536
      -- The Δ-log envelope: the ε-side is `theorem14_logSection96DeltaChoice_le_of_bridge`
      -- (range-free); its only regime-specific input is the error-scale bound `hbridge`, the one
      -- place where the range's error floor is used.
      have hε : 0 < ε := h.2.2.2.1
      have hεS : 1 / ε ≤ section96TupleScale (theorem14GridAlpha family) n :=
        theorem14_range_one_div_le_tupleScale h
      have hbridge : errorLogScale ε ≤
          theorem14ErrorLogToLoglogConstant family * Real.log (Real.log (n : ℝ)) :=
        theorem14_range_errorLog_le_loglog family h hn16
      have hlogDelta :
          Real.log (selGrid.toSel.selected.Delta : ℝ) ≤
            theorem14DeltaEnvelopeConstant family * Real.log (Real.log (n : ℝ)) := by
        rw [hDelta_eq_choice]
        refine le_trans
          (theorem14_logSection96DeltaChoice_le_of_bridge family ε hε (h.2.2.2.2.2) hbridge) ?_
        unfold theorem14DeltaEnvelopeConstant
        exact le_of_eq (by ring)
      have hlogKenv :
          Real.log ((selGrid.toSel.selected.fieldPrime ^
              selGrid.toSel.selected.subfieldDegree : ℕ) : ℝ) ≤
            theorem14SubfieldEnvelopeConstant family * Real.log (Real.log (n : ℝ)) := by
        -- The aligned `|𝕂|` log envelope via `theorem14_logK_aligned_le` (terms: `4C²` /
        -- `p²·⌈(1/ε)^1574⌉` / structural / requested `subfieldMinT14`).  `hε`/`hεS` are the error
        -- facts derived for `hlogDelta` above.
        have hε0 : 0 < ε := hε
        have hε1 : ε < 1 := h.2.2.2.2.2
        have hscale_pos : 0 < errorLogScale ε := errorLogScale_pos hε0
        -- Δ-choice log bound (transport the shared `hlogDelta`).
        have hΔc1 : 1 ≤ section96DeltaChoice family.toRightDegreeReductionProfile
            deltaMinT14 := by
          rw [← hDelta_eq_choice]; exact selGrid.toSel.selected.Delta_pos
        have hlogDc : Real.log
            ((section96DeltaChoice family.toRightDegreeReductionProfile deltaMinT14 : ℕ) : ℝ) ≤
            theorem14DeltaEnvelopeConstant family * Real.log (Real.log (n : ℝ)) := by
          rw [← hDelta_eq_choice]; exact hlogDelta
        -- `log(2·max 1 pminT14) ≤ RAC·errorLogScale ε` (right-alphabet lemma at the prime cap).
        have hlogp : Real.log ((2 * max 1 pminT14 : ℕ) : ℝ) ≤
            theorem14RightAlphabetConstant family * errorLogScale ε := by
          refine le_trans (logNatSize_nat_log_le (by omega : 1 ≤ 2 * max 1 pminT14)) ?_
          refine theorem14_rightAlphabetPrime_log_le family hε0 hε1 ?_
          change 2 * max 1 pminT14 ≤ 2 * max 1 pminT14
          exact le_refl _
        -- `gridDim > 0` (from grid capacity `n ≤ gridAlpha^gridDim` and `n ≥ 2`).
        have hgridDim_pos : 0 < selGrid.gridDim := by
          rcases Nat.eq_zero_or_pos selGrid.gridDim with h0 | hpos
          · exfalso
            have hcap := selGrid.gridCapacity
            rw [h0, pow_zero] at hcap
            have : 2 ≤ n := h.1
            omega
          · exact hpos
        -- `1 ≤ S = subfieldMinT14 gridDim` (via the inner real-rpow leaf).
        have hRpow1 : 1 ≤ theorem14RealRpowBudgetMin ε innerConstT14 1 := by
          unfold theorem14RealRpowBudgetMin
          rw [Nat.one_le_ceil_iff]
          exact Real.rpow_pos_of_pos
            (div_pos (theorem14InnerAbsorptionConstant_pos _) hε0) _
        have hS1 : 1 ≤ subfieldMinT14 selGrid.gridDim := by
          dsimp only [subfieldMinT14, subfieldBaseMinT14]
          exact le_trans hRpow1 (le_trans (le_max_right _ _) (le_max_left _ _))
        -- `logNatSize (subfieldMinT14 gridDim) ≤ SMC·errorLogScale ε + 2·log(gridDim^10)`:
        -- `theorem14_subfieldMinT14_logNatSize_le`'s `max`-shape is definitionally
        -- `theorem14SubfieldMinT14 family ε gridDim`.
        have hSubfieldMinLog :
            PCP.logNatSize (subfieldMinT14 selGrid.gridDim) ≤
              theorem14SubfieldMinLogConstant family.toRightDegreeReductionProfile
                  * errorLogScale ε
                + 2 * Real.log ((selGrid.gridDim ^ 10 : ℕ) : ℝ) :=
          theorem14_subfieldMinT14_logNatSize_le family hε0 hε1 hgridDim_pos
        -- Fold the grid dim onto the aligned def and close with the reusable lemma.
        have egd : selGrid.gridDim = section96AlignedGridDim (theorem14GridAlpha family) n :=
          section96AlignedGridSelection_gridDim family.toRightDegreeReductionProfile hα_pos
            hα_quarter n k N ε hcore pminT14 deltaMinT14 subfieldMinT14 budgetScaleFnT14
            hpInnerCode hDeltaMin_pos hpmin_innerDelta hDeltaMin_innerDelta
        rw [egd] at hS1 hSubfieldMinLog
        have eP : selGrid.toSel.selected.fieldPrime = section96AlignedPrime pminT14 :=
          section96AlignedGridSelection_fieldPrime family.toRightDegreeReductionProfile hα_pos
            hα_quarter n k N ε hcore pminT14 deltaMinT14 subfieldMinT14 budgetScaleFnT14
            hpInnerCode hDeltaMin_pos hpmin_innerDelta hDeltaMin_innerDelta
        have eG : selGrid.toSel.selected.subfieldDegree =
            section96AlignedSubfieldDegree family.toRightDegreeReductionProfile
              (theorem14GridAlpha family) n k deltaMinT14 pminT14 ε budgetScaleFnT14
              subfieldMinT14 :=
          section96AlignedGridSelection_subfieldDegree family.toRightDegreeReductionProfile
            hα_pos hα_quarter n k N ε hcore pminT14 deltaMinT14 subfieldMinT14 budgetScaleFnT14
            hpInnerCode hDeltaMin_pos hpmin_innerDelta hDeltaMin_innerDelta
        rw [eP, eG, ← section96AlignedSubfieldCard_eq]
        exact theorem14_logK_aligned_le family subfieldMinT14 hn65536 h.2.1 hε0 hε1 hbridge
          h.2.2.1 hΔc1 hlogDc hlogp hS1 hSubfieldMinLog
      -- Aligned field-card envelope `log|F| ≤ KF·loglog n + (log n)^α`, shared by facts 2 and 8.
      -- The aligned `fieldBound = max Bindep (C·(D0+1))` splits into the §9.6 grid field-bound leaf
      -- and the combined-scale leaf, both at the aligned grid atoms, so no selector
      -- `decodingDegree` equality is needed; `theorem14_fact2_combine` and
      -- `theorem14FieldEnvelopeConstant_ge_aligned` combine them.
      have hlogF :
          Real.log (selGrid.toSel.selected.source.fieldCard : ℝ) ≤
            theorem14FieldEnvelopeConstant family * Real.log (Real.log (n : ℝ)) +
              (Real.log (n : ℝ)) ^ theorem14GridAlpha family := by
        have hk1 : 1 ≤ k := h.2.1
        have hKd : 0 ≤ theorem14DeltaEnvelopeConstant family :=
          theorem14DeltaEnvelopeConstant_nonneg family
        have hCup0 : 0 < theorem14ProfileTUpper family.toRightDegreeReductionProfile :=
          theorem14ProfileTUpper_pos _
        have hk_logn : (k : ℝ) ≤ 2 * Real.log (n : ℝ) :=
          le_trans h.2.2.1 (section96_tupleScale_le_two_logn hn16
            (le_trans (theorem14GridAlpha_le_quarter family) (by norm_num)))
        -- Δ at the choice form (transport the shared `hlogDelta` / `Delta_pos`).
        have hΔ1c : 1 ≤ section96DeltaChoice family.toRightDegreeReductionProfile deltaMinT14 := by
          rw [← hDelta_eq_choice]; exact selGrid.toSel.selected.Delta_pos
        have hlogDeltaC : Real.log
            ((section96DeltaChoice family.toRightDegreeReductionProfile deltaMinT14 : ℕ) : ℝ) ≤
            theorem14DeltaEnvelopeConstant family * Real.log (Real.log (n : ℝ)) := by
          rw [← hDelta_eq_choice]; exact hlogDelta
        have hTΔc := theorem14ProfileT_le_upper_mul family.toRightDegreeReductionProfile hΔ1c
        -- Aligned-atom grid bounds (`h.1 : 2 ≤ n`).
        have hgd1A : 1 ≤ section96AlignedGridDim (theorem14GridAlpha family) n :=
          le_trans (by norm_num) (section96AlignedGridDim_ge_five _ n)
        have hga2A : 2 ≤ section96AlignedGridAlpha (theorem14GridAlpha family) n :=
          two_le_section96AlignedGridAlpha _ n
        have hGridDimBoundA := section96AlignedGridDim_le_real (theorem14GridAlpha family) n
          (lt_of_le_of_lt (theorem14GridAlpha_le_quarter family) (by norm_num)) h.1
        have hGridAlphaLogBoundA := section96AlignedGridAlpha_logb_le (theorem14GridAlpha family)
          n (theorem14GridAlpha_pos family) h.1
        -- §9.6 grid field-data logs at the aligned atoms (no selector-equality rewrite).
        obtain ⟨hlogD, -, hAfield⟩ := section96_log_gridFieldData
          (α := theorem14GridAlpha family) (n := n) (k := k)
          (j := k + family.toRightDegreeReductionProfile.T
            (section96DeltaChoice family.toRightDegreeReductionProfile deltaMinT14))
          (TΔ := family.toRightDegreeReductionProfile.T
            (section96DeltaChoice family.toRightDegreeReductionProfile deltaMinT14))
          (gridDim := section96AlignedGridDim (theorem14GridAlpha family) n)
          (gridAlpha := section96AlignedGridAlpha (theorem14GridAlpha family) n)
          (Δ := section96DeltaChoice family.toRightDegreeReductionProfile deltaMinT14)
          hn65536 hα_pos hα_quarter hk1 hΔ1c hgd1A hga2A hKd (le_of_lt hCup0) rfl hk_logn
          hlogDeltaC hTΔc hGridDimBoundA hGridAlphaLogBoundA
        -- Atoms for the aligned combined-scale leaf (same instantiation).
        obtain ⟨hA1, -, hA3, -, hA5, -, -, -, hAgd⟩ := section96_grid_atoms
          (α := theorem14GridAlpha family) (n := n) (k := k)
          (j := k + family.toRightDegreeReductionProfile.T
            (section96DeltaChoice family.toRightDegreeReductionProfile deltaMinT14))
          (TΔ := family.toRightDegreeReductionProfile.T
            (section96DeltaChoice family.toRightDegreeReductionProfile deltaMinT14))
          (gridDim := section96AlignedGridDim (theorem14GridAlpha family) n)
          (gridAlpha := section96AlignedGridAlpha (theorem14GridAlpha family) n)
          (Δ := section96DeltaChoice family.toRightDegreeReductionProfile deltaMinT14)
          hn65536 hα_pos hα_quarter hk1 hΔ1c hgd1A hga2A hKd (le_of_lt hCup0) rfl hk_logn
          hlogDeltaC hTΔc hGridDimBoundA hGridAlphaLogBoundA
        -- Fold the grid formulas onto the named aligned defs (`rfl` lemmas).
        rw [← section96AlignedInnerDim_eq_grid (theorem14GridAlpha family) n k] at hAfield hA5
        rw [← section96AlignedD0_eq_grid family.toRightDegreeReductionProfile
          (theorem14GridAlpha family) n k deltaMinT14] at hlogD
        have hLL0 : (0 : ℝ) ≤ Real.log (Real.log (n : ℝ)) :=
          le_trans zero_le_one (section96_loglog_ge_one_nat hn16)
        have hheadnn : (0 : ℝ) ≤ (Real.log 2) ^ (1 - theorem14GridAlpha family) *
            (Real.log (n : ℝ)) ^ (theorem14GridAlpha family) := by
          have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
          have hln : (0 : ℝ) < Real.log (n : ℝ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < n))
          exact le_of_lt (mul_pos (Real.rpow_pos_of_pos h2 _) (Real.rpow_pos_of_pos hln _))
        -- `errorLogScale` envelope.
        have hε0 : 0 < ε := h.2.2.2.1
        have hε1 : ε < 1 := h.2.2.2.2.2
        have hErr0 : errorLogScale ε ≤
            theorem14ErrorLogToLoglogConstant family * Real.log (Real.log (n : ℝ)) := by
          have hεS : 1 / ε ≤ section96TupleScale (theorem14GridAlpha family) n :=
            theorem14_range_one_div_le_tupleScale h
          unfold errorLogScale PCP.inverseErrorScale theorem14ErrorLogToLoglogConstant
          exact section96_errorLog_le_loglog (theorem14GridAlpha_pos family) hn16 hε0 hεS
        -- Leaf (a): `Bindep` is covered by the grid field-bound leaf at the aligned atoms.
        have hlogBindep := section96_log_alignedBindep_le hAfield
        -- Leaf (b): the `C·(D0+1)` combined-scale leaf.
        have hlogCD0 := theorem14_log_alignedScaleD0_le family hε0 hε1 hn16 hk1 hΔ1c
          hErr0 hA1 hA3 hAgd hA5 hlogDeltaC hlogD
        -- Expose the aligned `max` shape and combine into the fact2 envelope.
        have hFBmax := hFieldBoundVal.trans (section96AlignedFieldTarget_eq
          family.toRightDegreeReductionProfile (theorem14GridAlpha family) n k deltaMinT14
          budgetScaleFnT14)
        have hp_prime : 1 ≤ selGrid.toSel.selected.fieldPrime := le_trans (by norm_num) hp65
        have hcomb := theorem14_fact2_combine selGrid hp_prime
          (lt_of_le_of_lt (theorem14GridAlpha_le_quarter family) (by norm_num)) hn16
          hFBmax hDeltaFieldDegreeBudgetVal hlogKenv hlogBindep hlogCD0
        refine le_trans hcomb ?_
        have hKFmul := mul_le_mul_of_nonneg_right
          (theorem14FieldEnvelopeConstant_ge_aligned family) hLL0
        linarith
      refine (theorem14_sizeCore family).choose_spec.choose_spec.2
        selGrid h (le_trans (le_max_left _ _) hn₀) input95 externals95
        rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      -- The eight §9.6 grid-selector `loglog n` facts for `selGrid`, with `α = theorem14GridAlpha
      -- family` and the envelope constants of `theorem14_sizeCore`.  With `1/ε ≤
      -- section96TupleScale α n = ℓ^α` (`ℓ = logb 2 n`) and `gridDim = m ≈ ℓ^{1-α}`, the prime, Δ
      -- and subfield budgets are all `2^{O(loglog n)}`.  The only super-loglog quantity is
      -- `decodingDegree ≈ m·(h-1) ≈ ℓ^{1-α}·2^{ℓ^α}`, with `log decodingDegree = Θ((log n)^α)`; it
      -- enters only `|F|`, which is why fact 2 allows a `(log n)^α` term.  `|𝕂|` and `Δ` do not
      -- involve `decodingDegree`, so facts 3 and 4 are pure `loglog n` bounds.  The facts are
      -- needed only for `theorem14SizeThreshold family ≤ n`; smaller `n` is absorbed into
      -- `theorem14SizeConstant`.
      · -- fact1: the outer cap `6 + 6·(4·clog₂((outer.selected.tupleArity+1)·encDeg+1)) +
        -- (data.innerInput.tupleArity+6) ≤ Kc·(log n)^{B1}`, with `Kc = theorem14CapOuterConstant`
        -- and `B1 = theorem14CapOuterExponent = Q·α`.
        --   The §18 inner arity is `A_in = degLeft_out·tupleArity_out + depth_out + 1 = T(Δ)^4·k +
        --   3` (`degLeft_out = T(Δ)^4` via `outerOutput_degLeft_eq_input_T_four`, with exponent 4
        --   rather than the 2 of `degRight`; `tupleArity_out = k`; `depth_out = 2`).  With the
        --   keystone `log Δ ≤ P·α·loglog n + Cδ` (`P` the fixed family constant
        --   `theorem14Section96DeltaChoiceLogConstant …`) and `T(Δ) ≤ Cup·Δ`, `A_in ≲ (log
        --   n)^{Q·α}` for `Q = theorem14InnerArityExponent = 4P+1`.  The size is almost linear
        --   because `(Q+1)·α < 1`, which `theorem14GridAlpha = 1/(max Cκ (Q+1) + 2)` guarantees
        --   (`theorem14GridAlpha_innerArity`).
        --   The three ingredients:
        --   (A) `data.innerInput.tupleArity = T(Δ)^4·k + 3`
        --   (`innerInput_tupleArity_eq_input_T_four_formula`), and `T(Δ)^4·k ≤ (Cup^4·e^{4Cδ})·(log
        --   n)^{Q·α}` from the keystone (`theorem14_log_Delta_le`), `T ≤ Cup·Δ`
        --   (`theorem14ProfileT_le_upper_mul`) and `k ≤ (log n)^α`;
        --   (B) the §9.2 inner-dimension term `4·clog₂((outer.selected.tupleArity+1)·encDeg+1)` is
        --   `section96GridInnerDim k d` with `d = gridDim·(gridAlpha−1) ≈ 2^{(log n)^α}`, hence
        --   `O((log n)^α)`; the cruder `section96_grid_atoms` bound `innerDim ≤ (log
        --   n)^{AtomBudget}` would not suffice, since `AtomBudget` need not be `≤ Q·α`;
        --   (C) `(log n)^α ≤ (log n)^{Q·α}` (`Q ≥ 1`, `log n ≥ 1`) and `loglog n ≤ (log n)^α/α`
        --   (`loglog_le_rpow_div`, no threshold).
        --   `theorem14_fact1_capOuter_assembled` combines (A), (B) and (C).
        -- `α` was eliminated by `subst` above, so use `theorem14GridAlpha family` directly; a `set`
        -- would re-bind `selGrid` and break the `input95.input.Delta = selGrid…Delta` `rfl`s.
        -- §9.6 floor positivity / range facts.
        have hΔ1 : 1 ≤ selGrid.toSel.selected.Delta := selGrid.toSel.selected.Delta_pos
        have hga2 : 2 ≤ selGrid.gridAlpha := selGrid.two_le_gridAlpha
        have hgd1 : 1 ≤ selGrid.gridDim := by
          rcases Nat.eq_zero_or_pos selGrid.gridDim with h0 | hpos
          · exfalso
            have hcap := selGrid.gridCapacity
            rw [h0, pow_zero] at hcap
            have : 2 ≤ n := h.1
            omega
          · exact hpos
        have hCup : 0 < theorem14ProfileTUpper family.toRightDegreeReductionProfile :=
          theorem14ProfileTUpper_pos _
        have hP0 : 0 ≤ theorem14Section96DeltaChoiceLogConstant
            family.toRightDegreeReductionProfile
            (theorem14DeltaMinLogConstant family.toRightDegreeReductionProfile) :=
          le_of_lt (theorem14Section96DeltaChoiceLogConstant_pos _ _)
        have hT : (family.toRightDegreeReductionProfile.T selGrid.toSel.selected.Delta : ℝ) ≤
            theorem14ProfileTUpper family.toRightDegreeReductionProfile *
              (selGrid.toSel.selected.Delta : ℝ) :=
          theorem14ProfileT_le_upper_mul _ hΔ1
        -- `k ≤ (logb 2 n)^α`.
        have hk : (k : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ (theorem14GridAlpha family) := by
          have hks := h.2.2.1
          have hmax : Nat.max n 2 = n :=
            Nat.max_eq_left (le_trans (by norm_num) hn65536)
          have hSeq : section96TupleScale (theorem14GridAlpha family) n =
              Real.rpow (Real.logb 2 (n : ℝ)) (theorem14GridAlpha family) := by
            rw [section96TupleScale]
            have hℓdef : PCP.logInputSize n = Real.logb 2 (n : ℝ) := by
              show Real.log ((Nat.max n 2 : ℕ) : ℝ) / Real.log 2 = Real.logb 2 (n : ℝ)
              rw [hmax]; rfl
            rw [hℓdef]
          rw [hSeq] at hks
          exact hks
        -- Keystone `log Δ ≤ P·α·loglog n + Cδ` (`P = DCLC`, `Cδ = DCLC·(log 3 − α·loglog 2)`).
        have hε0 : 0 < ε := h.2.2.2.1
        have hεS : 1 / ε ≤ section96TupleScale (theorem14GridAlpha family) n :=
          theorem14_range_one_div_le_tupleScale h
        have hlogΔ :=
          theorem14_log_Delta_le family.toRightDegreeReductionProfile hα_pos hn16 hε0 hεS
            hDeltaMinLog
        rw [← hDelta_eq_choice] at hlogΔ
        -- §18 inner-arity formula and the §9.2 atom equalities.
        have hkeq : input95.input.tupleArity = k := rfl
        have hΔeq : input95.input.Delta = selGrid.toSel.selected.Delta := rfl
        have hAi : (lemma95_r2ProducerData_balanced_def family input95 externals95).innerInput.tupleArity
            = (family.toRightDegreeReductionProfile.T selGrid.toSel.selected.Delta) ^ 4 * k + 3 := by
          rw [(lemma95_r2ProducerData_balanced_def family input95
            externals95).innerInput_tupleArity_eq_input_T_four_formula, hΔeq, hkeq]
        have hTupleEq : externals95.section96.outer.selected.tupleArity = k := by
          rw [externals95.section96.outer.selected_tupleArity_eq]
          dsimp [lemma95_outerInput, input95, lemma95R2Input_of_selected]
        have hSourceEq : externals95.section96.outer.selected.source =
            selGrid.toSel.selected.source := by
          rw [externals95.section96.outer.selected_source_eq]
          dsimp [lemma95_outerInput, input95, lemma95R2Input_of_selected]
        have hEncEq : externals95.section96.outer.selected.source.encodingDegree =
            selGrid.gridDim * (selGrid.gridAlpha - 1) := by
          rw [hSourceEq]; exact selGrid.encodingDegree_eq
        rw [hTupleEq, hEncEq]
        unfold theorem14CapOuterConstant theorem14CapOuterExponent theorem14InnerArityExponent
        exact theorem14_fact1_capOuter_assembled hn65536 hα_pos hα_quarter hP0 hCup hΔ1 hgd1 hga2
          hAi hlogΔ hT hk hGridDimBound hGridAlphaLogBound
      · -- fact2: `log|F| ≤ KF·loglog n + (log n)^α`.  The aligned `fieldBound = max Bindep
        -- (C·(D0+1))` (`hFieldBoundVal` + `section96AlignedFieldTarget_eq`) splits into the §9.6
        -- grid field-bound leaf (`hAfield`, covering `Bindep` via `section96_log_alignedBindep_le`)
        -- and the combined-scale leaf (`theorem14_log_alignedScaleD0_le`, `C₃ =
        -- theorem14AlignedFieldTargetScaleConstant`), both at the aligned grid atoms.
        -- `theorem14_fact2_combine` folds them (with `hlogKenv` for the `3·log|𝕂|` head) and
        -- `theorem14FieldEnvelopeConstant_ge_aligned` absorbs `3·KK + max GFA C₃` into `KF`.  This
        -- is `hlogF`, proved above and shared with fact 8.
        exact hlogF
      · exact hlogKenv
      · -- fact4: the shared Δ-log envelope `hlogDelta`.
        exact hlogDelta
      · -- fact5: `(m : ℝ) ≤ (Cκ+1000)·(log n)^{1-α}`.  `m = gridDim ≤ (logb 2 n)^{1-α}+6`
        --   (`hGridDimBound`); base-change `(logb 2 n)^{1-α} ≤ 2·(log n)^{1-α}` and the lower
        --   bound `log 2 ≤ (log n)^{1-α}` absorb the `+6` into `Cκ+1000 ≥ 1096`.
        rw [selGrid.dimension_eq]
        show (selGrid.gridDim : ℝ) ≤ (theorem14GridCkappa family + 1000) *
          Real.rpow (Real.log (n : ℝ)) (1 - theorem14GridAlpha family)
        have hα0 : 0 < theorem14GridAlpha family := theorem14GridAlpha_pos family
        have hα4 : theorem14GridAlpha family ≤ 1 / 4 := theorem14GridAlpha_le_quarter family
        have he0 : (0 : ℝ) ≤ 1 - theorem14GridAlpha family := by linarith
        have he1 : 1 - theorem14GridAlpha family ≤ 1 := by linarith
        have hn2 : 2 ≤ n := h.1
        set t : ℝ := Real.rpow (Real.log (n : ℝ)) (1 - theorem14GridAlpha family) with ht
        have hbridge :
            Real.rpow (Real.logb 2 (n : ℝ)) (1 - theorem14GridAlpha family) ≤ 2 * t :=
          section96_rpow_logb_two_le (n := n) hn2 he1
        have hlb : Real.log 2 ≤ t := section96_log_two_le_rpow_log (n := n) hn2 he0 he1
        exact theorem14_fact5_scalar hGridDimBound hbridge hlb Real.log_two_gt_d9
          (theorem14GridCkappa_ge family)
      · -- fact6: `w = 4·⌈log₂((k+T(Δ)+1)·4b+1)⌉` is the exact §9.3-output power-reduction value
        -- (`target_dimension_eq_powerReduction`), and is `O(loglog n)` by the §9.6 grid atom
        -- budgets (`section96_grid_atoms` `log(j+1)`/`log 4b`) and the clog-to-loglog bound
        -- `theorem14_powerReductionDim_loglog_le`.  `Kw` is `theorem14TargetDimEnvelopeConstant` (=
        -- `(Cκ+1000) + (8 + 8·atomBudget/log 2)`).
        have hk1 : 1 ≤ k := h.2.1
        have hΔ1 : 1 ≤ selGrid.toSel.selected.Delta := selGrid.toSel.selected.Delta_pos
        have hga2 : 2 ≤ selGrid.gridAlpha := selGrid.two_le_gridAlpha
        have hgd1 : 1 ≤ selGrid.gridDim := by
          rcases Nat.eq_zero_or_pos selGrid.gridDim with h0 | hpos
          · exfalso
            have hcap := selGrid.gridCapacity
            rw [h0, pow_zero] at hcap
            have : 2 ≤ n := h.1
            omega
          · exact hpos
        have hCup0 : 0 < theorem14ProfileTUpper family.toRightDegreeReductionProfile :=
          theorem14ProfileTUpper_pos _
        have hk_logn : (k : ℝ) ≤ 2 * Real.log (n : ℝ) :=
          le_trans h.2.2.1 (section96_tupleScale_le_two_logn hn16
            (le_trans (theorem14GridAlpha_le_quarter family) (by norm_num)))
        have hTΔ : (family.toRightDegreeReductionProfile.T selGrid.toSel.selected.Delta : ℝ) ≤
            theorem14ProfileTUpper family.toRightDegreeReductionProfile *
              (selGrid.toSel.selected.Delta : ℝ) :=
          theorem14ProfileT_le_upper_mul _ hΔ1
        exact theorem14_fact6_targetDim_loglog_le family selGrid
          hn65536 (theorem14GridAlpha_pos family) (theorem14GridAlpha_le_quarter family)
          hk1 hΔ1 hgd1 hga2 (theorem14DeltaEnvelopeConstant_nonneg family)
          (le_of_lt hCup0) hk_logn hlogDelta hTΔ hGridDimBound hGridAlphaLogBound
          hdec hsub externals95 (theorem14TargetDimEnvelopeConstant_ge family)
      · -- fact7: b0 domination `(ℓ^{1-α}+6ℓ^α+6)·log2 + m·(log|F| − log h) ≤ K0·(loglog n)²·(log
        -- n)^{1-α}`.  The aligned `fieldBound = max Bindep (C·(D0+1))` (`hFieldBoundVal` +
        -- `section96AlignedFieldTarget_eq`) splits into the §9.6 grid field-bound leaf (`hAfield`,
        -- covering `Bindep` via `section96_log_alignedBindep_le`) and the combined-scale leaf
        -- (`theorem14_log_alignedScaleD0_le`, `C₃ = theorem14AlignedFieldTargetScaleConstant`),
        -- both at the aligned grid atoms.  `theorem14_log_fieldBound_combine` folds them into
        -- `hlogFieldBound`, and `theorem14_fact7_b0_domination` (capacity `m·log h ≥ log n` + rpow
        -- identity) closes with `Cmax = max GFA C₃ ≤ KF`
        -- (`theorem14FieldEnvelopeConstant_ge_aligned`) and `K0 = theorem14B0EnvelopeConstant`.
        have hk1 : 1 ≤ k := h.2.1
        have hga2 : 2 ≤ selGrid.gridAlpha := selGrid.two_le_gridAlpha
        have hKd : 0 ≤ theorem14DeltaEnvelopeConstant family :=
          theorem14DeltaEnvelopeConstant_nonneg family
        have hCup0 : 0 < theorem14ProfileTUpper family.toRightDegreeReductionProfile :=
          theorem14ProfileTUpper_pos _
        have hk_logn : (k : ℝ) ≤ 2 * Real.log (n : ℝ) :=
          le_trans h.2.2.1 (section96_tupleScale_le_two_logn hn16
            (le_trans (theorem14GridAlpha_le_quarter family) (by norm_num)))
        -- Δ at the choice form (transport the shared `hlogDelta` / `Delta_pos`).
        have hΔ1c : 1 ≤ section96DeltaChoice family.toRightDegreeReductionProfile deltaMinT14 := by
          rw [← hDelta_eq_choice]; exact selGrid.toSel.selected.Delta_pos
        have hlogDeltaC : Real.log
            ((section96DeltaChoice family.toRightDegreeReductionProfile deltaMinT14 : ℕ) : ℝ) ≤
            theorem14DeltaEnvelopeConstant family * Real.log (Real.log (n : ℝ)) := by
          rw [← hDelta_eq_choice]; exact hlogDelta
        have hTΔc := theorem14ProfileT_le_upper_mul family.toRightDegreeReductionProfile hΔ1c
        -- Aligned-atom grid bounds (`h.1 : 2 ≤ n`).
        have hgd1A : 1 ≤ section96AlignedGridDim (theorem14GridAlpha family) n :=
          le_trans (by norm_num) (section96AlignedGridDim_ge_five _ n)
        have hga2A : 2 ≤ section96AlignedGridAlpha (theorem14GridAlpha family) n :=
          two_le_section96AlignedGridAlpha _ n
        have hGridDimBoundA := section96AlignedGridDim_le_real (theorem14GridAlpha family) n
          (lt_of_le_of_lt (theorem14GridAlpha_le_quarter family) (by norm_num)) h.1
        have hGridAlphaLogBoundA := section96AlignedGridAlpha_logb_le (theorem14GridAlpha family)
          n (theorem14GridAlpha_pos family) h.1
        -- §9.6 grid field-data logs at the aligned atoms (no selector-equality rewrite).
        obtain ⟨hlogD, -, hAfield⟩ := section96_log_gridFieldData
          (α := theorem14GridAlpha family) (n := n) (k := k)
          (j := k + family.toRightDegreeReductionProfile.T
            (section96DeltaChoice family.toRightDegreeReductionProfile deltaMinT14))
          (TΔ := family.toRightDegreeReductionProfile.T
            (section96DeltaChoice family.toRightDegreeReductionProfile deltaMinT14))
          (gridDim := section96AlignedGridDim (theorem14GridAlpha family) n)
          (gridAlpha := section96AlignedGridAlpha (theorem14GridAlpha family) n)
          (Δ := section96DeltaChoice family.toRightDegreeReductionProfile deltaMinT14)
          hn65536 hα_pos hα_quarter hk1 hΔ1c hgd1A hga2A hKd (le_of_lt hCup0) rfl hk_logn
          hlogDeltaC hTΔc hGridDimBoundA hGridAlphaLogBoundA
        -- Atoms for the aligned combined-scale leaf (same instantiation).
        obtain ⟨hA1, -, hA3, -, hA5, -, -, -, hAgd⟩ := section96_grid_atoms
          (α := theorem14GridAlpha family) (n := n) (k := k)
          (j := k + family.toRightDegreeReductionProfile.T
            (section96DeltaChoice family.toRightDegreeReductionProfile deltaMinT14))
          (TΔ := family.toRightDegreeReductionProfile.T
            (section96DeltaChoice family.toRightDegreeReductionProfile deltaMinT14))
          (gridDim := section96AlignedGridDim (theorem14GridAlpha family) n)
          (gridAlpha := section96AlignedGridAlpha (theorem14GridAlpha family) n)
          (Δ := section96DeltaChoice family.toRightDegreeReductionProfile deltaMinT14)
          hn65536 hα_pos hα_quarter hk1 hΔ1c hgd1A hga2A hKd (le_of_lt hCup0) rfl hk_logn
          hlogDeltaC hTΔc hGridDimBoundA hGridAlphaLogBoundA
        -- Fold the grid formulas onto the named aligned defs (`rfl` lemmas).
        rw [← section96AlignedInnerDim_eq_grid (theorem14GridAlpha family) n k] at hAfield hA5
        rw [← section96AlignedD0_eq_grid family.toRightDegreeReductionProfile
          (theorem14GridAlpha family) n k deltaMinT14] at hlogD
        have hLL0 : (0 : ℝ) ≤ Real.log (Real.log (n : ℝ)) :=
          le_trans zero_le_one (section96_loglog_ge_one_nat hn16)
        have hheadnn : (0 : ℝ) ≤ (Real.log 2) ^ (1 - theorem14GridAlpha family) *
            (Real.log (n : ℝ)) ^ (theorem14GridAlpha family) := by
          have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
          have hln : (0 : ℝ) < Real.log (n : ℝ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < n))
          exact le_of_lt (mul_pos (Real.rpow_pos_of_pos h2 _) (Real.rpow_pos_of_pos hln _))
        -- `errorLogScale` envelope.
        have hε0 : 0 < ε := h.2.2.2.1
        have hε1 : ε < 1 := h.2.2.2.2.2
        have hErr0 : errorLogScale ε ≤
            theorem14ErrorLogToLoglogConstant family * Real.log (Real.log (n : ℝ)) := by
          have hεS : 1 / ε ≤ section96TupleScale (theorem14GridAlpha family) n :=
            theorem14_range_one_div_le_tupleScale h
          unfold errorLogScale PCP.inverseErrorScale theorem14ErrorLogToLoglogConstant
          exact section96_errorLog_le_loglog (theorem14GridAlpha_pos family) hn16 hε0 hεS
        -- Leaf (a): `Bindep` is covered by the grid field-bound leaf at the aligned atoms.
        have hlogBindep := section96_log_alignedBindep_le hAfield
        -- Leaf (b): the `C·(D0+1)` combined-scale leaf.
        have hlogCD0 := theorem14_log_alignedScaleD0_le family hε0 hε1 hn16 hk1 hΔ1c
          hErr0 hA1 hA3 hAgd hA5 hlogDeltaC hlogD
        -- Combine off the exposed `fieldTarget = max Bindep (C·(D0+1))` shape.
        have hlogFieldBound : Real.log ((selGrid.fieldBound + 2 : ℕ) : ℝ) ≤
            (Real.log 2) ^ (1 - theorem14GridAlpha family) *
              (Real.log (n : ℝ)) ^ (theorem14GridAlpha family)
            + max (section96GridFieldAEnvelope (theorem14DeltaEnvelopeConstant family)
                  (theorem14ProfileTUpper family.toRightDegreeReductionProfile))
                (theorem14AlignedFieldTargetScaleConstant family)
              * Real.log (Real.log (n : ℝ)) := by
          rw [hFieldBoundVal, section96AlignedFieldTarget_eq]
          exact theorem14_log_fieldBound_combine hLL0 hlogBindep hlogCD0
        exact theorem14_fact7_b0_domination family selGrid hn16
          (theorem14GridAlpha_pos family) (theorem14GridAlpha_le_quarter family) hga2
          (theorem14SubfieldEnvelopeConstant_nonneg family)
          (le_trans (section96GridFieldAEnvelope_nonneg hKd (le_of_lt hCup0)) (le_max_left _ _))
          hlogKenv hlogFieldBound hDeltaFieldDegreeBudgetVal hGridDimBound
          (by
            have hCk : 0 < theorem14GridCkappa family := theorem14GridCkappa_pos family
            have hKKnn : 0 ≤ theorem14SubfieldEnvelopeConstant family :=
              theorem14SubfieldEnvelopeConstant_nonneg family
            have hge := theorem14FieldEnvelopeConstant_ge_aligned family
            unfold theorem14B0EnvelopeConstant
            linarith [hge, hCk, hKKnn])
      · -- fact8: b5 binomial domination `2·binom(w+e,w)·log|F| + log Δ ≤ K5·(loglog)²·(log
        -- n)^{(Cκ+1)α}`.  The §9.3 outer target is `powerReductionTarget`, so `e = w`
        -- (`target_dimension_eq_encodingDegree`) and the inner-Hadamard factor is the central
        -- binomial `binom(2w,w) ≤ 2^{2w}`.  The §9.3 power-reduction `w` is proportional to `α` up
        -- to an additive constant: `w ≤ Cw·α·loglog n + Dw` with `Cw = 4(P+1)/log 2`, `P = DCLC`
        -- the keystone Δ-log coefficient, via `theorem14_powerReductionDim_alpha_sep` applied to
        -- `theorem14_logj_alpha_sep` (keystone `log Δ ≤ P·α·loglog + Cδ`) and
        -- `theorem14_logInnerDim_alpha_sep` (ingredient (B) of fact 1).  So `2^{2w}` becomes the
        -- factor `2^{2Dw}·(log n)^{8(P+1)α}`, and the b5 exponent `(8(P+1)+1)α ≤ (Cκ+1)α = B5 < 1`
        -- follows from `8(P+1) ≤ Cκ` (`theorem14GridCkappa_ge_binom`).
        -- `theorem14_fact8_b5_combined` assembles this; the field bound is the shared aligned
        -- envelope `hlogF` from above, and the rest uses only `encodingDegree` atoms.
        have hΔ1 : 1 ≤ selGrid.toSel.selected.Delta := selGrid.toSel.selected.Delta_pos
        have hga2 : 2 ≤ selGrid.gridAlpha := selGrid.two_le_gridAlpha
        have hgd1 : 1 ≤ selGrid.gridDim := by
          rcases Nat.eq_zero_or_pos selGrid.gridDim with h0 | hpos
          · exfalso
            have hcap := selGrid.gridCapacity
            rw [h0, pow_zero] at hcap
            have : 2 ≤ n := h.1
            omega
          · exact hpos
        have hKd : 0 ≤ theorem14DeltaEnvelopeConstant family :=
          theorem14DeltaEnvelopeConstant_nonneg family
        have hCup0 : 0 < theorem14ProfileTUpper family.toRightDegreeReductionProfile :=
          theorem14ProfileTUpper_pos _
        have hTΔ : (family.toRightDegreeReductionProfile.T selGrid.toSel.selected.Delta : ℝ) ≤
            theorem14ProfileTUpper family.toRightDegreeReductionProfile *
              (selGrid.toSel.selected.Delta : ℝ) :=
          theorem14ProfileT_le_upper_mul _ hΔ1
        have hε0 : 0 < ε := h.2.2.2.1
        have hεS : 1 / ε ≤ section96TupleScale (theorem14GridAlpha family) n :=
          theorem14_range_one_div_le_tupleScale h
        have hlogF0 : (0 : ℝ) ≤ Real.log (selGrid.toSel.selected.source.fieldCard : ℝ) := by
          apply Real.log_nonneg
          have h2 := selGrid.two_le_gridAlpha
          have hle := selGrid.gridAlpha_le_fieldCard
          exact_mod_cast (by omega : (1 : ℕ) ≤ selGrid.toSel.selected.source.fieldCard)
        -- `k ≤ (logb 2 n)^α`.
        have hk : (k : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ (theorem14GridAlpha family) := by
          have hks := h.2.2.1
          have hmax : Nat.max n 2 = n :=
            Nat.max_eq_left (le_trans (by norm_num) hn65536)
          have hSeq : section96TupleScale (theorem14GridAlpha family) n =
              Real.rpow (Real.logb 2 (n : ℝ)) (theorem14GridAlpha family) := by
            rw [section96TupleScale]
            have hℓdef : PCP.logInputSize n = Real.logb 2 (n : ℝ) := by
              show Real.log ((Nat.max n 2 : ℕ) : ℝ) / Real.log 2 = Real.logb 2 (n : ℝ)
              rw [hmax]; rfl
            rw [hℓdef]
          rw [hSeq] at hks
          exact hks
        -- Keystone `log Δ ≤ DCLC·α·loglog n + DCLC·(log 3 − α·loglog2)`.
        have hlogΔtight :=
          theorem14_log_Delta_le family.toRightDegreeReductionProfile hα_pos hn16 hε0 hεS
            hDeltaMinLog
        rw [← hDelta_eq_choice] at hlogΔtight
        -- `1 ≤ DCLC`.
        have hP1 : (1 : ℝ) ≤ theorem14Section96DeltaChoiceLogConstant
            family.toRightDegreeReductionProfile
            (theorem14DeltaMinLogConstant family.toRightDegreeReductionProfile) := by
          unfold theorem14Section96DeltaChoiceLogConstant
          have h1 := le_max_left (0 : ℝ)
            (Real.log (theorem14Section96DeltaThreshold family.toRightDegreeReductionProfile : ℝ)
              / Real.log 2)
          have h2 := le_max_left (0 : ℝ)
            (theorem14DeltaMinLogConstant family.toRightDegreeReductionProfile)
          linarith
        unfold theorem14B5EnvelopeConstant
        exact theorem14_fact8_b5_combined family selGrid 2 hn65536 hα_pos hα_quarter hP1
          (by norm_num) hΔ1 hgd1 hga2 (theorem14FieldEnvelopeConstant_nonneg family) hKd hCup0
          hlogΔtight hTΔ hk hlogF hlogF0 hlogDelta hGridDimBound hGridAlphaLogBound
          (theorem14GridCkappa_ge_binom family) hdec hsub externals95
  · have hleftReindex :
        @Fintype.card binaryLDRC.SigmaA binaryLDRC.fintypeSigmaA =
          @Fintype.card outBin.binary.SigmaA outBin.binary.fintypeSigmaA :=
      binaryBipartiteLDRC_reindex_leftAlphabet_card harity hcount htupleHEq outBin.binary
    rw [hleftReindex, outBin.leftAlphabet_card_eq]
    have hleft95 :=
      Lemma95R2ProducerData.composed_leftAlphabet_logNatSize_le pd (assoc.tupleD tupleBin)
    refine le_trans hleft95 ?_
    have hlogL :
        PCP.logNatSize input95.input.source.subfieldCard ≤
          theorem14RightAlphabetConstant family * errorLogScale ε := by
      have hsubfield :
          input95.input.source.subfieldCard = sel.selected.fieldPrime := by
        rfl
      rw [hsubfield]
      exact theorem14_rightAlphabetPrime_log_le family h.2.2.2.1 h.2.2.2.2.2
        hpUpperRightAlphabet
    exact theorem14_composed_leftAlphabet_le pd h.2.2.2.1 h.2.2.2.2.2 hselectedTCube hlogL
  · have hrightReindex :
        @Fintype.card binaryLDRC.SigmaB binaryLDRC.fintypeSigmaB =
          @Fintype.card outBin.binary.SigmaB outBin.binary.fintypeSigmaB :=
      binaryBipartiteLDRC_reindex_rightAlphabet_card harity hcount htupleHEq outBin.binary
    rw [hrightReindex, outBin.rightAlphabet_card_eq]
    have hright95 := out95.rightAlphabet_card_eq (assoc.tupleD tupleBin)
    rw [hright95]
    change
      PCP.logNatSize input95.input.source.subfieldCard ≤
        theorem14RightAlphabetConstant family * errorLogScale ε
    have hsubfield :
        input95.input.source.subfieldCard = sel.selected.fieldPrime := by
      rfl
    rw [hsubfield]
    exact theorem14_rightAlphabetPrime_log_le family h.2.2.2.1 h.2.2.2.2.2
      hpUpperRightAlphabet
  · have hleftDegreeReindex :
        binaryLDRC.leftDegree = outBin.binary.leftDegree :=
      binaryBipartiteLDRC_reindex_leftDegree harity hcount htupleHEq outBin.binary
    rw [hleftDegreeReindex, outBin.leftDegree_eq]
    exact theorem14_composed_leftDegree_le pd h.2.2.2.1 hselectedTCube (by
      have hsubfield :
          input95.input.source.subfieldCard = sel.selected.fieldPrime := by
        rfl
      rw [hsubfield]
      exact theorem14_rightAlphabetPrime_log_le family h.2.2.2.1 h.2.2.2.2.2
        hpUpperRightAlphabet)
  · have hrightReindex :
        binaryLDRC.rightDegree = outBin.binary.rightDegree :=
      binaryBipartiteLDRC_reindex_rightDegree harity hcount htupleHEq outBin.binary
    rw [hrightReindex, outBin.rightDegree_eq]
    have hdeg95 :
        (((out95.algorithm.params.degRight : ℕ) : ℝ) ≤
          ((family.toRightDegreeReductionProfile.T input95.input.Delta ^ (3 : ℕ) : ℕ) : ℝ)) :=
      lemma95_output_degRight_le_T_cube family input95 pd
    exact le_trans hdeg95 hselectedTCube

end

end
end PCP.MRTwoQuery
