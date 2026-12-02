import PCP.MRTwoQuery.Theorem14.SizeBounds

/-!
# Theorem 14: size facts 6, 7 and 8

Three of the eight bounds on the §9.6-selected parameters used by the size lemmas in the proof of
Theorem 14 of Moshkovitz–Raz (the list is in the module docstring of `Theorem14.Envelopes`):

* fact 6 (`theorem14_fact6_targetDim_loglog_le`): the §9.3-output target dimension `w` is
  `O(loglog n)`;
* fact 7 (`theorem14_fact7_b0_domination`): the `b0` budget `T1 + m·(log|F| − log h)` is
  `O((log n)^{1-α}·(loglog n)²)`;
* fact 8 (`theorem14_fact8_b5_combined`): the `b5` budget
  `2·binom(w+e,w)·log|F| + log Δ` is `O((loglog n)²·(log n)^{(Cκ+1)α})`.
-/

namespace PCP.MRTwoQuery
section
/-! ### fact 6: the §9.3-output target dimension `w` is `O(loglog n)` -/

/-- Fact 6, abstract form. The §9.3-output target dimension
`w = 4·⌈log₂((j+1)·4b+1)⌉` (`4b = section96GridInnerDim k d`, `j = k+T(Δ)`) is `O(loglog n)`:
given `log(j+1) ≤ Ca·loglog n` and `log(4b) ≤ Ca·loglog n`, the value is at most
`(8 + 8·Ca/log 2)·loglog n`. (`4b` itself has size `(log n)^α`, but its logarithm is
`O(loglog n)`, and `w` is a single outer logarithm.) -/
theorem theorem14_powerReductionDim_loglog_le {n k j d : ℕ} {Ca Kw : ℝ}
    (hn16 : 16 ≤ n) (hCa : 0 ≤ Ca) (hd1 : 1 ≤ d)
    (hAj : Real.log ((j + 1 : ℕ) : ℝ) ≤ Ca * Real.log (Real.log (n : ℝ)))
    (hAid : Real.log ((section96GridInnerDim k d : ℕ) : ℝ) ≤
      Ca * Real.log (Real.log (n : ℝ)))
    (hKw : 8 + 8 * Ca / Real.log 2 ≤ Kw) :
    ((4 * Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) : ℕ) : ℝ) ≤
      Kw * Real.log (Real.log (n : ℝ)) := by
  set LL : ℝ := Real.log (Real.log (n : ℝ)) with hLL
  have hLL1 : (1 : ℝ) ≤ LL := section96_loglog_ge_one_nat hn16
  have hLL0 : (0 : ℝ) ≤ LL := le_trans zero_le_one hLL1
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hkd1 : 1 ≤ (k + 1) * d :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hID1 : 1 ≤ section96GridInnerDim k d := by
    rw [section96GridInnerDim]
    have : 1 ≤ Nat.clog 2 ((k + 1) * d + 1) := Nat.clog_pos (by norm_num) (by omega)
    omega
  set I : ℕ := section96GridInnerDim k d with hI
  have hjI1 : 1 ≤ (j + 1) * I := Nat.mul_pos (Nat.succ_pos j) hID1
  set M : ℕ := (j + 1) * I + 1 with hM
  have hM2 : 2 ≤ M := by rw [hM]; omega
  have hclog := section96_clog_le_logb (X := M) hM2
  have hjIR1 : (1 : ℝ) ≤ (((j + 1) * I : ℕ) : ℝ) := by exact_mod_cast hjI1
  have hMpos : (0 : ℝ) < (M : ℝ) := by rw [hM]; positivity
  have hMle : ((M : ℕ) : ℝ) ≤ 2 * (((j + 1) * I : ℕ) : ℝ) := by
    rw [hM, Nat.cast_add, Nat.cast_one]; linarith [hjIR1]
  have hlogM : Real.log (M : ℝ) ≤ Real.log 2 + 2 * (Ca * LL) := by
    have hstep1 : Real.log (M : ℝ) ≤ Real.log (2 * (((j + 1) * I : ℕ) : ℝ)) :=
      Real.log_le_log hMpos hMle
    have hstep2 : Real.log (2 * (((j + 1) * I : ℕ) : ℝ))
        = Real.log 2 + (Real.log ((j + 1 : ℕ) : ℝ) + Real.log ((I : ℕ) : ℝ)) := by
      rw [show (((j + 1) * I : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) * ((I : ℕ) : ℝ) by push_cast; ring,
        Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity)]
    rw [hstep2] at hstep1
    have hAid' : Real.log ((I : ℕ) : ℝ) ≤ Ca * LL := by rw [hI]; exact hAid
    linarith [hAj, hAid']
  have hclog' : (Nat.clog 2 M : ℝ) * Real.log 2 ≤ Real.log (M : ℝ) + Real.log 2 := by
    have h := mul_le_mul_of_nonneg_right hclog hlog2pos.le
    rw [Real.logb, add_mul, div_mul_cancel₀ _ (ne_of_gt hlog2pos), one_mul] at h
    exact h
  have hKw' : 8 * Real.log 2 + 8 * Ca ≤ Kw * Real.log 2 := by
    have h := mul_le_mul_of_nonneg_right hKw hlog2pos.le
    have e : (8 + 8 * Ca / Real.log 2) * Real.log 2 = 8 * Real.log 2 + 8 * Ca := by
      field_simp
    rw [e] at h; exact h
  have hcast : ((4 * Nat.clog 2 M : ℕ) : ℝ) = 4 * (Nat.clog 2 M : ℝ) := by push_cast; ring
  rw [hcast]
  have hCaLL0 : (0 : ℝ) ≤ Ca * LL := mul_nonneg hCa hLL0
  exact power_reduction_dim_loglog_fold hclog' hlogM hlog2pos
    (by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (mul_le_mul_of_nonneg_left hKw' hLL0))
    (mul_nonneg hlog2pos.le (sub_nonneg.mpr hLL1))

/-- The outer target dimension of the balanced construction is the §9.2 power-reduction value
`w = 4·⌈log₂((k+T(Δ)+1)·4b+1)⌉` (`4b = section96GridInnerDim k d`), read off the §9.3 output by
`target_dimension_eq_powerReduction`. -/
theorem theorem14_r2ProducerData_target_dimension_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    (lemma95_r2ProducerData_balanced_def family input externals).toR2Data.composition.outer.target.dimension =
      4 * Nat.clog 2
        ((input.input.tupleArity + family.toRightDegreeReductionProfile.T input.input.Delta + 1) *
          section96GridInnerDim input.input.tupleArity input.input.source.rm.encodingDegree + 1) := by
  have h := (lemma95_outerOutput_balanced family input
    externals.section96).target_dimension_eq_powerReduction
  have hLHS : (lemma95_r2ProducerData_balanced_def family input
        externals).toR2Data.composition.outer.target.dimension =
      (lemma95_outerOutput_balanced family input externals.section96).algorithm.target.dimension := by
    change (lemma95_r2ProducerData_balanced_def family input
        externals).composition.outer.target.dimension = _
    rw [(lemma95_r2ProducerData_balanced_def family input externals).composition_outer_eq,
      lemma95_r2ProducerData_balanced_def_outerOutput]
  rw [hLHS, h, section96GridInnerDim]
  rfl

/-- Fact 6. The §9.3-output target dimension `w` of the balanced construction at a grid instance
satisfies `w ≤ Kw·loglog n` for every `Kw ≥ 8 + 8·(grid atom budget)/log 2`. The proof combines
the exact power-reduction value (`theorem14_r2ProducerData_target_dimension_eq`), the §9.6 grid
atom budgets on `log(j+1)` and `log 4b` (`section96_grid_atoms`), and
`theorem14_powerReductionDim_loglog_le`. -/
theorem theorem14_fact6_targetDim_loglog_le
    (family : BipartiteExpanderFamily) {α ε : ℝ} {n k N : ℕ}
    (selGrid : Section96SelectedGridParametersFor family.toRightDegreeReductionProfile α n k N ε)
    {Kd Cupper Kw : ℝ}
    (hn65536 : 65536 ≤ n) (hα_pos : 0 < α) (hα_quarter : α ≤ 1 / 4)
    (hk1 : 1 ≤ k) (hΔ1 : 1 ≤ selGrid.toSel.selected.Delta)
    (hgd1 : 1 ≤ selGrid.gridDim) (hga2 : 2 ≤ selGrid.gridAlpha)
    (hKd : 0 ≤ Kd) (hCupper : 0 ≤ Cupper)
    (hk_logn : (k : ℝ) ≤ 2 * Real.log (n : ℝ))
    (hlogDelta : Real.log (selGrid.toSel.selected.Delta : ℝ) ≤
      Kd * Real.log (Real.log (n : ℝ)))
    (hTΔ : (family.toRightDegreeReductionProfile.T selGrid.toSel.selected.Delta : ℝ) ≤
      Cupper * (selGrid.toSel.selected.Delta : ℝ))
    (hGridDimBound : (selGrid.gridDim : ℝ) ≤ Real.rpow (Real.logb 2 (n : ℝ)) (1 - α) + 6)
    (hGridAlphaLogBound :
      Real.logb 2 (selGrid.gridAlpha : ℝ) ≤ Real.rpow (Real.logb 2 (n : ℝ)) α + 1)
    (hdec : selGrid.toSel.selected.source.encodingDegree *
        lemma93PolyQ k (Nat.clog 2 (selGrid.toSel.selected.source.encodingDegree + 2))
          selGrid.toSel.selected.Delta ≤ selGrid.toSel.selected.source.decodingDegree)
    (hsub : SubpowerLogProductWitness
        selGrid.toSel.selected.source.dimension k selGrid.toSel.selected.source.encodingDegree)
    (externals : Lemma95R2Externals_balanced family
      (lemma95R2Input_of_selected family selGrid.toSel hdec hsub))
    (hKw : 8 + 8 * section96GridAtomBudget Kd Cupper / Real.log 2 ≤ Kw) :
    ((lemma95_r2ProducerData_balanced_def family
        (lemma95R2Input_of_selected family selGrid.toSel hdec hsub)
        externals).toR2Data.composition.outer.target.dimension : ℝ) ≤
      Kw * Real.log (Real.log (n : ℝ)) := by
  rw [theorem14_r2ProducerData_target_dimension_eq]
  obtain ⟨_, _, hAj, _, hAid0, _, _, _, _⟩ :=
    section96_grid_atoms (α := α) (n := n) (k := k)
      (j := k + family.toRightDegreeReductionProfile.T selGrid.toSel.selected.Delta)
      (TΔ := family.toRightDegreeReductionProfile.T selGrid.toSel.selected.Delta)
      (gridDim := selGrid.gridDim) (gridAlpha := selGrid.gridAlpha)
      (Δ := selGrid.toSel.selected.Delta)
      hn65536 hα_pos hα_quarter hk1 hΔ1 hgd1 hga2 hKd hCupper rfl hk_logn hlogDelta hTΔ
      hGridDimBound hGridAlphaLogBound
  have hd1 : 1 ≤ selGrid.toSel.selected.source.encodingDegree := by
    rw [selGrid.encodingDegree_eq]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hAid : Real.log ((section96GridInnerDim k selGrid.toSel.selected.source.encodingDegree : ℕ) : ℝ)
      ≤ section96GridAtomBudget Kd Cupper * Real.log (Real.log (n : ℝ)) := by
    rw [selGrid.encodingDegree_eq]; exact hAid0
  exact theorem14_powerReductionDim_loglog_le (n := n) (k := k)
    (j := k + family.toRightDegreeReductionProfile.T selGrid.toSel.selected.Delta)
    (d := selGrid.toSel.selected.source.encodingDegree)
    (by omega) (section96GridAtomBudget_nonneg hKd hCupper) hd1 hAj hAid hKw

/-! ### fact 7: the b0 budget `T1 + m·(log|F| − log h)` is `O((log n)^{1-α}·(loglog n)²)` -/

/-- Key rpow identity `ℓ^{1-α}·((log 2)^{1-α}·(log n)^α) = log n` (`ℓ = logb 2 n`). -/
theorem theorem14_rpow_logb_head_eq {α : ℝ} {n : ℕ} (hn16 : 16 ≤ n) :
    Real.rpow (Real.logb 2 (n : ℝ)) (1 - α) *
        ((Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α) = Real.log (n : ℝ) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hconv : Real.rpow (Real.logb 2 (n : ℝ)) (1 - α)
      = (Real.logb 2 (n : ℝ)) ^ (1 - α) := rfl
  rw [hconv, Real.logb, Real.div_rpow hlogn.le hlog2.le]
  rw [div_mul_eq_mul_div, mul_comm ((Real.log 2) ^ (1 - α)) ((Real.log (n:ℝ)) ^ α),
    ← mul_assoc]
  rw [mul_div_assoc]
  rw [div_self (by positivity : (Real.log 2) ^ (1 - α) ≠ 0), mul_one]
  rw [← Real.rpow_add hlogn]
  norm_num

/-- Nonnegativity of the §9.6 grid field-`A` envelope (every summand of
`section96GridFieldBoundLogConstant` is `≥ 0` for nonneg `Kd`, `Cupper`). -/
theorem section96GridFieldAEnvelope_nonneg {Kd Cupper : ℝ} (hKd : 0 ≤ Kd) (hCupper : 0 ≤ Cupper) :
    0 ≤ section96GridFieldAEnvelope Kd Cupper := by
  unfold section96GridFieldAEnvelope section96GridFieldBoundLogConstant
  have hd : 0 ≤ section96GridDecodeEnvelope Kd Cupper :=
    section96GridDecodeEnvelope_nonneg hKd hCupper
  have ha : 0 ≤ section96GridAtomBudget Kd Cupper := section96GridAtomBudget_nonneg hKd hCupper
  have h15 : (0 : ℝ) ≤ Real.log 15 := Real.log_nonneg (by norm_num)
  have h2 : (0 : ℝ) ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hB : (4 : ℕ) ≤ section96AbsorbBase := four_le_section96AbsorbBase
  have hb4 : (0 : ℝ) ≤ Real.log ((4 * section96AbsorbBase ^ 4 : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (by have : 1 ≤ section96AbsorbBase ^ 4 := Nat.one_le_pow _ _ (by omega); omega :
      (1 : ℕ) ≤ 4 * section96AbsorbBase ^ 4)
  have hb2 : (0 : ℝ) ≤ Real.log ((32 * section96AbsorbBase ^ 2 : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (by have : 1 ≤ section96AbsorbBase ^ 2 := Nat.one_le_pow _ _ (by omega); omega :
      (1 : ℕ) ≤ 32 * section96AbsorbBase ^ 2)
  have hb32 : (0 : ℝ) ≤ Real.log ((16 * section96AbsorbBase ^ 32 : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (by have : 1 ≤ section96AbsorbBase ^ 32 := Nat.one_le_pow _ _ (by omega); omega :
      (1 : ℕ) ≤ 16 * section96AbsorbBase ^ 32)
  exact section96GridFieldAEnvelope_nonneg_arith hd ha h15 h2 hb4 hb2 hb32

/-- Fact 7, the field bound: `log(max a b + 2) ≤ head + max GFA FB·loglog n`, from bounds on the
two terms of the §9.6 split `fieldBound = max (gridFieldBound) (fieldBudgetT14)`. -/
theorem theorem14_log_fieldBound_combine {a b : ℕ} {head GFA FB LL : ℝ}
    (hLL0 : 0 ≤ LL)
    (ha : Real.log ((a + 2 : ℕ) : ℝ) ≤ head + GFA * LL)
    (hb : Real.log ((b + 2 : ℕ) : ℝ) ≤ head + FB * LL) :
    Real.log ((max a b + 2 : ℕ) : ℝ) ≤ head + max GFA FB * LL := by
  rcases le_total a b with h | h
  · rw [Nat.max_eq_right h]
    have hc : FB * LL ≤ max GFA FB * LL := mul_le_mul_of_nonneg_right (le_max_right _ _) hLL0
    linarith [hb]
  · rw [Nat.max_eq_left h]
    have hc : GFA * LL ≤ max GFA FB * LL := mul_le_mul_of_nonneg_right (le_max_left _ _) hLL0
    linarith [ha]

set_option maxHeartbeats 1000000 in
/-- Fact 7, the `b0` budget. The §9.6 grid `b0` budget `T1 + m·(log|F| − log h)` is
`O((log n)^{1-α}·(loglog n)^2)`. The term `T1 = (ℓ^{1-α}+6ℓ^α+6)·log 2` is `O((log n)^{1-α})`;
the term `m·(log|F|−log h)` uses `|F| ≤ |𝕂|^3·(B_F+2)` (`fieldCard_le`, with `Bᵟ = 0`), the
capacity bound `m·log h ≥ log n`, `m ≤ ℓ^{1-α}+6`, and the identity
`ℓ^{1-α}·(log 2)^{1-α}(log n)^α = log n` (so `m·head ≤ log n + 6·head`), which cancels the
`log n`. -/
theorem theorem14_fact7_b0_domination
    (family : BipartiteExpanderFamily) {α : ℝ} {n k N : ℕ} {ε : ℝ}
    (selGrid : Section96SelectedGridParametersFor family.toRightDegreeReductionProfile α n k N ε)
    {KK Cmax K0 : ℝ}
    (hn16 : 16 ≤ n) (hα_pos : 0 < α) (hα_quarter : α ≤ 1 / 4)
    (hga2 : 2 ≤ selGrid.gridAlpha)
    (hKK : 0 ≤ KK) (hCmax : 0 ≤ Cmax)
    (hlogK : Real.log ((selGrid.toSel.selected.fieldPrime ^
          selGrid.toSel.selected.subfieldDegree : ℕ) : ℝ)
        ≤ KK * Real.log (Real.log (n : ℝ)))
    (hlogFieldBound : Real.log ((selGrid.fieldBound + 2 : ℕ) : ℝ) ≤
        (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α + Cmax * Real.log (Real.log (n : ℝ)))
    (hBdelta : selGrid.deltaFieldDegreeBudget = 0)
    (hGridDimBound : (selGrid.gridDim : ℝ) ≤ Real.rpow (Real.logb 2 (n : ℝ)) (1 - α) + 6)
    (hK0 : 26 + 24 * KK + 8 * Cmax ≤ K0) :
    (Real.rpow (Real.logb 2 (n : ℝ)) (1 - α) +
          6 * Real.rpow (Real.logb 2 (n : ℝ)) α + 6) * Real.log 2
      + (selGrid.toSel.selected.source.dimension : ℝ) *
          (Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
            - Real.log (selGrid.gridAlpha : ℝ))
      ≤ K0 * (Real.log (Real.log (n : ℝ))) ^ 2 * (Real.log (n : ℝ)) ^ (1 - α) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le1 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hlogn : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogn1 : (1 : ℝ) ≤ Real.log (n : ℝ) := section96_logn_ge_one_nat hn16
  set L : ℝ := Real.log (Real.log (n : ℝ)) with hLdef
  have hL1 : (1 : ℝ) ≤ L := section96_loglog_ge_one_nat hn16
  have hL0 : (0 : ℝ) ≤ L := le_trans zero_le_one hL1
  set P : ℝ := (Real.log (n : ℝ)) ^ (1 - α) with hPdef
  have he01 : (0 : ℝ) ≤ 1 - α := by linarith
  have he1 : 1 - α ≤ 1 := by linarith
  have hP1 : (1 : ℝ) ≤ P := by
    rw [hPdef]; exact Real.one_le_rpow hlogn1 he01
  have hP0 : (0 : ℝ) ≤ P := le_trans zero_le_one hP1
  set head : ℝ := (Real.log 2) ^ (1 - α) * (Real.log (n : ℝ)) ^ α with hheaddef
  have hhead0 : (0 : ℝ) ≤ head := by
    rw [hheaddef]; positivity
  have hheadleP : head ≤ P := by
    rw [hheaddef, hPdef]
    have hcoef : (Real.log 2) ^ (1 - α) ≤ 1 :=
      le_of_lt (section96_log2_rpow_one_sub_lt_one (by linarith))
    have hexp : (Real.log (n : ℝ)) ^ α ≤ (Real.log (n : ℝ)) ^ (1 - α) :=
      Real.rpow_le_rpow_of_exponent_le hlogn1 (by linarith)
    simpa using head_le_power_from_factors hcoef hexp (Real.rpow_nonneg hlog2.le (1 - α))
      (Real.rpow_nonneg hlogn.le α)
  set R1 : ℝ := Real.rpow (Real.logb 2 (n : ℝ)) (1 - α) with hR1def
  set R2 : ℝ := Real.rpow (Real.logb 2 (n : ℝ)) α with hR2def
  have hn2 : 2 ≤ n := by omega
  have hR1leP : R1 ≤ 2 * P := by
    rw [hR1def, hPdef]; exact section96_rpow_logb_two_le (n := n) hn2 he1
  have hR2leP : R2 ≤ 2 * P := by
    rw [hR2def]
    have h1 : Real.rpow (Real.logb 2 (n : ℝ)) α ≤ 2 * (Real.log (n : ℝ)) ^ α :=
      section96_rpow_logb_two_le (n := n) hn2 (by linarith)
    have h2 : (Real.log (n : ℝ)) ^ α ≤ P := by
      rw [hPdef]; exact Real.rpow_le_rpow_of_exponent_le hlogn1 (by linarith)
    exact logb_alpha_le_power h1 h2
  have hlogbn : (0 : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : (1 : ℕ) ≤ n))
  have hR10 : (0 : ℝ) ≤ R1 := by rw [hR1def]; exact Real.rpow_nonneg hlogbn _
  have hR20 : (0 : ℝ) ≤ R2 := by rw [hR2def]; exact Real.rpow_nonneg hlogbn _
  have hident : R1 * head = Real.log (n : ℝ) := theorem14_rpow_logb_head_eq (α := α) hn16
  set m : ℝ := (selGrid.toSel.selected.source.dimension : ℝ) with hmdef
  have hm_eq : selGrid.toSel.selected.source.dimension = selGrid.gridDim := selGrid.dimension_eq
  have hmR1 : m ≤ R1 + 6 := by rw [hmdef, hm_eq]; exact hGridDimBound
  have hm0 : (0 : ℝ) ≤ m := by rw [hmdef]; positivity
  set K𝕂 : ℕ := selGrid.toSel.selected.fieldPrime ^ selGrid.toSel.selected.subfieldDegree with hKdef
  have hp1 : 1 ≤ selGrid.toSel.selected.fieldPrime :=
    le_of_lt selGrid.toSel.selected.fieldPrime_prime.one_lt
  have hK1 : 1 ≤ K𝕂 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  have hKR1 : (1 : ℝ) ≤ (K𝕂 : ℝ) := by exact_mod_cast hK1
  have hK0R : (0 : ℝ) < (K𝕂 : ℝ) := by linarith [hKR1]
  have hgaR : (1 : ℝ) ≤ (selGrid.gridAlpha : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ selGrid.gridAlpha)
  have hfieldCard_le : (selGrid.toSel.selected.source.fieldCard : ℝ) ≤
      (K𝕂 : ℝ) ^ 3 * ((selGrid.fieldBound + 2 : ℕ) : ℝ) := by
    have h := selGrid.fieldCard_le
    rw [hBdelta, pow_zero, mul_one] at h
    have hcast : ((K𝕂 ^ 2 * (K𝕂 * (selGrid.fieldBound + 2)) : ℕ) : ℝ)
        = (K𝕂 : ℝ) ^ 3 * ((selGrid.fieldBound + 2 : ℕ) : ℝ) := by push_cast; ring
    calc (selGrid.toSel.selected.source.fieldCard : ℝ)
        ≤ ((K𝕂 ^ 2 * (K𝕂 * (selGrid.fieldBound + 2)) : ℕ) : ℝ) := by exact_mod_cast h
      _ = (K𝕂 : ℝ) ^ 3 * ((selGrid.fieldBound + 2 : ℕ) : ℝ) := hcast
  have hBF0 : (0 : ℝ) < ((selGrid.fieldBound + 2 : ℕ) : ℝ) := by positivity
  have hlogFieldCard : Real.log (selGrid.toSel.selected.source.fieldCard : ℝ) ≤
      3 * Real.log (K𝕂 : ℝ) + Real.log ((selGrid.fieldBound + 2 : ℕ) : ℝ) := by
    have hFCpos : (0 : ℝ) < (selGrid.toSel.selected.source.fieldCard : ℝ) := by
      have : 1 ≤ selGrid.toSel.selected.source.fieldCard :=
        le_trans (by omega) selGrid.gridAlpha_le_fieldCard
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one this
    have hrhs : Real.log ((K𝕂 : ℝ) ^ 3 * ((selGrid.fieldBound + 2 : ℕ) : ℝ))
        = 3 * Real.log (K𝕂 : ℝ) + Real.log ((selGrid.fieldBound + 2 : ℕ) : ℝ) := by
      rw [Real.log_mul (pow_ne_zero 3 (ne_of_gt hK0R)) (ne_of_gt hBF0), Real.log_pow]
      push_cast; ring
    calc Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
        ≤ Real.log ((K𝕂 : ℝ) ^ 3 * ((selGrid.fieldBound + 2 : ℕ) : ℝ)) :=
          Real.log_le_log hFCpos hfieldCard_le
      _ = 3 * Real.log (K𝕂 : ℝ) + Real.log ((selGrid.fieldBound + 2 : ℕ) : ℝ) := hrhs
  have hcap : Real.log (n : ℝ) ≤ m * Real.log (selGrid.gridAlpha : ℝ) := by
    have hcapN : n ≤ selGrid.gridAlpha ^ selGrid.gridDim := selGrid.gridCapacity
    have hcapR : (n : ℝ) ≤ ((selGrid.gridAlpha ^ selGrid.gridDim : ℕ) : ℝ) := by exact_mod_cast hcapN
    have hlogcap : Real.log (n : ℝ) ≤ Real.log ((selGrid.gridAlpha ^ selGrid.gridDim : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) hcapR
    rw [Nat.cast_pow, Real.log_pow] at hlogcap
    rw [hmdef, hm_eq]; linarith [hlogcap]
  have hT2 : m * (Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
        - Real.log (selGrid.gridAlpha : ℝ))
      ≤ 3 * m * (KK * L) + 6 * head + m * (Cmax * L) := by
    have hlogFCub : Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
        ≤ 3 * (KK * L) + (head + Cmax * L) := by
      have h1 : 3 * Real.log (K𝕂 : ℝ) ≤ 3 * (KK * L) := by rw [hLdef]; linarith [hlogK]
      have h2 : Real.log ((selGrid.fieldBound + 2 : ℕ) : ℝ) ≤ head + Cmax * L := by
        rw [hheaddef, hLdef]; exact hlogFieldBound
      exact fact7_log_field_card_fold hlogFieldCard h1 h2
    have hmhead : m * head ≤ Real.log (n : ℝ) + 6 * head := by
      have : m * head ≤ (R1 + 6) * head := mul_le_mul_of_nonneg_right hmR1 hhead0
      rw [add_mul, hident] at this
      exact this
    have hstep : m * (Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
          - Real.log (selGrid.gridAlpha : ℝ))
        ≤ m * (3 * (KK * L) + (head + Cmax * L)) - Real.log (n : ℝ) := by
      have hexpand : m * (Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
            - Real.log (selGrid.gridAlpha : ℝ))
          = m * Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
            - m * Real.log (selGrid.gridAlpha : ℝ) := by ring
      rw [hexpand]
      have hub : m * Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
          ≤ m * (3 * (KK * L) + (head + Cmax * L)) :=
        mul_le_mul_of_nonneg_left hlogFCub hm0
      have hfold := fact7_log_gap_step hub hcap
      rw [hexpand] at hfold
      exact hfold
    have hdistrib : m * (3 * (KK * L) + (head + Cmax * L)) - Real.log (n : ℝ)
        = 3 * m * (KK * L) + m * head + m * (Cmax * L) - Real.log (n : ℝ) := by ring
    rw [hdistrib] at hstep
    exact fact7_T2_fold hstep hmhead
  have hT1 : (R1 + 6 * R2 + 6) * Real.log 2 ≤ 20 * P := by
    have hsum : R1 + 6 * R2 + 6 ≤ 2 * P + 6 * (2 * P) + 6 :=
      fact7_T1_sum_fold hR1leP hR2leP
    have hsum2 : 2 * P + 6 * (2 * P) + 6 ≤ 20 * P := fact7_T1_sum2 hP1
    calc (R1 + 6 * R2 + 6) * Real.log 2 ≤ (R1 + 6 * R2 + 6) * 1 :=
          mul_le_mul_of_nonneg_left hlog2le1 (by linarith [hR10, hR20])
      _ = R1 + 6 * R2 + 6 := by ring
      _ ≤ 20 * P := le_trans hsum hsum2
  have hmle8P : m ≤ 8 * P := fact7_m_le_eightP hmR1 hR1leP hP1
  set Q : ℝ := P * L ^ 2 with hQdef
  have hQ0 : (0 : ℝ) ≤ Q := by rw [hQdef]; positivity
  have hL2 : (1 : ℝ) ≤ L ^ 2 := one_le_square_of_one_le hL1
  have hPQ : P ≤ Q := by
    rw [hQdef]
    exact le_mul_square_of_one_le hP0 hL2
  have hmLQ : m * L ≤ 8 * Q := by
    rw [hQdef]
    exact mul_le_eight_mul_square hmle8P hL0 hL1 hP0
  have hb1 : 20 * P ≤ 20 * Q := by linarith [hPQ]
  have hb2 : 3 * m * (KK * L) ≤ 24 * KK * Q := by
    exact three_KK_mL_le hmLQ hKK
  have hb3 : 6 * head ≤ 6 * Q := six_mul_le_of_le_le hheadleP hPQ
  have hb4 : m * (Cmax * L) ≤ 8 * Cmax * Q := by
    exact Cmax_mL_le hmLQ hCmax
  have hfinal : (R1 + 6 * R2 + 6) * Real.log 2
      + m * (Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
          - Real.log (selGrid.gridAlpha : ℝ))
      ≤ (26 + 24 * KK + 8 * Cmax) * Q := by
    exact fact7_hfinal_from_parts hT1 hT2 hb1 hb2 hb3 hb4
  have hKfin : (26 + 24 * KK + 8 * Cmax) * Q ≤ K0 * L ^ 2 * P := by
    have h := mul_le_mul_of_nonneg_right hK0 hQ0
    rw [hQdef] at h ⊢
    exact fact7_K_finish h
  exact le_trans hfinal hKfin


/-- Fact 8, the power-reduction dimension with the additive constant separated. The §9.3-output
target dimension `w = 4·clog₂((j+1)·I+1)` (`I = section96GridInnerDim k d`, `j+1 = k+T(Δ)+1`) is
proportional to `α` up to an additive constant: given `log(j+1) ≤ P·α·loglog n + Cj` and
`log I ≤ α·loglog n + CI`, it is at most `(4(P+1)/log 2)·α·loglog n + Dw` with
`Dw = 4 + (4/log 2)·(log 2 + Cj + CI)`. As in `theorem14_log_Delta_le`, the additive constant
ends up as a constant factor of the binomial coefficient rather than in its exponent. -/
theorem theorem14_powerReductionDim_alpha_sep {n k j d : ℕ} {α P Cj CI : ℝ}
    (hd1 : 1 ≤ d)
    (hAj : Real.log ((j + 1 : ℕ) : ℝ) ≤ P * α * Real.log (Real.log (n : ℝ)) + Cj)
    (hAI : Real.log ((section96GridInnerDim k d : ℕ) : ℝ) ≤
      α * Real.log (Real.log (n : ℝ)) + CI) :
    ((4 * Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) : ℕ) : ℝ) ≤
      (4 * (P + 1) / Real.log 2) * α * Real.log (Real.log (n : ℝ))
        + (4 + (4 / Real.log 2) * (Real.log 2 + Cj + CI)) := by
  set LL : ℝ := Real.log (Real.log (n : ℝ)) with hLL
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2ne : Real.log 2 ≠ 0 := ne_of_gt hlog2pos
  set I : ℕ := section96GridInnerDim k d with hI
  have hID1 : 1 ≤ I := by
    rw [hI, section96GridInnerDim]
    have : 1 ≤ Nat.clog 2 ((k + 1) * d + 1) :=
      Nat.clog_pos (by norm_num) (by
        have : 1 ≤ (k + 1) * d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
        omega)
    omega
  have hjI1 : 1 ≤ (j + 1) * I := Nat.mul_pos (Nat.succ_pos j) hID1
  set M : ℕ := (j + 1) * I + 1 with hM
  have hM2 : 2 ≤ M := by rw [hM]; omega
  have hclog := section96_clog_le_logb (X := M) hM2
  have hMpos : (0 : ℝ) < (M : ℝ) := by rw [hM]; positivity
  have hjIR1 : (1 : ℝ) ≤ (((j + 1) * I : ℕ) : ℝ) := by exact_mod_cast hjI1
  have hMle : ((M : ℕ) : ℝ) ≤ 2 * (((j + 1) * I : ℕ) : ℝ) := by
    rw [hM, Nat.cast_add, Nat.cast_one]; linarith [hjIR1]
  -- log M ≤ log 2 + log(j+1) + log I
  have hlogM : Real.log (M : ℝ) ≤ Real.log 2 + Real.log ((j + 1 : ℕ) : ℝ) + Real.log ((I : ℕ) : ℝ) := by
    have hstep1 : Real.log (M : ℝ) ≤ Real.log (2 * (((j + 1) * I : ℕ) : ℝ)) :=
      Real.log_le_log hMpos hMle
    have hstep2 : Real.log (2 * (((j + 1) * I : ℕ) : ℝ))
        = Real.log 2 + (Real.log ((j + 1 : ℕ) : ℝ) + Real.log ((I : ℕ) : ℝ)) := by
      rw [show (((j + 1) * I : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) * ((I : ℕ) : ℝ) by push_cast; ring,
        Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity)]
    rw [hstep2] at hstep1; linarith
  -- log M ≤ (P+1)·α·LL + (log2 + Cj + CI)
  have hlogM2 : Real.log (M : ℝ) ≤ (P + 1) * α * LL + (Real.log 2 + Cj + CI) := by
    have hAI' : Real.log ((I : ℕ) : ℝ) ≤ α * LL + CI := by rw [hI]; exact hAI
    have : Real.log 2 + Real.log ((j + 1 : ℕ) : ℝ) + Real.log ((I : ℕ) : ℝ)
        ≤ Real.log 2 + (P * α * LL + Cj) + (α * LL + CI) := by linarith [hAj, hAI']
    have hcomb : Real.log 2 + (P * α * LL + Cj) + (α * LL + CI)
        = (P + 1) * α * LL + (Real.log 2 + Cj + CI) := by ring
    exact fact8_logM2_fold hlogM this hcomb
  -- 4·clog₂ M ≤ (4/log2)·log M + 4
  have hclog' : ((Nat.clog 2 M : ℕ) : ℝ) ≤ Real.log (M : ℝ) / Real.log 2 + 1 := by
    have : Real.logb 2 (M : ℝ) = Real.log (M : ℝ) / Real.log 2 := by rw [Real.logb]
    rw [this] at hclog; exact hclog
  have hcast : ((4 * Nat.clog 2 M : ℕ) : ℝ) = 4 * (Nat.clog 2 M : ℝ) := by push_cast; ring
  rw [hcast]
  -- assemble: 4·clog ≤ 4·(log M/log2 + 1); push log M ≤ (P+1)αLL + (log2+Cj+CI)
  set t : ℝ := (Real.log 2)⁻¹ with ht
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have htmul : t * Real.log 2 = 1 := by rw [ht]; exact inv_mul_cancel₀ hlog2ne
  have h4 : 4 * (Nat.clog 2 M : ℝ) ≤ 4 * (Real.log (M : ℝ) * t + 1) := by
    have hcl : ((Nat.clog 2 M : ℕ) : ℝ) ≤ Real.log (M : ℝ) * t + 1 := by
      rw [ht, ← div_eq_mul_inv]; exact hclog'
    exact mul_le_mul_of_nonneg_left hcl (by norm_num : (0:ℝ) ≤ 4)
  have hmul : Real.log (M : ℝ) * t ≤ ((P + 1) * α * LL + (Real.log 2 + Cj + CI)) * t :=
    mul_le_mul_of_nonneg_right hlogM2 ht0
  -- target RHS in terms of t: (4·(P+1)·t)·α·LL + (4 + 4·t·(log2+Cj+CI))
  have hRHS : (4 * (P + 1) / Real.log 2) * α * Real.log (Real.log (n : ℝ))
        + (4 + (4 / Real.log 2) * (Real.log 2 + Cj + CI))
      = (4 * (P + 1) * t) * α * LL + (4 + 4 * t * (Real.log 2 + Cj + CI)) := by
    rw [ht, hLL]; field_simp
  rw [hRHS]
  exact power_reduction_alpha_sep_fold h4 hmul

/-- `2^{c·loglog n} = (log n)^{c·log 2}`: the change-of-base identity turning a `2^{O(loglog)}` binom
factor into a `(log n)^{O(1)}` poly factor.  Holds for any `log n > 0`. -/
theorem two_rpow_loglog_eq {n : ℕ} {c : ℝ} (hLpos : 0 < Real.log (n : ℝ)) :
    (2 : ℝ) ^ (c * Real.log (Real.log (n : ℝ))) = (Real.log (n : ℝ)) ^ (c * Real.log 2) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
    Real.rpow_def_of_pos hLpos]
  ring_nf

/-- Fact 8, abstract form. From `w ≤ Cw·α·loglog n + Dw`, the central-binomial bound
`binom(2w,w) ≤ 2^{2w}`, the bounds on `log |F|` and `log Δ`, and `2·Cw·log 2 ≤ Cκ`, the `b5`
budget satisfies `2·binom·log|F| + log Δ ≤ K5·(loglog n)^P5·(log n)^{(Cκ+1)α}`. The factor
`2^{2w}` becomes `2^{2Dw}·(log n)^{2Cw·log2·α}` (the additive `Dw` becomes the constant factor
`2^{2Dw}`), with `(log n)`-exponent `(2Cw·log2+1)α ≤ (Cκ+1)α = B5 < 1`. -/
theorem theorem14_fact8_b5_domination
    {n : ℕ} {α Cw Dw KF Kd Cκ K5 lF lD B : ℝ} (w P5 : ℕ)
    (hn16 : 16 ≤ n) (hα0 : 0 < α) (hP5 : 1 ≤ P5)
    (hKF : 0 ≤ KF) (hKd : 0 ≤ Kd) (hCw : 0 ≤ Cw)
    (hw : (w : ℝ) ≤ Cw * α * Real.log (Real.log (n : ℝ)) + Dw)
    (hbinom : B ≤ (2 : ℝ) ^ (2 * w))
    (hlF0 : 0 ≤ lF)
    (hlogF : lF ≤ KF * Real.log (Real.log (n : ℝ)) + (Real.log (n : ℝ)) ^ α)
    (hlogΔ : lD ≤ Kd * Real.log (Real.log (n : ℝ)))
    (hgate : 2 * Cw * Real.log 2 ≤ Cκ)
    (hK5 : 2 * ((2 : ℝ) ^ (2 * Dw)) * (KF / α + 1) + Kd ≤ K5) :
    2 * B * lF + lD ≤ K5 * (Real.log (Real.log (n : ℝ))) ^ P5 * (Real.log (n : ℝ)) ^ ((Cκ + 1) * α) := by
  have hn3 : 3 ≤ n := by omega
  set L : ℝ := Real.log (n : ℝ) with hLdef
  have hL1 : (1 : ℝ) ≤ L := by
    rw [hLdef]
    have he16 : Real.exp 1 ≤ (16 : ℝ) := by have := Real.exp_one_lt_d9; linarith
    have h1 : (1 : ℝ) ≤ Real.log (16 : ℝ) := by
      have := Real.log_le_log (Real.exp_pos 1) he16; rwa [Real.log_exp] at this
    exact le_trans h1 (Real.log_le_log (by norm_num) (by exact_mod_cast hn16))
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL1
  set LL : ℝ := Real.log L with hLL
  have hLL1 : (1 : ℝ) ≤ LL := by rw [hLL, hLdef]; exact section96_loglog_ge_one_nat hn16
  have hLL0 : 0 ≤ LL := le_trans zero_le_one hLL1
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hLapos : 0 < L ^ α := Real.rpow_pos_of_pos hL0 α
  -- Step A: binom factor bound  B ≤ 2^{2Dw}·L^{BB},  BB = 2Cw·α·log2
  set BB : ℝ := 2 * Cw * α * Real.log 2 with hBB
  have hBB0 : 0 ≤ BB := by rw [hBB]; positivity
  set KBfac : ℝ := (2 : ℝ) ^ (2 * Dw) with hKBfac
  have hKBfac0 : 0 < KBfac := by rw [hKBfac]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hBfactor : B ≤ KBfac * L ^ BB := by
    refine le_trans hbinom ?_
    have hcast : (2 : ℝ) ^ (2 * w) = (2 : ℝ) ^ ((2 * w : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
    rw [hcast]
    have hexp : ((2 * w : ℕ) : ℝ) ≤ 2 * Dw + 2 * Cw * α * LL := by
      have hcw : ((2 * w : ℕ) : ℝ) = 2 * (w : ℝ) := by push_cast; ring
      rw [hcw]
      exact two_mul_nat_cast_le_of_le hw
    calc (2 : ℝ) ^ ((2 * w : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ (2 * Dw + 2 * Cw * α * LL) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = (2 : ℝ) ^ (2 * Dw) * (2 : ℝ) ^ ((2 * Cw * α) * LL) := by
            rw [Real.rpow_add (by norm_num)]
      _ = KBfac * L ^ BB := by
            rw [hKBfac, hBB, hLL, hLdef,
              two_rpow_loglog_eq (n := n) (c := 2 * Cw * α) hL0]
  -- Step B: field log bound  lF ≤ (KF/α + 1)·L^α
  have hloglog : LL ≤ L ^ α / α := by rw [hLL, hLdef]; exact loglog_le_rpow_div hn3 hα0
  have hlF : lF ≤ (KF / α + 1) * L ^ α := by
    have h1 : KF * LL ≤ KF / α * L ^ α := by
      exact field_log_scaled_by_alpha hloglog hKF hα0
    have hlogF' : lF ≤ KF * LL + L ^ α := by
      rw [hLL, hLdef]
      exact hlogF
    exact field_log_fold hlogF' h1
  -- Step C: 2·B·lF ≤ 2·KBfac·(KF/α+1)·L^{BB+α}
  set KF' : ℝ := KF / α + 1 with hKF'
  have hKF'0 : 0 ≤ KF' := by rw [hKF']; positivity
  have hBlF : 2 * B * lF ≤ 2 * (KBfac * KF') * L ^ (BB + α) := by
    have hstep : B * lF ≤ (KBfac * L ^ BB) * (KF' * L ^ α) :=
      mul_le_mul hBfactor hlF hlF0 (by positivity)
    have hLmul : (KBfac * L ^ BB) * (KF' * L ^ α) = (KBfac * KF') * L ^ (BB + α) := by
      rw [Real.rpow_add hL0]; ring
    calc
      2 * B * lF = 2 * (B * lF) := by ring
      _ ≤ 2 * ((KBfac * KF') * L ^ (BB + α)) := two_mul_bound_via_eq hstep hLmul.le
      _ = 2 * (KBfac * KF') * L ^ (BB + α) := by ring
  -- Step D: BB+α ≤ (Cκ+1)α  and  L^{BB+α} ≤ L^{(Cκ+1)α}
  have hexpD : BB + α ≤ (Cκ + 1) * α := by
    exact exponent_gate_fold hBB hgate hα0.le
  have hLpow : L ^ (BB + α) ≤ L ^ ((Cκ + 1) * α) :=
    Real.rpow_le_rpow_of_exponent_le hL1 hexpD
  have hLe0 : 0 ≤ L ^ ((Cκ + 1) * α) := Real.rpow_nonneg hL0.le _
  have hCκ0 : 0 ≤ Cκ := le_trans (by positivity) hgate
  have hexp0 : 0 ≤ (Cκ + 1) * α := mul_nonneg (by linarith) hα0.le
  have hLLP : (1 : ℝ) ≤ LL ^ P5 := one_le_pow₀ hLL1
  have hLLP0 : 0 ≤ LL ^ P5 := le_trans zero_le_one hLLP
  have h2k : 0 ≤ 2 * (KBfac * KF') := by positivity
  -- 2·B·lF ≤ 2·KBfac·KF'·L^e ≤ 2KBfac·KF'·LL^P5·L^e
  have hT1 : 2 * B * lF ≤ (2 * (KBfac * KF')) * (LL ^ P5 * L ^ ((Cκ + 1) * α)) := by
    refine le_trans hBlF ?_
    have hstep1 : 2 * (KBfac * KF') * L ^ (BB + α) ≤ 2 * (KBfac * KF') * L ^ ((Cκ + 1) * α) :=
      mul_le_mul_of_nonneg_left hLpow h2k
    refine le_trans hstep1 ?_
    apply mul_le_mul_of_nonneg_left _ h2k
    exact le_mul_of_one_le_left hLe0 hLLP
  -- lD ≤ Kd·LL ≤ Kd·LL^P5·L^e
  have hLLpow : LL ≤ LL ^ P5 := by
    calc LL = LL ^ 1 := (pow_one LL).symm
      _ ≤ LL ^ P5 := pow_le_pow_right₀ hLL1 hP5
  have hLge1 : (1 : ℝ) ≤ L ^ ((Cκ + 1) * α) :=
    Real.one_le_rpow hL1 hexp0
  have hT2 : lD ≤ Kd * (LL ^ P5 * L ^ ((Cκ + 1) * α)) := by
    refine le_trans hlogΔ ?_
    calc Kd * LL ≤ Kd * LL ^ P5 := mul_le_mul_of_nonneg_left hLLpow hKd
      _ ≤ Kd * (LL ^ P5 * L ^ ((Cκ + 1) * α)) := by
          apply mul_le_mul_of_nonneg_left _ hKd
          exact le_mul_of_one_le_right hLLP0 hLge1
  -- combine with hK5
  have hfac0 : 0 ≤ LL ^ P5 * L ^ ((Cκ + 1) * α) := by positivity
  calc 2 * B * lF + lD
      ≤ (2 * (KBfac * KF')) * (LL ^ P5 * L ^ ((Cκ + 1) * α))
        + Kd * (LL ^ P5 * L ^ ((Cκ + 1) * α)) := fact8_final_sum_fold hT1 hT2
    _ = (2 * (KBfac * KF') + Kd) * (LL ^ P5 * L ^ ((Cκ + 1) * α)) := by ring
    _ ≤ K5 * (LL ^ P5 * L ^ ((Cκ + 1) * α)) := by
          apply mul_le_mul_of_nonneg_right _ hfac0
          have he : 2 * (KBfac * KF') = 2 * KBfac * KF' := by ring
          rw [he]; exact hK5
    _ = K5 * LL ^ P5 * L ^ ((Cκ + 1) * α) := by ring



/-- Fact 8, the bound on `log(k+T(Δ)+1)`. From `log Δ ≤ P·α·loglog n + Cδ`, `T ≤ Cup·Δ` and
`k ≤ Ck·(log n)^α`, the inner-arity atom `j+1 = k+T(Δ)+1` satisfies
`log(k+T+1) ≤ P·α·loglog n + log(Ck + Cup·e^{Cδ} + 1)`. -/
theorem theorem14_logj_alpha_sep {n k Δ T : ℕ} {α P Cδ Cup Ck : ℝ}
    (hn16 : 16 ≤ n) (hP1 : 1 ≤ P) (hα0 : 0 < α) (hΔ1 : 1 ≤ Δ)
    (hCup0 : 0 < Cup) (hCk0 : 0 ≤ Ck)
    (hlogΔ : Real.log (Δ : ℝ) ≤ P * α * Real.log (Real.log (n : ℝ)) + Cδ)
    (hT : (T : ℝ) ≤ Cup * (Δ : ℝ))
    (hk : (k : ℝ) ≤ Ck * (Real.log (n : ℝ)) ^ α) :
    Real.log ((k + T + 1 : ℕ) : ℝ) ≤
      P * α * Real.log (Real.log (n : ℝ)) + Real.log (Ck + Cup * Real.exp Cδ + 1) := by
  set L : ℝ := Real.log (n : ℝ) with hLdef
  have hL0 : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hL1 : (1 : ℝ) ≤ L := by
    rw [hLdef]
    have he16 : Real.exp 1 ≤ (16 : ℝ) := by have := Real.exp_one_lt_d9; linarith
    have h1 : (1 : ℝ) ≤ Real.log (16 : ℝ) := by
      have := Real.log_le_log (Real.exp_pos 1) he16; rwa [Real.log_exp] at this
    exact le_trans h1 (Real.log_le_log (by norm_num) (by exact_mod_cast hn16))
  have hPα0 : 0 ≤ P * α := by positivity
  have hαPα : α ≤ P * α := alpha_le_mul_of_one_le hP1 hα0.le
  have hLPα1 : (1 : ℝ) ≤ L ^ (P * α) := Real.one_le_rpow hL1 hPα0
  have hLPαpos : 0 < L ^ (P * α) := Real.rpow_pos_of_pos hL0 _
  have hLαpos : 0 < L ^ α := Real.rpow_pos_of_pos hL0 _
  -- Δ ≤ e^{Cδ}·L^{Pα}
  have hΔr0 : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hLL : Real.exp (P * α * Real.log L) = L ^ (P * α) := by
    rw [Real.rpow_def_of_pos hL0]; ring_nf
  have hΔb : (Δ : ℝ) ≤ Real.exp Cδ * L ^ (P * α) := by
    have hmono : (Δ : ℝ) ≤ Real.exp (P * α * Real.log L + Cδ) := by
      calc (Δ : ℝ) = Real.exp (Real.log (Δ : ℝ)) := (Real.exp_log hΔr0).symm
        _ ≤ Real.exp (P * α * Real.log L + Cδ) := Real.exp_le_exp.mpr hlogΔ
    rwa [Real.exp_add, hLL, mul_comm] at hmono
  -- k ≤ Ck·L^α ≤ Ck·L^{Pα}
  have hLαPα : L ^ α ≤ L ^ (P * α) := Real.rpow_le_rpow_of_exponent_le hL1 hαPα
  have hkb : (k : ℝ) ≤ Ck * L ^ (P * α) := by
    rw [hLdef] at hk
    calc (k : ℝ) ≤ Ck * L ^ α := hk
      _ ≤ Ck * L ^ (P * α) := mul_le_mul_of_nonneg_left hLαPα hCk0
  -- T ≤ Cup·e^{Cδ}·L^{Pα}
  have hTb : (T : ℝ) ≤ Cup * Real.exp Cδ * L ^ (P * α) := by
    calc (T : ℝ) ≤ Cup * (Δ : ℝ) := hT
      _ ≤ Cup * (Real.exp Cδ * L ^ (P * α)) :=
          mul_le_mul_of_nonneg_left hΔb hCup0.le
      _ = Cup * Real.exp Cδ * L ^ (P * α) := by ring
  -- k+T+1 ≤ (Ck + Cup·e^{Cδ} + 1)·L^{Pα}
  have hConst0 : 0 < Ck + Cup * Real.exp Cδ + 1 := by positivity
  have hsum : ((k + T + 1 : ℕ) : ℝ) ≤ (Ck + Cup * Real.exp Cδ + 1) * L ^ (P * α) := by
    have hcast : ((k + T + 1 : ℕ) : ℝ) = (k : ℝ) + (T : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    exact sum_three_le_scaled hkb hTb hLPα1
  -- take log
  have hpos : (0 : ℝ) < ((k + T + 1 : ℕ) : ℝ) := by positivity
  calc Real.log ((k + T + 1 : ℕ) : ℝ)
      ≤ Real.log ((Ck + Cup * Real.exp Cδ + 1) * L ^ (P * α)) := Real.log_le_log hpos hsum
    _ = Real.log (Ck + Cup * Real.exp Cδ + 1) + Real.log (L ^ (P * α)) := by
        rw [Real.log_mul (ne_of_gt hConst0) (ne_of_gt hLPαpos)]
    _ = Real.log (Ck + Cup * Real.exp Cδ + 1) + P * α * Real.log L := by
        rw [Real.log_rpow hL0]
    _ = P * α * Real.log (Real.log (n : ℝ)) + Real.log (Ck + Cup * Real.exp Cδ + 1) := by
        rw [hLdef]; ring

/-- Fact 8, the bound on `log(section96GridInnerDim)`. From
`section96_gridInnerDim_clog_le_poly`,
`log(section96GridInnerDim k d) ≤ α·loglog n + log(theorem14GridInnerClogConstant α Ck)`, with
the additive constant separated. -/
theorem theorem14_logInnerDim_alpha_sep {n k d gridDim gridAlpha : ℕ} {α Ck : ℝ}
    (hn : 65536 ≤ n) (hα0 : 0 < α) (hα4 : α ≤ 1 / 4) (hCk0 : 0 ≤ Ck)
    (hgd1 : 1 ≤ gridDim) (hga2 : 2 ≤ gridAlpha)
    (hd_eq : d = gridDim * (gridAlpha - 1))
    (hk : (k : ℝ) ≤ Ck * (Real.log (n : ℝ)) ^ α)
    (hGridDimBound : (gridDim : ℝ) ≤ Real.rpow (Real.logb 2 (n : ℝ)) (1 - α) + 6)
    (hGridAlphaLogBound :
      Real.logb 2 (gridAlpha : ℝ) ≤ Real.rpow (Real.logb 2 (n : ℝ)) α + 1) :
    Real.log ((section96GridInnerDim k d : ℕ) : ℝ) ≤
      α * Real.log (Real.log (n : ℝ))
        + Real.log (theorem14GridInnerClogConstant α Ck) := by
  set L : ℝ := Real.log (n : ℝ) with hLdef
  have hL0 : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLαpos : 0 < L ^ α := Real.rpow_pos_of_pos hL0 α
  -- I ≤ KB·L^α
  have hIle : ((section96GridInnerDim k d : ℕ) : ℝ) ≤
      theorem14GridInnerClogConstant α Ck * L ^ α := by
    have h := section96_gridInnerDim_clog_le_poly (α := α) (n := n) (k := k)
      (gridDim := gridDim) (gridAlpha := gridAlpha) hn hα0 hα4 hCk0 hgd1 hga2 hk
      hGridDimBound hGridAlphaLogBound
    rw [section96GridInnerDim, hd_eq]; rw [hLdef]; exact h
  -- KB > 0
  have hKB0 : 0 < theorem14GridInnerClogConstant α Ck := by
    rw [theorem14GridInnerClogConstant]
    have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlogCk1 : 0 ≤ Real.log (Ck + 1) := Real.log_nonneg (by linarith)
    have hloglog2neg : Real.log (Real.log 2) < 0 :=
      Real.log_neg hlog2pos (by have := Real.log_two_lt_d9; linarith)
    have hrp : (0 : ℝ) ≤ (Real.log 2) ^ (1 - α) := Real.rpow_nonneg (le_of_lt hlog2pos) _
    have hinner : 0 < (Real.log 2 + Real.log (Ck + 1)
        + (1 + (2 * (1 - Real.log (Real.log 2)) + Real.log 2) / α)
        + (Real.log 2) ^ (1 - α)) / Real.log 2 + 1 := by
      have hdiv0 : 0 ≤ (2 * (1 - Real.log (Real.log 2)) + Real.log 2) / α :=
        div_nonneg (grid_inner_cd_nonneg hloglog2neg hlog2pos) hα0.le
      have hnum : 0 ≤ Real.log 2 + Real.log (Ck + 1)
          + (1 + (2 * (1 - Real.log (Real.log 2)) + Real.log 2) / α)
          + (Real.log 2) ^ (1 - α) := by
        exact four_term_nonneg hlog2pos.le hlogCk1 (by linarith [hdiv0]) hrp
      have : 0 ≤ (Real.log 2 + Real.log (Ck + 1)
          + (1 + (2 * (1 - Real.log (Real.log 2)) + Real.log 2) / α)
          + (Real.log 2) ^ (1 - α)) / Real.log 2 := div_nonneg hnum hlog2pos.le
      linarith
    positivity
  -- I ≥ 1
  have hI1 : 1 ≤ section96GridInnerDim k d := by
    rw [section96GridInnerDim]
    have : 1 ≤ Nat.clog 2 ((k + 1) * d + 1) :=
      Nat.clog_pos (by norm_num) (by
        have : 1 ≤ (k + 1) * d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by
          rw [hd_eq]; exact Nat.mul_ne_zero (by omega) (by omega)))
        omega)
    omega
  have hIpos : (0 : ℝ) < ((section96GridInnerDim k d : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < section96GridInnerDim k d)
  calc Real.log ((section96GridInnerDim k d : ℕ) : ℝ)
      ≤ Real.log (theorem14GridInnerClogConstant α Ck * L ^ α) := Real.log_le_log hIpos hIle
    _ = Real.log (theorem14GridInnerClogConstant α Ck) + Real.log (L ^ α) := by
        rw [Real.log_mul (ne_of_gt hKB0) (ne_of_gt hLαpos)]
    _ = α * Real.log (Real.log (n : ℝ)) + Real.log (theorem14GridInnerClogConstant α Ck) := by
        rw [Real.log_rpow hL0, hLdef]; ring

/-- The outer target of the balanced construction has `encodingDegree = dimension` (`e = w`), by
the §9.3 identity `target_dimension_eq_encodingDegree`, so the central binomial coefficient is
`binom(w+e,w) = binom(2w,w)`. -/
theorem theorem14_r2ProducerData_target_encodingDegree_eq_dimension
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    (lemma95_r2ProducerData_balanced_def family input externals).toR2Data.composition.outer.target.encodingDegree =
      (lemma95_r2ProducerData_balanced_def family input externals).toR2Data.composition.outer.target.dimension := by
  have h := (lemma95_outerOutput_balanced family input
    externals.section96).target_dimension_eq_encodingDegree
  have hEnc : (lemma95_r2ProducerData_balanced_def family input
        externals).toR2Data.composition.outer.target.encodingDegree =
      (lemma95_outerOutput_balanced family input externals.section96).algorithm.target.encodingDegree := by
    change (lemma95_r2ProducerData_balanced_def family input
        externals).composition.outer.target.encodingDegree = _
    rw [(lemma95_r2ProducerData_balanced_def family input externals).composition_outer_eq,
      lemma95_r2ProducerData_balanced_def_outerOutput]
  have hDim : (lemma95_r2ProducerData_balanced_def family input
        externals).toR2Data.composition.outer.target.dimension =
      (lemma95_outerOutput_balanced family input externals.section96).algorithm.target.dimension := by
    change (lemma95_r2ProducerData_balanced_def family input
        externals).composition.outer.target.dimension = _
    rw [(lemma95_r2ProducerData_balanced_def family input externals).composition_outer_eq,
      lemma95_r2ProducerData_balanced_def_outerOutput]
  rw [hEnc, hDim]; exact h.symm

/-- Fact 8. For the balanced construction at a grid instance, the `b5` budget satisfies
`2·binom(w+e,w)·log|F| + log Δ ≤ K5·(loglog n)^P5·(log n)^{(Cκ+1)α}`, where `e = w` is the
§9.3 power-reduction dimension, `K5` is the assembled constant, and `8·(P+1) ≤ Cκ`
(`theorem14GridCkappa_ge_binom`). It combines `theorem14_powerReductionDim_alpha_sep`,
`theorem14_logj_alpha_sep`, `theorem14_logInnerDim_alpha_sep`, the central-binomial bound
`binom(2w,w) ≤ 2^{2w}`, and `theorem14_fact8_b5_domination`. -/
theorem theorem14_fact8_b5_combined
    (family : BipartiteExpanderFamily) {α ε : ℝ} {n k N : ℕ}
    (selGrid : Section96SelectedGridParametersFor family.toRightDegreeReductionProfile α n k N ε)
    {P Cδ Cup KF Kd Cκ : ℝ} (P5 : ℕ)
    (hn65536 : 65536 ≤ n) (hα_pos : 0 < α) (hα_quarter : α ≤ 1 / 4) (hP1 : 1 ≤ P)
    (hP5 : 1 ≤ P5)
    (hΔ1 : 1 ≤ selGrid.toSel.selected.Delta)
    (hgd1 : 1 ≤ selGrid.gridDim) (hga2 : 2 ≤ selGrid.gridAlpha)
    (hKF : 0 ≤ KF) (hKd : 0 ≤ Kd) (hCup0 : 0 < Cup)
    (hlogΔtight : Real.log (selGrid.toSel.selected.Delta : ℝ) ≤
      P * α * Real.log (Real.log (n : ℝ)) + Cδ)
    (hT : (family.toRightDegreeReductionProfile.T selGrid.toSel.selected.Delta : ℝ) ≤
      Cup * (selGrid.toSel.selected.Delta : ℝ))
    (hk : (k : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ α)
    (hlogF : Real.log (selGrid.toSel.selected.source.fieldCard : ℝ) ≤
      KF * Real.log (Real.log (n : ℝ)) + (Real.log (n : ℝ)) ^ α)
    (hlogF0 : 0 ≤ Real.log (selGrid.toSel.selected.source.fieldCard : ℝ))
    (hlogΔloose : Real.log (selGrid.toSel.selected.Delta : ℝ) ≤
      Kd * Real.log (Real.log (n : ℝ)))
    (hGridDimBound : (selGrid.gridDim : ℝ) ≤ Real.rpow (Real.logb 2 (n : ℝ)) (1 - α) + 6)
    (hGridAlphaLogBound :
      Real.logb 2 (selGrid.gridAlpha : ℝ) ≤ Real.rpow (Real.logb 2 (n : ℝ)) α + 1)
    (hgate : 8 * (P + 1) ≤ Cκ)
    (hdec : selGrid.toSel.selected.source.encodingDegree *
        lemma93PolyQ k (Nat.clog 2 (selGrid.toSel.selected.source.encodingDegree + 2))
          selGrid.toSel.selected.Delta ≤ selGrid.toSel.selected.source.decodingDegree)
    (hsub : SubpowerLogProductWitness
        selGrid.toSel.selected.source.dimension k selGrid.toSel.selected.source.encodingDegree)
    (externals : Lemma95R2Externals_balanced family
      (lemma95R2Input_of_selected family selGrid.toSel hdec hsub)) :
    (2 * ((Nat.choose
            ((lemma95_r2ProducerData_balanced_def family
              (lemma95R2Input_of_selected family selGrid.toSel hdec hsub)
              externals).toR2Data.composition.outer.target.dimension +
            (lemma95_r2ProducerData_balanced_def family
              (lemma95R2Input_of_selected family selGrid.toSel hdec hsub)
              externals).toR2Data.composition.outer.target.encodingDegree)
            (lemma95_r2ProducerData_balanced_def family
              (lemma95R2Input_of_selected family selGrid.toSel hdec hsub)
              externals).toR2Data.composition.outer.target.dimension : ℕ) : ℝ)) *
          Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
        + Real.log (selGrid.toSel.selected.Delta : ℝ)
      ≤ (2 * ((2 : ℝ) ^ (2 * (4 + (4 / Real.log 2) *
              (Real.log 2
                + Real.log ((Real.log 2) ^ (-α)
                    + Cup * Real.exp Cδ + 1)
                + Real.log (theorem14GridInnerClogConstant α ((Real.log 2) ^ (-α))))))) *
            (KF / α + 1) + Kd)
          * (Real.log (Real.log (n : ℝ))) ^ P5 * (Real.log (n : ℝ)) ^ ((Cκ + 1) * α) := by
  have hn16 : 16 ≤ n := by omega
  have hn1 : 1 < n := by omega
  set W : ℕ := (lemma95_r2ProducerData_balanced_def family
    (lemma95R2Input_of_selected family selGrid.toSel hdec hsub)
    externals).toR2Data.composition.outer.target.dimension with hW
  set E : ℕ := (lemma95_r2ProducerData_balanced_def family
    (lemma95R2Input_of_selected family selGrid.toSel hdec hsub)
    externals).toR2Data.composition.outer.target.encodingDegree with hE
  -- `k ≤ (log 2)^{-α}·(log n)^α`
  have hk' : (k : ℝ) ≤ (Real.log 2) ^ (-α) * (Real.log (n : ℝ)) ^ α := by
    rw [← rpow_logb_eq_scale_mul_rpow_log hn1]; exact hk
  have hd1 : 1 ≤ selGrid.toSel.selected.source.encodingDegree := by
    rw [selGrid.encodingDegree_eq]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  -- α-separated atom bounds.
  have hAj : Real.log ((k + family.toRightDegreeReductionProfile.T
        selGrid.toSel.selected.Delta + 1 : ℕ) : ℝ) ≤
      P * α * Real.log (Real.log (n : ℝ))
        + Real.log ((Real.log 2) ^ (-α) + Cup * Real.exp Cδ + 1) :=
    theorem14_logj_alpha_sep hn16 hP1 hα_pos hΔ1 hCup0
      (Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _)
      hlogΔtight hT hk'
  have hAI : Real.log ((section96GridInnerDim k
        selGrid.toSel.selected.source.encodingDegree : ℕ) : ℝ) ≤
      α * Real.log (Real.log (n : ℝ))
        + Real.log (theorem14GridInnerClogConstant α ((Real.log 2) ^ (-α))) :=
    theorem14_logInnerDim_alpha_sep hn65536 hα_pos hα_quarter
      (Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _)
      hgd1 hga2 selGrid.encodingDegree_eq hk' hGridDimBound hGridAlphaLogBound
  -- α-separated `w` bound.
  have hwval : (W : ℝ) ≤
      (4 * (P + 1) / Real.log 2) * α * Real.log (Real.log (n : ℝ))
        + (4 + (4 / Real.log 2) *
            (Real.log 2
              + Real.log ((Real.log 2) ^ (-α) + Cup * Real.exp Cδ + 1)
              + Real.log (theorem14GridInnerClogConstant α ((Real.log 2) ^ (-α))))) := by
    rw [hW, theorem14_r2ProducerData_target_dimension_eq]
    exact theorem14_powerReductionDim_alpha_sep (n := n) (k := k)
      (j := k + family.toRightDegreeReductionProfile.T selGrid.toSel.selected.Delta)
      (d := selGrid.toSel.selected.source.encodingDegree) hd1 hAj hAI
  -- `e = w`.
  have he : E = W := by
    rw [hE, hW]
    exact theorem14_r2ProducerData_target_encodingDegree_eq_dimension family
      (lemma95R2Input_of_selected family selGrid.toSel hdec hsub) externals
  -- central binom `binom(w+e,w) ≤ 2^{2w}`.
  have hbinom : ((Nat.choose (W + E) W : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * W) := by
    rw [he]
    have hnat : Nat.choose (W + W) W ≤ 2 ^ (W + W) := Nat.choose_le_two_pow _ _
    have he2 : W + W = 2 * W := by ring
    calc ((Nat.choose (W + W) W : ℕ) : ℝ)
        ≤ ((2 ^ (W + W) : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = (2 : ℝ) ^ (2 * W) := by rw [he2]; push_cast; ring
  -- `2·Cw·log2 = 8(P+1) ≤ Cκ`.
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hgate' : 2 * (4 * (P + 1) / Real.log 2) * Real.log 2 ≤ Cκ := by
    have heq : 2 * (4 * (P + 1) / Real.log 2) * Real.log 2 = 8 * (P + 1) := by
      field_simp; ring
    rw [heq]; exact hgate
  have hCw0 : 0 ≤ 4 * (P + 1) / Real.log 2 := by positivity
  exact theorem14_fact8_b5_domination (w := W) P5 hn16 hα_pos hP5
    hKF hKd hCw0 hwval hbinom hlogF0 hlogF hlogΔloose hgate' le_rfl



end
end PCP.MRTwoQuery
