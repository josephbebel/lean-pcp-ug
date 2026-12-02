import PCP.MRTwoQuery.Theorem14.SizeCore

/-!
# Theorem 14: the instance with no tuples

The case `N = 0` of Theorem 14 of Moshkovitz–Raz, *Two Query PCP with Sub-Constant Error*: for an
empty tuple collection, the empty binary bipartite LDRC satisfies all the estimates.
-/

namespace PCP.MRTwoQuery
section

noncomputable section
/-- Theorem 14 for `N = 0`: the trivial instance.

For an empty tuple collection (`N = 0`), the binary bipartite LDRC is the empty graph
(`A = B = Edge = Empty`, `SigmaA = SigmaB = Unit`). All clauses quantified over edges
(`tupleIndex_regular`, `leftDegree_eq`, `rightDegree_eq`, completeness, soundness) hold vacuously,
and the eight finite estimates of Theorem 14 hold trivially: graph size `0`, degrees `0`, alphabet
logarithms `log 2` dominated by the right-alphabet constant (`≥ 1`) and the left-alphabet constant
(`≥ 16`) against the stabilized error scales (`> log 3`, `≥ 1`), soundness constant equal to
`theorem14SoundnessConstant`, and list bound the constant `1`. Theorem 14 is stated for all `N`;
the case `N ≥ 1` uses the §9.6 construction. -/
noncomputable def theorem14InstanceData_trivial_zero
    (family : BipartiteExpanderFamily)
    {α : ℝ} {n k : ℕ} (tuple : Fin 0 → Fin k → Fin n) {ε : ℝ}
    (h : section96ParameterRange α n k ε)
    (listMax_C listMax_p : ℝ) (hlistMax_C : 1 ≤ listMax_C) (hlistMax_p : 0 ≤ listMax_p) :
    Theorem14InstanceData α theorem14Overhead
      theorem14SoundnessConstant (theorem14SizeConstant family)
      (theorem14LeftAlphabetConstant family) (theorem14LeftAlphabetExponent family)
      (theorem14RightAlphabetConstant family)
      (theorem14LeftDegreeConstant family) (theorem14LeftDegreeExponent family)
      (theorem14RightDegreeConstant family)
      listMax_C listMax_p
      (theorem14SizeThreshold family)
      tuple ε := by
  classical
  -- Unpack the `0 < ε < 1`, `1 ≤ k` budgets from the parameter range.
  obtain ⟨_hn, hk1, _hk2, hε0, _hεlb, hε1⟩ := h
  -- Stabilized error scales.
  have hinvε : (1 : ℝ) < PCP.inverseErrorScale ε := by
    unfold PCP.inverseErrorScale
    rw [lt_div_iff₀ hε0]; linarith
  have hsnd_pos : 0 < theorem14SoundnessConstant := theorem14SoundnessConstant_pos
  -- The list bound `l_max ≡ 1`.
  let listProfile : ListBoundProfile :=
    { bound := fun _ => 1
      positive := fun _ _ _ => by norm_num
      decreasing := fun _ _ _ => le_refl _ }
  let quality : LDRCQuality :=
    { deltaMin := ε
      listMax := listProfile
      deltaMin_pos := hε0
      deltaMin_lt_one := hε1 }
  -- The trivial/degenerate binary LDRC over the empty tuple collection.
  let binary : BinaryBipartiteLDRC n k 0 tuple :=
    { A := Empty, B := Empty, Edge := Empty, SigmaA := Unit, SigmaB := Unit
      fintypeA := inferInstance, fintypeB := inferInstance, fintypeEdge := inferInstance
      fintypeSigmaA := inferInstance, fintypeSigmaB := inferInstance
      decEqA := inferInstance, decEqB := inferInstance
      left := Empty.elim, right := Empty.elim
      project := fun e => Empty.elim e
      tupleIndex := Empty.elim
      eval := fun e => Empty.elim e
      quality := quality
      soundnessConstant := theorem14SoundnessConstant
      soundnessConstant_pos := hsnd_pos
      leftDegree := 0, rightDegree := 0
      tupleMultiplicity := 1, tupleMultiplicity_pos := by norm_num
      tupleIndex_regular := fun i => i.elim0
      leftDegree_eq := fun a => a.elim
      rightDegree_eq := fun b => b.elim
      completeness := fun _x => ⟨Empty.elim, Empty.elim, fun e => e.elim⟩
      soundness := by
        intro CB δ hδlb _hδ1
        refine ⟨[], by norm_num, ?_⟩
        intro CA
        have hδ0 : 0 < δ := lt_of_lt_of_le hε0 hδlb
        have hempty : ∀ P : Empty → Prop, @Probability.eventProb Empty _ P = 0 := by
          intro P; simp [Probability.eventProb, Probability.avg]
        rw [hempty]
        exact mul_nonneg (le_of_lt hsnd_pos) (le_of_lt hδ0) }
  -- Common positivity facts for the finite estimates.
  have hrightAlph_ge_one : 1 ≤ theorem14RightAlphabetConstant family := by
    unfold theorem14RightAlphabetConstant
    have h0a : 0 ≤ max 0 (Real.log (2 * 65 : ℝ) / Real.log 2) := le_max_left _ _
    have h0b : 0 ≤ max 0 (theorem14LogBudgetConstant 1 787) := le_max_left _ _
    have h0c : 0 ≤ max 0 (theorem14LogBudgetConstant theorem14CodeAbsorptionConstant 787) :=
      le_max_left _ _
    have h0d : 0 ≤ max 0
        (theorem14LogBudgetConstant
          (theorem14InnerAbsorptionConstant family.toRightDegreeReductionProfile)
          (((1 : ℝ) / 12) * ((1 : ℝ) / 787))⁻¹) := le_max_left _ _
    linarith
  have hlog2_le_one : Real.log 2 ≤ 1 := le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinvε_pos : 0 < PCP.inverseErrorScale ε := lt_trans (by norm_num) hinvε
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  refine
    { binary := binary
      deltaMin_eq := rfl
      listMax_polynomial :=
        { constant := 1
          exponent := 0
          constant_pos := by norm_num
          exponent_nonneg := le_refl _
          bound := fun δ _ _ => by
            have : Real.rpow (PCP.inverseErrorScale δ) 0 = 1 := Real.rpow_zero _
            show (1 : ℝ) ≤ 1 * Real.rpow (PCP.inverseErrorScale δ) 0
            rw [this, one_mul] }
      listMax_bound := fun δ hδ0 hδ1 => by
        -- `binary.quality.listMax.bound δ = 1` (the constant profile); `1 ≤ listMax_C ≤
        -- listMax_C * (1/δ)^listMax_p` since `1/δ ≥ 1` and `listMax_p ≥ 0`.
        show (1 : ℝ) ≤ listMax_C * Real.rpow (PCP.inverseErrorScale δ) listMax_p
        have hinvδ : (1 : ℝ) ≤ PCP.inverseErrorScale δ := by
          unfold PCP.inverseErrorScale
          rw [le_div_iff₀ hδ0]; linarith
        have hrpow : (1 : ℝ) ≤ Real.rpow (PCP.inverseErrorScale δ) listMax_p :=
          Real.one_le_rpow hinvδ hlistMax_p
        calc (1 : ℝ) ≤ listMax_C := hlistMax_C
          _ = listMax_C * 1 := (mul_one _).symm
          _ ≤ listMax_C * Real.rpow (PCP.inverseErrorScale δ) listMax_p :=
              mul_le_mul_of_nonneg_left hrpow (le_trans zero_le_one hlistMax_C)
      soundnessConstant_bound := le_refl _
      size_bound := ?_
      leftAlphabet_bound := ?_
      rightAlphabet_bound := ?_
      leftDegree_bound := ?_
      rightDegree_bound := ?_ }
  · -- size: the graph is empty, so `graphSize = 0 ≤` the nonnegative right-hand side.
    intro _hn₀
    have hsize : BinaryBipartiteLDRC.graphSize binary = 0 := by
      show @Fintype.card Empty _ + @Fintype.card Empty _ + @Fintype.card Empty _ = 0
      simp
    rw [hsize]
    have hrpow : 0 ≤ Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) (theorem14Overhead n) :=
      le_of_lt (Real.rpow_pos_of_pos (by positivity) _)
    rw [Nat.cast_zero]
    apply mul_nonneg (mul_nonneg (le_of_lt (theorem14SizeConstant_pos family)) (by positivity))
      hrpow
  · -- left alphabet: `log 2 ≤ leftAlphabet_C · k · (1/ε)^p`, since `leftAlphabet_C ≥ 16`.
    have hcard : @Fintype.card binary.SigmaA binary.fintypeSigmaA = 1 := by
      show @Fintype.card Unit _ = 1; simp
    rw [hcard]
    have hlogNat : PCP.logNatSize 1 = Real.log 2 := by
      unfold PCP.logNatSize; norm_num
    rw [hlogNat]
    have hLAC : (16 : ℝ) ≤ theorem14LeftAlphabetConstant family := by
      unfold theorem14LeftAlphabetConstant
      have hr3 : (1 : ℝ) ≤ Real.rpow 3 (theorem14LeftAlphabetExponent family) :=
        Real.one_le_rpow (by norm_num) (theorem14LeftAlphabetExponent_nonneg family)
      nlinarith [hrightAlph_ge_one, hr3]
    have hrpow_ge_one :
        (1 : ℝ) ≤ Real.rpow (PCP.inverseErrorScale ε) (theorem14LeftAlphabetExponent family) :=
      Real.one_le_rpow (le_of_lt hinvε) (theorem14LeftAlphabetExponent_nonneg family)
    have hLAC1 : (1 : ℝ) ≤ theorem14LeftAlphabetConstant family := le_trans (by norm_num) hLAC
    have hprod1 : (1 : ℝ) ≤ theorem14LeftAlphabetConstant family * (k : ℝ) :=
      one_le_mul_of_one_le_of_one_le hLAC1 hkR
    have hprod2 :
        (1 : ℝ) ≤ theorem14LeftAlphabetConstant family * (k : ℝ) *
            Real.rpow (PCP.inverseErrorScale ε) (theorem14LeftAlphabetExponent family) :=
      one_le_mul_of_one_le_of_one_le hprod1 hrpow_ge_one
    exact le_trans hlog2_le_one hprod2
  · -- right alphabet: `log 2 ≤ rightAlphabet_C · log(1/ε + 2)`.
    have hcard : @Fintype.card binary.SigmaB binary.fintypeSigmaB = 1 := by
      show @Fintype.card Unit _ = 1; simp
    rw [hcard]
    have hlogNat : PCP.logNatSize 1 = Real.log 2 := by
      unfold PCP.logNatSize; norm_num
    rw [hlogNat]
    have herr : Real.log 2 ≤ errorLogScale ε := by
      unfold errorLogScale
      apply Real.log_le_log (by norm_num)
      linarith [hinvε_pos]
    have herr_nonneg : 0 ≤ errorLogScale ε := le_trans (le_of_lt hlog2_pos) herr
    calc Real.log 2 ≤ errorLogScale ε := herr
      _ ≤ theorem14RightAlphabetConstant family * errorLogScale ε := by
          nlinarith [hrightAlph_ge_one, herr_nonneg]
  · -- left degree: `0 ≤ 2^(...)`.
    have hdeg : binary.leftDegree = 0 := rfl
    rw [hdeg]
    show ((0 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_zero]
    exact le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
  · -- right degree: `0 ≤ (1/ε + 2)^(...)`.
    have hdeg : binary.rightDegree = 0 := rfl
    rw [hdeg]
    show ((0 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_zero]
    exact le_of_lt (Real.rpow_pos_of_pos (by unfold errorPolyScale; linarith [hinvε_pos]) _)

end

end
end PCP.MRTwoQuery
