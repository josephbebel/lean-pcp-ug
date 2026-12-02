import PCP.MRTwoQuery.Theorem10.Fallback
import PCP.MRTwoQuery.LowRegime.Boundary
import PCP.MRTwoQuery.Theorem10.ThresholdedRegime
import PCP.MRTwoQuery.Theorem67Prerequisites
import PCP.MRTwoQuery.Theorem14.Assembly
import PCP.MRTwoQuery.Theorem10.EnvelopeWidening

/-!
# Label Cover assembly from low-error projection-game families
-/

namespace PCP.MRTwoQuery
section

noncomputable section

open DHK

namespace Theorem10RegimeClamp

variable (ε : ℕ → ℝ) (β : ℝ) (Nhi : ℕ)

/-- The clamped error schedule: below `Nhi`, `epsH` is `ε`; at or above `Nhi`, it is
`max (ε n) (1 / (log n) ^ β)`, so it satisfies the polylog floor everywhere past `Nhi`. -/
def epsH (n : ℕ) : ℝ :=
  if Nhi ≤ n then max (ε n) (1 / Real.log n ^ β) else ε n

theorem epsH_pos (hε_pos : ∀ n, 0 < ε n) (n : ℕ) : 0 < epsH ε β Nhi n := by
  unfold epsH
  split_ifs with h
  · exact lt_of_lt_of_le (hε_pos n) (le_max_left _ _)
  · exact hε_pos n

theorem epsH_lt_one (hε_lt_one : ∀ n, ε n < 1) (hNhi : ∀ n, Nhi ≤ n → 1 < Real.log n ^ β)
    (n : ℕ) : epsH ε β Nhi n < 1 := by
  unfold epsH
  split_ifs with h
  · have hfloor_pos : (0 : ℝ) < Real.log n ^ β := by linarith [hNhi n h]
    have hfloor_lt1 : 1 / Real.log n ^ β < 1 := by
      rw [div_lt_one hfloor_pos]; exact hNhi n h
    exact max_lt (hε_lt_one n) hfloor_lt1
  · exact hε_lt_one n

theorem epsH_ge_floor (n : ℕ) (hn : Nhi ≤ n) :
    1 / Real.log n ^ β ≤ epsH ε β Nhi n := by
  unfold epsH
  rw [ite_eq_left hn]
  exact le_max_right _ _

theorem epsH_eq_of_ge_floor (n : ℕ) (hn : Nhi ≤ n) (hge : 1 / Real.log n ^ β ≤ ε n) :
    epsH ε β Nhi n = ε n := by
  unfold epsH
  rw [ite_eq_left hn]
  exact max_eq_left hge

end Theorem10RegimeClamp

/-- Any positive exponent `β` admits a threshold past which `(log n) ^ β` clears `1`, hence the
polylog floor `1 / (log n) ^ β` is `< 1`.  Follows from
`theorem10hrChoiceRawLogPow_tendsto_atTop`. -/
theorem theorem10fa_exists_Nhi (β : ℝ) (hβ_pos : 0 < β) :
    ∃ Nhi : ℕ, ∀ n : ℕ, Nhi ≤ n → 1 < Real.log n ^ β :=
  Filter.eventually_atTop.mp
    ((theorem10hrChoiceRawLogPow_tendsto_atTop hβ_pos).eventually_gt_atTop 1)

theorem theorem10fa_castEps_vertexSize {n : ℕ} {φ : PCP.SizedThreeSAT n} {ε1 ε2 : ℝ}
    (heq : ε1 = ε2) (inst : Theorem10LabelCoverInstanceData φ ε1) :
    (@PCP.ProjectionLabelCoverMultigraph.vertexSize
        (heq ▸ inst : Theorem10LabelCoverInstanceData φ ε2).A (heq ▸ inst).B (heq ▸ inst).Edge
        (heq ▸ inst).SigmaA (heq ▸ inst).SigmaB (heq ▸ inst).fintypeA (heq ▸ inst).fintypeB
        (heq ▸ inst).graph : ℕ) =
      (@PCP.ProjectionLabelCoverMultigraph.vertexSize
        inst.A inst.B inst.Edge inst.SigmaA inst.SigmaB inst.fintypeA inst.fintypeB
        inst.graph : ℕ) := by
  cases heq; rfl

theorem theorem10fa_castEps_leftCard {n : ℕ} {φ : PCP.SizedThreeSAT n} {ε1 ε2 : ℝ}
    (heq : ε1 = ε2) (inst : Theorem10LabelCoverInstanceData φ ε1) :
    (@Fintype.card (heq ▸ inst : Theorem10LabelCoverInstanceData φ ε2).SigmaA
        (heq ▸ inst).fintypeSigmaA) =
      (@Fintype.card inst.SigmaA inst.fintypeSigmaA) := by
  cases heq; rfl

theorem theorem10fa_castEps_rightCard {n : ℕ} {φ : PCP.SizedThreeSAT n} {ε1 ε2 : ℝ}
    (heq : ε1 = ε2) (inst : Theorem10LabelCoverInstanceData φ ε1) :
    (@Fintype.card (heq ▸ inst : Theorem10LabelCoverInstanceData φ ε2).SigmaB
        (heq ▸ inst).fintypeSigmaB) =
      (@Fintype.card inst.SigmaB inst.fintypeSigmaB) := by
  cases heq; rfl

/-- The regime exponent at which `theorem10_labelCover_reduction` splits: `α/2` for the
Theorem 14 grid exponent `α = theorem14GridAlpha`.  Above `1/(log n)^this` the paper's own
construction applies; below it the proof uses the Theorem 5 low-regime family. -/
noncomputable def theorem10LowRegimeExponent : ℝ :=
  theorem14GridAlpha (Classical.choice lemma53_bipartiteExpanders) / 2

theorem theorem10LowRegimeExponent_pos : 0 < theorem10LowRegimeExponent := by
  have := theorem14GridAlpha_pos (Classical.choice lemma53_bipartiteExpanders)
  unfold theorem10LowRegimeExponent; linarith

/--
Theorem 10 of Moshkovitz and Raz, in the paper's Label-Cover form, given a low-error-regime
family.

Combines three constructions via a pointwise regime split at the threshold `1 / (log n) ^ β`,
`β := T14.α / 2`:

1. The exact finite fallback `Theorem10FinalFallback.instanceData`, valid for every `n`, used
   below the combined asymptotic threshold.
2. The high-error-regime construction from Theorem 14 and Theorem 7
   (`theorem10_highRegime_assemblyData_eventual`), valid once `ε` clears the floor.
3. The Theorem 5 low-error-regime family `FL`, a hypothesis. It is supplied in two ways:
   `theorem10_labelCover_reduction_offMiddleBand` supplies it from the proved bands (band P,
   errors `ε n ≤ n ^ (-c)`, of `PCP.MRTwoQuery.LowRegime.BandP`, plus the high regime);
   `theorem10_labelCover_reduction` supplies it from `theorem5_main`, whose residual band
   is the gap recorded as E1 in `PCP/MRTwoQuery/ERRATA.md`. -/
theorem theorem10_labelCover_reduction_of_lowRegimeFamily (ε : ℕ → ℝ)
    (hε_pos : ∀ n : ℕ, 0 < ε n) (hε_lt_one : ∀ n : ℕ, ε n < 1)
    (FL : Theorem5LowRegimeProjectionPCPFamily theorem10LowRegimeExponent ε) :
    Nonempty (Theorem10LabelCoverReduction ε) := by
  classical
  set T14 : Theorem14BipartiteLDRCConstruction := theorem14AssemblyData.toConstruction with hT14
  set β : ℝ := T14.α / 2 with hβ_def
  have hβ_eq : β = theorem10LowRegimeExponent := rfl
  have hβ_pos : 0 < β := by rw [hβ_def]; linarith [T14.α_pos]
  have hβ_small : β < T14.α := by rw [hβ_def]; linarith [T14.α_pos]
  obtain ⟨Nhi0, hNhi0⟩ := theorem10fa_exists_Nhi β hβ_pos
  set Nhi : ℕ := max Nhi0 2 with hNhi_def
  have hNhi : ∀ n : ℕ, Nhi ≤ n → 1 < Real.log n ^ β := fun n hn =>
    hNhi0 n (le_trans (le_max_left _ _) hn)
  have hNhi_ge2 : 2 ≤ Nhi := le_max_right _ _
  set epsH : ℕ → ℝ := Theorem10RegimeClamp.epsH ε β Nhi with hepsH_def
  have hepsH_pos : ∀ n, 0 < epsH n := Theorem10RegimeClamp.epsH_pos ε β Nhi hε_pos
  have hepsH_lt1 : ∀ n, epsH n < 1 :=
    Theorem10RegimeClamp.epsH_lt_one ε β Nhi hε_lt_one hNhi
  have hepsH_ge_floor : ∀ n, Nhi ≤ n → 1 / Real.log n ^ β ≤ epsH n :=
    Theorem10RegimeClamp.epsH_ge_floor ε β Nhi
  have hepsH_eq : ∀ n, Nhi ≤ n → 1 / Real.log n ^ β ≤ ε n → epsH n = ε n :=
    Theorem10RegimeClamp.epsH_eq_of_ge_floor ε β Nhi
  have hη_pos : ∀ n, 0 < theorem10hrChoiceEta T14 epsH n := fun n =>
    theorem10hrChoiceEta_pos T14 epsH n (hepsH_pos n)
  have hη_lt1 : ∀ n, theorem10hrChoiceEta T14 epsH n < 1 := fun n =>
    theorem10hrChoiceEta_lt_one T14 epsH n (hepsH_pos n) (hepsH_lt1 n)
  obtain ⟨T7⟩ := (theorem7_main (theorem10hrChoiceEta T14 epsH) hη_pos hη_lt1 :
    Nonempty (Theorem7LowErrorPCPFamily.{0} (theorem10hrChoiceEta T14 epsH)))
  obtain ⟨NH, overheadH, hoverheadH_nonneg, hoverheadH_sublog,
      leftC_H, leftP_H, hleftC_H_pos, hleftP_H_nonneg,
      rightC_H, hrightC_H_pos, hHigh⟩ :=
    theorem10_highRegime_assemblyData_eventual T14 epsH T7 hβ_pos hβ_small
      one_pos Nhi hepsH_ge_floor hepsH_pos hepsH_lt1
  obtain ⟨NL, overheadL, hoverheadL_nonneg, hoverheadL_sublog,
      sizeC_L, sizeP_L, hsizeC_L_pos, hsizeP_L_nonneg,
      leftC_L, leftP_L, hleftC_L_pos, hleftP_L_nonneg,
      rightC_L, hrightC_L_pos, hLow⟩ :=
    theorem5main_of_family β ε (hβ_eq ▸ FL)
  set N : ℕ := max (max NH NL) Nhi with hN_def
  have hN_ge_NH : NH ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN_ge_NL : NL ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN_ge_Nhi : Nhi ≤ N := le_max_right _ _
  have hN_ge2 : 2 ≤ N := le_trans hNhi_ge2 hN_ge_Nhi
  set overhead : ℕ → ℝ := fun n => overheadH n + overheadL n with hoverhead_def
  have hoverhead_nonneg : ∀ n, 0 ≤ overhead n := fun n => by
    have h1 := hoverheadH_nonneg n
    have h2 := hoverheadL_nonneg n
    simp only [hoverhead_def]
    linarith
  have hoverheadH_le : ∀ n, overheadH n ≤ overhead n := fun n => by
    have := hoverheadL_nonneg n; simp only [hoverhead_def]; linarith
  have hoverheadL_le : ∀ n, overheadL n ≤ overhead n := fun n => by
    have := hoverheadH_nonneg n; simp only [hoverhead_def]; linarith
  have hoverhead_sublog : ∀ c : ℝ, 0 < c → ∃ N' : ℕ, ∀ n : ℕ, N' ≤ n →
      overhead n ≤ c * PCP.logInputSize n :=
    theorem10fa_sublog_add hoverheadH_sublog hoverheadL_sublog
  set size_C : ℝ := max 1 sizeC_L with hsize_C_def
  set size_p : ℝ := sizeP_L with hsize_p_def
  have hsize_C_pos : 0 < size_C :=
    lt_of_lt_of_le one_pos (le_max_left _ _)
  have hsize_p_nonneg : 0 ≤ size_p := by
    rw [hsize_p_def]
    exact hsizeP_L_nonneg
  have hone_le_size_C : (1 : ℝ) ≤ size_C := le_max_left _ _
  have hsizeC_L_le : sizeC_L ≤ size_C := le_max_right _ _
  set leftAlphabet_C : ℝ := max (max leftC_H leftC_L) (Real.log 2) with hleftAlphabet_C_def
  set leftAlphabet_p : ℝ := max leftP_H leftP_L with hleftAlphabet_p_def
  set rightAlphabet_C : ℝ := max (max rightC_H rightC_L) 1 with hrightAlphabet_C_def
  have hleftAlphabet_C_pos : 0 < leftAlphabet_C :=
    lt_of_lt_of_le (Real.log_pos (by norm_num)) (le_max_right _ _)
  have hleftAlphabet_p_nonneg : 0 ≤ leftAlphabet_p :=
    le_trans hleftP_H_nonneg (le_max_left _ _)
  have hrightAlphabet_C_pos : 0 < rightAlphabet_C :=
    lt_of_lt_of_le one_pos (le_max_right _ _)
  have hleftC_H_le : leftC_H ≤ leftAlphabet_C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hleftC_L_le : leftC_L ≤ leftAlphabet_C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hleftP_H_le : leftP_H ≤ leftAlphabet_p := le_max_left _ _
  have hleftP_L_le : leftP_L ≤ leftAlphabet_p := le_max_right _ _
  have hrightC_H_le : rightC_H ≤ rightAlphabet_C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hrightC_L_le : rightC_L ≤ rightAlphabet_C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hone_le_rightAlphabet_C : (1 : ℝ) ≤ rightAlphabet_C := le_max_right _ _
  have hlog2_le_leftAlphabet_C : Real.log 2 ≤ leftAlphabet_C := le_max_right _ _
  have combined : ∀ (n : ℕ) (φ : PCP.SizedThreeSAT n),
      ∃ inst : Theorem10LabelCoverInstanceData.{0} φ (ε n),
        (2 ≤ n → ((@PCP.ProjectionLabelCoverMultigraph.vertexSize
            inst.A inst.B inst.Edge inst.SigmaA inst.SigmaB inst.fintypeA inst.fintypeB
            inst.graph : ℕ) : ℝ) ≤
          size_C * (n : ℝ) * Real.rpow 2 (overhead n) *
            Real.rpow (PCP.inverseErrorScale (ε n)) size_p) ∧
        (2 ≤ n → PCP.logNatSize (@Fintype.card inst.SigmaA inst.fintypeSigmaA) ≤
            leftAlphabet_C * Real.rpow (PCP.inverseErrorScale (ε n)) leftAlphabet_p) ∧
        (2 ≤ n → PCP.logNatSize (@Fintype.card inst.SigmaB inst.fintypeSigmaB) ≤
            rightAlphabet_C * errorLogScale (ε n)) := by
    intro n φ
    by_cases hnN : N ≤ n
    · by_cases hfloor : 1 / Real.log n ^ β ≤ ε n
      · -- High regime: cast the `epsH n`-indexed instance back to `ε n` via `epsH n = ε n`.
        have hn2 : 2 ≤ n := le_trans hN_ge2 hnN
        have hnNH : NH ≤ n := le_trans hN_ge_NH hnN
        have hnNhi : Nhi ≤ n := le_trans hN_ge_Nhi hnN
        have heq : epsH n = ε n := hepsH_eq n hnNhi hfloor
        obtain ⟨inst0, hsize0, hleft0, hright0⟩ := hHigh n hnNH φ hn2
        have hleft0' : PCP.logNatSize (@Fintype.card inst0.SigmaA inst0.fintypeSigmaA) ≤
            leftC_H * Real.rpow (PCP.inverseErrorScale (ε n)) leftP_H := by
          rw [← heq]; exact hleft0
        have hright0' : PCP.logNatSize (@Fintype.card inst0.SigmaB inst0.fintypeSigmaB) ≤
            rightC_H * errorLogScale (ε n) := by
          rw [← heq]; exact hright0
        refine ⟨heq ▸ inst0, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
        · rw [theorem10fa_castEps_vertexSize heq inst0]
          exact theorem10fa_widen_size_zero_to_poly (by positivity) (hoverheadH_le n)
            hone_le_size_C hsize_p_nonneg
            (theorem10fa_inverseErrorScale_ge_one (hε_pos n) (hε_lt_one n)) hsize0
        · rw [theorem10fa_castEps_leftCard heq inst0]
          exact theorem10fa_widen_leftAlphabet
            (theorem10fa_inverseErrorScale_ge_one (hε_pos n) (hε_lt_one n))
            hleftC_H_le hleftP_H_le hleftAlphabet_C_pos.le hleft0'
        · rw [theorem10fa_castEps_rightCard heq inst0]
          exact theorem10fa_widen_rightAlphabet
            (theorem10fa_errorLogScale_nonneg (hε_pos n)) hrightC_H_le hright0'
      · -- Low regime: the family is applied directly to `ε` (no clamp needed).
        have hn2 : 2 ≤ n := le_trans hN_ge2 hnN
        have hnNL : NL ≤ n := le_trans hN_ge_NL hnN
        have hfloor' : ε n ≤ 1 / Real.log n ^ β := le_of_lt (not_le.mp hfloor)
        obtain ⟨inst0, hsize0, hleft0, hright0⟩ := hLow n hnNL hn2 hfloor' φ
        refine ⟨inst0, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
        · exact theorem10fa_widen_size_poly (by positivity) (hoverheadL_le n) hsizeC_L_le
            hsizeC_L_pos.le
            (theorem10fa_inverseErrorScale_ge_one (hε_pos n) (hε_lt_one n)) (by
              rw [hsize_p_def]
              exact hsize0)
        · exact theorem10fa_widen_leftAlphabet
            (theorem10fa_inverseErrorScale_ge_one (hε_pos n) (hε_lt_one n))
            hleftC_L_le hleftP_L_le hleftAlphabet_C_pos.le hleft0
        · exact theorem10fa_widen_rightAlphabet
            (theorem10fa_errorLogScale_nonneg (hε_pos n)) hrightC_L_le hright0
    · -- Fallback: `n < N`, use the exact finite instance.
      refine ⟨Theorem10FinalFallback.instanceData φ (hε_pos n), fun hn2 => ?_, fun hn2 => ?_,
        fun hn2 => ?_⟩
      · rw [Theorem10FinalFallback.instanceData_vertexSize φ (hε_pos n)]
        have hnR2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have h2ov : (1 : ℝ) ≤ Real.rpow 2 (overhead n) :=
          Real.one_le_rpow (by norm_num) (hoverhead_nonneg n)
        have hbase : (2 : ℝ) ≤ (n : ℝ) * Real.rpow 2 (overhead n) := by
          calc (2 : ℝ) ≤ (n : ℝ) := hnR2
            _ = (n : ℝ) * 1 := (mul_one _).symm
            _ ≤ (n : ℝ) * Real.rpow 2 (overhead n) :=
                mul_le_mul_of_nonneg_left h2ov (by linarith)
        exact theorem10fa_widen_size_zero_to_poly (by positivity) (le_refl (overhead n))
          hone_le_size_C hsize_p_nonneg
          (theorem10fa_inverseErrorScale_ge_one (hε_pos n) (hε_lt_one n)) hbase
      · rw [(Theorem10FinalFallback.instanceData_alphabetCard φ (hε_pos n)).1,
          Theorem10FinalFallback.logNatSize_one]
        have hp : (1 : ℝ) ≤ Real.rpow (PCP.inverseErrorScale (ε n)) leftAlphabet_p :=
          Real.one_le_rpow (theorem10fa_inverseErrorScale_ge_one (hε_pos n) (hε_lt_one n))
            hleftAlphabet_p_nonneg
        calc Real.log 2 ≤ leftAlphabet_C := hlog2_le_leftAlphabet_C
          _ = leftAlphabet_C * 1 := (mul_one _).symm
          _ ≤ leftAlphabet_C * Real.rpow (PCP.inverseErrorScale (ε n)) leftAlphabet_p :=
              mul_le_mul_of_nonneg_left hp hleftAlphabet_C_pos.le
      · rw [(Theorem10FinalFallback.instanceData_alphabetCard φ (hε_pos n)).2,
          Theorem10FinalFallback.logNatSize_one]
        have hgt := theorem10fa_errorLogScale_gt_log2 (hε_pos n)
        calc Real.log 2 ≤ errorLogScale (ε n) := hgt.le
          _ = 1 * errorLogScale (ε n) := (one_mul _).symm
          _ ≤ rightAlphabet_C * errorLogScale (ε n) :=
              mul_le_mul_of_nonneg_right hone_le_rightAlphabet_C
                (theorem10fa_errorLogScale_nonneg (hε_pos n))
  exact ⟨Theorem10AssemblyData.toReduction {
    output := fun n φ => (combined n φ).choose
    overhead := overhead
    overhead_nonneg := hoverhead_nonneg
    overhead_sublog := hoverhead_sublog
    size_C := size_C
    size_p := size_p
    size_C_pos := hsize_C_pos
    size_p_nonneg := hsize_p_nonneg
    size_bound := fun n φ hn2 => (combined n φ).choose_spec.1 hn2
    leftAlphabet_C := leftAlphabet_C
    leftAlphabet_p := leftAlphabet_p
    leftAlphabet_C_pos := hleftAlphabet_C_pos
    leftAlphabet_p_nonneg := hleftAlphabet_p_nonneg
    leftAlphabet_bound := fun n φ hn2 => (combined n φ).choose_spec.2.1 hn2
    rightAlphabet_C := rightAlphabet_C
    rightAlphabet_C_pos := hrightAlphabet_C_pos
    rightAlphabet_bound := fun n φ hn2 => (combined n φ).choose_spec.2.2 hn2
  }⟩

/--
Theorem 10 of Moshkovitz and Raz, for error schedules that avoid the residual band.

At every input length the schedule must be either above the polylog floor
`1 / (log n) ^ theorem10LowRegimeExponent` (where the paper's §6-18 construction applies, via
Theorem 14 and Theorem 15) or below the polynomial floor `n ^ (-c)` (where band P applies). On
that domain this proves the paper's Theorem 10.

The excluded band `n^(-c) < ε n ≤ 1/(log n)^β` is not covered by the paper's proof either; see
`PCP/MRTwoQuery/ERRATA.md`.
-/
theorem theorem10_labelCover_reduction_offMiddleBand {c : ℝ} (hc : 0 < c) (ε : ℕ → ℝ)
    (hε_pos : ∀ n : ℕ, 0 < ε n) (hε_lt_one : ∀ n : ℕ, ε n < 1)
    (hOff : ∀ n : ℕ, 1 / Real.log n ^ theorem10LowRegimeExponent < ε n ∨
      Real.rpow (n : ℝ) c ≤ PCP.inverseErrorScale (ε n)) :
    Nonempty (Theorem10LabelCoverReduction ε) :=
  theorem10_labelCover_reduction_of_lowRegimeFamily ε hε_pos hε_lt_one
    (theorem5_main_offMiddleBand hc theorem10LowRegimeExponent ε hε_pos hε_lt_one hOff).some

end

end
end PCP.MRTwoQuery
