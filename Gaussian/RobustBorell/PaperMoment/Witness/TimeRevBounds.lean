import Gaussian.RobustBorell.PaperMoment.Witness.PowerBounds
import Gaussian.RobustBorell.PaperMoment.Witness.PowerBoundsEta

/-!
# Symmetric-difference power bounds on the correlation window

For `θ` in the window `[sin(ε/2), sin ε]`, the same-time and small-`s` witnesses of Section 6
of Mossel–Neeman, *Robust optimality of Gaussian noise stability*, are bounded by
`C * X^(1/2 - 2ε)` (the lemmas of `Gaussian.RobustBorell.PaperMoment.Witness.PowerBounds` and
`Gaussian.RobustBorell.PaperMoment.Witness.PowerBoundsEta`). This file feeds these bounds into
`BorellTexUniform.timeRev_RHS_le_thetaWindow_borellScale` to bound the resulting
symmetric-difference expression `8 max(w, (e^{2t₀} - 1)^{1/4} √w)` by `C * X^(1/4 - ε)`, both in the
set case `η = 0` and for `0 ≤ η ≤ X`.

The constant built in each proof is an explicit function of `ε` alone; the statements only assert
that some `C ≥ 0` exists, quantified after `θ`, `t₀` and `X`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

lemma exp_two_neglog_sin_div_two_sub_one_nonneg
    {ε : ℝ} (hε : 0 < ε) (hε_lt_piDiv2 : ε < Real.pi / 2) :
    0 ≤ Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) - 1 := by
  have hε2 : 0 < ε / 2 := by linarith
  have hε2_lt_pi : ε / 2 < Real.pi := by
    have : ε / 2 < Real.pi / 2 := by nlinarith [hε_lt_piDiv2]
    exact lt_of_lt_of_le this (by nlinarith [Real.pi_pos])
  have hsin_pos : 0 < Real.sin (ε / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hε2 hε2_lt_pi
  have hsin_le_one : Real.sin (ε / 2) ≤ 1 := by
    simpa using (Real.sin_le_one (ε / 2))
  have hlog_le_zero : Real.log (Real.sin (ε / 2)) ≤ 0 :=
    Real.log_nonpos (le_of_lt hsin_pos) hsin_le_one
  have hneglog_nonneg : 0 ≤ -Real.log (Real.sin (ε / 2)) := by linarith
  have hexp_ge_one : 1 ≤ Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) := by
    -- `exp` is monotone and `2 * (-log(sin(ε/2))) ≥ 0`.
    exact (Real.one_le_exp_iff).2 (by nlinarith [hneglog_nonneg])
  exact sub_nonneg.2 hexp_ge_one

/-- Set case `η = 0`: for `0 < ε < 1/4`, `θ ∈ [sin(ε/2), sin ε]`, `t₀ > -log θ` and
`0 ≤ X ≤ 1`, there is `C ≥ 0` with `8 max(w, (e^{2(-log θ)} - 1)^{1/4} √w) ≤ C * X^(1/4 - ε)`,
where `w` is the same-time witness `section6_paperSameTimeWitnessKminMixed_paper`. The `C` of the
proof depends only on `ε`. -/
lemma section6_paperSameTimeBoundKminMixed_paper_le_rpow_borellScale_of_mem_thetaWindow
    {ε θ t₀ X : ℝ}
    (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) (hε_lt_piDiv2 : ε < Real.pi / 2)
    (hθ : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε))
    (ht₀_left : section6_paperBaseTime θ < t₀)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      8 *
          max (section6_paperSameTimeWitnessKminMixed_paper (η := 0) θ t₀ ε X)
            ((Real.exp (2 * section6_paperBaseTime θ) - 1) ^ ((1 : ℝ) / 4) *
              Real.sqrt (section6_paperSameTimeWitnessKminMixed_paper (η := 0) θ t₀ ε X)) ≤
        C * X ^ (1 / 4 - ε) := by
  set Cclose : ℝ := BorellTexUniform.WitnessPower.sameTimeCcloseWindowConst ε
  have hCclose0 : 0 ≤ Cclose := by
    simpa [Cclose] using BorellTexUniform.WitnessPower.sameTimeCcloseWindowConst_nonneg (ε := ε)
  have hclose_le :
      section6_paperSameTimeWitnessKminMixed_paper (η := 0) θ t₀ ε X ≤
        Cclose * X ^ (1 / 2 - 2 * ε) := by
    simpa [Cclose] using
      (BorellTexUniform.WitnessPower.section6_paperSameTimeWitnessKminMixed_paper_le_rpow_smallScale_of_mem_thetaWindow
        (ε := ε) (θ := θ) (t₀ := t₀) (X := X)
        hε hε_lt hε_lt_piDiv2 hθ ht₀_left hX0 hX1)
  have hmain :=
    BorellTexUniform.timeRev_RHS_le_thetaWindow_borellScale
      (ε := ε) (θ := θ)
      (εcloseTR := section6_paperSameTimeWitnessKminMixed_paper (η := 0) θ t₀ ε X)
      (Cclose := Cclose) (X := X)
      hε hε_lt hε_lt_piDiv2 hθ hX0 hX1 hCclose0 hclose_le
  refine ⟨8 *
      (Cclose +
        (Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) - 1) ^ ((1 : ℝ) / 4) *
          Real.sqrt Cclose), ?_, ?_⟩
  · refine mul_nonneg (by norm_num) ?_
    refine add_nonneg hCclose0 ?_
    have hbase_nonneg :
        0 ≤ Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) - 1 :=
      exp_two_neglog_sin_div_two_sub_one_nonneg (ε := ε) hε hε_lt_piDiv2
    exact mul_nonneg (Real.rpow_nonneg hbase_nonneg _) (Real.sqrt_nonneg _)
  · -- `section6_paperBaseTime θ = -log θ`.
    simpa [section6_paperBaseTime] using hmain

/-- The small-`s` analogue of
`section6_paperSameTimeBoundKminMixed_paper_le_rpow_borellScale_of_mem_thetaWindow`, for the
witness `section6_paperSmallSWitnessKminMixed_paper` with `η = 0`. -/
lemma section6_paperSmallSBoundKminMixed_paper_le_rpow_borellScale_of_mem_thetaWindow
    {ε θ t₀ X : ℝ}
    (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) (hε_lt_piDiv2 : ε < Real.pi / 2)
    (hθ : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε))
    (ht₀_left : section6_paperBaseTime θ < t₀)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      8 *
          max (section6_paperSmallSWitnessKminMixed_paper (η := 0) θ t₀ ε X)
            ((Real.exp (2 * section6_paperBaseTime θ) - 1) ^ ((1 : ℝ) / 4) *
              Real.sqrt (section6_paperSmallSWitnessKminMixed_paper (η := 0) θ t₀ ε X)) ≤
        C * X ^ (1 / 4 - ε) := by
  set Csmall : ℝ := BorellTexUniform.WitnessPower.smallSWitnessCcloseWindowConst ε
  have hCsmall0 : 0 ≤ Csmall := by
    simpa [Csmall] using BorellTexUniform.WitnessPower.smallSWitnessCcloseWindowConst_nonneg (ε := ε)
  have hsmall_le :
      section6_paperSmallSWitnessKminMixed_paper (η := 0) θ t₀ ε X ≤
        Csmall * X ^ (1 / 2 - 2 * ε) := by
    simpa [Csmall] using
      (BorellTexUniform.WitnessPower.section6_paperSmallSWitnessKminMixed_paper_le_rpow_smallScale_of_mem_thetaWindow
        (ε := ε) (θ := θ) (t₀ := t₀) (X := X)
        hε hε_lt hε_lt_piDiv2 hθ ht₀_left hX0 hX1)
  have hmain :=
    BorellTexUniform.timeRev_RHS_le_thetaWindow_borellScale
      (ε := ε) (θ := θ)
      (εcloseTR := section6_paperSmallSWitnessKminMixed_paper (η := 0) θ t₀ ε X)
      (Cclose := Csmall) (X := X)
      hε hε_lt hε_lt_piDiv2 hθ hX0 hX1 hCsmall0 hsmall_le
  refine ⟨8 *
      (Csmall +
        (Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) - 1) ^ ((1 : ℝ) / 4) *
          Real.sqrt Csmall), ?_, ?_⟩
  · refine mul_nonneg (by norm_num) ?_
    refine add_nonneg hCsmall0 ?_
    have hbase_nonneg :
        0 ≤ Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) - 1 :=
      exp_two_neglog_sin_div_two_sub_one_nonneg (ε := ε) hε hε_lt_piDiv2
    exact mul_nonneg (Real.rpow_nonneg hbase_nonneg _) (Real.sqrt_nonneg _)
  · simpa [section6_paperBaseTime] using hmain

/-- The same-time bound for `0 ≤ η ≤ X ≤ 1/2` and `η ≤ 1/4`: there is `C ≥ 0` with
`8 max(w, (e^{2(-log θ)} - 1)^{1/4} √w) ≤ C * X^(1/4 - ε)` for the same-time witness `w`. -/
lemma section6_paperSameTimeBoundKminMixed_paper_le_rpow_borellScale_of_mem_thetaWindow_eta
    {ε θ t₀ X η : ℝ}
    (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) (hε_lt_piDiv2 : ε < Real.pi / 2)
    (hθ : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε))
    (ht₀_left : section6_paperBaseTime θ < t₀)
    (hX0 : 0 ≤ X) (hX_half : X ≤ (1 / 2 : ℝ))
    (hη0 : 0 ≤ η) (hη_le_X : η ≤ X) (hη_le_quarter : η ≤ (1 / 4 : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      8 *
          max (section6_paperSameTimeWitnessKminMixed_paper η θ t₀ ε X)
            ((Real.exp (2 * section6_paperBaseTime θ) - 1) ^ ((1 : ℝ) / 4) *
              Real.sqrt (section6_paperSameTimeWitnessKminMixed_paper η θ t₀ ε X)) ≤
        C * X ^ (1 / 4 - ε) := by
  have hX1 : X ≤ 1 := by nlinarith [hX_half]
  set Cclose : ℝ := BorellTexUniform.WitnessPower.sameTimeCcloseWindowConst_eta ε
  have hCclose0 : 0 ≤ Cclose := by
    simpa [Cclose] using BorellTexUniform.WitnessPower.sameTimeCcloseWindowConst_eta_nonneg (ε := ε)
  have hclose_le :
      section6_paperSameTimeWitnessKminMixed_paper η θ t₀ ε X ≤
        Cclose * X ^ (1 / 2 - 2 * ε) := by
    simpa [Cclose] using
      (BorellTexUniform.WitnessPower.section6_paperSameTimeWitnessKminMixed_paper_le_rpow_smallScale_of_mem_thetaWindow_eta
        (ε := ε) (θ := θ) (t₀ := t₀) (X := X) (η := η)
        hε hε_lt hε_lt_piDiv2 hθ ht₀_left hX0 hX_half hη0 hη_le_X hη_le_quarter)
  have hmain :=
    BorellTexUniform.timeRev_RHS_le_thetaWindow_borellScale
      (ε := ε) (θ := θ)
      (εcloseTR := section6_paperSameTimeWitnessKminMixed_paper η θ t₀ ε X)
      (Cclose := Cclose) (X := X)
      hε hε_lt hε_lt_piDiv2 hθ hX0 hX1 hCclose0 hclose_le
  refine ⟨8 *
      (Cclose +
        (Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) - 1) ^ ((1 : ℝ) / 4) *
          Real.sqrt Cclose), ?_, ?_⟩
  · refine mul_nonneg (by norm_num) ?_
    refine add_nonneg hCclose0 ?_
    have hbase_nonneg :
        0 ≤ Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) - 1 :=
      exp_two_neglog_sin_div_two_sub_one_nonneg (ε := ε) hε hε_lt_piDiv2
    exact mul_nonneg (Real.rpow_nonneg hbase_nonneg _) (Real.sqrt_nonneg _)
  · simpa [section6_paperBaseTime] using hmain

/-- The small-`s` bound for `0 ≤ η ≤ X ≤ 1/2` and `η ≤ 1/4`: there is `C ≥ 0` with
`8 max(w, (e^{2(-log θ)} - 1)^{1/4} √w) ≤ C * X^(1/4 - ε)` for the small-`s` witness `w`. -/
lemma section6_paperSmallSBoundKminMixed_paper_le_rpow_borellScale_of_mem_thetaWindow_eta
    {ε θ t₀ X η : ℝ}
    (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) (hε_lt_piDiv2 : ε < Real.pi / 2)
    (hθ : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε))
    (ht₀_left : section6_paperBaseTime θ < t₀)
    (hX0 : 0 ≤ X) (hX_half : X ≤ (1 / 2 : ℝ))
    (hη0 : 0 ≤ η) (hη_le_X : η ≤ X) (hη_le_quarter : η ≤ (1 / 4 : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      8 *
          max (section6_paperSmallSWitnessKminMixed_paper η θ t₀ ε X)
            ((Real.exp (2 * section6_paperBaseTime θ) - 1) ^ ((1 : ℝ) / 4) *
              Real.sqrt (section6_paperSmallSWitnessKminMixed_paper η θ t₀ ε X)) ≤
        C * X ^ (1 / 4 - ε) := by
  have hX1 : X ≤ 1 := by nlinarith [hX_half]
  set Csmall : ℝ := BorellTexUniform.WitnessPower.smallSWitnessCcloseWindowConst_eta ε
  have hCsmall0 : 0 ≤ Csmall := by
    simpa [Csmall] using
      BorellTexUniform.WitnessPower.smallSWitnessCcloseWindowConst_eta_nonneg (ε := ε)
  have hsmall_le :
      section6_paperSmallSWitnessKminMixed_paper η θ t₀ ε X ≤
        Csmall * X ^ (1 / 2 - 2 * ε) := by
    simpa [Csmall] using
      (BorellTexUniform.WitnessPower.section6_paperSmallSWitnessKminMixed_paper_le_rpow_smallScale_of_mem_thetaWindow_eta
        (ε := ε) (θ := θ) (t₀ := t₀) (X := X) (η := η)
        hε hε_lt hε_lt_piDiv2 hθ ht₀_left hX0 hX_half hη0 hη_le_X hη_le_quarter)
  have hmain :=
    BorellTexUniform.timeRev_RHS_le_thetaWindow_borellScale
      (ε := ε) (θ := θ)
      (εcloseTR := section6_paperSmallSWitnessKminMixed_paper η θ t₀ ε X)
      (Cclose := Csmall) (X := X)
      hε hε_lt hε_lt_piDiv2 hθ hX0 hX1 hCsmall0 hsmall_le
  refine ⟨8 *
      (Csmall +
        (Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) - 1) ^ ((1 : ℝ) / 4) *
          Real.sqrt Csmall), ?_, ?_⟩
  · refine mul_nonneg (by norm_num) ?_
    refine add_nonneg hCsmall0 ?_
    have hbase_nonneg :
        0 ≤ Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) - 1 :=
      exp_two_neglog_sin_div_two_sub_one_nonneg (ε := ε) hε hε_lt_piDiv2
    exact mul_nonneg (Real.rpow_nonneg hbase_nonneg _) (Real.sqrt_nonneg _)
  · simpa [section6_paperBaseTime] using hmain

end

end Gaussian.RobustBorell
