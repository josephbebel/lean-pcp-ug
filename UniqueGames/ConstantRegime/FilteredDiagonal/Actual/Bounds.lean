import UniqueGames.ConstantRegime.FilteredDiagonal.General.Edge

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Actual.Bounds

Scalar acceptance bounds for actual Fourier expansions.

The remaining general-q,d gap in the filtered-diagonal route is no longer the coefficient calculus.
It is the construction of the actual mass decomposition from folded proofs. This file isolates the
exact scalar inequality that such a decomposition must feed:

* singleton codebook mass gets the honest coefficient;
* other folded codebook mass gets the bad coefficient;
* off-codebook mass only gets the uniform coefficient `1 / q`;
* the whole nonconstant mass budget is at most `1 - 1 / Q`.

Under those hypotheses, the standard baseline-plus-gap bound follows immediately.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem filteredDiagUniformCoeff_le_badCoeff
    {q d : ℕ} [NeZero q]
    (hq : 2 ≤ q) :
    (1 : ℝ) / q ≤ filteredDiagBadCoeff q d := by
  unfold filteredDiagBadCoeff filteredDiagAcceptCoeff filteredDiagRawCoeff
  have hq0 : (0 : ℝ) < q := by
    exact_mod_cast lt_of_lt_of_le (by norm_num) hq
  have hraw_nonneg : 0 ≤ filteredDiagC q d ^ filteredDiagFoldedMinSupport q := by
    exact pow_nonneg (filteredDiagC_nonneg hq) _
  unfold filteredDiagC at hraw_nonneg
  have hmul_nonneg : 0 ≤ ((q : ℝ) - 1) * filteredDiagC q d ^ filteredDiagFoldedMinSupport q := by
    have hfac : 0 ≤ (q : ℝ) - 1 := by
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
      linarith
    exact mul_nonneg hfac (pow_nonneg (filteredDiagC_nonneg hq) _)
  have hnum : 1 ≤ 1 + ((q : ℝ) - 1) * filteredDiagC q d ^ filteredDiagFoldedMinSupport q := by
    linarith
  exact div_le_div_of_nonneg_right hnum (le_of_lt hq0)

theorem filteredDiagAcceptance_le_baseline_add_gap_of_line_other_offCodebook
    {q d Q : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (lineMass otherMass offCodebookMass : ℝ)
    (hoff_nonneg : 0 ≤ offCodebookMass)
    (hrest :
      otherMass + offCodebookMass ≤ 1 - (1 : ℝ) / Q - lineMass) :
    (1 : ℝ) / Q
        + filteredDiagHonestCoeff q d * lineMass
        + filteredDiagBadCoeff q d * otherMass
        + (1 : ℝ) / q * offCodebookMass
      ≤
    filteredDiagBaseline q d Q
      + (filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d) * lineMass := by
  have huniform :
      (1 : ℝ) / q * offCodebookMass
        ≤
      filteredDiagBadCoeff q d * offCodebookMass := by
    exact mul_le_mul_of_nonneg_right
      (filteredDiagUniformCoeff_le_badCoeff (q := q) (d := d) hq) hoff_nonneg
  have hcombined :
      filteredDiagBadCoeff q d * otherMass + (1 : ℝ) / q * offCodebookMass
        ≤
      filteredDiagBadCoeff q d * (otherMass + offCodebookMass) := by
    nlinarith
  have hbad_nonneg : 0 ≤ filteredDiagBadCoeff q d := by
    calc
      0 ≤ (1 : ℝ) / q := by
        have hq0 : (0 : ℝ) < q := by
          exact_mod_cast lt_of_lt_of_le (by norm_num) hq
        positivity
      _ ≤ filteredDiagBadCoeff q d := filteredDiagUniformCoeff_le_badCoeff (q := q) (d := d) hq
  have hrest' :
      filteredDiagBadCoeff q d * (otherMass + offCodebookMass)
        ≤
      filteredDiagBadCoeff q d * (1 - (1 : ℝ) / Q - lineMass) := by
    exact mul_le_mul_of_nonneg_left hrest hbad_nonneg
  have haux :
      (1 : ℝ) / Q
          + filteredDiagHonestCoeff q d * lineMass
          + filteredDiagBadCoeff q d * otherMass
          + (1 : ℝ) / q * offCodebookMass
        ≤
      (1 : ℝ) / Q
        + filteredDiagHonestCoeff q d * lineMass
        + filteredDiagBadCoeff q d * (1 - (1 : ℝ) / Q - lineMass) := by
    linarith
  have := filteredDiagEdgeAcceptance_le_of_singleton_other
    (q := q) (d := d) (Q := Q)
    lineMass
    (1 - (1 : ℝ) / Q - lineMass)
    hbad_nonneg
    (by linarith)
  linarith

end

end UniqueGames.ConstantRegime
