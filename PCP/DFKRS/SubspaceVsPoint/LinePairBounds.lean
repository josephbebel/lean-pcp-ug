import PCP.DFKRS.SubspaceVsPoint.PlanePairThreshold

/-!
# Line-conditioned plane-pair error bounds
-/

namespace PCP.DFKRS.SubspaceVsPoint.Claims

open scoped BigOperators

noncomputable section

universe u

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]

/--
**Claim 4.7 from the pair-error form of Lemma 4.6, with the finite losses explicit.**

For the paper's line-conditioned sampler in ambient dimension `n + 1 ≥ 3`, above the Lemma 4.6
threshold, the event that two planes through the selected line agree at the selected point but
are not jointly explained by a common `rho`-permissible encoding has probability at most
`C * rho + 1/|F| + 1/|F| + r/|F|`: the impermissible-pair mass, two sampler-diagonal losses, and
the Schwartz–Zippel loss on the selected line.
-/
theorem claim_4_7_lineConditioned_fromLemma46_residual (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ C c : ℝ, 0 < C ∧ 2 ≤ c ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (Tpoint : (Fin (n + 1) → F) → F)
        (Tplane : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        rsLemma46Threshold (F := F) (n + 1) r C c rho →
        0 ≤ rho →
        Probability.eventProb
            (RazSafra.RS97PlaneSet.lineConditionedUnsupportedDoubleAccepts
              (F := F) (r := r) Tpoint Tplane rho) ≤
          C * rho +
            1 / (Fintype.card F : ℝ) +
            1 / (Fintype.card F : ℝ) +
            (r : ℝ) / (Fintype.card F : ℝ) := by
  classical
  rcases razSafra_lemma46_pairError (hHigh := hHigh) (F := F) with ⟨C, c, hC, hc, h46⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro n hn Tpoint Tplane r rho hTdeg hthr hrho
  have himpermissible :
      RazSafra.rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane rho ≤
        C * rho :=
    h46 (n + 1) r Tplane rho hTdeg hthr hrho
  have hline :=
    RazSafra.RS97PlaneSet.eventProb_lineConditionedUnsupportedDoubleAccept_le_impermissible_add_two_inv_card_add_r_div_card_dimGe3
      (F := F) (n := n) hn (r := r) Tpoint Tplane rho hTdeg
  linarith

/--
Claim 4.7 from Lemma 4.6 in `O(rho)` form: under the additional hypotheses `1/|F| ≤ rho` and
`r/|F| ≤ rho`, the bound `C * rho + 1/|F| + 1/|F| + r/|F|` of
`claim_4_7_lineConditioned_fromLemma46_residual` becomes `(C + 3) * rho`.
-/
theorem claim_4_7_lineConditioned_fromLemma46_budgeted (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ C c : ℝ, 0 < C ∧ 2 ≤ c ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (Tpoint : (Fin (n + 1) → F) → F)
        (Tplane : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        rsLemma46Threshold (F := F) (n + 1) r C c rho →
        0 ≤ rho →
        1 / (Fintype.card F : ℝ) ≤ rho →
        (r : ℝ) / (Fintype.card F : ℝ) ≤ rho →
        Probability.eventProb
            (RazSafra.RS97PlaneSet.lineConditionedUnsupportedDoubleAccepts
              (F := F) (r := r) Tpoint Tplane rho) ≤
          (C + 3) * rho := by
  classical
  rcases claim_4_7_lineConditioned_fromLemma46_residual (hHigh := hHigh) (F := F) with
    ⟨C, c, hC, hc, hres⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro n hn Tpoint Tplane r rho hTdeg hthr hrho hinv hr
  have hresidual :=
    hres n hn Tpoint Tplane r rho hTdeg hthr hrho
  calc
    Probability.eventProb
        (RazSafra.RS97PlaneSet.lineConditionedUnsupportedDoubleAccepts
          (F := F) (r := r) Tpoint Tplane rho) ≤
        C * rho +
          1 / (Fintype.card F : ℝ) +
          1 / (Fintype.card F : ℝ) +
          (r : ℝ) / (Fintype.card F : ℝ) := hresidual
    _ ≤ C * rho + rho + rho + rho := by
      linarith
    _ = (C + 3) * rho := by
      ring

/--
The Claim 4.7 residual bound also controls the stricter double-bad event that
feeds the paper's Claim 4.8 square-root step.
-/
theorem claim_4_7_lineConditionedDoubleBad_fromLemma46_residual (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ C c : ℝ, 0 < C ∧ 2 ≤ c ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (Tpoint : (Fin (n + 1) → F) → F)
        (Tplane : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        rsLemma46Threshold (F := F) (n + 1) r C c rho →
        0 ≤ rho →
        Probability.eventProb
            (RazSafra.RS97PlaneSet.lineConditionedDoubleBadAccepts
              (F := F) (r := r) Tpoint Tplane rho) ≤
          C * rho +
            1 / (Fintype.card F : ℝ) +
            1 / (Fintype.card F : ℝ) +
            (r : ℝ) / (Fintype.card F : ℝ) := by
  classical
  rcases razSafra_lemma46_pairError (hHigh := hHigh) (F := F) with ⟨C, c, hC, hc, h46⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro n hn Tpoint Tplane r rho hTdeg hthr hrho
  have himpermissible :
      RazSafra.rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane rho ≤
        C * rho :=
    h46 (n + 1) r Tplane rho hTdeg hthr hrho
  have hline :=
    RazSafra.RS97PlaneSet.eventProb_lineConditionedDoubleBadAccept_le_impermissible_add_two_inv_card_add_r_div_card_dimGe3
      (F := F) (n := n) hn (r := r) Tpoint Tplane rho hTdeg
  linarith

/--
**Claim 4.7 from Lemma 4.6 as printed, residual form.**

This is the event of Ppcp49 Claim 4.7: the two line-conditioned
plane LDFs agree at the sampled point, but the two plane entries are not both
`rho`-planewise permissible.  The only extra losses beyond Lemma 4.6
are the two sampler diagonals and the selected-line Schwartz–Zippel term.
-/
theorem claim_4_7_lineConditionedPointAgree_fromLiteralLemma46_residual (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ C c : ℝ, 0 < C ∧ 2 ≤ c ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (Tplane : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        rsLemma46Threshold (F := F) (n + 1) r C c rho →
        0 ≤ rho →
        Probability.eventProb
            (RazSafra.RS97PlaneSet.lineConditionedPointAgreeNotBothPlanewise
              (F := F) (r := r) Tplane rho) ≤
          C * rho +
            1 / (Fintype.card F : ℝ) +
            1 / (Fintype.card F : ℝ) +
            (r : ℝ) / (Fintype.card F : ℝ) := by
  classical
  rcases razSafra_lemma46_notBothPlanewise (hHigh := hHigh) with
    ⟨C, hC, h46⟩
  have h46 := @h46 F _ _ _
  refine ⟨C, 4, hC, by norm_num, ?_⟩
  intro n hn Tplane r rho hTdeg hthr hrho
  have hnotBoth :
      RazSafra.rs97PlaneSetNotBothPlanewiseAcceptProb (r := r) Tplane rho ≤
        C * rho := by
    simpa [rs97PlaneSetNotBothPlanewiseAcceptProb] using
      h46 (n + 1) r Tplane rho hTdeg hthr hrho
  have hline :=
    RazSafra.RS97PlaneSet.eventProb_lineConditionedPointAgreeNotBothPlanewise_le_notBothPlanewise_add_two_inv_card_add_r_div_card_dimGe3
      (F := F) (n := n) hn (r := r) Tplane rho hTdeg
  linarith

/--
The residual bound of Claim 4.7 from Lemma 4.6 as printed also controls the double-bad event
used in the paper's Claim 4.8 square-root argument.
-/
theorem claim_4_7_lineConditionedDoubleBad_fromLiteralLemma46_residual (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (Tpoint : (Fin (n + 1) → F) → F)
        (Tplane : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        rsLemma46Threshold (F := F) (n + 1) r C 4 rho →
        0 ≤ rho →
        Probability.eventProb
            (RazSafra.RS97PlaneSet.lineConditionedDoubleBadAccepts
              (F := F) (r := r) Tpoint Tplane rho) ≤
          C * rho +
            1 / (Fintype.card F : ℝ) +
            1 / (Fintype.card F : ℝ) +
            (r : ℝ) / (Fintype.card F : ℝ) := by
  classical
  rcases razSafra_lemma46_notBothPlanewise (hHigh := hHigh) with
    ⟨C, hC, h46⟩
  refine ⟨C, hC, ?_⟩
  intro F _ _ _ n hn Tpoint Tplane r rho hTdeg hthr hrho
  have h46 := @h46 F _ _ _
  have hnotBoth :
      RazSafra.rs97PlaneSetNotBothPlanewiseAcceptProb (r := r) Tplane rho ≤
        C * rho := by
    simpa [rs97PlaneSetNotBothPlanewiseAcceptProb] using
      h46 (n + 1) r Tplane rho hTdeg hthr hrho
  have hline :=
    RazSafra.RS97PlaneSet.eventProb_lineConditionedDoubleBadAccept_le_notBothPlanewise_add_two_inv_card_add_r_div_card_dimGe3
      (F := F) (n := n) hn (r := r) Tpoint Tplane rho hTdeg
  linarith

/--
The line-conditioned double-bad bound in `O(rho)` form: when `1/|F| ≤ rho` and
`r/|F| ≤ rho`, the double-bad event has probability at most `(C + 3) * rho`.
-/
theorem claim_4_7_lineConditionedDoubleBad_fromLemma46_budgeted (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ C c : ℝ, 0 < C ∧ 2 ≤ c ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (Tpoint : (Fin (n + 1) → F) → F)
        (Tplane : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        rsLemma46Threshold (F := F) (n + 1) r C c rho →
        0 ≤ rho →
        1 / (Fintype.card F : ℝ) ≤ rho →
        (r : ℝ) / (Fintype.card F : ℝ) ≤ rho →
        Probability.eventProb
            (RazSafra.RS97PlaneSet.lineConditionedDoubleBadAccepts
              (F := F) (r := r) Tpoint Tplane rho) ≤
          (C + 3) * rho := by
  classical
  rcases claim_4_7_lineConditionedDoubleBad_fromLiteralLemma46_residual (hHigh := hHigh) with
    ⟨C, hC, hres⟩
  have hres := @hres F _ _ _
  refine ⟨C, 4, hC, by norm_num, ?_⟩
  intro n hn Tpoint Tplane r rho hTdeg hthr hrho hinv hr
  have hresidual :=
    hres n hn Tpoint Tplane r rho hTdeg hthr hrho
  calc
    Probability.eventProb
        (RazSafra.RS97PlaneSet.lineConditionedDoubleBadAccepts
          (F := F) (r := r) Tpoint Tplane rho) ≤
        C * rho +
          1 / (Fintype.card F : ℝ) +
          1 / (Fintype.card F : ℝ) +
          (r : ℝ) / (Fintype.card F : ℝ) := hresidual
    _ ≤ C * rho + rho + rho + rho := by
      linarith
    _ = (C + 3) * rho := by
      ring

/--
**Line-conditioned Claim 4.8 from Lemma 4.6 as printed, residual form.**  This is
the paper's square-root step applied to the residual bound of Claim 4.7 from Lemma 4.6 as
printed, rather than to the stronger common-explanation event.
-/
theorem claim_4_8_lineConditioned_fromLiteralLemma46_residual (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (Tpoint : (Fin (n + 1) → F) → F)
        (Tplane : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        rsLemma46Threshold (F := F) (n + 1) r C 4 rho →
        0 ≤ rho →
        Probability.eventProb
            (RazSafra.RS97PlaneSet.lineConditionedLeftBadAccepts
              (F := F) (r := r) Tpoint Tplane rho) ≤
          Real.sqrt
            (C * rho +
              1 / (Fintype.card F : ℝ) +
              1 / (Fintype.card F : ℝ) +
              (r : ℝ) / (Fintype.card F : ℝ)) := by
  classical
  rcases claim_4_7_lineConditionedDoubleBad_fromLiteralLemma46_residual (hHigh := hHigh) with
    ⟨C, hC, hres⟩
  refine ⟨C, hC, ?_⟩
  intro F _ _ _ n hn Tpoint Tplane r rho hTdeg hthr hrho
  have hres := @hres F _ _ _
  have hsqrt :=
    claim_4_8_lineConditioned_leftBad_le_sqrt_doubleBad_dimGe3
      (F := F) hn (r := r) Tpoint Tplane rho
  have hdouble :=
    hres n hn Tpoint Tplane r rho hTdeg hthr hrho
  exact hsqrt.trans (Real.sqrt_le_sqrt hdouble)

/--
Line-conditioned Claim 4.8 in `O(rho^{1/2})` form: once the finite losses are at most `rho`,
the left single-plane bad mass is at most `sqrt ((C + 3) * rho)`.
-/
theorem claim_4_8_lineConditioned_fromLemma46_budgeted (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ C c : ℝ, 0 < C ∧ 2 ≤ c ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (Tpoint : (Fin (n + 1) → F) → F)
        (Tplane : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        rsLemma46Threshold (F := F) (n + 1) r C c rho →
        0 ≤ rho →
        1 / (Fintype.card F : ℝ) ≤ rho →
        (r : ℝ) / (Fintype.card F : ℝ) ≤ rho →
        Probability.eventProb
            (RazSafra.RS97PlaneSet.lineConditionedLeftBadAccepts
              (F := F) (r := r) Tpoint Tplane rho) ≤
          Real.sqrt ((C + 3) * rho) := by
  classical
  rcases claim_4_7_lineConditionedDoubleBad_fromLemma46_budgeted (hHigh := hHigh) (F := F) with
    ⟨C, c, hC, hc, hres⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro n hn Tpoint Tplane r rho hTdeg hthr hrho hinv hr
  have hsqrt :=
    claim_4_8_lineConditioned_leftBad_le_sqrt_doubleBad_dimGe3
      (F := F) hn (r := r) Tpoint Tplane rho
  have hdouble :=
    hres n hn Tpoint Tplane r rho hTdeg hthr hrho hinv hr
  exact hsqrt.trans (Real.sqrt_le_sqrt hdouble)

end

end PCP.DFKRS.SubspaceVsPoint.Claims
