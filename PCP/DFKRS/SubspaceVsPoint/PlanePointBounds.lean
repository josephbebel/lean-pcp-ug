import PCP.DFKRS.SubspaceVsPoint.LinePairBounds

/-!
# Transfer from two planes to plane-point sampling
-/

namespace PCP.DFKRS.SubspaceVsPoint.Claims

open scoped BigOperators

noncomputable section

universe u

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]

/--
**Plane-point Claim 4.8 from Lemma 4.6 as printed, residual form.**

The random-plane/random-point statement, obtained from
`claim_4_8_lineConditioned_fromLiteralLemma46_residual` through the same sampler marginal as
`claim_4_8_planePoint_fromLemma46_residual`.
-/
theorem claim_4_8_planePoint_fromLiteralLemma46_residual (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (Tpoint : (Fin (n + 1) → F) → F)
        (Tplane : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        rsLemma46Threshold (F := F) (n + 1) r C 4 rho →
        0 ≤ rho →
        RazSafra.rs97PlaneSetPlanePointBadAcceptProb
            (r := r) Tpoint Tplane rho ≤
          Real.sqrt
            (C * rho +
              1 / (Fintype.card F : ℝ) +
              1 / (Fintype.card F : ℝ) +
              (r : ℝ) / (Fintype.card F : ℝ)) := by
  classical
  rcases claim_4_8_lineConditioned_fromLiteralLemma46_residual (hHigh := hHigh) with
    ⟨C, hC, hline⟩
  refine ⟨C, hC, ?_⟩
  intro F _ _ _ n hn Tpoint Tplane r rho hTdeg hthr hrho
  have hline := @hline F _ _ _
  have hmarg :=
    RazSafra.RS97PlaneSet.eventProb_lineConditionedLeftPlanePointSample_eq_planePoint_dimGe3
      (F := F) hn
      (RazSafra.rs97PlaneSetPlanePointBadAccepts
        (F := F) (r := r) Tpoint Tplane rho)
  have hpull :=
    RazSafra.RS97PlaneSet.eventProb_lineConditionedLeftBadAccepts_eq_planePointBadAccepts_pullback
      (F := F) (r := r) Tpoint Tplane rho
  have hbound := hline n hn Tpoint Tplane r rho hTdeg hthr hrho
  calc
    RazSafra.rs97PlaneSetPlanePointBadAcceptProb
        (r := r) Tpoint Tplane rho
        = Probability.eventProb
            (RazSafra.rs97PlaneSetPlanePointBadAccepts
              (F := F) (r := r) Tpoint Tplane rho) := rfl
    _ = Probability.eventProb
          (fun sample :
              RazSafra.RS97PlaneSet.LineConditionedPointPlanePairSample
                (F := F) (d := n + 1) =>
            RazSafra.rs97PlaneSetPlanePointBadAccepts
              (F := F) (r := r) Tpoint Tplane rho
              (RazSafra.RS97PlaneSet.lineConditionedLeftPlanePointSample
                (F := F) sample)) := hmarg.symm
    _ = Probability.eventProb
          (RazSafra.RS97PlaneSet.lineConditionedLeftBadAccepts
            (F := F) (r := r) Tpoint Tplane rho) := hpull.symm
    _ ≤ Real.sqrt
          (C * rho +
            1 / (Fintype.card F : ℝ) +
            1 / (Fintype.card F : ℝ) +
            (r : ℝ) / (Fintype.card F : ℝ)) := hbound

/--
Plane-point Claim 4.8 in `O(rho^{1/2})` form: once the finite losses are at most `rho`, the
random-plane/random-point bad mass is at most `sqrt ((C + 3) * rho)`.
-/
theorem claim_4_8_planePoint_fromLemma46_budgeted (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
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
        RazSafra.rs97PlaneSetPlanePointBadAcceptProb
            (r := r) Tpoint Tplane rho ≤
          Real.sqrt ((C + 3) * rho) := by
  classical
  rcases claim_4_8_lineConditioned_fromLemma46_budgeted (hHigh := hHigh) (F := F) with
    ⟨C, c, hC, hc, hline⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro n hn Tpoint Tplane r rho hTdeg hthr hrho hinv hr
  have hmarg :=
    RazSafra.RS97PlaneSet.eventProb_lineConditionedLeftPlanePointSample_eq_planePoint_dimGe3
      (F := F) hn
      (RazSafra.rs97PlaneSetPlanePointBadAccepts
        (F := F) (r := r) Tpoint Tplane rho)
  have hpull :=
    RazSafra.RS97PlaneSet.eventProb_lineConditionedLeftBadAccepts_eq_planePointBadAccepts_pullback
      (F := F) (r := r) Tpoint Tplane rho
  have hbound := hline n hn Tpoint Tplane r rho hTdeg hthr hrho hinv hr
  calc
    RazSafra.rs97PlaneSetPlanePointBadAcceptProb
        (r := r) Tpoint Tplane rho
        = Probability.eventProb
            (RazSafra.rs97PlaneSetPlanePointBadAccepts
              (F := F) (r := r) Tpoint Tplane rho) := rfl
    _ = Probability.eventProb
          (fun sample :
              RazSafra.RS97PlaneSet.LineConditionedPointPlanePairSample
                (F := F) (d := n + 1) =>
            RazSafra.rs97PlaneSetPlanePointBadAccepts
              (F := F) (r := r) Tpoint Tplane rho
              (RazSafra.RS97PlaneSet.lineConditionedLeftPlanePointSample
                (F := F) sample)) := hmarg.symm
    _ = Probability.eventProb
          (RazSafra.RS97PlaneSet.lineConditionedLeftBadAccepts
            (F := F) (r := r) Tpoint Tplane rho) := hpull.symm
    _ ≤ Real.sqrt ((C + 3) * rho) := hbound

/--
Plane-point Claim 4.8 from Lemma 4.6 as printed, in `O(rho^{1/2})` form: once the finite losses
are at most `rho`, the random-plane/random-point bad mass is at most `sqrt ((C + 3) * rho)`.
-/
theorem claim_4_8_planePoint_fromLiteralLemma46_budgeted (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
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
        RazSafra.rs97PlaneSetPlanePointBadAcceptProb
            (r := r) Tpoint Tplane rho ≤
          Real.sqrt ((C + 3) * rho) := by
  classical
  rcases claim_4_8_planePoint_fromLiteralLemma46_residual (hHigh := hHigh) with
    ⟨C, hC, hbad⟩
  have hbad := @hbad F _ _ _
  refine ⟨C, 4, hC, by norm_num, ?_⟩
  intro n hn Tpoint Tplane r rho hTdeg hthr hrho hinv hr
  have hresidual := hbad n hn Tpoint Tplane r rho hTdeg hthr hrho
  have hsqrtBound :
      C * rho +
          1 / (Fintype.card F : ℝ) +
          1 / (Fintype.card F : ℝ) +
          (r : ℝ) / (Fintype.card F : ℝ) ≤
        (C + 3) * rho := by
    calc
      C * rho +
          1 / (Fintype.card F : ℝ) +
          1 / (Fintype.card F : ℝ) +
          (r : ℝ) / (Fintype.card F : ℝ)
          ≤ C * rho + rho + rho + rho := by
            linarith
      _ = (C + 3) * rho := by
            ring
  exact hresidual.trans (Real.sqrt_le_sqrt hsqrtBound)

end

end PCP.DFKRS.SubspaceVsPoint.Claims
