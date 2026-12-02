import PCP.DFKRS.SubspaceVsPoint.PlanePointBounds

/-!
# Thresholds for reconstruction from plane-point agreement
-/

namespace PCP.DFKRS.SubspaceVsPoint.Claims

open scoped BigOperators

noncomputable section

universe u

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]

/--
Claim 4.12 with a free level `delta`, in any dimension `n + 1 ≥ 3`, from Lemma 4.6 through the
line-conditioned Claim 4.8.

The accepting plane-point event splits into a point-explained term and a bad plane term
(`claim_4_12_rs97PlaneSet_contrapositiveFromDelta_badAcceptTerm`). The first is at most
`2 * rho / delta`; the second is bounded by the plane-point Claim 4.8 from Lemma 4.6 as printed
(`claim_4_8_planePoint_fromLiteralLemma46_residual`).
-/
theorem claim_4_12_rs97PlaneSet_contrapositiveFromLemma46_delta_lineConditioned (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (Tpoint : (Fin (n + 1) → F) → F)
        (Tplane : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho delta : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        rsLemma46Threshold (F := F) (n + 1) r C c delta →
        0 < delta →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ (2 : ℕ) / 4 →
        (∀ g : LDF F (n + 1) r, ldfPointAgreementFraction Tpoint g < rho) →
        RazSafra.rs97PlaneSetPlanePointAcceptProb Tpoint Tplane ≤
          2 * rho / delta +
            Real.sqrt
              (C * delta +
                1 / (Fintype.card F : ℝ) +
                1 / (Fintype.card F : ℝ) +
                (r : ℝ) / (Fintype.card F : ℝ)) := by
  classical
  rcases claim_4_8_planePoint_fromLiteralLemma46_residual (hHigh := hHigh) with
    ⟨C, hC, hbad⟩
  have hbad := @hbad F _ _ _
  refine ⟨C, 4, hC, by norm_num, ?_⟩
  intro n hn Tpoint Tplane r rho delta hTdeg hthreshold hdelta_pos hfield hno
  let : Nonempty (RazSafra.RS97PlaneSet F (n + 1)) :=
    RazSafra.RS97PlaneSet.nonempty_dimGe3 (F := F) hn
  have hsplit :=
    claim_4_12_rs97PlaneSet_contrapositiveFromDelta_badAcceptTerm
      (F := F) Tpoint Tplane hdelta_pos hfield hno
  have hbad_bound :=
    hbad n hn Tpoint Tplane r delta hTdeg hthreshold (le_of_lt hdelta_pos)
  linarith

/--
Claim 4.12 with a free level `delta`, in any dimension `n + 1 ≥ 3`, under the hypotheses that
the finite losses `1/|F|` and `r/|F|` are at most `delta`; the bad term is then
`sqrt ((C + 3) * delta)`.
-/
theorem claim_4_12_rs97PlaneSet_contrapositiveFromLemma46_delta_lineConditioned_budgeted (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (Tpoint : (Fin (n + 1) → F) → F)
        (Tplane : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho delta : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        rsLemma46Threshold (F := F) (n + 1) r C c delta →
        0 < delta →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ (2 : ℕ) / 4 →
        1 / (Fintype.card F : ℝ) ≤ delta →
        (r : ℝ) / (Fintype.card F : ℝ) ≤ delta →
        (∀ g : LDF F (n + 1) r, ldfPointAgreementFraction Tpoint g < rho) →
        RazSafra.rs97PlaneSetPlanePointAcceptProb Tpoint Tplane ≤
          2 * rho / delta + Real.sqrt ((C + 3) * delta) := by
  classical
  rcases claim_4_8_planePoint_fromLiteralLemma46_budgeted (hHigh := hHigh) (F := F) with
    ⟨C, c, hC, hc, hbad⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro n hn Tpoint Tplane r rho delta hTdeg hthreshold hdelta_pos hfield hinv hr hno
  let : Nonempty (RazSafra.RS97PlaneSet F (n + 1)) :=
    RazSafra.RS97PlaneSet.nonempty_dimGe3 (F := F) hn
  have hsplit :=
    claim_4_12_rs97PlaneSet_contrapositiveFromDelta_badAcceptTerm
      (F := F) Tpoint Tplane hdelta_pos hfield hno
  have hbad_bound :=
    hbad n hn Tpoint Tplane r delta hTdeg hthreshold (le_of_lt hdelta_pos) hinv hr
  linarith

/--
Cubic-root Claim 4.12 in any dimension `n + 1 ≥ 3`, from Lemma 4.6 through the line-conditioned
Claim 4.8.

This is `claim_4_12_rs97PlaneSet_contrapositiveFromLemma46_delta_lineConditioned_budgeted` at
`delta = rho^(2/3)`; the conditions on the finite field losses are hypotheses at that level.
-/
theorem claim_4_12_rs97PlaneSet_cubicContrapositive_fromLemma46_budgeted_lineConditioned (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (Tpoint : (Fin (n + 1) → F) → F)
        (Tplane : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        0 < rho →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤
          (rho ^ ((2 : ℝ) / 3)) ^ (2 : ℕ) / 4 →
        rsLemma46Threshold (F := F) (n + 1) r C c (rho ^ ((2 : ℝ) / 3)) →
        1 / (Fintype.card F : ℝ) ≤ rho ^ ((2 : ℝ) / 3) →
        (r : ℝ) / (Fintype.card F : ℝ) ≤ rho ^ ((2 : ℝ) / 3) →
        (∀ g : LDF F (n + 1) r, ldfPointAgreementFraction Tpoint g < rho) →
        RazSafra.rs97PlaneSetPlanePointAcceptProb Tpoint Tplane ≤
          C * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases claim_4_12_rs97PlaneSet_contrapositiveFromLemma46_delta_lineConditioned_budgeted (hHigh := hHigh)
      (F := F) with
    ⟨C0, c, hC0, hc, hdelta⟩
  let Cout := C0 + 2 + Real.sqrt (C0 + 3)
  refine ⟨Cout, c, ?_, hc, ?_⟩
  · have hsqrt_nonneg : 0 ≤ Real.sqrt (C0 + 3) :=
      Real.sqrt_nonneg _
    linarith
  intro n hn Tpoint Tplane r rho hTdeg hrho_pos hfield hthreshold hinv hr hno
  have hC0_le_Cout : C0 ≤ Cout := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt (C0 + 3) :=
      Real.sqrt_nonneg _
    dsimp [Cout]
    linarith
  have hscale_nonneg :
      0 ≤ RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c :=
    RazSafra.rs97ErrorScalePlus_nonneg (F := F) (n + 1) r c
  have hthreshold0 :
      rsLemma46Threshold (F := F) (n + 1) r C0 c (rho ^ ((2 : ℝ) / 3)) := by
    have hmul :
        C0 * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c ≤
          Cout * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c :=
      mul_le_mul_of_nonneg_right hC0_le_Cout hscale_nonneg
    exact lt_of_le_of_lt hmul hthreshold
  have hdelta_pos : 0 < rho ^ ((2 : ℝ) / 3) :=
    Real.rpow_pos_of_pos hrho_pos _
  have hbound :=
    hdelta n hn Tpoint Tplane r rho (rho ^ ((2 : ℝ) / 3))
      hTdeg hthreshold0 hdelta_pos hfield hinv hr hno
  have hterm :
      2 * rho / rho ^ ((2 : ℝ) / 3) = 2 * rho ^ ((1 : ℝ) / 3) := by
    calc
      2 * rho / rho ^ ((2 : ℝ) / 3)
          = (2 / rho ^ ((2 : ℝ) / 3)) * rho := by ring
      _ = 2 * rho ^ ((1 : ℝ) / 3) := rho_count_exp hrho_pos
  rw [hterm] at hbound
  have hsqrt_rho :
      Real.sqrt (rho ^ ((2 : ℝ) / 3)) = rho ^ ((1 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul (le_of_lt hrho_pos)]
    norm_num
  have hsqrt :
      Real.sqrt ((C0 + 3) * rho ^ ((2 : ℝ) / 3)) ≤
        Real.sqrt (C0 + 3) * rho ^ ((1 : ℝ) / 3) := by
    have hcoef_nonneg : 0 ≤ C0 + 3 := by
      linarith
    rw [Real.sqrt_mul hcoef_nonneg, hsqrt_rho]
  have hrpow_nonneg : 0 ≤ rho ^ ((1 : ℝ) / 3) :=
    Real.rpow_nonneg (le_of_lt hrho_pos) _
  calc
    RazSafra.rs97PlaneSetPlanePointAcceptProb Tpoint Tplane
        ≤ 2 * rho ^ ((1 : ℝ) / 3) +
          Real.sqrt ((C0 + 3) * rho ^ ((2 : ℝ) / 3)) := hbound
    _ ≤ 2 * rho ^ ((1 : ℝ) / 3) +
          Real.sqrt (C0 + 3) * rho ^ ((1 : ℝ) / 3) :=
        add_le_add le_rfl hsqrt
    _ = (2 + Real.sqrt (C0 + 3)) * rho ^ ((1 : ℝ) / 3) := by ring
    _ ≤ Cout * rho ^ ((1 : ℝ) / 3) := by
        have hcoef : 2 + Real.sqrt (C0 + 3) ≤ Cout := by
          dsimp [Cout]
          linarith
        exact mul_le_mul_of_nonneg_right hcoef hrpow_nonneg

/--
Claim 4.12 with a free level `delta`, in any dimension, from Lemma 4.6 and the hypothesis that
the same-point double-bad mass is at most the impermissible-pair mass plus `alphaPlus`. Under
the Lemma 4.6 threshold at `delta`, `delta > 0`, `r/|F| ≤ delta²/4` and no degree-`≤ r` LDF with
point agreement `≥ rho`, the plane-point acceptance probability is at most
`2 * rho / delta + sqrt (C * delta + alphaPlus)`.

In dimension `3` the double-bad hypothesis is
`RazSafra.rs97PlaneSetSamePointDoubleBadAcceptProb_le_impermissible_add_alphaPlus`; for general
`d` it is the step needed to turn the Lemma 4.6 pair bound `razSafra_lemma46_pairError` into
the plane-point Claim 4.12 estimate.
-/
theorem claim_4_12_rs97PlaneSet_contrapositiveFromLemma46_delta_of_samePointDoubleBad_le (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ {d r : ℕ} [Nonempty (RazSafra.RS97PlaneSet F d)]
        (Tpoint : (Fin d → F) → F)
        (Tplane : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
        (rho delta : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        rsLemma46Threshold (F := F) d r C c delta →
        0 < delta →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ (2 : ℕ) / 4 →
        (∀ g : LDF F d r, ldfPointAgreementFraction Tpoint g < rho) →
        RazSafra.rs97PlaneSetSamePointDoubleBadAcceptProb
          (r := r) Tpoint Tplane delta ≤
            RazSafra.rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta +
              RazSafra.alphaPlus (F := F) r →
        RazSafra.rs97PlaneSetPlanePointAcceptProb Tpoint Tplane ≤
          2 * rho / delta +
            Real.sqrt (C * delta + RazSafra.alphaPlus (F := F) r) := by
  classical
  rcases razSafra_lemma46_pairError (hHigh := hHigh) (F := F) with ⟨C, c, hC, hc, h46⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro d r _ Tpoint Tplane rho delta hTdeg hthreshold hdelta_pos hfield hno hbad
  have himpermissible :
      RazSafra.rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta ≤
        C * delta :=
    h46 d r Tplane delta hTdeg hthreshold (le_of_lt hdelta_pos)
  have hbad_budget :
      RazSafra.rs97PlaneSetSamePointDoubleBadAcceptProb
          (r := r) Tpoint Tplane delta ≤
        C * delta + RazSafra.alphaPlus (F := F) r :=
    hbad.trans (add_le_add himpermissible le_rfl)
  exact
    claim_4_12_rs97PlaneSet_contrapositiveFromDelta_of_samePointDoubleBad_le
      (F := F) Tpoint Tplane hdelta_pos hfield hno hbad_budget

/--
Cubic-root Claim 4.12 in any dimension from Lemma 4.6: the case `delta = rho^(2/3)` of
`claim_4_12_rs97PlaneSet_contrapositiveFromLemma46_delta_of_samePointDoubleBad_le`, assuming
the same-point double-bad bound at that level and `alphaPlus ≤ rho^(2/3)`; the conclusion is
`C * rho^(1/3)`.
-/
theorem claim_4_12_rs97PlaneSet_cubicContrapositive_fromLemma46_alphaBudget_of_samePointDoubleBad_le (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ {d r : ℕ} [Nonempty (RazSafra.RS97PlaneSet F d)]
        (Tpoint : (Fin d → F) → F)
        (Tplane : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
        (rho : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        0 < rho →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤
          (rho ^ ((2 : ℝ) / 3)) ^ (2 : ℕ) / 4 →
        rsLemma46Threshold (F := F) d r C c (rho ^ ((2 : ℝ) / 3)) →
        RazSafra.alphaPlus (F := F) r ≤ rho ^ ((2 : ℝ) / 3) →
        (∀ g : LDF F d r, ldfPointAgreementFraction Tpoint g < rho) →
        RazSafra.rs97PlaneSetSamePointDoubleBadAcceptProb
          (r := r) Tpoint Tplane (rho ^ ((2 : ℝ) / 3)) ≤
            RazSafra.rs97PlaneSetImpermissibleAcceptProb
              (r := r) Tplane (rho ^ ((2 : ℝ) / 3)) +
              RazSafra.alphaPlus (F := F) r →
        RazSafra.rs97PlaneSetPlanePointAcceptProb Tpoint Tplane ≤
          C * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases claim_4_12_rs97PlaneSet_contrapositiveFromLemma46_delta_of_samePointDoubleBad_le (hHigh := hHigh)
      (F := F) with
    ⟨C0, c, hC0, hc, hdelta⟩
  let Cout := C0 + 2 + Real.sqrt (C0 + 1)
  refine ⟨Cout, c, ?_, hc, ?_⟩
  · have hsqrt_nonneg : 0 ≤ Real.sqrt (C0 + 1) :=
      Real.sqrt_nonneg _
    linarith
  intro d r _ Tpoint Tplane rho hTdeg hrho_pos hfield hthreshold halpha hno hbad
  have hC0_le_Cout : C0 ≤ Cout := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt (C0 + 1) :=
      Real.sqrt_nonneg _
    dsimp [Cout]
    linarith
  have hscale_nonneg :
      0 ≤ RazSafra.rs97ErrorScalePlus (F := F) d r c :=
    RazSafra.rs97ErrorScalePlus_nonneg (F := F) d r c
  have hthreshold0 :
      rsLemma46Threshold (F := F) d r C0 c (rho ^ ((2 : ℝ) / 3)) := by
    have hmul :
        C0 * RazSafra.rs97ErrorScalePlus (F := F) d r c ≤
          Cout * RazSafra.rs97ErrorScalePlus (F := F) d r c :=
      mul_le_mul_of_nonneg_right hC0_le_Cout hscale_nonneg
    exact lt_of_le_of_lt hmul hthreshold
  have hdelta_pos : 0 < rho ^ ((2 : ℝ) / 3) :=
    Real.rpow_pos_of_pos hrho_pos _
  have hbound :=
    hdelta Tpoint Tplane rho (rho ^ ((2 : ℝ) / 3))
      hTdeg hthreshold0 hdelta_pos hfield hno hbad
  have hterm :
      2 * rho / rho ^ ((2 : ℝ) / 3) = 2 * rho ^ ((1 : ℝ) / 3) := by
    calc
      2 * rho / rho ^ ((2 : ℝ) / 3)
          = (2 / rho ^ ((2 : ℝ) / 3)) * rho := by ring
      _ = 2 * rho ^ ((1 : ℝ) / 3) := rho_count_exp hrho_pos
  rw [hterm] at hbound
  have hinside_le :
      C0 * rho ^ ((2 : ℝ) / 3) + RazSafra.alphaPlus (F := F) r ≤
        (C0 + 1) * rho ^ ((2 : ℝ) / 3) := by
    calc
      C0 * rho ^ ((2 : ℝ) / 3) + RazSafra.alphaPlus (F := F) r
          ≤ C0 * rho ^ ((2 : ℝ) / 3) + rho ^ ((2 : ℝ) / 3) :=
            add_le_add le_rfl halpha
      _ = (C0 + 1) * rho ^ ((2 : ℝ) / 3) := by ring
  have hcoef_nonneg : 0 ≤ C0 + 1 := by
    linarith
  have hsqrt_rho :
      Real.sqrt (rho ^ ((2 : ℝ) / 3)) = rho ^ ((1 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul (le_of_lt hrho_pos)]
    norm_num
  have hsqrt_le :
      Real.sqrt (C0 * rho ^ ((2 : ℝ) / 3) + RazSafra.alphaPlus (F := F) r) ≤
        Real.sqrt (C0 + 1) * rho ^ ((1 : ℝ) / 3) := by
    calc
      Real.sqrt (C0 * rho ^ ((2 : ℝ) / 3) + RazSafra.alphaPlus (F := F) r)
          ≤ Real.sqrt ((C0 + 1) * rho ^ ((2 : ℝ) / 3)) :=
            Real.sqrt_le_sqrt hinside_le
      _ = Real.sqrt (C0 + 1) * rho ^ ((1 : ℝ) / 3) := by
        rw [Real.sqrt_mul hcoef_nonneg, hsqrt_rho]
  have hrpow_nonneg : 0 ≤ rho ^ ((1 : ℝ) / 3) :=
    le_of_lt (Real.rpow_pos_of_pos hrho_pos _)
  calc
    RazSafra.rs97PlaneSetPlanePointAcceptProb Tpoint Tplane
        ≤ 2 * rho ^ ((1 : ℝ) / 3) +
            Real.sqrt (C0 * rho ^ ((2 : ℝ) / 3) + RazSafra.alphaPlus (F := F) r) :=
          hbound
    _ ≤ 2 * rho ^ ((1 : ℝ) / 3) +
          Real.sqrt (C0 + 1) * rho ^ ((1 : ℝ) / 3) :=
        add_le_add le_rfl hsqrt_le
    _ = (2 + Real.sqrt (C0 + 1)) * rho ^ ((1 : ℝ) / 3) := by ring
    _ ≤ Cout * rho ^ ((1 : ℝ) / 3) := by
      have hcoef :
          2 + Real.sqrt (C0 + 1) ≤ Cout := by
        dsimp [Cout]
        linarith
      exact mul_le_mul_of_nonneg_right hcoef hrpow_nonneg

/--
Cubic-root Claim 4.12 in any dimension from Lemma 4.6 and the smallness condition
`alphaPlus ≤ rho^(4/3)/4`, assuming the same-point Claim 4.8 bound at `delta = rho^(2/3)`.
-/
theorem claim_4_12_rs97PlaneSet_cubicContrapositive_fromLemma46_alphaSmall_of_samePointDoubleBad_le (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ {d r : ℕ} [Nonempty (RazSafra.RS97PlaneSet F d)]
        (Tpoint : (Fin d → F) → F)
        (Tplane : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
        (rho : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        0 < rho →
        rho ≤ 1 →
        RazSafra.alphaPlus (F := F) r ≤ rho ^ ((4 : ℝ) / 3) / 4 →
        rsLemma46Threshold (F := F) d r C c (rho ^ ((2 : ℝ) / 3)) →
        (∀ g : LDF F d r, ldfPointAgreementFraction Tpoint g < rho) →
        RazSafra.rs97PlaneSetSamePointDoubleBadAcceptProb
          (r := r) Tpoint Tplane (rho ^ ((2 : ℝ) / 3)) ≤
            RazSafra.rs97PlaneSetImpermissibleAcceptProb
              (r := r) Tplane (rho ^ ((2 : ℝ) / 3)) +
              RazSafra.alphaPlus (F := F) r →
        RazSafra.rs97PlaneSetPlanePointAcceptProb Tpoint Tplane ≤
          C * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases claim_4_12_rs97PlaneSet_cubicContrapositive_fromLemma46_alphaBudget_of_samePointDoubleBad_le (hHigh := hHigh)
      (F := F) with
    ⟨C, c, hC, hc, hclaim⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro d r _ Tpoint Tplane rho hTdeg hrho_pos hrho_le_one halphaSmall hthreshold hno hbad
  have hfield_pow :
      (rho ^ ((2 : ℝ) / 3)) ^ (2 : ℕ) = rho ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_natCast (rho ^ ((2 : ℝ) / 3)) 2]
    rw [← Real.rpow_mul (le_of_lt hrho_pos)]
    norm_num
  have hfield :
      ((r : ℝ) / (Fintype.card F : ℝ)) ≤
        (rho ^ ((2 : ℝ) / 3)) ^ (2 : ℕ) / 4 := by
    have halpha_le :
        RazSafra.alpha (F := F) r ≤ rho ^ ((4 : ℝ) / 3) / 4 :=
      (RazSafra.alpha_le_alphaPlus (F := F) r).trans halphaSmall
    simpa [RazSafra.alpha, hfield_pow] using halpha_le
  have halpha :
      RazSafra.alphaPlus (F := F) r ≤ rho ^ ((2 : ℝ) / 3) := by
    have hpow_le :
        rho ^ ((4 : ℝ) / 3) ≤ rho ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_ge hrho_pos hrho_le_one (by norm_num)
    have hdiv_le : rho ^ ((4 : ℝ) / 3) / 4 ≤ rho ^ ((2 : ℝ) / 3) := by
      have hpow_nonneg : 0 ≤ rho ^ ((4 : ℝ) / 3) :=
        le_of_lt (Real.rpow_pos_of_pos hrho_pos _)
      have hquarter : rho ^ ((4 : ℝ) / 3) / 4 ≤ rho ^ ((4 : ℝ) / 3) := by
        nlinarith
      exact hquarter.trans hpow_le
    exact halphaSmall.trans hdiv_le
  exact
    hclaim Tpoint Tplane rho hTdeg hrho_pos hfield hthreshold halpha hno hbad

end

end PCP.DFKRS.SubspaceVsPoint.Claims
