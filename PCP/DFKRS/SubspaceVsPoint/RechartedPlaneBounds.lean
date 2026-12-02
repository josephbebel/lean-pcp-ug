import PCP.DFKRS.SubspaceVsPoint.PlanePointReconstruction
import PCP.DFKRS.SubspaceVsPoint.Lemma42Concrete

/-!
# Plane bounds under recharting and randomized plane tables
-/

namespace PCP.DFKRS.SubspaceVsPoint

open scoped BigOperators

noncomputable section

universe u

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]

/--
All-dimensional table-level Claim 4.12 delta-form from Lemma 4.6 through the
paper's line-conditioned Claim 4.8 argument.

This is the same split as `rs97SpErr1PlanePointTable_eventProb_le_from_lemma46_delta_paper`,
but in ambient dimension `n + 1 ≥ 3`.  The bad-plane term is supplied by the
plane-point Claim 4.8 theorem; the `Err₂` union is unchanged and
uses the limited-pluralism bound.
-/
theorem rs97SpErr1PlanePointTable_eventProb_le_fromLemma46_delta_lineConditioned (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (a : (Fin (n + 1) → F) → F)
        (T : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho delta : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE T r →
        Claims.rsLemma46Threshold (F := F) (n + 1) r C 4 delta →
        0 < rho →
        0 < delta →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ (2 : ℕ) / 4 →
        Probability.eventProb (rs97SpErr1PlanePointTable (n + 1) r a T rho) ≤
          Real.sqrt
            (C * delta +
              1 / (Fintype.card F : ℝ) +
              1 / (Fintype.card F : ℝ) +
              (r : ℝ) / (Fintype.card F : ℝ)) +
            2 * rho / delta := by
  classical
  rcases Claims.claim_4_8_planePoint_fromLiteralLemma46_residual (hHigh := hHigh) with
    ⟨C, hC, hbadClaim⟩
  refine ⟨C, hC, ?_⟩
  intro F _ _ _ n hn a T r rho delta hTdeg hthreshold hrho_pos hdelta_pos hfield
  have hbadClaim := @hbadClaim F _ _ _
  let : Nonempty (RazSafra.RS97PlaneSet F (n + 1)) :=
    RazSafra.RS97PlaneSet.nonempty_dimGe3 (F := F) hn
  let Bad : RazSafra.RS97PlaneSet F (n + 1) × (Fin 2 → F) → Prop :=
    RazSafra.rs97PlaneSetPlanePointBadAccepts (r := r) a T delta
  let L := RazSafra.rs97PlaneSetPermissibleEncodingFinset (r := r) T delta
  let Err2 : RazSafra.RS97PlaneSet F (n + 1) × (Fin 2 → F) → Prop :=
    fun sample => ∃ g : ↥L,
      rs97SpErr1PlanePointTableErr2ByEncoding a T rho g.1 sample
  have hcover :
      ∀ sample,
        rs97SpErr1PlanePointTable (n + 1) r a T rho sample → Bad sample ∨ Err2 sample := by
    intro sample hsample
    rcases hsample with ⟨haccept, hno⟩
    by_cases hbad :
        ∃ g : RazSafra.RS97Encoding F (n + 1) r,
          RazSafra.rs97PlaneSetTPermissible T delta g ∧ sample.1.restrictsTo T g
    · rcases hbad with ⟨g, hgperm, hgrest⟩
      have hgpoint_lt : RazSafra.pointAgreementFraction a g < rho := by
        refine not_le.mp ?_
        intro hgpoint
        let f : LDF F (n + 1) r := (ldfEquivEncoding F (n + 1) r).symm g
        have hfpoint : rho ≤ ldfPointAgreementFraction a f := by
          simpa [f, ldfPointAgreementFraction_eq] using hgpoint
        have hfrest : sample.1.restrictsTo T (ldfEquivEncoding F (n + 1) r f) := by
          simpa [f] using hgrest
        exact hno ⟨f, hfpoint, hfrest⟩
      have hgmem : g ∈ L := by
        simpa [L, RazSafra.rs97PlaneSetPermissibleEncodingFinset] using hgperm
      exact Or.inr ⟨⟨g, hgmem⟩, hgpoint_lt, haccept, hgrest⟩
    · exact Or.inl ⟨haccept, hbad⟩
  have hsplit :
      Probability.eventProb (rs97SpErr1PlanePointTable (n + 1) r a T rho) ≤
        Probability.eventProb Bad + Probability.eventProb Err2 := by
    calc
      Probability.eventProb (rs97SpErr1PlanePointTable (n + 1) r a T rho)
          ≤ Probability.eventProb (fun sample => Bad sample ∨ Err2 sample) :=
            Probability.eventProb_mono hcover
      _ ≤ Probability.eventProb Bad + Probability.eventProb Err2 :=
            DHK.eventProb_or_le Bad Err2
  have hbad :
      Probability.eventProb Bad ≤
        Real.sqrt
          (C * delta +
            1 / (Fintype.card F : ℝ) +
            1 / (Fintype.card F : ℝ) +
            (r : ℝ) / (Fintype.card F : ℝ)) := by
    simpa [Bad, RazSafra.rs97PlaneSetPlanePointBadAcceptProb] using
      hbadClaim n hn a T r delta hTdeg hthreshold (le_of_lt hdelta_pos)
  have herr2 :
      Probability.eventProb Err2 ≤ 2 * rho / delta := by
    simpa [Err2, L] using
      rs97SpErr1PlanePointTable_err2_eventProb_le_two_rho_div_delta
        (r := r) a T hrho_pos hdelta_pos hfield
  linarith

/--
All-dimensional cubic-root table-level Claim 4.12 from Lemma 4.6 through the
line-conditioned Claim 4.8 argument.

This specializes the preceding delta theorem to `delta = rho^(2/3)` and keeps
the finite field losses as explicit hypotheses at that scale.
-/
theorem rs97SpErr1PlanePointTable_cubic_fromLemma46_budgeted_lineConditioned (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (a : (Fin (n + 1) → F) → F)
        (T : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE T r →
        0 < rho →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤
          (rho ^ ((2 : ℝ) / 3)) ^ (2 : ℕ) / 4 →
        Claims.rsLemma46Threshold (F := F) (n + 1) r C 4 (rho ^ ((2 : ℝ) / 3)) →
        1 / (Fintype.card F : ℝ) ≤ rho ^ ((2 : ℝ) / 3) →
        (r : ℝ) / (Fintype.card F : ℝ) ≤ rho ^ ((2 : ℝ) / 3) →
        Probability.eventProb (rs97SpErr1PlanePointTable (n + 1) r a T rho) ≤
          C * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases rs97SpErr1PlanePointTable_eventProb_le_fromLemma46_delta_lineConditioned (hHigh := hHigh) with
    ⟨C0, hC0, hdelta⟩
  let Cout := C0 + 2 + Real.sqrt (C0 + 3)
  refine ⟨Cout, ?_, ?_⟩
  · have hsqrt_nonneg : 0 ≤ Real.sqrt (C0 + 3) :=
      Real.sqrt_nonneg _
    linarith
  intro F _ _ _ n hn a T r rho hTdeg hrho_pos hfield hthreshold hinv hr
  have hdelta := @hdelta F _ _ _
  have hC0_le_Cout : C0 ≤ Cout := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt (C0 + 3) :=
      Real.sqrt_nonneg _
    dsimp [Cout]
    linarith
  have hscale_nonneg :
      0 ≤ RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r 4 :=
    RazSafra.rs97ErrorScalePlus_nonneg (F := F) (n + 1) r 4
  have hthreshold0 :
      Claims.rsLemma46Threshold (F := F) (n + 1) r C0 4 (rho ^ ((2 : ℝ) / 3)) := by
    have hmul :
        C0 * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r 4 ≤
          Cout * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r 4 :=
      mul_le_mul_of_nonneg_right hC0_le_Cout hscale_nonneg
    exact lt_of_le_of_lt hmul hthreshold
  have hdelta_pos : 0 < rho ^ ((2 : ℝ) / 3) :=
    Real.rpow_pos_of_pos hrho_pos _
  have hbound :=
    hdelta n hn a T r rho (rho ^ ((2 : ℝ) / 3))
      hTdeg hthreshold0 hrho_pos hdelta_pos hfield
  have hterm :
      2 * rho / rho ^ ((2 : ℝ) / 3) = 2 * rho ^ ((1 : ℝ) / 3) := by
    calc
      2 * rho / rho ^ ((2 : ℝ) / 3)
          = (2 / rho ^ ((2 : ℝ) / 3)) * rho := by ring
      _ = 2 * rho ^ ((1 : ℝ) / 3) := Claims.rho_count_exp hrho_pos
  rw [hterm] at hbound
  have hinside :
      C0 * rho ^ ((2 : ℝ) / 3) +
            1 / (Fintype.card F : ℝ) +
            1 / (Fintype.card F : ℝ) +
            (r : ℝ) / (Fintype.card F : ℝ) ≤
        (C0 + 3) * rho ^ ((2 : ℝ) / 3) := by
    calc
      C0 * rho ^ ((2 : ℝ) / 3) +
            1 / (Fintype.card F : ℝ) +
            1 / (Fintype.card F : ℝ) +
            (r : ℝ) / (Fintype.card F : ℝ)
          ≤ C0 * rho ^ ((2 : ℝ) / 3) +
              rho ^ ((2 : ℝ) / 3) +
              rho ^ ((2 : ℝ) / 3) +
              rho ^ ((2 : ℝ) / 3) := by
            linarith
      _ = (C0 + 3) * rho ^ ((2 : ℝ) / 3) := by ring
  have hsqrt_budget :
      Real.sqrt
          (C0 * rho ^ ((2 : ℝ) / 3) +
            1 / (Fintype.card F : ℝ) +
            1 / (Fintype.card F : ℝ) +
            (r : ℝ) / (Fintype.card F : ℝ)) ≤
        Real.sqrt ((C0 + 3) * rho ^ ((2 : ℝ) / 3)) :=
    Real.sqrt_le_sqrt hinside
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
    Probability.eventProb (rs97SpErr1PlanePointTable (n + 1) r a T rho)
        ≤ Real.sqrt
            (C0 * rho ^ ((2 : ℝ) / 3) +
              1 / (Fintype.card F : ℝ) +
              1 / (Fintype.card F : ℝ) +
              (r : ℝ) / (Fintype.card F : ℝ)) +
          2 * rho ^ ((1 : ℝ) / 3) := hbound
    _ ≤ Real.sqrt ((C0 + 3) * rho ^ ((2 : ℝ) / 3)) +
          2 * rho ^ ((1 : ℝ) / 3) :=
        add_le_add hsqrt_budget le_rfl
    _ ≤ Real.sqrt (C0 + 3) * rho ^ ((1 : ℝ) / 3) +
          2 * rho ^ ((1 : ℝ) / 3) :=
        add_le_add hsqrt le_rfl
    _ = (2 + Real.sqrt (C0 + 3)) * rho ^ ((1 : ℝ) / 3) := by ring
    _ ≤ Cout * rho ^ ((1 : ℝ) / 3) := by
        have hcoef : 2 + Real.sqrt (C0 + 3) ≤ Cout := by
          dsimp [Cout]
          linarith
        exact mul_le_mul_of_nonneg_right hcoef hrpow_nonneg

/--
All-dimensional cubic-root table-level Claim 4.12 from the line-conditioned
Lemma 4.6 argument, with the finite `1 / |F|` and `r / |F|` budgets discharged
from the standard small-`alphaPlus` hypothesis.
-/
theorem rs97SpErr1PlanePointTable_cubic_fromLemma46_alphaSmall_lineConditioned (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (a : (Fin (n + 1) → F) → F)
        (T : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE T r →
        0 < rho →
        rho ≤ 1 →
        RazSafra.alphaPlus (F := F) r ≤ rho ^ ((4 : ℝ) / 3) / 4 →
        Claims.rsLemma46Threshold (F := F) (n + 1) r C 4 (rho ^ ((2 : ℝ) / 3)) →
        Probability.eventProb (rs97SpErr1PlanePointTable (n + 1) r a T rho) ≤
          C * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases rs97SpErr1PlanePointTable_cubic_fromLemma46_budgeted_lineConditioned (hHigh := hHigh) with
    ⟨C, hC, hclaim⟩
  refine ⟨C, hC, ?_⟩
  intro F _ _ _ n hn a T r rho hTdeg hrho_pos hrho_le_one halphaSmall hthreshold
  have hclaim := @hclaim F _ _ _
  rcases alphaPlus_small_four_thirds_to_claim412_budgets
      (F := F) (r := r) hrho_pos hrho_le_one halphaSmall with
    ⟨hfield, halpha⟩
  have hinv :
      1 / (Fintype.card F : ℝ) ≤ rho ^ ((2 : ℝ) / 3) :=
    inv_card_le_rpow_two_thirds_of_alphaPlus_le_four_thirds_div_four
      (F := F) (r := r) hrho_pos halphaSmall
  have hr :
      (r : ℝ) / (Fintype.card F : ℝ) ≤ rho ^ ((2 : ℝ) / 3) := by
    have h := (RazSafra.alpha_le_alphaPlus (F := F) r).trans halpha
    simpa [RazSafra.alpha] using h
  exact hclaim n hn a T r rho hTdeg hrho_pos hfield hthreshold hinv hr

/--
All-dimensional threshold-only table-level Claim 4.12 from the
line-conditioned Lemma 4.6 → Claim 4.8 argument.  This is the paper's
single-threshold form: the small finite-field budgets are derived internally
from `C * rs97ErrorScalePlus < rho` in every ambient dimension `n + 1 ≥ 3`.
-/
theorem rs97SpErr1PlanePointTable_cubic_fromLemma46_threshold_lineConditioned (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (a : (Fin (n + 1) → F) → F)
        (T : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE T r →
        C * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r 4 < rho →
        0 < rho →
        rho ≤ 1 →
        Probability.eventProb (rs97SpErr1PlanePointTable (n + 1) r a T rho) ≤
          C * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases rs97SpErr1PlanePointTable_cubic_fromLemma46_alphaSmall_lineConditioned (hHigh := hHigh) with
    ⟨C0, hC0, hclaim⟩
  let C := C0 + 1
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    linarith
  intro F _ _ _ n hn a T r rho hTdeg hthreshold hrho_pos hrho_le_one
  have hclaim := @hclaim F _ _ _
  have hC0_le_C : C0 ≤ C := by
    dsimp [C]
    linarith
  have hC_one : 1 ≤ C := by
    dsimp [C]
    linarith
  have hscale_nonneg :
      0 ≤ RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r 4 :=
    RazSafra.rs97ErrorScalePlus_nonneg (F := F) (n + 1) r 4
  have hthreshold_C0_rho :
      C0 * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r 4 < rho := by
    have hmul :
        C0 * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r 4 ≤
          C * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r 4 :=
      mul_le_mul_of_nonneg_right hC0_le_C hscale_nonneg
    exact lt_of_le_of_lt hmul hthreshold
  have hrho_le_twothirds : rho ≤ rho ^ ((2 : ℝ) / 3) := by
    calc
      rho = rho ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ rho ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_ge hrho_pos hrho_le_one (by norm_num)
  have hthreshold_C0 :
      Claims.rsLemma46Threshold (F := F) (n + 1) r C0 4 (rho ^ ((2 : ℝ) / 3)) :=
    lt_of_lt_of_le hthreshold_C0_rho hrho_le_twothirds
  have hd : 3 ≤ n + 1 := by omega
  have halphaSmall :
      RazSafra.alphaPlus (F := F) r ≤ rho ^ ((4 : ℝ) / 3) / 4 :=
    Claims.alphaPlus_le_four_thirds_div_four_of_errorScalePlus_lt_of_three_le
      (F := F) (d := n + 1) (r := r) (rho := rho) (C := C) (c := 4)
      hd hC_one (by norm_num) hrho_pos hrho_le_one hthreshold
  have hbound :=
    hclaim n hn a T r rho hTdeg hrho_pos hrho_le_one halphaSmall hthreshold_C0
  have hrpow_nonneg : 0 ≤ rho ^ ((1 : ℝ) / 3) :=
    le_of_lt (Real.rpow_pos_of_pos hrho_pos _)
  exact hbound.trans (mul_le_mul_of_nonneg_right hC0_le_C hrpow_nonneg)

/--
Random-plane-assignment version of the all-dimensional line-conditioned table
bound.  The point assignment is fixed, and the outer seed may choose the
geometric RS97 plane table; conditioning on the seed applies the fixed-table
threshold theorem in each fiber.
-/
theorem rs97SpErr1PlanePointTable_randomTable_cubic_fromLemma46_threshold_lineConditioned
    (hHigh : RazSafra.HighDimPlanePairEstimate.{u})
    {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ] :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (a : (Fin (n + 1) → F) → F)
        (T : Ξ → RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        (∀ ξ : Ξ, RazSafra.RS97PlaneSetTableDegreeLE (T ξ) r) →
        C * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < rho →
        0 < rho →
        rho ≤ 1 →
        Probability.eventProb
            (fun sample : Ξ × (RazSafra.RS97PlaneSet F (n + 1) × (Fin 2 → F)) =>
              rs97SpErr1PlanePointTable (n + 1) r a (T sample.1) rho sample.2) ≤
          C * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases rs97SpErr1PlanePointTable_cubic_fromLemma46_threshold_lineConditioned (hHigh := hHigh) with
    ⟨C, hC, hfixed⟩
  have hfixed := @hfixed F _ _ _
  refine ⟨C, 4, hC, by norm_num, ?_⟩
  intro n hn a T r rho hTdeg hthreshold hrho_pos hrho_le_one
  refine Probability.eventProb_prod_le_of_right_fiber_bound
    (A := Ξ) (B := RazSafra.RS97PlaneSet F (n + 1) × (Fin 2 → F))
    (E := fun sample : Ξ × (RazSafra.RS97PlaneSet F (n + 1) × (Fin 2 → F)) =>
      rs97SpErr1PlanePointTable (n + 1) r a (T sample.1) rho sample.2) ?_
  intro ξ
  exact hfixed n hn a (T ξ) r rho (hTdeg ξ) hthreshold hrho_pos hrho_le_one

/-- All-dimensional Claim 4.12 for the raw prover induced from an
`RS97PlaneSet` table.  This is the structured plane assignment `g^P := g^U|_P` of §4.2:
the prover is not arbitrary; it is the recharting of the geometric table. -/
theorem rs97SpErr1PlanePoint_rechartPlaneProverAllDim_cubic_fromLemma46_threshold_lineConditioned (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (a : (Fin (n + 1) → F) → F)
        (T : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r) →
        C * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < rho →
        0 < rho →
        rho ≤ 1 →
        Probability.eventProb
            (rs97SpErr1PlanePoint (n + 1) r a
              (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) rho) ≤
          C * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases rs97SpErr1PlanePointTable_cubic_fromLemma46_threshold_lineConditioned (hHigh := hHigh) with
    ⟨C, hC, htable⟩
  have htable := @htable F _ _ _
  refine ⟨C, 4, hC, by norm_num, ?_⟩
  intro n hn a T r rho hTdeg hthreshold hrho_pos hrho_le_one
  rw [rs97SpErr1PlanePoint_eventProb_rechartPlaneProverAllDim_eq_table T hTdeg a rho]
  exact htable n hn a T r rho hTdeg hthreshold hrho_pos hrho_le_one

/-- All-dimensional raw/base-point Claim 4.12 for the recharted geometric
prover, with the finite raw-chart loss explicit. This is the raw-plane sampler
counterpart of
`rs97SpErr1PlanePointTable_cubic_fromLemma46_threshold_lineConditioned`. -/
theorem rawPlane_spErr1plane_rechartAllDim_cubic_fromLemma46_threshold_lineConditioned (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (a : (Fin (n + 1) → F) → F)
        (T : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r) →
        C * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < rho →
        0 < rho →
        rho ≤ 1 →
        Probability.eventProb (fun P : Plane F (n + 1) =>
            spErr1plane (n + 1) r a
              (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) rho P) ≤
          C * rho ^ ((1 : ℝ) / 3) + 2 / (Fintype.card F : ℝ) := by
  classical
  rcases rs97SpErr1PlanePointTable_cubic_fromLemma46_threshold_lineConditioned (hHigh := hHigh) with
    ⟨C, hC, htable⟩
  have htable := @htable F _ _ _
  refine ⟨C, 4, hC, by norm_num, ?_⟩
  intro n hn a T r rho hTdeg hthreshold hrho_pos hrho_le_one
  let : Nonempty (RazSafra.RS97PlaneSet F (n + 1)) :=
    RazSafra.RS97PlaneSet.nonempty_dimGe3 (F := F) hn
  have hraw :=
    rawPlane_spErr1plane_rechartAllDim_eventProb_le_table_add_two_inv_card
      (F := F) (d := n + 1) (r := r) (by omega) T hTdeg a rho
  have htable_bound :=
    htable n hn a T r rho hTdeg hthreshold hrho_pos hrho_le_one
  linarith

/-- All-dimensional raw/base-point Claim 4.12 for the recharted geometric
prover, with the finite raw-chart loss absorbed into the absolute constant under
the explicit sampler-loss hypothesis. -/
theorem rawPlane_spErr1plane_rechartAllDim_cubic_fromLemma46_threshold_lineConditioned_absorbed (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (a : (Fin (n + 1) → F) → F)
        (T : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r) →
        C * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < rho →
        0 < rho →
        rho ≤ 1 →
        2 / (Fintype.card F : ℝ) ≤ rho ^ ((1 : ℝ) / 3) →
        Probability.eventProb (fun P : Plane F (n + 1) =>
            spErr1plane (n + 1) r a
              (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) rho P) ≤
          C * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases rawPlane_spErr1plane_rechartAllDim_cubic_fromLemma46_threshold_lineConditioned (hHigh := hHigh)
      (F := F) with
    ⟨C0, c, hC0, hc, hraw⟩
  let C := C0 + 1
  refine ⟨C, c, ?_, hc, ?_⟩
  · dsimp [C]
    linarith
  intro n hn a T r rho hTdeg hthreshold hrho_pos hrho_le_one hrawLoss
  have hC0_le_C : C0 ≤ C := by
    dsimp [C]
    linarith
  have hscale_nonneg :
      0 ≤ RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c :=
    RazSafra.rs97ErrorScalePlus_nonneg (F := F) (n + 1) r c
  have hthreshold0 :
      C0 * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < rho := by
    have hmul :
        C0 * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c ≤
          C * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c :=
      mul_le_mul_of_nonneg_right hC0_le_C hscale_nonneg
    exact lt_of_le_of_lt hmul hthreshold
  have hbound :=
    hraw n hn a T r rho hTdeg hthreshold0 hrho_pos hrho_le_one
  have hrho13_nonneg : 0 ≤ rho ^ ((1 : ℝ) / 3) :=
    le_of_lt (Real.rpow_pos_of_pos hrho_pos _)
  calc
    Probability.eventProb (fun P : Plane F (n + 1) =>
        spErr1plane (n + 1) r a
          (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) rho P)
        ≤ C0 * rho ^ ((1 : ℝ) / 3) + 2 / (Fintype.card F : ℝ) := hbound
    _ ≤ C0 * rho ^ ((1 : ℝ) / 3) + rho ^ ((1 : ℝ) / 3) := by
        linarith
    _ = C * rho ^ ((1 : ℝ) / 3) := by
        dsimp [C]
        ring

/--
Seeded all-dimensional raw/base-point Claim 4.12 for the recharted geometric
prover.  The point assignment is fixed, while the outer seed may choose the
`RS97PlaneSet` table.  Conditioning on the seed applies the fixed-table raw
plane theorem in each fiber.
-/
theorem rawPlane_spErr1plane_rechartAllDim_randomTable_cubic_fromLemma46_threshold_lineConditioned_absorbed
    (hHigh : RazSafra.HighDimPlanePairEstimate.{u})
    : ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ],
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (a : (Fin (n + 1) → F) → F)
        (T : Ξ → RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        (hTdeg : ∀ ξ : Ξ, RazSafra.RS97PlaneSetTableDegreeLE (T ξ) r) →
        C * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < rho →
        0 < rho →
        rho ≤ 1 →
        2 / (Fintype.card F : ℝ) ≤ rho ^ ((1 : ℝ) / 3) →
        Probability.eventProb (fun sample : Ξ × Plane F (n + 1) =>
            spErr1plane (n + 1) r a
              (rs97PlaneSetRechartPlaneProverAllDim
                (T sample.1) r (hTdeg sample.1)) rho sample.2) ≤
          C * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases rawPlane_spErr1plane_rechartAllDim_cubic_fromLemma46_threshold_lineConditioned_absorbed (hHigh := hHigh)
      (F := F) with
    ⟨C, c, hC, hc, hfixed⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro Ξ hΞ hΞne n hn a T r rho hTdeg hthreshold hrho_pos hrho_le_one hrawLoss
  refine Probability.eventProb_prod_le_of_right_fiber_bound
    (A := Ξ) (B := Plane F (n + 1))
    (E := fun sample : Ξ × Plane F (n + 1) =>
      spErr1plane (n + 1) r a
        (rs97PlaneSetRechartPlaneProverAllDim
          (T sample.1) r (hTdeg sample.1)) rho sample.2) ?_
  intro ξ
  exact hfixed n hn a (T ξ) r rho (hTdeg ξ) hthreshold hrho_pos hrho_le_one hrawLoss

/-- Seeded all-dimensional Claim 4.12 for the raw prover induced from an
`RS97PlaneSet` table.  The point assignment is fixed while an outer seed may
choose the geometric table. -/
theorem rs97SpErr1PlanePoint_rechartPlaneProverAllDim_randomTable_cubic_fromLemma46_threshold_lineConditioned
    (hHigh : RazSafra.HighDimPlanePairEstimate.{u})
    {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ] :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (a : (Fin (n + 1) → F) → F)
        (T : Ξ → RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        (hTdeg : ∀ ξ : Ξ, RazSafra.RS97PlaneSetTableDegreeLE (T ξ) r) →
        C * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < rho →
        0 < rho →
        rho ≤ 1 →
        Probability.eventProb
            (fun sample : Ξ × (RazSafra.RS97PlaneSet F (n + 1) × (Fin 2 → F)) =>
              rs97SpErr1PlanePoint (n + 1) r a
                (rs97PlaneSetRechartPlaneProverAllDim (T sample.1) r (hTdeg sample.1))
                rho sample.2) ≤
          C * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases rs97SpErr1PlanePointTable_randomTable_cubic_fromLemma46_threshold_lineConditioned (hHigh := hHigh)
      (F := F) (Ξ := Ξ) with
    ⟨C, c, hC, hc, htable⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro n hn a T r rho hTdeg hthreshold hrho_pos hrho_le_one
  have heq :
      (fun sample : Ξ × (RazSafra.RS97PlaneSet F (n + 1) × (Fin 2 → F)) =>
          rs97SpErr1PlanePoint (n + 1) r a
            (rs97PlaneSetRechartPlaneProverAllDim (T sample.1) r (hTdeg sample.1))
            rho sample.2) =
        (fun sample : Ξ × (RazSafra.RS97PlaneSet F (n + 1) × (Fin 2 → F)) =>
          rs97SpErr1PlanePointTable (n + 1) r a (T sample.1) rho sample.2) := by
    funext sample
    exact propext
      (rs97SpErr1PlanePoint_rechartPlaneProverAllDim_iff_table
        (T sample.1) r (hTdeg sample.1) a rho sample.2)
  rw [heq]
  exact htable n hn a T r rho hTdeg hthreshold hrho_pos hrho_le_one

/--
Event-level all-dimensional Claim 4.12 delta-form, with the exact remaining
same-point Claim 4.8 geometry exposed.

This is the concrete `Err₁` table-event version of
`Claims.claim_4_12_rs97PlaneSet_contrapositiveFromLemma46_delta_of_samePointDoubleBad_le`.
-/
theorem rs97SpErr1PlanePointTable_eventProb_le_fromLemma46_delta_of_samePointDoubleBad_le (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ {d r : ℕ} [Nonempty (RazSafra.RS97PlaneSet F d)]
        (a : (Fin d → F) → F)
        (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
        (rho delta : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE T r →
        Claims.rsLemma46Threshold (F := F) d r C c delta →
        0 < delta →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ (2 : ℕ) / 4 →
        (∀ g : LDF F d r, ldfPointAgreementFraction a g < rho) →
        RazSafra.rs97PlaneSetSamePointDoubleBadAcceptProb
          (r := r) a T delta ≤
            RazSafra.rs97PlaneSetImpermissibleAcceptProb (r := r) T delta +
              RazSafra.alphaPlus (F := F) r →
        Probability.eventProb (rs97SpErr1PlanePointTable d r a T rho) ≤
          2 * rho / delta +
            Real.sqrt (C * delta + RazSafra.alphaPlus (F := F) r) := by
  classical
  rcases
      Claims.claim_4_12_rs97PlaneSet_contrapositiveFromLemma46_delta_of_samePointDoubleBad_le (hHigh := hHigh)
        (F := F) with
    ⟨C, c, hC, hc, hclaim⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro d r _ a T rho delta hTdeg hthreshold hdelta_pos hfield hno hbad
  exact (rs97SpErr1PlanePointTable_eventProb_le_acceptProb d r a T rho).trans
    (hclaim a T rho delta hTdeg hthreshold hdelta_pos hfield hno hbad)

/--
Event-level all-dimensional cubic Claim 4.12 from Lemma 4.6, conditional on
the same-point Claim 4.8 geometry at `delta = rho^(2/3)`.
-/
theorem rs97SpErr1PlanePointTable_cubicContrapositive_fromLemma46_alphaBudget_of_samePointDoubleBad_le (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ {d r : ℕ} [Nonempty (RazSafra.RS97PlaneSet F d)]
        (a : (Fin d → F) → F)
        (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
        (rho : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE T r →
        0 < rho →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤
          (rho ^ ((2 : ℝ) / 3)) ^ (2 : ℕ) / 4 →
        Claims.rsLemma46Threshold (F := F) d r C c (rho ^ ((2 : ℝ) / 3)) →
        RazSafra.alphaPlus (F := F) r ≤ rho ^ ((2 : ℝ) / 3) →
        (∀ g : LDF F d r, ldfPointAgreementFraction a g < rho) →
        RazSafra.rs97PlaneSetSamePointDoubleBadAcceptProb
          (r := r) a T (rho ^ ((2 : ℝ) / 3)) ≤
            RazSafra.rs97PlaneSetImpermissibleAcceptProb
              (r := r) T (rho ^ ((2 : ℝ) / 3)) +
              RazSafra.alphaPlus (F := F) r →
        Probability.eventProb (rs97SpErr1PlanePointTable d r a T rho) ≤
          C * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases
      Claims.claim_4_12_rs97PlaneSet_cubicContrapositive_fromLemma46_alphaBudget_of_samePointDoubleBad_le (hHigh := hHigh)
        (F := F) with
    ⟨C, c, hC, hc, hclaim⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro d r _ a T rho hTdeg hrho_pos hfield hthreshold halpha hno hbad
  exact (rs97SpErr1PlanePointTable_eventProb_le_acceptProb d r a T rho).trans
    (hclaim a T rho hTdeg hrho_pos hfield hthreshold halpha hno hbad)

/--
Event-level all-dimensional cubic Claim 4.12 from Lemma 4.6 and the small
`alphaPlus` budget, conditional on the exact same-point Claim 4.8 geometry.
-/
theorem rs97SpErr1PlanePointTable_cubicContrapositive_fromLemma46_alphaSmall_of_samePointDoubleBad_le (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ {d r : ℕ} [Nonempty (RazSafra.RS97PlaneSet F d)]
        (a : (Fin d → F) → F)
        (T : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
        (rho : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE T r →
        0 < rho →
        rho ≤ 1 →
        RazSafra.alphaPlus (F := F) r ≤ rho ^ ((4 : ℝ) / 3) / 4 →
        Claims.rsLemma46Threshold (F := F) d r C c (rho ^ ((2 : ℝ) / 3)) →
        (∀ g : LDF F d r, ldfPointAgreementFraction a g < rho) →
        RazSafra.rs97PlaneSetSamePointDoubleBadAcceptProb
          (r := r) a T (rho ^ ((2 : ℝ) / 3)) ≤
            RazSafra.rs97PlaneSetImpermissibleAcceptProb
              (r := r) T (rho ^ ((2 : ℝ) / 3)) +
              RazSafra.alphaPlus (F := F) r →
        Probability.eventProb (rs97SpErr1PlanePointTable d r a T rho) ≤
          C * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases
      Claims.claim_4_12_rs97PlaneSet_cubicContrapositive_fromLemma46_alphaSmall_of_samePointDoubleBad_le (hHigh := hHigh)
        (F := F) with
    ⟨C, c, hC, hc, hclaim⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro d r _ a T rho hTdeg hrho_pos hrho_le_one halphaSmall hthreshold hno hbad
  exact (rs97SpErr1PlanePointTable_eventProb_le_acceptProb d r a T rho).trans
    (hclaim a T rho hTdeg hrho_pos hrho_le_one halphaSmall hthreshold hno hbad)

/--
All-dimensional random-table Claim 4.12, conditional on the same-point Claim
4.8 geometry in every outer fiber.

This is the paper's fixed-assignment/random-plane-assignment step for the
conditional all-dimensional argument: condition on the outer seed and apply the
fixed-table event bound in each fiber.
-/
theorem rs97SpErr1PlanePointTable_randomTable_cubicContrapositive_fromLemma46_alphaSmall_of_samePointDoubleBad_le
    (hHigh : RazSafra.HighDimPlanePairEstimate.{u})
    {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ] :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ {d r : ℕ} [Nonempty (RazSafra.RS97PlaneSet F d)]
        (a : (Fin d → F) → F)
        (T : Ξ → RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
        (rho : ℝ),
        (∀ ξ : Ξ, RazSafra.RS97PlaneSetTableDegreeLE (T ξ) r) →
        0 < rho →
        rho ≤ 1 →
        RazSafra.alphaPlus (F := F) r ≤ rho ^ ((4 : ℝ) / 3) / 4 →
        Claims.rsLemma46Threshold (F := F) d r C c (rho ^ ((2 : ℝ) / 3)) →
        (∀ g : LDF F d r, ldfPointAgreementFraction a g < rho) →
        (∀ ξ : Ξ,
          RazSafra.rs97PlaneSetSamePointDoubleBadAcceptProb
            (r := r) a (T ξ) (rho ^ ((2 : ℝ) / 3)) ≤
              RazSafra.rs97PlaneSetImpermissibleAcceptProb
                (r := r) (T ξ) (rho ^ ((2 : ℝ) / 3)) +
                RazSafra.alphaPlus (F := F) r) →
        Probability.eventProb
            (fun sample : Ξ × (RazSafra.RS97PlaneSet F d × (Fin 2 → F)) =>
              rs97SpErr1PlanePointTable d r a (T sample.1) rho sample.2) ≤
          C * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases
      rs97SpErr1PlanePointTable_cubicContrapositive_fromLemma46_alphaSmall_of_samePointDoubleBad_le (hHigh := hHigh)
        (F := F) with
    ⟨C, c, hC, hc, hfixed⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro d r _ a T rho hTdeg hrho_pos hrho_le_one halphaSmall hthreshold hno hbad
  refine Probability.eventProb_prod_le_of_right_fiber_bound
    (A := Ξ) (B := RazSafra.RS97PlaneSet F d × (Fin 2 → F))
    (E := fun sample : Ξ × (RazSafra.RS97PlaneSet F d × (Fin 2 → F)) =>
      rs97SpErr1PlanePointTable d r a (T sample.1) rho sample.2) ?_
  intro ξ
  exact hfixed a (T ξ) rho (hTdeg ξ) hrho_pos hrho_le_one
    halphaSmall hthreshold hno (hbad ξ)

end

end PCP.DFKRS.SubspaceVsPoint
