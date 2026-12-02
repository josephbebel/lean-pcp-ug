import PCP.DFKRS.SubspaceVsPoint.Lemma42Concrete

/-!
# Dimension-3 Subspace-vs-Point soundness for recharted plane tables

This module proves the soundness bounds of the dimension-`3` Subspace-vs-Point (SP) test of
Section 4.2 of Dinur–Fischer–Kindler–Raz–Safra (DFKRS), for the plane prover obtained by
recharting a Raz–Safra plane table, without using the Composition-Recursion (CR) construction.
It defines the canonical list of point-permissible low-degree functions (LDFs), packages the
assignment-wise data for the `Err₂` union bound in `RechartDim3SPResidual`, and derives SP
error bounds with global constants from the Lemma 4.6 / Claim 4.12 / Claim 4.16 chain proved
in `PCP.DFKRS.SubspaceVsPoint.Lemma42Concrete`.
-/

namespace PCP.DFKRS
section
namespace SubspaceVsPoint

open scoped BigOperators

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
/-- Two `LDF`s with the same polynomial are equal; the degree-bound proof
fields are propositions. -/
theorem LDF.eq_of_poly_eq {d r : ℕ} {p q : LDF F d r} (hpoly : p.poly = q.poly) :
    p = q := by
  cases p with
  | mk ppoly pdeg =>
    cases q with
    | mk qpoly qdeg =>
      dsimp at hpoly
      subst qpoly
      simp

omit [Fintype F] [DecidableEq F] in
/-- Contrapositive form of `LDF.eq_of_poly_eq`. -/
theorem LDF.poly_ne_of_ne {d r : ℕ} {p q : LDF F d r} (hne : p ≠ q) :
    p.poly ≠ q.poly := by
  intro hpoly
  exact hne (LDF.eq_of_poly_eq hpoly)

/-- The assignment-wise §4.2 data needed by the dimension-`3`
rechart SP argument: the permissible list and the exact counting /
`Err₃` bounds that give the paper's `Err₂` union bound, for the concrete
plane prover obtained by recharting a Raz--Safra `RS97PlaneSet` table. -/
structure RechartDim3SPResidual {m r : ℕ} (C : CommonFlat F 3 m)
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (gU : SubSpThree F 3 m → LDF F 3 r) (ρ : ℝ)
    (b : (Fin 3 → F) → F) where
  /-- The finite list of `ρ`-permissible ambient LDFs for the assignment. -/
  Per : Finset (LDF F 3 r)
  /-- The plane/subspace prover base-point compatibility used in the `Err₂` split. -/
  base :
    ∀ ω : SubSpThree F 3 m,
      ((rs97PlaneSetRechartPlaneProver T r hTdeg) (spPlane C ω)).eval
          (fun _ : Fin 2 => 0) =
        (gU ω).eval (subSpThreePt C ω 0)
  /-- Every `ρ`-permissible LDF is included in `Per`. -/
  containsPermissible :
    ∀ f : LDF F 3 r, ρ ≤ ldfPointAgreementFraction b f → f ∈ Per
  /-- Distinct listed LDFs have distinct ambient polynomials. -/
  distinctPolys :
    ∀ p ∈ Per, ∀ q ∈ Per, p ≠ q → p.poly ≠ q.poly
  /-- Every listed LDF is `ρ`-permissible. -/
  listedPermissible :
    ∀ p ∈ Per, ρ ≤ ldfPointAgreementFraction b p
  /-- The reconstruction/list-size count used in the `Err₂` union bound. -/
  countGap :
    ((Per.card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ
  /-- The per-listed-LDF `Err₃` probability bound. -/
  err3 :
    ∀ f : ↥Per,
      Probability.eventProb (fun ω : SubSpThree F 3 m =>
        Err3SP C (rs97PlaneSetRechartPlaneProver T r hTdeg) gU
          (f : LDF F 3 r) ω) ≤ (r : ℝ) / (Fintype.card F : ℝ)
  /-- The field-size/degree gap converting the `Err₂` union bound to `≤ ρ`. -/
  degreeGap :
    2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ 2

/-- A `RechartDim3SPResidual` is exactly the assignment-wise data needed to
prove the paper §4.2 `Err₂` union bound for the recharted Raz--Safra plane
prover. -/
theorem RechartDim3SPResidual.err2_eventProb_le {m r : ℕ}
    {C : CommonFlat F 3 m}
    {T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F}
    {hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r}
    {gU : SubSpThree F 3 m → LDF F 3 r} {ρ : ℝ}
    {b : (Fin 3 → F) → F}
    (R : RechartDim3SPResidual C T hTdeg gU ρ b)
    (hρ_pos : 0 < ρ) (hF : 0 < (Fintype.card F : ℝ)) :
    Probability.eventProb (fun ω : SubSpThree F 3 m =>
      spErr2 C b (rs97PlaneSetRechartPlaneProver T r hTdeg) gU ρ ω) ≤ ρ :=
  spErr2_eventProb_le C b (rs97PlaneSetRechartPlaneProver T r hTdeg) gU
    hρ_pos hF R.Per R.base R.containsPermissible R.distinctPolys
    R.listedPermissible R.countGap R.err3 R.degreeGap

/-- Build the dimension-`3` rechart residual data from the prover
structure.  The base-point identity and the per-listed-LDF `Err₃` bound are
not assumptions here: `spBase_of_structure` and `Err3SP_eventProb_le` derive
them from the fact that the recharted plane prover is the restriction of one
ambient LDF `gG`, and the sampled subspace LDFs are the same `gG`.  The
remaining inputs are the paper's permissible-list/counting facts. -/
def RechartDim3SPResidual.ofStructure {m r : ℕ}
    {C : CommonFlat F 3 m}
    {T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F}
    {hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r}
    {gU : SubSpThree F 3 m → LDF F 3 r} {ρ : ℝ}
    {b : (Fin 3 → F) → F}
    (gG : LDF F 3 r)
    (hprv : isPlaneRestriction (rs97PlaneSetRechartPlaneProver T r hTdeg) gG)
    (hgU : ∀ ω : SubSpThree F 3 m, gU ω = gG)
    (Per : Finset (LDF F 3 r))
    (hPer_mem : ∀ f : LDF F 3 r, ρ ≤ ldfPointAgreementFraction b f → f ∈ Per)
    (h_distinct : ∀ p ∈ Per, ∀ q ∈ Per, p ≠ q → p.poly ≠ q.poly)
    (h_perm : ∀ p ∈ Per, ρ ≤ ldfPointAgreementFraction b p)
    (h_gap_count : ((Per.card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ)
    (h_gap : 2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ 2) :
    RechartDim3SPResidual C T hTdeg gU ρ b where
  Per := Per
  base := spBase_of_structure C (rs97PlaneSetRechartPlaneProver T r hTdeg) gU gG hprv hgU
  containsPermissible := hPer_mem
  distinctPolys := h_distinct
  listedPermissible := h_perm
  countGap := h_gap_count
  err3 := fun f =>
    Err3SP_eventProb_le C (rs97PlaneSetRechartPlaneProver T r hTdeg) gU gG hprv hgU
      (f : LDF F 3 r)
  degreeGap := h_gap

/-- Canonical list of `ρ`-point-permissible degree-`≤ r` LDFs for one
assignment. This is the list used in Claim 4.14 / Claim 4.16. -/
noncomputable def pointPermissibleLDFs {d r : ℕ}
    (b : (Fin d → F) → F) (ρ : ℝ) : Finset (LDF F d r) := by
  classical
  letI : Fintype (LDF F d r) :=
    Fintype.ofEquiv (RazSafra.RS97Encoding F d r) (ldfEquivEncoding F d r).symm
  exact Finset.univ.filter (fun f : LDF F d r => ρ ≤ ldfPointAgreementFraction b f)

omit [DecidableEq F] in
/-- The canonical list contains exactly the `ρ`-point-permissible LDFs. -/
theorem mem_pointPermissibleLDFs_iff {d r : ℕ}
    (b : (Fin d → F) → F) (ρ : ℝ) (f : LDF F d r) :
    f ∈ pointPermissibleLDFs (F := F) (d := d) (r := r) b ρ ↔
      ρ ≤ ldfPointAgreementFraction b f := by
  classical
  unfold pointPermissibleLDFs
  simp

/-- Plotkin/Claim-4.14 bound for the canonical list of point-permissible LDFs. -/
theorem pointPermissibleLDFs_card_le_two_div {d r : ℕ}
    (b : (Fin d → F) → F) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hfield : ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ ^ (2 : ℕ) / 4) :
    ((pointPermissibleLDFs (F := F) (d := d) (r := r) b ρ).card : ℝ) ≤ 2 / ρ := by
  classical
  let Per := pointPermissibleLDFs (F := F) (d := d) (r := r) b ρ
  let P : LDF F d r → (Fin d → F) → Prop := fun f x => f.eval x = b x
  have hheavy : ∀ f : LDF F d r, f ∈ Per → ρ ≤ Probability.eventProb (P f) := by
    intro f hf
    have hf' := (mem_pointPermissibleLDFs_iff (F := F) b ρ f).mp hf
    rw [← Claims.ldfPointAgreementFraction_eq_eventProb_symm]
    exact hf'
  have hpair :
      ∀ f g : LDF F d r, f ∈ Per → g ∈ Per → f ≠ g →
        Probability.eventProb (fun x : Fin d → F => P f x ∧ P g x) ≤
          (r : ℝ) / (Fintype.card F : ℝ) := by
    intro f g _ _ hne
    exact LDF.conjunction_eventProb_le_disagree b (LDF.poly_ne_of_ne hne)
  exact
    Codes.HadLintest.heavy_event_list_card_le_two_div_tau_of_pairwise
      (s := Per) (P := P) hρ_pos hfield hheavy hpair

/-- The canonical permissible list satisfies the `countGap` bound used
by the `Err₂` union bound (the `countGap` field of `RechartDim3SPResidual`). -/
theorem pointPermissibleLDFs_countGap {d r : ℕ}
    (b : (Fin d → F) → F) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hfield : ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ ^ (2 : ℕ) / 4) :
    (((pointPermissibleLDFs (F := F) (d := d) (r := r) b ρ).card : ℝ) - 1) *
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ := by
  classical
  let Per := pointPermissibleLDFs (F := F) (d := d) (r := r) b ρ
  let R : ℝ := (r : ℝ) / (Fintype.card F : ℝ)
  have hcard : (Per.card : ℝ) ≤ 2 / ρ :=
    pointPermissibleLDFs_card_le_two_div (F := F) b hρ_pos hfield
  have hR_nonneg : 0 ≤ R := by
    dsimp [R]
    positivity
  have hle_card : ((Per.card : ℝ) - 1) * R ≤ (Per.card : ℝ) * R := by
    nlinarith [hR_nonneg]
  have hle_two : (Per.card : ℝ) * R ≤ (2 / ρ) * R :=
    mul_le_mul_of_nonneg_right hcard hR_nonneg
  have htwo : (2 / ρ) * R ≤ ρ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hρ_pos]
    dsimp [R] at hfield ⊢
    nlinarith [hfield, hρ_pos]
  exact hle_card.trans (hle_two.trans htwo)

/-- Build the dimension-`3` rechart residual data with the permissible list and
Claim-4.14 counting facts constructed internally. The remaining inputs are
the prover/subspace structure and the paper field-size gap
`r/|F| ≤ ρ²/4`. -/
def RechartDim3SPResidual.ofStructureCanonical {m r : ℕ}
    {C : CommonFlat F 3 m}
    {T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F}
    {hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r}
    {gU : SubSpThree F 3 m → LDF F 3 r} {ρ : ℝ}
    {b : (Fin 3 → F) → F}
    (hρ_pos : 0 < ρ)
    (hfield : ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ ^ (2 : ℕ) / 4)
    (gG : LDF F 3 r)
    (hprv : isPlaneRestriction (rs97PlaneSetRechartPlaneProver T r hTdeg) gG)
    (hgU : ∀ ω : SubSpThree F 3 m, gU ω = gG) :
    RechartDim3SPResidual C T hTdeg gU ρ b :=
  RechartDim3SPResidual.ofStructure gG hprv hgU
    (pointPermissibleLDFs (F := F) (d := 3) (r := r) b ρ)
    (fun f hf => (mem_pointPermissibleLDFs_iff (F := F) b ρ f).mpr hf)
    (fun p _ q _ hne => LDF.poly_ne_of_ne hne)
    (fun p hp => (mem_pointPermissibleLDFs_iff (F := F) b ρ p).mp hp)
    (pointPermissibleLDFs_countGap (F := F) b hρ_pos hfield)
    (by
      have h : 0 ≤ ρ ^ (2 : ℕ) := sq_nonneg ρ
      calc
        2 * (r : ℝ) / (Fintype.card F : ℝ)
            = 2 * ((r : ℝ) / (Fintype.card F : ℝ)) := by ring
        _ ≤ 2 * (ρ ^ (2 : ℕ) / 4) := by nlinarith [hfield]
        _ = ρ ^ (2 : ℕ) / 2 := by ring
        _ ≤ ρ ^ (2 : ℕ) := by nlinarith [h])

/-- **Assignment-wise SP soundness for the dimension-`3` rechart prover.**
For an `RS97PlaneSet` table recharted into the concrete DFKRS plane prover,
the subspace reader-error event is bounded by `Cconst * ρ^(1/3)` for every
assignment, assuming the paper §4.2 list/counting data that gives the `Err₂` bound. -/
theorem spErr_bound_forall_rechart_dim3_alphaSmall_absorbed {m r : ℕ}
    (C : CommonFlat F 3 m)
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (gU : SubSpThree F 3 m → LDF F 3 r)
    (ρ : ℝ) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hF : 0 < (Fintype.card F : ℝ))
    (hslack : Claims.claim413PlaneSlack F ≤ ρ ^ ((1 : ℝ) / 3))
    (halphaSmall : RazSafra.alphaPlus (F := F) r ≤ ρ ^ ((4 : ℝ) / 3) / 4) :
    ∃ Cconst c : ℝ, 0 < Cconst ∧ 2 ≤ c ∧
      (Claims.rsLemma46Threshold (F := F) 3 r Cconst c (ρ ^ ((2 : ℝ) / 3)) →
        (∀ b : (Fin 3 → F) → F, RechartDim3SPResidual C T hTdeg gU ρ b) →
        ∀ b : (Fin 3 → F) → F,
          Probability.eventProb (fun ω : SubSpThree F 3 m => spErr C b gU ρ ω) ≤
            Cconst * ρ ^ ((1 : ℝ) / 3)) := by
  classical
  obtain ⟨Cconst, c, hC, hc, hsound⟩ :=
    spErr_bound_rechart_dim3_alphaSmall_dischargedH2_absorbed (F := F)
  refine ⟨Cconst, c, hC, hc, ?_⟩
  intro hthreshold hres b
  let R := hres b
  exact hsound C b T hTdeg gU ρ hρ_pos hρ_le hF hslack halphaSmall hthreshold
    R.Per R.base R.containsPermissible R.distinctPolys R.listedPermissible
    R.countGap R.err3 R.degreeGap

/-- **Assignment-wise SP soundness with the canonical residual data.**
This is `spErr_bound_forall_rechart_dim3_alphaSmall_absorbed` with the Claim 4.14
permissible list and the Claim 4.16 `Err₂` counting data constructed
internally from the assignment.  The remaining assignment-wise input is
the prover structure: the recharted plane table and the subspace table
both come from one ambient LDF. -/
theorem spErr_bound_forall_rechart_dim3_alphaSmall_canonicalResidual {m r : ℕ}
    (C : CommonFlat F 3 m)
    (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
    (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
    (gU : SubSpThree F 3 m → LDF F 3 r)
    (ρ : ℝ) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hF : 0 < (Fintype.card F : ℝ))
    (hslack : Claims.claim413PlaneSlack F ≤ ρ ^ ((1 : ℝ) / 3))
    (halphaSmall : RazSafra.alphaPlus (F := F) r ≤ ρ ^ ((4 : ℝ) / 3) / 4)
    (hfield : ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ ^ (2 : ℕ) / 4)
    (hstructure : ∀ _ : (Fin 3 → F) → F,
      ∃ gG : LDF F 3 r,
        isPlaneRestriction (rs97PlaneSetRechartPlaneProver T r hTdeg) gG ∧
          ∀ ω : SubSpThree F 3 m, gU ω = gG) :
    ∃ Cconst c : ℝ, 0 < Cconst ∧ 2 ≤ c ∧
      (Claims.rsLemma46Threshold (F := F) 3 r Cconst c (ρ ^ ((2 : ℝ) / 3)) →
        ∀ b : (Fin 3 → F) → F,
          Probability.eventProb (fun ω : SubSpThree F 3 m => spErr C b gU ρ ω) ≤
            Cconst * ρ ^ ((1 : ℝ) / 3)) := by
  classical
  obtain ⟨Cconst, c, hC, hc, hsound⟩ :=
    spErr_bound_forall_rechart_dim3_alphaSmall_absorbed C T hTdeg gU ρ
      hρ_pos hρ_le hF hslack halphaSmall
  refine ⟨Cconst, c, hC, hc, ?_⟩
  intro hthreshold b
  have hres : ∀ b : (Fin 3 → F) → F, RechartDim3SPResidual C T hTdeg gU ρ b := by
    intro b
    let gG := Classical.choose (hstructure b)
    have hprv :
        isPlaneRestriction (rs97PlaneSetRechartPlaneProver T r hTdeg) gG :=
      (Classical.choose_spec (hstructure b)).1
    have hgU : ∀ ω : SubSpThree F 3 m, gU ω = gG :=
      (Classical.choose_spec (hstructure b)).2
    exact RechartDim3SPResidual.ofStructureCanonical hρ_pos hfield gG hprv hgU
  exact hsound hthreshold hres b

/-- **Global-constant dimension-`3` rechart SP bound.**

The Claim 4.12/4.16/SP-reader bound with constants chosen
once for the field.  The remaining hypotheses are the explicit paper budget
conditions used by the proof and the structural readout condition:
for each assignment, the recharted RS97 plane table and the active subspace
table are restrictions of one ambient LDF. -/
theorem spErr_bound_rechart_dim3_alphaSmall_canonicalResidual_global :
    ∃ Cconst c : ℝ, 0 < Cconst ∧ 2 ≤ c ∧
      ∀ {m r : ℕ} (Cflat : CommonFlat F 3 m)
        (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
        (gU : SubSpThree F 3 m → LDF F 3 r)
        (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
        Claims.claim413PlaneSlack F ≤ ρ ^ ((1 : ℝ) / 3) →
        RazSafra.alphaPlus (F := F) r ≤ ρ ^ ((4 : ℝ) / 3) / 4 →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ ^ (2 : ℕ) / 4 →
        Claims.rsLemma46Threshold (F := F) 3 r Cconst c (ρ ^ ((2 : ℝ) / 3)) →
        (∀ _ : (Fin 3 → F) → F,
          ∃ gG : LDF F 3 r,
            isPlaneRestriction (rs97PlaneSetRechartPlaneProver T r hTdeg) gG ∧
              ∀ ω : SubSpThree F 3 m, gU ω = gG) →
        ∀ b : (Fin 3 → F) → F,
          Probability.eventProb (fun ω : SubSpThree F 3 m => spErr Cflat b gU ρ ω) ≤
            Cconst * ρ ^ ((1 : ℝ) / 3) := by
  classical
  rcases spErr_bound_rechart_dim3_alphaSmall_dischargedH2_absorbed (F := F) with
    ⟨Cconst, c, hC, hc, hbound⟩
  refine ⟨Cconst, c, hC, hc, ?_⟩
  intro m r Cflat T hTdeg gU ρ hρ_pos hρ_le hF hslack halphaSmall hfield
    hthreshold hstructure b
  let gG := Classical.choose (hstructure b)
  have hprv :
      isPlaneRestriction (rs97PlaneSetRechartPlaneProver T r hTdeg) gG :=
    (Classical.choose_spec (hstructure b)).1
  have hgU : ∀ ω : SubSpThree F 3 m, gU ω = gG :=
    (Classical.choose_spec (hstructure b)).2
  let R : RechartDim3SPResidual Cflat T hTdeg gU ρ b :=
    RechartDim3SPResidual.ofStructureCanonical hρ_pos hfield gG hprv hgU
  exact hbound Cflat b T hTdeg gU ρ hρ_pos hρ_le hF hslack halphaSmall hthreshold
    R.Per R.base R.containsPermissible R.distinctPolys R.listedPermissible
    R.countGap R.err3 R.degreeGap

/-- **Seeded global-constant dimension-`3` rechart SP bound.**

This is the assignment-fixed, random-plane-table version used in the paper's
Claim 4.12-to-Claim 4.16 passage.  The outer seed may choose the recharted
RS97 plane table and the active subspace table.  For each assignment, the
structural input is that every seeded pair is read from a seeded
ambient LDF; the canonical permissible list and counting data are constructed
internally. -/
theorem spErr_bound_rechart_seeded_dim3_alphaSmall_canonicalResidual_global :
    ∃ Cconst c : ℝ, 0 < Cconst ∧ 2 ≤ c ∧
      ∀ {Ξ : Type} [Fintype Ξ] [Nonempty Ξ]
        {m r : ℕ} (Cflat : CommonFlat F 3 m)
        (T : Ξ → RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (hTdeg : ∀ ξ : Ξ, RazSafra.RS97PlaneSetTableDegreeLE (T ξ) r)
        (gU : Ξ → SubSpThree F 3 m → LDF F 3 r)
        (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
        Claims.claim413PlaneSlack F ≤ ρ ^ ((1 : ℝ) / 3) →
        RazSafra.alphaPlus (F := F) r ≤ ρ ^ ((4 : ℝ) / 3) / 4 →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ ^ (2 : ℕ) / 4 →
        Claims.rsLemma46Threshold (F := F) 3 r Cconst c (ρ ^ ((2 : ℝ) / 3)) →
        (∀ _ : (Fin 3 → F) → F,
          ∃ gG : Ξ → LDF F 3 r,
            (∀ ξ : Ξ,
              isPlaneRestriction
                (rs97PlaneSetRechartPlaneProver (T ξ) r (hTdeg ξ)) (gG ξ)) ∧
              ∀ (ξ : Ξ) (ω : SubSpThree F 3 m), gU ξ ω = gG ξ) →
        ∀ b : (Fin 3 → F) → F,
          Probability.eventProb (fun sample : Ξ × SubSpThree F 3 m =>
            spErr Cflat b (gU sample.1) ρ sample.2) ≤
            Cconst * ρ ^ ((1 : ℝ) / 3) := by
  classical
  rcases spErr_bound_rechart_seeded_dim3_alphaSmall_hErr3discharged (F := F) with
    ⟨Cconst, c, hC, hc, hbound⟩
  refine ⟨Cconst, c, hC, hc, ?_⟩
  intro Ξ hΞ hΞne m r Cflat T hTdeg gU ρ hρ_pos hρ_le hF hslack halphaSmall
    hfield hthreshold hstructure b
  let gG := Classical.choose (hstructure b)
  have hprv : ∀ ξ : Ξ,
      isPlaneRestriction (rs97PlaneSetRechartPlaneProver (T ξ) r (hTdeg ξ)) (gG ξ) :=
    (Classical.choose_spec (hstructure b)).1
  have hgU : ∀ (ξ : Ξ) (ω : SubSpThree F 3 m), gU ξ ω = gG ξ :=
    (Classical.choose_spec (hstructure b)).2
  exact hbound Cflat b T hTdeg gU gG ρ hρ_pos hρ_le hF hslack halphaSmall
    hthreshold hprv hgU
    (pointPermissibleLDFs (F := F) (d := 3) (r := r) b ρ)
    (fun f hf => (mem_pointPermissibleLDFs_iff (F := F) b ρ f).mpr hf)
    (fun p _ q _ hne => LDF.poly_ne_of_ne hne)
    (fun p hp => (mem_pointPermissibleLDFs_iff (F := F) b ρ p).mp hp)
    (pointPermissibleLDFs_countGap (F := F) b hρ_pos hfield)
    (by
      have h : 0 ≤ ρ ^ (2 : ℕ) := sq_nonneg ρ
      calc
        2 * (r : ℝ) / (Fintype.card F : ℝ)
            = 2 * ((r : ℝ) / (Fintype.card F : ℝ)) := by ring
        _ ≤ 2 * (ρ ^ (2 : ℕ) / 4) := by nlinarith [hfield]
        _ = ρ ^ (2 : ℕ) / 2 := by ring
        _ ≤ ρ ^ (2 : ℕ) := by nlinarith [h])

/-- **Threshold-only global dimension-`3` rechart SP bound.**

This drops the separate `alphaPlus`, `r/|F|`, and split-threshold hypotheses
of `spErr_bound_rechart_dim3_alphaSmall_canonicalResidual_global`.  The single
paper Lemma-4.6 threshold `C * rs97ErrorScalePlus < ρ`, after increasing the
absolute constant by `1`, supplies all three budgets. -/
theorem spErr_bound_rechart_dim3_threshold_canonicalResidual_global :
    ∃ Cconst c : ℝ, 0 < Cconst ∧ 2 ≤ c ∧
      ∀ {m r : ℕ} (Cflat : CommonFlat F 3 m)
        (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
        (gU : SubSpThree F 3 m → LDF F 3 r)
        (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
        Claims.claim413PlaneSlack F ≤ ρ ^ ((1 : ℝ) / 3) →
        Cconst * RazSafra.rs97ErrorScalePlus (F := F) 3 r c < ρ →
        (∀ _ : (Fin 3 → F) → F,
          ∃ gG : LDF F 3 r,
            isPlaneRestriction (rs97PlaneSetRechartPlaneProver T r hTdeg) gG ∧
              ∀ ω : SubSpThree F 3 m, gU ω = gG) →
        ∀ b : (Fin 3 → F) → F,
          Probability.eventProb (fun ω : SubSpThree F 3 m => spErr Cflat b gU ρ ω) ≤
            Cconst * ρ ^ ((1 : ℝ) / 3) := by
  classical
  rcases spErr_bound_rechart_dim3_alphaSmall_canonicalResidual_global (F := F) with
    ⟨C0, c, hC0, hc, hbound⟩
  let Cconst := C0 + 1
  refine ⟨Cconst, c, ?_, hc, ?_⟩
  · dsimp [Cconst]
    linarith
  intro m r Cflat T hTdeg gU ρ hρ_pos hρ_le hF hslack hthreshold hstructure b
  have hC0_le : C0 ≤ Cconst := by
    dsimp [Cconst]
    linarith
  have hCconst_one : 1 ≤ Cconst := by
    dsimp [Cconst]
    linarith
  have hscale_nonneg :
      0 ≤ RazSafra.rs97ErrorScalePlus (F := F) 3 r c :=
    RazSafra.rs97ErrorScalePlus_nonneg (F := F) 3 r c
  have hthreshold_C0_rho :
      C0 * RazSafra.rs97ErrorScalePlus (F := F) 3 r c < ρ := by
    have hmul :
        C0 * RazSafra.rs97ErrorScalePlus (F := F) 3 r c ≤
          Cconst * RazSafra.rs97ErrorScalePlus (F := F) 3 r c :=
      mul_le_mul_of_nonneg_right hC0_le hscale_nonneg
    exact lt_of_le_of_lt hmul hthreshold
  have hρ_le_twothirds : ρ ≤ ρ ^ ((2 : ℝ) / 3) := by
    calc
      ρ = ρ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ ρ ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_le (by norm_num)
  have hthreshold0 :
      Claims.rsLemma46Threshold (F := F) 3 r C0 c (ρ ^ ((2 : ℝ) / 3)) :=
    lt_of_lt_of_le hthreshold_C0_rho hρ_le_twothirds
  have halphaSmall :
      RazSafra.alphaPlus (F := F) r ≤ ρ ^ ((4 : ℝ) / 3) / 4 :=
    Claims.alphaPlus_le_four_thirds_div_four_of_dim3_errorScalePlus_lt
      (F := F) (r := r) (rho := ρ) (C := Cconst) (c := c)
      hCconst_one hc hρ_pos hρ_le hthreshold
  have hfield :
      ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ ^ (2 : ℕ) / 4 := by
    have halphaPlus_sq :
        RazSafra.alphaPlus (F := F) r ≤ ρ ^ (2 : ℕ) / 4 :=
      Claims.alphaPlus_le_sq_div_four_of_dim3_errorScalePlus_lt
        (F := F) (r := r) (rho := ρ) (C := Cconst) (c := c)
        hCconst_one hc hρ_pos hρ_le hthreshold
    exact (RazSafra.alpha_le_alphaPlus (F := F) r).trans halphaPlus_sq
  have hbound0 :=
    hbound Cflat T hTdeg gU ρ hρ_pos hρ_le hF hslack halphaSmall hfield
      hthreshold0 hstructure b
  have hrpow_nonneg : 0 ≤ ρ ^ ((1 : ℝ) / 3) :=
    le_of_lt (Real.rpow_pos_of_pos hρ_pos _)
  exact hbound0.trans (mul_le_mul_of_nonneg_right hC0_le hrpow_nonneg)

/-- **Threshold-only seeded dimension-`3` rechart SP bound.**

This is the random-plane-table version used by the paper's Claim 4.16 passage.
As in the fixed-table version, the one Lemma-4.6 threshold supplies all
Claim 4.12/4.14 field budgets after increasing the absolute constant by `1`. -/
theorem spErr_bound_rechart_seeded_dim3_threshold_canonicalResidual_global :
    ∃ Cconst c : ℝ, 0 < Cconst ∧ 2 ≤ c ∧
      ∀ {Ξ : Type} [Fintype Ξ] [Nonempty Ξ]
        {m r : ℕ} (Cflat : CommonFlat F 3 m)
        (T : Ξ → RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (hTdeg : ∀ ξ : Ξ, RazSafra.RS97PlaneSetTableDegreeLE (T ξ) r)
        (gU : Ξ → SubSpThree F 3 m → LDF F 3 r)
        (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
        Claims.claim413PlaneSlack F ≤ ρ ^ ((1 : ℝ) / 3) →
        Cconst * RazSafra.rs97ErrorScalePlus (F := F) 3 r c < ρ →
        (∀ _ : (Fin 3 → F) → F,
          ∃ gG : Ξ → LDF F 3 r,
            (∀ ξ : Ξ,
              isPlaneRestriction
                (rs97PlaneSetRechartPlaneProver (T ξ) r (hTdeg ξ)) (gG ξ)) ∧
              ∀ (ξ : Ξ) (ω : SubSpThree F 3 m), gU ξ ω = gG ξ) →
        ∀ b : (Fin 3 → F) → F,
          Probability.eventProb (fun sample : Ξ × SubSpThree F 3 m =>
            spErr Cflat b (gU sample.1) ρ sample.2) ≤
            Cconst * ρ ^ ((1 : ℝ) / 3) := by
  classical
  rcases spErr_bound_rechart_seeded_dim3_alphaSmall_canonicalResidual_global
      (F := F) with
    ⟨C0, c, hC0, hc, hbound⟩
  let Cconst := C0 + 1
  refine ⟨Cconst, c, ?_, hc, ?_⟩
  · dsimp [Cconst]
    linarith
  intro Ξ hΞ hΞne m r Cflat T hTdeg gU ρ hρ_pos hρ_le hF hslack
    hthreshold hstructure b
  have hC0_le : C0 ≤ Cconst := by
    dsimp [Cconst]
    linarith
  have hCconst_one : 1 ≤ Cconst := by
    dsimp [Cconst]
    linarith
  have hscale_nonneg :
      0 ≤ RazSafra.rs97ErrorScalePlus (F := F) 3 r c :=
    RazSafra.rs97ErrorScalePlus_nonneg (F := F) 3 r c
  have hthreshold_C0_rho :
      C0 * RazSafra.rs97ErrorScalePlus (F := F) 3 r c < ρ := by
    have hmul :
        C0 * RazSafra.rs97ErrorScalePlus (F := F) 3 r c ≤
          Cconst * RazSafra.rs97ErrorScalePlus (F := F) 3 r c :=
      mul_le_mul_of_nonneg_right hC0_le hscale_nonneg
    exact lt_of_le_of_lt hmul hthreshold
  have hρ_le_twothirds : ρ ≤ ρ ^ ((2 : ℝ) / 3) := by
    calc
      ρ = ρ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ ρ ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_le (by norm_num)
  have hthreshold0 :
      Claims.rsLemma46Threshold (F := F) 3 r C0 c (ρ ^ ((2 : ℝ) / 3)) :=
    lt_of_lt_of_le hthreshold_C0_rho hρ_le_twothirds
  have halphaSmall :
      RazSafra.alphaPlus (F := F) r ≤ ρ ^ ((4 : ℝ) / 3) / 4 :=
    Claims.alphaPlus_le_four_thirds_div_four_of_dim3_errorScalePlus_lt
      (F := F) (r := r) (rho := ρ) (C := Cconst) (c := c)
      hCconst_one hc hρ_pos hρ_le hthreshold
  have hfield :
      ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ ^ (2 : ℕ) / 4 := by
    have halphaPlus_sq :
        RazSafra.alphaPlus (F := F) r ≤ ρ ^ (2 : ℕ) / 4 :=
      Claims.alphaPlus_le_sq_div_four_of_dim3_errorScalePlus_lt
        (F := F) (r := r) (rho := ρ) (C := Cconst) (c := c)
        hCconst_one hc hρ_pos hρ_le hthreshold
    exact (RazSafra.alpha_le_alphaPlus (F := F) r).trans halphaPlus_sq
  have hbound0 :=
    hbound Cflat T hTdeg gU ρ hρ_pos hρ_le hF hslack halphaSmall hfield
      hthreshold0 hstructure b
  have hrpow_nonneg : 0 ≤ ρ ^ ((1 : ℝ) / 3) :=
    le_of_lt (Real.rpow_pos_of_pos hρ_pos _)
  exact hbound0.trans (mul_le_mul_of_nonneg_right hC0_le hrpow_nonneg)

/-- **Threshold-only dimension-`3` rechart SP bound with Claim 4.13 slack absorbed.**

This is `spErr_bound_rechart_dim3_threshold_canonicalResidual_global` with the
paper-style field-size budget `7/|F| ≤ ρ^(1/3)` in place of the
expanded `claim413PlaneSlack` expression. -/
theorem spErr_bound_rechart_dim3_threshold_fieldSlack_global :
    ∃ Cconst c : ℝ, 0 < Cconst ∧ 2 ≤ c ∧
      ∀ {m r : ℕ} (Cflat : CommonFlat F 3 m)
        (T : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
        (gU : SubSpThree F 3 m → LDF F 3 r)
        (ρ : ℝ), 0 < ρ → ρ ≤ 1 →
        7 * (Fintype.card F : ℝ)⁻¹ ≤ ρ ^ ((1 : ℝ) / 3) →
        Cconst * RazSafra.rs97ErrorScalePlus (F := F) 3 r c < ρ →
        (∀ _ : (Fin 3 → F) → F,
          ∃ gG : LDF F 3 r,
            isPlaneRestriction (rs97PlaneSetRechartPlaneProver T r hTdeg) gG ∧
              ∀ ω : SubSpThree F 3 m, gU ω = gG) →
        ∀ b : (Fin 3 → F) → F,
          Probability.eventProb (fun ω : SubSpThree F 3 m => spErr Cflat b gU ρ ω) ≤
            Cconst * ρ ^ ((1 : ℝ) / 3) := by
  classical
  rcases spErr_bound_rechart_dim3_threshold_canonicalResidual_global (F := F) with
    ⟨Cconst, c, hC, hc, hbound⟩
  refine ⟨Cconst, c, hC, hc, ?_⟩
  intro m r Cflat T hTdeg gU ρ hρ_pos hρ_le hfieldSlack hthreshold hstructure b
  have hF : 0 < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hslack : Claims.claim413PlaneSlack F ≤ ρ ^ ((1 : ℝ) / 3) :=
    (Claims.claim413PlaneSlack_le_seven_inv_card (F := F)).trans hfieldSlack
  exact hbound Cflat T hTdeg gU ρ hρ_pos hρ_le hF hslack hthreshold hstructure b

/-- **Seeded threshold-only dimension-`3` rechart SP bound with Claim 4.13
slack absorbed.**

This is the random-plane-table counterpart of
`spErr_bound_rechart_dim3_threshold_fieldSlack_global`. -/
theorem spErr_bound_rechart_seeded_dim3_threshold_fieldSlack_global :
    ∃ Cconst c : ℝ, 0 < Cconst ∧ 2 ≤ c ∧
      ∀ {Ξ : Type} [Fintype Ξ] [Nonempty Ξ]
        {m r : ℕ} (Cflat : CommonFlat F 3 m)
        (T : Ξ → RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (hTdeg : ∀ ξ : Ξ, RazSafra.RS97PlaneSetTableDegreeLE (T ξ) r)
        (gU : Ξ → SubSpThree F 3 m → LDF F 3 r)
        (ρ : ℝ), 0 < ρ → ρ ≤ 1 →
        7 * (Fintype.card F : ℝ)⁻¹ ≤ ρ ^ ((1 : ℝ) / 3) →
        Cconst * RazSafra.rs97ErrorScalePlus (F := F) 3 r c < ρ →
        (∀ _ : (Fin 3 → F) → F,
          ∃ gG : Ξ → LDF F 3 r,
            (∀ ξ : Ξ,
              isPlaneRestriction
                (rs97PlaneSetRechartPlaneProver (T ξ) r (hTdeg ξ)) (gG ξ)) ∧
              ∀ (ξ : Ξ) (ω : SubSpThree F 3 m), gU ξ ω = gG ξ) →
        ∀ b : (Fin 3 → F) → F,
          Probability.eventProb (fun sample : Ξ × SubSpThree F 3 m =>
            spErr Cflat b (gU sample.1) ρ sample.2) ≤
            Cconst * ρ ^ ((1 : ℝ) / 3) := by
  classical
  rcases spErr_bound_rechart_seeded_dim3_threshold_canonicalResidual_global
      (F := F) with
    ⟨Cconst, c, hC, hc, hbound⟩
  refine ⟨Cconst, c, hC, hc, ?_⟩
  intro Ξ hΞ hΞne m r Cflat T hTdeg gU ρ hρ_pos hρ_le hfieldSlack
    hthreshold hstructure b
  have hF : 0 < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hslack : Claims.claim413PlaneSlack F ≤ ρ ^ ((1 : ℝ) / 3) :=
    (Claims.claim413PlaneSlack_le_seven_inv_card (F := F)).trans hfieldSlack
  exact hbound Cflat T hTdeg gU ρ hρ_pos hρ_le hF hslack hthreshold hstructure b

end

end SubspaceVsPoint
end
end PCP.DFKRS
