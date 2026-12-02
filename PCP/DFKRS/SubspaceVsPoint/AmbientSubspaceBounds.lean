import PCP.DFKRS.SubspaceVsPoint.RechartedPlaneBounds

/-!
# Error bounds for the recharted subspace test
-/

namespace PCP.DFKRS.SubspaceVsPoint

open scoped BigOperators

noncomputable section

universe u

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]

/--
All-dimensional structured rechart SP bound, with the `Err₂` contribution
supplied as the paper §4.2 union-bound input. This applies the
all-dimensional raw/base-point Claim 4.12 bound above at the SP level.

The prover is not arbitrary: it is the raw recharting of an
`RS97PlaneSet` table, matching the paper's geometric plane assignment.
-/
theorem spErr_bound_rechartAllDim_threshold_lineConditioned (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ Cconst c : ℝ, 0 < Cconst ∧ 2 ≤ c ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ {m r : ℕ} (Cflat : CommonFlat F (n + 1) m)
        (a : (Fin (n + 1) → F) → F)
        (T : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
        (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
        (gU : SubSpThree F (n + 1) m → LDF F (n + 1) r)
        (ρ : ℝ), 0 < ρ → ρ ≤ 1 →
        Cconst * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < ρ →
        2 / (Fintype.card F : ℝ) ≤ ρ ^ ((1 : ℝ) / 3) →
        Probability.eventProb (fun ω : SubSpThree F (n + 1) m =>
          spErr2 Cflat a (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) gU ρ ω) ≤ ρ →
        Probability.eventProb (fun ω : SubSpThree F (n + 1) m => spErr Cflat a gU ρ ω) ≤
          Cconst * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := by
  classical
  rcases rawPlane_spErr1plane_rechartAllDim_cubic_fromLemma46_threshold_lineConditioned_absorbed (hHigh := hHigh)
      (F := F) with
    ⟨C0, c, hC0, hc, h12⟩
  let Cout := C0 + 1
  refine ⟨Cout, c, ?_, hc, ?_⟩
  · dsimp [Cout]
    linarith
  intro n hn m r Cflat a T hTdeg gU ρ hρ_pos hρ_le hthreshold hrawLoss h2
  let prv : PlaneProver F (n + 1) r := rs97PlaneSetRechartPlaneProverAllDim T r hTdeg
  have hC0_le_Cout : C0 ≤ Cout := by
    dsimp [Cout]
    linarith
  have hscale_nonneg :
      0 ≤ RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c :=
    RazSafra.rs97ErrorScalePlus_nonneg (F := F) (n + 1) r c
  have hthreshold0 :
      C0 * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < ρ := by
    have hmul :
        C0 * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c ≤
          Cout * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c :=
      mul_le_mul_of_nonneg_right hC0_le_Cout hscale_nonneg
    exact lt_of_le_of_lt hmul hthreshold
  have hplane :
      Probability.eventProb (fun P₀ : Plane F (n + 1) =>
          spErr1plane (n + 1) r a prv ρ P₀) ≤
        C0 * ρ ^ ((1 : ℝ) / 3) := by
    simpa [prv] using
      h12 n hn a T r ρ hTdeg hthreshold0 hρ_pos hρ_le hrawLoss
  have hsp :=
    spErr_bound_from_planeErr1_bound Cflat a prv gU hρ_pos hρ_le hplane h2
  dsimp [Cout]
  exact hsp

/--
All-dimensional structured rechart SP bound with the `Err₂` union bound
derived from the paper §4.2 counting inputs.  The only nontrivial inputs are
the explicit permissible-list data and the per-encoding `Err₃` bound.
-/
theorem spErr_bound_rechartAllDim_threshold_lineConditioned_dischargedH2 (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ Cconst c : ℝ, 0 < Cconst ∧ 2 ≤ c ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ {m r : ℕ} (Cflat : CommonFlat F (n + 1) m)
        (a : (Fin (n + 1) → F) → F)
        (T : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
        (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
        (gU : SubSpThree F (n + 1) m → LDF F (n + 1) r)
        (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
        Cconst * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < ρ →
        2 / (Fintype.card F : ℝ) ≤ ρ ^ ((1 : ℝ) / 3) →
        ∀ Per : Finset (LDF F (n + 1) r),
          (∀ ω : SubSpThree F (n + 1) m,
            ((rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) (spPlane Cflat ω)).eval
                (fun _ : Fin 2 => 0) =
              (gU ω).eval (subSpThreePt Cflat ω 0)) →
          (∀ f : LDF F (n + 1) r, ρ ≤ ldfPointAgreementFraction a f → f ∈ Per) →
          (∀ p ∈ Per, ∀ q ∈ Per, p ≠ q → p.poly ≠ q.poly) →
          (∀ p ∈ Per, ρ ≤ ldfPointAgreementFraction a p) →
          ((Per.card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ →
          (∀ f : ↥Per,
            Probability.eventProb (fun ω : SubSpThree F (n + 1) m =>
              Err3SP Cflat (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) gU
                (f : LDF F (n + 1) r) ω) ≤ (r : ℝ) / (Fintype.card F : ℝ)) →
          2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ 2 →
          Probability.eventProb (fun ω : SubSpThree F (n + 1) m => spErr Cflat a gU ρ ω) ≤
            Cconst * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := by
  classical
  rcases spErr_bound_rechartAllDim_threshold_lineConditioned (hHigh := hHigh) (F := F) with
    ⟨Cconst, c, hC, hc, hbound⟩
  refine ⟨Cconst, c, hC, hc, ?_⟩
  intro n hn m r Cflat a T hTdeg gU ρ hρ_pos hρ_le hF hthreshold hrawLoss
    Per hbase hPer_mem h_distinct h_perm h_gap_count hErr3 h_gap
  exact hbound n hn Cflat a T hTdeg gU ρ hρ_pos hρ_le hthreshold hrawLoss
    (spErr2_eventProb_le Cflat a
      (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) gU hρ_pos hF Per
      hbase hPer_mem h_distinct h_perm h_gap_count hErr3 h_gap)

/--
All-dimensional structured rechart SP bound with the base identity and
per-`Err₃` Schwartz-Zippel bound derived from a single ambient LDF `gG`.
The remaining finite list/counting inputs are exactly the Claim 4.14 data.
-/
theorem spErr_bound_rechartAllDim_threshold_lineConditioned_hErr3discharged (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ Cconst c : ℝ, 0 < Cconst ∧ 2 ≤ c ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ {m r : ℕ} (Cflat : CommonFlat F (n + 1) m)
        (a : (Fin (n + 1) → F) → F)
        (T : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
        (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
        (gU : SubSpThree F (n + 1) m → LDF F (n + 1) r)
        (gG : LDF F (n + 1) r)
        (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
        Cconst * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < ρ →
        2 / (Fintype.card F : ℝ) ≤ ρ ^ ((1 : ℝ) / 3) →
        isPlaneRestriction (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) gG →
        (∀ ω : SubSpThree F (n + 1) m, gU ω = gG) →
        ∀ Per : Finset (LDF F (n + 1) r),
          (∀ f : LDF F (n + 1) r, ρ ≤ ldfPointAgreementFraction a f → f ∈ Per) →
          (∀ p ∈ Per, ∀ q ∈ Per, p ≠ q → p.poly ≠ q.poly) →
          (∀ p ∈ Per, ρ ≤ ldfPointAgreementFraction a p) →
          ((Per.card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ →
          2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ 2 →
          Probability.eventProb (fun ω : SubSpThree F (n + 1) m => spErr Cflat a gU ρ ω) ≤
            Cconst * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := by
  classical
  rcases spErr_bound_rechartAllDim_threshold_lineConditioned_dischargedH2 (hHigh := hHigh)
      (F := F) with
    ⟨Cconst, c, hC, hc, hbound⟩
  refine ⟨Cconst, c, hC, hc, ?_⟩
  intro n hn m r Cflat a T hTdeg gU gG ρ hρ_pos hρ_le hF hthreshold hrawLoss
    hprv hgU Per hPer_mem h_distinct h_perm h_gap_count h_gap
  exact hbound n hn Cflat a T hTdeg gU ρ hρ_pos hρ_le hF hthreshold hrawLoss
    Per
    (spBase_of_structure Cflat
      (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) gU gG hprv hgU)
    hPer_mem h_distinct h_perm h_gap_count
    (fun f => Err3SP_eventProb_le Cflat
      (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) gU gG hprv hgU
      (f : LDF F (n + 1) r))
    h_gap

/--
All-dimensional structured rechart SP bound for a **subspace-indexed** active
prover `G`. This is the paper's shape of the `Err₂`/`Err₃` part of
§4.2: the active LDF depends on the sampled subspace `V = ω.1`, and the
per-`Err₃` Schwartz-Zippel bound is proved internally by
`Err3SP_eventProb_le_subspaceProver`.

The remaining finite-list inputs are exactly the Claim 4.14 permissible-list
data and the arithmetic regime gap.
-/
theorem spErr_bound_rechartAllDim_threshold_lineConditioned_subspaceProver (hHigh : RazSafra.HighDimPlanePairEstimate.{u}) :
    ∃ Cconst c : ℝ, 0 < Cconst ∧ 2 ≤ c ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ {m r : ℕ} (Cflat : CommonFlat F (n + 1) m)
        (a : (Fin (n + 1) → F) → F)
        (T : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
        (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
        (G : SubSpRand F (n + 1) → LDF F (n + 1) r)
        (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
        Cconst * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < ρ →
        2 / (Fintype.card F : ℝ) ≤ ρ ^ ((1 : ℝ) / 3) →
        ∀ Per : Finset (LDF F (n + 1) r),
          (∀ ω : SubSpThree F (n + 1) m,
            ((rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) (spPlane Cflat ω)).eval
                (fun _ : Fin 2 => 0) =
              (G ω.1).eval (subSpThreePt Cflat ω 0)) →
          (∀ f : LDF F (n + 1) r, ρ ≤ ldfPointAgreementFraction a f → f ∈ Per) →
          (∀ p ∈ Per, ∀ q ∈ Per, p ≠ q → p.poly ≠ q.poly) →
          (∀ p ∈ Per, ρ ≤ ldfPointAgreementFraction a p) →
          ((Per.card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ →
          2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ 2 →
          Probability.eventProb (fun ω : SubSpThree F (n + 1) m =>
            spErr Cflat a (fun ω : SubSpThree F (n + 1) m => G ω.1) ρ ω) ≤
            Cconst * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := by
  classical
  rcases spErr_bound_rechartAllDim_threshold_lineConditioned (hHigh := hHigh) (F := F) with
    ⟨Cconst, c, hC, hc, hbound⟩
  refine ⟨Cconst, c, hC, hc, ?_⟩
  intro n hn m r Cflat a T hTdeg G ρ hρ_pos hρ_le hF hthreshold hrawLoss
    Per hbase hPer_mem h_distinct h_perm h_gap_count h_gap
  exact hbound n hn Cflat a T hTdeg
    (fun ω : SubSpThree F (n + 1) m => G ω.1) ρ hρ_pos hρ_le hthreshold hrawLoss
    (spErr2_eventProb_le_subspaceProver Cflat a
      (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) G hρ_pos hF Per
      hbase hPer_mem h_distinct h_perm h_gap_count h_gap)

end

end PCP.DFKRS.SubspaceVsPoint
