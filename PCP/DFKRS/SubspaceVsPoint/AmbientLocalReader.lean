import PCP.DFKRS.SubspaceVsPoint.AmbientSubspaceBounds
import PCP.DFKRS.SubspaceVsPoint.ConcreteLocalReader

/-!
# Bounds for local readers with randomized containing subspaces
-/

namespace PCP.DFKRS.SubspaceVsPoint

open scoped BigOperators

noncomputable section

universe u

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

local instance {d : ℕ} : DecidableEq (Plane F d) := Classical.decEq _

/--
Claim 4.12 of [DFKRS] for the random plane assignment `rs97PlaneSetLine420Table`.

There are constants `Cconst > 0` and `c ≥ 2` such that, in dimension `n + 1 ≥ 3`, whenever
`Cconst · rs97ErrorScalePlus (n + 1) r c < ρ ≤ 1`, the probability over a seed, a fiber
choice and a Raz–Safra plane-point sample of the event `rs97SpErr1PlanePointTable` is at most
`Cconst · ρ^(1/3)`. Conditioned on the seed and the fiber choice the table is a fixed table of
degree at most `r`, so the fixed-table bound
`rs97SpErr1PlanePointTable_cubic_fromLemma46_threshold_lineConditioned` applies.
-/
theorem rs97SpErr1PlanePointTable_line420_randomFiberChoice_cubic_fromLemma46_threshold_lineConditioned
    (hHigh : RazSafra.HighDimPlanePairEstimate.{0})
    : ∃ Cconst : ℝ, 0 < Cconst ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      ∀ {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ],
      ∀ (n : ℕ), 2 ≤ n →
      ∀ {m r : ℕ} (Cflat : CommonFlat F (n + 1) m)
        (a : (Fin (n + 1) → F) → F)
        (G : Ξ → SubSpRand F (n + 1) → LDF F (m + 3) r)
        (ρ : ℝ),
        Cconst * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r 4 < ρ →
        0 < ρ →
        ρ ≤ 1 →
        Probability.eventProb
            (fun sample :
              (Ξ × rs97PlaneSetFiberChoice (F := F) Cflat) ×
                (RazSafra.RS97PlaneSet F (n + 1) × (Fin 2 → F)) =>
              rs97SpErr1PlanePointTable (n + 1) r a
                (rs97PlaneSetLine420Table Cflat sample.1.2 (G sample.1.1))
                ρ sample.2) ≤
          Cconst * ρ ^ ((1 : ℝ) / 3) := by
  classical
  rcases rs97SpErr1PlanePointTable_cubic_fromLemma46_threshold_lineConditioned (hHigh := hHigh) with
    ⟨Cconst, hCconst, hfixed⟩
  refine ⟨Cconst, hCconst, ?_⟩
  intro F _ _ _ Ξ hΞ hΞne n hn m r Cflat a G ρ hthreshold hρ_pos hρ_le
  have hfixed := @hfixed F _ _ _
  have : Nonempty (rs97PlaneSetFiberChoice (F := F) Cflat) := by
    infer_instance
  refine Probability.eventProb_prod_le_of_right_fiber_bound
    (A := Ξ × rs97PlaneSetFiberChoice (F := F) Cflat)
    (B := RazSafra.RS97PlaneSet F (n + 1) × (Fin 2 → F))
    (E := fun sample :
      (Ξ × rs97PlaneSetFiberChoice (F := F) Cflat) ×
        (RazSafra.RS97PlaneSet F (n + 1) × (Fin 2 → F)) =>
      rs97SpErr1PlanePointTable (n + 1) r a
        (rs97PlaneSetLine420Table Cflat sample.1.2 (G sample.1.1))
        ρ sample.2) ?_
  intro seed
  exact hfixed n hn a
    (rs97PlaneSetLine420Table Cflat seed.2 (G seed.1)) r ρ
    (rs97PlaneSetLine420Table_degreeLE Cflat seed.2 (G seed.1))
    hthreshold hρ_pos hρ_le

/--
Claim 4.12 of [DFKRS] for a random fiber choice, over independent raw plane-points: with the
constants and hypotheses of
`rs97SpErr1PlanePointTable_line420_randomFiberChoice_cubic_fromLemma46_threshold_lineConditioned`,
the local `Err₁` event, evaluated through the quotient map `rawIndepPlanePointToRS97AllDim`, has
probability at most `Cconst · ρ^(1/3)`.
-/
theorem rs97Line420_spErr1planeAtLocal_rawIndepPullback_randomFiberChoice_cubic_fromLemma46_threshold_lineConditioned
    (hHigh : RazSafra.HighDimPlanePairEstimate.{0})
    : ∃ Cconst : ℝ, 0 < Cconst ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      ∀ {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ],
      ∀ (n : ℕ), 2 ≤ n →
      ∀ {m r : ℕ} (Cflat : CommonFlat F (n + 1) m)
        (a : (Fin (n + 1) → F) → F)
        (G : Ξ → SubSpRand F (n + 1) → LDF F (m + 3) r)
        (ρ : ℝ),
        Cconst * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r 4 < ρ →
        0 < ρ →
        ρ ≤ 1 →
        Probability.eventProb
            (fun sample :
              (Ξ × rs97PlaneSetFiberChoice (F := F) Cflat) ×
                RawIndepPlanePointSampleAllDim (F := F) (n + 1) =>
              let planePoint := rawIndepPlanePointToRS97AllDim sample.2
              spErr1planeAtLocal (n + 1) r a ρ
                (rs97PlaneSetRawChart (F := F) planePoint.1)
                (spPlaneSamplePlaneLDF (F := F) Cflat (G sample.1.1)
                  (sample.1.2 planePoint.1).1)
                planePoint.2) ≤
          Cconst * ρ ^ ((1 : ℝ) / 3) := by
  classical
  rcases
      rs97SpErr1PlanePointTable_line420_randomFiberChoice_cubic_fromLemma46_threshold_lineConditioned (hHigh := hHigh) with
    ⟨Cconst, hCconst, hgeom⟩
  refine ⟨Cconst, hCconst, ?_⟩
  intro F _ _ _ Ξ hΞ hΞne n hn m r Cflat a G ρ hthreshold hρ_pos hρ_le
  have hgeom := @hgeom F _ _ _
  let : Nonempty (RazSafra.RS97PlaneSet F (n + 1)) :=
    RazSafra.RS97PlaneSet.nonempty_dimGe3 (F := F) hn
  have htable :=
    hgeom (Ξ := Ξ) n hn Cflat a G ρ hthreshold hρ_pos hρ_le
  have htable_local :
      Probability.eventProb
          (fun sample :
            (Ξ × rs97PlaneSetFiberChoice (F := F) Cflat) ×
              (RazSafra.RS97PlaneSet F (n + 1) × (Fin 2 → F)) =>
            rs97SpErr1PlanePointTable (n + 1) r a
              (rs97PlaneSetLine420Table Cflat sample.1.2 (G sample.1.1))
              ρ sample.2) =
        Probability.eventProb
          (fun sample :
            (Ξ × rs97PlaneSetFiberChoice (F := F) Cflat) ×
              (RazSafra.RS97PlaneSet F (n + 1) × (Fin 2 → F)) =>
            spErr1planeAtLocal (n + 1) r a ρ
              (rs97PlaneSetRawChart (F := F) sample.2.1)
              (spPlaneSamplePlaneLDF (F := F) Cflat (G sample.1.1)
                (sample.1.2 sample.2.1).1)
              sample.2.2) := by
    refine Probability.eventProb_equiv (Equiv.refl _) _ _ ?_
    intro sample
    exact rs97SpErr1PlanePointTable_line420_iff_spErr1planeAtLocal
      Cflat sample.1.2 (G sample.1.1) a ρ sample.2
  rw [htable_local] at htable
  have hpull :=
    rs97Line420_spErr1planeAtLocal_seeded_rawIndepPullback_eventProb_eq
      Cflat G a ρ
  rw [hpull]
  exact htable

/--
Claim 4.12 of [DFKRS] for a random fiber choice, over all raw plane-points `Plane × F²`: with
the constants and hypotheses of
`rs97SpErr1PlanePointTable_line420_randomFiberChoice_cubic_fromLemma46_threshold_lineConditioned`,
the event `rs97Line420RawPlanePointPullbackErr1Local` has probability at most
`Cconst · ρ^(1/3)`.
-/
theorem rs97Line420RawPlanePointPullbackErr1Local_randomFiberChoice_cubic_fromLemma46_threshold_lineConditioned
    (hHigh : RazSafra.HighDimPlanePairEstimate.{0})
    : ∃ Cconst c : ℝ, 0 < Cconst ∧ 2 ≤ c ∧
      ∀ {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ],
      ∀ (n : ℕ), 2 ≤ n →
      ∀ {m r : ℕ} (Cflat : CommonFlat F (n + 1) m)
        (a : (Fin (n + 1) → F) → F)
        (G : Ξ → SubSpRand F (n + 1) → LDF F (m + 3) r)
        (ρ : ℝ),
        Cconst * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < ρ →
        0 < ρ →
        ρ ≤ 1 →
        Probability.eventProb
            (fun sample :
              (Ξ × rs97PlaneSetFiberChoice (F := F) Cflat) ×
                (Plane F (n + 1) × (Fin 2 → F)) =>
              rs97Line420RawPlanePointPullbackErr1Local Cflat sample.1.2
                (G sample.1.1) a ρ sample.2) ≤
          Cconst * ρ ^ ((1 : ℝ) / 3) := by
  classical
  rcases
      rs97Line420_spErr1planeAtLocal_rawIndepPullback_randomFiberChoice_cubic_fromLemma46_threshold_lineConditioned (hHigh := hHigh) with
    ⟨Cconst, hCconst, hrawIndep⟩
  have hrawIndep := @hrawIndep F _ _ _
  refine ⟨Cconst, 4, hCconst, by norm_num, ?_⟩
  intro Ξ hΞ hΞne n hn m r Cflat a G ρ hthreshold hρ_pos hρ_le
  have hraw :
      Probability.eventProb
          (fun sample :
            (Ξ × rs97PlaneSetFiberChoice (F := F) Cflat) ×
              RawIndepPlanePointSampleAllDim (F := F) (n + 1) =>
            let planePoint := rawIndepPlanePointToRS97AllDim sample.2
            spErr1planeAtLocal (n + 1) r a ρ
              (rs97PlaneSetRawChart (F := F) planePoint.1)
              (spPlaneSamplePlaneLDF (F := F) Cflat (G sample.1.1)
                (sample.1.2 planePoint.1).1)
              planePoint.2) ≤
        Cconst * ρ ^ ((1 : ℝ) / 3) :=
    hrawIndep n hn Cflat a G ρ hthreshold hρ_pos hρ_le
  have hplane_le_raw :
      Probability.eventProb
          (fun sample :
            (Ξ × rs97PlaneSetFiberChoice (F := F) Cflat) ×
              (Plane F (n + 1) × (Fin 2 → F)) =>
            rs97Line420RawPlanePointPullbackErr1Local Cflat sample.1.2
              (G sample.1.1) a ρ sample.2) ≤
        Probability.eventProb
          (fun sample :
            (Ξ × rs97PlaneSetFiberChoice (F := F) Cflat) ×
              RawIndepPlanePointSampleAllDim (F := F) (n + 1) =>
            let planePoint := rawIndepPlanePointToRS97AllDim sample.2
            spErr1planeAtLocal (n + 1) r a ρ
              (rs97PlaneSetRawChart (F := F) planePoint.1)
              (spPlaneSamplePlaneLDF (F := F) Cflat (G sample.1.1)
                (sample.1.2 planePoint.1).1)
              planePoint.2) := by
    rw [Probability.eventProb_prod_eq_avg_right, Probability.eventProb_prod_eq_avg_right]
    refine Probability.avg_le_avg' ?_
    intro seed
    exact rs97Line420RawPlanePointPullbackErr1Local_eventProb_le_rawIndepPullback
      Cflat seed.2 (G seed.1) a ρ
  exact hplane_le_raw.trans hraw

/--
The bound on `Pr[Err₁]` in the proof of Claim 4.16 of [DFKRS], for the random plane assignment
`g^P := g^U|_P` given by a random fiber choice. There are constants `Cconst > 0` and `c ≥ 2`
such that, in dimension `n + 1 ≥ 3` and for `Cconst · rs97ErrorScalePlus (n + 1) r c < ρ ≤ 1`,
the probability over a seed, a fiber choice and a uniform raw plane of `spErr1plane` for the
induced plane prover is at most `Cconst · ρ^(1/3) + 1 / |F|`. The term `1 / |F|` is the loss
from degenerate raw planes.
-/
theorem seeded_jointRandomFiberChoice_spErr1plane_eventProb_le_cubic_add_inv_card_fromLemma46_threshold_lineConditioned
    (hHigh : RazSafra.HighDimPlanePairEstimate.{0})
    : ∃ Cconst : ℝ, 0 < Cconst ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      ∀ {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ],
      ∀ (n : ℕ), 2 ≤ n →
      ∀ {m r : ℕ} (Cflat : CommonFlat F (n + 1) m)
        (a : (Fin (n + 1) → F) → F)
        (G : Ξ → SubSpRand F (n + 1) → LDF F (m + 3) r)
        (ρ : ℝ),
        Cconst * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r 4 < ρ →
        0 < ρ →
        ρ ≤ 1 →
        Probability.eventProb
            (fun sample : Ξ ×
                (spPlaneFiberChoice (F := F) Cflat × Plane F (n + 1)) =>
              spErr1plane (n + 1) r a
                (planeProverOfSubspaceChartChoice Cflat
                  (planeSubspaceChartChoiceOfFiberChoice (F := F) Cflat sample.2.1)
                  (G sample.1))
                ρ sample.2.2) ≤
          Cconst * ρ ^ ((1 : ℝ) / 3) +
            1 / (Fintype.card F : ℝ) := by
  classical
  rcases
      rs97Line420_spErr1planeAtLocal_rawIndepPullback_randomFiberChoice_cubic_fromLemma46_threshold_lineConditioned (hHigh := hHigh) with
    ⟨Cconst, hCconst, hraw⟩
  refine ⟨Cconst, hCconst, ?_⟩
  intro F _ _ _ Ξ hΞ hΞne n hn m r Cflat a G ρ hthreshold hρ_pos hρ_le
  have hraw := @hraw F _ _ _
  let : Nonempty (RazSafra.RS97PlaneSet F (n + 1)) :=
    RazSafra.RS97PlaneSet.nonempty_dimGe3 (F := F) hn
  have hd : 3 ≤ n + 1 := Nat.succ_le_succ hn
  have htransport :=
    seeded_jointRandomFiberChoice_spErr1plane_eventProb_le_rawIndepRS97_add_inv_card_allDim
      (F := F) (Ξ := Ξ) (hd := hd) Cflat a G ρ
  have hraw_bound :
      Probability.eventProb (seededRawIndepPlanePointRS97FiberChoiceErr1At Cflat a G ρ) ≤
        Cconst * ρ ^ ((1 : ℝ) / 3) := by
    change
      Probability.eventProb
          (fun sample :
            (Ξ × rs97PlaneSetFiberChoice (F := F) Cflat) ×
              RawIndepPlanePointSampleAllDim (F := F) (n + 1) =>
            rawIndepPlanePointRS97FiberChoiceErr1At Cflat a (G sample.1.1) ρ
              (sample.1.2, sample.2))
        ≤
      Cconst * ρ ^ ((1 : ℝ) / 3)
    exact hraw (Ξ := Ξ) n hn Cflat a G ρ hthreshold hρ_pos hρ_le
  exact htransport.trans (add_le_add hraw_bound le_rfl)

/-- Claim 4.16 for arbitrary active chart LDFs, with the plane table given by a Raz–Safra
table `T` of degree at most `r`. There are `Cconst > 0` and `c ≥ 2` such that, in dimension
`n + 1 ≥ 3`, under the hypotheses on `ρ` and on the finite set `Per` of permissible LDFs,
and assuming that the plane prover `rs97PlaneSetRechartPlaneProverAllDim T` agrees with `G ω.1`
at the test point of every sample `ω`, the chart error has probability at most
`Cconst · ρ^(1/3) + claim413PlaneSlack`. -/
theorem spChartErr_bound_rechartAllDim_threshold_lineConditioned_chartProver (hHigh : RazSafra.HighDimPlanePairEstimate.{0}) :
    ∃ Cconst c : ℝ, 0 < Cconst ∧ 2 ≤ c ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ {m r : ℕ} (Cflat : CommonFlat F (n + 1) m)
        (a : (Fin (n + 1) → F) → F)
        (T : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
        (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
        (G : SubSpRand F (n + 1) → LDF F (m + 3) r)
        (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
        Cconst * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < ρ →
        2 / (Fintype.card F : ℝ) ≤ ρ ^ ((1 : ℝ) / 3) →
        ∀ Per : Finset (LDF F (n + 1) r),
          (∀ ω : SubSpThree F (n + 1) m,
            ((rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) (spPlane Cflat ω)).eval
                (fun _ : Fin 2 => 0) =
              (G ω.1).eval (subSpThreeParam ω 0)) →
          (∀ f : LDF F (n + 1) r, ρ ≤ ldfPointAgreementFraction a f → f ∈ Per) →
          (∀ p ∈ Per, ∀ q ∈ Per, p ≠ q → p.poly ≠ q.poly) →
          (∀ p ∈ Per, ρ ≤ ldfPointAgreementFraction a p) →
          ((Per.card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ →
          2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ 2 →
          Probability.eventProb (fun ω : SubSpThree F (n + 1) m => spChartErr Cflat a G ρ ω) ≤
            Cconst * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := by
  classical
  rcases rawPlane_spErr1plane_rechartAllDim_cubic_fromLemma46_threshold_lineConditioned_absorbed (hHigh := hHigh)
      (F := F) with
    ⟨C0, c, hC0, hc, h12⟩
  let Cout := C0 + 1
  refine ⟨Cout, c, ?_, hc, ?_⟩
  · dsimp [Cout]
    linarith
  intro n hn m r Cflat a T hTdeg G ρ hρ_pos hρ_le hF hthreshold hrawLoss
    Per hbase hPer_mem h_distinct h_perm h_gap_count h_gap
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
  have h2 :
      Probability.eventProb (fun ω : SubSpThree F (n + 1) m =>
          spChartErr2 Cflat a prv G ρ ω) ≤ ρ :=
    spChartErr2_eventProb_le_chartProver Cflat a prv G hρ_pos hF Per
      hbase hPer_mem h_distinct h_perm h_gap_count h_gap
  have hsp :=
    spChartErr_bound_from_planeErr1_bound Cflat a prv G hρ_pos hρ_le hplane h2
  dsimp [Cout]
  exact hsp

/--
Seeded form of `spChartErr_bound_rechartAllDim_threshold_lineConditioned_chartProver`. The seed
may choose the Raz–Safra plane table and the active chart family; the proof combines the
plane-level Claim 4.12 bound for random Raz–Safra tables with the seeded `Err₂` union bound
`spChartErr2_seeded_eventProb_le_chartProver`.
-/
theorem spChartErr_seeded_bound_rechartAllDim_threshold_lineConditioned_chartProver
    (hHigh : RazSafra.HighDimPlanePairEstimate.{0})
    : ∃ Cconst c : ℝ, 0 < Cconst ∧ 2 ≤ c ∧
      ∀ {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ],
      ∀ (n : ℕ), 2 ≤ n →
      ∀ {m r : ℕ} (Cflat : CommonFlat F (n + 1) m)
        (a : (Fin (n + 1) → F) → F)
        (T : Ξ → RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
        (hTdeg : ∀ ξ : Ξ, RazSafra.RS97PlaneSetTableDegreeLE (T ξ) r)
        (G : Ξ → SubSpRand F (n + 1) → LDF F (m + 3) r)
        (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
        Cconst * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < ρ →
        2 / (Fintype.card F : ℝ) ≤ ρ ^ ((1 : ℝ) / 3) →
        ∀ Per : Ξ → Finset (LDF F (n + 1) r),
          (∀ (ξ : Ξ) (ω : SubSpThree F (n + 1) m),
            ((rs97PlaneSetRechartPlaneProverAllDim (T ξ) r (hTdeg ξ))
                (spPlane Cflat ω)).eval (fun _ : Fin 2 => 0) =
              (G ξ ω.1).eval (subSpThreeParam ω 0)) →
          (∀ (ξ : Ξ) (f : LDF F (n + 1) r),
            ρ ≤ ldfPointAgreementFraction a f → f ∈ Per ξ) →
          (∀ (ξ : Ξ) (p : LDF F (n + 1) r), p ∈ Per ξ →
            ∀ q ∈ Per ξ, p ≠ q → p.poly ≠ q.poly) →
          (∀ (ξ : Ξ) (p : LDF F (n + 1) r), p ∈ Per ξ →
            ρ ≤ ldfPointAgreementFraction a p) →
          (∀ ξ : Ξ,
            (((Per ξ).card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ) →
          2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ 2 →
          Probability.eventProb (fun sample : Ξ × SubSpThree F (n + 1) m =>
            spChartErr Cflat a (G sample.1) ρ sample.2) ≤
              Cconst * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := by
  classical
  rcases
    rawPlane_spErr1plane_rechartAllDim_randomTable_cubic_fromLemma46_threshold_lineConditioned_absorbed (hHigh := hHigh)
      (F := F) with
    ⟨C0, c, hC0, hc, h12⟩
  let Cout := C0 + 1
  refine ⟨Cout, c, ?_, hc, ?_⟩
  · dsimp [Cout]
    linarith
  intro Ξ hΞ hΞne n hn m r Cflat a T hTdeg G ρ hρ_pos hρ_le hF hthreshold hrawLoss
    Per hbase hPer_mem h_distinct h_perm h_gap_count h_gap
  let prv : Ξ → PlaneProver F (n + 1) r := fun ξ =>
    rs97PlaneSetRechartPlaneProverAllDim (T ξ) r (hTdeg ξ)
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
      Probability.eventProb (fun sample : Ξ × Plane F (n + 1) =>
          spErr1plane (n + 1) r a (prv sample.1) ρ sample.2) ≤
        C0 * ρ ^ ((1 : ℝ) / 3) := by
    exact h12 n hn a T r ρ hTdeg hthreshold0 hρ_pos hρ_le hrawLoss
  have h2 :
      Probability.eventProb (fun sample : Ξ × SubSpThree F (n + 1) m =>
          spChartErr2 Cflat a (prv sample.1) (G sample.1) ρ sample.2) ≤ ρ :=
    spChartErr2_seeded_eventProb_le_chartProver Cflat a prv G hρ_pos hF Per
      (by
        intro ξ ω
        exact hbase ξ ω)
      hPer_mem h_distinct h_perm h_gap_count h_gap
  have hsp :=
    spChartErr_seeded_bound_from_planeErr1_bound Cflat a prv G hρ_pos hρ_le hplane h2
  dsimp [Cout]
  exact hsp

end

end PCP.DFKRS.SubspaceVsPoint
