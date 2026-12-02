import PCP.DFKRS.SubspaceVsPoint.AmbientLocalReader
import PCP.DFKRS.SubspaceVsPoint.Lemma42

/-!
# Conditional all-dimensional subspace-versus-point reader soundness
-/

namespace PCP.DFKRS.SubspaceVsPoint

open scoped BigOperators

noncomputable section

universe u

local instance {F : Type} [DecidableEq F] {d : ℕ} :
    DecidableEq (Plane F d) := Classical.decEq _

/-- Lemma 4.2 for seeded active-chart provers (proof of
`concreteSPLemma42AllDimThresholdSeededActiveChartCanonicalSoundness`). -/
theorem lemma42_allDim_thresholdSeededActiveChartCanonicalSoundness_uniform
    (hHigh : RazSafra.HighDimPlanePairEstimate.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      concreteSPLemma42AllDimThresholdSeededActiveChartCanonicalSoundnessWithConstants F C 4 := by
  classical
  rcases
      seeded_jointRandomFiberChoice_spErr1plane_eventProb_le_cubic_add_inv_card_fromLemma46_threshold_lineConditioned (hHigh := hHigh) with
    ⟨C0, hC0, hline420⟩
  let C := C0 + 2

  have hC : 0 < C := by
    dsimp [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro F _ _ _
  refine ⟨hC, by norm_num, ?_⟩
  intro Ξ hΞ hΞne n hn m r Cflat a G ρ hρ_pos hρ_le hF hthreshold hrawLoss hfield
  have hline420 := @hline420 F _ _ _
  have hC0_le_C : C0 ≤ C := by
    dsimp [C]
    linarith
  have hscale_nonneg :
      0 ≤ RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r 4 :=
    RazSafra.rs97ErrorScalePlus_nonneg (F := F) (n + 1) r 4
  have hthreshold0 :
      C0 * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r 4 < ρ := by
    have hmul :
        C0 * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r 4 ≤
          C * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r 4 :=
      mul_le_mul_of_nonneg_right hC0_le_C hscale_nonneg
    exact lt_of_le_of_lt hmul hthreshold
  have hjoint_add :
      Probability.eventProb
          (fun sample : Ξ ×
              (spPlaneFiberChoice (F := F) Cflat × Plane F (n + 1)) =>
            spErr1plane (n + 1) r a
              (planeProverOfSubspaceChartChoice Cflat
                (planeSubspaceChartChoiceOfFiberChoice (F := F) Cflat sample.2.1)
                (G sample.1))
              ρ sample.2.2) ≤
        C0 * ρ ^ ((1 : ℝ) / 3) + 1 / (Fintype.card F : ℝ) :=
    hline420 (Ξ := Ξ) n hn Cflat a G ρ hthreshold0 hρ_pos hρ_le
  have hjoint :
      Probability.eventProb
          (fun sample : Ξ ×
              (spPlaneFiberChoice (F := F) Cflat × Plane F (n + 1)) =>
            spErr1plane (n + 1) r a
              (planeProverOfSubspaceChartChoice Cflat
                (planeSubspaceChartChoiceOfFiberChoice (F := F) Cflat sample.2.1)
                (G sample.1))
              ρ sample.2.2) ≤
        (C0 + 1) * ρ ^ ((1 : ℝ) / 3) := by
    calc
      Probability.eventProb
          (fun sample : Ξ ×
              (spPlaneFiberChoice (F := F) Cflat × Plane F (n + 1)) =>
            spErr1plane (n + 1) r a
              (planeProverOfSubspaceChartChoice Cflat
                (planeSubspaceChartChoiceOfFiberChoice (F := F) Cflat sample.2.1)
                (G sample.1))
              ρ sample.2.2)
          ≤ C0 * ρ ^ ((1 : ℝ) / 3) + 1 / (Fintype.card F : ℝ) := hjoint_add
      _ ≤ C0 * ρ ^ ((1 : ℝ) / 3) + ρ ^ ((1 : ℝ) / 3) :=
          add_le_add le_rfl hrawLoss
      _ = (C0 + 1) * ρ ^ ((1 : ℝ) / 3) := by
          ring
  let Per : Ξ → Finset (LDF F (n + 1) r) := fun _ =>
    pointPermissibleLDFs (F := F) (d := n + 1) (r := r) a ρ
  have hdegreeGap : 2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ (2 : ℕ) := by
    have hρ_sq_nonneg : 0 ≤ ρ ^ (2 : ℕ) := sq_nonneg ρ
    calc
      2 * (r : ℝ) / (Fintype.card F : ℝ)
          = 2 * ((r : ℝ) / (Fintype.card F : ℝ)) := by ring
      _ ≤ 2 * (ρ ^ (2 : ℕ) / 4) := by nlinarith [hfield]
      _ = ρ ^ (2 : ℕ) / 2 := by ring
      _ ≤ ρ ^ (2 : ℕ) := by nlinarith [hρ_sq_nonneg]
  have h2 :
      Probability.eventProb (fun sample : Ξ × SubSpThree F (n + 1) m =>
        spChartErr2Sample Cflat a (G sample.1) ρ sample.2) ≤ ρ :=
    spChartErr2Sample_seeded_eventProb_le (F := F) Cflat a G hρ_pos hF Per
      (fun ξ f hf => (mem_pointPermissibleLDFs_iff (F := F) a ρ f).mpr hf)
      (fun ξ p _ q _ hne => LDF.poly_ne_of_ne hne)
      (fun ξ p hp => (mem_pointPermissibleLDFs_iff (F := F) a ρ p).mp hp)
      (fun ξ => pointPermissibleLDFs_countGap (F := F) a hρ_pos hfield)
      hdegreeGap
  have hchart :=
    spChartErr_seeded_bound_from_jointFiberErr1_bound (F := F) Cflat a G
      hρ_pos hρ_le hjoint h2
  calc
    Probability.eventProb (fun sample : Ξ × SubSpThree F (n + 1) m =>
        spChartErr Cflat a (G sample.1) ρ sample.2)
        ≤ ((C0 + 1) + 1) * ρ ^ ((1 : ℝ) / 3) +
            Claims.claim413PlaneSlack F := hchart
    _ = C * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := by
        dsimp [C]
        ring

/-- Specialize the field-uniform estimate to one finite field. -/
theorem lemma42_allDim_thresholdSeededActiveChartCanonicalSoundness
    (hHigh : RazSafra.HighDimPlanePairEstimate.{0})
    (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    concreteSPLemma42AllDimThresholdSeededActiveChartCanonicalSoundness F := by
  obtain ⟨C, _, hbound⟩ := lemma42_allDim_thresholdSeededActiveChartCanonicalSoundness_uniform hHigh
  exact ⟨C, 4, hbound F⟩

/-- Lemma 4.2 for active-chart provers without a seed, obtained from the seeded form with a
one-point seed type. -/
theorem lemma42_allDim_thresholdActiveChartCanonicalSoundness_uniform
    (hHigh : RazSafra.HighDimPlanePairEstimate.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      concreteSPLemma42AllDimThresholdActiveChartCanonicalSoundnessWithConstants F C 4 := by
  classical
  rcases lemma42_allDim_thresholdSeededActiveChartCanonicalSoundness_uniform (hHigh := hHigh) with
    ⟨C, hC, hseeded⟩
  refine ⟨C, hC, ?_⟩
  intro F _ _ _
  obtain ⟨_, hc, hseeded⟩ := hseeded F
  refine ⟨hC, hc, ?_⟩
  intro n hn m r Cflat a G ρ hρ_pos hρ_le hF hthreshold hrawLoss hfield
  have hprod :
      Probability.eventProb (fun sample : PUnit × SubSpThree F (n + 1) m =>
        spChartErr Cflat a ((fun _ : PUnit => G) sample.1) ρ sample.2) ≤
        C * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F :=
    hseeded (Ξ := PUnit) n hn Cflat a (fun _ : PUnit => G) ρ hρ_pos hρ_le
      hF hthreshold hrawLoss hfield
  have heq :
      Probability.eventProb (fun sample : PUnit × SubSpThree F (n + 1) m =>
        spChartErr Cflat a ((fun _ : PUnit => G) sample.1) ρ sample.2) =
      Probability.eventProb (fun ω : SubSpThree F (n + 1) m =>
        spChartErr Cflat a G ρ ω) := by
    refine Probability.eventProb_equiv (Equiv.punitProd (SubSpThree F (n + 1) m)) _ _ ?_
    intro sample
    cases sample.1
    rfl
  exact heq ▸ hprod

/-- Specialize the field-uniform estimate to one finite field. -/
theorem lemma42_allDim_thresholdActiveChartCanonicalSoundness
    (hHigh : RazSafra.HighDimPlanePairEstimate.{0})
    (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    concreteSPLemma42AllDimThresholdActiveChartCanonicalSoundness F := by
  obtain ⟨C, _, hbound⟩ := lemma42_allDim_thresholdActiveChartCanonicalSoundness_uniform hHigh
  exact ⟨C, 4, hbound F⟩

/-- Lemma 4.2 for the restricted SP reader, with active variables given by chart LDFs. -/
theorem lemma42_allDim_thresholdActiveChartReaderCanonicalSoundness
    (hHigh : RazSafra.HighDimPlanePairEstimate.{0})
    (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    concreteSPLemma42AllDimThresholdActiveChartReaderCanonicalSoundness F := by
  classical
  rcases lemma42_allDim_thresholdActiveChartCanonicalSoundness (hHigh := hHigh) F with
    ⟨C, c, hC, hc, hbound⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro n hn m r s Cflat hsr G ρ hρ_pos hρ_le hF hthreshold hrawLoss hfield A hactive
  have hchart : ∀ a : (Fin (n + 1) → F) → F,
      Probability.eventProb (fun ω : SubSpThree F (n + 1) m =>
        spChartErr Cflat a G ρ ω) ≤
        C * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := by
    intro a
    exact hbound n hn Cflat a G ρ hρ_pos hρ_le hF hthreshold hrawLoss hfield
  exact concreteSPTargetReader_activeSound_of_spChartErr_bound Cflat hsr G
    (ρ := ρ)
    (ε := C * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F)
    hchart A hactive

/-! ### All-dimensional rechart form -/

/-- Rechart form of Lemma 4.2, assuming the `Err₂` bound. -/
theorem lemma42_rechartAllDim_thresholdSoundness
    (hHigh : RazSafra.HighDimPlanePairEstimate.{u})
    (F : Type u) [Field F] [Fintype F] [DecidableEq F] :
    concreteSPLemma42RechartAllDimThresholdSoundness F :=
  spErr_bound_rechartAllDim_threshold_lineConditioned (hHigh := hHigh) (F := F)

/-- Rechart form of Lemma 4.2 for a constant prover that restricts to the plane table. -/
theorem lemma42_rechartAllDim_thresholdHErr3Soundness
    (hHigh : RazSafra.HighDimPlanePairEstimate.{u})
    (F : Type u) [Field F] [Fintype F] [DecidableEq F] :
    concreteSPLemma42RechartAllDimThresholdHErr3Soundness F :=
  spErr_bound_rechartAllDim_threshold_lineConditioned_hErr3discharged (hHigh := hHigh) (F := F)

/-- Rechart form of Lemma 4.2 for a subspace-indexed prover. -/
theorem lemma42_rechartAllDim_thresholdSubspaceSoundness
    (hHigh : RazSafra.HighDimPlanePairEstimate.{u})
    (F : Type u) [Field F] [Fintype F] [DecidableEq F] :
    concreteSPLemma42RechartAllDimThresholdSubspaceSoundness F :=
  spErr_bound_rechartAllDim_threshold_lineConditioned_subspaceProver (hHigh := hHigh) (F := F)

/-- Rechart form of Lemma 4.2 for a subspace-indexed prover, with the canonical Claim 4.14
list. -/
theorem lemma42_rechartAllDim_thresholdSubspaceCanonicalSoundness
    (hHigh : RazSafra.HighDimPlanePairEstimate.{0})
    (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    concreteSPLemma42RechartAllDimThresholdSubspaceCanonicalSoundness F := by
  classical
  rcases lemma42_rechartAllDim_thresholdSubspaceSoundness (hHigh := hHigh) F with
    ⟨C, c, hC, hc, hbound⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro n hn m r Cflat a T hTdeg G ρ hρ_pos hρ_le hF hthreshold hrawLoss hfield hbase
  let Per := pointPermissibleLDFs (F := F) (d := n + 1) (r := r) a ρ
  have hdegreeGap : 2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ (2 : ℕ) := by
    have hρ_sq_nonneg : 0 ≤ ρ ^ (2 : ℕ) := sq_nonneg ρ
    calc
      2 * (r : ℝ) / (Fintype.card F : ℝ)
          = 2 * ((r : ℝ) / (Fintype.card F : ℝ)) := by ring
      _ ≤ 2 * (ρ ^ (2 : ℕ) / 4) := by nlinarith [hfield]
      _ = ρ ^ (2 : ℕ) / 2 := by ring
      _ ≤ ρ ^ (2 : ℕ) := by nlinarith [hρ_sq_nonneg]
  exact hbound n hn Cflat a T hTdeg G ρ hρ_pos hρ_le hF hthreshold hrawLoss
    Per hbase
    (fun f hf => (mem_pointPermissibleLDFs_iff (F := F) a ρ f).mpr hf)
    (fun p _ q _ hne => LDF.poly_ne_of_ne hne)
    (fun p hp => (mem_pointPermissibleLDFs_iff (F := F) a ρ p).mp hp)
    (pointPermissibleLDFs_countGap (F := F) a hρ_pos hfield)
    hdegreeGap

/-- Rechart form of Lemma 4.2 for active-chart provers, with the canonical Claim 4.14 list. -/
theorem lemma42_rechartAllDim_thresholdActiveChartCanonicalSoundness
    (hHigh : RazSafra.HighDimPlanePairEstimate.{0})
    (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    concreteSPLemma42RechartAllDimThresholdActiveChartCanonicalSoundness F := by
  classical
  rcases spChartErr_bound_rechartAllDim_threshold_lineConditioned_chartProver (hHigh := hHigh)
      (F := F) with
    ⟨C, c, hC, hc, hbound⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro n hn m r Cflat a T hTdeg G ρ hρ_pos hρ_le hF hthreshold hrawLoss hfield hbase
  let Per := pointPermissibleLDFs (F := F) (d := n + 1) (r := r) a ρ
  have hdegreeGap : 2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ (2 : ℕ) := by
    have hρ_sq_nonneg : 0 ≤ ρ ^ (2 : ℕ) := sq_nonneg ρ
    calc
      2 * (r : ℝ) / (Fintype.card F : ℝ)
          = 2 * ((r : ℝ) / (Fintype.card F : ℝ)) := by ring
      _ ≤ 2 * (ρ ^ (2 : ℕ) / 4) := by nlinarith [hfield]
      _ = ρ ^ (2 : ℕ) / 2 := by ring
      _ ≤ ρ ^ (2 : ℕ) := by nlinarith [hρ_sq_nonneg]
  exact hbound n hn Cflat a T hTdeg G ρ hρ_pos hρ_le hF hthreshold hrawLoss
    Per hbase
    (fun f hf => (mem_pointPermissibleLDFs_iff (F := F) a ρ f).mpr hf)
    (fun p _ q _ hne => LDF.poly_ne_of_ne hne)
    (fun p hp => (mem_pointPermissibleLDFs_iff (F := F) a ρ p).mp hp)
    (pointPermissibleLDFs_countGap (F := F) a hρ_pos hfield)
    hdegreeGap

/-- Seeded rechart form of Lemma 4.2 for active-chart provers, with the canonical Claim
4.14 list. -/
theorem lemma42_rechartAllDim_thresholdSeededActiveChartCanonicalSoundness
    (hHigh : RazSafra.HighDimPlanePairEstimate.{0})
    (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    concreteSPLemma42RechartAllDimThresholdSeededActiveChartCanonicalSoundness F := by
  classical
  rcases spChartErr_seeded_bound_rechartAllDim_threshold_lineConditioned_chartProver (hHigh := hHigh)
      (F := F) with
    ⟨C, c, hC, hc, hbound⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro Ξ hΞ hΞne n hn m r Cflat a T hTdeg G ρ hρ_pos hρ_le hF hthreshold
    hrawLoss hfield hbase
  let Per : Ξ → Finset (LDF F (n + 1) r) := fun _ =>
    pointPermissibleLDFs (F := F) (d := n + 1) (r := r) a ρ
  have hdegreeGap : 2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ (2 : ℕ) := by
    have hρ_sq_nonneg : 0 ≤ ρ ^ (2 : ℕ) := sq_nonneg ρ
    calc
      2 * (r : ℝ) / (Fintype.card F : ℝ)
          = 2 * ((r : ℝ) / (Fintype.card F : ℝ)) := by ring
      _ ≤ 2 * (ρ ^ (2 : ℕ) / 4) := by nlinarith [hfield]
      _ = ρ ^ (2 : ℕ) / 2 := by ring
      _ ≤ ρ ^ (2 : ℕ) := by nlinarith [hρ_sq_nonneg]
  exact hbound (Ξ := Ξ) n hn Cflat a T hTdeg G ρ hρ_pos hρ_le hF hthreshold
    hrawLoss Per hbase
    (fun ξ f hf => (mem_pointPermissibleLDFs_iff (F := F) a ρ f).mpr hf)
    (fun ξ p _ q _ hne => LDF.poly_ne_of_ne hne)
    (fun ξ p hp => (mem_pointPermissibleLDFs_iff (F := F) a ρ p).mp hp)
    (fun ξ => pointPermissibleLDFs_countGap (F := F) a hρ_pos hfield)
    hdegreeGap

/-- Rechart form of Lemma 4.2 for the restricted SP reader. -/
theorem lemma42_rechartAllDim_thresholdActiveChartReaderCanonicalSoundness
    (hHigh : RazSafra.HighDimPlanePairEstimate.{0})
    (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    concreteSPLemma42RechartAllDimThresholdActiveChartReaderCanonicalSoundness F := by
  classical
  rcases lemma42_rechartAllDim_thresholdActiveChartCanonicalSoundness (hHigh := hHigh) F with
    ⟨C, c, hC, hc, hbound⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro n hn m r s Cflat hsr T hTdeg G ρ hρ_pos hρ_le hF hthreshold hrawLoss hfield
    hbase A hactive
  have hchart : ∀ a : (Fin (n + 1) → F) → F,
      Probability.eventProb (fun ω : SubSpThree F (n + 1) m =>
        spChartErr Cflat a G ρ ω) ≤
        C * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := by
    intro a
    exact hbound n hn Cflat a T hTdeg G ρ hρ_pos hρ_le hF hthreshold hrawLoss
      hfield hbase
  exact concreteSPTargetReader_activeSound_of_spChartErr_bound Cflat hsr G
    (ρ := ρ)
    (ε := C * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F)
    hchart A hactive

/-- Rechart form of Lemma 4.2 for active-chart LDFs induced by a subspace-indexed prover. -/
theorem lemma42_rechartAllDim_thresholdSubspaceChartCanonicalSoundness
    (hHigh : RazSafra.HighDimPlanePairEstimate.{0})
    (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    concreteSPLemma42RechartAllDimThresholdSubspaceChartCanonicalSoundness F := by
  classical
  rcases lemma42_rechartAllDim_thresholdActiveChartCanonicalSoundness (hHigh := hHigh) F with
    ⟨C, c, hC, hc, hbound⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro n hn m r Cflat a T hTdeg G ρ hρ_pos hρ_le hF hthreshold hrawLoss hfield hbase
  have hbaseChart : ∀ ω : SubSpThree F (n + 1) m,
      ((rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) (spPlane Cflat ω)).eval
          (fun _ : Fin 2 => 0) =
        (spRestrictLDF Cflat ω.1 (G ω.1)).eval (subSpThreeParam ω 0) := by
    intro ω
    exact (hbase ω).trans (spRestrictLDF_eval_subSpThreeParam Cflat ω (G ω.1) 0).symm
  exact hbound n hn Cflat a T hTdeg (fun V => spRestrictLDF Cflat V (G V))
    ρ hρ_pos hρ_le hF hthreshold hrawLoss hfield hbaseChart

/-- The bound of `lemma42_rechartAllDim_thresholdSoundness` together with the paper's global
exponent parameter `c_g = 1 / c ∈ (0, 1/2]`. -/
theorem lemma42_rechartAllDim_thresholdConstants
    (hHigh : RazSafra.HighDimPlanePairEstimate.{u})
    (F : Type u) [Field F] [Fintype F] [DecidableEq F] :
    ∃ c_g C c : ℝ, 0 < c_g ∧ c_g ≤ 1 / 2 ∧ 0 < C ∧ 2 ≤ c ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ {m r : ℕ} (Cflat : CommonFlat F (n + 1) m)
        (a : (Fin (n + 1) → F) → F)
        (T : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
        (hTdeg : RazSafra.RS97PlaneSetTableDegreeLE T r)
        (gU : SubSpThree F (n + 1) m → LDF F (n + 1) r)
        (ρ : ℝ), 0 < ρ → ρ ≤ 1 →
        C * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < ρ →
        2 / (Fintype.card F : ℝ) ≤ ρ ^ ((1 : ℝ) / 3) →
        Probability.eventProb (fun ω : SubSpThree F (n + 1) m =>
          spErr2 Cflat a (rs97PlaneSetRechartPlaneProverAllDim T r hTdeg) gU ρ ω) ≤ ρ →
        Probability.eventProb (fun ω : SubSpThree F (n + 1) m => spErr Cflat a gU ρ ω) ≤
          C * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F := by
  classical
  rcases lemma42_rechartAllDim_thresholdSoundness (hHigh := hHigh) F with ⟨C, c, hC, hc, hbound⟩
  exact ⟨ppcp49_c_g c, C, c, ppcp49_c_g_pos hc, ppcp49_c_g_le_half hc, hC, hc, hbound⟩

/-! ### Dimension-`3` rechart form -/

end

end PCP.DFKRS.SubspaceVsPoint
