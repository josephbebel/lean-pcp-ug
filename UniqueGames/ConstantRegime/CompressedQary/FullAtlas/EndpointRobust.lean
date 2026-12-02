import UniqueGames.ConstantRegime.CompressedQary.FullAtlas.EndpointCoherence

/-!
# Full quotient-patch atlas robust endpoint

Under the full-atlas geometry hypotheses, inter-pair agreement at least `1 - ξ` and fiber
agreement at least `1 - ζ`, bounded above by representative coherence, give an affine label
with miss mass at most
`ζ + fullAtlasRobustError r ξ ζ`. The file also derives the corresponding linear bound
`fullAtlasRobustLinearBound r ξ ζ`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionQuotientEdge
open Boolean

variable {m r : ℕ}

@[irreducible] def fullAtlasRobustDeficit (ξ ζ : ℝ) : ℝ :=
  ξ + 2 * ζ

@[irreducible] def fullAtlasRobustError (r : ℕ) (ξ ζ : ℝ) : ℝ :=
  GrassmannAgreement.robustGrassmannErrorF2WithBase 14 (Nat.succ r - 1)
    (fullAtlasRobustDeficit ξ ζ)

@[irreducible] def fullAtlasRobustLinearBound (r : ℕ) (ξ ζ : ℝ) : ℝ :=
  GrassmannAgreement.robustGrassmannConstantF2WithBase 14 (Nat.succ r - 1) * ξ +
    (2 * GrassmannAgreement.robustGrassmannConstantF2WithBase 14 (Nat.succ r - 1) + 1) * ζ

structure FullAtlasRobustEndpointInput
    (m r : ℕ)
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r) where
  geom : FullAtlasGrassmannComparisonGeometry m r
  hr : 2 ≤ r
  hdim : r ≤ Module.finrank F2 (FullAtlasRobustDual m)
  dualFintype : Fintype (FullAtlasRobustDual m)
  dualDecidableEq : DecidableEq (FullAtlasRobustDual m)
  dualFunctionalDecidableEq : DecidableEq (FullAtlasRobustDual m →ₗ[F2] F2)
  functionalDecidableEq :
    ∀ j (S : FullAtlasRobustGrass m j), DecidableEq (FullAtlasRobustFunctional S)
  explainedDecidable :
    ∀ ell : FullAtlasRobustDual m →ₗ[F2] F2,
      DecidablePred
        (GrassmannAgreement.grassmannPatchExplainedByList rep
          ({ell} : Finset (FullAtlasRobustDual m →ₗ[F2] F2)))
  offDiagDecidable : FullAtlasRepresentativeOffDiagDecidability m r rep
  Bpair : Pairing (FullAtlasRobustDual m)
  hBpair : Bpair.flip.Nondegenerate

structure FullAtlasRobustEndpointBounds
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r)
    (fiberPairAgreement ξ ζ : ℝ) where
  fiber_le_coh :
    fiberPairAgreement ≤ fullAtlasRepresentativeCoherenceMass decoded rep
  inter_agreement : 1 - ξ ≤ fullAtlasInterPairAgreement decoded
  fiber_agreement : 1 - ζ ≤ fiberPairAgreement

structure FullAtlasRobustEndpointCase (m r : ℕ) where
  decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r
  rep : QuotientObservationDualRepresentative m r
  input : FullAtlasRobustEndpointInput m r decoded rep
  fiberPairAgreement : ℝ
  ξ : ℝ
  ζ : ℝ
  bounds : FullAtlasRobustEndpointBounds decoded rep fiberPairAgreement ξ ζ

namespace FullAtlasRobustEndpointCase

def withBaseConclusion
    (case : FullAtlasRobustEndpointCase m r) : Prop :=
  ∃ lam : AffineLabelSpace 2 m,
    fullAtlasMissMass case.decoded lam ≤
      case.ζ + fullAtlasRobustError r case.ξ case.ζ

def linearConclusion
    (case : FullAtlasRobustEndpointCase m r) : Prop :=
  ∃ lam : AffineLabelSpace 2 m,
    fullAtlasMissMass case.decoded lam ≤
      fullAtlasRobustLinearBound r case.ξ case.ζ

end FullAtlasRobustEndpointCase

theorem fullAtlasInterPairAgreement_le_one
    [Nonempty (FullAtlasInterPair m r)]
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r) :
    fullAtlasInterPairAgreement decoded ≤ 1 := by
  classical
  unfold fullAtlasInterPairAgreement
  exact le_trans
    (CompatibleEdgeMass.weightedMass_le_total
      (fun pair : FullAtlasInterPair m r => uniformObservationWeight pair)
      (fullAtlasInterPairAgree decoded))
    (le_of_eq (uniformObservationWeight_sum_eq_one
      (Patch := FullAtlasInterPair m r)))

theorem fullAtlasRepresentativeCoherenceMass_le_one
    [Nonempty (QuotientPatch 2 m r)]
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r) :
    fullAtlasRepresentativeCoherenceMass decoded rep ≤ 1 := by
  classical
  unfold fullAtlasRepresentativeCoherenceMass
  exact le_trans
    (CompatibleEdgeMass.weightedMass_le_total
      (fun patch : QuotientPatch 2 m r => uniformObservationWeight patch)
      (fullAtlasRepresentativeCoherent decoded rep))
    (le_of_eq (uniformObservationWeight_sum_eq_one
      (Patch := QuotientPatch 2 m r)))

theorem finiteAvg_indicator_compl_eq_one_sub
    {α : Type*} [Fintype α] [Nonempty α] (event : α → Prop) [DecidablePred event] :
    Probability.avg (fun x : α => if event x then (0 : ℝ) else 1) =
      1 - Probability.avg (fun x : α => if event x then (1 : ℝ) else 0) := by
  calc
    Probability.avg (fun x : α => if event x then (0 : ℝ) else 1)
        =
      Probability.avg (fun x : α => 1 - if event x then (1 : ℝ) else 0) := by
        apply Probability.avg_eq_of_const
        intro x
        by_cases hx : event x <;> simp [hx]
    _ =
      1 - Probability.avg (fun x : α => if event x then (1 : ℝ) else 0) :=
      GrassmannAgreement.finiteAvg_one_sub _

theorem finiteAvg_indicator_compl_le_of_one_sub_le
    {α : Type*} [Fintype α] [Nonempty α] (event : α → Prop) [DecidablePred event]
    {ε : ℝ}
    (hmass : 1 - ε ≤ Probability.avg (fun x : α => if event x then (1 : ℝ) else 0)) :
    Probability.avg (fun x : α => if event x then (0 : ℝ) else 1) ≤ ε := by
  rw [finiteAvg_indicator_compl_eq_one_sub]
  nlinarith

theorem fullAtlasRepresentativeMissMass_eq_dualImage_compl_avg
    [Nonempty (QuotientPatch 2 m r)]
    [Nonempty (FullAtlasDualPatch m r)]
    (rep : QuotientObservationDualRepresentative m r)
    (lam : AffineLabelSpace 2 m)
    (explained : FullAtlasDualPatch m r → Prop)
    [DecidablePred explained]
    (hrep_iff :
      ∀ patch : QuotientPatch 2 m r,
        fullAtlasRepresentativeExplainedBy rep lam patch ↔
          explained patch.dualImageF2) :
    fullAtlasRepresentativeMissMass rep lam =
      Probability.avg (fun W : FullAtlasDualPatch m r =>
        if explained W then (0 : ℝ) else 1) := by
  classical
  have hmiss_eq :
      fullAtlasRepresentativeMissMass rep lam =
        Probability.avg (fun patch : QuotientPatch 2 m r =>
          if explained patch.dualImageF2 then (0 : ℝ) else 1) := by
    unfold fullAtlasRepresentativeMissMass
    rw [fullAtlas_uniformObservationWeight_weightedMass_eq_avg]
    apply Probability.avg_eq_of_const
    intro patch
    by_cases hpatch : fullAtlasRepresentativeExplainedBy rep lam patch
    · have hexpl : explained patch.dualImageF2 := (hrep_iff patch).1 hpatch
      simp [hpatch, hexpl]
    · have hexpl : ¬ explained patch.dualImageF2 := by
        intro hexpl
        exact hpatch ((hrep_iff patch).2 hexpl)
      simp [hpatch, hexpl]
  calc
    fullAtlasRepresentativeMissMass rep lam =
      Probability.avg (fun patch : QuotientPatch 2 m r =>
        if explained patch.dualImageF2 then (0 : ℝ) else 1) := hmiss_eq
    _ =
      1 - Probability.avg (fun patch : QuotientPatch 2 m r =>
        if explained patch.dualImageF2 then (1 : ℝ) else 0) := by
        rw [finiteAvg_indicator_compl_eq_one_sub]
    _ =
      1 - Probability.avg (fun W : FullAtlasDualPatch m r =>
        if explained W then (1 : ℝ) else 0) := by
        rw [quotientPatch_dualImageF2_uniform (m := m) (r := r) explained]
    _ =
      Probability.avg (fun W : FullAtlasDualPatch m r =>
        if explained W then (0 : ℝ) else 1) := by
        rw [finiteAvg_indicator_compl_eq_one_sub]

theorem fullAtlasRepresentativeMissMass_le_of_rawGrassmannPatchExplainedMass
    [Nonempty (FullAtlasDualPatch m r)]
    [Nonempty (QuotientPatch 2 m r)]
    (rep : QuotientObservationDualRepresentative m r)
    (lam : AffineLabelSpace 2 m)
    {ε : ℝ}
    (d : DecidablePred
      (GrassmannAgreement.grassmannPatchExplainedByList rep
        ({GrassmannAgreement.dualEvalLinearF2 lam} :
          Finset (Module.Dual F2 (AffineLabelSpace 2 m) →ₗ[F2] F2))))
    (hmass :
      1 - ε ≤
        @GrassmannAgreement.grassmannPatchExplainedMass F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) _ _ _ r _ rep
          ({GrassmannAgreement.dualEvalLinearF2 lam} :
            Finset (Module.Dual F2 (AffineLabelSpace 2 m) →ₗ[F2] F2)) d) :
    fullAtlasRepresentativeMissMass rep lam ≤ ε := by
  classical
  let explained : FullAtlasDualPatch m r → Prop :=
    GrassmannAgreement.grassmannPatchExplainedByList rep
      ({GrassmannAgreement.dualEvalLinearF2 lam} :
        Finset (Module.Dual F2 (AffineLabelSpace 2 m) →ₗ[F2] F2))
  let : DecidablePred explained := d
  have hrep_iff :
      ∀ patch : QuotientPatch 2 m r,
        fullAtlasRepresentativeExplainedBy rep lam patch ↔
          explained patch.dualImageF2 := by
    intro patch
    unfold explained fullAtlasRepresentativeExplainedBy
    constructor
    · intro h
      exact ⟨GrassmannAgreement.dualEvalLinearF2 lam, by simp, h⟩
    · intro h
      rcases h with ⟨ell, hell_mem, hell⟩
      simp at hell_mem
      subst ell
      exact hell
  have hmiss_eq :
      fullAtlasRepresentativeMissMass rep lam =
        Probability.avg (fun W : FullAtlasDualPatch m r =>
          if explained W then (0 : ℝ) else 1) :=
    fullAtlasRepresentativeMissMass_eq_dualImage_compl_avg rep lam explained hrep_iff
  have hmass_avg :
      1 - ε ≤ Probability.avg (fun W : FullAtlasDualPatch m r =>
        if explained W then (1 : ℝ) else 0) := by
    unfold explained
    unfold GrassmannAgreement.grassmannPatchExplainedMass
      GrassmannAgreement.finitePredicateMass at hmass
    exact hmass
  have hfail :
      Probability.avg (fun W : FullAtlasDualPatch m r =>
        if explained W then (0 : ℝ) else 1) ≤ ε := by
    exact finiteAvg_indicator_compl_le_of_one_sub_le explained hmass_avg
  rw [hmiss_eq]
  exact hfail

/--
Local robust decoding from the successor-indexed Grassmann pair agreement produced by the
full-atlas off-diagonal sampler.
-/
theorem fullAtlasUniformGrassmann_robustDecode_rawMass_of_pairAgreement
    (hr : 2 ≤ r)
    (hdim : r ≤ Module.finrank F2 (Module.Dual F2 (AffineLabelSpace 2 m)))
    [Fintype (Module.Dual F2 (AffineLabelSpace 2 m))]
    [DecidableEq (Module.Dual F2 (AffineLabelSpace 2 m))]
    [DecidableEq (Module.Dual F2 (AffineLabelSpace 2 m) →ₗ[F2] F2)]
    [∀ j (S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) j),
      DecidableEq (GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) S)]
    (rep : QuotientObservationDualRepresentative m r)
    (explainedDecidable :
      ∀ ell : Module.Dual F2 (AffineLabelSpace 2 m) →ₗ[F2] F2,
      DecidablePred
        (GrassmannAgreement.grassmannPatchExplainedByList rep
          ({ell} :
            Finset (Module.Dual F2 (AffineLabelSpace 2 m) →ₗ[F2] F2))))
    (Bpair : Pairing (Module.Dual F2 (AffineLabelSpace 2 m)))
    (hBpair : Bpair.flip.Nondegenerate)
    {η : ℝ} (hη0 : 0 ≤ η)
    (hgrass :
      1 - η ≤
        GrassmannAgreement.grassmannPairAgreement F2
          (Module.Dual F2 (AffineLabelSpace 2 m))
          (r := Nat.succ r - 2) (k := Nat.succ r - 1) rep) :
    ∃ lam : AffineLabelSpace 2 m,
      1 - GrassmannAgreement.robustGrassmannErrorF2WithBase 14 (Nat.succ r - 1) η ≤
        @GrassmannAgreement.grassmannPatchExplainedMass F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) _ _ _ r _ rep
          ({GrassmannAgreement.dualEvalLinearF2 lam} :
            Finset (Module.Dual F2 (AffineLabelSpace 2 m) →ₗ[F2] F2))
          (explainedDecidable (GrassmannAgreement.dualEvalLinearF2 lam)) := by
  classical
  let :
      ∀ ell : Module.Dual F2 (AffineLabelSpace 2 m) →ₗ[F2] F2,
        DecidablePred
          (GrassmannAgreement.grassmannPatchExplainedByList rep
            ({ell} :
              Finset (Module.Dual F2 (AffineLabelSpace 2 m) →ₗ[F2] F2))) :=
    explainedDecidable
  have hrPatch : 2 ≤ Nat.succ r - 1 := by omega
  have hdimPatch :
      Nat.succ r - 1 ≤
        Module.finrank F2 (Module.Dual F2 (AffineLabelSpace 2 m)) := by
    omega
  rcases
      GrassmannAgreement.robustVertexwiseGrassmannDecode_F2_concrete_14
        (V := AffineLabelSpace 2 m) (r := Nat.succ r - 1)
        hrPatch hdimPatch (ξ := η) hη0 Bpair hBpair (f := rep) hgrass with
    ⟨lam, hmass⟩
  refine ⟨lam, ?_⟩
  let evalSet :
      Finset (Module.Dual F2 (AffineLabelSpace 2 m) →ₗ[F2] F2) :=
    {GrassmannAgreement.dualEvalLinearF2 lam}
  let dSource : DecidablePred
      (GrassmannAgreement.grassmannPatchExplainedByList rep evalSet) :=
    fun W => Classical.propDecidable _
  let dTarget : DecidablePred
      (GrassmannAgreement.grassmannPatchExplainedByList rep evalSet) :=
    by
      dsimp [evalSet]
      exact explainedDecidable (GrassmannAgreement.dualEvalLinearF2 lam)
  have hmassLocal :
      1 - GrassmannAgreement.robustGrassmannErrorF2WithBase 14 (Nat.succ r - 1) η ≤
        GrassmannAgreement.grassmannPatchExplainedMass rep evalSet := by
    have hraw :
        1 - GrassmannAgreement.robustGrassmannErrorF2WithBase 14 (Nat.succ r - 1) η ≤
          @GrassmannAgreement.grassmannPatchExplainedMass F2
            (Module.Dual F2 (AffineLabelSpace 2 m)) _ _ _ r _ rep evalSet dSource := by
      exact le_trans hmass
        (le_of_eq
          (GrassmannAgreement.grassmannPatchExplainedMass_decidable_irrel rep evalSet _ dSource))
    exact
      @GrassmannAgreement.le_grassmannPatchExplainedMass_congr_family F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) _ _ _ r _
        rep rep evalSet rfl dSource dTarget
        (1 - GrassmannAgreement.robustGrassmannErrorF2WithBase 14 (Nat.succ r - 1) η)
        hraw
  have hmassSingletonSource :
      1 - GrassmannAgreement.robustGrassmannErrorF2WithBase 14 (Nat.succ r - 1) η ≤
        @GrassmannAgreement.grassmannPatchExplainedMass F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) _ _ _ r _ rep
          ({GrassmannAgreement.dualEvalLinearF2 lam} :
            Finset (Module.Dual F2 (AffineLabelSpace 2 m) →ₗ[F2] F2))
          dTarget := by
    simpa [evalSet] using hmassLocal
  exact
    @GrassmannAgreement.le_grassmannPatchExplainedMass_congr_family F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) _ _ _ r _
      rep rep
      ({GrassmannAgreement.dualEvalLinearF2 lam} :
        Finset (Module.Dual F2 (AffineLabelSpace 2 m) →ₗ[F2] F2))
      rfl dTarget (explainedDecidable (GrassmannAgreement.dualEvalLinearF2 lam))
      (1 - GrassmannAgreement.robustGrassmannErrorF2WithBase 14 (Nat.succ r - 1) η)
      hmassSingletonSource

theorem fullAtlasRobustEndpoint_coherenceMass_lower
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r)
    {fiberPairAgreement ξ ζ : ℝ}
    (bounds : FullAtlasRobustEndpointBounds decoded rep fiberPairAgreement ξ ζ) :
    1 - ζ ≤ fullAtlasRepresentativeCoherenceMass decoded rep :=
  le_trans bounds.fiber_agreement bounds.fiber_le_coh

theorem fullAtlasRobustEndpoint_deficit_nonneg
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r)
    (input : FullAtlasRobustEndpointInput m r decoded rep)
    {fiberPairAgreement ξ ζ : ℝ}
    (bounds : FullAtlasRobustEndpointBounds decoded rep fiberPairAgreement ξ ζ) :
    0 ≤ ξ + 2 * ζ := by
  classical
  let : Nonempty (QuotientPatch 2 m r) := input.geom.patchNonempty
  let : Nonempty (FullAtlasInterPair m r) := input.geom.interPairNonempty
  have hcoh :
      1 - ζ ≤ fullAtlasRepresentativeCoherenceMass decoded rep :=
    fullAtlasRobustEndpoint_coherenceMass_lower decoded rep bounds
  have hζ0 : 0 ≤ ζ := by
    have hle := fullAtlasRepresentativeCoherenceMass_le_one decoded rep
    nlinarith
  have hξ0 : 0 ≤ ξ := by
    have hle := fullAtlasInterPairAgreement_le_one decoded
    nlinarith [bounds.inter_agreement, hle]
  nlinarith

theorem fullAtlasUniformGrassmann_robustDecode_representativeMiss_direct_of_pairAgreement
    (hr : 2 ≤ r)
    (hdim : r ≤ Module.finrank F2 (Module.Dual F2 (AffineLabelSpace 2 m)))
    [Fintype (Module.Dual F2 (AffineLabelSpace 2 m))]
    [DecidableEq (Module.Dual F2 (AffineLabelSpace 2 m))]
    [DecidableEq (Module.Dual F2 (AffineLabelSpace 2 m) →ₗ[F2] F2)]
    [∀ j (S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) j),
      DecidableEq (GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) S)]
    [Nonempty (FullAtlasDualPatch m r)]
    [Nonempty (QuotientPatch 2 m r)]
    (rep : QuotientObservationDualRepresentative m r)
    (explainedDecidable :
      ∀ ell : Module.Dual F2 (AffineLabelSpace 2 m) →ₗ[F2] F2,
      DecidablePred
        (GrassmannAgreement.grassmannPatchExplainedByList rep
          ({ell} :
            Finset (Module.Dual F2 (AffineLabelSpace 2 m) →ₗ[F2] F2))))
    (Bpair : Pairing (Module.Dual F2 (AffineLabelSpace 2 m)))
    (hBpair : Bpair.flip.Nondegenerate)
    {η : ℝ} (hη0 : 0 ≤ η)
    (hgrass :
      1 - η ≤
        GrassmannAgreement.grassmannPairAgreement F2
          (Module.Dual F2 (AffineLabelSpace 2 m))
          (r := Nat.succ r - 2) (k := Nat.succ r - 1) rep) :
    ∃ lam : AffineLabelSpace 2 m,
      fullAtlasRepresentativeMissMass rep lam ≤
        GrassmannAgreement.robustGrassmannErrorF2WithBase 14 r η := by
  classical
  have hraw :
      ∃ lam : AffineLabelSpace 2 m,
        1 - GrassmannAgreement.robustGrassmannErrorF2WithBase 14 (Nat.succ r - 1) η ≤
          @GrassmannAgreement.grassmannPatchExplainedMass F2
            (Module.Dual F2 (AffineLabelSpace 2 m)) _ _ _ r _ rep
            ({GrassmannAgreement.dualEvalLinearF2 lam} :
              Finset (Module.Dual F2 (AffineLabelSpace 2 m) →ₗ[F2] F2))
            (explainedDecidable (GrassmannAgreement.dualEvalLinearF2 lam)) :=
    fullAtlasUniformGrassmann_robustDecode_rawMass_of_pairAgreement
      (m := m) (r := r) hr hdim rep explainedDecidable Bpair hBpair hη0 hgrass
  rcases hraw with ⟨lam, hmass⟩
  have hmiss :
      fullAtlasRepresentativeMissMass rep lam ≤
        GrassmannAgreement.robustGrassmannErrorF2WithBase 14 (Nat.succ r - 1) η :=
    by
      let explained : FullAtlasDualPatch m r → Prop :=
        GrassmannAgreement.grassmannPatchExplainedByList rep
          ({GrassmannAgreement.dualEvalLinearF2 lam} :
            Finset (Module.Dual F2 (AffineLabelSpace 2 m) →ₗ[F2] F2))
      let : DecidablePred explained :=
        explainedDecidable (GrassmannAgreement.dualEvalLinearF2 lam)
      have hrep_iff :
          ∀ patch : QuotientPatch 2 m r,
            fullAtlasRepresentativeExplainedBy rep lam patch ↔
              explained patch.dualImageF2 := by
        intro patch
        unfold explained fullAtlasRepresentativeExplainedBy
        constructor
        · intro h
          exact ⟨GrassmannAgreement.dualEvalLinearF2 lam, by simp, h⟩
        · intro h
          rcases h with ⟨ell, hell_mem, hell⟩
          simp at hell_mem
          subst ell
          exact hell
      have hmass_avg :
          1 - GrassmannAgreement.robustGrassmannErrorF2WithBase 14 (Nat.succ r - 1) η ≤
            Probability.avg (fun W : FullAtlasDualPatch m r =>
              if explained W then (1 : ℝ) else 0) := by
        unfold explained
        unfold GrassmannAgreement.grassmannPatchExplainedMass
          GrassmannAgreement.finitePredicateMass at hmass
        exact hmass
      have hmiss_eq :
          fullAtlasRepresentativeMissMass rep lam =
            Probability.avg (fun W : FullAtlasDualPatch m r =>
              if explained W then (0 : ℝ) else 1) := by
        have hpatch_eq :
            fullAtlasRepresentativeMissMass rep lam =
              Probability.avg (fun patch : QuotientPatch 2 m r =>
                if explained patch.dualImageF2 then (0 : ℝ) else 1) := by
          unfold fullAtlasRepresentativeMissMass
          rw [fullAtlas_uniformObservationWeight_weightedMass_eq_avg]
          apply Probability.avg_eq_of_const
          intro patch
          by_cases hpatch : fullAtlasRepresentativeExplainedBy rep lam patch
          · have hexpl : explained patch.dualImageF2 := (hrep_iff patch).1 hpatch
            simp [hpatch, hexpl]
          · have hexpl : ¬ explained patch.dualImageF2 := by
              intro hexpl
              exact hpatch ((hrep_iff patch).2 hexpl)
            simp [hpatch, hexpl]
        have huniform :
            Probability.avg (fun patch : QuotientPatch 2 m r =>
                if explained patch.dualImageF2 then (0 : ℝ) else 1) =
              Probability.avg (fun W : FullAtlasDualPatch m r =>
                if explained W then (0 : ℝ) else 1) := by
          calc
            Probability.avg (fun patch : QuotientPatch 2 m r =>
                if explained patch.dualImageF2 then (0 : ℝ) else 1)
                =
              1 - Probability.avg (fun patch : QuotientPatch 2 m r =>
                if explained patch.dualImageF2 then (1 : ℝ) else 0) := by
                rw [finiteAvg_indicator_compl_eq_one_sub]
            _ =
              1 - Probability.avg (fun W : FullAtlasDualPatch m r =>
                if explained W then (1 : ℝ) else 0) := by
                rw [quotientPatch_dualImageF2_uniform (m := m) (r := r) explained]
            _ =
              Probability.avg (fun W : FullAtlasDualPatch m r =>
                if explained W then (0 : ℝ) else 1) := by
                rw [finiteAvg_indicator_compl_eq_one_sub]
        exact hpatch_eq.trans huniform
      have hfail :
          Probability.avg (fun W : FullAtlasDualPatch m r =>
            if explained W then (0 : ℝ) else 1) ≤
            GrassmannAgreement.robustGrassmannErrorF2WithBase 14 (Nat.succ r - 1) η :=
        finiteAvg_indicator_compl_le_of_one_sub_le explained hmass_avg
      rw [hmiss_eq]
      exact hfail
  refine ⟨lam, ?_⟩
  have hradius : Nat.succ r - 1 = r := by omega
  simpa [hradius] using hmiss

theorem fullAtlasRepresentativePairAgreement_le_grassmannPairAgreement_of_lowerCard
    (hr : 1 ≤ r)
    [Fintype (FullAtlasRobustDual m)]
    [DecidableEq (FullAtlasRobustDual m)]
    [DecidableEq (FullAtlasRobustDual m →ₗ[F2] F2)]
    [∀ j (S : FullAtlasRobustGrass m j), DecidableEq (FullAtlasRobustFunctional S)]
    [Nonempty (RightQuotientPatchOffDiagBase m r)]
    [Nonempty (FullAtlasDualPatch m r)]
    [Nonempty (FullAtlasRobustGrass m (Nat.succ r - 2))]
    (rep : QuotientObservationDualRepresentative m r)
    [DecidablePred
      (GrassmannAgreement.grassmannLowerOffDiagFaceConsistent
        (V := FullAtlasRobustDual m) (k := Nat.succ r) rep)]
    [DecidablePred
      (GrassmannAgreement.grassmannOffDiagFaceConsistent
        (V := FullAtlasRobustDual m) (k := Nat.succ r) rep)]
    (hcard_gt :
      ∀ S : FullAtlasRobustGrass m (Nat.succ r - 2),
        1 < Fintype.card
          (FullAtlasRobustPatchOver m
            (j := Nat.succ r - 2) (k := Nat.succ r - 1) S))
    {η : ℝ}
    (hrep : 1 - η ≤ fullAtlasRepresentativePairAgreement rep) :
    1 - η ≤
      GrassmannAgreement.grassmannPairAgreement F2
        (FullAtlasRobustDual m)
        (r := Nat.succ r - 2) (k := Nat.succ r - 1) rep := by
  classical
  let S₀ : FullAtlasRobustGrass m (Nat.succ r - 2) := Classical.choice inferInstance
  exact le_trans hrep
    (fullAtlasRepresentativePairAgreement_le_grassmannPairAgreement
      (m := m) (r := r) hr rep S₀ hcard_gt)

theorem fullAtlasRepresentativeMiss_of_pairAgreement
    (hr : 2 ≤ r)
    (hdim : r ≤ Module.finrank F2 (Module.Dual F2 (AffineLabelSpace 2 m)))
    [Fintype (FullAtlasRobustDual m)]
    [DecidableEq (FullAtlasRobustDual m)]
    [DecidableEq (FullAtlasRobustDual m →ₗ[F2] F2)]
    [∀ j (S : FullAtlasRobustGrass m j), DecidableEq (FullAtlasRobustFunctional S)]
    [Nonempty (QuotientPatch 2 m r)]
    [Nonempty (FullAtlasDualPatch m r)]
    [Nonempty (RightQuotientPatchOffDiagBase m r)]
    [Nonempty (FullAtlasRobustGrass m (Nat.succ r - 2))]
    (rep : QuotientObservationDualRepresentative m r)
    (explainedDecidable :
      ∀ ell : FullAtlasRobustDual m →ₗ[F2] F2,
      DecidablePred
        (GrassmannAgreement.grassmannPatchExplainedByList rep
          ({ell} : Finset (FullAtlasRobustDual m →ₗ[F2] F2))))
    (Bpair : Pairing (FullAtlasRobustDual m))
    (hBpair : Bpair.flip.Nondegenerate)
    [DecidablePred
      (GrassmannAgreement.grassmannLowerOffDiagFaceConsistent
        (V := FullAtlasRobustDual m) (k := Nat.succ r) rep)]
    [DecidablePred
      (GrassmannAgreement.grassmannOffDiagFaceConsistent
        (V := FullAtlasRobustDual m) (k := Nat.succ r) rep)]
    (hcard_gt :
      ∀ S : FullAtlasRobustGrass m (Nat.succ r - 2),
        1 < Fintype.card
          (FullAtlasRobustPatchOver m
            (j := Nat.succ r - 2) (k := Nat.succ r - 1) S))
    {η : ℝ} (hη0 : 0 ≤ η)
    (hrepPair : 1 - η ≤ fullAtlasRepresentativePairAgreement rep) :
    ∃ lam : AffineLabelSpace 2 m,
      fullAtlasRepresentativeMissMass rep lam ≤
        GrassmannAgreement.robustGrassmannErrorF2WithBase 14 r η := by
  classical
  have hrLower : 1 ≤ r := Nat.le_trans (by norm_num) hr
  have hgrass :
      1 - η ≤
        GrassmannAgreement.grassmannPairAgreement F2
          (FullAtlasRobustDual m)
          (r := Nat.succ r - 2) (k := Nat.succ r - 1) rep :=
    fullAtlasRepresentativePairAgreement_le_grassmannPairAgreement_of_lowerCard
      (m := m) (r := r) hrLower rep hcard_gt hrepPair
  exact
    fullAtlasUniformGrassmann_robustDecode_representativeMiss_direct_of_pairAgreement
      (m := m) (r := r) hr hdim rep explainedDecidable Bpair hBpair hη0 hgrass

theorem fullAtlasRobustEndpoint_representativeMiss_of_pairAgreement
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r)
    (input : FullAtlasRobustEndpointInput m r decoded rep)
    {fiberPairAgreement ξ ζ : ℝ}
    (bounds : FullAtlasRobustEndpointBounds decoded rep fiberPairAgreement ξ ζ) :
    1 - (ξ + 2 * ζ) ≤ fullAtlasRepresentativePairAgreement rep →
      ∃ lam : AffineLabelSpace 2 m,
        fullAtlasRepresentativeMissMass rep lam ≤
          GrassmannAgreement.robustGrassmannErrorF2WithBase 14 r (ξ + 2 * ζ) := by
  classical
  intro hrepPair
  let :
      ∀ ell : FullAtlasRobustDual m →ₗ[F2] F2,
        DecidablePred
          (GrassmannAgreement.grassmannPatchExplainedByList rep
            ({ell} : Finset (FullAtlasRobustDual m →ₗ[F2] F2))) :=
    input.explainedDecidable
  let : Nonempty (QuotientPatch 2 m r) := input.geom.patchNonempty
  let : Nonempty (FullAtlasInterPair m r) := input.geom.interPairNonempty
  let : Nonempty (FullAtlasDualPatch m r) := input.geom.dualPatchNonempty
  let : Nonempty (FullAtlasRobustGrass m (Nat.succ r)) := input.geom.grassSuccNonempty
  let : Nonempty (FullAtlasRobustGrass m (Nat.succ r - 2)) :=
    input.geom.grassLowerNonempty
  let :
      DecidablePred
        (GrassmannAgreement.grassmannLowerOffDiagFaceConsistent
          (V := FullAtlasRobustDual m) (k := Nat.succ r) rep) :=
    input.offDiagDecidable.lowerOffDiag
  let :
      DecidablePred
        (GrassmannAgreement.grassmannOffDiagFaceConsistent
          (V := FullAtlasRobustDual m) (k := Nat.succ r) rep) :=
    input.offDiagDecidable.offDiag
  have hdeficit : 0 ≤ ξ + 2 * ζ :=
    fullAtlasRobustEndpoint_deficit_nonneg decoded rep input bounds
  have hk : 2 ≤ Nat.succ r :=
    Nat.succ_le_succ (Nat.le_trans (by norm_num) input.hr)
  have : Nonempty (RightQuotientPatchOffDiagBase m r) :=
    GrassmannAgreement.grassmannOffDiagSampler_nonempty_F2
      (V := FullAtlasRobustDual m) hk
  have hcard_gt := input.geom.patchOverLowerCardGt
  have hcard_gt_raw :
      ∀ S : FullAtlasRobustGrass m (Nat.succ r - 2),
        1 < Fintype.card
          (FullAtlasRobustPatchOver m
            (j := Nat.succ r - 2) (k := Nat.succ r - 1) S) := by
    unfold fullAtlasPatchOverLowerCardGt at hcard_gt
    exact hcard_gt
  exact
    fullAtlasRepresentativeMiss_of_pairAgreement
      (m := m) (r := r) input.hr input.hdim rep input.explainedDecidable
      input.Bpair input.hBpair hcard_gt_raw
      (η := ξ + 2 * ζ) hdeficit hrepPair

theorem fullQuotientPatchAtlas_robustDecode_F2_withBase
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r)
    (input : FullAtlasRobustEndpointInput m r decoded rep)
    {fiberPairAgreement ξ ζ : ℝ}
    (bounds : FullAtlasRobustEndpointBounds decoded rep fiberPairAgreement ξ ζ) :
    ∃ lam : AffineLabelSpace 2 m,
      fullAtlasMissMass decoded lam ≤ ζ + fullAtlasRobustError r ξ ζ := by
  classical
  let :
      ∀ ell : FullAtlasRobustDual m →ₗ[F2] F2,
        DecidablePred
          (GrassmannAgreement.grassmannPatchExplainedByList rep
            ({ell} : Finset (FullAtlasRobustDual m →ₗ[F2] F2))) :=
    input.explainedDecidable
  let : Nonempty (QuotientPatch 2 m r) := input.geom.patchNonempty
  let : Nonempty (FullAtlasInterPair m r) := input.geom.interPairNonempty
  let : Nonempty (FullAtlasDualPatch m r) := input.geom.dualPatchNonempty
  have hmargL :
      fullAtlasInterLeftCoherenceMiss decoded rep =
        fullAtlasRepresentativeCoherenceMiss decoded rep := by
    unfold fullAtlasInterLeftCoherenceMiss fullAtlasRepresentativeCoherenceMiss
    have h :=
      input.geom.leftEndpointMarginal
        (fun patch : QuotientPatch 2 m r =>
          ¬ fullAtlasRepresentativeCoherent decoded rep patch)
    unfold fullAtlasInterLeftEndpointMass fullAtlasPatchEventMass at h
    exact h
  have hmargR :
      fullAtlasInterRightCoherenceMiss decoded rep =
        fullAtlasRepresentativeCoherenceMiss decoded rep := by
    unfold fullAtlasInterRightCoherenceMiss fullAtlasRepresentativeCoherenceMiss
    have h :=
      input.geom.rightEndpointMarginal
        (fun patch : QuotientPatch 2 m r =>
          ¬ fullAtlasRepresentativeCoherent decoded rep patch)
    unfold fullAtlasInterRightEndpointMass fullAtlasPatchEventMass at h
    exact h
  have hrobust :
      1 - (ξ + 2 * ζ) ≤ fullAtlasRepresentativePairAgreement rep →
        ∃ lam : AffineLabelSpace 2 m,
          fullAtlasRepresentativeMissMass rep lam ≤
            GrassmannAgreement.robustGrassmannErrorF2WithBase 14 r (ξ + 2 * ζ) := by
    exact fullAtlasRobustEndpoint_representativeMiss_of_pairAgreement
      decoded rep input bounds
  rcases
      fullQuotientPatchAtlas_robustDecode_F2_withBase_direct
        (m := m) (r := r) decoded rep 14
        hmargL hmargR bounds.fiber_le_coh hrobust
        bounds.inter_agreement bounds.fiber_agreement with
    ⟨lam, hmiss⟩
  refine ⟨lam, ?_⟩
  unfold fullAtlasRobustError fullAtlasRobustDeficit
  have hradius : Nat.succ r - 1 = r := by omega
  simpa [hradius] using hmiss

theorem fullQuotientPatchAtlas_robustDecode_F2_withBase_of_endpointCase
    (case : FullAtlasRobustEndpointCase m r) :
    case.withBaseConclusion := by
  classical
  unfold FullAtlasRobustEndpointCase.withBaseConclusion
  exact
    fullQuotientPatchAtlas_robustDecode_F2_withBase
      case.decoded case.rep case.input case.bounds

theorem fullQuotientPatchAtlas_robustDecode_F2_linear_of_endpointCase
    (case : FullAtlasRobustEndpointCase m r) :
    case.linearConclusion := by
  classical
  have out :
      case.withBaseConclusion :=
    fullQuotientPatchAtlas_robustDecode_F2_withBase_of_endpointCase case
  let decoded := case.decoded
  let ξ := case.ξ
  let ζ := case.ζ
  unfold FullAtlasRobustEndpointCase.withBaseConclusion at out
  rcases out with ⟨lam, hout⟩
  unfold FullAtlasRobustEndpointCase.linearConclusion
  refine ⟨lam, ?_⟩
  calc
    fullAtlasMissMass decoded lam
        ≤ ζ + fullAtlasRobustError r ξ ζ := hout
    _ = fullAtlasRobustLinearBound r ξ ζ := by
        unfold fullAtlasRobustError fullAtlasRobustDeficit fullAtlasRobustLinearBound
        rw [GrassmannAgreement.robustGrassmannErrorF2WithBase_eq_const_mul]
        ring

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
