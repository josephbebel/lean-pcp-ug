import PCP.MRLowDegree.Section6.RawEstimate

/-!
# Lemma 6.1 of Moshkovitz–Raz from Claim 1 for the patched word

This file proves Lemma 6.1 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of
almost-linear size*, in the form the paper uses, for the fixed-core plane-point test: the
plane-point test built from a space-point oracle `A` at a fixed parameter
`c : PlanePointFixedCore F`.

The canonical raw list consists of the polynomials of degree at most `2(m-1)d0` that agree with
the point word `B` on at least a `θ_m` fraction of points. The patched word replaces `B` by the
patching polynomial `plowDimSection6PatchingPolynomial F m d0` on every point explained by the
list. The paper applies its Claim 1 (`Claim1`) to the surface of the patched word, not of the
original word; every theorem here takes that instance of Claim 1 as a hypothesis and derives:

* low-degree extraction for the original word
  (`plowDimSection6FixedCoreCanonical_lowDegreeExtractionAt_from_modifiedClaim1`);
* a heavy polynomial outside the raw list when unexplained accepted points have large mass;
* the raw full-explanation estimate of Lemma 6.1, and from it a
  `PlowDimLemma9FixedCoreSection6RawListCertificate`.

The finite argument behind these is in `PCP.MRLowDegree.Section6.RawEstimate`.
-/

namespace PCP.MRLowDegree
section
open DHK PCP.MRLowDegree.Section9


open scoped BigOperators
open PCP.MRLowDegree.ReedMuller Codes.ReedMuller Probability Codes

noncomputable section

section FixedCore

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

/--
The point word of Lemma 6.1 after patching: `B` is replaced by the patching polynomial
`plowDimSection6PatchingPolynomial F m d0` on every point explained by a candidate of the
canonical raw list, and left unchanged elsewhere.
-/
def plowDimSection6FixedCoreCanonicalPatchedWord
    (B : ManifoldAmbient F m → F)
    (hdegree_lt_one :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1) :
    ManifoldAmbient F m → F :=
  ppcptoPatchedWord (K := F) B
    (plowDimSection6FixedCoreCanonicalRawList
      (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates
    (plowDimSection6PatchingPolynomial F m d0)

/--
The `Surface` of the fixed-core patched plane-point test with the point word `B` replaced by the
canonical patched word.
-/
def plowDimSection6FixedCoreCanonicalPatchedSurface
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (hdegree_lt_one :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1) :
    Surface F m :=
  plowDimLemma9FixedCorePatchedSurface
    (K := K) (F := F) (m := m) (d0 := d0)
    (plowDimSection6FixedCoreCanonicalPatchedWord
      (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one)
    A c

omit [Fintype Fˣ] in
/--
Lemma 6.1 of MR, extraction form. Assume `Claim1` for the canonical patched surface,
`0 < θ_m ≤ 4`, and the patch-collision inequality. Then the fixed-core plane-point test satisfies
`LowDegreeExtractionAt` for the original word `B`, with degree `2(m-1)d0`, agreement `θ_m` and
error `(8m-14)θ_m - ε₀`: whenever it accepts outside a finite candidate list with probability
above that error, some polynomial of degree at most `2(m-1)d0` outside the list agrees with `B`
on at least a `θ_m` fraction of points.
-/
theorem plowDimSection6FixedCoreCanonical_lowDegreeExtractionAt_from_modifiedClaim1
    (hm : 2 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (hdegree_lt_one :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (hClaim1Patched :
      Claim1 K F
        (plowDimSection6FixedCoreCanonicalPatchedSurface
          (K := K) (F := F) (m := m) (d0 := d0)
          B A c hdegree_lt_one) d0)
    (htheta_pos : 0 < mrLemma9DimensionTheta K F m d0)
    (htheta_le_four : mrLemma9DimensionTheta K F m d0 ≤ 4)
    (hpatch_collision :
      plowDimSection6PatchCollisionBudget F m d0 ≤
        plowDimSection6SzipLoss F m d0) :
    LowDegreeExtractionAt
      (K := F) (Rand := PlowDimPlanePointSample K F m) (n := m)
      B
      (fun sample : PlowDimPlanePointSample K F m => sample.1)
      (plowDimSection6FixedCoreAccept
        (K := K) (F := F) (m := m) (d0 := d0) B A c)
      (2 * (m - 1) * d0)
      (mrLemma9DimensionTheta K F m d0)
      (plowDimSection6Claim1RawLoss K F m d0 -
        plowDimSection6SzipLoss F m d0) := by
  classical
  let raw :=
    plowDimSection6FixedCoreCanonicalRawList
      (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one
  refine
    LowDegreeExtractionAt.ofOutsideHeavyListBound
      (K := F) (Rand := PlowDimPlanePointSample K F m) (n := m)
      (B := B)
      (point := fun sample : PlowDimPlanePointSample K F m => sample.1)
      (accepts :=
        plowDimSection6FixedCoreAccept
          (K := K) (F := F) (m := m) (d0 := d0) B A c)
      (d := 2 * (m - 1) * d0)
      (τ := mrLemma9DimensionTheta K F m d0)
      (error :=
        plowDimSection6Claim1RawLoss K F m d0 -
          plowDimSection6SzipLoss F m d0)
      raw ?_
  dsimp [raw]
  exact
    plowDimSection6FixedCoreAcceptOutsideList_le_of_modifiedClaim1
      (K := K) (F := F) (m := m) (d0 := d0)
      hm B A c
      (plowDimSection6FixedCoreCanonicalRawList
        (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one)
      (by
        change Claim1 K F
          (plowDimSection6FixedCoreCanonicalPatchedSurface
            (K := K) (F := F) (m := m) (d0 := d0)
            B A c hdegree_lt_one) d0
        exact hClaim1Patched)
      htheta_pos htheta_le_four hpatch_collision

omit [Fintype Fˣ] in
/--
Under the hypotheses of
`plowDimSection6FixedCoreCanonical_lowDegreeExtractionAt_from_modifiedClaim1`: if the test
accepts at a point not explained by the canonical raw list with probability greater than
`(8m-14)θ_m - ε₀`, then some polynomial of degree at most `2(m-1)d0` agrees with `B` on at least a
`θ_m` fraction of points and is not in the canonical raw list.
-/
theorem plowDimSection6FixedCoreCanonical_newHeavyCandidate_of_unexplainedPointMass_from_modifiedClaim1
    (hm : 2 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (hdegree_lt_one :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (hClaim1Patched :
      Claim1 K F
        (plowDimSection6FixedCoreCanonicalPatchedSurface
          (K := K) (F := F) (m := m) (d0 := d0)
          B A c hdegree_lt_one) d0)
    (htheta_pos : 0 < mrLemma9DimensionTheta K F m d0)
    (htheta_le_four : mrLemma9DimensionTheta K F m d0 ≤ 4)
    (hpatch_collision :
      plowDimSection6PatchCollisionBudget F m d0 ≤
        plowDimSection6SzipLoss F m d0)
    (hunexplained :
      plowDimSection6Claim1RawLoss K F m d0 -
          plowDimSection6SzipLoss F m d0 <
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          plowDimSection6FixedCoreAccept
            (K := K) (F := F) (m := m) (d0 := d0) B A c sample ∧
            ¬ plowDimSection6FixedCoreRawPointExplained
              (K := K) (F := F) (m := m) (d0 := d0) B
              (plowDimSection6FixedCoreCanonicalRawList
                (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one)
              sample)) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ 2 * (m - 1) * d0 ∧
        mrLemma9DimensionTheta K F m d0 ≤ lowDegreeAgreementProb B P ∧
          P ∉ (plowDimSection6FixedCoreCanonicalRawList
            (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates := by
  classical
  let raw :=
    plowDimSection6FixedCoreCanonicalRawList
      (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one
  let Accept : PlowDimPlanePointSample K F m → Prop :=
    plowDimSection6FixedCoreAccept
      (K := K) (F := F) (m := m) (d0 := d0) B A c
  have hExtraction :
      LowDegreeExtractionAt
        (K := F) (Rand := PlowDimPlanePointSample K F m) (n := m)
        B
        (fun sample : PlowDimPlanePointSample K F m => sample.1)
        Accept
        (2 * (m - 1) * d0)
        (mrLemma9DimensionTheta K F m d0)
        (plowDimSection6Claim1RawLoss K F m d0 -
          plowDimSection6SzipLoss F m d0) := by
    exact
      plowDimSection6FixedCoreCanonical_lowDegreeExtractionAt_from_modifiedClaim1
        (K := K) (F := F) (m := m) (d0 := d0)
        hm B A c hdegree_lt_one hClaim1Patched htheta_pos
        htheta_le_four hpatch_collision
  have hOutside :
      plowDimSection6Claim1RawLoss K F m d0 -
          plowDimSection6SzipLoss F m d0 <
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          Accept sample ∧
            outsideLowDegreeList
              (K := F) (Rand := PlowDimPlanePointSample K F m) (n := m)
              (fun sample : PlowDimPlanePointSample K F m => sample.1)
              B raw.candidates sample) := by
    rw [← eventProb_accept_not_rawPointExplained_eq_outsideLowDegreeList
      (K := K) (F := F) (m := m) (d0 := d0) B Accept raw]
    dsimp [Accept, raw]
    exact hunexplained
  exact hExtraction.extracts raw.candidates hOutside

omit [Fintype Fˣ] in
/--
The raw full-explanation estimate of Lemma 6.1. Assume `Claim1` for the canonical patched
surface, `θ_m ≤ 4`, `2(m-1)d0/|F| ≤ θ_m²/4`, the patch-collision inequality, a nondegenerate
fiber quotient for every candidate of the canonical raw list, and the degenerate margin
`|list| · (degenerate loss) ≤ θ_m - 2ε₀`. Then with probability at least `1 - (8m-14)θ_m` the test
rejects or the sampled plane is explained by a candidate of the list.

The point/plane Schwartz–Zippel leak is bounded on nondegenerate fibers, and the degenerate
samples are absorbed by the margin, so the Lemma 9.1 constants are unchanged.
-/
theorem plowDimSection6FixedCoreCanonical_raw_full_explained_from_modifiedClaim1_of_nondegenerateFiberQuotients
    (hm : 2 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (hdegree_lt_one :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (hClaim1Patched :
      Claim1 K F
        (plowDimSection6FixedCoreCanonicalPatchedSurface
          (K := K) (F := F) (m := m) (d0 := d0)
          B A c hdegree_lt_one) d0)
    (htheta_le_four : mrLemma9DimensionTheta K F m d0 ≤ 4)
    (hplotkin_field :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤
        (mrLemma9DimensionTheta K F m d0) ^ (2 : ℕ) / 4)
    (hpatch_collision :
      plowDimSection6PatchCollisionBudget F m d0 ≤
        plowDimSection6SzipLoss F m d0)
    (hQuot :
      ∀ P : MvPolynomial (Fin m) F,
        P ∈ (plowDimSection6FixedCoreCanonicalRawList
          (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates →
          PlowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient
            (K := K) (F := F) (m := m) (d0 := d0) B A c P)
    (hdegenerate_margin :
      (((plowDimSection6FixedCoreCanonicalRawList
          (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates.card : ℝ) *
          plowDimSection6FixedCoreDegenerateLoss K F m) ≤
        mrLemma9DimensionTheta K F m d0 -
          2 * plowDimSection6SzipLoss F m d0) :
    1 - plowDimSection6Claim1RawLoss K F m d0 ≤
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
        ¬ plowDimSection6FixedCoreAccept
            (K := K) (F := F) (m := m) (d0 := d0) B A c sample ∨
          ListSoundness.goodIndexedEvent
            (plowDimSection6FixedCoreCanonicalRawList
              (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates
            (plowDimSection6FixedCoreExplains
              (K := K) (F := F) (m := m) (d0 := d0) B A c)
            sample) := by
  exact
    plowDimSection6FixedCoreCanonical_raw_full_explained_from_modifiedClaim1Raw_of_nondegenerateFiberQuotients
      (K := K) (F := F) (m := m) (d0 := d0)
      hm B A c hdegree_lt_one
      (by
        change Claim1 K F
          (plowDimSection6FixedCoreCanonicalPatchedSurface
            (K := K) (F := F) (m := m) (d0 := d0)
            B A c hdegree_lt_one) d0
        exact hClaim1Patched)
      (mrLemma9DimensionTheta_pos K F m d0)
      htheta_le_four hplotkin_field hpatch_collision hQuot hdegenerate_margin

/--
The `PlowDimLemma9FixedCoreSection6RawListCertificate` for the canonical raw list, under the
hypotheses of
`plowDimSection6FixedCoreCanonical_raw_full_explained_from_modifiedClaim1_of_nondegenerateFiberQuotients`.
-/
def plowDimLemma9FixedCoreSection6RawListCertificateOfModifiedClaim1OfNondegenerateFiberQuotients
    (hm : 2 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (hdegree_lt_one :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (hClaim1Patched :
      Claim1 K F
        (plowDimSection6FixedCoreCanonicalPatchedSurface
          (K := K) (F := F) (m := m) (d0 := d0)
          B A c hdegree_lt_one) d0)
    (htheta_le_four : mrLemma9DimensionTheta K F m d0 ≤ 4)
    (hplotkin_field :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤
        (mrLemma9DimensionTheta K F m d0) ^ (2 : ℕ) / 4)
    (hpatch_collision :
      plowDimSection6PatchCollisionBudget F m d0 ≤
        plowDimSection6SzipLoss F m d0)
    (hQuot :
      ∀ P : MvPolynomial (Fin m) F,
        P ∈ (plowDimSection6FixedCoreCanonicalRawList
          (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates →
          PlowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient
            (K := K) (F := F) (m := m) (d0 := d0) B A c P)
    (hdegenerate_margin :
      (((plowDimSection6FixedCoreCanonicalRawList
          (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates.card : ℝ) *
          plowDimSection6FixedCoreDegenerateLoss K F m) ≤
        mrLemma9DimensionTheta K F m d0 -
          2 * plowDimSection6SzipLoss F m d0) :
    PlowDimLemma9FixedCoreSection6RawListCertificate K F m d0 B A c :=
  plowDimLemma9FixedCoreSection6RawListCertificateOfCanonicalHeavyList
    (K := K) (F := F) (m := m) (d0 := d0)
    B A c hdegree_lt_one (mrLemma9DimensionTheta_pos K F m d0) hplotkin_field
    (plowDimSection6Claim1RawLoss K F m d0)
    (plowDimSection6PlotkinPruneLoss K F m d0)
    (plowDimSection6FixedCoreCanonical_raw_full_explained_from_modifiedClaim1_of_nondegenerateFiberQuotients
      (K := K) (F := F) (m := m) (d0 := d0)
      hm B A c hdegree_lt_one hClaim1Patched
      htheta_le_four hplotkin_field
      hpatch_collision hQuot hdegenerate_margin)
    (plowDimSection6FixedCoreCanonicalRawList_prune_budget
      (K := K) (F := F) (m := m) (d0 := d0)
      B hdegree_lt_one hplotkin_field)
    (plowDimSection6_total_loss_le_paper K F m d0 htheta_le_four)

end FixedCore

end

end
end PCP.MRLowDegree
