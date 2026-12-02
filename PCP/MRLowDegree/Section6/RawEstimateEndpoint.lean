import PCP.MRLowDegree.Section6.DegenerateMargin
import PCP.MRLowDegree.Section6.NondegenerateQuotient

/-!
# Lemma 6.1 of Moshkovitz–Raz for the fixed-core sampler, for `m ≥ 3`

This file removes the two remaining hypotheses from the Section 6 estimates of
`PCP.MRLowDegree.Section6.ModifiedClaim1` (Moshkovitz–Raz (MR), *Sub-constant error low degree
test of almost-linear size*, Lemma 6.1) when `m ≥ 3`:

* a nondegenerate affine-plane fiber quotient exists for every candidate of the canonical raw
  list;
* the degenerate margin `|list| · (degenerate loss) ≤ θ_m - 2ε₀` holds.

A Schwartz–Zippel quotient over all plane-point samples does not exist
(`not_nonempty_plowDimSection6FixedCoreAffinePlaneFiberQuotient`), so the argument uses the
quotient on nondegenerate samples and charges the degenerate samples separately. The only
remaining hypothesis of the resulting raw-list certificate is Claim 1 for the patched word.
-/

namespace PCP.MRLowDegree
section
open DHK PCP.MRLowDegree.Section9

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller Probability Codes

noncomputable section

section FixedCore

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

omit [Fintype Fˣ] in
/--
Schwartz–Zippel part of Lemma 6.1 of MR for `m ≥ 3`: the probability that the fixed-core test
accepts at a point explained by the canonical raw list while the sampled plane is not explained by
it is at most `ε₀ + |list| · (degenerate loss)`. Nondegenerate samples contribute the
Schwartz–Zippel leak `ε₀`; degenerate samples contribute the degenerate loss once per candidate.
-/
theorem plowDimSection6FixedCoreCanonical_pointExplained_not_planeExplained_le_szip_add_card_mul_degenerateLoss_concrete
    (hm3 : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (hdegree_lt_one :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (htheta_le_four : mrLemma9DimensionTheta K F m d0 ≤ 4)
    (hplotkin_field :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤
        (mrLemma9DimensionTheta K F m d0) ^ (2 : ℕ) / 4) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        plowDimSection6FixedCoreAccept
          (K := K) (F := F) (m := m) (d0 := d0) B A c sample ∧
          plowDimSection6FixedCoreRawPointExplained
            (K := K) (F := F) (m := m) (d0 := d0) B
            (plowDimSection6FixedCoreCanonicalRawList
              (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one)
            sample ∧
          ¬ plowDimSection6FixedCoreRawPlaneExplained
            (K := K) (F := F) (m := m) (d0 := d0) B A c
            (plowDimSection6FixedCoreCanonicalRawList
              (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one)
            sample) ≤
      plowDimSection6SzipLoss F m d0 +
        (((plowDimSection6FixedCoreCanonicalRawList
            (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates.card : ℝ) *
          plowDimSection6FixedCoreDegenerateLoss K F m) := by
  exact
    plowDimSection6FixedCoreCanonical_pointExplained_not_planeExplained_le_szip_add_card_mul_degenerateLoss_of_nondegenerateFiberQuotients
      (K := K) (F := F) (m := m) (d0 := d0)
      (by omega) B A c hdegree_lt_one
      (mrLemma9DimensionTheta_pos K F m d0) htheta_le_four hplotkin_field
      (fun P hP =>
        plowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient_of_mem_canonicalRawList
          (K := K) (F := F) (m := m) (d0 := d0)
          hm3 B A c hdegree_lt_one P hP)

omit [Fintype Fˣ] in
/--
The raw full-explanation estimate of Lemma 6.1 of MR for `m ≥ 3`: assuming `Claim1` for the
canonical patched surface, `θ_m ≤ 4`, `2(m-1)d0/|F| ≤ θ_m²/4` and the patch-collision inequality,
with probability at least `1 - (8m-14)θ_m` the fixed-core test rejects or the sampled plane is
explained by a candidate of the canonical raw list. The nondegenerate quotients and the
degenerate margin are proved from `m ≥ 3`.
-/
theorem plowDimSection6FixedCoreCanonical_raw_full_explained_from_modifiedClaim1_concrete
    (hm3 : 3 ≤ m)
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
        plowDimSection6SzipLoss F m d0) :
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
  have hmargin :
      (((plowDimSection6FixedCoreCanonicalRawList
          (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates.card : ℝ) *
          plowDimSection6FixedCoreDegenerateLoss K F m) ≤
        mrLemma9DimensionTheta K F m d0 -
          2 * plowDimSection6SzipLoss F m d0 :=
    plowDimSection6CanonicalDegenerateListLoss_le_margin
      (K := K) (F := F) (m := m) (d0 := d0)
      B hdegree_lt_one hplotkin_field htheta_le_four
      (plowDimSection6DegenerateMarginBudget_of_three_le
        (K := K) (F := F) (m := m) (d0 := d0) hm3)
  exact
    plowDimSection6FixedCoreCanonical_raw_full_explained_from_modifiedClaim1_of_nondegenerateFiberQuotients
      (K := K) (F := F) (m := m) (d0 := d0)
      (by omega) B A c hdegree_lt_one hClaim1Patched
      htheta_le_four hplotkin_field hpatch_collision
      (fun P hP =>
        plowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient_of_mem_canonicalRawList
          (K := K) (F := F) (m := m) (d0 := d0)
          hm3 B A c hdegree_lt_one P hP)
      hmargin

omit [Fintype Fˣ] in
/--
The `PlowDimLemma9FixedCoreSection6RawListCertificate` for the canonical raw list when `m ≥ 3`,
under the hypotheses of
`plowDimSection6FixedCoreCanonical_raw_full_explained_from_modifiedClaim1_concrete`:
Claim 1 for the patched word, `θ_m ≤ 4`, `2(m-1)d0/|F| ≤ θ_m²/4` and the patch-collision
inequality.
-/
def plowDimLemma9FixedCoreSection6RawListCertificateOfModifiedClaim1Concrete
    (hm3 : 3 ≤ m)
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
        plowDimSection6SzipLoss F m d0) :
    PlowDimLemma9FixedCoreSection6RawListCertificate K F m d0 B A c :=
  plowDimLemma9FixedCoreSection6RawListCertificateOfCanonicalHeavyList
    (K := K) (F := F) (m := m) (d0 := d0)
    B A c hdegree_lt_one (mrLemma9DimensionTheta_pos K F m d0)
    hplotkin_field
    (plowDimSection6Claim1RawLoss K F m d0)
    (plowDimSection6PlotkinPruneLoss K F m d0)
    (plowDimSection6FixedCoreCanonical_raw_full_explained_from_modifiedClaim1_concrete
      (K := K) (F := F) (m := m) (d0 := d0)
      hm3 B A c hdegree_lt_one hClaim1Patched htheta_le_four hplotkin_field
      hpatch_collision)
    (plowDimSection6FixedCoreCanonicalRawList_prune_budget
      (K := K) (F := F) (m := m) (d0 := d0)
      B hdegree_lt_one hplotkin_field)
    (plowDimSection6_total_loss_le_paper K F m d0 htheta_le_four)

end FixedCore

end

end
end PCP.MRLowDegree
