import PCP.MRLowDegree.DimensionInduction.ListProduction
import Codes.ReedMuller.HeavyListExistence
import Codes.ReedMuller.PlotkinListBound

/-!
# Section 6 list production for the fixed-core plane sampler (Lemma 9.1)

This file specializes the abstract Section 6 list-production data
`MRLemma9Section6ListProductionData` of `PCP.MRLowDegree.DimensionInduction.ListProduction` to
the fixed-core plane sampler of Lemma 9.1 of Moshkovitz–Raz (MR), *Sub-constant error low
degree test of almost-linear size*: the plane-point test against the space-point oracle `A`
patched at a fixed core `c`.  The candidate list is the canonical heavy list of all polynomials
of degree `≤ 2(m-1)d0` with agreement at least `θ` with the point word `B`.  The structure
`PlowDimLemma9FixedCoreSection6RawListCertificate` packages this list with the Lemma 6.1
explanation estimate `raw_full_explained`, the Lemma 6.2 pruning bound and the loss bound; from
it the file derives the Plotkin size bound `|list| ≤ 2 / θ`, the degree bound, and the data
`toClaim1ToClaim2ListData`.
-/

namespace PCP.MRLowDegree
section
open DHK PCP.MRLowDegree.Section9


open scoped BigOperators
open PCP.MRLowDegree.ReedMuller Codes.ReedMuller Probability Codes

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

/-- The Section 6 acceptance event for the fixed core `c`: the plane-point test accepts the
point word `B` against the plane oracle obtained from `A` patched at `c`. -/
def plowDimSection6FixedCoreAccept
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (sample : PlowDimPlanePointSample K F m) : Prop :=
  plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
    (deterministicPlanePointOracleOfSpacePointAtCorePatched
      (K := K) (F := F) (m := m) (d0 := d0) B A c) sample

/--
The fixed-core explanation event: a global candidate `P` explains a sampled plane when its
restriction to the plane equals the patched local bivariate answer.
-/
def plowDimSection6FixedCoreExplains
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (sample : PlowDimPlanePointSample K F m) : Prop :=
  plowDimPlanePointFixedCoreExplains
    (K := K) (F := F) (m := m) (d0 := d0) B A c P sample

/--
The canonical candidate list for Section 6: all polynomials of degree `≤ 2(m - 1)d0` whose point
agreement with `B` is at least `θ = mrLemma9DimensionTheta K F m d0`.
-/
def plowDimSection6FixedCoreCanonicalRawList
    (B : ManifoldAmbient F m → F)
    (hdegree_lt_one :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1) :
    LowDegreeHeavyList (K := F) (n := m) B (2 * (m - 1) * d0)
      (mrLemma9DimensionTheta K F m d0) :=
  lowDegreeHeavyListOfDegreeLtCard
    (K := F) (n := m) (d := 2 * (m - 1) * d0) B
    (mrLemma9DimensionTheta K F m d0) hdegree_lt_one

/--
Section 6 list-production data for the fixed-core plane sampler: a heavy list `raw` at degree
`2(m-1)d0` and threshold `θ > 0`, the Plotkin condition `2(m-1)d0/|F| ≤ θ²/4`, and losses
`rawLoss`, `pruneLoss` such that

* (`raw_full_explained`, the Lemma 6.1 estimate) with probability at least `1 - rawLoss` a
  sample is rejected or explained by some candidate of `raw`;
* (`prune_budget`, Lemma 6.2) `|raw| · mrLemma9RestrictionThreshold K F m d0 ≤ pruneLoss`;
* `rawLoss + pruneLoss ≤ mrLemma9Section6ResidualLoss K F m d0`.
-/
structure PlowDimLemma9FixedCoreSection6RawListCertificate
    (K F : Type*) [Field K] [Field F] [Algebra K F]
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    (m d0 : ℕ)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F) where
  raw : LowDegreeHeavyList (K := F) (n := m) B (2 * (m - 1) * d0)
    (mrLemma9DimensionTheta K F m d0)
  theta_pos : 0 < mrLemma9DimensionTheta K F m d0
  plotkin_field :
    ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤
      (mrLemma9DimensionTheta K F m d0) ^ (2 : ℕ) / 4
  rawLoss : ℝ
  pruneLoss : ℝ
  raw_full_explained :
    1 - rawLoss ≤
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
        ¬ plowDimSection6FixedCoreAccept
            (K := K) (F := F) (m := m) (d0 := d0) B A c sample ∨
          ListSoundness.goodIndexedEvent raw.candidates
            (plowDimSection6FixedCoreExplains
              (K := K) (F := F) (m := m) (d0 := d0) B A c)
            sample)
  prune_budget :
    (raw.candidates.card : ℝ) * mrLemma9RestrictionThreshold K F m d0 ≤ pruneLoss
  total_loss_le_paper :
    rawLoss + pruneLoss ≤ mrLemma9Section6ResidualLoss K F m d0

namespace PlowDimLemma9FixedCoreSection6RawListCertificate

variable {B : ManifoldAmbient F m → F}
variable {A : DeterministicSpacePointOracle K F m d0}
variable {c : PlanePointFixedCore F}

/--
The Plotkin bound `|raw| ≤ 2 / θ` for the candidate list.
-/
theorem raw_card_bound
    (cert :
      PlowDimLemma9FixedCoreSection6RawListCertificate K F m d0 B A c) :
    (cert.raw.candidates.card : ℝ) ≤ 2 / mrLemma9DimensionTheta K F m d0 := by
  exact LowDegreeHeavyList.card_le_two_div_tau
    (K := F) (n := m) (d := 2 * (m - 1) * d0) (B := B)
    (H := cert.raw) cert.theta_pos cert.plotkin_field

/--
Every candidate has degree at most `2(m-1)d0`, the intermediate degree of Claim 9.1.1.
-/
theorem raw_degree_bound
    (cert :
      PlowDimLemma9FixedCoreSection6RawListCertificate K F m d0 B A c)
    (P : MvPolynomial (Fin m) F) (hP : P ∈ cert.raw.candidates) :
    P.totalDegree ≤ 2 * (m - 1) * d0 :=
  cert.raw.degree_mem P hP

/--
The certificate as abstract Section 6 list-production data for the fixed-core patched surface.
-/
def toSection6ListProductionData
    (cert :
      PlowDimLemma9FixedCoreSection6RawListCertificate K F m d0 B A c) :
    MRLemma9Section6ListProductionData K F
      (PlowDimPlanePointSample K F m)
      (plowDimLemma9FixedCorePatchedSurface
        (K := K) (F := F) (m := m) (d0 := d0) B A c) d0 where
  Accept :=
    plowDimSection6FixedCoreAccept
      (K := K) (F := F) (m := m) (d0 := d0) B A c
  Explains :=
    plowDimSection6FixedCoreExplains
      (K := K) (F := F) (m := m) (d0 := d0) B A c
  Raw := cert.raw.candidates
  rawLoss := cert.rawLoss
  pruneLoss := cert.pruneLoss
  raw_card_bound := cert.raw_card_bound
  raw_degree_bound := cert.raw_degree_bound
  raw_full_explained := cert.raw_full_explained
  prune_budget := cert.prune_budget
  total_loss_le_paper := cert.total_loss_le_paper
  acceptance_prob_eq := by
    rfl
  planeExplainedMass_eq := by
    intro P
    rfl
  acceptExplainedMass_eq := by
    intro P
    rfl

/--
The candidate list for Claim 2 obtained from the certificate after Lemma 6.2 pruning.
-/
def toClaim1ToClaim2ListData
    (cert :
      PlowDimLemma9FixedCoreSection6RawListCertificate K F m d0 B A c) :
    CandidateList K F
      (plowDimLemma9FixedCorePatchedSurface
        (K := K) (F := F) (m := m) (d0 := d0) B A c) d0 :=
  cert.toSection6ListProductionData.toClaim1ToClaim2ListData

end PlowDimLemma9FixedCoreSection6RawListCertificate

/--
The certificate whose list is the canonical heavy list
`plowDimSection6FixedCoreCanonicalRawList`, given the Lemma 6.1 explanation estimate, the
pruning bound and the loss bound for that list.
-/
def plowDimLemma9FixedCoreSection6RawListCertificateOfCanonicalHeavyList
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (hdegree_lt_one :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (htheta_pos : 0 < mrLemma9DimensionTheta K F m d0)
    (hplotkin_field :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤
        (mrLemma9DimensionTheta K F m d0) ^ (2 : ℕ) / 4)
    (rawLoss pruneLoss : ℝ)
    (hraw_full :
      1 - rawLoss ≤
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          ¬ plowDimSection6FixedCoreAccept
              (K := K) (F := F) (m := m) (d0 := d0) B A c sample ∨
            ListSoundness.goodIndexedEvent
              (plowDimSection6FixedCoreCanonicalRawList
                (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates
              (plowDimSection6FixedCoreExplains
                (K := K) (F := F) (m := m) (d0 := d0) B A c)
              sample))
    (hprune_budget :
      ((plowDimSection6FixedCoreCanonicalRawList
          (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates.card : ℝ) *
          mrLemma9RestrictionThreshold K F m d0 ≤ pruneLoss)
    (htotal_loss :
      rawLoss + pruneLoss ≤ mrLemma9Section6ResidualLoss K F m d0) :
    PlowDimLemma9FixedCoreSection6RawListCertificate K F m d0 B A c where
  raw :=
    plowDimSection6FixedCoreCanonicalRawList
      (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one
  theta_pos := htheta_pos
  plotkin_field := hplotkin_field
  rawLoss := rawLoss
  pruneLoss := pruneLoss
  raw_full_explained := hraw_full
  prune_budget := hprune_budget
  total_loss_le_paper := htotal_loss

end

end
end PCP.MRLowDegree
