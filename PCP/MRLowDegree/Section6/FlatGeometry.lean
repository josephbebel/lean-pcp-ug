import PCP.MRLowDegree.DimensionInduction.RecursiveGeometry
import PCP.MRLowDegree.DimensionInduction.ListProduction
import Codes.ReedMuller.HeavyListExistence
import Codes.ReedMuller.PlotkinListBound

/-!
# Section 6 list production for pulled-back plane oracles on flats

This file is the flat-indexed analogue of `PCP.MRLowDegree.Section6.Geometry`.  For a represented
flat `s` of dimension `q` and a plane oracle `A` on `F^m`, it pulls `A` and the point word `B`
back to the coordinate chart `F^q` of `s` and defines the finite data of Claim 9.1.1 of
Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*:

* the canonical Reed–Muller heavy list in the chart (`planeOracleFlatCanonicalRawList`);
* the plane-point acceptance and explanation events (`planeOracleFlatAccept`,
  `planeOracleFlatExplains`);
* the structure `PlaneOracleFlatSection6RawListCertificate`, which packages a heavy list with
  the Lemma 6.1 explanation estimate and the Lemma 6.2 pruning bound; and
* the conversion to `CandidateList` (`toClaim1ToClaim2ListData`).

In the paper the explanation estimate for the canonical list comes from Claim 1 in dimension
`q`, applied to a modified point word; this file only defines the data that estimate fills.
-/

namespace PCP.MRLowDegree
section
open Codes.ReedMuller PCP.MRLowDegree.ReedMuller Probability Codes Codes.ReedMuller PCP.MRLowDegree.ReedMuller Probability Codes Codes.ReedMuller PCP.MRLowDegree.ReedMuller Probability Codes PCP.MRLowDegree.Section9 Codes.ReedMuller PCP.MRLowDegree.ReedMuller Probability Codes

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {q m d0 : ℕ}

namespace Section6

/-- The point word `B` pulled back to the coordinate chart of the flat `s`: `x ↦ B (s.point x)`. -/
def planeOracleFlatWord
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F) :
    ManifoldAmbient F q → F :=
  fun x => B (s.point x)

/-- The plane oracle `A` pulled back to the coordinate chart of the flat `s`. -/
def planeOracleFlatOracle
    (s : SubfieldAffineFlat K F q m)
    (A : PlowDimPlanePointOracle K F m d0) :
    PlowDimPlanePointOracle K F q d0 :=
  PlowDimPlanePointOracle.pullbackSubfieldAffineFlat
    (K := K) (F := F) (d0 := d0) s A

/-- The Section 6 acceptance event on the chart of `s`: the plane-point test accepts the
pulled-back point word against the pulled-back plane oracle. -/
def planeOracleFlatAccept
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (sample : PlowDimPlanePointSample K F q) : Prop :=
  plowDimPlanePointAccepts (K := K) (F := F) (m := q)
    (planeOracleFlatWord (K := K) (F := F) s B)
    (planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A)
    sample

/--
The Section 6 explanation event on the chart of `s`: the restriction of the chart polynomial `P`
to the sampled plane equals the pulled-back plane oracle's answer.
-/
def planeOracleFlatExplains
    (s : SubfieldAffineFlat K F q m)
    (A : PlowDimPlanePointOracle K F m d0)
    (P : MvPolynomial (Fin q) F)
    (sample : PlowDimPlanePointSample K F q) : Prop :=
  planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A sample =
    plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := q) P sample

/--
The canonical candidate list on the chart of `s`: all polynomials in `q` variables of degree
`≤ 2(q - 1)d0` whose agreement with the pulled-back word is at least
`θ = mrLemma9DimensionTheta K F q d0`.
-/
def planeOracleFlatCanonicalRawList
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (hdegree_lt_one :
      ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1) :
    LowDegreeHeavyList (K := F) (n := q)
      (planeOracleFlatWord (K := K) (F := F) s B)
      (2 * (q - 1) * d0)
      (mrLemma9DimensionTheta K F q d0) :=
  lowDegreeHeavyListOfDegreeLtCard
    (K := F) (n := q) (d := 2 * (q - 1) * d0)
    (planeOracleFlatWord (K := K) (F := F) s B)
    (mrLemma9DimensionTheta K F q d0) hdegree_lt_one

/--
Section 6 list-production data on the chart of `s`: a heavy list `raw` at degree `2(q-1)d0` and
threshold `θ > 0`, the Plotkin condition `2(q-1)d0/|F| ≤ θ²/4`, and losses `rawLoss`,
`pruneLoss` with the Lemma 6.1 explanation estimate (`raw_full_explained`), the Lemma 6.2 pruning
bound (`prune_budget`), and `rawLoss + pruneLoss ≤ mrLemma9Section6ResidualLoss K F q d0`.
-/
structure PlaneOracleFlatSection6RawListCertificate
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0) where
  raw : LowDegreeHeavyList (K := F) (n := q)
    (planeOracleFlatWord (K := K) (F := F) s B)
    (2 * (q - 1) * d0)
    (mrLemma9DimensionTheta K F q d0)
  theta_pos : 0 < mrLemma9DimensionTheta K F q d0
  plotkin_field :
    ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤
      (mrLemma9DimensionTheta K F q d0) ^ (2 : ℕ) / 4
  rawLoss : ℝ
  pruneLoss : ℝ
  raw_full_explained :
    1 - rawLoss ≤
      eventProb (fun sample : PlowDimPlanePointSample K F q =>
        ¬ planeOracleFlatAccept
            (K := K) (F := F) (d0 := d0) s B A sample ∨
          ListSoundness.goodIndexedEvent raw.candidates
            (planeOracleFlatExplains
              (K := K) (F := F) (d0 := d0) s A)
            sample)
  prune_budget :
    (raw.candidates.card : ℝ) * mrLemma9RestrictionThreshold K F q d0 ≤ pruneLoss
  total_loss_le_paper :
    rawLoss + pruneLoss ≤ mrLemma9Section6ResidualLoss K F q d0

namespace PlaneOracleFlatSection6RawListCertificate

variable {s : SubfieldAffineFlat K F q m}
variable {B : ManifoldAmbient F m → F}
variable {A : PlowDimPlanePointOracle K F m d0}

omit [Fintype Fˣ] in
/-- The Plotkin bound `|raw| ≤ 2 / θ` for the candidate list. -/
theorem raw_card_bound
    (cert : PlaneOracleFlatSection6RawListCertificate
      (K := K) (F := F) (d0 := d0) s B A) :
    (cert.raw.candidates.card : ℝ) ≤ 2 / mrLemma9DimensionTheta K F q d0 := by
  exact LowDegreeHeavyList.card_le_two_div_tau
    (K := F) (n := q) (d := 2 * (q - 1) * d0)
    (B := planeOracleFlatWord (K := K) (F := F) s B)
    (H := cert.raw) cert.theta_pos cert.plotkin_field

omit [DecidableEq F] [Fintype Fˣ] in
/-- Every candidate has degree at most `2(q-1)d0`, the intermediate degree of Claim 9.1.1. -/
theorem raw_degree_bound
    (cert : PlaneOracleFlatSection6RawListCertificate
      (K := K) (F := F) (d0 := d0) s B A)
    (P : MvPolynomial (Fin q) F) (hP : P ∈ cert.raw.candidates) :
    P.totalDegree ≤ 2 * (q - 1) * d0 :=
  cert.raw.degree_mem P hP

/--
The certificate as abstract Section 6 list-production data for the pulled-back flat surface.
-/
def toSection6ListProductionData
    (cert : PlaneOracleFlatSection6RawListCertificate
      (K := K) (F := F) (d0 := d0) s B A) :
    MRLemma9Section6ListProductionData K F
      (PlowDimPlanePointSample K F q)
      (plowDimPlaneOracleFlatSurface
        (K := K) (F := F) (d0 := d0) s B A) d0 where
  Accept :=
    planeOracleFlatAccept (K := K) (F := F) (d0 := d0) s B A
  Explains :=
    planeOracleFlatExplains (K := K) (F := F) (d0 := d0) s A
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
    (cert : PlaneOracleFlatSection6RawListCertificate
      (K := K) (F := F) (d0 := d0) s B A) :
    CandidateList K F
      (plowDimPlaneOracleFlatSurface
        (K := K) (F := F) (d0 := d0) s B A) d0 :=
  cert.toSection6ListProductionData.toClaim1ToClaim2ListData

end PlaneOracleFlatSection6RawListCertificate

/--
The certificate whose list is the canonical heavy list `planeOracleFlatCanonicalRawList`, given
the Lemma 6.1 explanation estimate, the pruning bound and the loss bound for that list.
-/
def planeOracleFlatSection6RawListCertificateOfCanonicalHeavyList
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (hdegree_lt_one :
      ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (htheta_pos : 0 < mrLemma9DimensionTheta K F q d0)
    (hplotkin_field :
      ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤
        (mrLemma9DimensionTheta K F q d0) ^ (2 : ℕ) / 4)
    (rawLoss pruneLoss : ℝ)
    (hraw_full :
      1 - rawLoss ≤
        eventProb (fun sample : PlowDimPlanePointSample K F q =>
          ¬ planeOracleFlatAccept
              (K := K) (F := F) (d0 := d0) s B A sample ∨
            ListSoundness.goodIndexedEvent
              (planeOracleFlatCanonicalRawList
                (K := K) (F := F) (d0 := d0) s B hdegree_lt_one).candidates
              (planeOracleFlatExplains
                (K := K) (F := F) (d0 := d0) s A)
              sample))
    (hprune_budget :
      ((planeOracleFlatCanonicalRawList
          (K := K) (F := F) (d0 := d0) s B hdegree_lt_one).candidates.card : ℝ) *
          mrLemma9RestrictionThreshold K F q d0 ≤ pruneLoss)
    (htotal_loss :
      rawLoss + pruneLoss ≤ mrLemma9Section6ResidualLoss K F q d0) :
    PlaneOracleFlatSection6RawListCertificate
      (K := K) (F := F) (d0 := d0) s B A where
  raw :=
    planeOracleFlatCanonicalRawList
      (K := K) (F := F) (d0 := d0) s B hdegree_lt_one
  theta_pos := htheta_pos
  plotkin_field := hplotkin_field
  rawLoss := rawLoss
  pruneLoss := pruneLoss
  raw_full_explained := hraw_full
  prune_budget := hprune_budget
  total_loss_le_paper := htotal_loss

end Section6

end

end
end PCP.MRLowDegree
