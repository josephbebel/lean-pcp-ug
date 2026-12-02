import PCP.MRLowDegree.Section9.SurfaceInduction
import PCP.MRLowDegree.Section6.FlatGeometry
import PCP.MRLowDegree.DimensionInduction.GoingUp.Geometry
import PCP.MRLowDegree.SpacePoint.FlatIndexed.Stability

/-!
# Statements of Claims 9.1.1 and 9.1.2

In Section 9 of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*,
Lemma 9.1 is proved through universal claims:

* `Claim1[k]`: every `k`-dimensional affine-subspace oracle decodes to degree
  `≤ 2(k-1)d`;
* `Claim2[k]`: every such oracle decodes to degree `≤ kd`;
* `Claim1[k] → Claim2[k]` (Claim 9.1.1);
* `Claim2[k] → Claim1[k+1]` (Claim 9.1.2).

Section 6 of the paper applies `Claim1[k]` to a modified point word, so the claim is used in
universal form, not as a statement about the original surface only.  This file states the
universal claims for flat-indexed plane-oracle surfaces, Lemma 9.1, and the three statements
the proofs of the claims rely on: list production (`PlaneOracleClaim1ToClaim2ListBoundary`),
selection (`PlaneOracleClaim1ToClaim2SelectionBoundary`) and going-up
(`PlaneOracleGoingUpBoundary`).
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.Section9 PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]

/--
The paper's Claim1[k] for flat-indexed plane-oracle surfaces: for every `k`-flat `s`, point
table `B` and plane oracle `A` satisfying `PlowDimPlaneOracleStableOnTwoFlatRestrictions`, the
surface `plowDimPlaneOracleFlatSurface s B A` satisfies `Claim1` (it decodes to degree
`≤ 2(k-1)d0`).

The hypothesis says that `A` is a *plane-table oracle*: its
nondegenerate dimension-two local answers all factor through one global
degree-`≤ d0` polynomial.  This is the paper's standing assumption that
the plane answer `A(s)` depends only on the plane `s`, not on its
representation, expressed for the represented model as
`PlowDimPlaneOracleStableOnTwoFlatRestrictions` (every represented two-flat
below `s` carries the dimension-two base witness `local_eq`; degenerate
direction pairs are charged to the error, not forced into agreement).

Without this hypothesis the dimension-two base case is false (an arbitrary
`PlowDimPlanePointOracle` can encode a high-degree point word as constant
bivariate answers, forcing consistency `= 1` with no low-degree global witness);
see the docstring of `Section9.planeOracleClaim2At_two`.
-/
def PlaneOracleClaim1At (q d0 : ℕ) : Prop :=
  ∀ {m : ℕ}
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0),
      PlowDimPlaneOracleStableOnTwoFlatRestrictions
          (K := K) (F := F) (d0 := d0) s B A →
        Claim1 K F
          (plowDimPlaneOracleFlatSurface
            (K := K) (F := F) (d0 := d0) s B A) d0

/--
The paper's Claim2[k] for flat-indexed plane-oracle surfaces: under the same plane-table
hypothesis as `PlaneOracleClaim1At`, every such surface satisfies `Claim2` (it decodes to degree
`≤ k·d0`).
-/
def PlaneOracleClaim2At (q d0 : ℕ) : Prop :=
  ∀ {m : ℕ}
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0),
      PlowDimPlaneOracleStableOnTwoFlatRestrictions
          (K := K) (F := F) (d0 := d0) s B A →
        Claim2 K F
          (plowDimPlaneOracleFlatSurface
            (K := K) (F := F) (d0 := d0) s B A) d0

/-- Paper Claim 9.1.1 in universal form: `Claim1[k] -> Claim2[k]`. -/
def PlaneOracleClaim1ToClaim2At (q d0 : ℕ) : Prop :=
  PlaneOracleClaim1At (K := K) (F := F) q d0 →
    PlaneOracleClaim2At (K := K) (F := F) q d0

/-- Paper Claim 9.1.2 in universal form: `Claim2[k] -> Claim1[k+1]`. -/
def PlaneOracleClaim2ToNextClaim1At (k d0 : ℕ) : Prop :=
  PlaneOracleClaim2At (K := K) (F := F) k d0 →
    PlaneOracleClaim1At (K := K) (F := F) (k + 1) d0

/--
The Section 6 list-production statement (Lemmas 6.1 and 6.2) in the form used by Claim 9.1.1:
given the universal Claim1[k], every flat-indexed plane-oracle surface satisfying the plane-table
hypothesis has a `CandidateList` (a short list of degree-`≤ 2(k-1)d0` candidates covering the
residual consistency).  Claim1[k] is a premise because the paper applies it to a modified point
word.
-/
def PlaneOracleClaim1ToClaim2ListBoundary (q d0 : ℕ) : Type _ :=
  PlaneOracleClaim1At (K := K) (F := F) q d0 →
    ∀ {m : ℕ}
      (s : SubfieldAffineFlat K F q m)
      (B : ManifoldAmbient F m → F)
      (A : PlowDimPlanePointOracle K F m d0),
        PlowDimPlaneOracleStableOnTwoFlatRestrictions
            (K := K) (F := F) (d0 := d0) s B A →
          CandidateList K F
            (plowDimPlaneOracleFlatSurface
              (K := K) (F := F) (d0 := d0) s B A) d0

/--
The Lemma 6.3 / Corollary 5.6 selection statement for the flat-indexed
plane-oracle model: every surface satisfying the plane-table hypothesis has a `Selection`
(from any list of candidates covering the residual consistency, a globally heavy one can be
selected).
-/
def PlaneOracleClaim1ToClaim2SelectionBoundary (q d0 : ℕ) : Prop :=
  ∀ {m : ℕ}
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0),
      PlowDimPlaneOracleStableOnTwoFlatRestrictions
          (K := K) (F := F) (d0 := d0) s B A →
        Selection K F
          (plowDimPlaneOracleFlatSurface
            (K := K) (F := F) (d0 := d0) s B A) d0

/--
The Section 8 going-up statement: for `2 ≤ k`, every `(k+1)`-dimensional flat-indexed
plane-oracle surface satisfying the plane-table hypothesis satisfies `GoingUpFor` with respect
to its represented-hyperplane restriction datum
`plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData`.
-/
def PlaneOracleGoingUpBoundary (k d0 : ℕ) : Prop :=
  ∀ {m : ℕ} (hk : 2 ≤ k)
    (s : SubfieldAffineFlat K F (k + 1) m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0),
      PlowDimPlaneOracleStableOnTwoFlatRestrictions
          (K := K) (F := F) (d0 := d0) s B A →
        GoingUpFor K F
          (plowDimPlaneOracleFlatSurface
            (K := K) (F := F) (d0 := d0) s B A) d0
          (plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
            (K := K) (F := F) (d0 := d0) hk s B A)

/-- The paper's Lemma 9.1 in flat-indexed plane-oracle form: Claim2[q] holds for every `q ≥ 2`. -/
def PlaneOracleLemma91 (d0 : ℕ) : Prop :=
  ∀ {q : ℕ}, 2 ≤ q →
    PlaneOracleClaim2At (K := K) (F := F) q d0

end

end
end PCP.MRLowDegree
