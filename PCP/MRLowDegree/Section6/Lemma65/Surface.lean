import PCP.MRLowDegree.Section6.Lemma65.Basis
import PCP.MRLowDegree.DimensionInduction.RecursiveGeometry

/-!
# Lemma 6.5 of Moshkovitz–Raz for plane-oracle surfaces

This file instantiates the degree collapse of Lemma 6.5 of Moshkovitz–Raz (MR), *Sub-constant
error low degree test of almost-linear size*, proved as
`claim1ToClaim2DegreeCollapse_of_planeExplained`, for the two plane-oracle surfaces of the
Lemma 9.1 dimension induction: `plowDimPlanePointOracleSurface` and its restriction to a subfield
affine flat, `plowDimPlaneOracleFlatSurface`. In both cases the `planeExplainedMass` is by
definition the probability that the oracle answer equals the plane restriction of the candidate,
so the identifying hypothesis is `rfl`.

These give the `baseCollapse` and `stepCollapse` hypotheses of the flat-indexed induction in
`PCP.MRLowDegree.SpacePoint.FlatIndexed.Stability`.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.Section9 PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k m d0 : ℕ}

/--
Lemma 6.5 of MR for `plowDimPlanePointOracleSurface B A`: it satisfies `DegreeCollapse` at
degree `d0`. Its `planeExplainedMass` is by definition the explained-plane probability, so
`claim1ToClaim2DegreeCollapse_of_planeExplained` applies with the hypothesis proved by `rfl`.
-/
theorem plowDimPlanePointOracleSurface_claim1ToClaim2DegreeCollapse
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0) :
    DegreeCollapse K F
      (plowDimPlanePointOracleSurface (K := K) (F := F) (m := m) (d0 := d0) B A) d0 :=
  claim1ToClaim2DegreeCollapse_of_planeExplained
    (K := K) (F := F) (m := m) (d := d0) A
    (plowDimPlanePointOracleSurface (K := K) (F := F) (m := m) (d0 := d0) B A)
    (fun _P => rfl)

/--
Lemma 6.5 of MR for the surface `plowDimPlaneOracleFlatSurface s B A` of a subfield affine flat
`s`: it satisfies `DegreeCollapse` at degree `d0`. The surface is by definition the plane-oracle
surface of the restricted word `B ∘ s.point` and the pulled-back oracle.
-/
theorem plowDimPlaneOracleFlatSurface_claim1ToClaim2DegreeCollapse
    (s : SubfieldAffineFlat K F k m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0) :
    DegreeCollapse K F
      (plowDimPlaneOracleFlatSurface (K := K) (F := F) (d0 := d0) s B A) d0 :=
  plowDimPlanePointOracleSurface_claim1ToClaim2DegreeCollapse
    (K := K) (F := F) (m := k) (d0 := d0)
    (fun x : ManifoldAmbient F k => B (s.point x))
    (PlowDimPlanePointOracle.pullbackSubfieldAffineFlat
      (K := K) (F := F) (d0 := d0) s A)

end

end
end PCP.MRLowDegree
