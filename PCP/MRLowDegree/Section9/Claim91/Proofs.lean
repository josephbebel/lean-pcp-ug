import PCP.MRLowDegree.Section9.Lemma91Induction
import PCP.MRLowDegree.Section6.Lemma65.Surface

/-!
# Proofs of Claims 9.1.1, 9.1.2 and Lemma 9.1

This file proves Claim 9.1.1 and Claim 9.1.2 of Moshkovitz–Raz, *Sub-constant error low degree
test of almost-linear size*, and the resulting Lemma 9.1, from the statements of
`PCP.MRLowDegree.Section9.Claim91.Statements`, taken as hypotheses:

* the Section 6 list production of Lemmas 6.1/6.2 (`PlaneOracleClaim1ToClaim2ListBoundary`);
* the Lemma 6.3 plus Corollary 5.6 sampler selection
  (`PlaneOracleClaim1ToClaim2SelectionBoundary`);
* the Section 8 going-up step (`PlaneOracleGoingUpBoundary`).

Given those, the proofs are the Section 9 arguments:
Claim 9.1.1 is list + degree collapse + selection, Claim 9.1.2 is
hyperplane restrictions + going-up, and Lemma 9.1 is the resulting induction on the dimension.
-/

namespace PCP.MRLowDegree
section
open DHK PCP.MRLowDegree PCP.MRLowDegree.Section9

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]

namespace Section9

omit [Fintype Fˣ] in
/--
Claim 9.1.1 (`Claim1[q] → Claim2[q]`) from list production and selection.

Lemmas 6.1 and 6.2 provide the short list (`hList`); the Lemma 6.5 degree collapse
`plowDimPlaneOracleFlatSurface_claim1ToClaim2DegreeCollapse` lowers the degree of every
candidate whose plane restrictions are explained above the threshold; Lemma 6.3/Corollary 5.6
selects one globally heavy candidate (`hSelection`).
-/
theorem claim91_1_of_listSelectionBoundaries
    {q d0 : ℕ}
    (hList :
      PlaneOracleClaim1ToClaim2ListBoundary
        (K := K) (F := F) q d0)
    (hSelection :
      PlaneOracleClaim1ToClaim2SelectionBoundary
        (K := K) (F := F) q d0) :
    PlaneOracleClaim1ToClaim2At (K := K) (F := F) q d0 := by
  classical
  intro hClaim1 m s B A hstable
  let surface :=
    plowDimPlaneOracleFlatSurface
      (K := K) (F := F) (d0 := d0) s B A
  have hListData : CandidateList K F surface d0 := by
    dsimp [surface]
    exact hList hClaim1 s B A hstable
  have hCollapse : DegreeCollapse K F surface d0 := by
    dsimp [surface]
    exact
      plowDimPlaneOracleFlatSurface_claim1ToClaim2DegreeCollapse
        (K := K) (F := F) (d0 := d0) s B A
  have hSelect : Selection K F surface d0 := by
    dsimp [surface]
    exact hSelection s B A hstable
  change Claim2 K F surface d0
  exact
    claim1_to_claim2
      (K := K) (F := F) (d := d0) surface
      (hClaim1 s B A hstable) hListData hCollapse hSelect

omit [DecidableEq F] [Fintype Fˣ] in
/--
Claim 9.1.2 (`Claim2[k] → Claim1[k+1]`, for `2 ≤ k`) from the Section 8 going-up statement.

The hypothesis Claim2[k] applies to every represented hyperplane restriction of the
`(k+1)`-flat (the plane-table hypothesis restricts by
`PlowDimPlaneOracleStableOnTwoFlatRestrictions.restrict`); the going-up statement for the
restriction datum `plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData` then gives Claim1 in
dimension `k+1`.
-/
theorem claim91_2_of_goingUpBoundary
    {k d0 : ℕ} (hk : 2 ≤ k)
    (hGoingUp : PlaneOracleGoingUpBoundary (K := K) (F := F) k d0) :
    PlaneOracleClaim2ToNextClaim1At (K := K) (F := F) k d0 := by
  classical
  intro hClaim2 m s B A hstable
  let surfaceNext :=
    plowDimPlaneOracleFlatSurface
      (K := K) (F := F) (d0 := d0) s B A
  let hRestrict :=
    plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
      (K := K) (F := F) (d0 := d0) hk s B A
  have hClaim2Restrict :
      ∀ h : hRestrict.Hyperplane,
        letI := hRestrict.hyperplaneFintype
        Claim2 K F (hRestrict.restrictedSurface h) d0 := by
    intro h
    dsimp [hRestrict, plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData]
    exact hClaim2 (s.relative
      (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h)) B A
      (PlowDimPlaneOracleStableOnTwoFlatRestrictions.restrict
        (K := K) (F := F) (d0 := d0) hstable h)
  have hGoingUpRestrict :
      GoingUpFor K F surfaceNext d0 hRestrict := by
    dsimp [surfaceNext, hRestrict]
    exact hGoingUp hk s B A hstable
  change Claim1 K F surfaceNext d0
  exact
    claim2_to_next_claim1_of_restrictions
      (K := K) (F := F) (d := d0)
      surfaceNext hk hRestrict hClaim2Restrict hGoingUpRestrict

end Section9

omit [Fintype Fˣ] in
/--
Lemma 9.1 (Claim2[q] for every `q ≥ 2`) from the base case Claim2[2] and, in every dimension
`≥ 2`, the three Section 9 statements (list production, selection, going-up).
-/
theorem planeOracleLemma91_of_boundaries
    {d0 : ℕ}
    (hbase : PlaneOracleClaim2At (K := K) (F := F) 2 d0)
    (hList :
      ∀ {q : ℕ}, 2 ≤ q →
        PlaneOracleClaim1ToClaim2ListBoundary
          (K := K) (F := F) q d0)
    (hSelection :
      ∀ {q : ℕ}, 2 ≤ q →
        PlaneOracleClaim1ToClaim2SelectionBoundary
          (K := K) (F := F) q d0)
    (hGoingUp :
      ∀ {k : ℕ}, 2 ≤ k →
        PlaneOracleGoingUpBoundary (K := K) (F := F) k d0) :
    PlaneOracleLemma91 (K := K) (F := F) d0 := by
  exact
    planeOracleLemma91_of_steps
      (K := K) (F := F) (d0 := d0)
      hbase
      (fun hq =>
        Section9.claim91_1_of_listSelectionBoundaries
          (K := K) (F := F) (d0 := d0)
          (hList hq) (hSelection hq))
      (fun hk =>
        Section9.claim91_2_of_goingUpBoundary
          (K := K) (F := F) (d0 := d0) hk (hGoingUp hk))

end

end
end PCP.MRLowDegree
