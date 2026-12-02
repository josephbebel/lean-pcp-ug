import PCP.MRLowDegree.DimensionInduction.HyperplaneRestriction
import PCP.MRLowDegree.PlanePoint.BadDirectionProbability

/-!
# Recursive geometry of pulled-back plane-oracle surfaces

This file proves the self-similarity of the plane-oracle surfaces used in the dimension induction
of Lemma 9.1 of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*.  When
an ambient point word and plane oracle are pulled back to a represented flat, restricting again to
a represented subflat gives the same surface as pulling the original oracle back to the composed
flat (`plowDimPlaneOracleFlatSurface_relative`).  Hence the induction hypothesis in lower dimension
applies directly to the pulled-back surfaces.

## Main results

* `plowDimPlaneOracleSurface_consistency_le_average_hyperplanePullbacks`: Claim 9.1.2, the
  consistency of a plane-oracle surface is at most the average consistency of its restrictions to
  represented hyperplanes.
* `plowDimPlaneOracleFlatSurface_stepFlatGeometry`: the induction step of the flat geometry for a
  pulled-back surface.
* `plowDimPlanePointOracleSurface_acceptExplainedMass_le_pointAgreement_add_bad` and its numeric
  forms: accepted-and-explained mass is at most point agreement plus the mass of degenerate
  direction pairs.
* `MRLemma9BaseClaim1Data.toClaim2`: the base case `k = 2` of Claim 2.
-/

namespace PCP.MRLowDegree
section
open DHK PCP.MRLowDegree.Section9

open PCP.Graph PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k k' m d0 : ℕ}

namespace Surface

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Two surfaces with the same `consistency`, `pointAgreement`, `planeExplainedMass` and
`acceptExplainedMass` are equal (the remaining field is a proof).
-/
theorem ext_fields
    {surface surface' : Surface F k}
    (hconsistency : surface.consistency = surface'.consistency)
    (hpointAgreement : surface.pointAgreement = surface'.pointAgreement)
    (hplaneExplainedMass :
      surface.planeExplainedMass = surface'.planeExplainedMass)
    (hacceptExplainedMass :
      surface.acceptExplainedMass = surface'.acceptExplainedMass) :
    surface = surface' := by
  cases surface with
  | mk consistency pointAgreement pointAgreement_nonneg planeExplainedMass
      acceptExplainedMass =>
      cases surface' with
      | mk consistency' pointAgreement' pointAgreement_nonneg' planeExplainedMass'
          acceptExplainedMass' =>
          simp only at hconsistency hpointAgreement hplaneExplainedMass hacceptExplainedMass
          subst consistency'
          subst pointAgreement'
          subst planeExplainedMass'
          subst acceptExplainedMass'
          simp

end Surface

namespace SubfieldAffineFlat

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Lifting a subfield direction through a relative flat is the same as first
lifting to the intermediate chart and then lifting through the ambient chart.
-/
theorem liftDirection_relative
    (s : SubfieldAffineFlat K F k m)
    (r : SubfieldAffineFlat K F k' k)
    (u : ManifoldDirection K k') :
    (s.relative r).liftDirection u =
      s.liftDirection (r.liftDirection u) := by
  ext j
  change
    (∑ i : Fin k', u i * (∑ t : Fin k, r.direction i t * s.direction t j)) =
      ∑ t : Fin k, (∑ i : Fin k', u i * r.direction i t) * s.direction t j
  calc
    (∑ i : Fin k', u i * (∑ t : Fin k, r.direction i t * s.direction t j))
        = ∑ i : Fin k', ∑ t : Fin k,
            u i * (r.direction i t * s.direction t j) := by
          apply Finset.sum_congr rfl
          intro i _hi
          rw [Finset.mul_sum]
    _ = ∑ t : Fin k, ∑ i : Fin k',
          u i * (r.direction i t * s.direction t j) := by
          rw [Finset.sum_comm]
    _ = ∑ t : Fin k, (∑ i : Fin k', u i * r.direction i t) * s.direction t j := by
          apply Finset.sum_congr rfl
          intro t _ht
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _hi
          rw [mul_assoc]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Plane samples lift through a relative flat exactly as they do by successive
lifting through the subflat and then the ambient flat.
-/
theorem liftPlanePointSample_relative
    (s : SubfieldAffineFlat K F k m)
    (r : SubfieldAffineFlat K F k' k)
    (sample : PlowDimPlanePointSample K F k') :
    (s.relative r).liftPlanePointSample sample =
      s.liftPlanePointSample (r.liftPlanePointSample sample) := by
  apply Prod.ext
  · exact SubfieldAffineFlat.relative_point s r sample.1
  · apply Prod.ext <;>
      exact liftDirection_relative s r _

end SubfieldAffineFlat

namespace PlowDimPlanePointOracle

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Nested plane-oracle pullbacks compose through the relative represented flat.
-/
theorem pullbackSubfieldAffineFlat_relative
    (s : SubfieldAffineFlat K F k m)
    (r : SubfieldAffineFlat K F k' k)
    (A : PlowDimPlanePointOracle K F m d0) :
    pullbackSubfieldAffineFlat (K := K) (F := F) (d0 := d0)
        (s.relative r) A =
      pullbackSubfieldAffineFlat (K := K) (F := F) (d0 := d0) r
        (pullbackSubfieldAffineFlat (K := K) (F := F) (d0 := d0) s A) := by
  cases A
  simp [pullbackSubfieldAffineFlat,
    SubfieldAffineFlat.liftPlanePointSample_relative]

end PlowDimPlanePointOracle

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
The plane-point surface obtained by pulling a point word `B` and a plane oracle `A` back to the
coordinate chart of a represented flat `s`.
-/
def plowDimPlaneOracleFlatSurface
    (s : SubfieldAffineFlat K F k m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0) :
    Surface F k :=
  plowDimPlanePointOracleSurface
    (K := K) (F := F) (m := k) (d0 := d0)
    (fun x : ManifoldAmbient F k => B (s.point x))
    (PlowDimPlanePointOracle.pullbackSubfieldAffineFlat
      (K := K) (F := F) (d0 := d0) s A)

omit [DecidableEq F] [Fintype Fˣ] in
/--
For any represented plane oracle and candidate `P`, the accepted-and-explained mass of `P` is at
most the point agreement of `P` plus the probability of a degenerate (linearly dependent)
direction pair.  Degenerate pairs are accepted automatically, so they cannot be forced into
agreement and are counted separately.
-/
theorem plowDimPlanePointOracleSurface_acceptExplainedMass_le_pointAgreement_add_bad
    {m : ℕ}
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (P : MvPolynomial (Fin m) F) :
    (plowDimPlanePointOracleSurface
        (K := K) (F := F) (m := m) (d0 := d0) B A).acceptExplainedMass P ≤
      (plowDimPlanePointOracleSurface
        (K := K) (F := F) (m := m) (d0 := d0) B A).pointAgreement P +
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          manifoldDirectionPairBad (K := K) (F := F) (m := m) sample) := by
  classical
  let Accept : PlowDimPlanePointSample K F m → Prop := fun sample =>
    plowDimPlanePointAccepts (K := K) (F := F) (m := m) B A sample
  let Explains : PlowDimPlanePointSample K F m → Prop := fun sample =>
    A sample = plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P sample
  let BaseAgree : PlowDimPlanePointSample K F m → Prop := fun sample =>
    B sample.1 = MvPolynomial.eval sample.1 P
  let Bad : PlowDimPlanePointSample K F m → Prop := fun sample =>
    manifoldDirectionPairBad (K := K) (F := F) (m := m) sample
  have hsubset :
      ∀ sample : PlowDimPlanePointSample K F m,
        Accept sample ∧ Explains sample → BaseAgree sample ∨ Bad sample := by
    intro sample hsample
    rcases hsample with ⟨haccept, hexpl⟩
    unfold Accept at haccept
    unfold Explains at hexpl
    unfold plowDimPlanePointAccepts at haccept
    rcases haccept with hbad | hvalue
    · exact Or.inr hbad
    · left
      unfold BaseAgree
      rw [← hvalue, hexpl]
      exact
        eval_plowDimPlanePointGlobalRestriction_base
          (K := K) (F := F) (m := m) P sample
  have hmono :
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
          Accept sample ∧ Explains sample) ≤
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          BaseAgree sample ∨ Bad sample) :=
    eventProb_mono hsubset
  have hor :
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
          BaseAgree sample ∨ Bad sample) ≤
        eventProb BaseAgree + eventProb Bad :=
    eventProb_or_le BaseAgree Bad
  have hbase :
      eventProb BaseAgree =
        (plowDimPlanePointOracleSurface
          (K := K) (F := F) (m := m) (d0 := d0) B A).pointAgreement P := by
    dsimp [BaseAgree, plowDimPlanePointOracleSurface]
    exact
      eventProb_plowDimPlanePoint_baseAgreement_eq_lowDegreeAgreementProb
        (K := K) (F := F) (m := m) B P
  calc
    (plowDimPlanePointOracleSurface
        (K := K) (F := F) (m := m) (d0 := d0) B A).acceptExplainedMass P
        = eventProb (fun sample : PlowDimPlanePointSample K F m =>
            Accept sample ∧ Explains sample) := by
          rfl
    _ ≤ eventProb (fun sample : PlowDimPlanePointSample K F m =>
          BaseAgree sample ∨ Bad sample) := hmono
    _ ≤ eventProb BaseAgree + eventProb Bad := hor
    _ =
      (plowDimPlanePointOracleSurface
        (K := K) (F := F) (m := m) (d0 := d0) B A).pointAgreement P +
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          manifoldDirectionPairBad (K := K) (F := F) (m := m) sample) := by
        rw [hbase]

omit [DecidableEq F] [Fintype Fˣ] in
/--
The accepted-and-explained mass of `P` minus the probability of a degenerate direction pair is at
most the point agreement of `P`.
-/
theorem plowDimPlanePointOracleSurface_acceptExplainedMass_sub_bad_le_pointAgreement
    {m : ℕ}
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (P : MvPolynomial (Fin m) F) :
    (plowDimPlanePointOracleSurface
        (K := K) (F := F) (m := m) (d0 := d0) B A).acceptExplainedMass P -
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          manifoldDirectionPairBad (K := K) (F := F) (m := m) sample) ≤
      (plowDimPlanePointOracleSurface
        (K := K) (F := F) (m := m) (d0 := d0) B A).pointAgreement P := by
  have hmass :=
    plowDimPlanePointOracleSurface_acceptExplainedMass_le_pointAgreement_add_bad
      (K := K) (F := F) (m := m) (d0 := d0) B A P
  linarith

omit [DecidableEq F] [Fintype Fˣ] in
/--
The numeric form of
`plowDimPlanePointOracleSurface_acceptExplainedMass_le_pointAgreement_add_bad`: for `0 < m`, the
degenerate direction pairs cost at most `2 / |K|^(m-1)`.
-/
theorem plowDimPlanePointOracleSurface_acceptExplainedMass_le_pointAgreement_add_two_div_pred
    [DecidableEq K] {m : ℕ} (hm : 0 < m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (P : MvPolynomial (Fin m) F) :
    (plowDimPlanePointOracleSurface
        (K := K) (F := F) (m := m) (d0 := d0) B A).acceptExplainedMass P ≤
      (plowDimPlanePointOracleSurface
        (K := K) (F := F) (m := m) (d0 := d0) B A).pointAgreement P +
        2 / (Fintype.card K : ℝ) ^ (m - 1) := by
  have hmass :=
    plowDimPlanePointOracleSurface_acceptExplainedMass_le_pointAgreement_add_bad
      (K := K) (F := F) (m := m) (d0 := d0) B A P
  have hbad :=
    eventProb_manifoldDirectionPairBad_le_two_div_pred
      (K := K) (F := F) (m := m) hm
  linarith

omit [DecidableEq F] [Fintype Fˣ] in
/--
The accepted-and-explained mass minus `2 / |K|^(m-1)` is at most the point agreement.
-/
theorem plowDimPlanePointOracleSurface_acceptExplainedMass_sub_two_div_pred_le_pointAgreement
    [DecidableEq K] {m : ℕ} (hm : 0 < m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (P : MvPolynomial (Fin m) F) :
    (plowDimPlanePointOracleSurface
        (K := K) (F := F) (m := m) (d0 := d0) B A).acceptExplainedMass P -
        2 / (Fintype.card K : ℝ) ^ (m - 1) ≤
      (plowDimPlanePointOracleSurface
        (K := K) (F := F) (m := m) (d0 := d0) B A).pointAgreement P := by
  have hmass :=
    plowDimPlanePointOracleSurface_acceptExplainedMass_le_pointAgreement_add_two_div_pred
      (K := K) (F := F) (m := m) (d0 := d0) hm B A P
  linarith

omit [DecidableEq F] [Fintype Fˣ] in
/--
For `m ≥ 2`, the accepted-and-explained mass of `P` is at most its point agreement plus
`mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0`, which bounds the mass of
degenerate direction pairs.
-/
theorem plowDimPlanePointOracleSurface_acceptExplainedMass_le_pointAgreement_add_planePointSoundnessScale
    {m : ℕ} (hm : 2 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (P : MvPolynomial (Fin m) F) :
    (plowDimPlanePointOracleSurface
        (K := K) (F := F) (m := m) (d0 := d0) B A).acceptExplainedMass P ≤
      (plowDimPlanePointOracleSurface
        (K := K) (F := F) (m := m) (d0 := d0) B A).pointAgreement P +
        mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 := by
  have hmass :=
    plowDimPlanePointOracleSurface_acceptExplainedMass_le_pointAgreement_add_bad
      (K := K) (F := F) (m := m) (d0 := d0) B A P
  have hbad :=
    eventProb_manifoldDirectionPairBad_le_planePointSoundnessScale
      (K := K) (F := F) (m := m) (d0 := d0) hm
  linarith

omit [DecidableEq F] [Fintype Fˣ] in
/--
The accepted-and-explained mass minus
`mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0` is at most the point
agreement.
-/
theorem plowDimPlanePointOracleSurface_acceptExplainedMass_sub_planePointSoundnessScale_le_pointAgreement
    {m : ℕ} (hm : 2 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (P : MvPolynomial (Fin m) F) :
    (plowDimPlanePointOracleSurface
        (K := K) (F := F) (m := m) (d0 := d0) B A).acceptExplainedMass P -
        mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 ≤
      (plowDimPlanePointOracleSurface
        (K := K) (F := F) (m := m) (d0 := d0) B A).pointAgreement P := by
  have hmass :=
    plowDimPlanePointOracleSurface_acceptExplainedMass_le_pointAgreement_add_planePointSoundnessScale
      (K := K) (F := F) (m := m) (d0 := d0) hm B A P
  linarith

omit [DecidableEq F] [Fintype Fˣ] in
/--
Decoding from Claim 2: for `m ≥ 2`, if Claim 2 holds for a represented plane-oracle surface and
`(8m - 10)θ ≤ error < consistency`, then some polynomial `P` of total degree at most `m * d0`
agrees with `B` on at least a `consistency - error` fraction of the points.
-/
theorem plowDimPlanePointOracleSurface_decoding_of_claim2_of_error_budget
    {m d0 : ℕ} (hm : 2 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    {error : ℝ}
    (hClaim2 :
      Claim2 K F
        (plowDimPlanePointOracleSurface
          (K := K) (F := F) (m := m) (d0 := d0) B A) d0)
    (hpositive :
      error <
        (plowDimPlanePointOracleSurface
          (K := K) (F := F) (m := m) (d0 := d0) B A).consistency)
    (hloss_le_error :
      (8 * (m : ℝ) - 10) * mrLemma9DimensionTheta K F m d0 ≤ error) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ m * d0 ∧
        (plowDimPlanePointOracleSurface
            (K := K) (F := F) (m := m) (d0 := d0) B A).consistency -
          error ≤
            lowDegreeAgreementProb B P := by
  classical
  let surface :=
    plowDimPlanePointOracleSurface
      (K := K) (F := F) (m := m) (d0 := d0) B A
  have herror_nonneg : 0 ≤ error := by
    have htheta_nonneg : 0 ≤ mrLemma9DimensionTheta K F m d0 :=
      mrLemma9DimensionTheta_nonneg K F m d0
    have hcoef_nonneg : 0 ≤ 8 * (m : ℝ) - 10 := by
      have hm_real : (2 : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast hm
      nlinarith
    nlinarith
  have hcons_pos : 0 < surface.consistency :=
    lt_of_le_of_lt herror_nonneg (by simpa [surface] using hpositive)
  rcases hClaim2 hcons_pos (le_rfl : surface.consistency ≤ surface.consistency) with
    ⟨P, hPdeg, hPagree⟩
  refine ⟨P, hPdeg, ?_⟩
  change
    surface.consistency - error ≤
      (plowDimPlanePointOracleSurface
        (K := K) (F := F) (m := m) (d0 := d0) B A).pointAgreement P
  have hbudget :
      surface.consistency - error ≤
        surface.consistency -
          (8 * (m : ℝ) - 10) * mrLemma9DimensionTheta K F m d0 := by
    linarith
  have hpoint :
      surface.consistency -
          (8 * (m : ℝ) - 10) * mrLemma9DimensionTheta K F m d0 ≤
        surface.pointAgreement P := by
    simpa [surface] using hPagree
  exact hbudget.trans (by simpa [surface] using hpoint)

omit [DecidableEq F] [Fintype Fˣ] in
/--
The acceptance probability of the plane-point test when one first samples a represented
hyperplane and then a plane-point sample in its coordinate chart, lifted to the ambient space.
-/
def plowDimPlaneOracleHyperplaneProductConsistency
    (B : ManifoldAmbient F (k + 1) → F)
    (A : PlowDimPlanePointOracle K F (k + 1) d0) : ℝ :=
  eventProb (fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
    plowDimPlanePointAccepts (K := K) (F := F) (m := k + 1) B A
      (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample))

omit [DecidableEq F] [Fintype Fˣ] in
/--
For a represented hyperplane `h`, the probability that a lifted plane-point sample is accepted
equals the consistency of the plane-oracle surface pulled back to `h`.
-/
theorem eventProb_liftPlanePointAccepts_eq_planeOracleFlatSurfaceConsistency
    (h : PlowDimRepresentedHyperplane K F k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : PlowDimPlanePointOracle K F (k + 1) d0) :
    eventProb (fun sample : PlowDimPlanePointSample K F k =>
      plowDimPlanePointAccepts (K := K) (F := F) (m := k + 1) B A
        (h.liftPlanePointSample sample)) =
      (plowDimPlaneOracleFlatSurface
        (K := K) (F := F) (d0 := d0) h B A).consistency := by
  classical
  unfold eventProb plowDimPlaneOracleFlatSurface plowDimPlanePointOracleSurface
  apply congrArg Probability.avg
  funext sample
  have hiff :=
    plowDimPlanePointAccepts_pullbackSubfieldAffineFlat
      (K := K) (F := F) (d0 := d0) h B A sample
  by_cases hpull :
      plowDimPlanePointAccepts (K := K) (F := F) (m := k)
        (fun x : ManifoldAmbient F k => B (h.point x))
        (PlowDimPlanePointOracle.pullbackSubfieldAffineFlat
          (K := K) (F := F) (d0 := d0) h A)
        sample
  · have hamb := hiff.1 hpull
    simp [hpull, hamb]
  · have hamb :
        ¬ plowDimPlanePointAccepts (K := K) (F := F) (m := k + 1) B A
          (h.liftPlanePointSample sample) := by
      intro hamb
      exact hpull (hiff.2 hamb)
    simp [hpull, hamb]

omit [DecidableEq F] [Fintype Fˣ] in
/--
The product-sampler consistency equals the average over represented hyperplanes of the
consistency of the pulled-back surfaces.
-/
theorem eventProb_hyperplaneIndex_liftPlanePointAccepts_eq_avg_planeOracleFlatSurface
    (B : ManifoldAmbient F (k + 1) → F)
    (A : PlowDimPlanePointOracle K F (k + 1) d0) :
    plowDimPlaneOracleHyperplaneProductConsistency
        (K := K) (F := F) (d0 := d0) B A =
      Probability.avg (fun i : PlowDimRepresentedHyperplaneIndex K F k =>
        (plowDimPlaneOracleFlatSurface
          (K := K) (F := F) (d0 := d0)
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i)
          B A).consistency) := by
  classical
  rw [plowDimPlaneOracleHyperplaneProductConsistency, eventProb_prod_eq_avg_right]
  apply congrArg Probability.avg
  funext i
  exact
    eventProb_liftPlanePointAccepts_eq_planeOracleFlatSurfaceConsistency
      (K := K) (F := F) (d0 := d0)
      (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i)
      B A

omit [DecidableEq F] [Fintype Fˣ] in
/--
The sampler comparison of Claim 9.1.2 for a represented plane-oracle surface, `k ≥ 2`: the
ambient consistency is at most the product-sampler consistency.  The product sampler gives at
least as much weight to degenerate direction pairs, which are accepted automatically, and on the
nondegenerate locus the two samplers agree after conditioning
(`eventProb_nonbad_le_pushforward_nonbad_add_badGap_of_conditional_cross`).
-/
theorem plowDimPlaneOracleSurface_consistency_le_hyperplaneProductConsistency
    (hk : 2 ≤ k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : PlowDimPlanePointOracle K F (k + 1) d0) :
    (plowDimPlanePointOracleSurface
      (K := K) (F := F) (m := k + 1) (d0 := d0) B A).consistency ≤
      plowDimPlaneOracleHyperplaneProductConsistency
        (K := K) (F := F) (d0 := d0) B A := by
  classical
  let : Nonempty (PlowDimRepresentedHyperplaneIndex K F k) :=
    plowDimRepresentedHyperplaneIndex_nonempty (K := K) (F := F) (k := k)
  let Event : PlowDimPlanePointSample K F (k + 1) → Prop :=
    fun sample => plowDimPlanePointAccepts (K := K) (F := F) (m := k + 1) B A sample
  let Bad : PlowDimPlanePointSample K F (k + 1) → Prop :=
    fun sample => manifoldDirectionPairBad (K := K) (F := F) (m := k + 1) sample
  have hcond :
      eventProb (fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
          Event (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample) ∧
            ¬ Bad (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample)) *
        eventProb (fun sample : PlowDimPlanePointSample K F (k + 1) =>
          ¬ Bad sample) =
      eventProb (fun sample : PlowDimPlanePointSample K F (k + 1) =>
          Event sample ∧ ¬ Bad sample) *
        eventProb (fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
          ¬ Bad (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample)) := by
    simpa [Event, Bad] using
      eventProb_plowDimRepresentedHyperplaneProductLift_nonbad_cross_eq
        (K := K) (F := F) (k := k) hk Event
  have hbad_le :
      eventProb Bad ≤
        eventProb (fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
          Bad (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample)) := by
    simpa [Bad] using
      eventProb_plowDimPlanePointSample_directionPairBad_succ_le_productLift
        (K := K) (F := F) (k := k)
  have hgood :=
    eventProb_nonbad_le_pushforward_nonbad_add_badGap_of_conditional_cross
      (φ := plowDimRepresentedHyperplaneProductLift (K := K) (F := F) (k := k))
      (E := Event) (Bad := Bad) hcond hbad_le
  have hambient_split :
      eventProb Event =
        eventProb Bad + eventProb (fun sample : PlowDimPlanePointSample K F (k + 1) =>
          Event sample ∧ ¬ Bad sample) := by
    exact eventProb_eq_bad_add_good_of_bad_imp
      (E := Event) (Bad := Bad)
      (by intro sample hbad; exact Or.inl hbad)
  have hproduct_split :
      eventProb (fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
          Event (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample)) =
        eventProb (fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
          Bad (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample)) +
        eventProb (fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
          Event (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample) ∧
            ¬ Bad (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample)) := by
    exact eventProb_eq_bad_add_good_of_bad_imp
      (E := fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
        Event (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample))
      (Bad := fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
        Bad (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample))
      (by intro sample hbad; exact Or.inl hbad)
  change eventProb Event ≤
    eventProb (fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
      Event (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample))
  rw [hambient_split, hproduct_split]
  linarith

omit [DecidableEq F] [Fintype Fˣ] in
/--
Claim 9.1.2 for a represented plane-oracle surface, `k ≥ 2`: its consistency is at most the
average consistency of its pullbacks to represented hyperplanes.
-/
theorem plowDimPlaneOracleSurface_consistency_le_average_hyperplanePullbacks
    (hk : 2 ≤ k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : PlowDimPlanePointOracle K F (k + 1) d0) :
    (plowDimPlanePointOracleSurface
      (K := K) (F := F) (m := k + 1) (d0 := d0) B A).consistency ≤
      Probability.avg (fun i : PlowDimRepresentedHyperplaneIndex K F k =>
        (plowDimPlaneOracleFlatSurface
          (K := K) (F := F) (d0 := d0)
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i)
          B A).consistency) := by
  rw [← eventProb_hyperplaneIndex_liftPlanePointAccepts_eq_avg_planeOracleFlatSurface]
  exact
    plowDimPlaneOracleSurface_consistency_le_hyperplaneProductConsistency
      (K := K) (F := F) (d0 := d0) hk B A

omit [DecidableEq F] [Fintype Fˣ] in
/--
The hyperplane restrictions of Claim 9.1.2 for a represented plane-oracle surface: the restricted
surfaces are the pullbacks to represented hyperplanes.
-/
def plowDimPlaneOracleHyperplaneRestrictionData
    (hk : 2 ≤ k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : PlowDimPlanePointOracle K F (k + 1) d0) :
    HyperplaneRestrictions F
      (plowDimPlanePointOracleSurface
        (K := K) (F := F) (m := k + 1) (d0 := d0) B A) d0 where
  Hyperplane := PlowDimRepresentedHyperplaneIndex K F k
  hyperplaneFintype := inferInstance
  restrictedSurface := fun i =>
    plowDimPlaneOracleFlatSurface
      (K := K) (F := F) (d0 := d0)
      (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i)
      B A
  consistency_le_average :=
    plowDimPlaneOracleSurface_consistency_le_average_hyperplanePullbacks
      (K := K) (F := F) (d0 := d0) hk B A

omit [DecidableEq F] [Fintype Fˣ] in
/--
Restricting a pulled-back plane-oracle surface to a represented subflat `r` gives the surface
obtained by pulling the original ambient point word and plane oracle back to the composed flat
`s.relative r`.
-/
theorem plowDimPlaneOracleFlatSurface_relative
    (s : SubfieldAffineFlat K F k m)
    (r : SubfieldAffineFlat K F k' k)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0) :
    plowDimPlaneOracleFlatSurface
        (K := K) (F := F) (d0 := d0) r
        (fun x : ManifoldAmbient F k => B (s.point x))
        (PlowDimPlanePointOracle.pullbackSubfieldAffineFlat
          (K := K) (F := F) (d0 := d0) s A) =
      plowDimPlaneOracleFlatSurface
        (K := K) (F := F) (d0 := d0) (s.relative r) B A := by
  apply Surface.ext_fields
  · simp [plowDimPlaneOracleFlatSurface, plowDimPlanePointOracleSurface,
      SubfieldAffineFlat.relative_point,
      PlowDimPlanePointOracle.pullbackSubfieldAffineFlat_relative]
  · funext P
    simp [plowDimPlaneOracleFlatSurface, plowDimPlanePointOracleSurface,
      SubfieldAffineFlat.relative_point]
  · funext P
    simp [plowDimPlaneOracleFlatSurface, plowDimPlanePointOracleSurface,
      SubfieldAffineFlat.relative_point,
      PlowDimPlanePointOracle.pullbackSubfieldAffineFlat_relative]
  · funext P
    simp [plowDimPlaneOracleFlatSurface, plowDimPlanePointOracleSurface,
      SubfieldAffineFlat.relative_point,
      PlowDimPlanePointOracle.pullbackSubfieldAffineFlat_relative]

omit [DecidableEq F] [Fintype Fˣ] in
/--
The hyperplane restrictions of Claim 9.1.2 for a pulled-back plane-oracle flat surface; the
restricted surfaces are the pullbacks to the composed flats `s.relative h`.
-/
def plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
    (hk : 2 ≤ k)
    (s : SubfieldAffineFlat K F (k + 1) m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0) :
    HyperplaneRestrictions F
      (plowDimPlaneOracleFlatSurface
        (K := K) (F := F) (d0 := d0) s B A) d0 where
  Hyperplane := PlowDimRepresentedHyperplaneIndex K F k
  hyperplaneFintype := inferInstance
  restrictedSurface := fun i =>
    plowDimPlaneOracleFlatSurface
      (K := K) (F := F) (d0 := d0)
      (s.relative
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i))
      B A
  consistency_le_average := by
    have h :=
      plowDimPlaneOracleSurface_consistency_le_average_hyperplanePullbacks
        (K := K) (F := F) (d0 := d0) hk
        (fun x : ManifoldAmbient F (k + 1) => B (s.point x))
        (PlowDimPlanePointOracle.pullbackSubfieldAffineFlat
          (K := K) (F := F) (d0 := d0) s A)
    have havg :
        Probability.avg (fun i : PlowDimRepresentedHyperplaneIndex K F k =>
          (plowDimPlaneOracleFlatSurface
            (K := K) (F := F) (d0 := d0)
            (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i)
            (fun x : ManifoldAmbient F (k + 1) => B (s.point x))
            (PlowDimPlanePointOracle.pullbackSubfieldAffineFlat
              (K := K) (F := F) (d0 := d0) s A)).consistency) =
          Probability.avg (fun i : PlowDimRepresentedHyperplaneIndex K F k =>
            (plowDimPlaneOracleFlatSurface
              (K := K) (F := F) (d0 := d0)
              (s.relative
                (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i))
              B A).consistency) := by
      apply congrArg Probability.avg
      funext i
      rw [plowDimPlaneOracleFlatSurface_relative]
    exact h.trans_eq havg

omit [Fintype Fˣ] in
/--
The induction step of the Lemma 9.1 flat geometry for a pulled-back plane-oracle flat surface on
a flat `s` of dimension `k + 1 ≥ 3`: `FlatGeometry` holds for it if it holds for every restricted
surface on a composed flat `s.relative h`, and the surface satisfies the going-up, candidate-list,
degree-collapse and selection steps (`GoingUpFor`, `CandidateList`, `DegreeCollapse`,
`Selection`).
-/
theorem plowDimPlaneOracleFlatSurface_stepFlatGeometry
    (hk : 2 ≤ k)
    (s : SubfieldAffineFlat K F (k + 1) m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (hRestrictFlat :
      ∀ i : PlowDimRepresentedHyperplaneIndex K F k,
        FlatGeometry K F d0 k
          (plowDimPlaneOracleFlatSurface
            (K := K) (F := F) (d0 := d0)
            (s.relative
              (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i))
            B A))
    (hGoingUp :
      GoingUpFor K F
        (plowDimPlaneOracleFlatSurface
          (K := K) (F := F) (d0 := d0) s B A) d0
        (plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
          (K := K) (F := F) (d0 := d0) hk s B A))
    (hList :
      Claim1 K F
          (plowDimPlaneOracleFlatSurface
            (K := K) (F := F) (d0 := d0) s B A) d0 →
        CandidateList K F
          (plowDimPlaneOracleFlatSurface
            (K := K) (F := F) (d0 := d0) s B A) d0)
    (hCollapse :
      DegreeCollapse K F
        (plowDimPlaneOracleFlatSurface
          (K := K) (F := F) (d0 := d0) s B A) d0)
    (hSelect :
      Selection K F
        (plowDimPlaneOracleFlatSurface
          (K := K) (F := F) (d0 := d0) s B A) d0) :
    FlatGeometry K F d0 (k + 1)
      (plowDimPlaneOracleFlatSurface
        (K := K) (F := F) (d0 := d0) s B A) := by
  classical
  refine
    FlatGeometry.step
      (K := K) (F := F) (d := d0) (k := k)
      hk
      (plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
        (K := K) (F := F) (d0 := d0) hk s B A)
      ?_ hGoingUp hList hCollapse hSelect
  intro i
  exact hRestrictFlat i

omit [DecidableEq F] [Fintype Fˣ] in
/--
Data for the base case `k = 2` of Claim 1 of Lemma 9.1: a polynomial `witness` of degree at most
`2d` and a mass `badMass ∈ [0, θ_2]` with `consistency ≤ pointAgreement witness + badMass`.

In dimension `2` the paper takes the plane oracle's answer on the unique plane as the global
polynomial.  The consistency of a represented surface also counts degenerate direction pairs,
which are accepted automatically; `badMass` accounts for them.
-/
structure MRLemma9BaseClaim1Data
    (K F : Type*) [Fintype K] [Field F] [Fintype F] (surface : Surface F 2)
    (d : ℕ) where
  witness : MvPolynomial (Fin 2) F
  degree_le : witness.totalDegree ≤ 2 * (2 - 1) * d
  /-- The mass charged for degenerate (linearly dependent) direction pairs; the paper charges it
  to the error term in the proof of Theorem 1. -/
  badMass : ℝ
  badMass_nonneg : 0 ≤ badMass
  /-- The consistency is at most the point agreement of `witness` plus `badMass`. -/
  consistency_le_pointAgreement_add_bad :
    surface.consistency ≤ surface.pointAgreement witness + badMass
  /-- The degenerate mass is at most `θ_2`.  (For the degenerate pairs themselves the mass is at
  most `2/|K|`, which is at most `θ_2` because `θ_2 ≥ 16 (1/|K|)^(1/8)`.) -/
  badMass_le_theta : badMass ≤ mrLemma9DimensionTheta K F 2 d

namespace MRLemma9BaseClaim1Data

omit [Field K] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
The base case `k = 2` of Claim 2 of Lemma 9.1.  For `γ ≤ consistency`,
`γ - 6θ_2 ≤ consistency - 6θ_2 ≤ pointAgreement + badMass - 6θ_2 ≤ pointAgreement`, using
`badMass ≤ θ_2`; here `6θ_2 = (8·2 - 10)θ_2` is the Claim 2 loss.  The degree bound is
`2 d0 = 2 (2 - 1) d0`.
-/
theorem toClaim2
    {surface : Surface F 2}
    (data : MRLemma9BaseClaim1Data K F surface d0) :
    Claim2 K F surface d0 := by
  intro γ _hγ_pos hγ_le
  refine ⟨data.witness, ?_, ?_⟩
  · -- The Claim 2 degree bound `k * d0` is `2 * (2 - 1) * d0`.
    have heq : 2 * d0 = 2 * (2 - 1) * d0 := by norm_num
    rw [heq]; exact data.degree_le
  · have hbad := data.consistency_le_pointAgreement_add_bad
    have hbadθ := data.badMass_le_theta
    have hθnn : 0 ≤ mrLemma9DimensionTheta K F 2 d0 :=
      mrLemma9DimensionTheta_nonneg K F 2 d0
    -- The loss is `(8·2 - 10)θ_2 = 6θ_2`.
    have hcoef : (8 * ((2 : ℕ) : ℝ) - 10) = 6 := by norm_num
    rw [hcoef]
    nlinarith [hbad, hbadθ, hθnn, hγ_le]

end MRLemma9BaseClaim1Data

omit [Fintype Fˣ] in
/--
Flat geometry for a nested pullback: `FlatGeometry` for the surface on the composed flat
`s.relative r` gives `FlatGeometry` for the surface obtained by restricting the pullback to `s`
further to `r`.
-/
theorem flatGeometry_of_relative_flatGeometry
    (s : SubfieldAffineFlat K F k m)
    (r : SubfieldAffineFlat K F k' k)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (hflat :
      FlatGeometry K F d0 k'
        (plowDimPlaneOracleFlatSurface
          (K := K) (F := F) (d0 := d0) (s.relative r) B A)) :
    FlatGeometry K F d0 k'
      (plowDimPlaneOracleFlatSurface
        (K := K) (F := F) (d0 := d0) r
        (fun x : ManifoldAmbient F k => B (s.point x))
        (PlowDimPlanePointOracle.pullbackSubfieldAffineFlat
          (K := K) (F := F) (d0 := d0) s A)) := by
  rw [plowDimPlaneOracleFlatSurface_relative]
  exact hflat

omit [DecidableEq F] [Fintype Fˣ] in
/--
The fixed-core restricted plane-oracle surface on a hyperplane `h` is, by definition, the pullback
to `h` of `B` and the patched fixed-core plane oracle.
-/
theorem plowDimFixedCoreHyperplaneRestrictedPlaneOracleSurface_eq_flatSurface
    (h : PlowDimRepresentedHyperplane K F k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F) :
    plowDimFixedCoreHyperplaneRestrictedPlaneOracleSurface
        (K := K) (F := F) (d0 := d0) h B A c =
      plowDimPlaneOracleFlatSurface
        (K := K) (F := F) (d0 := d0) h B
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) := by
  rfl

omit [Fintype Fˣ] in
/--
`FlatGeometry` for the pulled-back plane-oracle surface on a represented hyperplane `h` gives
`FlatGeometry` for the fixed-core restricted surface on `h`.
-/
theorem flatGeometry_of_fixedCoreHyperplaneRestrictedPlaneOracleFlatGeometry
    (h : PlowDimRepresentedHyperplane K F k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F)
    (hflat :
      FlatGeometry K F d0 k
        (plowDimPlaneOracleFlatSurface
          (K := K) (F := F) (d0 := d0) h B
          (deterministicPlanePointOracleOfSpacePointAtCorePatched
            (K := K) (F := F) (m := k + 1) (d0 := d0) B A c))) :
    FlatGeometry K F d0 k
      (plowDimFixedCoreHyperplaneRestrictedPlaneOracleSurface
        (K := K) (F := F) (d0 := d0) h B A c) := by
  rw [plowDimFixedCoreHyperplaneRestrictedPlaneOracleSurface_eq_flatSurface]
  exact hflat

omit [DecidableEq F] [Fintype Fˣ] in
/--
Restricting the fixed-core restricted surface on a hyperplane `h` further to a represented flat
`r` gives the surface obtained by pulling the patched ambient plane oracle back to `h.relative r`.
-/
theorem plowDimFixedCoreHyperplaneRestrictedPlaneOracleSurface_relative
    (h : PlowDimRepresentedHyperplane K F k)
    (r : SubfieldAffineFlat K F k' k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F) :
    plowDimPlaneOracleFlatSurface
        (K := K) (F := F) (d0 := d0) r
        (fun x : ManifoldAmbient F k => B (h.point x))
        (plowDimFixedCoreHyperplaneRestrictedPlaneOracle
          (K := K) (F := F) (d0 := d0) h B A c) =
      plowDimPlaneOracleFlatSurface
        (K := K) (F := F) (d0 := d0) (h.relative r) B
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) := by
  rw [plowDimFixedCoreHyperplaneRestrictedPlaneOracle]
  exact
    plowDimPlaneOracleFlatSurface_relative
      (K := K) (F := F) (d0 := d0) h r B
      (deterministicPlanePointOracleOfSpacePointAtCorePatched
        (K := K) (F := F) (m := k + 1) (d0 := d0) B A c)

omit [Fintype Fˣ] in
/--
Flat geometry for a nested fixed-core restriction: `FlatGeometry` for the pullback to the composed
flat gives `FlatGeometry` for the further restriction of the fixed-core restricted surface.
-/
theorem flatGeometry_of_fixedCoreHyperplaneNestedRelativeFlatGeometry
    (h : PlowDimRepresentedHyperplane K F k)
    (r : SubfieldAffineFlat K F k' k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F)
    (hflat :
      FlatGeometry K F d0 k'
        (plowDimPlaneOracleFlatSurface
          (K := K) (F := F) (d0 := d0) (h.relative r) B
          (deterministicPlanePointOracleOfSpacePointAtCorePatched
            (K := K) (F := F) (m := k + 1) (d0 := d0) B A c))) :
    FlatGeometry K F d0 k'
      (plowDimPlaneOracleFlatSurface
        (K := K) (F := F) (d0 := d0) r
        (fun x : ManifoldAmbient F k => B (h.point x))
        (plowDimFixedCoreHyperplaneRestrictedPlaneOracle
          (K := K) (F := F) (d0 := d0) h B A c)) := by
  rw [plowDimFixedCoreHyperplaneRestrictedPlaneOracleSurface_relative]
  exact hflat

end

end
end PCP.MRLowDegree
