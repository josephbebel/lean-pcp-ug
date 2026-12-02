import PCP.MRLowDegree.Section6.FlatGeometry
import PCP.MRLowDegree.Section6.RawEstimate
import PCP.MRLowDegree.PlanePoint.BadDirectionProbability

/-!
# Section 6 list production for pulled-back plane oracles on flats

This file proves the finite part of Claim 9.1.1 of Moshkovitz–Raz, *Sub-constant error low
degree test of almost-linear size*, for plane oracles pulled back to a represented flat `s` of
dimension `q` (the setting of `PCP.MRLowDegree.Section6.FlatGeometry`).

The central estimate is the Lemma 6.1 bound for the canonical heavy list: with probability at
least `1 - (8q-14)θ_q`, a sample is rejected or its plane is explained by a candidate
(`planeOracleFlatCanonical_raw_full_explained_from_modifiedClaim1_of_candidateNonbadLeak`).  Its
proof follows the paper:

* accepted samples whose point is not explained by the list are bounded by applying `Claim1` to
  the point word patched on explained points; a larger mass would produce a new heavy
  polynomial outside the canonical list
  (`planeOracleFlatCanonical_accept_not_rawPointExplained_le_of_modifiedClaim1`);
* samples whose point is explained but whose plane is not are bounded by a union bound over
  candidates, each contributing a Schwartz–Zippel collision on nondegenerate direction pairs,
  plus the probability `2 / |K|^{q-1}` of a degenerate pair.

The file then shows that the Plotkin pruning loss `(2/θ_q) · mrLemma9RestrictionThreshold` and
the degenerate-pair charge each cost at most `θ_q / 2`, so the total stays within the Section 6
residual loss `(8q-13)θ_q` (`plowDimSection6_total_loss_with_degenerate_le_paper`), and
assembles the candidate list for the Claim 1 → Claim 2 step
(`planeOracleFlat_claim1ToClaim2ListDataOfCanonicalRawFull`).
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Codes.ReedMuller Probability Codes PCP.MRLowDegree.ReedMuller Codes.ReedMuller Probability Codes PCP.MRLowDegree.ReedMuller Codes.ReedMuller Probability Codes PCP.MRLowDegree.ReedMuller Codes.ReedMuller Probability Codes PCP.MRLowDegree.Section9 PCP.MRLowDegree.ReedMuller Codes.ReedMuller Probability Codes

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {q m d0 : ℕ}

namespace Section6

/-! ## Canonical list events and the modified point word -/

/--
Point-level explanation by the list: at the sampled point of the pulled-back plane, the flat
point word agrees with some candidate of `raw`.
-/
def planeOracleFlatRawPointExplained
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (raw : LowDegreeHeavyList (K := F) (n := q)
      (planeOracleFlatWord (K := K) (F := F) s B)
      (2 * (q - 1) * d0)
      (mrLemma9DimensionTheta K F q d0))
    (sample : PlowDimPlanePointSample K F q) : Prop :=
  ∃ P : MvPolynomial (Fin q) F,
    P ∈ raw.candidates ∧
      planeOracleFlatWord (K := K) (F := F) s B sample.1 =
        MvPolynomial.eval sample.1 P

/--
Plane-level explanation by the list: some candidate of `raw` restricts to the local plane
answer exactly.
-/
def planeOracleFlatRawPlaneExplained
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (raw : LowDegreeHeavyList (K := F) (n := q)
      (planeOracleFlatWord (K := K) (F := F) s B)
      (2 * (q - 1) * d0)
      (mrLemma9DimensionTheta K F q d0))
    (sample : PlowDimPlanePointSample K F q) : Prop :=
  ListSoundness.goodIndexedEvent raw.candidates
    (planeOracleFlatExplains (K := K) (F := F) (d0 := d0) s A)
    sample

/--
The point/plane leak: the test accepts and the sampled point is explained by `raw`, but the
sampled local plane is not.
-/
def planeOracleFlatRawPointPlaneLeak
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (raw : LowDegreeHeavyList (K := F) (n := q)
      (planeOracleFlatWord (K := K) (F := F) s B)
      (2 * (q - 1) * d0)
      (mrLemma9DimensionTheta K F q d0))
    (sample : PlowDimPlanePointSample K F q) : Prop :=
  planeOracleFlatAccept (K := K) (F := F) (d0 := d0) s B A sample ∧
    planeOracleFlatRawPointExplained
      (K := K) (F := F) (d0 := d0) s B raw sample ∧
    ¬ planeOracleFlatRawPlaneExplained
      (K := K) (F := F) (d0 := d0) s B A raw sample

/--
The point/plane leak on samples whose direction pair is not degenerate
(`¬ manifoldDirectionPairBad`).  Only on such samples does acceptance carry information about
the point value; degenerate samples are charged to the degenerate-pair probability.
-/
def planeOracleFlatRawPointPlaneNonbadLeak
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (raw : LowDegreeHeavyList (K := F) (n := q)
      (planeOracleFlatWord (K := K) (F := F) s B)
      (2 * (q - 1) * d0)
      (mrLemma9DimensionTheta K F q d0))
    (sample : PlowDimPlanePointSample K F q) : Prop :=
  planeOracleFlatRawPointPlaneLeak
      (K := K) (F := F) (d0 := d0) s B A raw sample ∧
    ¬ manifoldDirectionPairBad (K := K) (F := F) (m := q) sample

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
On a sample with nondegenerate direction pair, acceptance together with exact explanation of
the plane by `P` forces the point word to agree with `P` at the sampled chart point.

The nondegeneracy hypothesis is needed: the test accepts degenerate direction pairs
automatically.
-/
theorem planeOracleFlatExplains_accepts_imp_baseAgreement_of_not_bad
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (P : MvPolynomial (Fin q) F)
    (sample : PlowDimPlanePointSample K F q)
    (hnotbad :
      ¬ manifoldDirectionPairBad (K := K) (F := F) (m := q) sample)
    (hAccept :
      planeOracleFlatAccept
        (K := K) (F := F) (d0 := d0) s B A sample)
    (hExplains :
      planeOracleFlatExplains
        (K := K) (F := F) (d0 := d0) s A P sample) :
    planeOracleFlatWord (K := K) (F := F) s B sample.1 =
      MvPolynomial.eval sample.1 P := by
  classical
  unfold planeOracleFlatAccept plowDimPlanePointAccepts at hAccept
  rcases hAccept with hbad | hvalue
  · exact False.elim (hnotbad hbad)
  · rw [planeOracleFlatExplains] at hExplains
    calc
      planeOracleFlatWord (K := K) (F := F) s B sample.1 =
          MvPolynomial.eval (plowDimPlanePointParam F)
            (planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A sample) := by
            exact hvalue.symm
      _ =
          MvPolynomial.eval (plowDimPlanePointParam F)
            (plowDimPlanePointGlobalRestriction
              (K := K) (F := F) (m := q) P sample) := by
            rw [hExplains]
      _ = MvPolynomial.eval sample.1 P :=
            eval_plowDimPlanePointGlobalRestriction_base
              (K := K) (F := F) (m := q) P sample

omit [DecidableEq F] [Fintype Fˣ] in
/--
On an accepted sample with nondegenerate direction pair, plane explanation by `raw` implies
point explanation by `raw`.
-/
theorem planeOracleFlatRawPlaneExplained_imp_rawPointExplained_of_accept_of_not_bad
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (raw : LowDegreeHeavyList (K := F) (n := q)
      (planeOracleFlatWord (K := K) (F := F) s B)
      (2 * (q - 1) * d0)
      (mrLemma9DimensionTheta K F q d0))
    (sample : PlowDimPlanePointSample K F q)
    (hnotbad :
      ¬ manifoldDirectionPairBad (K := K) (F := F) (m := q) sample)
    (hAccept :
      planeOracleFlatAccept
        (K := K) (F := F) (d0 := d0) s B A sample)
    (hExplained :
      planeOracleFlatRawPlaneExplained
        (K := K) (F := F) (d0 := d0) s B A raw sample) :
    planeOracleFlatRawPointExplained
      (K := K) (F := F) (d0 := d0) s B raw sample := by
  rcases hExplained with ⟨P, hPmem, hPexplains⟩
  exact ⟨P, hPmem,
    planeOracleFlatExplains_accepts_imp_baseAgreement_of_not_bad
      (K := K) (F := F) (d0 := d0)
      s B A P sample hnotbad hAccept hPexplains⟩

/--
Per-candidate point/plane leak: the test accepts and the candidate `P` agrees with the point
word at the sampled chart point, but `P` does not explain the sampled local plane.
-/
def planeOracleFlatCandidatePointPlaneLeak
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (P : MvPolynomial (Fin q) F)
    (sample : PlowDimPlanePointSample K F q) : Prop :=
  planeOracleFlatAccept (K := K) (F := F) (d0 := d0) s B A sample ∧
    planeOracleFlatWord (K := K) (F := F) s B sample.1 =
      MvPolynomial.eval sample.1 P ∧
      ¬ planeOracleFlatExplains
        (K := K) (F := F) (d0 := d0) s A P sample

/--
The bivariate discrepancy for a flat candidate leak: the sampled local plane
answer minus the restriction of the candidate to that represented plane.
-/
def planeOracleFlatCandidateDiscrepancy
    (s : SubfieldAffineFlat K F q m)
    (A : PlowDimPlanePointOracle K F m d0)
    (P : MvPolynomial (Fin q) F)
    (sample : PlowDimPlanePointSample K F q) : MvPolynomial (Fin 2) F :=
  planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A sample -
    plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := q) P sample

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
On a candidate leak sample with nondegenerate direction pair, the discrepancy vanishes at the
sampled point of the plane.
-/
theorem planeOracleFlatCandidateDiscrepancy_eval_base_eq_zero_of_leak_of_not_bad
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (P : MvPolynomial (Fin q) F)
    (sample : PlowDimPlanePointSample K F q)
    (hnotbad :
      ¬ manifoldDirectionPairBad (K := K) (F := F) (m := q) sample)
    (hleak :
      planeOracleFlatCandidatePointPlaneLeak
        (K := K) (F := F) (d0 := d0) s B A P sample) :
    MvPolynomial.eval (plowDimPlanePointParam F)
        (planeOracleFlatCandidateDiscrepancy
          (K := K) (F := F) (d0 := d0) s A P sample) = 0 := by
  classical
  have hlocal :
      MvPolynomial.eval (plowDimPlanePointParam F)
          (planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A sample) =
        planeOracleFlatWord (K := K) (F := F) s B sample.1 := by
    dsimp [planeOracleFlatCandidatePointPlaneLeak] at hleak
    unfold planeOracleFlatAccept plowDimPlanePointAccepts at hleak
    rcases hleak.1 with hbad | hvalue
    · exact False.elim (hnotbad hbad)
    · exact hvalue
  have hglobal :
      MvPolynomial.eval (plowDimPlanePointParam F)
          (plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := q) P sample) =
        planeOracleFlatWord (K := K) (F := F) s B sample.1 := by
    rw [eval_plowDimPlanePointGlobalRestriction_base]
    exact hleak.2.1.symm
  simp [planeOracleFlatCandidateDiscrepancy, hlocal, hglobal]

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
On a candidate point/plane leak, the discrepancy is nonzero.
-/
theorem planeOracleFlatCandidateDiscrepancy_ne_zero_of_leak
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (P : MvPolynomial (Fin q) F)
    (sample : PlowDimPlanePointSample K F q)
    (hleak :
      planeOracleFlatCandidatePointPlaneLeak
        (K := K) (F := F) (d0 := d0) s B A P sample) :
    planeOracleFlatCandidateDiscrepancy
        (K := K) (F := F) (d0 := d0) s A P sample ≠ 0 := by
  classical
  intro hzero
  exact hleak.2.2 (sub_eq_zero.mp (by
    simpa [planeOracleFlatCandidateDiscrepancy,
      planeOracleFlatExplains] using hzero))

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
For `q ≥ 2` and a candidate of degree `≤ 2(q-1)d0`, the discrepancy has total degree
`≤ 2(q-1)d0`.
-/
theorem planeOracleFlatCandidateDiscrepancy_totalDegree_le
    (hq : 2 ≤ q)
    (s : SubfieldAffineFlat K F q m)
    (A : PlowDimPlanePointOracle K F m d0)
    (P : MvPolynomial (Fin q) F)
    (hPdeg : P.totalDegree ≤ 2 * (q - 1) * d0)
    (sample : PlowDimPlanePointSample K F q) :
    (planeOracleFlatCandidateDiscrepancy
        (K := K) (F := F) (d0 := d0) s A P sample).totalDegree ≤
      2 * (q - 1) * d0 := by
  classical
  have hlocal :
      (planeOracleFlatOracle
          (K := K) (F := F) (d0 := d0) s A sample).totalDegree ≤ d0 :=
    (planeOracleFlatOracle
      (K := K) (F := F) (d0 := d0) s A).degree_le sample
  have hd0_le : d0 ≤ 2 * (q - 1) * d0 := by
    have hcoef : 1 ≤ 2 * (q - 1) := by omega
    simpa using Nat.mul_le_mul_right d0 hcoef
  have hglobal :
      (plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := q) P sample).totalDegree ≤
        2 * (q - 1) * d0 :=
    (plowDimPlanePointGlobalRestriction_totalDegree_le
      (K := K) (F := F) (m := q) P sample).trans hPdeg
  exact
    (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (hlocal.trans hd0_le) hglobal)

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
A candidate leak sample with nondegenerate direction pair yields a nonzero bivariate
discrepancy of degree `≤ 2(q-1)d0` that vanishes at the sampled point.
-/
theorem planeOracleFlatCandidateLeak_imp_discrepancyData_of_not_bad
    (hq : 2 ≤ q)
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (P : MvPolynomial (Fin q) F)
    (hPdeg : P.totalDegree ≤ 2 * (q - 1) * d0)
    (sample : PlowDimPlanePointSample K F q)
    (hnotbad :
      ¬ manifoldDirectionPairBad (K := K) (F := F) (m := q) sample)
    (hleak :
      planeOracleFlatCandidatePointPlaneLeak
        (K := K) (F := F) (d0 := d0) s B A P sample) :
    let R :=
      planeOracleFlatCandidateDiscrepancy
        (K := K) (F := F) (d0 := d0) s A P sample
    R ≠ 0 ∧ R.totalDegree ≤ 2 * (q - 1) * d0 ∧
      MvPolynomial.eval (plowDimPlanePointParam F) R = 0 := by
  dsimp
  exact
    ⟨planeOracleFlatCandidateDiscrepancy_ne_zero_of_leak
        (K := K) (F := F) (d0 := d0) s B A P sample hleak,
      planeOracleFlatCandidateDiscrepancy_totalDegree_le
        (K := K) (F := F) (d0 := d0) hq s A P hPdeg sample,
      planeOracleFlatCandidateDiscrepancy_eval_base_eq_zero_of_leak_of_not_bad
        (K := K) (F := F) (d0 := d0) s B A P sample hnotbad hleak⟩

/-! ### Nondegenerate fibers for the per-candidate Schwartz–Zippel bound -/

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Flat plane-point samples whose direction pair is not degenerate. -/
abbrev PlowDimPlaneFlatNondegenerateSample :=
  {sample : PlowDimPlanePointSample K F q //
    ¬ manifoldDirectionPairBad (K := K) (F := F) (m := q) sample}

omit [Fintype Fˣ] in
instance plowDimPlaneFlatNondegenerateSampleFintype :
    Fintype (PlowDimPlaneFlatNondegenerateSample (K := K) (F := F) (q := q)) := by
  classical
  unfold PlowDimPlaneFlatNondegenerateSample
  infer_instance

/--
Flat analogue of `PlowDimSection6FixedCoreNondegenerateCandidateLeakFiberSzipData`: a
factorization of the nondegenerate flat plane-point samples as `Fiber × (Fin 2 → F)` (exposing
the free bivariate coordinate of the sampled plane), together with, for each fiber, a nonzero
bivariate discrepancy of degree `≤ 2(q-1)d0` that vanishes at the bivariate coordinate of every
nondegenerate leak sample of the candidate `P`.

This is the per-candidate Schwartz–Zippel set-up of the list-decoding part of Lemma 6.1; the
fixed-core analogue is built in
`plowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient_of_mem_canonicalRawList`.
-/
structure PlowDimPlaneFlatNondegenerateCandidateLeakFiberSzipData
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (P : MvPolynomial (Fin q) F) where
  Fiber : Type*
  fiberFintype : Fintype Fiber
  fiberNonempty : Nonempty Fiber
  sampleEquiv :
    PlowDimPlaneFlatNondegenerateSample (K := K) (F := F) (q := q) ≃
      Fiber × (Fin 2 → F)
  discrepancy : Fiber → MvPolynomial (Fin 2) F
  discrepancy_ne : ∀ fiber : Fiber, discrepancy fiber ≠ 0
  discrepancy_totalDegree_le :
    ∀ fiber : Fiber, (discrepancy fiber).totalDegree ≤ 2 * (q - 1) * d0
  leak_imp_root :
    ∀ sample : PlowDimPlaneFlatNondegenerateSample (K := K) (F := F) (q := q),
      planeOracleFlatCandidatePointPlaneLeak
        (K := K) (F := F) (d0 := d0) s B A P sample.1 →
        MvPolynomial.eval (sampleEquiv sample).2
          (discrepancy (sampleEquiv sample).1) = 0

omit [DecidableEq F] [Fintype Fˣ] in
/--
Per-candidate nondegenerate leak bound: given the fiber data, the probability of a
nondegenerate leak sample of `P` is at most the Schwartz–Zippel collision rate
`2(q-1)d0/|F|`.  This is the flat analogue of
`plowDimSection6FixedCoreNondegenerateCandidatePointPlaneLeak_le_candidateSzipCollision`, proved
from `eventProb_fiber_bivariate_root_le_degree_div_card`.
-/
theorem planeOracleFlatCandidateNonbadLeak_le_candidateSzipCollision_of_fiberSzipData
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (P : MvPolynomial (Fin q) F)
    (data :
      PlowDimPlaneFlatNondegenerateCandidateLeakFiberSzipData
        (K := K) (F := F) (d0 := d0) s B A P) :
    eventProb (fun sample : PlowDimPlanePointSample K F q =>
        planeOracleFlatCandidatePointPlaneLeak
          (K := K) (F := F) (d0 := d0) s B A P sample ∧
        ¬ manifoldDirectionPairBad (K := K) (F := F) (m := q) sample) ≤
      plowDimSection6CandidateSzipCollision F q d0 := by
  classical
  let := data.fiberFintype
  let := data.fiberNonempty
  -- Restrict to the nondependent subtype, then transport along `sampleEquiv`.
  have hsubtype :
      eventProb (fun sample : PlowDimPlanePointSample K F q =>
          planeOracleFlatCandidatePointPlaneLeak
            (K := K) (F := F) (d0 := d0) s B A P sample ∧
          ¬ manifoldDirectionPairBad (K := K) (F := F) (m := q) sample) ≤
        eventProb (fun sample :
            PlowDimPlaneFlatNondegenerateSample (K := K) (F := F) (q := q) =>
          planeOracleFlatCandidatePointPlaneLeak
            (K := K) (F := F) (d0 := d0) s B A P sample.1) :=
    eventProb_event_and_subtype_le
      (Ω := PlowDimPlanePointSample K F q)
      (Q := fun sample => ¬ manifoldDirectionPairBad
        (K := K) (F := F) (m := q) sample)
      (E := planeOracleFlatCandidatePointPlaneLeak
        (K := K) (F := F) (d0 := d0) s B A P)
  let Bad : data.Fiber × (Fin 2 → F) → Prop := fun sample =>
    planeOracleFlatCandidatePointPlaneLeak
      (K := K) (F := F) (d0 := d0) s B A P
      (data.sampleEquiv.symm sample).1
  have htransport :
      eventProb (fun sample :
          PlowDimPlaneFlatNondegenerateSample (K := K) (F := F) (q := q) =>
        planeOracleFlatCandidatePointPlaneLeak
          (K := K) (F := F) (d0 := d0) s B A P sample.1) =
        eventProb Bad :=
    eventProb_equiv data.sampleEquiv
      (fun sample :
          PlowDimPlaneFlatNondegenerateSample (K := K) (F := F) (q := q) =>
        planeOracleFlatCandidatePointPlaneLeak
          (K := K) (F := F) (d0 := d0) s B A P sample.1)
      Bad
      (by intro sample; simp [Bad])
  have hroot :
      ∀ sample : data.Fiber × (Fin 2 → F),
        Bad sample →
          MvPolynomial.eval sample.2 (data.discrepancy sample.1) = 0 := by
    intro sample hsample
    have h := data.leak_imp_root (data.sampleEquiv.symm sample) hsample
    simpa [Bad] using h
  have hsz :
      eventProb Bad ≤
        (((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) :=
    eventProb_fiber_bivariate_root_le_degree_div_card
      (F := F) (D := 2 * (q - 1) * d0)
      Bad data.discrepancy data.discrepancy_ne
      data.discrepancy_totalDegree_le hroot
  have hcollision :
      (((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) =
        plowDimSection6CandidateSzipCollision F q d0 := by
    simp [plowDimSection6CandidateSzipCollision, Nat.cast_mul]
    ring
  exact hsubtype.trans (htransport.trans_le (hsz.trans_eq hcollision))

omit [DecidableEq F] [Fintype Fˣ] in
/--
Union bound: if every candidate's leak has probability at most `δ`, then accepted samples whose
point is explained but whose plane is not have probability at most `|raw| · δ`.
-/
theorem eventProb_planeOracleFlat_accept_rawPointExplained_not_rawPlaneExplained_le_card_mul_candidateLeak
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (raw : LowDegreeHeavyList (K := F) (n := q)
      (planeOracleFlatWord (K := K) (F := F) s B)
      (2 * (q - 1) * d0)
      (mrLemma9DimensionTheta K F q d0))
    {δ : ℝ}
    (hCandidate :
      ∀ P : MvPolynomial (Fin q) F, P ∈ raw.candidates →
        eventProb (planeOracleFlatCandidatePointPlaneLeak
          (K := K) (F := F) (d0 := d0) s B A P) ≤ δ) :
    eventProb (fun sample : PlowDimPlanePointSample K F q =>
        planeOracleFlatAccept
          (K := K) (F := F) (d0 := d0) s B A sample ∧
          planeOracleFlatRawPointExplained
            (K := K) (F := F) (d0 := d0) s B raw sample ∧
          ¬ planeOracleFlatRawPlaneExplained
            (K := K) (F := F) (d0 := d0) s B A raw sample) ≤
      (raw.candidates.card : ℝ) * δ := by
  classical
  let CandidateLeak : MvPolynomial (Fin q) F → PlowDimPlanePointSample K F q → Prop :=
    planeOracleFlatCandidatePointPlaneLeak
      (K := K) (F := F) (d0 := d0) s B A
  have hsubset :
      ∀ sample : PlowDimPlanePointSample K F q,
        planeOracleFlatAccept
            (K := K) (F := F) (d0 := d0) s B A sample ∧
            planeOracleFlatRawPointExplained
              (K := K) (F := F) (d0 := d0) s B raw sample ∧
            ¬ planeOracleFlatRawPlaneExplained
              (K := K) (F := F) (d0 := d0) s B A raw sample →
          ListSoundness.goodIndexedEvent raw.candidates CandidateLeak sample := by
    intro sample hsample
    rcases hsample.2.1 with ⟨P, hPmem, hPbase⟩
    refine ⟨P, hPmem, ?_⟩
    refine ⟨hsample.1, hPbase, ?_⟩
    intro hExplain
    exact hsample.2.2 ⟨P, hPmem, hExplain⟩
  have hmono :
      eventProb (fun sample : PlowDimPlanePointSample K F q =>
          planeOracleFlatAccept
            (K := K) (F := F) (d0 := d0) s B A sample ∧
            planeOracleFlatRawPointExplained
              (K := K) (F := F) (d0 := d0) s B raw sample ∧
            ¬ planeOracleFlatRawPlaneExplained
              (K := K) (F := F) (d0 := d0) s B A raw sample) ≤
        eventProb (fun sample : PlowDimPlanePointSample K F q =>
          ListSoundness.goodIndexedEvent raw.candidates CandidateLeak sample) :=
    eventProb_mono hsubset
  have hindexed :
      eventProb (fun sample : PlowDimPlanePointSample K F q =>
          ListSoundness.goodIndexedEvent raw.candidates CandidateLeak sample) ≤
        (raw.candidates.card : ℝ) * δ :=
    ListSoundness.goodIndexedEvent_prob_le_card_mul raw.candidates CandidateLeak hCandidate
  exact hmono.trans hindexed

omit [DecidableEq F] [Fintype Fˣ] in
/--
The point/plane leak is at most its nondegenerate part plus the probability of a degenerate
direction pair.
-/
theorem eventProb_planeOracleFlatRawPointPlaneLeak_le_nonbad_add_bad
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (raw : LowDegreeHeavyList (K := F) (n := q)
      (planeOracleFlatWord (K := K) (F := F) s B)
      (2 * (q - 1) * d0)
      (mrLemma9DimensionTheta K F q d0)) :
    eventProb (planeOracleFlatRawPointPlaneLeak
        (K := K) (F := F) (d0 := d0) s B A raw) ≤
      eventProb (planeOracleFlatRawPointPlaneNonbadLeak
        (K := K) (F := F) (d0 := d0) s B A raw) +
      eventProb (fun sample : PlowDimPlanePointSample K F q =>
        manifoldDirectionPairBad (K := K) (F := F) (m := q) sample) := by
  classical
  have hmono :
      eventProb (planeOracleFlatRawPointPlaneLeak
          (K := K) (F := F) (d0 := d0) s B A raw) ≤
        eventProb (fun sample : PlowDimPlanePointSample K F q =>
          planeOracleFlatRawPointPlaneNonbadLeak
            (K := K) (F := F) (d0 := d0) s B A raw sample ∨
          manifoldDirectionPairBad (K := K) (F := F) (m := q) sample) := by
    apply eventProb_mono
    intro sample hleak
    by_cases hbad :
        manifoldDirectionPairBad (K := K) (F := F) (m := q) sample
    · exact Or.inr hbad
    · exact Or.inl ⟨hleak, hbad⟩
  exact hmono.trans (eventProb_or_le _ _)

omit [DecidableEq F] [Fintype Fˣ] in
/--
Union bound on nondegenerate samples: if every candidate's nondegenerate leak has probability at
most `δ`, the nondegenerate point/plane leak has probability at most `|raw| · δ`.
-/
theorem eventProb_planeOracleFlatRawPointPlaneNonbadLeak_le_card_mul_candidateNonbadLeak
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (raw : LowDegreeHeavyList (K := F) (n := q)
      (planeOracleFlatWord (K := K) (F := F) s B)
      (2 * (q - 1) * d0)
      (mrLemma9DimensionTheta K F q d0))
    {δ : ℝ}
    (hCandidate :
      ∀ P : MvPolynomial (Fin q) F, P ∈ raw.candidates →
        eventProb (fun sample : PlowDimPlanePointSample K F q =>
          planeOracleFlatCandidatePointPlaneLeak
              (K := K) (F := F) (d0 := d0) s B A P sample ∧
            ¬ manifoldDirectionPairBad (K := K) (F := F) (m := q) sample) ≤ δ) :
    eventProb (planeOracleFlatRawPointPlaneNonbadLeak
        (K := K) (F := F) (d0 := d0) s B A raw) ≤
      (raw.candidates.card : ℝ) * δ := by
  classical
  let CandidateNonbadLeak :
      MvPolynomial (Fin q) F → PlowDimPlanePointSample K F q → Prop :=
    fun P sample =>
      planeOracleFlatCandidatePointPlaneLeak
          (K := K) (F := F) (d0 := d0) s B A P sample ∧
        ¬ manifoldDirectionPairBad (K := K) (F := F) (m := q) sample
  have hsubset :
      ∀ sample : PlowDimPlanePointSample K F q,
        planeOracleFlatRawPointPlaneNonbadLeak
            (K := K) (F := F) (d0 := d0) s B A raw sample →
          ListSoundness.goodIndexedEvent raw.candidates CandidateNonbadLeak sample := by
    intro sample hsample
    rcases hsample.1.2.1 with ⟨P, hPmem, hPbase⟩
    refine ⟨P, hPmem, ?_⟩
    refine ⟨⟨hsample.1.1, hPbase, ?_⟩, hsample.2⟩
    intro hExplain
    exact hsample.1.2.2 ⟨P, hPmem, hExplain⟩
  have hmono :
      eventProb (planeOracleFlatRawPointPlaneNonbadLeak
          (K := K) (F := F) (d0 := d0) s B A raw) ≤
        eventProb (fun sample : PlowDimPlanePointSample K F q =>
          ListSoundness.goodIndexedEvent raw.candidates CandidateNonbadLeak sample) :=
    eventProb_mono hsubset
  have hindexed :
      eventProb (fun sample : PlowDimPlanePointSample K F q =>
          ListSoundness.goodIndexedEvent raw.candidates CandidateNonbadLeak sample) ≤
        (raw.candidates.card : ℝ) * δ :=
    ListSoundness.goodIndexedEvent_prob_le_card_mul raw.candidates CandidateNonbadLeak hCandidate
  exact hmono.trans hindexed

omit [Fintype Fˣ] in
/--
Lemma 6.1 union bound for the canonical list: if `θ_q ≤ 4` and every candidate's nondegenerate
leak is at most the collision rate `2(q-1)d0/|F| = ε₀²`, then the nondegenerate point/plane leak
of the canonical list is at most `ε₀ = plowDimSection6SzipLoss F q d0`.

This is the line `Pr[C ∧ P | ¬S] ≤ t·d'/|F| ≤ ε₀` of the proof of Lemma 6.1: the canonical list
has at most `2/θ_q` members, so the union costs at most `(2/θ_q)·ε₀² ≤ ε₀`
(`plowDimSection6_card_mul_candidateSzipCollision_le_szipLoss`).  Degenerate direction pairs
(`manifoldDirectionPairBad`) are excluded from the event; their probability is charged
separately.
-/
theorem eventProb_planeOracleFlatCanonicalRawPointPlaneNonbadLeak_le_szipLoss
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (hdegree_lt_one :
      ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (htheta_le_four : mrLemma9DimensionTheta K F q d0 ≤ 4)
    (hCandidate :
      ∀ P : MvPolynomial (Fin q) F,
        P ∈ (planeOracleFlatCanonicalRawList
            (K := K) (F := F) (d0 := d0) s B hdegree_lt_one).candidates →
          eventProb (fun sample : PlowDimPlanePointSample K F q =>
            planeOracleFlatCandidatePointPlaneLeak
                (K := K) (F := F) (d0 := d0) s B A P sample ∧
              ¬ manifoldDirectionPairBad
                (K := K) (F := F) (m := q) sample) ≤
            plowDimSection6CandidateSzipCollision F q d0) :
    eventProb (planeOracleFlatRawPointPlaneNonbadLeak
        (K := K) (F := F) (d0 := d0) s B A
        (planeOracleFlatCanonicalRawList
          (K := K) (F := F) (d0 := d0) s B hdegree_lt_one)) ≤
      plowDimSection6SzipLoss F q d0 := by
  classical
  set raw :=
    planeOracleFlatCanonicalRawList
      (K := K) (F := F) (d0 := d0) s B hdegree_lt_one with hraw
  have htheta_pos : 0 < mrLemma9DimensionTheta K F q d0 :=
    mrLemma9DimensionTheta_pos K F q d0
  have hcard :
      (raw.candidates.card : ℝ) ≤ 2 / mrLemma9DimensionTheta K F q d0 := by
    rw [hraw]
    exact
      LowDegreeHeavyList.card_le_two_div_tau
        (K := F) (n := q) (d := 2 * (q - 1) * d0)
        (B := planeOracleFlatWord (K := K) (F := F) s B)
        (τ := mrLemma9DimensionTheta K F q d0)
        (planeOracleFlatCanonicalRawList
          (K := K) (F := F) (d0 := d0) s B hdegree_lt_one)
        htheta_pos
        (mrLemma9Section6PlotkinFieldBudget K F q d0 htheta_le_four)
  have hcollision_nonneg :
      0 ≤ plowDimSection6CandidateSzipCollision F q d0 :=
    plowDimSection6CandidateSzipCollision_nonneg F q d0
  -- Union bound over the canonical raw list at the per-candidate collision rate.
  have hUnion :
      eventProb (planeOracleFlatRawPointPlaneNonbadLeak
          (K := K) (F := F) (d0 := d0) s B A raw) ≤
        (raw.candidates.card : ℝ) *
          plowDimSection6CandidateSzipCollision F q d0 :=
    eventProb_planeOracleFlatRawPointPlaneNonbadLeak_le_card_mul_candidateNonbadLeak
      (K := K) (F := F) (d0 := d0) s B A raw
      (by
        intro P hPmem
        rw [hraw] at hPmem
        exact hCandidate P hPmem)
  -- Plotkin size × collision rate ≤ ε₀.
  have hLeak :
      (raw.candidates.card : ℝ) *
          plowDimSection6CandidateSzipCollision F q d0 ≤
        plowDimSection6SzipLoss F q d0 :=
    plowDimSection6_card_mul_candidateSzipCollision_le_szipLoss
      (K := K) (F := F) (m := q) (d0 := d0)
      hcard htheta_pos htheta_le_four
  exact hUnion.trans hLeak

omit [DecidableEq F] [Fintype Fˣ] in
/--
If every candidate's nondegenerate leak has probability at most `δ`, the point/plane leak is
at most `|raw| · δ` plus the probability of a degenerate direction pair.
-/
theorem eventProb_planeOracleFlatRawPointPlaneLeak_le_card_mul_candidateNonbadLeak_add_bad
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (raw : LowDegreeHeavyList (K := F) (n := q)
      (planeOracleFlatWord (K := K) (F := F) s B)
      (2 * (q - 1) * d0)
      (mrLemma9DimensionTheta K F q d0))
    {δ : ℝ}
    (hCandidate :
      ∀ P : MvPolynomial (Fin q) F, P ∈ raw.candidates →
        eventProb (fun sample : PlowDimPlanePointSample K F q =>
          planeOracleFlatCandidatePointPlaneLeak
              (K := K) (F := F) (d0 := d0) s B A P sample ∧
            ¬ manifoldDirectionPairBad (K := K) (F := F) (m := q) sample) ≤ δ) :
    eventProb (planeOracleFlatRawPointPlaneLeak
        (K := K) (F := F) (d0 := d0) s B A raw) ≤
      (raw.candidates.card : ℝ) * δ +
      eventProb (fun sample : PlowDimPlanePointSample K F q =>
        manifoldDirectionPairBad (K := K) (F := F) (m := q) sample) := by
  classical
  exact
    (eventProb_planeOracleFlatRawPointPlaneLeak_le_nonbad_add_bad
      (K := K) (F := F) (d0 := d0) s B A raw).trans
      (add_le_add_left
        (eventProb_planeOracleFlatRawPointPlaneNonbadLeak_le_card_mul_candidateNonbadLeak
          (K := K) (F := F) (d0 := d0) s B A raw hCandidate)
        _)

omit [DecidableEq F] [Fintype Fˣ] in
/--
For `q > 0`: if every candidate's nondegenerate leak has probability at most `δ`, the
point/plane leak is at most `|raw| · δ + 2 / |K|^(q-1)`.
-/
theorem eventProb_planeOracleFlatRawPointPlaneLeak_le_card_mul_candidateNonbadLeak_add_two_div_pred
    (hq_pos : 0 < q)
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (raw : LowDegreeHeavyList (K := F) (n := q)
      (planeOracleFlatWord (K := K) (F := F) s B)
      (2 * (q - 1) * d0)
      (mrLemma9DimensionTheta K F q d0))
    {δ : ℝ}
    (hCandidate :
      ∀ P : MvPolynomial (Fin q) F, P ∈ raw.candidates →
        eventProb (fun sample : PlowDimPlanePointSample K F q =>
          planeOracleFlatCandidatePointPlaneLeak
              (K := K) (F := F) (d0 := d0) s B A P sample ∧
            ¬ manifoldDirectionPairBad (K := K) (F := F) (m := q) sample) ≤ δ) :
    eventProb (planeOracleFlatRawPointPlaneLeak
        (K := K) (F := F) (d0 := d0) s B A raw) ≤
      (raw.candidates.card : ℝ) * δ +
        2 / (Fintype.card K : ℝ) ^ (q - 1) := by
  classical
  exact
    (eventProb_planeOracleFlatRawPointPlaneLeak_le_card_mul_candidateNonbadLeak_add_bad
      (K := K) (F := F) (d0 := d0) s B A raw hCandidate).trans
      (add_le_add_right
        (eventProb_manifoldDirectionPairBad_le_two_div_pred
          (K := K) (F := F) (m := q) hq_pos)
        _)

omit [DecidableEq F] [Fintype Fˣ] in
/--
Point-unexplained for a flat raw list is exactly the
`outsideLowDegreeList` event at the sampled chart point.
-/
theorem not_planeOracleFlatRawPointExplained_iff_outsideLowDegreeList
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (raw : LowDegreeHeavyList (K := F) (n := q)
      (planeOracleFlatWord (K := K) (F := F) s B)
      (2 * (q - 1) * d0)
      (mrLemma9DimensionTheta K F q d0))
    (sample : PlowDimPlanePointSample K F q) :
    ¬ planeOracleFlatRawPointExplained
        (K := K) (F := F) (d0 := d0) s B raw sample ↔
      outsideLowDegreeList
        (K := F) (Rand := PlowDimPlanePointSample K F q) (n := q)
        (fun sample : PlowDimPlanePointSample K F q => sample.1)
        (planeOracleFlatWord (K := K) (F := F) s B)
        raw.candidates sample := by
  constructor
  · intro hnot P hPmem hPbase
    exact hnot ⟨P, hPmem, hPbase⟩
  · intro hout hpoint
    rcases hpoint with ⟨P, hPmem, hPbase⟩
    exact hout P hPmem hPbase

omit [DecidableEq F] [Fintype Fˣ] in
/--
Probability form of
`not_planeOracleFlatRawPointExplained_iff_outsideLowDegreeList`.
-/
theorem eventProb_planeOracleFlatAccept_not_rawPointExplained_eq_outsideLowDegreeList
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (Accept : PlowDimPlanePointSample K F q → Prop)
    (raw : LowDegreeHeavyList (K := F) (n := q)
      (planeOracleFlatWord (K := K) (F := F) s B)
      (2 * (q - 1) * d0)
      (mrLemma9DimensionTheta K F q d0)) :
    eventProb (fun sample : PlowDimPlanePointSample K F q =>
        Accept sample ∧
          ¬ planeOracleFlatRawPointExplained
            (K := K) (F := F) (d0 := d0) s B raw sample) =
      eventProb (fun sample : PlowDimPlanePointSample K F q =>
        Accept sample ∧
          outsideLowDegreeList
            (K := F) (Rand := PlowDimPlanePointSample K F q) (n := q)
            (fun sample : PlowDimPlanePointSample K F q => sample.1)
            (planeOracleFlatWord (K := K) (F := F) s B)
            raw.candidates sample) := by
  apply congrArg eventProb
  funext sample
  apply propext
  constructor
  · intro hsample
    exact ⟨hsample.1,
      (not_planeOracleFlatRawPointExplained_iff_outsideLowDegreeList
        (K := K) (F := F) (d0 := d0) s B raw sample).1 hsample.2⟩
  · intro hsample
    exact ⟨hsample.1,
      (not_planeOracleFlatRawPointExplained_iff_outsideLowDegreeList
        (K := K) (F := F) (d0 := d0) s B raw sample).2 hsample.2⟩

omit [Fintype Fˣ] in
/--
Membership in the canonical flat raw list is exactly the heavy
degree-`≤ 2(q-1)d0` condition for the pulled-back point word.
-/
theorem mem_planeOracleFlatCanonicalRawList_iff
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (hdegree_lt_one :
      ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (P : MvPolynomial (Fin q) F) :
    P ∈ (planeOracleFlatCanonicalRawList
        (K := K) (F := F) (d0 := d0) s B hdegree_lt_one).candidates ↔
      P.totalDegree ≤ 2 * (q - 1) * d0 ∧
        mrLemma9DimensionTheta K F q d0 ≤
          lowDegreeAgreementProb
            (planeOracleFlatWord (K := K) (F := F) s B) P := by
  classical
  let raw :=
    planeOracleFlatCanonicalRawList
      (K := K) (F := F) (d0 := d0) s B hdegree_lt_one
  change P ∈ raw.candidates ↔
    P.totalDegree ≤ 2 * (q - 1) * d0 ∧
      mrLemma9DimensionTheta K F q d0 ≤
        lowDegreeAgreementProb
          (planeOracleFlatWord (K := K) (F := F) s B) P
  constructor
  · intro hP
    exact ⟨raw.degree_mem P hP, raw.heavy_mem P hP⟩
  · intro hP
    exact raw.complete P hP.1 hP.2

omit [Fintype Fˣ] in
/--
The canonical flat raw list admits no new heavy degree-`≤ 2(q-1)d0` polynomial
outside it.
-/
theorem planeOracleFlatCanonicalRawList_no_new_heavy
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (hdegree_lt_one :
      ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1) :
    ¬ ∃ P : MvPolynomial (Fin q) F,
      P.totalDegree ≤ 2 * (q - 1) * d0 ∧
        mrLemma9DimensionTheta K F q d0 ≤
          lowDegreeAgreementProb
            (planeOracleFlatWord (K := K) (F := F) s B) P ∧
          P ∉ (planeOracleFlatCanonicalRawList
            (K := K) (F := F) (d0 := d0) s B hdegree_lt_one).candidates := by
  rintro ⟨P, hPdeg, hPheavy, hPnot⟩
  exact hPnot
    ((mem_planeOracleFlatCanonicalRawList_iff
      (K := K) (F := F) (d0 := d0) s B hdegree_lt_one P).2
      ⟨hPdeg, hPheavy⟩)

/--
The modified point word of the proof of Lemma 6.1: chart points already explained by the
canonical list are reassigned the value of the degree-`2(q-1)d0 + 1` patching polynomial
`plowDimSection6PatchingPolynomial F q d0`; other points keep the value of the flat word.
-/
def planeOracleFlatCanonicalPatchedWord
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (hdegree_lt_one :
      ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1) :
    ManifoldAmbient F q → F :=
  ppcptoPatchedWord (K := F)
    (planeOracleFlatWord (K := K) (F := F) s B)
    (planeOracleFlatCanonicalRawList
      (K := K) (F := F) (d0 := d0) s B hdegree_lt_one).candidates
    (plowDimSection6PatchingPolynomial F q d0)

/--
The plane-point surface on the chart of `s` with the point word replaced by
`planeOracleFlatCanonicalPatchedWord` and the same pulled-back plane oracle.
-/
def planeOracleFlatCanonicalPatchedSurface
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (hdegree_lt_one :
      ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1) :
    Surface F q :=
  plowDimPlanePointOracleSurface
    (K := K) (F := F) (m := q) (d0 := d0)
    (planeOracleFlatCanonicalPatchedWord
      (K := K) (F := F) (d0 := d0) s B hdegree_lt_one)
    (planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A)

omit [DecidableEq F] [Fintype Fˣ] in
/--
Accepted samples whose chart point lies outside the list remain accepted after the point word
is modified: outside explained points the patched word equals the original word, and the plane
oracle is unchanged.
-/
theorem planeOracleFlatAcceptOutsideList_le_patchedAccept
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (raw : LowDegreeHeavyList (K := F) (n := q)
      (planeOracleFlatWord (K := K) (F := F) s B)
      (2 * (q - 1) * d0)
      (mrLemma9DimensionTheta K F q d0))
    (Q0 : MvPolynomial (Fin q) F) :
    eventProb (fun sample : PlowDimPlanePointSample K F q =>
        planeOracleFlatAccept
          (K := K) (F := F) (d0 := d0) s B A sample ∧
          outsideLowDegreeList
            (K := F) (Rand := PlowDimPlanePointSample K F q) (n := q)
            (fun sample : PlowDimPlanePointSample K F q => sample.1)
            (planeOracleFlatWord (K := K) (F := F) s B)
            raw.candidates sample) ≤
      eventProb (fun sample : PlowDimPlanePointSample K F q =>
        plowDimPlanePointAccepts
          (K := K) (F := F) (m := q)
          (ppcptoPatchedWord (K := F)
            (planeOracleFlatWord (K := K) (F := F) s B)
            raw.candidates Q0)
          (planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A)
          sample) := by
  classical
  apply eventProb_mono
  intro sample hsample
  rcases hsample with ⟨hAccept, houtside⟩
  have hnotExplained :
      ¬ ppcptoExplainedBy
        (K := F) (planeOracleFlatWord (K := K) (F := F) s B)
        raw.candidates sample.1 := by
    intro hexplained
    rcases hexplained with ⟨P, hPmem, hPeq⟩
    exact houtside P hPmem hPeq
  unfold planeOracleFlatAccept at hAccept
  unfold plowDimPlanePointAccepts at hAccept ⊢
  rcases hAccept with hbad | hvalue
  · exact Or.inl hbad
  · right
    simp [ppcptoPatchedWord, hnotExplained, hvalue]

omit [Fintype Fˣ] in
/--
The modified-oracle step of Lemma 6.1.  If `Claim1` holds for the point word obtained by
patching all list-explained chart points to the patching polynomial, `0 < θ_q ≤ 4`, and the
patch collision rate is at most `ε₀`, then the accepted mass outside the list is at most
`(8q-14)θ_q - ε₀`.
-/
theorem planeOracleFlatAcceptOutsideList_le_of_modifiedClaim1
    (hq : 2 ≤ q)
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (raw : LowDegreeHeavyList (K := F) (n := q)
      (planeOracleFlatWord (K := K) (F := F) s B)
      (2 * (q - 1) * d0)
      (mrLemma9DimensionTheta K F q d0))
    (hClaim1Patched :
      Claim1 K F
        (plowDimPlanePointOracleSurface
          (K := K) (F := F) (m := q) (d0 := d0)
          (ppcptoPatchedWord (K := F)
            (planeOracleFlatWord (K := K) (F := F) s B)
            raw.candidates (plowDimSection6PatchingPolynomial F q d0))
          (planeOracleFlatOracle
            (K := K) (F := F) (d0 := d0) s A)) d0)
    (htheta_pos : 0 < mrLemma9DimensionTheta K F q d0)
    (htheta_le_four : mrLemma9DimensionTheta K F q d0 ≤ 4)
    (hpatch_collision :
      plowDimSection6PatchCollisionBudget F q d0 ≤
        plowDimSection6SzipLoss F q d0) :
    eventProb (fun sample : PlowDimPlanePointSample K F q =>
        planeOracleFlatAccept
          (K := K) (F := F) (d0 := d0) s B A sample ∧
          outsideLowDegreeList
            (K := F) (Rand := PlowDimPlanePointSample K F q) (n := q)
            (fun sample : PlowDimPlanePointSample K F q => sample.1)
            (planeOracleFlatWord (K := K) (F := F) s B)
            raw.candidates sample) ≤
      plowDimSection6Claim1RawLoss K F q d0 -
        plowDimSection6SzipLoss F q d0 := by
  classical
  let Q0 : MvPolynomial (Fin q) F :=
    plowDimSection6PatchingPolynomial F q d0
  let B' : ManifoldAmbient F q → F :=
    ppcptoPatchedWord (K := F)
      (planeOracleFlatWord (K := K) (F := F) s B)
      raw.candidates Q0
  let Accept' : PlowDimPlanePointSample K F q → Prop :=
    plowDimPlanePointAccepts
      (K := K) (F := F) (m := q) B'
      (planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A)
  have htransport :
      eventProb (fun sample : PlowDimPlanePointSample K F q =>
          planeOracleFlatAccept
            (K := K) (F := F) (d0 := d0) s B A sample ∧
            outsideLowDegreeList
              (K := F) (Rand := PlowDimPlanePointSample K F q) (n := q)
              (fun sample : PlowDimPlanePointSample K F q => sample.1)
              (planeOracleFlatWord (K := K) (F := F) s B)
              raw.candidates sample) ≤
        eventProb Accept' := by
    dsimp [Accept', B', Q0]
    exact
      planeOracleFlatAcceptOutsideList_le_patchedAccept
        (K := K) (F := F) (d0 := d0) s B A raw
        (plowDimSection6PatchingPolynomial F q d0)
  by_contra hnot
  have houtside_gt :
      plowDimSection6Claim1RawLoss K F q d0 -
          plowDimSection6SzipLoss F q d0 <
        eventProb (fun sample : PlowDimPlanePointSample K F q =>
          planeOracleFlatAccept
            (K := K) (F := F) (d0 := d0) s B A sample ∧
            outsideLowDegreeList
              (K := F) (Rand := PlowDimPlanePointSample K F q) (n := q)
              (fun sample : PlowDimPlanePointSample K F q => sample.1)
              (planeOracleFlatWord (K := K) (F := F) s B)
              raw.candidates sample) :=
    not_le.mp hnot
  have hpatched_gt :
      plowDimSection6Claim1RawLoss K F q d0 -
          plowDimSection6SzipLoss F q d0 <
        eventProb Accept' :=
    houtside_gt.trans_le htransport
  have hthreshold_pos :
      0 <
        plowDimSection6Claim1RawLoss K F q d0 -
          plowDimSection6SzipLoss F q d0 :=
    plowDimSection6Claim1RawLoss_sub_szipLoss_pos
      (K := K) (F := F) hq htheta_pos htheta_le_four
  have hγ_pos : 0 < eventProb Accept' :=
    hthreshold_pos.trans hpatched_gt
  have hγ_le :
      eventProb Accept' ≤
        (plowDimPlanePointOracleSurface
          (K := K) (F := F) (m := q) (d0 := d0) B'
          (planeOracleFlatOracle
            (K := K) (F := F) (d0 := d0) s A)).consistency := by
    rfl
  rcases hClaim1Patched hγ_pos hγ_le with ⟨P, hPdeg, hPagree⟩
  change
      eventProb Accept' - (8 * (q : ℝ) - 16) *
          mrLemma9DimensionTheta K F q d0 ≤
        lowDegreeAgreementProb B' P at hPagree
  have hgap :
      mrLemma9DimensionTheta K F q d0 +
          plowDimSection6SzipLoss F q d0 ≤
        (plowDimSection6Claim1RawLoss K F q d0 -
            plowDimSection6SzipLoss F q d0) -
          (8 * (q : ℝ) - 16) *
            mrLemma9DimensionTheta K F q d0 := by
    have h :=
      plowDimSection6_claim1_rawLoss_gap K F q d0 htheta_le_four
    nlinarith
  have hlower :
      mrLemma9DimensionTheta K F q d0 +
          plowDimSection6SzipLoss F q d0 <
        lowDegreeAgreementProb B' P := by
    have hPagree_low :
        eventProb Accept' -
            (8 * (q : ℝ) - 16) *
              mrLemma9DimensionTheta K F q d0 ≤
          lowDegreeAgreementProb B' P := by
      simpa [plowDimPlanePointOracleSurface] using hPagree
    have hstrict :
        mrLemma9DimensionTheta K F q d0 +
            plowDimSection6SzipLoss F q d0 <
          eventProb Accept' -
            (8 * (q : ℝ) - 16) *
              mrLemma9DimensionTheta K F q d0 := by
      nlinarith
    exact hstrict.trans_le hPagree_low
  have hq0 : 0 < q := by omega
  have hQ0_ne :
      Q0 ≠ P :=
    plowDimSection6PatchingPolynomial_ne_lowDegree
      (F := F) (m := q) (d0 := d0) hq0 P hPdeg
  have hPdeg_succ :
      P.totalDegree ≤ 2 * (q - 1) * d0 + 1 := by
    omega
  have hQ0deg :
      Q0.totalDegree ≤ 2 * (q - 1) * d0 + 1 := by
    rw [show Q0 = plowDimSection6PatchingPolynomial F q d0 by rfl]
    rw [plowDimSection6PatchingPolynomial_totalDegree
      (F := F) (m := q) (d0 := d0) hq0]
  have hupper0 :
      lowDegreeAgreementProb B' P ≤
        mrLemma9DimensionTheta K F q d0 +
          (((2 * (q - 1) * d0 + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) := by
    simpa [B', Q0] using
      ppcptoPatchedWord_lowDegreeAgreementProb_le_threshold_add_degree_div_card
        (K := F) (n := q) (d := 2 * (q - 1) * d0)
        (planeOracleFlatWord (K := K) (F := F) s B)
        raw (mrLemma9DimensionTheta_nonneg K F q d0)
        P Q0 hQ0_ne hPdeg hPdeg_succ hQ0deg
  have hupper :
      lowDegreeAgreementProb B' P ≤
        mrLemma9DimensionTheta K F q d0 +
          plowDimSection6SzipLoss F q d0 := by
    have hbudget :
        (((2 * (q - 1) * d0 + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
          plowDimSection6SzipLoss F q d0 := by
      simpa [plowDimSection6PatchCollisionBudget] using hpatch_collision
    nlinarith
  exact not_lt_of_ge hupper hlower

omit [Fintype Fˣ] in
/--
For the canonical list: `Claim1` on the patched surface gives the low-degree extraction
property at the Lemma 6.1 threshold.
-/
theorem planeOracleFlatCanonical_lowDegreeExtractionAt_from_modifiedClaim1
    (hq : 2 ≤ q)
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (hdegree_lt_one :
      ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (hClaim1Patched :
      Claim1 K F
        (planeOracleFlatCanonicalPatchedSurface
          (K := K) (F := F) (d0 := d0) s B A hdegree_lt_one) d0)
    (htheta_pos : 0 < mrLemma9DimensionTheta K F q d0)
    (htheta_le_four : mrLemma9DimensionTheta K F q d0 ≤ 4)
    (hpatch_collision :
      plowDimSection6PatchCollisionBudget F q d0 ≤
        plowDimSection6SzipLoss F q d0) :
    LowDegreeExtractionAt
      (K := F) (Rand := PlowDimPlanePointSample K F q) (n := q)
      (planeOracleFlatWord (K := K) (F := F) s B)
      (fun sample : PlowDimPlanePointSample K F q => sample.1)
      (planeOracleFlatAccept
        (K := K) (F := F) (d0 := d0) s B A)
      (2 * (q - 1) * d0)
      (mrLemma9DimensionTheta K F q d0)
      (plowDimSection6Claim1RawLoss K F q d0 -
        plowDimSection6SzipLoss F q d0) := by
  classical
  let raw :=
    planeOracleFlatCanonicalRawList
      (K := K) (F := F) (d0 := d0) s B hdegree_lt_one
  refine
    LowDegreeExtractionAt.ofOutsideHeavyListBound
      (K := F) (Rand := PlowDimPlanePointSample K F q) (n := q)
      (B := planeOracleFlatWord (K := K) (F := F) s B)
      (point := fun sample : PlowDimPlanePointSample K F q => sample.1)
      (accepts :=
        planeOracleFlatAccept (K := K) (F := F) (d0 := d0) s B A)
      (d := 2 * (q - 1) * d0)
      (τ := mrLemma9DimensionTheta K F q d0)
      (error :=
        plowDimSection6Claim1RawLoss K F q d0 -
          plowDimSection6SzipLoss F q d0)
      raw ?_
  dsimp [raw]
  exact
    planeOracleFlatAcceptOutsideList_le_of_modifiedClaim1
      (K := K) (F := F) (d0 := d0)
      hq s B A
      (planeOracleFlatCanonicalRawList
        (K := K) (F := F) (d0 := d0) s B hdegree_lt_one)
      (by
        change Claim1 K F
          (planeOracleFlatCanonicalPatchedSurface
            (K := K) (F := F) (d0 := d0) s B A hdegree_lt_one) d0
        exact hClaim1Patched)
      htheta_pos htheta_le_four hpatch_collision

omit [Fintype Fˣ] in
/--
If accepted samples whose point is not explained by the canonical list have probability greater
than `(8q-14)θ_q - ε₀`, then `Claim1` on the patched surface yields a polynomial of degree
`≤ 2(q-1)d0` with agreement at least `θ_q` that is not in the list.  (By
`planeOracleFlatCanonicalRawList_no_new_heavy` no such polynomial exists.)
-/
theorem planeOracleFlatCanonical_newHeavyCandidate_of_unexplainedPointMass_from_modifiedClaim1
    (hq : 2 ≤ q)
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (hdegree_lt_one :
      ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (hClaim1Patched :
      Claim1 K F
        (planeOracleFlatCanonicalPatchedSurface
          (K := K) (F := F) (d0 := d0) s B A hdegree_lt_one) d0)
    (htheta_pos : 0 < mrLemma9DimensionTheta K F q d0)
    (htheta_le_four : mrLemma9DimensionTheta K F q d0 ≤ 4)
    (hpatch_collision :
      plowDimSection6PatchCollisionBudget F q d0 ≤
        plowDimSection6SzipLoss F q d0)
    (hunexplained :
      plowDimSection6Claim1RawLoss K F q d0 -
          plowDimSection6SzipLoss F q d0 <
        eventProb (fun sample : PlowDimPlanePointSample K F q =>
          planeOracleFlatAccept
            (K := K) (F := F) (d0 := d0) s B A sample ∧
            ¬ planeOracleFlatRawPointExplained
              (K := K) (F := F) (d0 := d0) s B
              (planeOracleFlatCanonicalRawList
                (K := K) (F := F) (d0 := d0) s B hdegree_lt_one)
              sample)) :
    ∃ P : MvPolynomial (Fin q) F,
      P.totalDegree ≤ 2 * (q - 1) * d0 ∧
        mrLemma9DimensionTheta K F q d0 ≤
          lowDegreeAgreementProb
            (planeOracleFlatWord (K := K) (F := F) s B) P ∧
          P ∉ (planeOracleFlatCanonicalRawList
            (K := K) (F := F) (d0 := d0) s B hdegree_lt_one).candidates := by
  classical
  let raw :=
    planeOracleFlatCanonicalRawList
      (K := K) (F := F) (d0 := d0) s B hdegree_lt_one
  let Accept : PlowDimPlanePointSample K F q → Prop :=
    planeOracleFlatAccept (K := K) (F := F) (d0 := d0) s B A
  have hExtraction :
      LowDegreeExtractionAt
        (K := F) (Rand := PlowDimPlanePointSample K F q) (n := q)
        (planeOracleFlatWord (K := K) (F := F) s B)
        (fun sample : PlowDimPlanePointSample K F q => sample.1)
        Accept
        (2 * (q - 1) * d0)
        (mrLemma9DimensionTheta K F q d0)
        (plowDimSection6Claim1RawLoss K F q d0 -
          plowDimSection6SzipLoss F q d0) := by
    exact
      planeOracleFlatCanonical_lowDegreeExtractionAt_from_modifiedClaim1
        (K := K) (F := F) (d0 := d0)
        hq s B A hdegree_lt_one hClaim1Patched htheta_pos
        htheta_le_four hpatch_collision
  have hOutside :
      plowDimSection6Claim1RawLoss K F q d0 -
          plowDimSection6SzipLoss F q d0 <
        eventProb (fun sample : PlowDimPlanePointSample K F q =>
          Accept sample ∧
            outsideLowDegreeList
              (K := F) (Rand := PlowDimPlanePointSample K F q) (n := q)
              (fun sample : PlowDimPlanePointSample K F q => sample.1)
              (planeOracleFlatWord (K := K) (F := F) s B)
              raw.candidates sample) := by
    rw [← eventProb_planeOracleFlatAccept_not_rawPointExplained_eq_outsideLowDegreeList
      (K := K) (F := F) (d0 := d0) s B Accept raw]
    dsimp [Accept, raw]
    exact hunexplained
  exact hExtraction.extracts raw.candidates hOutside

omit [Fintype Fˣ] in
/--
For the canonical list, `Claim1` on the patched surface bounds the probability of accepted
samples whose point is not explained by the list by `(8q-14)θ_q - ε₀`; otherwise a new heavy
polynomial outside the canonical list would exist.
-/
theorem planeOracleFlatCanonical_accept_not_rawPointExplained_le_of_modifiedClaim1
    (hq : 2 ≤ q)
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (hdegree_lt_one :
      ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (hClaim1Patched :
      Claim1 K F
        (planeOracleFlatCanonicalPatchedSurface
          (K := K) (F := F) (d0 := d0) s B A hdegree_lt_one) d0)
    (htheta_le_four : mrLemma9DimensionTheta K F q d0 ≤ 4)
    (hpatch_collision :
      plowDimSection6PatchCollisionBudget F q d0 ≤
        plowDimSection6SzipLoss F q d0) :
    eventProb (fun sample : PlowDimPlanePointSample K F q =>
        planeOracleFlatAccept
          (K := K) (F := F) (d0 := d0) s B A sample ∧
          ¬ planeOracleFlatRawPointExplained
            (K := K) (F := F) (d0 := d0) s B
            (planeOracleFlatCanonicalRawList
              (K := K) (F := F) (d0 := d0) s B hdegree_lt_one)
            sample) ≤
      plowDimSection6Claim1RawLoss K F q d0 -
        plowDimSection6SzipLoss F q d0 := by
  classical
  by_contra hnot
  have hgt :
      plowDimSection6Claim1RawLoss K F q d0 -
          plowDimSection6SzipLoss F q d0 <
        eventProb (fun sample : PlowDimPlanePointSample K F q =>
          planeOracleFlatAccept
            (K := K) (F := F) (d0 := d0) s B A sample ∧
            ¬ planeOracleFlatRawPointExplained
              (K := K) (F := F) (d0 := d0) s B
              (planeOracleFlatCanonicalRawList
                (K := K) (F := F) (d0 := d0) s B hdegree_lt_one)
              sample) :=
    not_le.mp hnot
  exact
    planeOracleFlatCanonicalRawList_no_new_heavy
      (K := K) (F := F) (d0 := d0) s B hdegree_lt_one
      (planeOracleFlatCanonical_newHeavyCandidate_of_unexplainedPointMass_from_modifiedClaim1
        (K := K) (F := F) (d0 := d0)
        hq s B A hdegree_lt_one hClaim1Patched
        (mrLemma9DimensionTheta_pos K F q d0) htheta_le_four
        hpatch_collision hgt)

omit [Fintype Fˣ] in
/--
Lemma 6.1 explanation estimate from a point/plane leak bound.  Assume `Claim1` on the patched
surface, `θ_q ≤ 4`, the patch collision bound, and that accepted samples with explained point
but unexplained plane have probability at most `ε₀ + badLoss`.  Then with probability at least
`1 - ((8q-14)θ_q + badLoss)` a sample is rejected or its plane is explained by the canonical
list.
-/
theorem planeOracleFlatCanonical_raw_full_explained_from_modifiedClaim1_of_pointPlaneLeak
    (hq : 2 ≤ q)
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (hdegree_lt_one :
      ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (hClaim1Patched :
      Claim1 K F
        (planeOracleFlatCanonicalPatchedSurface
          (K := K) (F := F) (d0 := d0) s B A hdegree_lt_one) d0)
    (htheta_le_four : mrLemma9DimensionTheta K F q d0 ≤ 4)
    (hpatch_collision :
      plowDimSection6PatchCollisionBudget F q d0 ≤
        plowDimSection6SzipLoss F q d0)
    {badLoss : ℝ}
    (hPointLeak :
      eventProb (fun sample : PlowDimPlanePointSample K F q =>
          planeOracleFlatAccept
            (K := K) (F := F) (d0 := d0) s B A sample ∧
            planeOracleFlatRawPointExplained
              (K := K) (F := F) (d0 := d0) s B
              (planeOracleFlatCanonicalRawList
                (K := K) (F := F) (d0 := d0) s B hdegree_lt_one)
              sample ∧
            ¬ planeOracleFlatRawPlaneExplained
              (K := K) (F := F) (d0 := d0) s B A
              (planeOracleFlatCanonicalRawList
                (K := K) (F := F) (d0 := d0) s B hdegree_lt_one)
              sample) ≤
        plowDimSection6SzipLoss F q d0 + badLoss) :
    1 - (plowDimSection6Claim1RawLoss K F q d0 + badLoss) ≤
      eventProb (fun sample : PlowDimPlanePointSample K F q =>
        ¬ planeOracleFlatAccept
            (K := K) (F := F) (d0 := d0) s B A sample ∨
          ListSoundness.goodIndexedEvent
            (planeOracleFlatCanonicalRawList
              (K := K) (F := F) (d0 := d0) s B hdegree_lt_one).candidates
            (planeOracleFlatExplains
              (K := K) (F := F) (d0 := d0) s A)
            sample) := by
  classical
  let raw :=
    planeOracleFlatCanonicalRawList
      (K := K) (F := F) (d0 := d0) s B hdegree_lt_one
  let Accept : PlowDimPlanePointSample K F q → Prop :=
    planeOracleFlatAccept (K := K) (F := F) (d0 := d0) s B A
  let PointExplained : PlowDimPlanePointSample K F q → Prop :=
    planeOracleFlatRawPointExplained
      (K := K) (F := F) (d0 := d0) s B raw
  let PlaneExplained : PlowDimPlanePointSample K F q → Prop :=
    planeOracleFlatRawPlaneExplained
      (K := K) (F := F) (d0 := d0) s B A raw
  -- The point-unexplained bound `≤ δ - ε₀ = (δ + badLoss) - (ε₀ + badLoss)`;
  -- `badLoss` cancels.
  have hPointUnexplained :
      eventProb (fun sample : PlowDimPlanePointSample K F q =>
          Accept sample ∧ ¬ PointExplained sample) ≤
        (plowDimSection6Claim1RawLoss K F q d0 + badLoss) -
          (plowDimSection6SzipLoss F q d0 + badLoss) := by
    dsimp [Accept, PointExplained, raw]
    have hbase :
        eventProb (fun sample : PlowDimPlanePointSample K F q =>
            planeOracleFlatAccept (K := K) (F := F) (d0 := d0) s B A sample ∧
              ¬ planeOracleFlatRawPointExplained
                (K := K) (F := F) (d0 := d0) s B raw sample) ≤
          plowDimSection6Claim1RawLoss K F q d0 -
            plowDimSection6SzipLoss F q d0 :=
      planeOracleFlatCanonical_accept_not_rawPointExplained_le_of_modifiedClaim1
        (K := K) (F := F) (d0 := d0)
        hq s B A hdegree_lt_one hClaim1Patched htheta_le_four
        hpatch_collision
    have hrw :
        (plowDimSection6Claim1RawLoss K F q d0 + badLoss) -
            (plowDimSection6SzipLoss F q d0 + badLoss) =
          plowDimSection6Claim1RawLoss K F q d0 -
            plowDimSection6SzipLoss F q d0 := by ring
    rw [hrw]
    exact hbase
  have hFull :
      1 - (plowDimSection6Claim1RawLoss K F q d0 + badLoss) ≤
        eventProb (fun sample : PlowDimPlanePointSample K F q =>
          ¬ Accept sample ∨ PlaneExplained sample) :=
    reject_or_plane_explained_ge_of_point_obstructions
      (rawLoss := plowDimSection6Claim1RawLoss K F q d0 + badLoss)
      (pointLoss := plowDimSection6SzipLoss F q d0 + badLoss)
      Accept PointExplained PlaneExplained
      (by simpa [Accept, PointExplained, PlaneExplained, raw] using hPointLeak)
      hPointUnexplained
  dsimp [Accept, PlaneExplained, raw] at hFull ⊢
  simpa [planeOracleFlatRawPlaneExplained] using hFull

omit [Fintype Fˣ] in
/--
Lemma 6.1 explanation estimate from per-candidate leak bounds.  Assume `Claim1` on the patched
surface, `θ_q ≤ 4`, the patch collision bound, that every candidate's nondegenerate leak has
probability at most `δ`, and `|list| · δ + 2 / |K|^(q-1) ≤ ε₀`.  Then with probability at least
`1 - (8q-14)θ_q` a sample is rejected or its plane is explained by the canonical list.
-/
theorem planeOracleFlatCanonical_raw_full_explained_from_modifiedClaim1_of_candidateNonbadLeak
    (hq : 2 ≤ q)
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (hdegree_lt_one :
      ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (hClaim1Patched :
      Claim1 K F
        (planeOracleFlatCanonicalPatchedSurface
          (K := K) (F := F) (d0 := d0) s B A hdegree_lt_one) d0)
    (htheta_le_four : mrLemma9DimensionTheta K F q d0 ≤ 4)
    (hpatch_collision :
      plowDimSection6PatchCollisionBudget F q d0 ≤
        plowDimSection6SzipLoss F q d0)
    {δ : ℝ}
    (hCandidate :
      ∀ P : MvPolynomial (Fin q) F,
        P ∈ (planeOracleFlatCanonicalRawList
            (K := K) (F := F) (d0 := d0) s B hdegree_lt_one).candidates →
          eventProb (fun sample : PlowDimPlanePointSample K F q =>
            planeOracleFlatCandidatePointPlaneLeak
                (K := K) (F := F) (d0 := d0) s B A P sample ∧
              ¬ manifoldDirectionPairBad
                (K := K) (F := F) (m := q) sample) ≤ δ)
    (hbudget :
      ((planeOracleFlatCanonicalRawList
          (K := K) (F := F) (d0 := d0) s B hdegree_lt_one).candidates.card : ℝ) *
          δ + 2 / (Fintype.card K : ℝ) ^ (q - 1) ≤
        plowDimSection6SzipLoss F q d0) :
    1 - plowDimSection6Claim1RawLoss K F q d0 ≤
      eventProb (fun sample : PlowDimPlanePointSample K F q =>
        ¬ planeOracleFlatAccept
            (K := K) (F := F) (d0 := d0) s B A sample ∨
          ListSoundness.goodIndexedEvent
            (planeOracleFlatCanonicalRawList
              (K := K) (F := F) (d0 := d0) s B hdegree_lt_one).candidates
            (planeOracleFlatExplains
              (K := K) (F := F) (d0 := d0) s A)
            sample) := by
  classical
  let raw :=
    planeOracleFlatCanonicalRawList
      (K := K) (F := F) (d0 := d0) s B hdegree_lt_one
  have hq_pos : 0 < q := by omega
  have hPointLeakRaw :
      eventProb (planeOracleFlatRawPointPlaneLeak
          (K := K) (F := F) (d0 := d0) s B A raw) ≤
        plowDimSection6SzipLoss F q d0 := by
    have hLeak :
        eventProb (planeOracleFlatRawPointPlaneLeak
            (K := K) (F := F) (d0 := d0) s B A raw) ≤
          (raw.candidates.card : ℝ) * δ +
            2 / (Fintype.card K : ℝ) ^ (q - 1) :=
      eventProb_planeOracleFlatRawPointPlaneLeak_le_card_mul_candidateNonbadLeak_add_two_div_pred
        (K := K) (F := F) (d0 := d0) hq_pos s B A raw
        (by
          intro P hPmem
          dsimp [raw] at hPmem ⊢
          exact hCandidate P hPmem)
    exact hLeak.trans (by simpa [raw] using hbudget)
  have hPointLeak :
      eventProb (fun sample : PlowDimPlanePointSample K F q =>
          planeOracleFlatAccept
            (K := K) (F := F) (d0 := d0) s B A sample ∧
            planeOracleFlatRawPointExplained
              (K := K) (F := F) (d0 := d0) s B raw sample ∧
            ¬ planeOracleFlatRawPlaneExplained
              (K := K) (F := F) (d0 := d0) s B A raw sample) ≤
        plowDimSection6SzipLoss F q d0 := by
    exact hPointLeakRaw
  dsimp [raw] at hPointLeak
  have hbad :=
    planeOracleFlatCanonical_raw_full_explained_from_modifiedClaim1_of_pointPlaneLeak
      (K := K) (F := F) (d0 := d0)
      hq s B A hdegree_lt_one hClaim1Patched htheta_le_four
      hpatch_collision (badLoss := 0)
      (by simpa using hPointLeak)
  simpa using hbad

omit [Fintype Fˣ] in
/--
Lemma 6.2 pruning bound for the canonical list: under the Plotkin condition
`2(q-1)d0/|F| ≤ θ_q²/4`, the list has at most `2/θ_q` members, so
`|list| · mrLemma9RestrictionThreshold ≤ (2/θ_q) · mrLemma9RestrictionThreshold`.
-/
theorem planeOracleFlatCanonicalRawList_prune_budget
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (hdegree_lt_one :
      ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (hplotkin_field :
      ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤
        (mrLemma9DimensionTheta K F q d0) ^ (2 : ℕ) / 4) :
    (((planeOracleFlatCanonicalRawList
        (K := K) (F := F) (d0 := d0) s B hdegree_lt_one).candidates.card : ℝ) *
        mrLemma9RestrictionThreshold K F q d0) ≤
      plowDimSection6PlotkinPruneLoss K F q d0 := by
  classical
  let raw :=
    planeOracleFlatCanonicalRawList
      (K := K) (F := F) (d0 := d0) s B hdegree_lt_one
  let theta := mrLemma9DimensionTheta K F q d0
  let threshold := mrLemma9RestrictionThreshold K F q d0
  have htheta_pos : 0 < theta := by
    dsimp [theta]
    exact mrLemma9DimensionTheta_pos K F q d0
  have hcard :
      (raw.candidates.card : ℝ) ≤ 2 / theta := by
    dsimp [raw, theta]
    exact
      LowDegreeHeavyList.card_le_two_div_tau
        (K := F) (n := q) (d := 2 * (q - 1) * d0)
        (B := planeOracleFlatWord (K := K) (F := F) s B)
        (τ := mrLemma9DimensionTheta K F q d0)
        (planeOracleFlatCanonicalRawList
          (K := K) (F := F) (d0 := d0) s B hdegree_lt_one)
        (mrLemma9DimensionTheta_pos K F q d0)
        hplotkin_field
  have hthreshold_nonneg : 0 ≤ threshold := by
    dsimp [threshold]
    exact mrLemma9RestrictionThreshold_nonneg K F q d0
  calc
    ((planeOracleFlatCanonicalRawList
        (K := K) (F := F) (d0 := d0) s B hdegree_lt_one).candidates.card : ℝ) *
        mrLemma9RestrictionThreshold K F q d0
        = (raw.candidates.card : ℝ) * threshold := by
          rfl
    _ ≤ (2 / theta) * threshold :=
          mul_le_mul_of_nonneg_right hcard hthreshold_nonneg
    _ = plowDimSection6PlotkinPruneLoss K F q d0 := by
          simp [plowDimSection6PlotkinPruneLoss, theta, threshold]

omit [Field K] [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
If `θ_k ≤ 4`, the Lemma 9.1 restriction threshold `2(k-1)d/|F| + 1/|K|` is at most `θ_k² / 4`,
since each summand is at most `θ_k²/8`.  This gives `plowDimSection6PlotkinPruneLoss_le_half_theta`,
which leaves half of the `θ_q` margin for the degenerate-pair charge.
-/
theorem mrLemma9RestrictionThreshold_le_quarter_theta_sq
    (K F : Type*) [Field K] [Fintype K] [Fintype F] (k d : ℕ)
    (htheta_le_four : mrLemma9DimensionTheta K F k d ≤ 4) :
    mrLemma9RestrictionThreshold K F k d ≤
      (mrLemma9DimensionTheta K F k d) ^ (2 : ℕ) / 4 := by
  let a : ℝ := (d : ℝ) / (Fintype.card F : ℝ)
  let x : ℝ := (k : ℝ) * a
  let u : ℝ := mrFourthRoot x
  let w : ℝ := mrEighthRoot (1 / (Fintype.card K : ℝ))
  let theta : ℝ := mrLemma9DimensionTheta K F k d
  have ha_nonneg : 0 ≤ a := by dsimp [a]; positivity
  have hx_nonneg : 0 ≤ x := by dsimp [x]; positivity
  have hKinv_nonneg : (0 : ℝ) ≤ 1 / (Fintype.card K : ℝ) := by positivity
  have hu_nonneg : 0 ≤ u := mrFourthRoot_nonneg
  have hw_nonneg : 0 ≤ w := mrEighthRoot_nonneg
  have hu_pow : u ^ (4 : ℕ) = x := mrFourthRoot_pow_four hx_nonneg
  have hw_pow : w ^ (8 : ℕ) = 1 / (Fintype.card K : ℝ) := mrEighthRoot_pow_eight hKinv_nonneg
  have htheta_lower_u : 16 * u ≤ theta := by
    dsimp [theta, mrLemma9DimensionTheta, mrDimensionTheta, u, w, x, a]
    nlinarith [hw_nonneg]
  have htheta_lower_w : 16 * w ≤ theta := by
    dsimp [theta, mrLemma9DimensionTheta, mrDimensionTheta, u, w, x, a]
    nlinarith [hu_nonneg]
  have hu_le : u ≤ 1 / 4 := by
    have : 16 * u ≤ 4 := htheta_lower_u.trans htheta_le_four
    nlinarith
  have hw_le : w ≤ 1 := by
    have : 16 * w ≤ 4 := htheta_lower_w.trans htheta_le_four
    nlinarith
  have hpred_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
  have hpred_mul : ((k - 1 : ℕ) : ℝ) * a ≤ x :=
    mul_le_mul_of_nonneg_right hpred_le ha_nonneg
  have hthreshold_le :
      mrLemma9RestrictionThreshold K F k d ≤ 2 * x + w ^ (8 : ℕ) := by
    unfold mrLemma9RestrictionThreshold
    dsimp [a, x] at hpred_mul ⊢
    rw [← hw_pow]
    nlinarith
  have h64 : (16 * u) ^ 2 ≤ theta ^ 2 := by
    nlinarith [sq_nonneg (theta - 16 * u), htheta_lower_u, hu_nonneg,
      mrLemma9DimensionTheta_nonneg K F k d]
  have h128 : (16 * w) ^ 2 ≤ theta ^ 2 := by
    nlinarith [sq_nonneg (theta - 16 * w), htheta_lower_w, hw_nonneg,
      mrLemma9DimensionTheta_nonneg K F k d]
  have hu_part : 2 * u ^ (4 : ℕ) ≤ theta ^ (2 : ℕ) / 8 := by
    have hu2 : u ^ 2 ≤ (1 / 4) * u := by nlinarith [hu_nonneg, hu_le]
    nlinarith [h64, hu_nonneg, hu_le, sq_nonneg u, hu2]
  have hw_part : w ^ (8 : ℕ) ≤ theta ^ (2 : ℕ) / 8 := by
    have hw2 : w ^ 2 ≤ 1 := by nlinarith [hw_nonneg, hw_le]
    have hw8_le : w ^ 8 ≤ w ^ 2 := by
      calc w ^ 8 = w ^ 2 * (w ^ 2) ^ 3 := by ring
        _ ≤ w ^ 2 * 1 := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg w)
            nlinarith [hw2, sq_nonneg w, sq_nonneg (w ^ 2), sq_nonneg (w ^ 3)]
        _ = w ^ 2 := by ring
    nlinarith [h128, hw8_le, hw_nonneg]
  have hsum : 2 * x + w ^ (8 : ℕ) ≤ theta ^ 2 / 4 := by
    rw [← hu_pow]; nlinarith [hu_part, hw_part]
  exact hthreshold_le.trans hsum

omit [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
If `θ_k ≤ 4`, the Plotkin pruning loss `(2/θ_k) · mrLemma9RestrictionThreshold` is at most
`θ_k / 2`.
-/
theorem plowDimSection6PlotkinPruneLoss_le_half_theta
    (K F : Type*) [Field K] [Fintype K] [Fintype F] (k d : ℕ)
    (htheta_le_four : mrLemma9DimensionTheta K F k d ≤ 4) :
    plowDimSection6PlotkinPruneLoss K F k d ≤
      mrLemma9DimensionTheta K F k d / 2 := by
  let theta := mrLemma9DimensionTheta K F k d
  have htheta_pos : 0 < theta := mrLemma9DimensionTheta_pos K F k d
  have hthr :
      mrLemma9RestrictionThreshold K F k d ≤ theta ^ (2 : ℕ) / 4 :=
    mrLemma9RestrictionThreshold_le_quarter_theta_sq K F k d htheta_le_four
  calc
    plowDimSection6PlotkinPruneLoss K F k d
        = (2 / theta) * mrLemma9RestrictionThreshold K F k d := by
          simp [plowDimSection6PlotkinPruneLoss, theta]
    _ ≤ (2 / theta) * (theta ^ (2 : ℕ) / 4) := by
          apply mul_le_mul_of_nonneg_left hthr; positivity
    _ = theta / 2 := by field_simp; ring

omit [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
For `k ≥ 2`, the degenerate-pair charge `2/|K|^{k-1}` is at most `θ_k / 2`.

This absorbs the probability `≤ 2/|H|` that the directions `y₁, y₂` are dependent (§9) into
the term `16·(1/|K|)^{1/8}` of `θ_k`:
`2/|K|^{k-1} ≤ 8·√(1/|K|) ≤ 8·(1/|K|)^{1/8} ≤ θ_k/2`.
-/
theorem two_div_card_pow_pred_le_half_theta
    (K F : Type*) [Field K] [Fintype K] [Fintype F] {k d : ℕ} (hk : 2 ≤ k) :
    2 / (Fintype.card K : ℝ) ^ (k - 1) ≤
      mrLemma9DimensionTheta K F k d / 2 := by
  let theta := mrLemma9DimensionTheta K F k d
  have hKinv_nonneg : (0 : ℝ) ≤ 1 / (Fintype.card K : ℝ) := by positivity
  have hKinv_le_one : 1 / (Fintype.card K : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast Fintype.card_pos)]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hbad :
      2 / (Fintype.card K : ℝ) ^ (k - 1) ≤
        8 * Real.sqrt (1 / (Fintype.card K : ℝ)) :=
    two_div_card_pow_pred_le_eight_sqrt_inv_card hk
  have hsqrt_le :
      Real.sqrt (1 / (Fintype.card K : ℝ)) ≤
        mrEighthRoot (1 / (Fintype.card K : ℝ)) :=
    (sqrt_le_mrFourthRoot_of_le_one hKinv_nonneg hKinv_le_one).trans
      (mrFourthRoot_le_mrEighthRoot_of_le_one hKinv_le_one)
  have htheta_lower :
      16 * mrEighthRoot (1 / (Fintype.card K : ℝ)) ≤ theta := by
    have hfr_nonneg :
        0 ≤ mrFourthRoot ((k : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) :=
      mrFourthRoot_nonneg
    dsimp [theta, mrLemma9DimensionTheta, mrDimensionTheta]
    nlinarith [hfr_nonneg]
  have hw_nonneg : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  calc
    2 / (Fintype.card K : ℝ) ^ (k - 1)
        ≤ 8 * Real.sqrt (1 / (Fintype.card K : ℝ)) := hbad
    _ ≤ 8 * mrEighthRoot (1 / (Fintype.card K : ℝ)) := by nlinarith [hsqrt_le]
    _ ≤ theta / 2 := by nlinarith [htheta_lower, hw_nonneg]

omit [DecidableEq F] [Fintype Fˣ] in
/--
For `q ≥ 2` and `θ_q ≤ 4`, the Lemma 6.1 loss `(8q-14)θ_q`, plus the degenerate-pair charge
`2/|K|^{q-1}`, plus the Plotkin pruning loss, is at most the Section 6 residual loss
`(8q-13)θ_q`.

The margin is one `θ_q`: the degenerate charge and the pruning loss are each at most `θ_q/2`.
This is how the probability `≤ 2/|H|` of dependent directions is charged inside the `θ` scale.
-/
theorem plowDimSection6_total_loss_with_degenerate_le_paper
    (K F : Type*) [Field K] [Fintype K] [Fintype F] {q d0 : ℕ} (hq : 2 ≤ q)
    (htheta_le_four : mrLemma9DimensionTheta K F q d0 ≤ 4) :
    (plowDimSection6Claim1RawLoss K F q d0 +
          2 / (Fintype.card K : ℝ) ^ (q - 1)) +
        plowDimSection6PlotkinPruneLoss K F q d0 ≤
      mrLemma9Section6ResidualLoss K F q d0 := by
  have hbad :
      2 / (Fintype.card K : ℝ) ^ (q - 1) ≤
        mrLemma9DimensionTheta K F q d0 / 2 :=
    two_div_card_pow_pred_le_half_theta K F (k := q) (d := d0) hq
  have hprune :
      plowDimSection6PlotkinPruneLoss K F q d0 ≤
        mrLemma9DimensionTheta K F q d0 / 2 :=
    plowDimSection6PlotkinPruneLoss_le_half_theta K F q d0 htheta_le_four
  unfold plowDimSection6Claim1RawLoss mrLemma9Section6ResidualLoss
  nlinarith [hbad, hprune]

omit [Fintype Fˣ] in
/--
The flat Section 6 certificate for the canonical list with losses
`rawLoss = (8q-14)θ_q + badLoss` and `pruneLoss = (2/θ_q) · mrLemma9RestrictionThreshold`, given
`θ_q ≤ 4`, the condition that these losses fit within `(8q-13)θ_q`, and the Lemma 6.1
explanation estimate `hraw_full` at loss `(8q-14)θ_q + badLoss`.
-/
def planeOracleFlatSection6RawListCertificateOfCanonicalHeavyListPaperLoss
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (hdegree_lt_one :
      ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (htheta_le_four : mrLemma9DimensionTheta K F q d0 ≤ 4)
    {badLoss : ℝ}
    (hbadLoss_absorb :
      (plowDimSection6Claim1RawLoss K F q d0 + badLoss) +
          plowDimSection6PlotkinPruneLoss K F q d0 ≤
        mrLemma9Section6ResidualLoss K F q d0)
    (hraw_full :
      1 - (plowDimSection6Claim1RawLoss K F q d0 + badLoss) ≤
        eventProb (fun sample : PlowDimPlanePointSample K F q =>
          ¬ planeOracleFlatAccept
              (K := K) (F := F) (d0 := d0) s B A sample ∨
            ListSoundness.goodIndexedEvent
              (planeOracleFlatCanonicalRawList
                (K := K) (F := F) (d0 := d0) s B hdegree_lt_one).candidates
              (planeOracleFlatExplains
                (K := K) (F := F) (d0 := d0) s A)
              sample)) :
    PlaneOracleFlatSection6RawListCertificate
      (K := K) (F := F) (d0 := d0) s B A :=
  planeOracleFlatSection6RawListCertificateOfCanonicalHeavyList
    (K := K) (F := F) (d0 := d0)
    s B A hdegree_lt_one
    (mrLemma9DimensionTheta_pos K F q d0)
    (mrLemma9Section6PlotkinFieldBudget K F q d0 htheta_le_four)
    (plowDimSection6Claim1RawLoss K F q d0 + badLoss)
    (plowDimSection6PlotkinPruneLoss K F q d0)
    hraw_full
    (planeOracleFlatCanonicalRawList_prune_budget
      (K := K) (F := F) (d0 := d0)
      s B hdegree_lt_one
      (mrLemma9Section6PlotkinFieldBudget K F q d0 htheta_le_four))
    hbadLoss_absorb

omit [Fintype Fˣ] in
/--
The candidate list for the Claim 1 → Claim 2 step of Claim 9.1.1 on the chart of `s`, built
from `planeOracleFlatSection6RawListCertificateOfCanonicalHeavyListPaperLoss`; the inputs are the
same.
-/
def planeOracleFlat_claim1ToClaim2ListDataOfCanonicalRawFull
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (hdegree_lt_one :
      ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (htheta_le_four : mrLemma9DimensionTheta K F q d0 ≤ 4)
    {badLoss : ℝ}
    (hbadLoss_absorb :
      (plowDimSection6Claim1RawLoss K F q d0 + badLoss) +
          plowDimSection6PlotkinPruneLoss K F q d0 ≤
        mrLemma9Section6ResidualLoss K F q d0)
    (hraw_full :
      1 - (plowDimSection6Claim1RawLoss K F q d0 + badLoss) ≤
        eventProb (fun sample : PlowDimPlanePointSample K F q =>
          ¬ planeOracleFlatAccept
              (K := K) (F := F) (d0 := d0) s B A sample ∨
            ListSoundness.goodIndexedEvent
              (planeOracleFlatCanonicalRawList
                (K := K) (F := F) (d0 := d0) s B hdegree_lt_one).candidates
              (planeOracleFlatExplains
                (K := K) (F := F) (d0 := d0) s A)
              sample)) :
    CandidateList K F
      (plowDimPlaneOracleFlatSurface
        (K := K) (F := F) (d0 := d0) s B A) d0 :=
  (planeOracleFlatSection6RawListCertificateOfCanonicalHeavyListPaperLoss
    (K := K) (F := F) (d0 := d0)
    s B A hdegree_lt_one htheta_le_four hbadLoss_absorb
    hraw_full).toClaim1ToClaim2ListData

end Section6

end

end
end PCP.MRLowDegree
