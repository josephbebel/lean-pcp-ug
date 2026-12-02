import PCP.MRLowDegree.Section6.FlatGeometry
import PCP.MRLowDegree.DimensionInduction.Pointwise.FixedCore
import PCP.MRLowDegree.Section6.PointConsistency.DensityTransfer
import PCP.MRLowDegree.PlanePoint.BadDirectionProbability
import PCP.Composition.Soundness

/-!
# Flat pointwise plane sampler

This file builds the pointwise estimates for the Lemma 6.3 selection step
of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*. The paper's
local event evaluates the same sampled
local plane answer at an arbitrary coordinate of that plane
(`planeOracleFlatLocalPointwiseAccept`). The file also defines the
separate shifted-base event `planeOracleFlatShiftedBaseAccept`: shifting a represented plane
sample so that `u` becomes the base point is a finite equivalence, but for arbitrary
representation-indexed plane oracles it is not the same event as evaluating the
original local answer at `u`.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Codes.ReedMuller Probability Codes PCP.MRLowDegree.ReedMuller Codes.ReedMuller Probability Codes PCP.MRLowDegree.ReedMuller Codes.ReedMuller Probability Codes

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {q m d0 : ℕ}

namespace Section6

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Shift a represented plane sample so that the coordinate `u` becomes the base point. -/
def planePointSampleShift
    (sample : PlowDimPlanePointSample K F q) (u : Fin 2 → F) :
    PlowDimPlanePointSample K F q :=
  (plowDimPlanePointQuery (K := K) (F := F) (m := q) sample u,
    sample.2.1, sample.2.2)

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Inverse base shift for `planePointSampleShift`. -/
def planePointSampleUnshift
    (u : Fin 2 → F) (sample : PlowDimPlanePointSample K F q) :
    PlowDimPlanePointSample K F q :=
  (sample.1 - u 0 • embeddedDirection (F := F) sample.2.1 -
      u 1 • embeddedDirection (F := F) sample.2.2,
    sample.2.1, sample.2.2)

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Shifting by a fixed bivariate coordinate is a finite equivalence of samples. -/
def planePointSampleShiftEquiv (u : Fin 2 → F) :
    PlowDimPlanePointSample K F q ≃ PlowDimPlanePointSample K F q where
  toFun sample := planePointSampleShift (K := K) (F := F) (q := q) sample u
  invFun sample := planePointSampleUnshift (K := K) (F := F) (q := q) u sample
  left_inv := by
    intro sample
    rcases sample with ⟨x, y₁, y₂⟩
    apply Prod.ext
    · ext i
      simp [planePointSampleShift, planePointSampleUnshift,
        plowDimPlanePointQuery, spacePointLinearCombination,
        spacePointCoordinatePlaneParam, spacePointBaseCoord,
        spacePointPlaneDirOne, spacePointPlaneDirTwo, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply]
      ring
    · rfl
  right_inv := by
    intro sample
    rcases sample with ⟨x, y₁, y₂⟩
    apply Prod.ext
    · ext i
      simp [planePointSampleShift, planePointSampleUnshift,
        plowDimPlanePointQuery, spacePointLinearCombination,
        spacePointCoordinatePlaneParam, spacePointBaseCoord,
        spacePointPlaneDirOne, spacePointPlaneDirTwo, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply]
      ring
    · rfl

omit [DecidableEq F] [Fintype Fˣ] in
/-- Uniform probabilities are invariant under the flat pointwise base shift. -/
theorem eventProb_planePointSampleShift_eq
    (E : PlowDimPlanePointSample K F q → Prop) (u : Fin 2 → F) :
    eventProb (fun sample : PlowDimPlanePointSample K F q =>
      E (planePointSampleShift (K := K) (F := F) (q := q) sample u)) =
        eventProb E := by
  classical
  unfold eventProb Probability.avg
  congr 1
  exact Fintype.sum_equiv
    (planePointSampleShiftEquiv (K := K) (F := F) (q := q) u)
    (fun sample : PlowDimPlanePointSample K F q =>
      if E (planePointSampleShift (K := K) (F := F) (q := q) sample u) then
        (1 : ℝ)
      else
        0)
    (fun sample : PlowDimPlanePointSample K F q => if E sample then (1 : ℝ) else 0)
    (fun _sample => rfl)

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Successive flat pointwise base shifts add their bivariate coordinates. -/
theorem planePointSampleShift_shift
    (sample : PlowDimPlanePointSample K F q) (u v : Fin 2 → F) :
    planePointSampleShift (K := K) (F := F) (q := q)
        (planePointSampleShift (K := K) (F := F) (q := q) sample u) v =
      planePointSampleShift (K := K) (F := F) (q := q) sample
        (fun i => u i + v i) := by
  rcases sample with ⟨x, y₁, y₂⟩
  apply Prod.ext
  · ext i
    simp [planePointSampleShift, plowDimPlanePointQuery,
      spacePointLinearCombination, spacePointCoordinatePlaneParam,
      spacePointBaseCoord, spacePointPlaneDirOne, spacePointPlaneDirTwo,
      Pi.add_apply, Pi.smul_apply]
    ring
  · rfl

/--
Pointwise flat acceptance at coordinate `u`, the local event of Lemma 6.3: either the sampled
direction pair is degenerate, or the sampled local plane answer, evaluated at `u`, agrees with the
point word at the corresponding point of the plane.
-/
def planeOracleFlatLocalPointwiseAccept
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (sample : PlowDimPlanePointSample K F q) (u : Fin 2 → F) : Prop :=
  manifoldDirectionPairBad (K := K) (F := F) (m := q) sample ∨
    MvPolynomial.eval u
        (planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A sample) =
      planeOracleFlatWord (K := K) (F := F) s B
        (plowDimPlanePointQuery (K := K) (F := F) (m := q) sample u)

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- At the base coordinate, local pointwise flat acceptance is the usual tester event. -/
theorem planeOracleFlatLocalPointwiseAccept_base_iff
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (sample : PlowDimPlanePointSample K F q) :
    planeOracleFlatLocalPointwiseAccept
        (K := K) (F := F) (d0 := d0) s B A sample
        (plowDimPlanePointParam F) ↔
      planeOracleFlatAccept
        (K := K) (F := F) (d0 := d0) s B A sample := by
  constructor
  · intro h
    rcases h with hbad | hvalue
    · exact Or.inl hbad
    · exact Or.inr (by simpa [planeOracleFlatAccept, plowDimPlanePointAccepts,
        planeOracleFlatLocalPointwiseAccept, plowDimPlanePointQuery_base] using hvalue)
  · intro h
    rcases h with hbad | hvalue
    · exact Or.inl hbad
    · exact Or.inr (by simpa [planeOracleFlatAccept, plowDimPlanePointAccepts,
        planeOracleFlatLocalPointwiseAccept, plowDimPlanePointQuery_base] using hvalue)

omit [DecidableEq F] [Fintype Fˣ] in
/--
At the base coordinate, the same-view local pointwise acceptance mass is the
ordinary flat surface consistency.
-/
theorem eventProb_planeOracleFlatLocalPointwiseAccept_base_eq_consistency
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0) :
    eventProb (fun sample : PlowDimPlanePointSample K F q =>
        planeOracleFlatLocalPointwiseAccept
          (K := K) (F := F) (d0 := d0) s B A sample
          (plowDimPlanePointParam F)) =
      (plowDimPlaneOracleFlatSurface
        (K := K) (F := F) (d0 := d0) s B A).consistency := by
  calc
    eventProb (fun sample : PlowDimPlanePointSample K F q =>
        planeOracleFlatLocalPointwiseAccept
          (K := K) (F := F) (d0 := d0) s B A sample
          (plowDimPlanePointParam F))
        = eventProb (fun sample : PlowDimPlanePointSample K F q =>
            planeOracleFlatAccept
              (K := K) (F := F) (d0 := d0) s B A sample) := by
          exact eventProb_eq_of_iff
            (planeOracleFlatLocalPointwiseAccept_base_iff
              (K := K) (F := F) (d0 := d0) s B A)
    _ = (plowDimPlaneOracleFlatSurface
          (K := K) (F := F) (d0 := d0) s B A).consistency := by
          rfl

/--
Raw local point-density of a global candidate on a fixed represented plane
sample: the fraction of coordinates of this represented plane where the
candidate and the flat point word agree.  This is the per-plane
`pointSetAgreementRate` to which the Corollary 5.6 variance theorem applies.
-/
def planeOracleFlatPointwiseRawDensity
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin q) F)
    (sample : PlowDimPlanePointSample K F q) : ℝ := by
  classical
  exact
    eventProb (fun u : Fin 2 → F =>
      planeOracleFlatWord (K := K) (F := F) s B
          (plowDimPlanePointQuery (K := K) (F := F) (m := q) sample u) =
        MvPolynomial.eval
          (plowDimPlanePointQuery (K := K) (F := F) (m := q) sample u) P)

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
The raw flat pointwise candidate density is exactly the generic
`pointSetAgreementRate` over the coordinates of the sampled represented plane.
-/
theorem planeOracleFlatPointwiseRawDensity_eq_pointSetAgreementRate
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin q) F)
    (sample : PlowDimPlanePointSample K F q) :
    planeOracleFlatPointwiseRawDensity
        (K := K) (F := F) s B P sample =
      pointSetAgreementRate
        (fun u : Fin 2 → F =>
          planeOracleFlatWord (K := K) (F := F) s B
            (plowDimPlanePointQuery (K := K) (F := F) (m := q) sample u))
        (fun u : Fin 2 → F =>
          MvPolynomial.eval
            (plowDimPlanePointQuery (K := K) (F := F) (m := q) sample u) P) := by
  unfold planeOracleFlatPointwiseRawDensity pointSetAgreementRate eventProb
    Agreement.propIndicator
  rfl

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- The raw flat pointwise candidate density is nonnegative. -/
theorem planeOracleFlatPointwiseRawDensity_nonneg
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin q) F)
    (sample : PlowDimPlanePointSample K F q) :
    0 ≤ planeOracleFlatPointwiseRawDensity
      (K := K) (F := F) s B P sample := by
  rw [planeOracleFlatPointwiseRawDensity]
  exact eventProb_nonneg _

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- The raw flat pointwise candidate density is at most one. -/
theorem planeOracleFlatPointwiseRawDensity_le_one
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin q) F)
    (sample : PlowDimPlanePointSample K F q) :
    planeOracleFlatPointwiseRawDensity
      (K := K) (F := F) s B P sample ≤ 1 := by
  rw [planeOracleFlatPointwiseRawDensity]
  exact eventProb_le_one _

omit [DecidableEq F] [Fintype Fˣ] in
/--
Corollary 5.6 (Jensen form) for the raw represented-plane density: its variance around the
global agreement is at most `1 / |K|`. The proof is the paper's higher-dimensional sampler step:
average a plane over its internal subfield lines, apply Jensen, then use the line-sampler
variance theorem.
-/
theorem planeOracleFlatPointwiseRawDensity_variance_le_inv_cardK
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin q) F) :
    Probability.avg (fun sample : PlowDimPlanePointSample K F q =>
      (planeOracleFlatPointwiseRawDensity
          (K := K) (F := F) s B P sample -
        lowDegreeAgreementProb (planeOracleFlatWord (K := K) (F := F) s B) P) ^
        (2 : ℕ)) ≤
      1 / (Fintype.card K : ℝ) := by
  classical
  have hraw :
      ∀ sample : PlowDimPlanePointSample K F q,
        planeOracleFlatPointwiseRawDensity
            (K := K) (F := F) s B P sample =
          plowDimFixedCorePointwiseRawDensity
            (K := K) (F := F) (m := q)
            (planeOracleFlatWord (K := K) (F := F) s B) P sample := by
    intro sample
    rfl
  calc
    Probability.avg (fun sample : PlowDimPlanePointSample K F q =>
      (planeOracleFlatPointwiseRawDensity
          (K := K) (F := F) s B P sample -
        lowDegreeAgreementProb (planeOracleFlatWord (K := K) (F := F) s B) P) ^
        (2 : ℕ))
        =
      Probability.avg (fun sample : PlowDimPlanePointSample K F q =>
        (plowDimFixedCorePointwiseRawDensity
            (K := K) (F := F) (m := q)
            (planeOracleFlatWord (K := K) (F := F) s B) P sample -
          lowDegreeAgreementProb
            (planeOracleFlatWord (K := K) (F := F) s B) P) ^
          (2 : ℕ)) := by
          apply Probability.avg_eq_of_const
          intro sample
          rw [hraw sample]
    _ ≤ 1 / (Fintype.card K : ℝ) :=
        plowDimFixedCorePointwiseRawDensity_variance_le_inv_cardK
          (K := K) (F := F) (m := q)
          (planeOracleFlatWord (K := K) (F := F) s B) P

/--
Normalized local point-density of a global candidate on a fixed represented
plane sample. On a degenerate represented direction pair it is `1`, matching
the automatic acceptance of the tester in that case.
-/
def planeOracleFlatPointwiseDensity
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin q) F)
    (sample : PlowDimPlanePointSample K F q) : ℝ := by
  classical
  exact
    if manifoldDirectionPairBad (K := K) (F := F) (m := q) sample then
      1
    else
      planeOracleFlatPointwiseRawDensity
        (K := K) (F := F) s B P sample

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- On bad represented directions, normalized density is charged as `1`. -/
theorem planeOracleFlatPointwiseDensity_eq_one_of_bad
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin q) F)
    (sample : PlowDimPlanePointSample K F q)
    (hbad : manifoldDirectionPairBad (K := K) (F := F) (m := q) sample) :
    planeOracleFlatPointwiseDensity
      (K := K) (F := F) s B P sample = 1 := by
  rw [planeOracleFlatPointwiseDensity]
  simp [hbad]

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- On nonbad represented directions, normalized density is the raw point-density. -/
theorem planeOracleFlatPointwiseDensity_eq_raw_of_not_bad
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin q) F)
    (sample : PlowDimPlanePointSample K F q)
    (hnotbad : ¬ manifoldDirectionPairBad (K := K) (F := F) (m := q) sample) :
    planeOracleFlatPointwiseDensity
      (K := K) (F := F) s B P sample =
      planeOracleFlatPointwiseRawDensity
        (K := K) (F := F) s B P sample := by
  rw [planeOracleFlatPointwiseDensity]
  simp [hnotbad]

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- The flat pointwise candidate density is nonnegative. -/
theorem planeOracleFlatPointwiseDensity_nonneg
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin q) F)
    (sample : PlowDimPlanePointSample K F q) :
    0 ≤ planeOracleFlatPointwiseDensity
      (K := K) (F := F) s B P sample := by
  classical
  by_cases hbad : manifoldDirectionPairBad (K := K) (F := F) (m := q) sample
  · rw [planeOracleFlatPointwiseDensity_eq_one_of_bad s B P sample hbad]
    norm_num
  · rw [planeOracleFlatPointwiseDensity]
    simp [hbad]
    exact planeOracleFlatPointwiseRawDensity_nonneg
      (K := K) (F := F) s B P sample

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- The flat pointwise candidate density is at most one. -/
theorem planeOracleFlatPointwiseDensity_le_one
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin q) F)
    (sample : PlowDimPlanePointSample K F q) :
    planeOracleFlatPointwiseDensity
      (K := K) (F := F) s B P sample ≤ 1 := by
  classical
  by_cases hbad : manifoldDirectionPairBad (K := K) (F := F) (m := q) sample
  · rw [planeOracleFlatPointwiseDensity_eq_one_of_bad s B P sample hbad]
  · rw [planeOracleFlatPointwiseDensity]
    simp [hbad]
    exact planeOracleFlatPointwiseRawDensity_le_one
      (K := K) (F := F) s B P sample

omit [DecidableEq F] [Fintype Fˣ] in
/--
The normalized density's centered second moment is bounded by the raw
represented-plane second moment plus the bad-direction probability. Off the
bad event the two densities coincide; on it both the normalized
density and the global agreement lie in `[0,1]`, so the square is at most `1`.
-/
theorem planeOracleFlatPointwiseDensity_variance_le_raw_add_bad
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin q) F) :
    Probability.avg (fun sample : PlowDimPlanePointSample K F q =>
      (planeOracleFlatPointwiseDensity
          (K := K) (F := F) s B P sample -
        lowDegreeAgreementProb (planeOracleFlatWord (K := K) (F := F) s B) P) ^
        (2 : ℕ)) ≤
      Probability.avg (fun sample : PlowDimPlanePointSample K F q =>
        (planeOracleFlatPointwiseRawDensity
            (K := K) (F := F) s B P sample -
          lowDegreeAgreementProb (planeOracleFlatWord (K := K) (F := F) s B) P) ^
          (2 : ℕ)) +
        eventProb (fun sample : PlowDimPlanePointSample K F q =>
          manifoldDirectionPairBad (K := K) (F := F) (m := q) sample) := by
  classical
  let globalDensity : ℝ :=
    lowDegreeAgreementProb (planeOracleFlatWord (K := K) (F := F) s B) P
  let RawSq : PlowDimPlanePointSample K F q → ℝ := fun sample =>
    (planeOracleFlatPointwiseRawDensity
        (K := K) (F := F) s B P sample - globalDensity) ^ (2 : ℕ)
  let Bad : PlowDimPlanePointSample K F q → Prop := fun sample =>
    manifoldDirectionPairBad (K := K) (F := F) (m := q) sample
  have hglobal_nonneg : 0 ≤ globalDensity := eventProb_nonneg _
  have hglobal_le_one : globalDensity ≤ 1 := eventProb_le_one _
  have hpoint :
      ∀ sample : PlowDimPlanePointSample K F q,
        (planeOracleFlatPointwiseDensity
            (K := K) (F := F) s B P sample - globalDensity) ^ (2 : ℕ) ≤
          RawSq sample + if Bad sample then (1 : ℝ) else 0 := by
    intro sample
    by_cases hbad : Bad sample
    · have hleft_le_one :
          (planeOracleFlatPointwiseDensity
              (K := K) (F := F) s B P sample - globalDensity) ^ (2 : ℕ) ≤ 1 :=
        sq_sub_le_one_of_unit_interval
          (planeOracleFlatPointwiseDensity_nonneg
            (K := K) (F := F) s B P sample)
          (planeOracleFlatPointwiseDensity_le_one
            (K := K) (F := F) s B P sample)
          hglobal_nonneg hglobal_le_one
      have hraw_nonneg : 0 ≤ RawSq sample := sq_nonneg _
      simp [Bad, hbad]
      linarith
    · have hdensity_eq :
          planeOracleFlatPointwiseDensity
            (K := K) (F := F) s B P sample =
          planeOracleFlatPointwiseRawDensity
            (K := K) (F := F) s B P sample :=
        planeOracleFlatPointwiseDensity_eq_raw_of_not_bad s B P sample hbad
      simp [RawSq, Bad, hbad, hdensity_eq]
  calc
    Probability.avg (fun sample : PlowDimPlanePointSample K F q =>
      (planeOracleFlatPointwiseDensity
          (K := K) (F := F) s B P sample -
        lowDegreeAgreementProb (planeOracleFlatWord (K := K) (F := F) s B) P) ^
        (2 : ℕ))
        ≤ Probability.avg (fun sample : PlowDimPlanePointSample K F q =>
            RawSq sample + if Bad sample then (1 : ℝ) else 0) := by
          change
            Probability.avg (fun sample : PlowDimPlanePointSample K F q =>
              (planeOracleFlatPointwiseDensity
                  (K := K) (F := F) s B P sample - globalDensity) ^
                (2 : ℕ)) ≤
              Probability.avg (fun sample : PlowDimPlanePointSample K F q =>
                RawSq sample + if Bad sample then (1 : ℝ) else 0)
          exact Probability.avg_le_avg' hpoint
    _ = Probability.avg RawSq + eventProb Bad := by rw [avg_add]; rfl
    _ =
      Probability.avg (fun sample : PlowDimPlanePointSample K F q =>
        (planeOracleFlatPointwiseRawDensity
            (K := K) (F := F) s B P sample -
          lowDegreeAgreementProb (planeOracleFlatWord (K := K) (F := F) s B) P) ^
          (2 : ℕ)) +
        eventProb (fun sample : PlowDimPlanePointSample K F q =>
          manifoldDirectionPairBad (K := K) (F := F) (m := q) sample) := by
          rfl

omit [DecidableEq F] [Fintype Fˣ] in
/--
Flat pointwise variance with the bad-direction event included: the
raw Corollary 5.6 variance budget `1 / |K|` plus the probability of a degenerate direction pair.
-/
theorem planeOracleFlatPointwiseDensity_variance_le_inv_cardK_add_bad
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin q) F) :
    Probability.avg (fun sample : PlowDimPlanePointSample K F q =>
      (planeOracleFlatPointwiseDensity
          (K := K) (F := F) s B P sample -
        lowDegreeAgreementProb (planeOracleFlatWord (K := K) (F := F) s B) P) ^
        (2 : ℕ)) ≤
      1 / (Fintype.card K : ℝ) +
        eventProb (fun sample : PlowDimPlanePointSample K F q =>
          manifoldDirectionPairBad (K := K) (F := F) (m := q) sample) := by
  have hsplit :=
    planeOracleFlatPointwiseDensity_variance_le_raw_add_bad
      (K := K) (F := F) s B P
  have hraw :=
    planeOracleFlatPointwiseRawDensity_variance_le_inv_cardK
      (K := K) (F := F) s B P
  nlinarith

omit [DecidableEq F] [Fintype Fˣ] in
/--
The flat pointwise variance budget in the paper's form:
`1 / |K|` from the raw sampler plus `2 / |K|^(q-1)` for degenerate represented
direction pairs.
-/
theorem planeOracleFlatPointwiseDensity_variance_le_inv_cardK_add_two_div_pred
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin q) F) (hq_pos : 0 < q) :
    Probability.avg (fun sample : PlowDimPlanePointSample K F q =>
      (planeOracleFlatPointwiseDensity
          (K := K) (F := F) s B P sample -
        lowDegreeAgreementProb (planeOracleFlatWord (K := K) (F := F) s B) P) ^
        (2 : ℕ)) ≤
      1 / (Fintype.card K : ℝ) +
        2 / (Fintype.card K : ℝ) ^ (q - 1) := by
  classical
  have hmain :=
    planeOracleFlatPointwiseDensity_variance_le_inv_cardK_add_bad
      (K := K) (F := F) s B P
  have hbad :=
    eventProb_manifoldDirectionPairBad_le_two_div_pred
      (K := K) (F := F) (m := q) hq_pos
  nlinarith

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
On a nonbad represented plane explained by a global polynomial, the local
pointwise acceptance mass is bounded by the raw candidate point-density.
-/
theorem planeOracleFlatLocalPointwiseAcceptMass_le_rawDensity_of_explains_of_not_bad
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (P : MvPolynomial (Fin q) F)
    (sample : PlowDimPlanePointSample K F q)
    (hnotbad : ¬ manifoldDirectionPairBad (K := K) (F := F) (m := q) sample)
    (hExplains :
      planeOracleFlatExplains
        (K := K) (F := F) (d0 := d0) s A P sample) :
    eventProb (fun u : Fin 2 → F =>
        planeOracleFlatLocalPointwiseAccept
          (K := K) (F := F) (d0 := d0) s B A sample u) ≤
      planeOracleFlatPointwiseRawDensity
        (K := K) (F := F) s B P sample := by
  classical
  rw [planeOracleFlatPointwiseRawDensity]
  apply eventProb_mono
  intro u hu
  rcases hu with hbad | hvalue
  · exact False.elim (hnotbad hbad)
  · rw [planeOracleFlatExplains] at hExplains
    calc
      planeOracleFlatWord (K := K) (F := F) s B
          (plowDimPlanePointQuery (K := K) (F := F) (m := q) sample u)
          = MvPolynomial.eval u
              (planeOracleFlatOracle
                (K := K) (F := F) (d0 := d0) s A sample) := by
              exact hvalue.symm
      _ = MvPolynomial.eval u
              (plowDimPlanePointGlobalRestriction
                (K := K) (F := F) (m := q) P sample) := by
              rw [hExplains]
      _ = MvPolynomial.eval
              (plowDimPlanePointQuery (K := K) (F := F) (m := q) sample u) P :=
              eval_plowDimPlanePointGlobalRestriction_at
                (K := K) (F := F) (m := q) P sample u

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
If a global polynomial explains the sampled flat local plane, then the local
pointwise acceptance mass on that same represented plane is bounded by the
candidate's local point-density.
-/
theorem planeOracleFlatLocalPointwiseAcceptMass_le_density_of_explains
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (P : MvPolynomial (Fin q) F)
    (sample : PlowDimPlanePointSample K F q)
    (hExplains :
      planeOracleFlatExplains
        (K := K) (F := F) (d0 := d0) s A P sample) :
    eventProb (fun u : Fin 2 → F =>
        planeOracleFlatLocalPointwiseAccept
          (K := K) (F := F) (d0 := d0) s B A sample u) ≤
      planeOracleFlatPointwiseDensity
        (K := K) (F := F) s B P sample := by
  classical
  by_cases hbad : manifoldDirectionPairBad (K := K) (F := F) (m := q) sample
  · rw [planeOracleFlatPointwiseDensity_eq_one_of_bad s B P sample hbad]
    exact eventProb_le_one _
  · rw [planeOracleFlatPointwiseDensity_eq_raw_of_not_bad s B P sample hbad]
    exact planeOracleFlatLocalPointwiseAcceptMass_le_rawDensity_of_explains_of_not_bad
      (K := K) (F := F) (d0 := d0) s B A P sample hbad hExplains

omit [DecidableEq F] [Fintype Fˣ] in
/--
One-sided deviation bound for the flat pointwise density.  The variance
hypothesis is the Corollary 5.6 sampler bound; this lemma is the finite
Chebyshev bookkeeping that converts that variance into the `deviation` field of
`MRLemma9PointwiseSelectionData`.
-/
theorem planeOracleFlatPointwiseDensity_deviation_le_of_variance
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin q) F)
    {eps eta : ℝ} (heps_pos : 0 < eps)
    (hvar :
      Probability.avg (fun sample : PlowDimPlanePointSample K F q =>
        (planeOracleFlatPointwiseDensity
            (K := K) (F := F) s B P sample -
          lowDegreeAgreementProb
            (planeOracleFlatWord (K := K) (F := F) s B) P) ^ (2 : ℕ)) ≤ eta) :
    eventProb (fun sample : PlowDimPlanePointSample K F q =>
      lowDegreeAgreementProb (planeOracleFlatWord (K := K) (F := F) s B) P + eps ≤
        planeOracleFlatPointwiseDensity
          (K := K) (F := F) s B P sample) ≤
      eta / eps ^ (2 : ℕ) := by
  classical
  calc
    eventProb (fun sample : PlowDimPlanePointSample K F q =>
      lowDegreeAgreementProb (planeOracleFlatWord (K := K) (F := F) s B) P + eps ≤
        planeOracleFlatPointwiseDensity
          (K := K) (F := F) s B P sample)
        ≤ eventProb (fun sample : PlowDimPlanePointSample K F q =>
            eps ≤ |(
              planeOracleFlatPointwiseDensity
                (K := K) (F := F) s B P sample -
              lowDegreeAgreementProb
                (planeOracleFlatWord (K := K) (F := F) s B) P)|) := by
            apply eventProb_mono
            intro sample hsample
            have hdiff :
                eps ≤
                  planeOracleFlatPointwiseDensity
                    (K := K) (F := F) s B P sample -
                    lowDegreeAgreementProb
                      (planeOracleFlatWord (K := K) (F := F) s B) P := by
              linarith
            exact hdiff.trans (le_abs_self _)
    _ ≤ eta / eps ^ (2 : ℕ) :=
        sampledDensity_deviation_le_of_variance_bound
          (density := fun sample : PlowDimPlanePointSample K F q =>
            planeOracleFlatPointwiseDensity
              (K := K) (F := F) s B P sample)
          (globalDensity :=
            lowDegreeAgreementProb
              (planeOracleFlatWord (K := K) (F := F) s B) P)
          heps_pos hvar

omit [DecidableEq F] [Fintype Fˣ] in
/--
Deviation bound for normalized flat pointwise density with the raw sampler
budget and the explicit bad-direction probability.
-/
theorem planeOracleFlatPointwiseDensity_deviation_le_inv_cardK_add_bad
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin q) F)
    {eps : ℝ} (heps_pos : 0 < eps) :
    eventProb (fun sample : PlowDimPlanePointSample K F q =>
      lowDegreeAgreementProb (planeOracleFlatWord (K := K) (F := F) s B) P + eps ≤
        planeOracleFlatPointwiseDensity
          (K := K) (F := F) s B P sample) ≤
      (1 / (Fintype.card K : ℝ) +
        eventProb (fun sample : PlowDimPlanePointSample K F q =>
          manifoldDirectionPairBad (K := K) (F := F) (m := q) sample)) /
        eps ^ (2 : ℕ) :=
  planeOracleFlatPointwiseDensity_deviation_le_of_variance
    (K := K) (F := F) s B P heps_pos
    (planeOracleFlatPointwiseDensity_variance_le_inv_cardK_add_bad
      (K := K) (F := F) s B P)

omit [DecidableEq F] [Fintype Fˣ] in
/--
The deviation bound for normalized flat pointwise density in the paper's form:
the probability that the density exceeds the global agreement by at least `eps` is at most
`(1 / |K| + 2 / |K|^(q-1)) / eps²`, with `1 / |K|` from Corollary 5.6 and `2 / |K|^(q-1)` from
bad represented direction pairs.
-/
theorem planeOracleFlatPointwiseDensity_deviation_le_inv_cardK_add_two_div_pred
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin q) F)
    {eps : ℝ} (heps_pos : 0 < eps) (hq_pos : 0 < q) :
    eventProb (fun sample : PlowDimPlanePointSample K F q =>
      lowDegreeAgreementProb (planeOracleFlatWord (K := K) (F := F) s B) P + eps ≤
        planeOracleFlatPointwiseDensity
          (K := K) (F := F) s B P sample) ≤
      (1 / (Fintype.card K : ℝ) +
        2 / (Fintype.card K : ℝ) ^ (q - 1)) / eps ^ (2 : ℕ) :=
  planeOracleFlatPointwiseDensity_deviation_le_of_variance
    (K := K) (F := F) s B P heps_pos
    (planeOracleFlatPointwiseDensity_variance_le_inv_cardK_add_two_div_pred
      (K := K) (F := F) s B P hq_pos)

/--
Shifted-base flat acceptance at coordinate `u`: the queried coordinate is made
the represented base point before running the ordinary tester.  This event has
the same average mass as consistency by a finite change of variables, but it is
not the same as `planeOracleFlatLocalPointwiseAccept` for an arbitrary
representation-indexed plane oracle.
-/
def planeOracleFlatShiftedBaseAccept
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (sample : PlowDimPlanePointSample K F q) (u : Fin 2 → F) : Prop :=
  plowDimPlanePointAccepts (K := K) (F := F) (m := q)
    (planeOracleFlatWord (K := K) (F := F) s B)
    (planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A)
    (planePointSampleShift (K := K) (F := F) (q := q) sample u)

omit [DecidableEq F] [Fintype Fˣ] in
/--
For each fixed coordinate `u`, the shifted-base flat acceptance mass equals
ordinary flat surface consistency.
-/
theorem eventProb_planeOracleFlatShiftedBaseAccept_eq_consistency
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (u : Fin 2 → F) :
    eventProb (fun sample : PlowDimPlanePointSample K F q =>
        planeOracleFlatShiftedBaseAccept
          (K := K) (F := F) (d0 := d0) s B A sample u) =
      (plowDimPlaneOracleFlatSurface
        (K := K) (F := F) (d0 := d0) s B A).consistency := by
  let E : PlowDimPlanePointSample K F q → Prop := fun sample =>
    plowDimPlanePointAccepts (K := K) (F := F) (m := q)
      (planeOracleFlatWord (K := K) (F := F) s B)
      (planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A)
      sample
  calc
    eventProb (fun sample : PlowDimPlanePointSample K F q =>
        planeOracleFlatShiftedBaseAccept
          (K := K) (F := F) (d0 := d0) s B A sample u)
        = eventProb (fun sample : PlowDimPlanePointSample K F q =>
            E (planePointSampleShift (K := K) (F := F) (q := q) sample u)) := by
          rfl
    _ = eventProb E :=
          eventProb_planePointSampleShift_eq (K := K) (F := F) (q := q) E u
    _ = (plowDimPlaneOracleFlatSurface
          (K := K) (F := F) (d0 := d0) s B A).consistency := by
          rfl

omit [DecidableEq F] [Fintype Fˣ] in
/--
Averaging shifted-base flat acceptance over all bivariate coordinates preserves
flat surface consistency. This is a finite change-of-variables identity; the
local event of Lemma 6.3 is `planeOracleFlatLocalPointwiseAccept`.
-/
theorem planeOracleFlatShiftedBaseAccept_avg_eq_consistency
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0) :
    Probability.avg (fun sample : PlowDimPlanePointSample K F q =>
      eventProb (fun u : Fin 2 → F =>
        planeOracleFlatShiftedBaseAccept
          (K := K) (F := F) (d0 := d0) s B A sample u)) =
      (plowDimPlaneOracleFlatSurface
        (K := K) (F := F) (d0 := d0) s B A).consistency := by
  classical
  let E : PlowDimPlanePointSample K F q × (Fin 2 → F) → Prop := fun pair =>
    planeOracleFlatShiftedBaseAccept
      (K := K) (F := F) (d0 := d0) s B A pair.1 pair.2
  calc
    Probability.avg (fun sample : PlowDimPlanePointSample K F q =>
      eventProb (fun u : Fin 2 → F =>
        planeOracleFlatShiftedBaseAccept
          (K := K) (F := F) (d0 := d0) s B A sample u))
        = eventProb E := by
          rw [eventProb_prod_eq_avg_right]
    _ = Probability.avg (fun u : Fin 2 → F =>
          eventProb (fun sample : PlowDimPlanePointSample K F q =>
            E (sample, u))) := by
          rw [eventProb_prod_eq_avg_left]
    _ = Probability.avg (fun _u : Fin 2 → F =>
          (plowDimPlaneOracleFlatSurface
            (K := K) (F := F) (d0 := d0) s B A).consistency) := by
          apply Probability.avg_eq_of_const
          intro u
          exact eventProb_planeOracleFlatShiftedBaseAccept_eq_consistency
            (K := K) (F := F) (d0 := d0) s B A u
    _ = (plowDimPlaneOracleFlatSurface
          (K := K) (F := F) (d0 := d0) s B A).consistency := by
          unfold Probability.avg
          simp [Finset.sum_const, nsmul_eq_mul]

end Section6

end

end
end PCP.MRLowDegree
