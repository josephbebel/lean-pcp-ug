import PCP.MRLowDegree.SpacePoint.Decoding.Boundary
import Codes.ListDecoding.LocalDecoding
import PCP.LDT.Sampling
import PCP.MRLowDegree.DimensionInduction.Selection

/-!
# Pointwise fixed-core plane sampler for Lemma 9.1

This file develops the pointwise form of the Lemma 6.3 selection step of Moshkovitz–Raz,
*Sub-constant error low degree test of almost-linear size*, for the fixed-core plane sampler
used in the proof of Lemma 9.1.  A represented plane sample supplies a local bivariate answer;
an extra coordinate `u : Fin 2 → F` evaluates that answer at another point of the same plane.

## Main definitions

* `plowDimFixedCorePointwiseDensity`: the fraction of points of a represented plane on which
  the point oracle `B` agrees with a global candidate `P`; samples whose recovered chart is
  dependent count with density `1`, because the patched fixed-core plane oracle accepts them
  automatically.
* `plowDimFixedCorePointwiseFullCoverage`: the coverage hypothesis (every short list of
  low-degree candidates that explains enough acceptance also accounts, pointwise, for almost
  all of the plane points).
* `PlowDimFixedCorePointwiseSelectionContracts`: the numerical inputs of the selection step.

## Main results

* `plowDimFixedCorePointwiseRawDensity_variance_le_inv_cardK`: the unpatched density has
  variance at most `1/|K|` (Corollary 5.6 and Jensen's inequality over the subfield lines
  inside the plane).
* `plowDimFixedCorePointwiseDensity_variance_le_inv_cardK_add_dependent`: the patched density
  has variance at most `1/|K|` plus the probability of a dependent chart.
* `plowDimFixedCorePointwiseDensity_deviation_le_of_variance`: the Chebyshev bound obtained
  from a variance bound.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Codes.ReedMuller Probability Codes PCP.MRLowDegree.ReedMuller Codes.ReedMuller Probability Codes

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

/--
The ambient point obtained by evaluating a represented plane sample
at a bivariate coordinate.
-/
def plowDimPlanePointQuery
    (sample : PlowDimPlanePointSample K F m) (u : Fin 2 → F) :
    ManifoldAmbient F m :=
  spacePointLinearCombination (K := K) (F := F)
    sample.1 sample.2.1 sample.2.2
    (spacePointCoordinatePlaneParam (F := F)
      (spacePointBaseCoord F) (spacePointPlaneDirOne F)
      (spacePointPlaneDirTwo F) u)

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- At the zero bivariate coordinate, the represented plane query is its base point. -/
theorem plowDimPlanePointQuery_base
    (sample : PlowDimPlanePointSample K F m) :
    plowDimPlanePointQuery (K := K) (F := F) (m := m) sample
        (plowDimPlanePointParam F) =
      sample.1 := by
  unfold plowDimPlanePointQuery
  rw [spacePointCoordinatePlaneParam_base_zero]
  exact spacePointLinearCombination_baseCoord
    (K := K) (F := F) sample.1 sample.2.1 sample.2.2

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
Evaluating a global polynomial's represented-plane restriction at an arbitrary
bivariate coordinate is the same as evaluating the global polynomial at the
corresponding ambient query point.
-/
theorem eval_plowDimPlanePointGlobalRestriction_at
    (P : MvPolynomial (Fin m) F)
    (sample : PlowDimPlanePointSample K F m) (u : Fin 2 → F) :
    MvPolynomial.eval u
        (plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P sample) =
      MvPolynomial.eval
        (plowDimPlanePointQuery (K := K) (F := F) (m := m) sample u) P := by
  rw [plowDimPlanePointGlobalRestriction, eval_spacePointCoordinatePlanePullback,
    eval_manifoldRestrictionPolynomial]
  rfl

/--
The chart recovered from a fixed-core represented plane sample is dependent.  On exactly these
samples `deterministicPlanePointOracleOfSpacePointAtCorePatched` replaces the local answer by
the constant base-point value.
-/
def plowDimFixedCoreRecoveredDependent
    (c : PlanePointFixedCore F)
    (sample : PlowDimPlanePointSample K F m) : Prop :=
  spacePointDependent (K := K) (F := F)
    (planePointBasePointFromQuery
      (K := K) (F := F) (m := m) sample.1 c sample.2.1 sample.2.2)
    sample.2.1 sample.2.2

/--
Pointwise fixed-core plane acceptance at a bivariate coordinate `u`: either the recovered chart
is dependent (such samples are accepted by the patched fixed-core plane oracle), or the patched
local bivariate answer at `u` equals `B` at the corresponding ambient point.
-/
def plowDimFixedCorePointwiseAccept
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (sample : PlowDimPlanePointSample K F m) (u : Fin 2 → F) : Prop :=
  plowDimFixedCoreRecoveredDependent (K := K) (F := F) (m := m) c sample ∨
    MvPolynomial.eval u
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := m) (d0 := d0) B A c sample) =
      B (plowDimPlanePointQuery (K := K) (F := F) (m := m) sample u)

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- At the base coordinate, pointwise acceptance is acceptance by the plane-point tester
`plowDimPlanePointAccepts` for the patched oracle. -/
theorem plowDimFixedCorePointwiseAccept_base_iff
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (sample : PlowDimPlanePointSample K F m) :
    plowDimFixedCorePointwiseAccept
        (K := K) (F := F) (m := m) (d0 := d0) B A c sample
        (plowDimPlanePointParam F) ↔
      plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := m) (d0 := d0) B A c) sample := by
  classical
  constructor
  · intro h
    rcases h with hdep | hvalue
    · right
      change
        spacePointDependent (K := K) (F := F)
          (planePointBasePointFromQuery
            (K := K) (F := F) (m := m) sample.1 c sample.2.1 sample.2.2)
          sample.2.1 sample.2.2 at hdep
      simp [deterministicPlanePointOracleOfSpacePointAtCorePatched,
        hdep]
    · by_cases hbad : manifoldDirectionPairBad (K := K) (F := F) (m := m) sample
      · exact Or.inl hbad
      · exact Or.inr (by simpa [plowDimPlanePointQuery_base] using hvalue)
  · intro h
    rcases h with hbad | hvalue
    · left
      exact manifoldDirectionPairBad_imp_spacePointDependent
        (K := K) (F := F) (m := m)
        ((planePointBasePointFromQuery
          (K := K) (F := F) (m := m) sample.1 c sample.2.1 sample.2.2),
          sample.2.1, sample.2.2) hbad
    · right
      simpa [plowDimPlanePointAccepts, plowDimPlanePointQuery_base] using hvalue

/--
Local point-density of a global candidate `P` on a represented plane sample: the fraction of
plane points where `B` agrees with `P`.  Samples with a dependent recovered chart get density
`1`, because the patched fixed-core plane oracle accepts them without a point-value check.
-/
def plowDimFixedCorePointwiseDensity
    (B : ManifoldAmbient F m → F)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (sample : PlowDimPlanePointSample K F m) : ℝ := by
  classical
  exact
    if plowDimFixedCoreRecoveredDependent (K := K) (F := F) (m := m)
        c sample then
      1
    else
      eventProb (fun u : Fin 2 → F =>
        B (plowDimPlanePointQuery (K := K) (F := F) (m := m) sample u) =
          MvPolynomial.eval
            (plowDimPlanePointQuery (K := K) (F := F) (m := m) sample u) P)

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- The unpatched local point-density: the fraction of points of the represented plane where `B`
agrees with `P`, with no special treatment of dependent charts. -/
def plowDimFixedCorePointwiseRawDensity
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin m) F)
    (sample : PlowDimPlanePointSample K F m) : ℝ :=
  eventProb (fun u : Fin 2 → F =>
    B (plowDimPlanePointQuery (K := K) (F := F) (m := m) sample u) =
      MvPolynomial.eval
        (plowDimPlanePointQuery (K := K) (F := F) (m := m) sample u) P)

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
The density of agreement between `B` and `P` on the subfield line obtained by freezing the second
bivariate coordinate of a represented plane at `a₂`.
-/
def plowDimFixedCorePointwiseLineDensity
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin m) F)
    (sample : PlowDimPlanePointSample K F m) (a₂ : F) : ℝ :=
  subfieldLineEventDensity (K := K) (F := F)
    (fun x : ManifoldAmbient F m => B x = MvPolynomial.eval x P)
    (sample.2.1, sample.1 + a₂ • embeddedDirection (F := F) sample.2.2)

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- Coordinates `(u₀,u₁)` reorganized as `(u₁,u₀)` for the line decomposition. -/
def plowDimFinTwoCoordEquivLineProduct (F : Type*) :
    (Fin 2 → F) ≃ F × F where
  toFun u := (u 1, u 0)
  invFun p := fun i => if i = 0 then p.2 else p.1
  left_inv := by
    intro u
    funext i
    fin_cases i <;> simp
  right_inv := by
    intro p
    ext <;> simp

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
The fixed-core plane query is the subfield line through the point obtained by
freezing the second plane coordinate.
-/
theorem plowDimPlanePointQuery_eq_subfieldLinePoint
    (sample : PlowDimPlanePointSample K F m) (u : Fin 2 → F) :
    plowDimPlanePointQuery (K := K) (F := F) (m := m) sample u =
      (sample.1 + u 1 • embeddedDirection (F := F) sample.2.2) +
        subfieldLineMap (K := K) (F := F) m sample.2.1 (u 0) := by
  ext i
  simp [plowDimPlanePointQuery, spacePointLinearCombination,
    spacePointCoordinatePlaneParam, spacePointBaseCoord, spacePointPlaneDirOne,
    spacePointPlaneDirTwo, subfieldLineMap, embeddedDirection, Pi.add_apply,
    Pi.smul_apply]
  ring

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
The raw fixed-core plane density is the average of the internal subfield-line
densities.
-/
theorem plowDimFixedCorePointwiseRawDensity_eq_avg_lineDensity
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin m) F)
    (sample : PlowDimPlanePointSample K F m) :
    plowDimFixedCorePointwiseRawDensity
        (K := K) (F := F) (m := m) B P sample =
      Probability.avg (fun a₂ : F =>
        plowDimFixedCorePointwiseLineDensity
          (K := K) (F := F) (m := m) B P sample a₂) := by
  classical
  let e := plowDimFinTwoCoordEquivLineProduct F
  let E : ManifoldAmbient F m → Prop := fun x => B x = MvPolynomial.eval x P
  let f : F × F → ℝ := fun p =>
    Agreement.propIndicator
      (E ((sample.1 + p.1 • embeddedDirection (F := F) sample.2.2) +
        subfieldLineMap (K := K) (F := F) m sample.2.1 p.2))
  have hcoords :
      plowDimFixedCorePointwiseRawDensity
          (K := K) (F := F) (m := m) B P sample =
        Probability.avg f := by
    calc
      plowDimFixedCorePointwiseRawDensity
          (K := K) (F := F) (m := m) B P sample
          = Probability.avg (fun u : Fin 2 → F => f (e u)) := by
            unfold plowDimFixedCorePointwiseRawDensity eventProb
            apply Probability.avg_eq_of_const
            intro u
            simp [f, E, e, plowDimFinTwoCoordEquivLineProduct,
              Agreement.propIndicator, plowDimPlanePointQuery_eq_subfieldLinePoint]
      _ = Probability.avg f := by
            exact spacePointUniformAvg_equiv e f
  rw [hcoords, avg_prod_eq_avg_right]
  apply Probability.avg_eq_of_const
  intro a₂
  unfold plowDimFixedCorePointwiseLineDensity subfieldLineEventDensity
  apply Probability.avg_eq_of_const
  intro a₁
  simp [f, E, Agreement.propIndicator]

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
The reparametrization of (represented plane sample, frozen coordinate) as (subfield direction,
ambient line base point) together with the remaining coordinates of the sample.
-/
def plowDimFixedCorePointwiseLineProjectionEquiv :
    PlowDimPlanePointSample K F m × F ≃
      (ManifoldDirection K m × ManifoldAmbient F m) ×
        (ManifoldDirection K m × F) where
  toFun sample :=
    ((sample.1.2.1,
      sample.1.1 + sample.2 • embeddedDirection (F := F) sample.1.2.2),
      (sample.1.2.2, sample.2))
  invFun sample :=
    (((sample.1.2 - sample.2.2 • embeddedDirection (F := F) sample.2.1),
      sample.1.1, sample.2.1), sample.2.2)
  left_inv := by
    intro sample
    rcases sample with ⟨⟨x, y₁, y₂⟩, a₂⟩
    ext i <;> simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  right_inv := by
    intro sample
    rcases sample with ⟨⟨y₁, x⟩, y₂, a₂⟩
    ext i <;> simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]

omit [DecidableEq F] [Fintype Fˣ] in
/--
The projected `(subfield direction, ambient line base)` coordinate of the
fixed-core internal-line sampler is uniform.
-/
theorem uniformAvg_plowDimFixedCorePointwiseLineProjection_eq
    (g : ManifoldDirection K m × ManifoldAmbient F m → ℝ) :
    Probability.avg (fun sample : PlowDimPlanePointSample K F m × F =>
        g (sample.1.2.1,
          sample.1.1 + sample.2 • embeddedDirection (F := F) sample.1.2.2)) =
      Probability.avg g := by
  classical
  have : Nonempty (ManifoldDirection K m × F) := ⟨(0, 0)⟩
  let e := plowDimFixedCorePointwiseLineProjectionEquiv
    (K := K) (F := F) (m := m)
  calc
    Probability.avg (fun sample : PlowDimPlanePointSample K F m × F =>
        g (sample.1.2.1,
          sample.1.1 + sample.2 • embeddedDirection (F := F) sample.1.2.2))
        =
      Probability.avg (fun sample :
          (ManifoldDirection K m × ManifoldAmbient F m) ×
            (ManifoldDirection K m × F) =>
          g sample.1) := by
        exact spacePointUniformAvg_equiv e
          (fun sample :
            (ManifoldDirection K m × ManifoldAmbient F m) ×
              (ManifoldDirection K m × F) =>
            g sample.1)
    _ = Probability.avg g := by
        exact spacePointUniformAvg_prod_fst_eq g

omit [DecidableEq F] [Fintype Fˣ] in
/--
The centered second moment of the internal-line density equals the second moment of the
subfield-line density `subfieldLineEventDensity` over uniform lines.
-/
theorem plowDimFixedCorePointwiseLineDensity_secondMoment_eq_concrete
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin m) F) :
    Probability.avg (fun sample : PlowDimPlanePointSample K F m × F =>
      (plowDimFixedCorePointwiseLineDensity
          (K := K) (F := F) (m := m) B P sample.1 sample.2 -
        lowDegreeAgreementProb B P) ^ (2 : ℕ)) =
      Probability.avg (fun sample : ManifoldDirection K m × ManifoldAmbient F m =>
        (subfieldLineEventDensity (K := K) (F := F)
            (fun x : ManifoldAmbient F m => B x = MvPolynomial.eval x P) sample -
          eventProb
            (fun x : ManifoldAmbient F m => B x = MvPolynomial.eval x P)) ^
          (2 : ℕ)) := by
  classical
  let E : ManifoldAmbient F m → Prop := fun x => B x = MvPolynomial.eval x P
  calc
    Probability.avg (fun sample : PlowDimPlanePointSample K F m × F =>
      (plowDimFixedCorePointwiseLineDensity
          (K := K) (F := F) (m := m) B P sample.1 sample.2 -
        lowDegreeAgreementProb B P) ^ (2 : ℕ))
        =
      Probability.avg (fun sample : PlowDimPlanePointSample K F m × F =>
        (subfieldLineEventDensity (K := K) (F := F) E
            (sample.1.2.1,
              sample.1.1 + sample.2 • embeddedDirection (F := F) sample.1.2.2) -
          eventProb E) ^ (2 : ℕ)) := by
        apply Probability.avg_eq_of_const
        intro sample
        simp [plowDimFixedCorePointwiseLineDensity, E, lowDegreeAgreementProb]
    _ =
      Probability.avg (fun sample : ManifoldDirection K m × ManifoldAmbient F m =>
        (subfieldLineEventDensity (K := K) (F := F) E sample - eventProb E) ^
          (2 : ℕ)) := by
        exact uniformAvg_plowDimFixedCorePointwiseLineProjection_eq
          (K := K) (F := F) (m := m)
          (fun sample : ManifoldDirection K m × ManifoldAmbient F m =>
            (subfieldLineEventDensity (K := K) (F := F) E sample -
              eventProb E) ^ (2 : ℕ))

omit [DecidableEq F] [Fintype Fˣ] in
/--
The unpatched fixed-core plane density has variance at most `1/|K|` around the global agreement
`lowDegreeAgreementProb B P`: by Jensen's inequality it is bounded by the average subfield-line
variance, which Corollary 5.6 bounds.
-/
theorem plowDimFixedCorePointwiseRawDensity_variance_le_inv_cardK
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin m) F) :
    Probability.avg (fun sample : PlowDimPlanePointSample K F m =>
      (plowDimFixedCorePointwiseRawDensity
          (K := K) (F := F) (m := m) B P sample -
        lowDegreeAgreementProb B P) ^ (2 : ℕ)) ≤
      1 / (Fintype.card K : ℝ) := by
  classical
  let μ : ℝ := lowDegreeAgreementProb B P
  let lineSq : PlowDimPlanePointSample K F m × F → ℝ := fun sample =>
    (plowDimFixedCorePointwiseLineDensity
        (K := K) (F := F) (m := m) B P sample.1 sample.2 - μ) ^ (2 : ℕ)
  have hraw_jensen :
      Probability.avg (fun sample : PlowDimPlanePointSample K F m =>
        (plowDimFixedCorePointwiseRawDensity
            (K := K) (F := F) (m := m) B P sample - μ) ^ (2 : ℕ)) ≤
        Probability.avg lineSq := by
    have : Nonempty F := ⟨0⟩
    exact subspace_density_variance_le_line_density_variance
      (Subspace := PlowDimPlanePointSample K F m) (Line := F)
      (lineDensity := fun sample a₂ =>
        plowDimFixedCorePointwiseLineDensity
          (K := K) (F := F) (m := m) B P sample a₂)
      (subspaceDensity := fun sample =>
        plowDimFixedCorePointwiseRawDensity
          (K := K) (F := F) (m := m) B P sample)
      (globalDensity := μ)
      (fun sample =>
        plowDimFixedCorePointwiseRawDensity_eq_avg_lineDensity
          (K := K) (F := F) (m := m) B P sample)
  have hline :
      Probability.avg lineSq ≤ 1 / (Fintype.card K : ℝ) := by
    let E : ManifoldAmbient F m → Prop := fun x => B x = MvPolynomial.eval x P
    have hvariance :=
      subfieldLineEventDensity_variance_le_eventProb_div_card
        (K := K) (F := F) (m := m) E
    have hprob : eventProb E ≤ 1 := eventProb_le_one E
    calc
      Probability.avg lineSq =
          Probability.avg (fun sample : ManifoldDirection K m × ManifoldAmbient F m =>
            (subfieldLineEventDensity (K := K) (F := F) E sample - eventProb E) ^
              (2 : ℕ)) := by
            dsimp [lineSq, μ, E]
            exact plowDimFixedCorePointwiseLineDensity_secondMoment_eq_concrete
              (K := K) (F := F) (m := m) B P
      _ ≤ eventProb E / (Fintype.card K : ℝ) := hvariance
      _ ≤ 1 / (Fintype.card K : ℝ) := by
            exact div_le_div_of_nonneg_right hprob (Nat.cast_nonneg _)
  calc
    Probability.avg (fun sample : PlowDimPlanePointSample K F m =>
      (plowDimFixedCorePointwiseRawDensity
          (K := K) (F := F) (m := m) B P sample -
        lowDegreeAgreementProb B P) ^ (2 : ℕ))
        = Probability.avg (fun sample : PlowDimPlanePointSample K F m =>
            (plowDimFixedCorePointwiseRawDensity
                (K := K) (F := F) (m := m) B P sample - μ) ^ (2 : ℕ)) := by
          rfl
    _ ≤ Probability.avg lineSq := hraw_jensen
    _ ≤ 1 / (Fintype.card K : ℝ) := hline

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- The fixed-core pointwise candidate density is nonnegative. -/
theorem plowDimFixedCorePointwiseDensity_nonneg
    (B : ManifoldAmbient F m → F)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (sample : PlowDimPlanePointSample K F m) :
    0 ≤ plowDimFixedCorePointwiseDensity
      (K := K) (F := F) (m := m) B c P sample := by
  classical
  by_cases hdep :
    plowDimFixedCoreRecoveredDependent (K := K) (F := F) (m := m) c sample
  · rw [plowDimFixedCorePointwiseDensity]
    simp [hdep]
  · rw [plowDimFixedCorePointwiseDensity]
    simp [hdep]
    exact eventProb_nonneg _

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- The fixed-core pointwise candidate density is at most one. -/
theorem plowDimFixedCorePointwiseDensity_le_one
    (B : ManifoldAmbient F m → F)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (sample : PlowDimPlanePointSample K F m) :
    plowDimFixedCorePointwiseDensity
      (K := K) (F := F) (m := m) B c P sample ≤ 1 := by
  classical
  by_cases hdep :
    plowDimFixedCoreRecoveredDependent (K := K) (F := F) (m := m) c sample
  · rw [plowDimFixedCorePointwiseDensity]
    simp [hdep]
  · rw [plowDimFixedCorePointwiseDensity]
    simp [hdep]
    exact eventProb_le_one _

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
If a global polynomial explains the represented plane answer, then the
pointwise acceptance mass on that view is bounded by the candidate's local
point-density on the same represented plane.
-/
theorem plowDimFixedCorePointwiseAcceptMass_le_density_of_explains
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (sample : PlowDimPlanePointSample K F m)
    (hExplains :
      plowDimPlanePointFixedCoreExplains
        (K := K) (F := F) (m := m) (d0 := d0) B A c P sample) :
    eventProb (fun u : Fin 2 → F =>
        plowDimFixedCorePointwiseAccept
          (K := K) (F := F) (m := m) (d0 := d0) B A c sample u) ≤
      plowDimFixedCorePointwiseDensity
        (K := K) (F := F) (m := m) B c P sample := by
  classical
  by_cases hdep :
    plowDimFixedCoreRecoveredDependent (K := K) (F := F) (m := m) c sample
  · rw [plowDimFixedCorePointwiseDensity]
    simp [hdep]
    exact eventProb_le_one _
  · rw [plowDimFixedCorePointwiseDensity]
    simp [hdep]
    apply eventProb_mono
    intro u hu
    rcases hu with hdep' | hvalue
    · exact False.elim (hdep hdep')
    · rw [plowDimPlanePointFixedCoreExplains] at hExplains
      calc
        B (plowDimPlanePointQuery (K := K) (F := F) (m := m) sample u)
            = MvPolynomial.eval u
                (deterministicPlanePointOracleOfSpacePointAtCorePatched
                  (K := K) (F := F) (m := m) (d0 := d0) B A c sample) := by
                exact hvalue.symm
        _ = MvPolynomial.eval u
                (plowDimPlanePointGlobalRestriction
                  (K := K) (F := F) (m := m) P sample) := by
                rw [hExplains]
        _ = MvPolynomial.eval
                (plowDimPlanePointQuery (K := K) (F := F) (m := m) sample u) P :=
                eval_plowDimPlanePointGlobalRestriction_at
                  (K := K) (F := F) (m := m) P sample u

omit [DecidableEq F] [Fintype Fˣ] in
/--
Chebyshev bound for the fixed-core pointwise density: if its variance around
`lowDegreeAgreementProb B P` is at most `eta`, then the probability that it exceeds the global
agreement by at least `eps > 0` is at most `eta / eps²`.
-/
theorem plowDimFixedCorePointwiseDensity_deviation_le_of_variance
    (B : ManifoldAmbient F m → F)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    {eps eta : ℝ} (heps_pos : 0 < eps)
    (hvar :
      Probability.avg (fun sample : PlowDimPlanePointSample K F m =>
        (plowDimFixedCorePointwiseDensity
            (K := K) (F := F) (m := m) B c P sample -
          lowDegreeAgreementProb B P) ^ (2 : ℕ)) ≤ eta) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
      lowDegreeAgreementProb B P + eps ≤
        plowDimFixedCorePointwiseDensity
          (K := K) (F := F) (m := m) B c P sample) ≤
      eta / eps ^ (2 : ℕ) := by
  classical
  calc
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
      lowDegreeAgreementProb B P + eps ≤
        plowDimFixedCorePointwiseDensity
          (K := K) (F := F) (m := m) B c P sample)
        ≤ eventProb (fun sample : PlowDimPlanePointSample K F m =>
            eps ≤ |(
              plowDimFixedCorePointwiseDensity
                (K := K) (F := F) (m := m) B c P sample -
              lowDegreeAgreementProb B P)|) := by
            apply eventProb_mono
            intro sample hsample
            have hdiff :
                eps ≤
                  plowDimFixedCorePointwiseDensity
                    (K := K) (F := F) (m := m) B c P sample -
                    lowDegreeAgreementProb B P := by
              linarith
            exact hdiff.trans (le_abs_self _)
    _ ≤ eta / eps ^ (2 : ℕ) :=
        sampledDensity_deviation_le_of_variance_bound
          (density := fun sample : PlowDimPlanePointSample K F m =>
            plowDimFixedCorePointwiseDensity
              (K := K) (F := F) (m := m) B c P sample)
          (globalDensity := lowDegreeAgreementProb B P)
          heps_pos hvar

omit [DecidableEq F] [Fintype Fˣ] in
/--
The variance of the fixed-core pointwise density around the global agreement is at most `1`,
since both quantities lie in `[0,1]`.  This is much weaker than the sampler variance bound the
paper uses.
-/
theorem plowDimFixedCorePointwiseDensity_variance_le_one
    (B : ManifoldAmbient F m → F)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F) :
    Probability.avg (fun sample : PlowDimPlanePointSample K F m =>
      (plowDimFixedCorePointwiseDensity
          (K := K) (F := F) (m := m) B c P sample -
        lowDegreeAgreementProb B P) ^ (2 : ℕ)) ≤ 1 := by
  classical
  apply uniformAvg_le_one_of_pointwise_le
  intro sample
  have hglobal_nonneg : 0 ≤ lowDegreeAgreementProb B P :=
    eventProb_nonneg _
  have hglobal_le_one : lowDegreeAgreementProb B P ≤ 1 :=
    eventProb_le_one _
  exact
    sq_sub_le_one_of_unit_interval
      (plowDimFixedCorePointwiseDensity_nonneg
        (K := K) (F := F) (m := m) B c P sample)
      (plowDimFixedCorePointwiseDensity_le_one
        (K := K) (F := F) (m := m) B c P sample)
      hglobal_nonneg hglobal_le_one

omit [DecidableEq F] [Fintype Fˣ] in
/--
The variance of the patched fixed-core pointwise density is at most `1/|K|` plus the probability
that the recovered chart is dependent.  On independent charts the density is the unpatched one,
whose variance is bounded by `plowDimFixedCorePointwiseRawDensity_variance_le_inv_cardK`; on
dependent charts the density is `1` and each centered square is at most `1`.
-/
theorem plowDimFixedCorePointwiseDensity_variance_le_inv_cardK_add_dependent
    (B : ManifoldAmbient F m → F)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F) :
    Probability.avg (fun sample : PlowDimPlanePointSample K F m =>
      (plowDimFixedCorePointwiseDensity
          (K := K) (F := F) (m := m) B c P sample -
        lowDegreeAgreementProb B P) ^ (2 : ℕ)) ≤
      1 / (Fintype.card K : ℝ) +
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          plowDimFixedCoreRecoveredDependent (K := K) (F := F) (m := m) c sample) := by
  classical
  let RawSq : PlowDimPlanePointSample K F m → ℝ := fun sample =>
    (plowDimFixedCorePointwiseRawDensity
        (K := K) (F := F) (m := m) B P sample -
      lowDegreeAgreementProb B P) ^ (2 : ℕ)
  let Dep : PlowDimPlanePointSample K F m → Prop := fun sample =>
    plowDimFixedCoreRecoveredDependent (K := K) (F := F) (m := m) c sample
  have hglobal_nonneg : 0 ≤ lowDegreeAgreementProb B P :=
    eventProb_nonneg _
  have hglobal_le_one : lowDegreeAgreementProb B P ≤ 1 :=
    eventProb_le_one _
  have hpoint :
      ∀ sample : PlowDimPlanePointSample K F m,
        (plowDimFixedCorePointwiseDensity
            (K := K) (F := F) (m := m) B c P sample -
          lowDegreeAgreementProb B P) ^ (2 : ℕ) ≤
          RawSq sample + if Dep sample then (1 : ℝ) else 0 := by
    intro sample
    by_cases hdep : Dep sample
    · have hleft_le_one :
          (plowDimFixedCorePointwiseDensity
              (K := K) (F := F) (m := m) B c P sample -
            lowDegreeAgreementProb B P) ^ (2 : ℕ) ≤ 1 :=
        sq_sub_le_one_of_unit_interval
          (plowDimFixedCorePointwiseDensity_nonneg
            (K := K) (F := F) (m := m) B c P sample)
          (plowDimFixedCorePointwiseDensity_le_one
            (K := K) (F := F) (m := m) B c P sample)
          hglobal_nonneg hglobal_le_one
      have hraw_nonneg : 0 ≤ RawSq sample := sq_nonneg _
      simp [Dep, hdep]
      linarith
    · simp [plowDimFixedCorePointwiseDensity, plowDimFixedCorePointwiseRawDensity,
        Dep, hdep, RawSq]
  calc
    Probability.avg (fun sample : PlowDimPlanePointSample K F m =>
      (plowDimFixedCorePointwiseDensity
          (K := K) (F := F) (m := m) B c P sample -
        lowDegreeAgreementProb B P) ^ (2 : ℕ))
        ≤ Probability.avg (fun sample : PlowDimPlanePointSample K F m =>
            RawSq sample + if Dep sample then (1 : ℝ) else 0) :=
          Probability.avg_le_avg' hpoint
    _ = Probability.avg RawSq + eventProb Dep := by
          rw [avg_add]
          rfl
    _ ≤ 1 / (Fintype.card K : ℝ) + eventProb Dep := by
          have hraw :=
            plowDimFixedCorePointwiseRawDensity_variance_le_inv_cardK
              (K := K) (F := F) (m := m) B P
          simpa [RawSq, add_comm, add_left_comm, add_assoc] using
            add_le_add_right hraw (eventProb Dep)

/--
Pointwise full-coverage hypothesis for the fixed-core Lemma 6.3 sampler, with slack `delta`.

For every `γ` with `0 < γ ≤ consistency` and `γ` above the Claim 2 loss, and every list `Good`
of at most `2/θ` polynomials of total degree at most `m * d0` whose explained acceptance mass is
at least `γ` minus the Claim 1-to-Claim 2 residual loss, the probability over a plane sample and a
point of it that the point is rejected or the sample is explained by a member of `Good` is at
least `1 - (consistency - γ + delta)`.  Here `consistency` is the acceptance probability of the
patched fixed-core plane tester `plowDimLemma9FixedCorePatchedSurface`.
-/
def plowDimFixedCorePointwiseFullCoverage
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (delta : ℝ) : Prop :=
  ∀ (Good : Finset (MvPolynomial (Fin m) F)) {γ : ℝ},
    0 < γ →
      γ ≤ (plowDimLemma9FixedCorePatchedSurface
        (K := K) (F := F) (m := m) (d0 := d0) B A c).consistency →
        0 < γ - mrLemma9Claim2Loss K F m d0 →
          (Good.card : ℝ) ≤ 2 / mrLemma9DimensionTheta K F m d0 →
            (∀ P : MvPolynomial (Fin m) F, P ∈ Good → P.totalDegree ≤ m * d0) →
              γ - mrLemma9Claim1ToClaim2ResidualLoss K F m d0 ≤
                ∑ P ∈ Good,
                  (plowDimLemma9FixedCorePatchedSurface
                    (K := K) (F := F) (m := m) (d0 := d0) B A c).acceptExplainedMass P →
                1 -
                    ((plowDimLemma9FixedCorePatchedSurface
                        (K := K) (F := F) (m := m) (d0 := d0) B A c).consistency -
                      γ + delta) ≤
                  Probability.avg (fun sample : PlowDimPlanePointSample K F m =>
                    eventProb (fun u : Fin 2 → F =>
                      ¬ plowDimFixedCorePointwiseAccept
                          (K := K) (F := F) (m := m) (d0 := d0)
                          B A c sample u ∨
                        ListSoundness.goodIndexedEvent Good
                          (plowDimPlanePointFixedCoreExplains
                            (K := K) (F := F) (m := m) (d0 := d0) B A c)
                          sample))

/--
The numerical inputs of the pointwise fixed-core Lemma 6.3 selection: a slack `delta` with full
pointwise coverage at that slack, a deviation `eps > 0` with `delta + 2 eps` at most the Claim 2
loss, and a variance bound `eta * eps²` for the pointwise density of every candidate, with
`(2/θ) * eta < eps`.  The average-acceptance identity needed to turn these into selection data is
proved in `PCP.MRLowDegree.DimensionInduction.Pointwise.FixedCoreAveraging`.
-/
structure PlowDimFixedCorePointwiseSelectionContracts
    (K F : Type*) [Field K] [Field F] [Algebra K F]
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    (m d0 : ℕ)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F) where
  delta : ℝ
  eps : ℝ
  eta : ℝ
  eps_pos : 0 < eps
  eta_nonneg : 0 ≤ eta
  delta_twoeps_le_loss :
    delta + 2 * eps ≤ mrLemma9Claim2Loss K F m d0
  pointwise_full :
    plowDimFixedCorePointwiseFullCoverage
      (K := K) (F := F) (m := m) (d0 := d0) B A c delta
  variance :
    ∀ P : MvPolynomial (Fin m) F,
      Probability.avg (fun sample : PlowDimPlanePointSample K F m =>
        (plowDimFixedCorePointwiseDensity
            (K := K) (F := F) (m := m) B c P sample -
          lowDegreeAgreementProb B P) ^ (2 : ℕ)) ≤ eta * eps ^ (2 : ℕ)
  deviation_budget :
    (2 / mrLemma9DimensionTheta K F m d0) * eta < eps

namespace PlowDimFixedCorePointwiseSelectionContracts

omit [DecidableEq F] [Fintype Fˣ] in
/--
Build the selection inputs from pointwise coverage, using only the variance bound `1` of
`plowDimFixedCorePointwiseDensity_variance_le_one`; this requires `1 ≤ eta * eps²`.
-/
def ofPointwiseFullAndUnitVariance
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    {delta eps eta : ℝ}
    (heps_pos : 0 < eps)
    (heta_nonneg : 0 ≤ eta)
    (hdelta_twoeps :
      delta + 2 * eps ≤ mrLemma9Claim2Loss K F m d0)
    (hpointwise_full :
      plowDimFixedCorePointwiseFullCoverage
        (K := K) (F := F) (m := m) (d0 := d0) B A c delta)
    (hvariance_budget : 1 ≤ eta * eps ^ (2 : ℕ))
    (hdeviation_budget :
      (2 / mrLemma9DimensionTheta K F m d0) * eta < eps) :
    PlowDimFixedCorePointwiseSelectionContracts K F m d0 B A c where
  delta := delta
  eps := eps
  eta := eta
  eps_pos := heps_pos
  eta_nonneg := heta_nonneg
  delta_twoeps_le_loss := hdelta_twoeps
  pointwise_full := hpointwise_full
  variance := by
    intro P
    exact
      (plowDimFixedCorePointwiseDensity_variance_le_one
        (K := K) (F := F) (m := m) B c P).trans hvariance_budget
  deviation_budget := hdeviation_budget

omit [DecidableEq F] [Fintype Fˣ] in
/--
Build the selection inputs from pointwise coverage and the variance bound
`plowDimFixedCorePointwiseDensity_variance_le_inv_cardK_add_dependent`; this requires
`1/|K| + Pr[dependent chart] ≤ eta * eps²`.
-/
def ofPointwiseFullAndSubfieldLineVariance
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    {delta eps eta : ℝ}
    (heps_pos : 0 < eps)
    (heta_nonneg : 0 ≤ eta)
    (hdelta_twoeps :
      delta + 2 * eps ≤ mrLemma9Claim2Loss K F m d0)
    (hpointwise_full :
      plowDimFixedCorePointwiseFullCoverage
        (K := K) (F := F) (m := m) (d0 := d0) B A c delta)
    (hvariance_budget :
      1 / (Fintype.card K : ℝ) +
          eventProb (fun sample : PlowDimPlanePointSample K F m =>
            plowDimFixedCoreRecoveredDependent (K := K) (F := F) (m := m) c sample) ≤
        eta * eps ^ (2 : ℕ))
    (hdeviation_budget :
      (2 / mrLemma9DimensionTheta K F m d0) * eta < eps) :
    PlowDimFixedCorePointwiseSelectionContracts K F m d0 B A c where
  delta := delta
  eps := eps
  eta := eta
  eps_pos := heps_pos
  eta_nonneg := heta_nonneg
  delta_twoeps_le_loss := hdelta_twoeps
  pointwise_full := hpointwise_full
  variance := by
    intro P
    exact
      (plowDimFixedCorePointwiseDensity_variance_le_inv_cardK_add_dependent
        (K := K) (F := F) (m := m) B c P).trans hvariance_budget
  deviation_budget := hdeviation_budget

end PlowDimFixedCorePointwiseSelectionContracts

end

end
end PCP.MRLowDegree
