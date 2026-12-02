import PCP.MRLowDegree.Section6.Lemma65.Summation
import Codes.ListDecoding.LocalDecoding
import PCP.MRLowDegree.DimensionInduction.DenseBasis
import PCP.MRLowDegree.Section7.Selection.Averaging
import PCP.MRLowDegree.Section4.DirectionProbability
import PCP.Polynomial.SchwartzZippel

/-!
# Line restrictions and dense directions for Lemma 6.5 of Moshkovitz–Raz

This file proves the geometric ingredients of the degree collapse of Lemma 6.5 of
Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*, for an arbitrary
plane-point oracle. A plane-point sample is a base point `z ∈ F^m` and two directions
`y₁, y₂ ∈ K^m`.

* Restrictions of a polynomial to affine lines `base + t • dir` (`ambientLineRestrictionPolynomial`)
  and to the coordinate axes of a sampled plane.
* If the oracle's answer on a sample equals the plane restriction of `P` (the plane is
  *explained* by `P`), the line through the base point in direction `y₁` has degree at most the
  oracle degree (`ambientLineRestriction_firstSubfieldDirection_totalDegree_le_of_explains`).
* Hence the explained-plane mass is at most the average over directions `u ∈ K^m` of the
  low-degree line mass in direction `u`, and above the Lemma 9.1 threshold the set of good
  directions has density greater than `1/|K|`
  (`denseLowDegreeDirectionSet_prob_gt_inv_card_of_planeExplainedMass`).
* Schwartz–Zippel bound on coordinate degrees: if many coordinate lines in direction `e_i` have
  low-degree restrictions, then `degreeOf i P` is low
  (`coordinate_degree_le_of_many_standardLine_lowDegree`).

These are assembled into Lemma 6.5 in `PCP.MRLowDegree.Section6.Lemma65.Basis`.
-/

namespace PCP.MRLowDegree
section
open Probability
open DHK


noncomputable section

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller Probability Codes

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {m d0 : ℕ}

/-! ## Ambient line restrictions -/

/-- The affine-line coordinate polynomial `t ↦ base_i + t * dir_i`. -/
def ambientLineCoordinatePolynomial
    (base dir : Fin m → F) (i : Fin m) : MvPolynomial (Fin 1) F :=
  MvPolynomial.C (base i) + MvPolynomial.C (dir i) * MvPolynomial.X 0

/-- Restrict an ambient polynomial to the affine line `base + t • dir`. -/
def ambientLineRestrictionPolynomial
    (base dir : Fin m → F) (P : MvPolynomial (Fin m) F) :
    MvPolynomial (Fin 1) F :=
  MvPolynomial.aeval (ambientLineCoordinatePolynomial (F := F) base dir) P

/-- Each coordinate of an affine-line parameterization has degree at most one. -/
theorem ambientLineCoordinatePolynomial_totalDegree_le_one
    (base dir : Fin m → F) (i : Fin m) :
    (ambientLineCoordinatePolynomial (F := F) base dir i).totalDegree ≤ 1 := by
  let p0 : MvPolynomial (Fin 1) F := MvPolynomial.C (base i)
  let p1 : MvPolynomial (Fin 1) F := MvPolynomial.C (dir i) * MvPolynomial.X 0
  have h0 : p0.totalDegree ≤ 1 := by simp [p0]
  have h1 : p1.totalDegree ≤ 1 := by
    calc
      p1.totalDegree ≤
          (MvPolynomial.C (dir i) : MvPolynomial (Fin 1) F).totalDegree +
            (MvPolynomial.X 0 : MvPolynomial (Fin 1) F).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 := by simp
  change (p0 + p1).totalDegree ≤ 1
  exact (MvPolynomial.totalDegree_add p0 p1).trans (max_le h0 h1)

/-- Restricting to an affine line cannot increase total degree. -/
theorem ambientLineRestrictionPolynomial_totalDegree_le
    (base dir : Fin m → F) (P : MvPolynomial (Fin m) F) :
    (ambientLineRestrictionPolynomial (F := F) base dir P).totalDegree ≤ P.totalDegree := by
  exact totalDegree_aeval_le_of_totalDegree_le_one
    (ambientLineCoordinatePolynomial (F := F) base dir)
    (ambientLineCoordinatePolynomial_totalDegree_le_one (F := F) base dir)
    P

/-- Evaluation of the ambient line restriction. -/
theorem eval_ambientLineRestrictionPolynomial
    (base dir : Fin m → F) (P : MvPolynomial (Fin m) F) (t : Fin 1 → F) :
    MvPolynomial.eval t (ambientLineRestrictionPolynomial (F := F) base dir P) =
      MvPolynomial.eval (fun i : Fin m => base i + t 0 * dir i) P := by
  change MvPolynomial.aeval t
      (MvPolynomial.aeval (ambientLineCoordinatePolynomial (F := F) base dir) P) =
    MvPolynomial.aeval (fun i : Fin m => base i + t 0 * dir i) P
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun point : Fin m → F => MvPolynomial.aeval point P)
  funext i
  simp [ambientLineCoordinatePolynomial, mul_comm]

/-! ## Axis lines inside sampled plane restrictions -/

/-- The coordinate substitution selecting an axis line in a bivariate plane. -/
def planeAxisLineCoordinatePolynomial
    (axis j : Fin 2) : MvPolynomial (Fin 1) F :=
  if j = axis then MvPolynomial.X 0 else MvPolynomial.C 0

/-- Restrict the represented bivariate plane restriction to one coordinate axis. -/
def plowDimPlanePointAxisLineRestriction
    (axis : Fin 2) (P : MvPolynomial (Fin m) F)
    (sample : PlowDimPlanePointSample K F m) : MvPolynomial (Fin 1) F :=
  MvPolynomial.aeval (planeAxisLineCoordinatePolynomial (F := F) axis)
    (plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P sample)

/-- The axis-line coordinate maps have degree at most one. -/
theorem planeAxisLineCoordinatePolynomial_totalDegree_le_one
    (axis j : Fin 2) :
    (planeAxisLineCoordinatePolynomial (F := F) axis j).totalDegree ≤ 1 := by
  by_cases h : j = axis
  · simp [planeAxisLineCoordinatePolynomial, h]
  · simp [planeAxisLineCoordinatePolynomial, h]

/-- Passing from a plane restriction to an axis line cannot increase degree. -/
theorem plowDimPlanePointAxisLineRestriction_totalDegree_le_plane
    (axis : Fin 2) (P : MvPolynomial (Fin m) F)
    (sample : PlowDimPlanePointSample K F m) :
    (plowDimPlanePointAxisLineRestriction (K := K) (F := F) axis P sample).totalDegree ≤
      (plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P sample).totalDegree := by
  exact totalDegree_aeval_le_of_totalDegree_le_one
    (planeAxisLineCoordinatePolynomial (F := F) axis)
    (planeAxisLineCoordinatePolynomial_totalDegree_le_one (F := F) axis)
    (plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P sample)

/--
Restricting the represented global plane to its first coordinate axis is the
ambient line restriction in the sampled first subfield direction.
-/
theorem plowDimPlanePointAxisLineRestriction_zero_eq_ambientLineRestriction
    (P : MvPolynomial (Fin m) F)
    (sample : PlowDimPlanePointSample K F m) :
    plowDimPlanePointAxisLineRestriction (K := K) (F := F) (m := m) 0 P sample =
      ambientLineRestrictionPolynomial (F := F) sample.1
        (embeddedSubfieldVector (K := K) (F := F) sample.2.1) P := by
  unfold plowDimPlanePointAxisLineRestriction plowDimPlanePointGlobalRestriction
  unfold spacePointCoordinatePlanePullback manifoldRestrictionPolynomial
  unfold ambientLineRestrictionPolynomial
  rw [MvPolynomial.comp_aeval_apply]
  rw [MvPolynomial.comp_aeval_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  simp [ambientLineCoordinatePolynomial, spacePointCoordinatePlaneSubstitution,
    manifoldCoordinatePolynomial, planeAxisLineCoordinatePolynomial,
    spacePointBaseCoord, spacePointPlaneDirOne, spacePointPlaneDirTwo,
    embeddedSubfieldVector, embeddedDirection]

/--
If the oracle's bivariate answer at `sample` equals the plane restriction of `P` there, then
every axis line inside that sampled plane has degree at most the oracle degree `d0`.
-/
theorem plowDimPlanePointAxisLineRestriction_totalDegree_le_of_explains
    (A : PlowDimPlanePointOracle K F m d0)
    (axis : Fin 2) (P : MvPolynomial (Fin m) F)
    (sample : PlowDimPlanePointSample K F m)
    (hexpl :
      A sample =
        plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P sample) :
    (plowDimPlanePointAxisLineRestriction (K := K) (F := F) axis P sample).totalDegree ≤
      d0 := by
  have hplane :
      (plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P sample).totalDegree ≤
        d0 := by
    rw [← hexpl]
    exact A.degree_le sample
  exact
    (plowDimPlanePointAxisLineRestriction_totalDegree_le_plane
      (K := K) (F := F) (m := m) axis P sample).trans hplane

/--
If the oracle's answer at `sample` equals the plane restriction of `P` there, then the restriction
of `P` to the line through the sampled base point in the first sampled direction has degree at
most `d0`.
-/
theorem ambientLineRestriction_firstSubfieldDirection_totalDegree_le_of_explains
    (A : PlowDimPlanePointOracle K F m d0)
    (P : MvPolynomial (Fin m) F)
    (sample : PlowDimPlanePointSample K F m)
    (hexpl :
      A sample =
        plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P sample) :
    (ambientLineRestrictionPolynomial (F := F) sample.1
      (embeddedSubfieldVector (K := K) (F := F) sample.2.1) P).totalDegree ≤ d0 := by
  rw [← plowDimPlanePointAxisLineRestriction_zero_eq_ambientLineRestriction
    (K := K) (F := F) (m := m) P sample]
  exact
    plowDimPlanePointAxisLineRestriction_totalDegree_le_of_explains
      (K := K) (F := F) (m := m) (d0 := d0) A 0 P sample hexpl

/-! ## Dense direction sets contain a basis -/

/--
For a subfield direction `u`, the mass of base points whose line restriction
in direction `u` has degree at most `d`.
-/
def subfieldDirectionLowDegreeLineMass
    [Fintype F] (P : MvPolynomial (Fin m) F) (u : Fin m → K) (d : ℕ) : ℝ :=
  eventProb fun z : Fin m → F =>
    (ambientLineRestrictionPolynomial
      (F := F) z (embeddedSubfieldVector (K := K) (F := F) u) P).totalDegree ≤ d

/-- Low-degree line mass in a fixed subfield direction is a probability. -/
theorem subfieldDirectionLowDegreeLineMass_le_one
    [Fintype F] (P : MvPolynomial (Fin m) F) (u : Fin m → K) (d : ℕ) :
    subfieldDirectionLowDegreeLineMass (K := K) (F := F) P u d ≤ 1 := by
  exact eventProb_le_one fun z : Fin m → F =>
    (ambientLineRestrictionPolynomial
      (F := F) z (embeddedSubfieldVector (K := K) (F := F) u) P).totalDegree ≤ d

/-- The set of subfield directions with more than `δ` low-degree line mass. -/
def denseLowDegreeDirectionSet
    [Fintype F] (P : MvPolynomial (Fin m) F) (d : ℕ) (δ : ℝ) : Set (Fin m → K) :=
  {u | δ < subfieldDirectionLowDegreeLineMass (K := K) (F := F) P u d}

omit [Algebra K F] in
/--
Under a uniform plane-point sample, the pair (first direction, base point) is uniform on
`K^m × F^m`.
-/
theorem eventProb_plowDimPlanePointSample_firstDirectionBase_eq
    [Fintype F] [Fintype K]
    (E : ((Fin m → K) × (Fin m → F)) → Prop) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
      E (sample.2.1, sample.1)) =
        eventProb E := by
  classical
  let e : PlowDimPlanePointSample K F m ≃
      (((Fin m → K) × (Fin m → F)) × (Fin m → K)) :=
    {
    toFun sample := ((sample.2.1, sample.1), sample.2.2)
    invFun sample := (sample.1.2, sample.1.1, sample.2)
    left_inv := by
      intro sample
      rfl
    right_inv := by
      intro sample
      rfl
    }
  have : Nonempty (Fin m → K) := ⟨0⟩
  change
    Probability.avg (fun sample : PlowDimPlanePointSample K F m =>
        Agreement.propIndicator (E (sample.2.1, sample.1))) =
      Probability.avg (fun sample : (Fin m → K) × (Fin m → F) =>
        Agreement.propIndicator (E sample))
  calc
    Probability.avg (fun sample : PlowDimPlanePointSample K F m =>
        Agreement.propIndicator (E (sample.2.1, sample.1)))
        =
      Probability.avg (fun sample : (((Fin m → K) × (Fin m → F)) × (Fin m → K)) =>
        Agreement.propIndicator (E sample.1)) := by
          exact spacePointUniformAvg_equiv e
            (fun sample : (((Fin m → K) × (Fin m → F)) × (Fin m → K)) =>
              Agreement.propIndicator (E sample.1))
    _ =
      Probability.avg (fun sample : (Fin m → K) × (Fin m → F) =>
        Agreement.propIndicator (E sample)) := by
          exact spacePointUniformAvg_prod_fst_eq
            (fun sample : (Fin m → K) × (Fin m → F) =>
              Agreement.propIndicator (E sample))

/--
The probability that the first sampled direction/base pair gives a low-degree
ambient line is the average of the fixed-direction low-degree line masses.
-/
theorem eventProb_plowDimPlanePointSample_firstDirection_lowDegree_eq_avg
    [Fintype F] [Fintype K]
    (P : MvPolynomial (Fin m) F) (d : ℕ) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
      (ambientLineRestrictionPolynomial (F := F) sample.1
        (embeddedSubfieldVector (K := K) (F := F) sample.2.1) P).totalDegree ≤ d) =
        Probability.avg (fun u : Fin m → K =>
          subfieldDirectionLowDegreeLineMass (K := K) (F := F) P u d) := by
  let E : ((Fin m → K) × (Fin m → F)) → Prop := fun sample =>
    (ambientLineRestrictionPolynomial (F := F) sample.2
      (embeddedSubfieldVector (K := K) (F := F) sample.1) P).totalDegree ≤ d
  rw [eventProb_plowDimPlanePointSample_firstDirectionBase_eq
    (K := K) (F := F) (m := m) E]
  rw [eventProb_prod_eq_avg_right]
  rfl

/--
The probability that the plane-point oracle `A` agrees with the plane restriction of `P` is at
most the average over directions `u ∈ K^m` of the probability that the line in direction `u`
through a uniform base point has a restriction of degree at most `d0`.

An explained plane forces a low-degree line through its base point in the first sampled
direction. The left side is the `planeExplainedMass` of `plowDimPlanePointOracleSurface`.
-/
theorem planeExplainedEventProb_le_avg_subfieldDirectionLowDegreeLineMass
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    (A : PlowDimPlanePointOracle K F m d0)
    (P : MvPolynomial (Fin m) F) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        A sample = plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P sample) ≤
      Probability.avg (fun u : Fin m → K =>
        subfieldDirectionLowDegreeLineMass (K := K) (F := F) P u d0) := by
  have hmono :
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
          A sample =
            plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P sample) ≤
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          (ambientLineRestrictionPolynomial (F := F) sample.1
            (embeddedSubfieldVector (K := K) (F := F) sample.2.1) P).totalDegree ≤ d0) :=
    eventProb_mono fun sample hsample =>
      ambientLineRestriction_firstSubfieldDirection_totalDegree_le_of_explains
        (K := K) (F := F) (m := m) (d0 := d0) A P sample hsample
  exact hmono.trans_eq
    (eventProb_plowDimPlanePointSample_firstDirection_lowDegree_eq_avg
      (K := K) (F := F) (m := m) P d0)

/--
If `A` agrees with the plane restrictions of `P` with probability above the Lemma 9.1 threshold
`mrLemma9RestrictionThreshold K F m d0 = 2(m-1)d0/|F| + 1/|K|`, then the directions `u ∈ K^m`
whose low-degree line mass exceeds `2(m-1)d0/|F|` have density greater than `1/|K|`.
-/
theorem denseLowDegreeDirectionSet_prob_gt_inv_card_of_planeExplainedMass
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    (A : PlowDimPlanePointOracle K F m d0)
    (P : MvPolynomial (Fin m) F)
    (hmass :
      mrLemma9RestrictionThreshold K F m d0 <
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          A sample =
            plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P sample)) :
    1 / (Fintype.card K : ℝ) <
      eventProb (fun u : Fin m → K =>
        u ∈ denseLowDegreeDirectionSet (K := K) (F := F) P d0
          (((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) := by
  classical
  let δ : ℝ := ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)
  have hmass_avg :
      δ + 1 / (Fintype.card K : ℝ) <
        Probability.avg (fun u : Fin m → K =>
          subfieldDirectionLowDegreeLineMass (K := K) (F := F) P u d0) := by
    have hle :=
      planeExplainedEventProb_le_avg_subfieldDirectionLowDegreeLineMass
        (K := K) (F := F) (m := m) (d0 := d0) A P
    have hthreshold :
        mrLemma9RestrictionThreshold K F m d0 =
          δ + 1 / (Fintype.card K : ℝ) := by
      simp [mrLemma9RestrictionThreshold, δ]
      ring
    rw [hthreshold] at hmass
    exact lt_of_lt_of_le hmass hle
  have hδ_nonneg : 0 ≤ δ := by
    dsimp [δ]
    positivity
  have hmass_le_one :
      ∀ u : Fin m → K,
        subfieldDirectionLowDegreeLineMass (K := K) (F := F) P u d0 ≤ 1 := by
    intro u
    exact subfieldDirectionLowDegreeLineMass_le_one (K := K) (F := F) P u d0
  have : Nonempty (Fin m → K) := ⟨0⟩
  simpa [denseLowDegreeDirectionSet, δ] using
    eventProb_gt_threshold_gt_of_avg_gt
      (Ω := Fin m → K)
      (f := fun u : Fin m → K =>
        subfieldDirectionLowDegreeLineMass (K := K) (F := F) P u d0)
      hδ_nonneg hmass_le_one hmass_avg

/-! ## Coordinate-degree spotting from many low-degree coordinate lines -/

/--
Data for the Schwartz–Zippel bound on the degree of `P` in coordinate `i`: a polynomial
`topCoeff` of total degree at most `deg P` in the base point such that, when `degreeOf i P > d`,
it is nonzero and vanishes at every base point `z` whose coordinate line `z + t e_i` gives a
restriction of degree at most `d`. It is the top coefficient of the coordinate-line restriction;
`coordinateLineTopCoeffWitness` constructs it from `P`.
-/
structure CoordinateLineTopCoeffWitness
    (P : MvPolynomial (Fin m) F) (i : Fin m) (d : ℕ) where
  topCoeff : MvPolynomial (Fin m) F
  nonzero_of_degree_gt : d < P.degreeOf i → topCoeff ≠ 0
  totalDegree_le : topCoeff.totalDegree ≤ P.totalDegree
  lowDegree_imp_zero :
    d < P.degreeOf i → ∀ z : Fin m → F,
      (ambientLineRestrictionPolynomial
        (F := F) z (Pi.single i (1 : F)) P).totalDegree ≤ d →
        MvPolynomial.eval z topCoeff = 0

/--
Given a `CoordinateLineTopCoeffWitness`, if the restriction of `P` to the coordinate line
`z + t e_i` has degree at most `d` with probability greater than `deg P / |F|` over `z`, then
`degreeOf i P ≤ d` (Schwartz–Zippel applied to the top coefficient).
-/
theorem coordinate_degree_le_of_many_standardLine_lowDegree
    [Fintype F] [DecidableEq F]
    (P : MvPolynomial (Fin m) F) (i : Fin m) (d : ℕ)
    (hwitness : CoordinateLineTopCoeffWitness (F := F) P i d)
    (hmany :
      (P.totalDegree : ℝ) / (Fintype.card F : ℝ) <
        eventProb (fun z : Fin m → F =>
          (ambientLineRestrictionPolynomial
            (F := F) z (Pi.single i (1 : F)) P).totalDegree ≤ d)) :
    P.degreeOf i ≤ d := by
  classical
  by_contra hnot
  have hgt : d < P.degreeOf i := Nat.lt_of_not_ge hnot
  have hlow_le_zero :
      eventProb (fun z : Fin m → F =>
        (ambientLineRestrictionPolynomial
          (F := F) z (Pi.single i (1 : F)) P).totalDegree ≤ d) ≤
        eventProb (fun z : Fin m → F => MvPolynomial.eval z hwitness.topCoeff = 0) :=
    eventProb_mono fun z hz => hwitness.lowDegree_imp_zero hgt z hz
  have hzero_le :
      eventProb (fun z : Fin m → F => MvPolynomial.eval z hwitness.topCoeff = 0) ≤
        (P.totalDegree : ℝ) / (Fintype.card F : ℝ) :=
    PCP.mvPolynomial_zero_eventProb_le_degree_div_card
      (K := F) (n := m) (d := P.totalDegree) hwitness.topCoeff
      (hwitness.nonzero_of_degree_gt hgt) hwitness.totalDegree_le
  exact not_lt_of_ge (hlow_le_zero.trans hzero_le) hmany

/--
The same bound with `deg P` replaced by an upper bound `D`; in Lemma 6.5, `D = 2(m-1)d`.
-/
theorem coordinate_degree_le_of_many_standardLine_lowDegree_of_totalDegree_bound
    [Fintype F] [DecidableEq F]
    (P : MvPolynomial (Fin m) F) (i : Fin m) (d D : ℕ)
    (hwitness : CoordinateLineTopCoeffWitness (F := F) P i d)
    (hdegree : P.totalDegree ≤ D)
    (hmany :
      (D : ℝ) / (Fintype.card F : ℝ) <
        eventProb (fun z : Fin m → F =>
          (ambientLineRestrictionPolynomial
            (F := F) z (Pi.single i (1 : F)) P).totalDegree ≤ d)) :
    P.degreeOf i ≤ d := by
  classical
  have hcard_nonneg : 0 ≤ (Fintype.card F : ℝ) := by positivity
  have hbound :
      (P.totalDegree : ℝ) / (Fintype.card F : ℝ) ≤
        (D : ℝ) / (Fintype.card F : ℝ) := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast hdegree) hcard_nonneg
  exact coordinate_degree_le_of_many_standardLine_lowDegree
    (F := F) P i d hwitness (lt_of_le_of_lt hbound hmany)

end

end
end PCP.MRLowDegree
