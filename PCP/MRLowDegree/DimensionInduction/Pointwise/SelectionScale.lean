import PCP.MRLowDegree.DimensionInduction.Pointwise.Budget
import PCP.MRLowDegree.DimensionInduction.Pointwise.FixedCoreCoverage

/-!
# Parameters of the fixed-core pointwise selection

This file fixes the parameters of the pointwise Lemma 6.3 selection step in the Lemma 9.1
dimension induction of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear
size*: the deviation radius `eps = θ/2` and the variance factor `eta = θ²/8`.  It proves that the
coverage slack plus `2 eps` is at most the Claim 2 loss and that `(2/θ) * eta < eps`, and builds
the fixed-core selection data and the Claim 1-to-Claim 2 selection for `m ≥ 3` from the
field-size conditions `mrLemma9PointwiseOffDiagFieldBudget` and
`mrLemma9PointwiseVarianceFieldBudget`.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.Section9 PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {m k d0 : ℕ}

omit [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
The deviation radius `eps = θ/2` of the fixed-core pointwise selection.  The coverage slack
`mrLemma9PointwiseCoverageDelta` is the Claim 2 loss minus `θ`, so `θ/2` is available for each of
the two sampler deviations.
-/
def mrLemma9PointwiseSelectionEps
    (K F : Type*) [Fintype K] [Fintype F] (m d0 : ℕ) : ℝ :=
  mrLemma9DimensionTheta K F m d0 / 2

omit [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
The variance factor `eta = θ²/8` of the fixed-core pointwise selection; it satisfies
`(2/θ) * eta = θ/4 < eps` (`mrLemma9PointwiseSelection_deviation_budget`).
-/
def mrLemma9PointwiseSelectionEta
    (K F : Type*) [Fintype K] [Fintype F] (m d0 : ℕ) : ℝ :=
  (mrLemma9DimensionTheta K F m d0) ^ (2 : ℕ) / 8

omit [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
The field-size condition `1/|K| + plowDimSection6FixedCoreDegenerateLoss ≤ eta * eps²` (that is,
`≤ θ⁴/32`) under which the variance bound
`plowDimFixedCorePointwiseDensity_variance_le_inv_cardK_add_dependent` is good enough for the
selected parameters.
-/
def mrLemma9PointwiseVarianceFieldBudget
    (K F : Type*) [Fintype K] [Fintype F] (m d0 : ℕ) : Prop :=
  1 / (Fintype.card K : ℝ) + plowDimSection6FixedCoreDegenerateLoss K F m ≤
    mrLemma9PointwiseSelectionEta K F m d0 *
      (mrLemma9PointwiseSelectionEps K F m d0) ^ (2 : ℕ)

omit [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/-- The selected pointwise deviation threshold is positive. -/
theorem mrLemma9PointwiseSelectionEps_pos
    (K F : Type*) [Field K] [Fintype K] [Fintype F] (m d0 : ℕ) :
    0 < mrLemma9PointwiseSelectionEps K F m d0 := by
  unfold mrLemma9PointwiseSelectionEps
  exact div_pos (mrLemma9DimensionTheta_pos K F m d0) (by norm_num)

omit [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/-- The selected variance factor `eta` is nonnegative. -/
theorem mrLemma9PointwiseSelectionEta_nonneg
    (K F : Type*) [Fintype K] [Fintype F] (m d0 : ℕ) :
    0 ≤ mrLemma9PointwiseSelectionEta K F m d0 := by
  unfold mrLemma9PointwiseSelectionEta
  positivity

omit [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
The coverage slack plus twice the deviation radius is at most the Claim 2 loss.
-/
theorem mrLemma9PointwiseCoverageDelta_add_two_selectionEps_le_claim2Loss
    (K F : Type*) [Fintype K] [Fintype F] (m d0 : ℕ) :
    mrLemma9PointwiseCoverageDelta K F m d0 +
        2 * mrLemma9PointwiseSelectionEps K F m d0 ≤
      mrLemma9Claim2Loss K F m d0 := by
  have hdelta :=
    mrLemma9PointwiseCoverageDelta_add_theta_eq_claim2Loss K F m d0
  unfold mrLemma9PointwiseSelectionEps
  nlinarith

omit [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/-- The selected parameters satisfy the deviation condition `(2/θ) * eta < eps` of Lemma 6.3. -/
theorem mrLemma9PointwiseSelection_deviation_budget
    (K F : Type*) [Field K] [Fintype K] [Fintype F] (m d0 : ℕ) :
    (2 / mrLemma9DimensionTheta K F m d0) *
        mrLemma9PointwiseSelectionEta K F m d0 <
      mrLemma9PointwiseSelectionEps K F m d0 := by
  let theta : ℝ := mrLemma9DimensionTheta K F m d0
  have htheta_pos : 0 < theta := by
    dsimp [theta]
    exact mrLemma9DimensionTheta_pos K F m d0
  have hcalc : (2 / theta) * (theta ^ (2 : ℕ) / 8) = theta / 4 := by
    field_simp [ne_of_gt htheta_pos]
    ring
  unfold mrLemma9PointwiseSelectionEta mrLemma9PointwiseSelectionEps
  dsimp [theta] at hcalc
  rw [hcalc]
  nlinarith

omit [Fintype Fˣ] in
/--
The fixed-core pointwise selection inputs `PlowDimFixedCorePointwiseSelectionContracts` for
`m ≥ 3`, at slack `mrLemma9PointwiseCoverageDelta` and parameters `eps = θ/2`, `eta = θ²/8`.
The hypotheses are `m * d0 < |F|`, the off-diagonal field condition
`mrLemma9PointwiseOffDiagFieldBudget`, `θ ≤ 4`, and the variance condition
`mrLemma9PointwiseVarianceFieldBudget`.
-/
def plowDimFixedCorePointwiseSelectionContracts_of_three_le_section6FieldBudgets
    (hm : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (hdegree_lt_one :
      (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) < 1)
    (hfield : mrLemma9PointwiseOffDiagFieldBudget K F m d0)
    (htheta_le_four : mrLemma9DimensionTheta K F m d0 ≤ 4)
    (hvariance_budget : mrLemma9PointwiseVarianceFieldBudget K F m d0) :
    PlowDimFixedCorePointwiseSelectionContracts K F m d0 B A c :=
  PlowDimFixedCorePointwiseSelectionContracts.ofPointwiseFullAndSubfieldLineVarianceDegenerateLoss
    (K := K) (F := F) (m := m) (d0 := d0)
    (lt_of_lt_of_le (by norm_num : 0 < 3) hm) B A c
    (delta := mrLemma9PointwiseCoverageDelta K F m d0)
    (eps := mrLemma9PointwiseSelectionEps K F m d0)
    (eta := mrLemma9PointwiseSelectionEta K F m d0)
    (mrLemma9PointwiseSelectionEps_pos K F m d0)
    (mrLemma9PointwiseSelectionEta_nonneg K F m d0)
    (mrLemma9PointwiseCoverageDelta_add_two_selectionEps_le_claim2Loss K F m d0)
    (plowDimFixedCorePointwiseFullCoverage_of_three_le_section6FieldBudgets
      (K := K) (F := F) (m := m) (d0 := d0)
      hm B A c hdegree_lt_one hfield htheta_le_four)
    (by
      simpa [mrLemma9PointwiseVarianceFieldBudget] using hvariance_budget)
    (mrLemma9PointwiseSelection_deviation_budget K F m d0)

omit [Fintype Fˣ] in
/--
The selection data `MRLemma9PointwiseSelectionData` for the fixed-core plane sampler, under the
hypotheses of `plowDimFixedCorePointwiseSelectionContracts_of_three_le_section6FieldBudgets`.
-/
def plowDimFixedCorePointwiseSelectionData_of_three_le_section6FieldBudgets
    (hm : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (hdegree_lt_one :
      (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) < 1)
    (hfield : mrLemma9PointwiseOffDiagFieldBudget K F m d0)
    (htheta_le_four : mrLemma9DimensionTheta K F m d0 ≤ 4)
    (hvariance_budget : mrLemma9PointwiseVarianceFieldBudget K F m d0) :
    MRLemma9PointwiseSelectionData K F
      (PlowDimPlanePointSample K F m) (Fin 2 → F)
      (plowDimLemma9FixedCorePatchedSurface
        (K := K) (F := F) (m := m) (d0 := d0) B A c) d0 :=
  (plowDimFixedCorePointwiseSelectionContracts_of_three_le_section6FieldBudgets
    (K := K) (F := F) (m := m) (d0 := d0)
    hm B A c hdegree_lt_one hfield htheta_le_four hvariance_budget).toSelectionData

omit [Fintype Fˣ] in
/--
The Claim 1-to-Claim 2 selection of Lemma 9.1 for the patched fixed-core plane tester, under the
hypotheses of `plowDimFixedCorePointwiseSelectionContracts_of_three_le_section6FieldBudgets`.
-/
theorem plowDimFixedCoreClaim1ToClaim2Selection_of_three_le_section6FieldBudgets
    (hm : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (hdegree_lt_one :
      (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) < 1)
    (hfield : mrLemma9PointwiseOffDiagFieldBudget K F m d0)
    (htheta_le_four : mrLemma9DimensionTheta K F m d0 ≤ 4)
    (hvariance_budget : mrLemma9PointwiseVarianceFieldBudget K F m d0) :
    Selection K F
      (plowDimLemma9FixedCorePatchedSurface
        (K := K) (F := F) (m := m) (d0 := d0) B A c) d0 :=
  (plowDimFixedCorePointwiseSelectionData_of_three_le_section6FieldBudgets
    (K := K) (F := F) (m := m) (d0 := d0)
    hm B A c hdegree_lt_one hfield htheta_le_four hvariance_budget).toClaim1ToClaim2Selection

end

end
end PCP.MRLowDegree
