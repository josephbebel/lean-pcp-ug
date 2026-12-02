import PCP.MRLowDegree.DimensionInduction.Pointwise.FixedCore
import PCP.MRLowDegree.Section6.RawEstimate

/-!
# Dependent-chart probability for the fixed-core pointwise sampler

This file bounds the probability that the chart recovered from a fixed-core plane sample is
dependent by the Section 6 degenerate loss `plowDimSection6FixedCoreDegenerateLoss`
(Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*), and uses it to
build the selection inputs `PlowDimFixedCorePointwiseSelectionContracts` from the variance bound
`1/|K| + plowDimSection6FixedCoreDegenerateLoss`.  The pointwise full-coverage hypothesis
remains an input.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Probability PCP.MRLowDegree.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

omit [DecidableEq F] [Fintype Fˣ] in
/--
The probability that the recovered chart of a fixed-core plane sample is dependent is at most the
Section 6 degenerate loss: dependence is the complement of the Section 6 nondegeneracy condition.
-/
theorem eventProb_plowDimFixedCoreRecoveredDependent_le_degenerateLoss
    (hm : 0 < m)
    (c : PlanePointFixedCore F) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        plowDimFixedCoreRecoveredDependent (K := K) (F := F) (m := m) c sample) ≤
      plowDimSection6FixedCoreDegenerateLoss K F m := by
  simpa [plowDimFixedCoreRecoveredDependent, plowDimSection6FixedCoreSampleNondegenerate]
    using
      plowDimSection6FixedCoreSampleDegenerate_le_degenerateLoss
        (K := K) (F := F) (m := m) hm c

namespace PlowDimFixedCorePointwiseSelectionContracts

omit [Fintype Fˣ] in
/--
Build the fixed-core pointwise selection inputs from pointwise coverage and the variance bound
`1/|K| + plowDimSection6FixedCoreDegenerateLoss`; this requires that quantity to be at most
`eta * eps²`.
-/
def ofPointwiseFullAndSubfieldLineVarianceDegenerateLoss
    (hm : 0 < m)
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
      1 / (Fintype.card K : ℝ) + plowDimSection6FixedCoreDegenerateLoss K F m ≤
        eta * eps ^ (2 : ℕ))
    (hdeviation_budget :
      (2 / mrLemma9DimensionTheta K F m d0) * eta < eps) :
    PlowDimFixedCorePointwiseSelectionContracts K F m d0 B A c := by
  refine
    ofPointwiseFullAndSubfieldLineVariance
      (K := K) (F := F) (m := m) (d0 := d0) B A c
      heps_pos heta_nonneg hdelta_twoeps hpointwise_full ?_
      hdeviation_budget
  have hdep :
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
          plowDimFixedCoreRecoveredDependent (K := K) (F := F) (m := m) c sample) ≤
        plowDimSection6FixedCoreDegenerateLoss K F m :=
    eventProb_plowDimFixedCoreRecoveredDependent_le_degenerateLoss
      (K := K) (F := F) (m := m) hm c
  have hdep' :
      1 / (Fintype.card K : ℝ) +
          eventProb (fun sample : PlowDimPlanePointSample K F m =>
            plowDimFixedCoreRecoveredDependent (K := K) (F := F) (m := m) c sample) ≤
        1 / (Fintype.card K : ℝ) + plowDimSection6FixedCoreDegenerateLoss K F m :=
    by
      simpa [add_comm, add_left_comm, add_assoc] using
        add_le_add_left hdep (1 / (Fintype.card K : ℝ))
  exact hdep'.trans hvariance_budget

end PlowDimFixedCorePointwiseSelectionContracts

end

end
end PCP.MRLowDegree
