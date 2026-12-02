import PCP.MRLowDegree.Section9.SurfaceInduction
import PCP.MRLowDegree.Section6.Consolidation.PointwisePrunedSampler

/-!
# The Claim 1 to Claim 2 selection of Lemma 9.1

This file proves the probabilistic part of the step from Claim 1 to Claim 2 in Lemma 9.1 of
Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*.  Given a sampler with
a pointwise coverage bound, a density that dominates the acceptance probability on explained
views, and a deviation bound for that density (the fields of `MRLemma9PointwiseSelectionData`),
the Lemma 6.3 consolidation theorem
`exists_heavy_candidate_of_pointwise_sampler_deviation_consolidation` selects one candidate of
the list whose global point agreement is at least `γ` minus the Claim 2 loss.
-/

namespace PCP.MRLowDegree
section
open Probability Codes PCP.MRLowDegree.Section9 Probability Codes

noncomputable section

variable {K F View Point : Type*}
variable [Fintype K] [Field F] [Fintype F] [DecidableEq F]
variable [Fintype View] [Nonempty View] [Fintype Point] [Nonempty Point]
variable {k d : ℕ}

/-- The Claim 2 loss `(8k - 10)θ` of Lemma 9.1. -/
def mrLemma9Claim2Loss (K F : Type*) [Fintype K] [Fintype F]
    (k d : ℕ) : ℝ :=
  (8 * (k : ℝ) - 10) * mrLemma9DimensionTheta K F k d

/-- The loss `(8k - 13)θ` of the Section 6 list production, which leaves `3θ` of the Claim 2 loss
for the Lemma 6.3 selection. -/
def mrLemma9Claim1ToClaim2ResidualLoss (K F : Type*) [Fintype K] [Fintype F]
    (k d : ℕ) : ℝ :=
  (8 * (k : ℝ) - 13) * mrLemma9DimensionTheta K F k d

/--
Finite sampler data for the Lemma 6.3 selection step on a surface.

`Accept view point` is the local acceptance event, `Explains P view` says that the candidate `P`
explains the sampled view, and `density P view` is a local density of `P`.  The fields require:
the average acceptance probability equals `surface.consistency`; pointwise coverage at slack
`delta` for every short list of low-degree candidates with enough explained acceptance mass; the
density of `P` is at least the acceptance probability on views explained by `P`; the probability
that the density exceeds the global agreement of `P` by `eps` is at most `eta`; and
`delta + 2 eps ≤ (8k - 10)θ`, `(2/θ) eta < eps`.  These are the hypotheses of
`exists_heavy_candidate_of_pointwise_sampler_deviation_consolidation`.
-/
structure MRLemma9PointwiseSelectionData
    (K F View Point : Type*) [Fintype K] [Field F] [Fintype F]
    [Fintype View] [Nonempty View] [Fintype Point] [Nonempty Point]
    (surface : Surface F k) (d : ℕ) where
  Accept : View → Point → Prop
  Explains : MvPolynomial (Fin k) F → View → Prop
  density : MvPolynomial (Fin k) F → View → ℝ
  delta : ℝ
  eps : ℝ
  eta : ℝ
  eps_nonneg : 0 ≤ eps
  eta_nonneg : 0 ≤ eta
  delta_twoeps_le_loss :
    delta + 2 * eps ≤ mrLemma9Claim2Loss K F k d
  acceptance_avg_eq :
    Probability.avg (fun view : View => eventProb (Accept view)) =
      surface.consistency
  pointwise_full :
    ∀ (Good : Finset (MvPolynomial (Fin k) F)) {γ : ℝ},
      0 < γ →
        γ ≤ surface.consistency →
          0 < γ - mrLemma9Claim2Loss K F k d →
            (Good.card : ℝ) ≤ 2 / mrLemma9DimensionTheta K F k d →
              (∀ P : MvPolynomial (Fin k) F, P ∈ Good → P.totalDegree ≤ k * d) →
                γ - mrLemma9Claim1ToClaim2ResidualLoss K F k d ≤
                  ∑ P ∈ Good, surface.acceptExplainedMass P →
                    1 - (surface.consistency - γ + delta) ≤
                      Probability.avg (fun view : View =>
                        eventProb (fun point : Point =>
                          ¬ Accept view point ∨
                            ListSoundness.goodIndexedEvent Good Explains view))
  explains_density :
    ∀ (Good : Finset (MvPolynomial (Fin k) F))
      (P : MvPolynomial (Fin k) F) (view : View),
        P ∈ Good → Explains P view →
          eventProb (Accept view) ≤ density P view
  deviation_budget :
    (2 / mrLemma9DimensionTheta K F k d) * eta < eps
  deviation :
    ∀ (Good : Finset (MvPolynomial (Fin k) F))
      (P : MvPolynomial (Fin k) F),
        P ∈ Good →
          eventProb (fun view : View =>
            surface.pointAgreement P + eps ≤ density P view) ≤ eta

namespace MRLemma9PointwiseSelectionData

/--
Lemma 6.3 applied to the sampler data gives the Claim 1-to-Claim 2 `Selection` of Lemma 9.1:
from every short list with enough explained acceptance mass, some candidate has point agreement
at least `γ - (8k - 10)θ`.
-/
theorem toClaim1ToClaim2Selection
    {surface : Surface F k}
    (data : MRLemma9PointwiseSelectionData K F View Point surface d) :
    Selection K F surface d where
  select_global := by
    classical
    intro Good γ hγ_pos hγ_le htarget_pos hcard hdegree hsum
    let loss := mrLemma9Claim2Loss K F k d
    have hdelta_eps_le_loss : data.delta + data.eps ≤ loss := by
      dsimp [loss]
      nlinarith [data.eps_nonneg, data.delta_twoeps_le_loss]
    have htarget_loss : 0 < γ - loss := by
      simpa [loss, mrLemma9Claim2Loss] using htarget_pos
    have hlevel_nonneg : 0 ≤ γ - data.delta - data.eps := by
      linarith
    have hFull :
        1 - (surface.consistency - γ + data.delta) ≤
          Probability.avg (fun view : View =>
            eventProb (fun point : Point =>
              ¬ data.Accept view point ∨
                ListSoundness.goodIndexedEvent Good data.Explains view)) := by
      exact data.pointwise_full Good hγ_pos hγ_le
        (by simpa [loss, mrLemma9Claim2Loss] using htarget_pos)
        hcard hdegree hsum
    have hAcceptAvg :
        surface.consistency ≤
          Probability.avg (fun view : View => eventProb (data.Accept view)) := by
      rw [data.acceptance_avg_eq]
    have hlevel_consistency_nonneg :
        0 ≤ surface.consistency - (surface.consistency - γ + data.delta) - data.eps := by
      linarith [hlevel_nonneg]
    rcases
        exists_heavy_candidate_of_pointwise_sampler_deviation_consolidation
          (Ω := View) (X := Point) (ι := MvPolynomial (Fin k) F)
          Good data.Accept data.Explains data.density surface.pointAgreement
          (μ := surface.consistency)
          (δ := surface.consistency - γ + data.delta) (eps := data.eps)
          (η := data.eta) (L := 2 / mrLemma9DimensionTheta K F k d)
          hlevel_consistency_nonneg hFull hAcceptAvg
          (data.explains_density Good)
          data.eta_nonneg hcard data.deviation_budget
          (data.deviation Good) with
      ⟨P, hP, hPglobal⟩
    refine ⟨P, hP, hdegree P hP, ?_⟩
    have hloss : data.delta + 2 * data.eps ≤ loss := by
      simpa [loss] using data.delta_twoeps_le_loss
    have hmain : γ - loss ≤ γ - data.delta - 2 * data.eps := by
      linarith
    have hPglobal' :
        γ - data.delta - 2 * data.eps ≤ surface.pointAgreement P := by
      linarith
    exact (by simpa [loss, mrLemma9Claim2Loss] using hmain.trans hPglobal')

end MRLemma9PointwiseSelectionData

end

end
end PCP.MRLowDegree
