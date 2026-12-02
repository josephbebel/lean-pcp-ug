import Grassmann.BilinearForms.PhaseKernel.Parameters
import Grassmann.BilinearForms.PhaseKernel.Assembly

/-!
# Fixed-row-width analytic step

This file combines a compatible rounded phase system with the complete phase-kernel theorem
(Phase I in the outline of `Grassmann.BilinearForms.MainTheorem`) and the incidence-rigidity and
rounding steps (Phases J and K). The result is the analytic part of the induction on the row
width `p`: once robust classification is known for smaller widths and the numerical parameters
are chosen, every sign function with small Fourier tail and a compatible phase system close to
its derivative phases is close to a generalized cross.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Analytic step at fixed row width. Let `Phi` be a phase system of degree at most `k` satisfying
`Phi r 0 = 1`, the derivative cocycle identity and the flatness identity, with phases
`rho`-close to the derivative phases of `g`, and let the Fourier tail of `g` be below
`epsilon`. Assume robust classification at widths at most `max (k + 1) 2` with parameters
`eta`, `delta`, the Phase I smallness inequalities, `rho, epsilon ≤ commonError`,
`0 ≤ d ≤ 1/2` and `phaseJKUniformFinalBudget p commonError < d²`. Then `g` is within Hamming
distance `phaseKFinalHammingBound d` of a generalized cross. -/
theorem exists_cross_of_selectedCompatiblePhaseSystem
    {p q k : ℕ} (hp : 0 < p) (hq : 0 < q)
    (g : MatrixSpace p q → Sign) (Phi : PhaseSystem p q)
    (delta eta rho epsilon commonError d : ℝ)
    (hdegree : ∀ r t, PhaseDegreeAtMost k (Phi r t))
    (hzero : ∀ r z, Phi r 0 z = 1)
    (hcocycle : ∀ r s t z, Phi r (s + t) z = Phi r s (z + t) * Phi r t z)
    (hflat : ∀ a : NonzeroVector p, ∀ t T,
      phaseSystemFlatProduct Phi a t T = 1)
    (hrobust : ∀ width, width ≤ max (k + 1) 2 →
      ∀ (r : ℕ) (f : MatrixSpace width r → Sign),
        highRankTail (fun T ↦ ((f T : Sign) : ℝ)) < eta →
          ∃ G : Cross width r, hammingDistance f (fun T ↦ G T) < delta)
    (hclose : ∀ r t,
      phaseL2DistanceSq (signDerivativePhaseSystem g r t) (Phi r t) < rho)
    (htail : highRankTail (fun T ↦ (g T : ℝ)) < epsilon)
    (heta : 0 < eta) (hrho : 0 < rho)
    (hrhoCommon : rho ≤ commonError) (hepsilonCommon : epsilon ≤ commonError)
    (hbaseSmall : epsilon + (Fintype.card (NonzeroVector p) : ℝ) *
      (Fintype.card (Fin 2 → F2) : ℝ) * rho < eta)
    (hconstantSeparate :
      32 * Real.pi ^ 2 * delta + 2 * (8 * Real.pi ^ 2 + 2) * eta <
        phaseSeparationThresholdSq 0)
    (hgluingSmall : ∀ j, 0 < j → j ≤ k →
      epsilon + (Fintype.card (NonzeroVector p) : ℝ) *
        (Fintype.card (Fin (max (j + 1) 2) → F2) : ℝ) * rho < eta)
    (hcosetSmall : ∀ j, 0 < j → j ≤ k →
      (epsilon + (Fintype.card (NonzeroVector p) : ℝ) *
        (Fintype.card (Fin 2 → F2) : ℝ) * rho) / eta <
          phaseSeparationThresholdSq j / 4)
    (hseparate : ∀ j, 0 < j → j ≤ k →
      4 * (32 * Real.pi ^ 2 * delta +
        2 * (8 * Real.pi ^ 2 + 2) * eta) <
          phaseSeparationThresholdSq (j - 1))
    (htwo : 4 * (32 * Real.pi ^ 2 * delta +
      2 * (8 * Real.pi ^ 2 + 2) * eta) < 2)
    (hd : 0 ≤ d) (hdHalf : d ≤ 1 / 2)
    (hbudget : phaseJKUniformFinalBudget p commonError < d ^ 2) :
    ∃ G : Cross p q,
      hammingDistance g (fun T ↦ G T) ≤ phaseKFinalHammingBound d := by
  have hbaseActual : highRankTail (fun T ↦ (g T : ℝ)) +
      (Fintype.card (NonzeroVector p) : ℝ) *
        (Fintype.card (Fin 2 → F2) : ℝ) * rho < eta := by
    nlinarith
  have hgluingActual : ∀ j, 0 < j → j ≤ k →
      highRankTail (fun T ↦ (g T : ℝ)) +
        (Fintype.card (NonzeroVector p) : ℝ) *
          (Fintype.card (Fin (max (j + 1) 2) → F2) : ℝ) * rho < eta := by
    intro j hj hjk
    nlinarith [hgluingSmall j hj hjk]
  have hcosetActual : ∀ j, 0 < j → j ≤ k →
      (highRankTail (fun T ↦ (g T : ℝ)) +
        (Fintype.card (NonzeroVector p) : ℝ) *
          (Fintype.card (Fin 2 → F2) : ℝ) * rho) / eta <
            phaseSeparationThresholdSq j / 4 := by
    intro j hj hjk
    have hnumerator : highRankTail (fun T ↦ (g T : ℝ)) +
        (Fintype.card (NonzeroVector p) : ℝ) *
          (Fintype.card (Fin 2 → F2) : ℝ) * rho <
        epsilon + (Fintype.card (NonzeroVector p) : ℝ) *
          (Fintype.card (Fin 2 → F2) : ℝ) * rho := by
      linarith
    exact (div_lt_div_of_pos_right hnumerator heta).trans (hcosetSmall j hj hjk)
  have hcodimension : Module.finrank F2
      ((Fin q → F2) ⧸ completePhaseKernel Phi hzero hcocycle) ≤ 1 :=
    finrank_quotient_completePhaseKernel_le_one_of_uniformClose
      g Phi hdegree hzero hcocycle hflat hrobust
        (fun r t ↦ (hclose r t).le) hrho.le heta hbaseActual hconstantSeparate
          hgluingActual hcosetActual hseparate htwo
  let i : Fin p := ⟨0, hp⟩
  let u : Fin p → F2 := Pi.single i 1
  have hu : u ≠ 0 := by
    intro hzeroVector
    have hi := congrFun hzeroVector i
    simp [u] at hi
  let u₀ : NonzeroVector p := ⟨u, hu⟩
  have htailCommon : highRankTail (fun T ↦ (g T : ℝ)) ≤ commonError :=
    htail.le.trans (hepsilonCommon)
  exact exists_cross_of_completePhaseKernel_and_uniformError
    hq g Phi u₀ rho commonError d hrho.le hrhoCommon htailCommon
      hzero hcocycle hclose hcodimension hd hdHalf hbudget

/-- Parameter choice for the induction step at row width `p ≥ 3`. Suppose that for every width
at most `p - 1` there is a Fourier-tail threshold below which every sign function is within
`phaseILocalCrossAccuracy (p - 2)` of a generalized cross. Then for every target `> 0` there are
`rho, epsilon > 0`, independent of the column width `q`, such that every `g` with Fourier tail
below `epsilon` that admits a compatible phase system of degree at most `p - 2`, `rho`-close to
its derivative phases, is within Hamming distance `target` of a generalized cross. -/
theorem exists_fixedWidthAnalyticErrors_of_lowerRobust
    (p : ℕ) (hp : 3 ≤ p) {target : ℝ} (htarget : 0 < target)
    (hLower : ∀ width, width ≤ p - 1 → ∃ threshold : ℝ, 0 < threshold ∧
      ∀ (q : ℕ) (g : MatrixSpace width q → Sign),
        highRankTail (fun T ↦ ((g T : Sign) : ℝ)) < threshold →
          ∃ G : Cross width q,
            hammingDistance g (fun T ↦ G T) < phaseILocalCrossAccuracy (p - 2)) :
    ∃ rho epsilon : ℝ, 0 < rho ∧ 0 < epsilon ∧
      ∀ (q : ℕ), 0 < q → ∀ (g : MatrixSpace p q → Sign) (Phi : PhaseSystem p q),
        highRankTail (fun T ↦ (g T : ℝ)) < epsilon →
        (∀ r t, PhaseDegreeAtMost (p - 2) (Phi r t)) →
        (∀ r z, Phi r 0 z = 1) →
        (∀ r s t z, Phi r (s + t) z = Phi r s (z + t) * Phi r t z) →
        (∀ a : NonzeroVector p, ∀ t T, phaseSystemFlatProduct Phi a t T = 1) →
        (∀ r t,
          phaseL2DistanceSq (signDerivativePhaseSystem g r t) (Phi r t) < rho) →
          ∃ G : Cross p q, hammingDistance g (fun T ↦ G T) < target := by
  obtain ⟨d, commonError, hd, hdHalf, hcommonError, hbudget, hfinal⟩ :=
    exists_phaseJKParameters p htarget
  obtain ⟨etaLower, hetaLower, hrobustLower⟩ :=
    exists_common_lowerWidthRobustThreshold
      (p - 1) (phaseILocalCrossAccuracy (p - 2)) hLower
  let etaCap := min etaLower commonError
  have hetaCap : 0 < etaCap := by
    dsimp [etaCap]
    positivity
  obtain ⟨delta, eta, rho, epsilon, hdelta, hdeltaDef, heta, hetaLe,
      hrho, hepsilon, hrhoEta, hepsilonEta, hbaseSmall, hconstantSeparate,
      hgluingSmall, hcosetSmall, hseparate, htwo⟩ :=
    exists_phaseIParameters p (p - 2) hetaCap
  have hetaLowerBound : eta ≤ etaLower :=
    hetaLe.trans (min_le_left _ _)
  have hetaCommon : eta ≤ commonError :=
    hetaLe.trans (min_le_right _ _)
  have hrhoCommon : rho ≤ commonError :=
    hrhoEta.le.trans hetaCommon
  have hepsilonCommon : epsilon ≤ commonError :=
    hepsilonEta.le.trans hetaCommon
  have hwidthBound : max ((p - 2) + 1) 2 = p - 1 := by
    omega
  have hrobust : ∀ width, width ≤ max ((p - 2) + 1) 2 →
      ∀ (q : ℕ) (g : MatrixSpace width q → Sign),
        highRankTail (fun T ↦ ((g T : Sign) : ℝ)) < eta →
          ∃ G : Cross width q, hammingDistance g (fun T ↦ G T) < delta := by
    intro width hwidth q g htail
    rw [hdeltaDef]
    apply hrobustLower width
    · rwa [← hwidthBound]
    · exact htail.trans_le hetaLowerBound
  refine ⟨rho, epsilon, hrho, hepsilon, ?_⟩
  intro q hq g Phi htail hdegree hzero hcocycle hflat hclose
  obtain ⟨G, hG⟩ := exists_cross_of_selectedCompatiblePhaseSystem
    (show 0 < p by omega) hq g Phi delta eta rho epsilon commonError d
      hdegree hzero hcocycle hflat hrobust hclose htail heta hrho
        hrhoCommon hepsilonCommon hbaseSmall hconstantSeparate hgluingSmall
          hcosetSmall hseparate htwo hd.le hdHalf hbudget
  exact ⟨G, hG.trans_lt hfinal⟩

end
end Grassmann.BilinearForms
