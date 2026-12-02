import UniqueGames.ConstantRegime.InfluenceList.Borell.RhoComparison
import UniqueGames.ConstantRegime.InfluenceList.Doob.NoCommon
import UniqueGames.ConstantRegime.InfluenceList.TwoEndpoint.TailProfileParameters
import Gaussian.Borell.J.RegularizedContinuity

/-!
# UniqueGames.ConstantRegime.InfluenceList.Doob.Parameters

Scalar parameter selection for the concrete smoothed Doob no-common route.

The analytic availability theorem still has to provide the fiber replacement
and fourth-moment hypotheses.  This file proves that the surrounding scalar
choices are not an extra assumption: smoothing, Borell continuity at the
balanced mean, the local `borellJ` modulus, and the high-degree tail budget can
be chosen so their errors fit inside the requested local allowance.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

open scoped BigOperators

noncomputable section

/--
Choose all scalar parameters for the concrete smoothed Doob no-common route,
including the uniform high-degree tail cutoff.

The constants `C` and `H` are the eventual local replacement and fourth-moment
constants.  They are kept explicit because the real remaining analytic work is
to prove availability of those constants uniformly for the long-code fibers.
-/
theorem exists_smoothedDoobNoCommonScalars_and_tailBudget
    (q : ℕ) [NeZero q] {rho eps C H : ℝ}
    (hq : 2 ≤ q)
    (hrho : 0 < rho ∧ rho < 1)
    (heps : 0 < eps)
    (hC : 0 < C) (hH : 0 < H) :
    ∃ params : SmoothedDoobNoCommonScalars q rho eps, ∃ d : ℕ,
      params.C = C ∧
      params.H = H ∧
      0 < params.tau ∧
      0 < params.Rtail ∧
      (∀ {R : ℕ} [NeZero R],
        2 * longCodeDegreeTailBudget (params.lam ^ (2 : ℕ)) d R ≤
          params.Rtail) := by
  let epsRho : ℝ := eps / 4
  let epsMod : ℝ := eps / (4 * (q : ℝ))
  let epsTail : ℝ := eps / (4 * (q : ℝ))
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hepsRho_pos : 0 < epsRho := by
    dsimp [epsRho]
    positivity
  have hepsMod_pos : 0 < epsMod := by
    dsimp [epsMod]
    positivity
  have hepsTail_pos : 0 < epsTail := by
    dsimp [epsTail]
    positivity
  rcases exists_smoothingFactor_near_target_with_borellGammaComparison
      (q := q) hq hrho.1 hrho.2 hepsRho_pos with
    ⟨rhoPrime, lam, hrhoPrime_gt, hrhoPrime_lt,
      hlam_pos, hlam_lt, hfactor, hrhoCompare⟩
  have hrhoPrime_mem : 0 < rhoPrime ∧ rhoPrime < 1 :=
    ⟨lt_trans hrho.1 hrhoPrime_gt, hrhoPrime_lt⟩
  rcases Gaussian.exists_borellJ_coord_modulus_unitSquare
      (ρ := rhoPrime) hrhoPrime_mem hepsMod_pos with
    ⟨eta, heta_pos, heta_half, hmod_eta⟩
  let delta : ℝ := min eta (eps / (12 * (q : ℝ)))
  have hdelta_pos : 0 < delta := by
    dsimp [delta]
    exact lt_min heta_pos (by positivity)
  have hdelta_eta : delta ≤ eta := by
    dsimp [delta]
    exact min_le_left _ _
  have hdelta_cap : delta ≤ eps / (12 * (q : ℝ)) := by
    dsimp [delta]
    exact min_le_right _ _
  have hdelta_half : delta ≤ 1 / 2 := le_trans hdelta_eta heta_half
  let tailCoeff : ℝ := C * (2 * Real.sqrt H)
  have htailCoeff_pos : 0 < tailCoeff := by
    dsimp [tailCoeff]
    positivity
  have hlam_sq_nonneg : 0 ≤ lam ^ (2 : ℕ) := by
    positivity
  have hlam_sq_lt_one : lam ^ (2 : ℕ) < 1 := by
    nlinarith [hlam_pos, hlam_lt]
  rcases exists_tau_Rtail_degree_for_tailProfileTensorError
      (ρ := lam ^ (2 : ℕ)) (C := tailCoeff) (ε := epsTail)
      hlam_sq_nonneg hlam_sq_lt_one htailCoeff_pos hepsTail_pos with
    ⟨tau, Rtail, d, htau_pos, hRtail_pos, htailBudget, htailErr⟩
  have hquarter :
      eps / 4 / (q : ℝ) = eps / (4 * (q : ℝ)) := by
    field_simp [hq_ne]
  have hrhoCompare' :
      borelGamma rhoPrime (1 / (q : ℝ)) ≤
        borelGamma rho (1 / (q : ℝ)) + epsRho / q := by
    simpa [BorellGammaRhoComparisonAtBalancedMean, epsRho] using hrhoCompare
  have hdelta_error : 3 * delta ≤ eps / (4 * (q : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hdelta_cap (by norm_num : (0 : ℝ) ≤ 3)
    have hcap_eq : 3 * (eps / (12 * (q : ℝ))) = eps / (4 * (q : ℝ)) := by
      field_simp [hq_ne]
      ring
    simpa [hcap_eq] using hmul
  have hbudget :
      epsRho / q +
        ((C * (2 * Real.sqrt H)) *
            (2 * Real.sqrt tau + 2 * Real.sqrt Rtail) +
          (3 * delta + epsMod))
        ≤ eps / q := by
    have htailErr' :
        (C * (2 * Real.sqrt H)) *
            (2 * Real.sqrt tau + 2 * Real.sqrt Rtail)
          ≤ eps / (4 * (q : ℝ)) := by
      simpa [tailCoeff, epsTail] using htailErr
    have hmod_le : epsMod ≤ eps / (4 * (q : ℝ)) := by
      simp [epsMod]
    have hrho_le : epsRho / q ≤ eps / (4 * (q : ℝ)) := by
      dsimp [epsRho]
      exact le_of_eq hquarter
    have hsum :
        epsRho / q +
          ((C * (2 * Real.sqrt H)) *
              (2 * Real.sqrt tau + 2 * Real.sqrt Rtail) +
            (3 * delta + epsMod))
          ≤
        eps / (4 * (q : ℝ)) +
          (eps / (4 * (q : ℝ)) +
            (eps / (4 * (q : ℝ)) + eps / (4 * (q : ℝ)))) := by
      linarith
    have hquarters :
        eps / (4 * (q : ℝ)) +
          (eps / (4 * (q : ℝ)) +
            (eps / (4 * (q : ℝ)) + eps / (4 * (q : ℝ)))) =
        eps / q := by
      field_simp [hq_ne]
      ring
    rwa [hquarters] at hsum
  let params : SmoothedDoobNoCommonScalars q rho eps :=
    { rhoPrime := rhoPrime
      lam := lam
      delta := delta
      C := C
      H := H
      tau := tau
      Rtail := Rtail
      epsRho := epsRho
      epsMod := epsMod
      factor := hfactor
      rhoPrime_unit := ⟨le_of_lt hrhoPrime_mem.1, le_of_lt hrhoPrime_mem.2⟩
      rhoPrime_mem := hrhoPrime_mem
      lam_unit := ⟨le_of_lt hlam_pos, le_of_lt hlam_lt⟩
      delta_unit := ⟨le_of_lt hdelta_pos, hdelta_half⟩
      C_nonneg := le_of_lt hC
      H_nonneg := le_of_lt hH
      tau_nonneg := le_of_lt htau_pos
      rho_compare := hrhoCompare'
      modulus := by
        intro x' y' hx' hy' hxclose hyclose
        have hbalanced : 0 ≤ (1 / (q : ℝ)) ∧ (1 / (q : ℝ)) ≤ 1 := by
          constructor
          · positivity
          · rw [div_le_one₀ hq_pos]
            exact_mod_cast Nat.pos_of_neZero q
        exact hmod_eta (1 / (q : ℝ)) (1 / (q : ℝ)) x' y'
          hbalanced hbalanced hx' hy'
          (le_trans hxclose hdelta_eta)
          (le_trans hyclose hdelta_eta)
      budget := hbudget }
  refine ⟨params, d, rfl, rfl, htau_pos, hRtail_pos, ?_⟩
  intro R _instR
  exact htailBudget R

end

end UniqueGames.ConstantRegime
