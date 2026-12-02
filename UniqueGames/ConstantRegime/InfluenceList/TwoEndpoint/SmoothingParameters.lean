import Mathlib.Analysis.Real.Sqrt

/-!
# UniqueGames.ConstantRegime.InfluenceList.TwoEndpoint.SmoothingParameters

Parameter selection for the smoothing step in the two-endpoint route.

The paper rewrites a target correlation `rho` as `rhoPrime * lam^2`, with
`rhoPrime < 1` and `lam < 1`, so that both endpoints can be smoothed by `lam`
and the analytic replacement is applied at the slightly larger correlation
`rhoPrime`.  This file records the elementary real-variable choice, including
the fact that `rhoPrime` can be taken arbitrarily close to `rho`.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/--
Choose a smoothing factorization
`rho = rhoPrime * lam^2` with `rho < rhoPrime < 1`, `0 < lam < 1`, and
`rhoPrime` within any prescribed positive distance of `rho`.
-/
theorem exists_smoothingFactor_near_target
    {rho eta : ℝ}
    (hrho0 : 0 < rho) (hrho1 : rho < 1) (heta : 0 < eta) :
    ∃ rhoPrime lam : ℝ,
      rho < rhoPrime ∧
      rhoPrime < 1 ∧
      rhoPrime - rho < eta ∧
      0 < lam ∧
      lam < 1 ∧
      rho = rhoPrime * lam ^ (2 : ℕ) := by
  let gap : ℝ := min eta (1 - rho)
  let rhoPrime : ℝ := rho + gap / 2
  let lam : ℝ := Real.sqrt (rho / rhoPrime)
  have hgap_pos : 0 < gap := by
    dsimp [gap]
    exact lt_min heta (sub_pos.mpr hrho1)
  have hgap_le_eta : gap ≤ eta := by
    dsimp [gap]
    exact min_le_left _ _
  have hgap_le_one_sub : gap ≤ 1 - rho := by
    dsimp [gap]
    exact min_le_right _ _
  have hrhoPrime_gt : rho < rhoPrime := by
    dsimp [rhoPrime]
    linarith
  have hrhoPrime_pos : 0 < rhoPrime :=
    lt_trans hrho0 hrhoPrime_gt
  have hrhoPrime_lt_one : rhoPrime < 1 := by
    dsimp [rhoPrime]
    nlinarith
  have hrhoPrime_close : rhoPrime - rho < eta := by
    dsimp [rhoPrime]
    nlinarith
  have hfactor_pos : 0 < rho / rhoPrime :=
    div_pos hrho0 hrhoPrime_pos
  have hfactor_nonneg : 0 ≤ rho / rhoPrime :=
    le_of_lt hfactor_pos
  have hfactor_lt_one : rho / rhoPrime < 1 := by
    rw [div_lt_iff₀ hrhoPrime_pos]
    linarith
  have hlam_pos : 0 < lam := by
    dsimp [lam]
    exact Real.sqrt_pos_of_pos hfactor_pos
  have hlam_lt_one : lam < 1 := by
    have hsqrt_lt :
        Real.sqrt (rho / rhoPrime) < Real.sqrt (1 : ℝ) :=
      Real.sqrt_lt_sqrt hfactor_nonneg hfactor_lt_one
    simpa [lam] using hsqrt_lt
  have hlam_sq : lam ^ (2 : ℕ) = rho / rhoPrime := by
    dsimp [lam]
    exact Real.sq_sqrt hfactor_nonneg
  have hrhoPrime_ne : rhoPrime ≠ 0 := ne_of_gt hrhoPrime_pos
  have hfactor :
      rhoPrime * lam ^ (2 : ℕ) = rho := by
    rw [hlam_sq]
    field_simp [hrhoPrime_ne]
  exact ⟨rhoPrime, lam, hrhoPrime_gt, hrhoPrime_lt_one, hrhoPrime_close,
    hlam_pos, hlam_lt_one, hfactor.symm⟩

end

end UniqueGames.ConstantRegime
