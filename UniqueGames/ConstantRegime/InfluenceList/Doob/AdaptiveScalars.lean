import UniqueGames.ConstantRegime.InfluenceList.Doob.LocalFiberReplacement
import UniqueGames.ConstantRegime.InfluenceList.Doob.VarianceAvailability

/-!
# UniqueGames.ConstantRegime.InfluenceList.Doob.AdaptiveScalars

Adaptive scalar selection for the smoothed Doob/Lindeberg no-common route.

The fixed-constant surface in `LongCodeDoobExistence` is useful once genuinely
uniform analytic constants are known, but the paper proof chooses the
regularization scale first and then lets the local replacement and moment
constants depend on that scale.  This file records that more faithful theorem:
after `rhoPrime`, `lam`, and `delta` are selected, it is enough to produce the
core Doob availability for constants depending on those scalars.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

open scoped BigOperators

noncomputable section

/--
Core availability for every scalar package with fixed analytic scalars.

The fields `tau`, `Rtail`, and the scalar error budget are not part of the
analytic proof; they are selected after the local constants `C` and `H` are
known.  This contract lets the replacement and moment constants depend on
`rhoPrime`, `lam`, and `delta`, but not on the dimension or the long-code
functions.
-/
def SmoothedDoobNoCommonCoreAvailableAtScalars
    (q : ℕ) [NeZero q] (rhoPrime lam delta C H : ℝ) : Prop :=
  ∀ {rho eps : ℝ} (params : SmoothedDoobNoCommonScalars q rho eps),
    params.rhoPrime = rhoPrime →
    params.lam = lam →
    params.delta = delta →
    params.C = C →
    params.H = H →
      SmoothedDoobNoCommonCoreAvailability params

/--
Fiber-replacement availability for selected replacement scalars.

The smoothing factor is read from the final scalar package, because bounded
functions stay bounded under `longCodeNoise`; the selected scalars here are
the regularized-Borell parameters and the replacement constant.
-/
def SmoothedDoobFiberReplacementAvailableAtScalars
    (q : ℕ) [NeZero q] (rhoPrime delta C : ℝ) : Prop :=
  ∀ {rho eps : ℝ} (params : SmoothedDoobNoCommonScalars q rho eps),
    params.rhoPrime = rhoPrime →
    params.delta = delta →
    params.C = C →
      ∀ {R : ℕ} [NeZero R],
        ∀ (π : Equiv.Perm (Fin R))
          (f g : LongCodeRealFunc q R),
          (∀ x : LongCodePoint q R, 0 ≤ f x) →
          (∀ x : LongCodePoint q R, f x ≤ 1) →
          (∀ x : LongCodePoint q R, 0 ≤ g x) →
          (∀ x : LongCodePoint q R, g x ≤ 1) →
            LongCodeDoobFiberReplacementStep params.rhoPrime params.delta params.C
              params.rhoPrime_unit
              (longCodeNoise (q := q) (R := R) params.lam f)
              (longCodeNoise (q := q) (R := R) params.lam
                (longCodePermuteRealFunc (q := q) (R := R) π g))

/--
Global unit-square pointwise analytic controls for the regularized Borell
comparison function.

This is the compact analytic target produced by the derivative work: every
base point in `[0,1]^2` has pure Taylor bounds, separated strong concavity,
and the mixed second-difference estimate with common constants.
-/
structure RegularizedBorellUnitSquarePointwiseTaylorConcavityControls
    (ρ δ C₃ c₀ : ℝ) : Prop where
  C3_pos : 0 < C₃
  c0_pos : 0 < c₀
  controls :
    ∀ x y : ℝ,
      x ∈ Set.Icc (0 : ℝ) 1 →
      y ∈ Set.Icc (0 : ℝ) 1 →
        RegularizedBorellLocalPointwiseTaylorConcavityControls ρ δ C₃ c₀ x y

/-- Positivity of the explicit one-coordinate replacement constant. -/
theorem oneCoordinateReplacementConstant_pos_of_C3_K_pos
    {C₃ K c₀ C₁ : ℝ} (hC₃ : 0 < C₃) (hK : 0 < K) :
    0 < oneCoordinateReplacementConstant C₃ K c₀ C₁ := by
  have hfirst : 0 < 6 * (C₃ * K) := by
    positivity
  unfold oneCoordinateReplacementConstant
  exact lt_of_lt_of_le hfirst (le_max_left _ _)

/--
Selected-scalar fiber replacement follows from compact unit-square pointwise
Borell controls.

The theorem chooses the mixed-derivative bound and the resulting replacement
constant once, then proves the Doob fiber replacement for every dimension,
permutation, and bounded pair of long-code functions at those scalars.
-/
theorem exists_smoothedDoobFiberReplacementAvailableAtScalars_of_unitSquarePointwiseTaylorControls
    {q : ℕ} [NeZero q] {rhoPrime delta C₃ c₀ : ℝ}
    (hrhoPrime_pos : 0 < rhoPrime)
    (hrhoPrime_lt : rhoPrime < 1)
    (hdelta_pos : 0 < delta)
    (hdelta_lt : delta < 1 / 2)
    (hcontrols :
      RegularizedBorellUnitSquarePointwiseTaylorConcavityControls
        rhoPrime delta C₃ c₀) :
    ∃ C : ℝ,
      0 < C ∧
        SmoothedDoobFiberReplacementAvailableAtScalars
          q rhoPrime delta C := by
  rcases exists_borellJRegularizedMixedXY_upperBound
      (ρ := rhoPrime) (δ := delta) hdelta_pos hdelta_lt with
    ⟨Cxy, hCxy, hCxy_bound⟩
  let C : ℝ := oneCoordinateReplacementConstant C₃ (q : ℝ) c₀ (Cxy * rhoPrime)
  refine ⟨C, ?_, ?_⟩
  · exact oneCoordinateReplacementConstant_pos_of_C3_K_pos
      hcontrols.C3_pos (by exact_mod_cast Nat.pos_of_neZero q)
  · intro rho eps params hparamsRho hparamsDelta hparamsC R _instR π f g hf0 hf1 hg0 hg1
    let gπ : LongCodeRealFunc q R :=
      longCodePermuteRealFunc (q := q) (R := R) π g
    let F : LongCodeRealFunc q R :=
      longCodeNoise (q := q) (R := R) params.lam f
    let G : LongCodeRealFunc q R :=
      longCodeNoise (q := q) (R := R) params.lam gπ
    have hgπ0 : ∀ x : LongCodePoint q R, 0 ≤ gπ x := by
      simpa [gπ] using
        longCodePermuteRealFunc_nonneg (q := q) (R := R) π g hg0
    have hgπ1 : ∀ x : LongCodePoint q R, gπ x ≤ 1 := by
      simpa [gπ] using
        longCodePermuteRealFunc_le_one (q := q) (R := R) π g hg1
    have hFmem : ∀ x : LongCodePoint q R, F x ∈ Set.Icc (0 : ℝ) 1 := by
      intro x
      exact longCodeNoise_mem_unitInterval_of_unitInterval
        (q := q) (R := R) params.lam_unit.1 params.lam_unit.2
        hf0 hf1 x
    have hGmem : ∀ x : LongCodePoint q R, G x ∈ Set.Icc (0 : ℝ) 1 := by
      intro x
      exact longCodeNoise_mem_unitInterval_of_unitInterval
        (q := q) (R := R) params.lam_unit.1 params.lam_unit.2
        hgπ0 hgπ1 x
    have hlocal :
        ∀ k : ℕ, k < R →
          ∀ xy : LongCodePoint q R × LongCodePoint q R,
            RegularizedBorellLocalPointwiseTaylorConcavityControls
              params.rhoPrime params.delta C₃ c₀
              (longCodeDoobFiberBase (q := q) (R := R) k F xy.1)
              (longCodeDoobFiberBase (q := q) (R := R) k G xy.2) := by
      intro k hk xy
      have hx :
          longCodeDoobFiberBase (q := q) (R := R) k F xy.1
            ∈ Set.Icc (0 : ℝ) 1 :=
        longCodeDoobReveal_mem_Icc
          (q := q) (R := R) k F hFmem xy.1
      have hy :
          longCodeDoobFiberBase (q := q) (R := R) k G xy.2
            ∈ Set.Icc (0 : ℝ) 1 :=
        longCodeDoobReveal_mem_Icc
          (q := q) (R := R) k G hGmem xy.2
      simpa [hparamsRho, hparamsDelta] using
        hcontrols.controls
          (longCodeDoobFiberBase (q := q) (R := R) k F xy.1)
          (longCodeDoobFiberBase (q := q) (R := R) k G xy.2)
          hx hy
    exact
      longCodeDoobFiberReplacementStep_of_uniformBorellPointwiseTaylorControls
        (q := q) (R := R) (ρ := params.rhoPrime)
        (δ := params.delta) (C := params.C)
        (C₃ := C₃) (c₀ := c₀) (Cxy := Cxy)
        params.rhoPrime_unit
        (by rwa [hparamsRho])
        (by rwa [hparamsRho])
        (by rwa [hparamsDelta])
        (by rwa [hparamsDelta])
        (le_of_lt hcontrols.C3_pos) hcontrols.c0_pos hCxy
        (by
          rw [hparamsC, hparamsRho])
        (by
          intro x y hx hy
          simpa [hparamsRho, hparamsDelta] using hCxy_bound x y hx hy)
        F G hFmem hGmem hlocal

/--
Adaptive core availability from the two remaining selected-scalar analytic
inputs: fiber replacement and the dimension-free smoothed variance-profile
estimate.
-/
theorem smoothedDoobNoCommonCoreAvailableAtScalars_of_fiberAndVarianceProfile
    {q : ℕ} [NeZero q] {rhoPrime lam delta C H varianceH : ℝ}
    (hvarianceH : 0 ≤ varianceH)
    (hH : (q : ℝ) * varianceH ≤ H)
    (fiberAvailable :
      SmoothedDoobFiberReplacementAvailableAtScalars q rhoPrime delta C)
    (varianceAvailable :
      SmoothedDoobUniformVarianceProfileBound q lam varianceH) :
    SmoothedDoobNoCommonCoreAvailableAtScalars
      q rhoPrime lam delta C H := by
  intro rho eps params hparamsRho hparamsLam hparamsDelta hparamsC hparamsH
  have hHparams : (q : ℝ) * varianceH ≤ params.H := by
    rwa [hparamsH]
  have hvariance :
      SmoothedDoobNoCommonVarianceProfileAvailability params varianceH :=
    smoothedDoobNoCommonVarianceProfileAvailability_of_uniformVarianceProfile
      (params := params) hvarianceH
      (fiberAvailable params hparamsRho hparamsDelta hparamsC)
      (by
        intro R _instR f hf0 hf1 k hk
        have hmain := varianceAvailable (R := R) f hf0 hf1 k hk
        simpa [hparamsLam] using hmain)
  exact smoothedDoobNoCommonCoreAvailability_of_varianceProfile
    hvariance hHparams

/--
Paper-faithful smoothed Doob existence theorem with adaptive analytic
constants.

For each requested error, the scalar proof first chooses the smoothing
decomposition and regularization scale.  The analytic input then supplies
constants `C` and `H` for those scalars; only after that do we choose the
no-common threshold and high-degree tail cutoff.  This avoids the stronger
and generally unnecessary requirement that one fixed `C` work uniformly over
all regularization scales.
-/
theorem smoothedDoobNoCommonExists_of_coreAvailableAtSelectedScalars
    {q : ℕ} [NeZero q] {rho : ℝ}
    (hq : 2 ≤ q)
    (hrho : 0 < rho ∧ rho < 1)
    (coreAvailable :
      ∀ {rhoPrime lam delta : ℝ},
        (0 < rhoPrime ∧ rhoPrime < 1) →
        (0 ≤ lam ∧ lam ≤ 1) →
        0 < delta →
        delta < 1 / 2 →
          ∃ C H : ℝ,
            0 < C ∧ 0 < H ∧
              SmoothedDoobNoCommonCoreAvailableAtScalars
                q rhoPrime lam delta C H) :
    SmoothedDoobNoCommonExistsQary q rho := by
  intro eps heps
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
  have hlam_unit : 0 ≤ lam ∧ lam ≤ 1 :=
    ⟨le_of_lt hlam_pos, le_of_lt hlam_lt⟩
  rcases Gaussian.exists_borellJ_coord_modulus_unitSquare
      (ρ := rhoPrime) hrhoPrime_mem hepsMod_pos with
    ⟨eta, heta_pos, heta_half, hmod_eta⟩
  let delta : ℝ := min eta (min (eps / (12 * (q : ℝ))) (1 / 4 : ℝ))
  have hdelta_pos : 0 < delta := by
    dsimp [delta]
    exact lt_min heta_pos (lt_min (by positivity) (by norm_num))
  have hdelta_eta : delta ≤ eta := by
    dsimp [delta]
    exact min_le_left _ _
  have hdelta_cap : delta ≤ eps / (12 * (q : ℝ)) := by
    dsimp [delta]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hdelta_lt_half : delta < 1 / 2 := by
    have hdelta_quarter : delta ≤ (1 / 4 : ℝ) := by
      dsimp [delta]
      exact le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  have hdelta_half : delta ≤ 1 / 2 := le_of_lt hdelta_lt_half
  rcases coreAvailable hrhoPrime_mem hlam_unit hdelta_pos hdelta_lt_half with
    ⟨C, H, hC, hH, hcoreScalars⟩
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
      lam_unit := hlam_unit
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
  have hcore : SmoothedDoobNoCommonCoreAvailability params :=
    hcoreScalars params rfl rfl rfl rfl rfl
  refine ⟨params, d, htau_pos, ?_⟩
  exact smoothedDoobNoCommonAvailability_of_core hcore (by
    intro R _instR
    exact htailBudget R)

/--
Final selected-scalar no-common theorem from the two real analytic packages
left in the Doob tail-profile route.

For each chosen smoothing/regularization triple, it is enough to prove:

* compact unit-square pointwise Taylor/concavity/mixed controls for
  `J_{rhoPrime,delta}`;
* the dimension-free smoothed Doob variance-profile estimate for `lam`.

The theorem then chooses the replacement constant, fourth-moment constant,
threshold, tail cutoff, and degree cutoff internally.
-/
theorem smoothedDoobNoCommonExists_of_unitSquarePointwiseControls_andVarianceProfile
    {q : ℕ} [NeZero q] {rho : ℝ}
    (hq : 2 ≤ q)
    (hrho : 0 < rho ∧ rho < 1)
    (analytic :
      ∀ {rhoPrime lam delta : ℝ},
        (0 < rhoPrime ∧ rhoPrime < 1) →
        (0 ≤ lam ∧ lam ≤ 1) →
        0 < delta →
        delta < 1 / 2 →
          ∃ C₃ c₀ H varianceH : ℝ,
            0 < H ∧
              0 ≤ varianceH ∧
              (q : ℝ) * varianceH ≤ H ∧
              RegularizedBorellUnitSquarePointwiseTaylorConcavityControls
                rhoPrime delta C₃ c₀ ∧
              SmoothedDoobUniformVarianceProfileBound q lam varianceH) :
    SmoothedDoobNoCommonExistsQary q rho := by
  exact
    smoothedDoobNoCommonExists_of_coreAvailableAtSelectedScalars
      (q := q) (rho := rho) hq hrho
      (by
        intro rhoPrime lam delta hrhoPrime hlam hdelta_pos hdelta_lt
        rcases analytic hrhoPrime hlam hdelta_pos hdelta_lt with
          ⟨C₃, c₀, H, varianceH, hHpos, hvarianceH, hHbound,
            hpointwise, hvariance⟩
        rcases
          exists_smoothedDoobFiberReplacementAvailableAtScalars_of_unitSquarePointwiseTaylorControls
            (q := q) (rhoPrime := rhoPrime) (delta := delta)
            (C₃ := C₃) (c₀ := c₀)
            hrhoPrime.1 hrhoPrime.2 hdelta_pos hdelta_lt hpointwise with
          ⟨C, hCpos, hfiber⟩
        refine ⟨C, H, hCpos, hHpos, ?_⟩
        exact
          smoothedDoobNoCommonCoreAvailableAtScalars_of_fiberAndVarianceProfile
            (q := q) (rhoPrime := rhoPrime) (lam := lam)
            (delta := delta) (C := C) (H := H)
            (varianceH := varianceH)
            hvarianceH hHbound hfiber hvariance)

end

end UniqueGames.ConstantRegime
