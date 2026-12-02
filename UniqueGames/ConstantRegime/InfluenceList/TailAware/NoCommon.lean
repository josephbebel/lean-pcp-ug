import UniqueGames.InfluenceList.Benchmark
import UniqueGames.ConstantRegime.InfluenceList.Borell.RhoComparison
import UniqueGames.ConstantRegime.InfluenceList.TailAware.MixedThird
import UniqueGames.ConstantRegime.InfluenceList.TailAware.ParameterChoice
import Gaussian.Borell.J.RegularizedContinuity

/-!
# Tail-aware smoothed Doob no-common theorem

This is the corrected replacement for the legacy smoothed Doob availability
surface that required fourth-moment control of the full Doob increments.  The
new surface uses:

* a one-coordinate mixed-third replacement theorem;
* a local mixed-third-to-low/high split estimate;
* the exact last-support Fourier tail budget `2 * lambda^(2(d+1))`.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

open scoped BigOperators

noncomputable section

/-- Scalar choices for the corrected tail-aware smoothed Doob no-common route. -/
structure TailAwareDoobNoCommonScalars
    (q : ℕ) [NeZero q] (rho eps : ℝ) : Type where
  rhoPrime : ℝ
  lam : ℝ
  delta : ℝ
  C : ℝ
  K : ℝ
  tau : ℝ
  Rtail : ℝ
  epsRho : ℝ
  epsMod : ℝ
  factor : rho = rhoPrime * lam ^ (2 : ℕ)
  rhoPrime_unit : 0 ≤ rhoPrime ∧ rhoPrime ≤ 1
  rhoPrime_mem : 0 < rhoPrime ∧ rhoPrime < 1
  lam_unit : 0 ≤ lam ∧ lam ≤ 1
  delta_unit : 0 ≤ delta ∧ delta ≤ 1 / 2
  C_nonneg : 0 ≤ C
  K_nonneg : 0 ≤ K
  tau_nonneg : 0 ≤ tau
  Rtail_le_one : Rtail ≤ 1
  rho_compare :
    borelGamma rhoPrime (1 / (q : ℝ)) ≤
      borelGamma rho (1 / (q : ℝ)) + epsRho / q
  modulus :
    ∀ x' y',
      (0 ≤ x' ∧ x' ≤ 1) →
      (0 ≤ y' ∧ y' ≤ 1) →
      |x' - 1 / (q : ℝ)| ≤ delta →
      |y' - 1 / (q : ℝ)| ≤ delta →
      |borellJ x' y' rhoPrime -
          borellJ (1 / (q : ℝ)) (1 / (q : ℝ)) rhoPrime| ≤ epsMod
  budget :
    epsRho / q +
      (C * tailAwareDoobConstant K * (Real.sqrt tau + Real.sqrt Rtail) +
        (3 * delta + epsMod))
      ≤ eps / q

/--
Function-dependent availability for the corrected tail-aware Doob route.
The `mixedThird` field is the exact local analytic statement still needed to
identify the low/high Fourier split of each Doob fiber.
-/
structure TailAwareDoobNoCommonAvailability
    {q : ℕ} [NeZero q] {rho eps : ℝ}
    (params : TailAwareDoobNoCommonScalars q rho eps) (d : ℕ) : Prop where
  fiber :
    ∀ {R : ℕ} [NeZero R],
      ∀ (π : Equiv.Perm (Fin R))
        (f g : LongCodeRealFunc q R),
        (∀ x : LongCodePoint q R, 0 ≤ f x) →
        (∀ x : LongCodePoint q R, f x ≤ 1) →
        (∀ x : LongCodePoint q R, 0 ≤ g x) →
        (∀ x : LongCodePoint q R, g x ≤ 1) →
          LongCodeDoobFiberMixedThirdReplacementStep
            params.rhoPrime params.delta params.C params.rhoPrime_unit
            (longCodeNoise (q := q) (R := R) params.lam f)
            (longCodeNoise (q := q) (R := R) params.lam
              (longCodePermuteRealFunc (q := q) (R := R) π g))
  mixedThird :
    ∀ {R : ℕ} [NeZero R],
      ∀ (π : Equiv.Perm (Fin R))
        (f g : LongCodeRealFunc q R),
        (∀ x : LongCodePoint q R, 0 ≤ f x) →
        (∀ x : LongCodePoint q R, f x ≤ 1) →
        (∀ x : LongCodePoint q R, 0 ≤ g x) →
        (∀ x : LongCodePoint q R, g x ≤ 1) →
        ∀ k : ℕ, ∀ hk : k < R,
          (longCodeNoisePairMass
              (q := q) (R := R) params.rhoPrime params.rhoPrime_unit).avg
              (fun xy : LongCodePoint q R × LongCodePoint q R =>
                longCodeDoobFiberMixedThirdMoment
                  (q := q) (R := R) params.rhoPrime params.rhoPrime_unit k hk
                  (longCodeNoise (q := q) (R := R) params.lam f)
                  (longCodeNoise (q := q) (R := R) params.lam
                    (longCodePermuteRealFunc (q := q) (R := R) π g)) xy)
            ≤
          tailAwareDoobMixedScale params.K
            (longCodeLowDegreeLastCoordProfileNat
              (q := q) (R := R) (params.lam ^ (2 : ℕ)) d f k)
            (longCodeLowDegreeLastCoordProfileNat
              (q := q) (R := R) (params.lam ^ (2 : ℕ)) d
              (longCodePermuteRealFunc (q := q) (R := R) π g) k)
            (longCodeHighDegreeLastCoordTailProfileNat
              (q := q) (R := R) (params.lam ^ (2 : ℕ)) d f k)
            (longCodeHighDegreeLastCoordTailProfileNat
              (q := q) (R := R) (params.lam ^ (2 : ℕ)) d
              (longCodePermuteRealFunc (q := q) (R := R) π g) k)
  tailBudget :
    2 * (params.lam ^ (2 : ℕ)) ^ (d + 1) ≤ params.Rtail

/-- Scalar parameter selection for the corrected exact-tail route. -/
theorem exists_tailAwareDoobNoCommonScalars_and_exactTailBudget
    (q : ℕ) [NeZero q] {rho eps C K : ℝ}
    (hq : 2 ≤ q)
    (hrho : 0 < rho ∧ rho < 1)
    (heps : 0 < eps)
    (hC : 0 < C) (hK : 0 ≤ K) :
    ∃ params : TailAwareDoobNoCommonScalars q rho eps, ∃ d : ℕ,
      params.C = C ∧
      params.K = K ∧
      0 < params.tau ∧
      0 < params.Rtail ∧
      2 * (params.lam ^ (2 : ℕ)) ^ (d + 1) ≤ params.Rtail := by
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
  have hlam_sq_nonneg : 0 ≤ lam ^ (2 : ℕ) := by
    positivity
  have hlam_sq_lt_one : lam ^ (2 : ℕ) < 1 := by
    nlinarith [hlam_pos, hlam_lt]
  rcases exists_tau_Rtail_degree_for_tailAwareExactTensorError
      (ρ := lam ^ (2 : ℕ)) (C := C) (K := K) (ε := epsTail)
      hlam_sq_nonneg hlam_sq_lt_one hC hK hepsTail_pos with
    ⟨tau, Rtail, d, htau_pos, hRtail_pos, hRtail_le_one,
      htailBudget, htailErr⟩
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
        (C * tailAwareDoobConstant K * (Real.sqrt tau + Real.sqrt Rtail) +
          (3 * delta + epsMod))
        ≤ eps / q := by
    have htailErr' :
        C * tailAwareDoobConstant K * (Real.sqrt tau + Real.sqrt Rtail)
          ≤ eps / (4 * (q : ℝ)) := by
      simpa [epsTail] using htailErr
    have hmod_le : epsMod ≤ eps / (4 * (q : ℝ)) := by
      simp [epsMod]
    have hrho_le : epsRho / q ≤ eps / (4 * (q : ℝ)) := by
      dsimp [epsRho]
      exact le_of_eq hquarter
    have hsum :
        epsRho / q +
          (C * tailAwareDoobConstant K * (Real.sqrt tau + Real.sqrt Rtail) +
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
  let params : TailAwareDoobNoCommonScalars q rho eps :=
    { rhoPrime := rhoPrime
      lam := lam
      delta := delta
      C := C
      K := K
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
      K_nonneg := hK
      tau_nonneg := le_of_lt htau_pos
      Rtail_le_one := hRtail_le_one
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
  exact ⟨params, d, rfl, rfl, htau_pos, hRtail_pos, htailBudget⟩

/--
Concrete tail-aware smoothed Doob no-common bound for one long-code fiber pair.
-/
theorem longCodeInner_le_fiberBenchmark_of_tailAwareDoobNoCommonScalars
    {q R : ℕ} [NeZero q] {rho eps : ℝ}
    (params : TailAwareDoobNoCommonScalars q rho eps)
    (d : ℕ) (π : Equiv.Perm (Fin R))
    (f g : LongCodeRealFunc q R)
    (hf0 : ∀ x : LongCodePoint q R, 0 ≤ f x)
    (hf1 : ∀ x : LongCodePoint q R, f x ≤ 1)
    (hg0 : ∀ x : LongCodePoint q R, 0 ≤ g x)
    (hg1 : ∀ x : LongCodePoint q R, g x ≤ 1)
    (hfmean : longCodeMean f = 1 / q)
    (hgmean : longCodeMean g = 1 / q)
    (hfiber :
      LongCodeDoobFiberMixedThirdReplacementStep
        params.rhoPrime params.delta params.C params.rhoPrime_unit
        (longCodeNoise (q := q) (R := R) params.lam f)
        (longCodeNoise (q := q) (R := R) params.lam
          (longCodePermuteRealFunc (q := q) (R := R) π g)))
    (hmixed :
      ∀ k : ℕ, ∀ hk : k < R,
        (longCodeNoisePairMass
            (q := q) (R := R) params.rhoPrime params.rhoPrime_unit).avg
            (fun xy : LongCodePoint q R × LongCodePoint q R =>
              longCodeDoobFiberMixedThirdMoment
                (q := q) (R := R) params.rhoPrime params.rhoPrime_unit k hk
                (longCodeNoise (q := q) (R := R) params.lam f)
                (longCodeNoise (q := q) (R := R) params.lam
                  (longCodePermuteRealFunc (q := q) (R := R) π g)) xy)
          ≤
        tailAwareDoobMixedScale params.K
          (longCodeLowDegreeLastCoordProfileNat
            (q := q) (R := R) (params.lam ^ (2 : ℕ)) d f k)
          (longCodeLowDegreeLastCoordProfileNat
            (q := q) (R := R) (params.lam ^ (2 : ℕ)) d
              (longCodePermuteRealFunc (q := q) (R := R) π g) k)
          (longCodeHighDegreeLastCoordTailProfileNat
            (q := q) (R := R) (params.lam ^ (2 : ℕ)) d f k)
          (longCodeHighDegreeLastCoordTailProfileNat
            (q := q) (R := R) (params.lam ^ (2 : ℕ)) d
              (longCodePermuteRealFunc (q := q) (R := R) π g) k))
    (hno :
      ∀ i : Fin R,
        min
          (longCodeLowDegreeInfluence (q := q) (R := R) d f i)
          (longCodeLowDegreeInfluence (q := q) (R := R) d g (π i))
            ≤ params.tau)
    (htail_budget :
      2 * (params.lam ^ (2 : ℕ)) ^ (d + 1) ≤ params.Rtail) :
    longCodeInner (q := q) (R := R) f
        (longCodeNoise (q := q) (R := R) rho
          (longCodePermuteRealFunc (q := q) (R := R) π g))
      ≤
    longCodeBorellFiberBenchmark q rho eps := by
  let gπ : LongCodeRealFunc q R :=
    longCodePermuteRealFunc (q := q) (R := R) π g
  have hgπ0 : ∀ x : LongCodePoint q R, 0 ≤ gπ x := by
    simpa [gπ] using
      longCodePermuteRealFunc_nonneg (q := q) (R := R) π g hg0
  have hgπ1 : ∀ x : LongCodePoint q R, gπ x ≤ 1 := by
    simpa [gπ] using
      longCodePermuteRealFunc_le_one (q := q) (R := R) π g hg1
  have hnoπ :
      ∀ i : Fin R,
        min
          (longCodeLowDegreeInfluence (q := q) (R := R) d f i)
          (longCodeLowDegreeInfluence (q := q) (R := R) d gπ i)
            ≤ params.tau := by
    intro i
    simpa [gπ, longCodeLowDegreeInfluence_permute
      (q := q) (R := R) π d g i] using hno i
  have hprofileRho0 : 0 ≤ params.lam ^ (2 : ℕ) := by
    positivity
  have hprofileRho1 : params.lam ^ (2 : ℕ) ≤ 1 := by
    nlinarith [params.lam_unit.1, params.lam_unit.2]
  have herror :
      longCodeDoobMixedThirdFiberErrorSum
          (q := q) (R := R) params.rhoPrime params.rhoPrime_unit params.C
          (longCodeNoise (q := q) (R := R) params.lam f)
          (longCodeNoise (q := q) (R := R) params.lam gπ)
        ≤
      params.C * tailAwareDoobConstant params.K *
        (Real.sqrt params.tau + Real.sqrt params.Rtail) := by
    exact longCodeDoobMixedThirdFiberErrorSum_le_exactTailAwareBudget
      (q := q) (R := R) (kernelRho := params.rhoPrime)
      (C := params.C) (profileRho := params.lam ^ (2 : ℕ))
      (K := params.K) (τ := params.tau) (Rtail := params.Rtail)
      params.rhoPrime_unit hprofileRho0 hprofileRho1
      params.C_nonneg params.K_nonneg d
      (longCodeNoise (q := q) (R := R) params.lam f)
      (longCodeNoise (q := q) (R := R) params.lam gπ)
      f gπ hf0 hf1 hgπ0 hgπ1 hnoπ htail_budget
      params.Rtail_le_one
      (by simpa [gπ] using hmixed)
  have hmod :
      ∀ x' y',
        (0 ≤ x' ∧ x' ≤ 1) →
        (0 ≤ y' ∧ y' ≤ 1) →
        |x' - longCodeMean f| ≤ params.delta →
        |y' - longCodeMean g| ≤ params.delta →
        |borellJ x' y' params.rhoPrime -
            borellJ (longCodeMean f) (longCodeMean g) params.rhoPrime| ≤
          params.epsMod := by
    intro x' y' hx hy hxclose hyclose
    simpa [hfmean, hgmean] using
      params.modulus x' y' hx hy
        (by simpa [hfmean] using hxclose)
        (by simpa [hgmean] using hyclose)
  have hmain :=
    longCodeInner_le_borellJ_means_add_of_smoothedDoobFiberMixedThirdReplacement
      (q := q) (R := R) (rho := rho) (rhoPrime := params.rhoPrime)
      (lam := params.lam) (δ := params.delta) (C := params.C)
      (ε := params.epsMod)
      params.factor params.rhoPrime_unit params.rhoPrime_mem params.lam_unit
      params.delta_unit π f g hf0 hf1 hg0 hg1 hfiber hmod
  unfold longCodeBorellFiberBenchmark
  calc
    longCodeInner (q := q) (R := R) f
        (longCodeNoise (q := q) (R := R) rho
          (longCodePermuteRealFunc (q := q) (R := R) π g))
        ≤
      borellJ (longCodeMean f) (longCodeMean g) params.rhoPrime +
        longCodeDoobMixedThirdFiberErrorSum
          (q := q) (R := R) params.rhoPrime params.rhoPrime_unit params.C
          (longCodeNoise (q := q) (R := R) params.lam f)
          (longCodeNoise (q := q) (R := R) params.lam
            (longCodePermuteRealFunc (q := q) (R := R) π g)) +
        (3 * params.delta + params.epsMod) := hmain
    _ ≤
      borellJ (longCodeMean f) (longCodeMean g) params.rhoPrime +
        params.C * tailAwareDoobConstant params.K *
          (Real.sqrt params.tau + Real.sqrt params.Rtail) +
        (3 * params.delta + params.epsMod) := by
        linarith
    _ =
      borelGamma params.rhoPrime (1 / q) +
        params.C * tailAwareDoobConstant params.K *
          (Real.sqrt params.tau + Real.sqrt params.Rtail) +
        (3 * params.delta + params.epsMod) := by
        simp [hfmean, hgmean, borelGamma]
    _ ≤
      borelGamma rho (1 / q) + params.epsRho / q +
        (params.C * tailAwareDoobConstant params.K *
          (Real.sqrt params.tau + Real.sqrt params.Rtail) +
        (3 * params.delta + params.epsMod)) := by
        linarith [params.rho_compare]
    _ ≤
      borelGamma rho (1 / q) + eps / q := by
        linarith [params.budget]

/-- Tail-aware universal two-function no-common theorem. -/
theorem twoFunctionNoCommon_of_tailAwareDoobNoCommonScalars
    {q : ℕ} [NeZero q] {rho eps : ℝ}
    (params : TailAwareDoobNoCommonScalars q rho eps)
    (d : ℕ)
    (availability : TailAwareDoobNoCommonAvailability params d) :
    TwoFunctionNoCommonInfluenceInvarianceQary q rho
      (longCodeBorellFiberBenchmark q rho eps) d params.tau := by
  intro R _instR π f g hf0 hf1 hg0 hg1 hfmean hgmean hno
  exact
    longCodeInner_le_fiberBenchmark_of_tailAwareDoobNoCommonScalars
      (q := q) (R := R) (rho := rho) (eps := eps)
      params d π f g hf0 hf1 hg0 hg1 hfmean hgmean
      (availability.fiber π f g hf0 hf1 hg0 hg1)
      (availability.mixedThird π f g hf0 hf1 hg0 hg1)
      hno availability.tailBudget

end

end UniqueGames.ConstantRegime
