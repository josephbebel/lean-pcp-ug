import UniqueGames.ConstantRegime.InfluenceList.Doob.Existence
import UniqueGames.ConstantRegime.InfluenceList.Doob.FourthMoment

/-!
# UniqueGames.ConstantRegime.InfluenceList.Doob.VarianceAvailability

Variance-profile form of the smoothed Doob no-common availability.

The one-coordinate replacement theorem ultimately needs fourth moments of the
Doob fiber increments.  Those fourth moments are not the right primitive
remaining theorem: the finite q-ary fiber estimate reduces them to an `L²/L¹`
bound for the conditional variance profile.  This file packages that reduction
so the remaining analytic work can focus on the genuine product-space
variance-profile estimate.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/--
Core Doob availability with the fourth-moment fields replaced by product-space
variance-profile bounds.

The scalar `varianceH` is the constant in
`varianceSecondMoment ≤ varianceH * varianceAvg^2`.  The finite q-ary fiber
estimate later multiplies this by `q` to produce the fourth-moment constant.
-/
structure SmoothedDoobNoCommonVarianceProfileAvailability
    {q : ℕ} [NeZero q] {rho eps : ℝ}
    (params : SmoothedDoobNoCommonScalars q rho eps)
    (varianceH : ℝ) : Prop where
  varianceH_nonneg : 0 ≤ varianceH
  fiber :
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
  leftVarianceProfile :
    ∀ {R : ℕ} [NeZero R],
      ∀ (f : LongCodeRealFunc q R),
        (∀ x : LongCodePoint q R, 0 ≤ f x) →
        (∀ x : LongCodePoint q R, f x ≤ 1) →
        ∀ k : ℕ, ∀ hk : k < R,
          longCodeDoobLeftFiberVarianceSecondMoment
            (q := q) (R := R) params.rhoPrime params.rhoPrime_unit k hk
            (longCodeNoise (q := q) (R := R) params.lam f) ≤
              varianceH *
                (longCodeDoobLeftFiberVarianceAvgOfNat
                  (q := q) (R := R) params.rhoPrime params.rhoPrime_unit
                  (longCodeNoise (q := q) (R := R) params.lam f) k) ^
                  (2 : ℕ)
  rightVarianceProfile :
    ∀ {R : ℕ} [NeZero R],
      ∀ (π : Equiv.Perm (Fin R))
        (g : LongCodeRealFunc q R),
        (∀ x : LongCodePoint q R, 0 ≤ g x) →
        (∀ x : LongCodePoint q R, g x ≤ 1) →
        ∀ k : ℕ, ∀ hk : k < R,
          longCodeDoobRightFiberVarianceSecondMoment
            (q := q) (R := R) params.rhoPrime params.rhoPrime_unit k hk
            (longCodeNoise (q := q) (R := R) params.lam
              (longCodePermuteRealFunc (q := q) (R := R) π g)) ≤
              varianceH *
                (longCodeDoobRightFiberVarianceAvgOfNat
                  (q := q) (R := R) params.rhoPrime params.rhoPrime_unit
                  (longCodeNoise (q := q) (R := R) params.lam
                    (longCodePermuteRealFunc (q := q) (R := R) π g)) k) ^
                  (2 : ℕ)

/-- Uniform `L²` size of the conditional-variance profile on one reveal chain. -/
def longCodeDoobFiberVarianceUniformSecondMoment
    {q R : ℕ} [NeZero q] (k : ℕ) (hk : k < R)
    (F : LongCodeRealFunc q R) : ℝ :=
  Probability.avg (fun x : LongCodePoint q R =>
    (longCodeDoobFiberVariance (q := q) (R := R) k hk F x) ^ (2 : ℕ))

/-- Left pair-space variance second moment is the uniform reveal-chain profile. -/
theorem longCodeDoobLeftFiberVarianceSecondMoment_eq_uniform
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (hk : k < R) (F : LongCodeRealFunc q R) :
    longCodeDoobLeftFiberVarianceSecondMoment
        (q := q) (R := R) ρ hρ k hk F
      =
    longCodeDoobFiberVarianceUniformSecondMoment
      (q := q) (R := R) k hk F := by
  let v : LongCodeRealFunc q R :=
    fun x : LongCodePoint q R =>
      longCodeDoobFiberVariance (q := q) (R := R) k hk F x
  calc
    longCodeDoobLeftFiberVarianceSecondMoment
        (q := q) (R := R) ρ hρ k hk F
        =
      (longCodeNoisePairMass (q := q) (R := R) ρ hρ).leftSecondMoment v := by
        rfl
    _ =
      longCodeMean (fun x : LongCodePoint q R => v x ^ (2 : ℕ)) :=
        longCodeNoisePairMass_leftSecondMoment_eq_mean_sq
          (q := q) (R := R) hρ v
    _ =
      longCodeDoobFiberVarianceUniformSecondMoment
        (q := q) (R := R) k hk F := by
        rfl

/-- Right pair-space variance second moment is the same uniform reveal-chain profile. -/
theorem longCodeDoobRightFiberVarianceSecondMoment_eq_uniform
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (hk : k < R) (G : LongCodeRealFunc q R) :
    longCodeDoobRightFiberVarianceSecondMoment
        (q := q) (R := R) ρ hρ k hk G
      =
    longCodeDoobFiberVarianceUniformSecondMoment
      (q := q) (R := R) k hk G := by
  let v : LongCodeRealFunc q R :=
    fun y : LongCodePoint q R =>
      longCodeDoobFiberVariance (q := q) (R := R) k hk G y
  calc
    longCodeDoobRightFiberVarianceSecondMoment
        (q := q) (R := R) ρ hρ k hk G
        =
      (longCodeNoisePairMass (q := q) (R := R) ρ hρ).rightSecondMoment v := by
        rfl
    _ =
      longCodeMean (fun y : LongCodePoint q R => v y ^ (2 : ℕ)) :=
        longCodeNoisePairMass_rightSecondMoment_eq_mean_sq
          (q := q) (R := R) hρ v
    _ =
      longCodeDoobFiberVarianceUniformSecondMoment
        (q := q) (R := R) k hk G := by
        rfl

/--
Single-chain variance-profile estimate used by the older conditional smoothed
Doob route.

This full `L²/L¹` profile form is now known to be too strong for the final
paper route: bounded product-profile examples already have unbounded
dimension-dependent ratio.  Keep this definition only as a conditional/legacy
surface while the real endpoint is refactored to a bounded-degree/tail-aware
Doob error estimate.
-/
def SmoothedDoobUniformVarianceProfileBound
    (q : ℕ) [NeZero q] (lam varianceH : ℝ) : Prop :=
  ∀ {R : ℕ} [NeZero R],
    ∀ (f : LongCodeRealFunc q R),
      (∀ x : LongCodePoint q R, 0 ≤ f x) →
      (∀ x : LongCodePoint q R, f x ≤ 1) →
      ∀ k : ℕ, ∀ hk : k < R,
      longCodeDoobFiberVarianceUniformSecondMoment
          (q := q) (R := R) k hk
          (longCodeNoise (q := q) (R := R) lam f)
        ≤
      varianceH *
        (longCodeDoobFiberVarianceUniformAvgOfNat
          (q := q) (R := R)
          (longCodeNoise (q := q) (R := R) lam f) k) ^ (2 : ℕ)

/--
Finite-dimensional baseline for the uniform conditional-variance profile.

This is the exact product-space `L²/L¹` estimate available without
hypercontractivity.  The constant is `|LongCodePoint q R|`, so it is not the
dimension-free theorem needed for the final paper route, but it isolates the
only place where a genuine hypercontractive improvement is required.
-/
theorem longCodeDoobFiberVarianceUniformSecondMoment_le_cardPoint_mul_avgOfNat_sq
    {q R : ℕ} [NeZero q] (F : LongCodeRealFunc q R)
    (k : ℕ) (hk : k < R) :
    longCodeDoobFiberVarianceUniformSecondMoment
        (q := q) (R := R) k hk F
      ≤
    (Fintype.card (LongCodePoint q R) : ℝ) *
      (longCodeDoobFiberVarianceUniformAvgOfNat
        (q := q) (R := R) F k) ^ (2 : ℕ) := by
  let v : LongCodeRealFunc q R :=
    fun x : LongCodePoint q R =>
      longCodeDoobFiberVariance (q := q) (R := R) k hk F x
  have hv_nonneg : ∀ x : LongCodePoint q R, 0 ≤ v x := by
    intro x
    exact Probability.avg_nonneg fun a : LongCodeValue q =>
      sq_nonneg
        (longCodeDoobFiberIncrement (q := q) (R := R) k hk F x a)
  have hbase :=
    avg_sq_le_card_mul_avg_sq_of_nonneg
      (Ω := LongCodePoint q R) v hv_nonneg
  simpa [longCodeDoobFiberVarianceUniformSecondMoment,
    longCodeDoobFiberVarianceUniformAvgOfNat, hk, v]
    using hbase

/--
Uniform fiber-replacement availability for scalar packages whose replacement
constant is a fixed `C`.

This is one of the two remaining analytic inputs in the Doob tail-profile route.
-/
def SmoothedDoobFiberReplacementAvailableForConstant
    (q : ℕ) [NeZero q] (rho C : ℝ) : Prop :=
  ∀ {eps : ℝ} (params : SmoothedDoobNoCommonScalars q rho eps),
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
Uniform smoothed variance-profile availability along the scalar packages
selected by the Doob route.

This is the second remaining analytic input in the Doob tail-profile route.
-/
def SmoothedDoobUniformVarianceProfileAvailableAlongParams
    (q : ℕ) [NeZero q] (rho varianceH : ℝ) : Prop :=
  ∀ {eps : ℝ} (params : SmoothedDoobNoCommonScalars q rho eps),
    SmoothedDoobUniformVarianceProfileBound q params.lam varianceH

/--
Uniform reveal-chain variance control supplies the left/right pair-space
variance-profile fields.
-/
theorem smoothedDoobNoCommonVarianceProfileAvailability_of_uniformVarianceProfile
    {q : ℕ} [NeZero q] {rho eps varianceH : ℝ}
    {params : SmoothedDoobNoCommonScalars q rho eps}
    (hvarianceH : 0 ≤ varianceH)
    (fiber :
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
                (longCodePermuteRealFunc (q := q) (R := R) π g)))
    (hprofile :
      SmoothedDoobUniformVarianceProfileBound q params.lam varianceH) :
    SmoothedDoobNoCommonVarianceProfileAvailability params varianceH where
  varianceH_nonneg := hvarianceH
  fiber := fiber
  leftVarianceProfile := by
    intro R _instR f hf0 hf1 k hk
    let F : LongCodeRealFunc q R := longCodeNoise (q := q) (R := R) params.lam f
    have hmain := hprofile (R := R) f hf0 hf1 k hk
    simpa [F, longCodeDoobLeftFiberVarianceSecondMoment_eq_uniform,
      longCodeDoobLeftFiberVarianceAvgOfNat, longCodeDoobFiberVarianceUniformAvgOfNat,
      hk, longCodeDoobLeftFiberVarianceAvg_eq_uniform]
      using hmain
  rightVarianceProfile := by
    intro R _instR π g hg0 hg1 k hk
    let gπ : LongCodeRealFunc q R :=
      longCodePermuteRealFunc (q := q) (R := R) π g
    let G : LongCodeRealFunc q R :=
      longCodeNoise (q := q) (R := R) params.lam gπ
    have hgπ0 : ∀ x : LongCodePoint q R, 0 ≤ gπ x := by
      simpa [gπ] using
        longCodePermuteRealFunc_nonneg (q := q) (R := R) π g hg0
    have hgπ1 : ∀ x : LongCodePoint q R, gπ x ≤ 1 := by
      simpa [gπ] using
        longCodePermuteRealFunc_le_one (q := q) (R := R) π g hg1
    have hmain := hprofile (R := R) gπ hgπ0 hgπ1 k hk
    simpa [G, longCodeDoobRightFiberVarianceSecondMoment_eq_uniform,
      longCodeDoobRightFiberVarianceAvgOfNat, longCodeDoobFiberVarianceUniformAvgOfNat,
      gπ, hk, longCodeDoobRightFiberVarianceAvg_eq_uniform]
      using hmain

/--
Variance-profile availability implies the core Doob availability once the
fourth-moment scalar `params.H` dominates the finite q-ary fiber loss.
-/
theorem smoothedDoobNoCommonCoreAvailability_of_varianceProfile
    {q : ℕ} [NeZero q] {rho eps varianceH : ℝ}
    {params : SmoothedDoobNoCommonScalars q rho eps}
    (availability :
      SmoothedDoobNoCommonVarianceProfileAvailability params varianceH)
    (hH : (q : ℝ) * varianceH ≤ params.H) :
    SmoothedDoobNoCommonCoreAvailability params where
  fiber := availability.fiber
  leftFourth := by
    intro R _instR f hf0 hf1 k hk
    let F : LongCodeRealFunc q R := longCodeNoise (q := q) (R := R) params.lam f
    let α : ℝ :=
      longCodeDoobLeftFiberVarianceAvgOfNat
        (q := q) (R := R) params.rhoPrime params.rhoPrime_unit F k
    have hfourth :
        longCodeDoobLeftFiberIncrementFourthMoment
            (q := q) (R := R) params.rhoPrime params.rhoPrime_unit k hk F
          ≤
        (q : ℝ) *
          longCodeDoobLeftFiberVarianceSecondMoment
            (q := q) (R := R) params.rhoPrime params.rhoPrime_unit k hk F :=
      longCodeDoobLeftFiberIncrementFourthMoment_le_q_mul_varianceSecondMoment
        (q := q) (R := R) params.rhoPrime_unit k hk F
    have hprofile :
        longCodeDoobLeftFiberVarianceSecondMoment
            (q := q) (R := R) params.rhoPrime params.rhoPrime_unit k hk F
          ≤ varianceH * α ^ (2 : ℕ) := by
      simpa [F, α] using
        availability.leftVarianceProfile f hf0 hf1 k hk
    have hscaled :
        (q : ℝ) *
            longCodeDoobLeftFiberVarianceSecondMoment
              (q := q) (R := R) params.rhoPrime params.rhoPrime_unit k hk F
          ≤ ((q : ℝ) * varianceH) * α ^ (2 : ℕ) := by
      calc
        (q : ℝ) *
            longCodeDoobLeftFiberVarianceSecondMoment
              (q := q) (R := R) params.rhoPrime params.rhoPrime_unit k hk F
            ≤ (q : ℝ) * (varianceH * α ^ (2 : ℕ)) :=
              mul_le_mul_of_nonneg_left hprofile (by positivity)
        _ = ((q : ℝ) * varianceH) * α ^ (2 : ℕ) := by ring
    have htarget :
        ((q : ℝ) * varianceH) * α ^ (2 : ℕ)
          ≤ params.H * α ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_right hH (sq_nonneg α)
    exact hfourth.trans (hscaled.trans (by simpa [F, α] using htarget))
  rightFourth := by
    intro R _instR π g hg0 hg1 k hk
    let G : LongCodeRealFunc q R :=
      longCodeNoise (q := q) (R := R) params.lam
        (longCodePermuteRealFunc (q := q) (R := R) π g)
    let β : ℝ :=
      longCodeDoobRightFiberVarianceAvgOfNat
        (q := q) (R := R) params.rhoPrime params.rhoPrime_unit G k
    have hfourth :
        longCodeDoobRightFiberIncrementFourthMoment
            (q := q) (R := R) params.rhoPrime params.rhoPrime_unit k hk G
          ≤
        (q : ℝ) *
          longCodeDoobRightFiberVarianceSecondMoment
            (q := q) (R := R) params.rhoPrime params.rhoPrime_unit k hk G :=
      longCodeDoobRightFiberIncrementFourthMoment_le_q_mul_varianceSecondMoment
        (q := q) (R := R) params.rhoPrime_unit k hk G
    have hprofile :
        longCodeDoobRightFiberVarianceSecondMoment
            (q := q) (R := R) params.rhoPrime params.rhoPrime_unit k hk G
          ≤ varianceH * β ^ (2 : ℕ) := by
      simpa [G, β] using
        availability.rightVarianceProfile π g hg0 hg1 k hk
    have hscaled :
        (q : ℝ) *
            longCodeDoobRightFiberVarianceSecondMoment
              (q := q) (R := R) params.rhoPrime params.rhoPrime_unit k hk G
          ≤ ((q : ℝ) * varianceH) * β ^ (2 : ℕ) := by
      calc
        (q : ℝ) *
            longCodeDoobRightFiberVarianceSecondMoment
              (q := q) (R := R) params.rhoPrime params.rhoPrime_unit k hk G
            ≤ (q : ℝ) * (varianceH * β ^ (2 : ℕ)) :=
              mul_le_mul_of_nonneg_left hprofile (by positivity)
        _ = ((q : ℝ) * varianceH) * β ^ (2 : ℕ) := by ring
    have htarget :
        ((q : ℝ) * varianceH) * β ^ (2 : ℕ)
          ≤ params.H * β ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_right hH (sq_nonneg β)
    exact hfourth.trans (hscaled.trans (by simpa [G, β] using htarget))

/--
The two genuine analytic inputs, fiber replacement and smoothed variance-profile
control, imply the core Doob availability for fixed constants.

The scalar equality hypotheses let this theorem interface directly with
`exists_smoothedDoobNoCommonScalars_and_tailBudget`, where `params.C = C` and
`params.H = H` are chosen explicitly.
-/
theorem smoothedDoobNoCommonCoreAvailableForConstants_of_fiberAndVarianceProfile
    {q : ℕ} [NeZero q] {rho C H varianceH : ℝ}
    (hvarianceH : 0 ≤ varianceH)
    (hH : (q : ℝ) * varianceH ≤ H)
    (fiberAvailable :
      SmoothedDoobFiberReplacementAvailableForConstant q rho C)
    (varianceAvailable :
      SmoothedDoobUniformVarianceProfileAvailableAlongParams q rho varianceH) :
    SmoothedDoobNoCommonCoreAvailableForConstants q rho C H := by
  intro eps params hparamsC hparamsH
  have hHparams : (q : ℝ) * varianceH ≤ params.H := by
    rwa [hparamsH]
  have hvarianceAvailability :
      SmoothedDoobNoCommonVarianceProfileAvailability params varianceH :=
    smoothedDoobNoCommonVarianceProfileAvailability_of_uniformVarianceProfile
      (params := params) hvarianceH
      (fiberAvailable params hparamsC)
      (varianceAvailable params)
  exact smoothedDoobNoCommonCoreAvailability_of_varianceProfile
    hvarianceAvailability hHparams

/--
Full smoothed Doob no-common existence from the two remaining analytic inputs.

This is the Doob tail-profile route after scalar choices and the high-degree
tail are removed from the hypothesis list: prove uniform fiber replacement and the
smoothed variance-profile estimate, and the existential no-common theorem
follows.
-/
theorem smoothedDoobNoCommonExists_of_fiberAndVarianceProfile
    {q : ℕ} [NeZero q] {rho C H varianceH : ℝ}
    (hq : 2 ≤ q)
    (hrho : 0 < rho ∧ rho < 1)
    (hC : 0 < C)
    (hHpos : 0 < H)
    (hvarianceH : 0 ≤ varianceH)
    (hH : (q : ℝ) * varianceH ≤ H)
    (fiberAvailable :
      SmoothedDoobFiberReplacementAvailableForConstant q rho C)
    (varianceAvailable :
      SmoothedDoobUniformVarianceProfileAvailableAlongParams q rho varianceH) :
    SmoothedDoobNoCommonExistsQary q rho := by
  exact smoothedDoobNoCommonExists_of_coreAvailableForConstants
    (q := q) (rho := rho) (C := C) (H := H)
    hq hrho hC hHpos
    (smoothedDoobNoCommonCoreAvailableForConstants_of_fiberAndVarianceProfile
      (q := q) (rho := rho) (C := C) (H := H) (varianceH := varianceH)
      hvarianceH hH fiberAvailable varianceAvailable)

end

end UniqueGames.ConstantRegime
