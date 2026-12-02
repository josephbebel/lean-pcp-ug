import UniqueGames.ConstantRegime.InfluenceList.Doob.Endpoint
import UniqueGames.ConstantRegime.InfluenceList.Doob.Parameters
import UniqueGames.ConstantRegime.InfluenceList.NoCommonExistence

/-!
# UniqueGames.ConstantRegime.InfluenceList.Doob.Existence

Existential theorem surface for the smoothed Doob/Lindeberg no-common route.

The concrete route in `LongCodeDoobNoCommon` is parameterized by scalar choices
and by the remaining analytic availability contract.  This file packages the
paper-facing form: for each local error, the route produces some degree cutoff
and influence threshold, hence the usual two-function no-common theorem and
folded verifier gap.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/--
The genuinely analytic part of `SmoothedDoobNoCommonAvailability`.

The tail cutoff is deliberately absent: it is a scalar/Fourier-tail choice
already supplied by `exists_smoothedDoobNoCommonScalars_and_tailBudget`.  What
remains here is the real theorem still needed for the Doob route: uniform
fiber replacement and dimension-free fourth-moment control.
-/
structure SmoothedDoobNoCommonCoreAvailability
    {q : ℕ} [NeZero q] {rho eps : ℝ}
    (params : SmoothedDoobNoCommonScalars q rho eps) : Prop where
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
  leftFourth :
    ∀ {R : ℕ} [NeZero R],
      ∀ (f : LongCodeRealFunc q R),
        (∀ x : LongCodePoint q R, 0 ≤ f x) →
        (∀ x : LongCodePoint q R, f x ≤ 1) →
        ∀ k : ℕ, ∀ hk : k < R,
          longCodeDoobLeftFiberIncrementFourthMoment
            (q := q) (R := R) params.rhoPrime params.rhoPrime_unit k hk
            (longCodeNoise (q := q) (R := R) params.lam f) ≤
              params.H *
                (longCodeDoobLeftFiberVarianceAvgOfNat
                  (q := q) (R := R) params.rhoPrime params.rhoPrime_unit
                  (longCodeNoise (q := q) (R := R) params.lam f) k) ^
                  (2 : ℕ)
  rightFourth :
    ∀ {R : ℕ} [NeZero R],
      ∀ (π : Equiv.Perm (Fin R))
        (g : LongCodeRealFunc q R),
        (∀ x : LongCodePoint q R, 0 ≤ g x) →
        (∀ x : LongCodePoint q R, g x ≤ 1) →
        ∀ k : ℕ, ∀ hk : k < R,
          longCodeDoobRightFiberIncrementFourthMoment
            (q := q) (R := R) params.rhoPrime params.rhoPrime_unit k hk
            (longCodeNoise (q := q) (R := R) params.lam
              (longCodePermuteRealFunc (q := q) (R := R) π g)) ≤
              params.H *
                (longCodeDoobRightFiberVarianceAvgOfNat
                  (q := q) (R := R) params.rhoPrime params.rhoPrime_unit
                  (longCodeNoise (q := q) (R := R) params.lam
                    (longCodePermuteRealFunc (q := q) (R := R) π g)) k) ^
                  (2 : ℕ)

/--
Full concrete Doob availability from the core analytic fields plus the scalar
tail cutoff chosen in `LongCodeDoobParameters`.
-/
theorem smoothedDoobNoCommonAvailability_of_core
    {q : ℕ} [NeZero q] {rho eps : ℝ}
    {params : SmoothedDoobNoCommonScalars q rho eps} {d : ℕ}
    (core : SmoothedDoobNoCommonCoreAvailability params)
    (tailBudget :
      ∀ {R : ℕ} [NeZero R],
        2 * longCodeDegreeTailBudget (params.lam ^ (2 : ℕ)) d R ≤
          params.Rtail) :
    SmoothedDoobNoCommonAvailability params d where
  fiber := core.fiber
  leftFourth := core.leftFourth
  rightFourth := core.rightFourth
  tailBudget := tailBudget

/--
Uniform core availability for scalar choices with fixed analytic constants.

The scalar theorem chooses `params.C = C` and `params.H = H`; this contract says
that those constants are strong enough to prove the real fiber and moment
fields for every such choice.
-/
def SmoothedDoobNoCommonCoreAvailableForConstants
    (q : ℕ) [NeZero q] (rho C H : ℝ) : Prop :=
  ∀ {eps : ℝ} (params : SmoothedDoobNoCommonScalars q rho eps),
    params.C = C →
    params.H = H →
      SmoothedDoobNoCommonCoreAvailability params

/--
Paper-facing availability surface for the concrete smoothed Doob route.

For every requested local error, it supplies scalar parameters and a degree
cutoff whose concrete Doob availability fields are all proved.  The threshold
used in the downstream no-common theorem is `params.tau`.
-/
def SmoothedDoobNoCommonExistsQary
    (q : ℕ) [NeZero q] (rho : ℝ) : Prop :=
  ∀ {eps : ℝ}, 0 < eps →
    ∃ params : SmoothedDoobNoCommonScalars q rho eps, ∃ d : ℕ,
      0 < params.tau ∧ SmoothedDoobNoCommonAvailability params d

/--
Scalar parameter choice plus uniform core availability gives the paper-facing
existential Doob no-common surface.  This removes the scalar/tail bookkeeping
from the remaining analytic task.
-/
theorem smoothedDoobNoCommonExists_of_coreAvailableForConstants
    {q : ℕ} [NeZero q] {rho C H : ℝ}
    (hq : 2 ≤ q)
    (hrho : 0 < rho ∧ rho < 1)
    (hC : 0 < C)
    (hH : 0 < H)
    (coreAvailable :
      SmoothedDoobNoCommonCoreAvailableForConstants q rho C H) :
    SmoothedDoobNoCommonExistsQary q rho := by
  intro eps heps
  rcases exists_smoothedDoobNoCommonScalars_and_tailBudget
      q hq hrho heps hC hH with
    ⟨params, d, hparamsC, hparamsH, htau, _hRtail, htailBudget⟩
  refine ⟨params, d, htau, ?_⟩
  exact smoothedDoobNoCommonAvailability_of_core
    (coreAvailable params hparamsC hparamsH)
    htailBudget

/--
The concrete smoothed Doob existence surface implies the standard existential
two-function no-common theorem.
-/
theorem twoFunctionNoCommonExistence_of_smoothedDoobNoCommonExists
    {q : ℕ} [NeZero q] {rho : ℝ}
    (H : SmoothedDoobNoCommonExistsQary q rho) :
    TwoFunctionNoCommonInfluenceInvarianceExistsQary q rho := by
  intro eps heps
  rcases H heps with ⟨params, d, htau, availability⟩
  refine ⟨d, params.tau, htau, ?_⟩
  exact twoFunctionNoCommon_of_smoothedDoobNoCommonScalars
    (q := q) (rho := rho) (eps := eps) params d availability

section
open Gaussian

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/--
Final folded-verifier YES/NO theorem from the concrete smoothed Doob existence
surface, with the actual Borell partition margin.
-/
theorem _root_.UniqueGames.PermutationOuter.exists_degree_threshold_gapBounds_of_smoothedDoobNoCommon_actualBorellMargin
    {q : ℕ} [NeZero q]
    {α epsLocal ν epsOut epsFinal : ℝ}
    (H :
      SmoothedDoobNoCommonExistsQary q
        (longCodeRhoOfAlpha α))
    (hq : 2 ≤ q)
    (hα : 0 < α ∧ α < 1)
    (hepsLocal_pos : 0 < epsLocal)
    (hepsLocal_lt_gap :
      epsLocal < 1 - (q : ℝ) *
        borelGamma (longCodeRhoOfAlpha α) (1 / q))
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α * (1 - 1 / q) ≤ epsFinal)
    (hν_nonneg : 0 ≤ ν)
    (hν :
      ν ≤ longCodeBorellPartitionMargin q
        (longCodeRhoOfAlpha α) epsLocal / 2) :
    0 < longCodeBorellPartitionMargin q
        (longCodeRhoOfAlpha α) epsLocal ∧
      ∃ Ldeg : ℕ, ∃ θ : ℝ,
        0 < θ ∧
          ∀ {N : ℕ},
            G.ListSound N ν →
            ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ) →
              (∃ F : G.FoldedProofFamily q,
                  1 - epsFinal ≤
                    G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F) ∧
                (∀ F : G.FoldedProofFamily q,
                  G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F
                    ≤
                  1 - longCodeBorellPartitionMargin q
                    (longCodeRhoOfAlpha α) epsLocal / 2) := by
  exact G.exists_degree_threshold_gapBounds_of_twoFunctionNoCommon_actualMargin
    (q := q) (α := α) (epsLocal := epsLocal) (ν := ν)
    (epsOut := epsOut) (epsFinal := epsFinal)
    (twoFunctionNoCommonExistence_of_smoothedDoobNoCommonExists H)
    hq hα hepsLocal_pos hepsLocal_lt_gap hOuterComplete
    hepsOut hCompleteBudget hν_nonneg hν

/--
Final folded-verifier gap from the real core Doob analytic theorem plus scalar
parameter selection.  The only analytic input here is the core fiber/fourth
moment contract; all scalar choices and tail budgets are internal.
-/
theorem _root_.UniqueGames.PermutationOuter.exists_degree_threshold_gapBounds_of_smoothedDoobNoCommonCore_actualBorellMargin
    {q : ℕ} [NeZero q]
    {α epsLocal ν epsOut epsFinal C H : ℝ}
    (coreAvailable :
      SmoothedDoobNoCommonCoreAvailableForConstants q
        (longCodeRhoOfAlpha α) C H)
    (hq : 2 ≤ q)
    (hα : 0 < α ∧ α < 1)
    (hC : 0 < C)
    (hH : 0 < H)
    (hepsLocal_pos : 0 < epsLocal)
    (hepsLocal_lt_gap :
      epsLocal < 1 - (q : ℝ) *
        borelGamma (longCodeRhoOfAlpha α) (1 / q))
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α * (1 - 1 / q) ≤ epsFinal)
    (hν_nonneg : 0 ≤ ν)
    (hν :
      ν ≤ longCodeBorellPartitionMargin q
        (longCodeRhoOfAlpha α) epsLocal / 2) :
    0 < longCodeBorellPartitionMargin q
        (longCodeRhoOfAlpha α) epsLocal ∧
      ∃ Ldeg : ℕ, ∃ θ : ℝ,
        0 < θ ∧
          ∀ {N : ℕ},
            G.ListSound N ν →
            ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ) →
              (∃ F : G.FoldedProofFamily q,
                  1 - epsFinal ≤
                    G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F) ∧
                (∀ F : G.FoldedProofFamily q,
                  G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F
                    ≤
                  1 - longCodeBorellPartitionMargin q
                    (longCodeRhoOfAlpha α) epsLocal / 2) := by
  have hrho := longCodeRhoOfAlpha_pos_lt_one hα
  exact G.exists_degree_threshold_gapBounds_of_smoothedDoobNoCommon_actualBorellMargin
    (q := q) (α := α) (epsLocal := epsLocal) (ν := ν)
    (epsOut := epsOut) (epsFinal := epsFinal)
    (smoothedDoobNoCommonExists_of_coreAvailableForConstants
      (q := q) (rho := longCodeRhoOfAlpha α) (C := C) (H := H)
      hq hrho hC hH coreAvailable)
    hq hα hepsLocal_pos hepsLocal_lt_gap hOuterComplete
    hepsOut hCompleteBudget hν_nonneg hν

end

end

end UniqueGames.ConstantRegime
