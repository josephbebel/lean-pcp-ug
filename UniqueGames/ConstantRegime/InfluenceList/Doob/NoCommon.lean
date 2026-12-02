import UniqueGames.InfluenceList.Benchmark
import UniqueGames.ConstantRegime.InfluenceList.Doob.MartingaleVariance

/-!
# UniqueGames.ConstantRegime.InfluenceList.Doob.NoCommon

Concrete no-common assembly for the smoothed Doob/Borell route.

The low-level Doob theorem already proves a sharp bound with explicit
regularization, smoothing, tail, and moment-profile hypotheses.  This file
packages the scalar parameter budget and turns that bound into the
paper-facing per-fiber Borell benchmark used by the q-ary no-common theorem.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

open scoped BigOperators

noncomputable section

/--
Scalar parameters for one smoothed Doob no-common application.

The data are intentionally only the real scalar choices and their arithmetic
budget.  The genuinely function-dependent hypotheses, such as the one-coordinate
replacement step and the fourth-moment profile, remain explicit in the theorem
that consumes this structure.
-/
structure SmoothedDoobNoCommonScalars
    (q : ℕ) [NeZero q] (rho eps : ℝ) : Type where
  rhoPrime : ℝ
  lam : ℝ
  delta : ℝ
  C : ℝ
  H : ℝ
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
  H_nonneg : 0 ≤ H
  tau_nonneg : 0 ≤ tau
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
      ((C * (2 * Real.sqrt H)) *
          (2 * Real.sqrt tau + 2 * Real.sqrt Rtail) +
        (3 * delta + epsMod))
      ≤ eps / q

/--
Function-dependent availability needed by the concrete Doob no-common assembly.

These are the analytic assumptions required after scalar parameter selection:
fiber replacement, left and right fourth-moment profiles for the smoothed Doob
increments, and a tail budget.
-/
structure SmoothedDoobNoCommonAvailability
    {q : ℕ} [NeZero q] {rho eps : ℝ}
    (params : SmoothedDoobNoCommonScalars q rho eps) (d : ℕ) : Prop where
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
  tailBudget :
    ∀ {R : ℕ} [NeZero R],
      2 * longCodeDegreeTailBudget (params.lam ^ (2 : ℕ)) d R ≤ params.Rtail

/--
Concrete smoothed Doob no-common bound for one long-code fiber pair.

This is the main integration step between the analytic Doob/Lindeberg theorem
and the `TwoFunctionNoCommonInfluenceInvarianceQary` surface: once the scalar
budget is chosen, the remaining hypotheses are exactly the concrete
replacement, fourth-moment, no-common, and tail-profile facts for this pair of
long-code functions.
-/
theorem longCodeInner_le_fiberBenchmark_of_smoothedDoobNoCommonScalars
    {q R : ℕ} [NeZero q] {rho eps : ℝ}
    (params : SmoothedDoobNoCommonScalars q rho eps)
    (d : ℕ) (π : Equiv.Perm (Fin R))
    (f g : LongCodeRealFunc q R)
    (hf0 : ∀ x : LongCodePoint q R, 0 ≤ f x)
    (hf1 : ∀ x : LongCodePoint q R, f x ≤ 1)
    (hg0 : ∀ x : LongCodePoint q R, 0 ≤ g x)
    (hg1 : ∀ x : LongCodePoint q R, g x ≤ 1)
    (hfmean : longCodeMean f = 1 / q)
    (hgmean : longCodeMean g = 1 / q)
    (hfiber :
      LongCodeDoobFiberReplacementStep params.rhoPrime params.delta params.C
        params.rhoPrime_unit
        (longCodeNoise (q := q) (R := R) params.lam f)
        (longCodeNoise (q := q) (R := R) params.lam
          (longCodePermuteRealFunc (q := q) (R := R) π g)))
    (hα_fourth :
      ∀ k : ℕ, ∀ hk : k < R,
        longCodeDoobLeftFiberIncrementFourthMoment
          (q := q) (R := R) params.rhoPrime params.rhoPrime_unit k hk
          (longCodeNoise (q := q) (R := R) params.lam f) ≤
            params.H *
              (longCodeDoobLeftFiberVarianceAvgOfNat
                (q := q) (R := R) params.rhoPrime params.rhoPrime_unit
                (longCodeNoise (q := q) (R := R) params.lam f) k) ^ (2 : ℕ))
    (hβ_fourth :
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
                (2 : ℕ))
    (hno :
      ∀ i : Fin R,
        min
          (longCodeLowDegreeInfluence (q := q) (R := R) d f i)
          (longCodeLowDegreeInfluence (q := q) (R := R) d g (π i))
            ≤ params.tau)
    (htail_budget :
      2 * longCodeDegreeTailBudget (params.lam ^ (2 : ℕ)) d R ≤ params.Rtail) :
    longCodeInner (q := q) (R := R) f
        (longCodeNoise (q := q) (R := R) rho
          (longCodePermuteRealFunc (q := q) (R := R) π g))
      ≤
    longCodeBorellFiberBenchmark q rho eps := by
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
    longCodeInner_le_borellJ_means_add_of_smoothedDoobFiberReplacement_noCommonTail_incrementFourthMoment
      (q := q) (R := R) (rho := rho) (rhoPrime := params.rhoPrime)
      (lam := params.lam) (δ := params.delta) (C := params.C) (H := params.H)
      (τ := params.tau) (Rtail := params.Rtail) (ε := params.epsMod)
      params.factor params.rhoPrime_unit params.rhoPrime_mem params.lam_unit
      params.delta_unit d π f g hf0 hf1 hg0 hg1 params.C_nonneg
      params.H_nonneg params.tau_nonneg
      hfiber hα_fourth hβ_fourth hno htail_budget hmod
  unfold longCodeBorellFiberBenchmark
  calc
    longCodeInner (q := q) (R := R) f
        (longCodeNoise (q := q) (R := R) rho
          (longCodePermuteRealFunc (q := q) (R := R) π g))
        ≤
      borellJ (longCodeMean f) (longCodeMean g) params.rhoPrime +
        (params.C * (2 * Real.sqrt params.H)) *
          (2 * Real.sqrt params.tau + 2 * Real.sqrt params.Rtail) +
        (3 * params.delta + params.epsMod) := hmain
    _ =
      borelGamma params.rhoPrime (1 / q) +
        (params.C * (2 * Real.sqrt params.H)) *
          (2 * Real.sqrt params.tau + 2 * Real.sqrt params.Rtail) +
        (3 * params.delta + params.epsMod) := by
        simp [hfmean, hgmean, borelGamma]
    _ ≤
      borelGamma rho (1 / q) + params.epsRho / q +
        ((params.C * (2 * Real.sqrt params.H)) *
          (2 * Real.sqrt params.tau + 2 * Real.sqrt params.Rtail) +
        (3 * params.delta + params.epsMod)) := by
        linarith [params.rho_compare]
    _ ≤
      borelGamma rho (1 / q) + eps / q := by
        linarith [params.budget]

/--
Universal version of the concrete smoothed Doob assembly.

This theorem assumes four availability requirements: fiber replacement, left
and right fourth-moment bounds, and the tail budget.  Establishing these from
compact regularized-Borell controls and a dimension-free smoothed Doob
moment-profile estimate supplies the inputs to this paper-facing no-common
theorem.
-/
theorem twoFunctionNoCommon_of_smoothedDoobNoCommonScalars
    {q : ℕ} [NeZero q] {rho eps : ℝ}
    (params : SmoothedDoobNoCommonScalars q rho eps)
    (d : ℕ)
    (availability : SmoothedDoobNoCommonAvailability params d) :
    TwoFunctionNoCommonInfluenceInvarianceQary q rho
      (longCodeBorellFiberBenchmark q rho eps) d params.tau := by
  intro R _instR π f g hf0 hf1 hg0 hg1 hfmean hgmean hno
  exact
    longCodeInner_le_fiberBenchmark_of_smoothedDoobNoCommonScalars
      (q := q) (R := R) (rho := rho) (eps := eps)
      params d π f g hf0 hf1 hg0 hg1 hfmean hgmean
      (availability.fiber π f g hf0 hf1 hg0 hg1)
      (availability.leftFourth f hf0 hf1)
      (availability.rightFourth π g hg0 hg1)
      hno availability.tailBudget

section

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/--
One-shot folded q-ary long-code soundness from the concrete smoothed Doob
no-common assembly.

This is the direct endpoint once the analytic availability requirements are established:
the scalar parameters and Doob availability imply the two-function no-common
theorem, which is then averaged through the existing outer list-soundness layer.
-/
theorem _root_.UniqueGames.PermutationOuter.foldedQaryLongCodeSoundness_of_smoothedDoobNoCommonScalars
    {q : ℕ} [NeZero q] {rho eps ν : ℝ} {N d : ℕ}
    (params : SmoothedDoobNoCommonScalars q rho eps)
    (availability : SmoothedDoobNoCommonAvailability params d)
    (hrho : 0 ≤ rho ∧ rho ≤ 1)
    (hListSound : G.ListSound N ν)
    (htau : 0 < params.tau)
    (hN : ((d : ℝ) * (1 - 1 / q)) / params.tau ≤ (N : ℝ))
    (hBench_le_one : longCodeBorellPartitionBenchmark q rho eps ≤ 1)
    (F : G.FoldedProofFamily q) :
    G.foldedInnerValue (q := q) rho F ≤
      longCodeBorellPartitionBenchmark q rho eps +
        (1 - longCodeBorellPartitionBenchmark q rho eps) * ν := by
  have hanalytic :
      TwoFunctionNoCommonInfluenceInvarianceQary q rho
        (longCodeBorellFiberBenchmark q rho eps) d params.tau :=
    twoFunctionNoCommon_of_smoothedDoobNoCommonScalars
      (q := q) (rho := rho) (eps := eps) params d availability
  exact G.foldedInnerValue_le_of_twoFunction_borellBenchmark_listSound
    (q := q) (ρ := rho) (ε := eps) (θ := params.tau) (ν := ν)
    (Ldeg := d) (N := N)
    hanalytic hrho hListSound F htau hN hBench_le_one

end

end

end UniqueGames.ConstantRegime
