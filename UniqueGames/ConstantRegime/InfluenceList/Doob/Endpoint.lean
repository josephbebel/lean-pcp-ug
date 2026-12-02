import UniqueGames.InfluenceList.BorellMargin
import UniqueGames.ConstantRegime.InfluenceList.Doob.NoCommon

/-!
# UniqueGames.ConstantRegime.InfluenceList.Doob.Endpoint

Paper-facing endpoint for the concrete smoothed Doob no-common route.

Once the analytic availability contract in `LongCodeDoobNoCommon` is proved,
this file gives the usual folded long-code YES/NO gap with the actual Borell
partition margin.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

section
open Gaussian

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/--
Folded q-ary long-code YES/NO gap from the concrete smoothed Doob no-common
contract, with `gamma` chosen to be the actual Borell partition margin.
-/
theorem _root_.UniqueGames.PermutationOuter.gapBounds_of_smoothedDoobNoCommonScalars_actualBorellMargin
    {q : ℕ} [NeZero q]
    {α epsLocal ν epsOut epsFinal : ℝ} {d N : ℕ}
    (params :
      SmoothedDoobNoCommonScalars q (longCodeRhoOfAlpha α) epsLocal)
    (availability : SmoothedDoobNoCommonAvailability params d)
    (hq : 2 ≤ q)
    (hα : 0 < α ∧ α < 1)
    (hListSound : G.ListSound N ν)
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α * (1 - 1 / q) ≤ epsFinal)
    (htau : 0 < params.tau)
    (hN : ((d : ℝ) * (1 - 1 / q)) / params.tau ≤ (N : ℝ))
    (hepsLocal_nonneg : 0 ≤ epsLocal)
    (hepsLocal_lt_gap :
      epsLocal < 1 - (q : ℝ) *
        borelGamma (longCodeRhoOfAlpha α) (1 / q))
    (hν_nonneg : 0 ≤ ν)
    (hν :
      ν ≤ longCodeBorellPartitionMargin q
        (longCodeRhoOfAlpha α) epsLocal / 2) :
    0 < longCodeBorellPartitionMargin q
        (longCodeRhoOfAlpha α) epsLocal ∧
      (∃ F : G.FoldedProofFamily q,
          1 - epsFinal ≤
            G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F) ∧
        (∀ F : G.FoldedProofFamily q,
          G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F
            ≤
          1 - longCodeBorellPartitionMargin q
            (longCodeRhoOfAlpha α) epsLocal / 2) := by
  have hanalytic :
      TwoFunctionNoCommonInfluenceInvarianceQary q
        (longCodeRhoOfAlpha α)
        (longCodeBorellFiberBenchmark q (longCodeRhoOfAlpha α) epsLocal)
        d params.tau :=
    twoFunctionNoCommon_of_smoothedDoobNoCommonScalars
      (q := q) (rho := longCodeRhoOfAlpha α) (eps := epsLocal)
      params d availability
  exact G.gapBounds_of_twoFunction_borellBenchmark_actualMargin
    (q := q) (α := α) (epsLocal := epsLocal) (θ := params.tau)
    (ν := ν) (epsOut := epsOut) (epsFinal := epsFinal)
    (Ldeg := d) (N := N)
    hanalytic hq hα hListSound hOuterComplete hepsOut
    hCompleteBudget htau hN hepsLocal_nonneg
    hepsLocal_lt_gap hν_nonneg hν

end

end

end UniqueGames.ConstantRegime
