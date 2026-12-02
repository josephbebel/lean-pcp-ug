import Invariance.Mossel.LongCode.PaddedProjection.AnalyticOverlap
import Invariance.Mossel.LongCode.Projection.FoldedMIST
import Invariance.Mossel.MIST.FinitePrefixVariance

/-!
# No-common-influence bound for all projection edges

Extends the no-common-influence bound for projection edges with right label set `Fin (N + 1)`
(`exists_twoFunctionProjectionMarginalNoCommon_nonempty_of_uniformAtomCorrelation`) to all right
label sets, giving an instance of `ProjectionMarginalRelaxedMISTNoCommonBoundQary` under the uniform
product-overlap MIST (Majority-Is-Stablest) hypothesis and the block-to-individual influence
comparison. The added case is `RR = 0`: then `RL = 0`, both long codes live on a one-point space,
and the inner product is `1/q²`, which is below the Gaussian benchmark.
-/

namespace Invariance.Mossel

open UniqueGames
open Invariance.Mossel.FiniteProbabilityMass Probability.FiniteProbabilityMass
open scoped BigOperators
open Probability

noncomputable section

namespace ProjectionPaddedNoCommonEndpoint

/-- Pair average against a constant right observable. -/
theorem pairAvg_const_right
    {X Y : Type*} [Fintype X] [Fintype Y]
    (prob : FiniteProbabilityMass (X × Y)) (f : X → ℝ) (c : ℝ) :
    FiniteProbabilityMass.pairAvg prob f (fun _ : Y => c)
      =
    c * (FiniteProbabilityMass.marginalLeft prob).avg f := by
  calc
    FiniteProbabilityMass.pairAvg prob f (fun _ : Y => c)
        =
      prob.avg (fun p : X × Y => c * f p.1) := by
        unfold FiniteProbabilityMass.pairAvg
        refine congrArg (FiniteProbabilityMass.avg prob) ?_
        funext p
        ring
    _ = c * prob.avg (fun p : X × Y => f p.1) := by
        exact FiniteProbabilityMass.avg_const_mul_left prob c (fun p : X × Y => f p.1)
    _ = c * (FiniteProbabilityMass.marginalLeft prob).avg f := by
        rw [FiniteProbabilityMass.marginalLeft_avg]

/-- On a subsingleton finite space, every weighted average is the unique value. -/
theorem avg_eq_of_subsingleton
    {Ω : Type*} [Fintype Ω] [Subsingleton Ω]
    (prob : FiniteProbabilityMass Ω) (f : Ω → ℝ) (ω : Ω) :
    prob.avg f = f ω := by
  calc
    prob.avg f = prob.avg (fun _ : Ω => f ω) := by
      refine congrArg (FiniteProbabilityMass.avg prob) ?_
      funext ω'
      rw [Subsingleton.elim ω' ω]
    _ = f ω := FiniteProbabilityMass.avg_const prob (f ω)

/--
The case `RR = 0` of the no-common-influence projection bound. A projection `Fin RL → Fin 0` exists
only for `RL = 0`; then both long-code points are unique, the mean hypotheses give
`f = g = 1/q`, and the inner product `1/q²` is at most `(Γ_q(r) + ε) / q` for `0 ≤ r < 1` and
`ε > 0`.
-/
theorem twoFunctionProjectionMarginalNoCommon_zeroRight
    {q D : ℕ} [NeZero q] {ρ r ε : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hε : 0 < ε) :
    ∀ {RL : ℕ}
      (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
      (π : Fin RL → Fin 0)
      (_hmult :
        ∀ j : Fin 0,
          (Finset.univ.filter fun i : Fin RL => π i = j).card ≤ D)
      (L : ℕ) (θ : ℝ)
      (f : LongCodeRealFunc q RL) (g : LongCodeRealFunc q 0),
      (∀ x : LongCodePoint q RL, 0 ≤ f x) →
      (∀ x : LongCodePoint q RL, f x ≤ 1) →
      (∀ y : LongCodePoint q 0, 0 ≤ g y) →
      (∀ y : LongCodePoint q 0, g y ≤ 1) →
      (FiniteProbabilityMass.marginalLeft
        (FiniteProbabilityMass.projectionLRJointMass q RL 0 ρ hρ π)).avg f = 1 / q →
      (FiniteProbabilityMass.marginalRight
        (FiniteProbabilityMass.projectionLRJointMass q RL 0 ρ hρ π)).avg g = 1 / q →
      (∀ i : Fin RL,
        min
          (longCodeLowDegreeInfluence (q := q) (R := RL) L f i)
          (longCodeLowDegreeInfluence (q := q) (R := 0) L g (π i))
          ≤ θ) →
      longCodeProjectionInnerLR (q := q) (RL := RL) (RR := 0) ρ π f g
        ≤
      (qaryGaussianBenchmark q r + ε) / q
  | 0, hρ, π, _hmult, _L, _θ, f, g, _hf0, _hf1, _hg0, _hg1,
      hmeanLeft, hmeanRight, _hnoCommon => by
      classical
      let prob :=
        FiniteProbabilityMass.projectionLRJointMass q 0 0 ρ hρ π
      let y0 : LongCodePoint q 0 := default
      have hg_y0 : g y0 = (1 : ℝ) / q := by
        have havg :
            (FiniteProbabilityMass.marginalRight prob).avg g = g y0 :=
          avg_eq_of_subsingleton (FiniteProbabilityMass.marginalRight prob) g y0
        exact havg ▸ hmeanRight
      have hg_const : g = fun _ : LongCodePoint q 0 => (1 : ℝ) / q := by
        funext y
        rw [Subsingleton.elim y y0, hg_y0]
      have hpair :
          longCodeProjectionInnerLR (q := q) (RL := 0) (RR := 0) ρ π f g
            =
          (1 / q) * (1 / q) := by
        have hnoise :=
          FiniteProbabilityMass.projectionLRPairAvg_eq_projectionNoiseAvg
            (q := q) (RL := 0) (RR := 0) hρ π f g
        calc
          longCodeProjectionInnerLR (q := q) (RL := 0) (RR := 0) ρ π f g
              =
            FiniteProbabilityMass.projectionLRPairAvg
              (q := q) (RL := 0) (RR := 0) ρ hρ π f g := by
              exact hnoise.symm
          _ =
            FiniteProbabilityMass.pairAvg prob f
              (fun _ : LongCodePoint q 0 => (1 : ℝ) / q) := by
              simp [prob, FiniteProbabilityMass.projectionLRPairAvg, hg_const]
          _ = (1 / q) *
              (FiniteProbabilityMass.marginalLeft prob).avg f := by
              exact pairAvg_const_right prob f ((1 : ℝ) / q)
          _ = (1 / q) * (1 / q) := by
              rw [hmeanLeft]
      have hq_pos : (0 : ℝ) < q := by
        exact_mod_cast Nat.pos_of_neZero q
      have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
      have hq_ge_one : (1 : ℝ) ≤ q := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_neZero q)
      have hμ_range : 0 ≤ (1 : ℝ) / q ∧ (1 : ℝ) / q ≤ 1 := by
        constructor
        · positivity
        · rw [div_le_iff₀ hq_pos]
          nlinarith
      have hprod :
          (1 / q : ℝ) * (1 / q)
            ≤ stabThrMax₂ r (1 / q) (1 / q) :=
        mul_le_stabThrMax₂_of_Icc_closed hr0 hr1 hμ_range hμ_range
      have hε_div_nonneg : 0 ≤ ε / (q : ℝ) :=
        le_of_lt (div_pos hε hq_pos)
      calc
        longCodeProjectionInnerLR (q := q) (RL := 0) (RR := 0) ρ π f g
            = (1 / q : ℝ) * (1 / q) := hpair
        _ ≤ stabThrMax₂ r (1 / q) (1 / q) := hprod
        _ ≤ stabThrMax₂ r (1 / q) (1 / q) + ε / (q : ℝ) := by
          linarith
        _ = (qaryGaussianBenchmark q r + ε) / q := by
          unfold qaryGaussianBenchmark
          field_simp [hq_ne]
  | Nat.succ RL, _hρ, π, _hmult, _L, _θ, _f, _g, _hf0, _hf1, _hg0, _hg1,
      _hmeanLeft, _hmeanRight, _hnoCommon => by
      exact False.elim (Fin.elim0 (π ⟨0, Nat.succ_pos RL⟩))

/--
`ProjectionMarginalRelaxedMISTNoCommonBoundQary q ρ (Γ_q(r)) D` holds for `0 ≤ ρ < 1`, `0 ≤ r < 1`
and `D > 0`, assuming the uniform product-overlap MIST hypothesis for the common-padded projection
blocks and `CommonPaddedBlockInfluenceComparison`.
-/
theorem projectionMarginalRelaxedMISTNoCommonBoundQary_of_uniformAtomCorrelation
    {q D : ℕ} [NeZero q] {ρ r : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hD_pos : 0 < D)
    (Hprod :
      CompleteFiniteOrthonormalEnsemble.UniformProductOverlapUpperBoundFromAtomCorrelation
        (projectionBlockCommonSquarePadUniformAtomLower q D ρ)
        (projectionBlockMistCorrelationBound q D ρ)
        r)
    (Hcomp : CommonPaddedBlockInfluenceComparison q D ρ) :
    ProjectionMarginalRelaxedMISTNoCommonBoundQary
      q ρ (qaryGaussianBenchmark q r) D where
  bound {ε} hε := by
    rcases exists_twoFunctionProjectionMarginalNoCommon_nonempty_of_uniformAtomCorrelation
        hρ0 hρ1 hD_pos hε Hprod Hcomp with
      ⟨L, θ, hθ_pos, Hnonempty⟩
    refine ⟨L, θ, hθ_pos, ?_⟩
    intro RL RR hρ π hmult f g hf0 hf1 hg0 hg1 hmeanLeft hmeanRight hnoCommon
    cases RR with
    | zero =>
        exact twoFunctionProjectionMarginalNoCommon_zeroRight
          (q := q) (D := D) (ρ := ρ) (r := r) (ε := ε)
          hr0 hr1 hε hρ π hmult L θ f g
          hf0 hf1 hg0 hg1 hmeanLeft hmeanRight hnoCommon
    | succ N =>
        exact Hnonempty π hmult f g hf0 hf1 hg0 hg1
          hmeanLeft hmeanRight hnoCommon

/--
`projectionMarginalRelaxedMISTNoCommonBoundQary_of_uniformAtomCorrelation` with Gaussian correlation
`r` equal to the maximal-correlation bound `projectionBlockMistCorrelationBound q D ρ` of the padded
projection blocks.
-/
theorem projectionMarginalRelaxedMISTNoCommonBoundQary_of_actualPaddedCorrelation
    {q D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hD_pos : 0 < D)
    (Hprod :
      CompleteFiniteOrthonormalEnsemble.UniformProductOverlapUpperBoundFromAtomCorrelation
        (projectionBlockCommonSquarePadUniformAtomLower q D ρ)
        (projectionBlockMistCorrelationBound q D ρ)
        (projectionBlockMistCorrelationBound q D ρ))
    (Hcomp : CommonPaddedBlockInfluenceComparison q D ρ) :
    ProjectionMarginalRelaxedMISTNoCommonBoundQary
      q ρ (qaryGaussianBenchmark q (projectionBlockMistCorrelationBound q D ρ)) D :=
  projectionMarginalRelaxedMISTNoCommonBoundQary_of_uniformAtomCorrelation
    hρ0 hρ1
    (projectionBlockMistCorrelationBound_nonneg (q := q) (m := D) hρ0 hρ1)
    (projectionBlockMistCorrelationBound_lt_one (q := q) (m := D) hρ1)
    hD_pos Hprod Hcomp

end ProjectionPaddedNoCommonEndpoint

end

end Invariance.Mossel
