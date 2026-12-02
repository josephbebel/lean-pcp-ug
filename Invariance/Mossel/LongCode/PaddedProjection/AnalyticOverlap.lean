import Invariance.Mossel.LongCode.PaddedProjection.NoCommonEndpoint
import Invariance.Mossel.LongCode.PaddedProjection.UniformBounds

/-!
# Uniform product-overlap MIST hypothesis for padded projection blocks

States `UniformProductOverlapUpperBoundFromAtomCorrelation`, a Majority-Is-Stablest (MIST) bound
in product-overlap form that holds uniformly over all finite product sources whose atoms have mass
at least `α` and whose maximal correlation is at most `ρ`. Since the common-padded projection
blocks satisfy such uniform atom and correlation bounds
(`Invariance.Mossel.LongCode.PaddedProjection.UniformBounds`), this hypothesis implies
`CommonPaddedProductOverlapUpperBound`, and hence the no-common-influence bound for projection
edges.
-/

namespace Invariance.Mossel

open UniqueGames
open Invariance.Mossel.FiniteProbabilityMass Probability.FiniteProbabilityMass
open scoped BigOperators
open Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

/--
Hypothesis: a uniform MIST bound in product-overlap form. For every `ε > 0` there are a degree
`L` and `κ > 0` such that for every finite product source `PXY` (with complete orthonormal bases of
its marginals) whose atoms all have mass at least `α` and whose maximal correlation is at most `ρ`,
every length `N`, and all `[0,1]`-valued `f, g` with block product overlap at most `κ`,
`E[f g] ≤ J_r(E f, E g) + ε`.

`L` and `κ` depend only on `α, ρ, r, ε`, not on `N` or on the source sequence.
-/
structure UniformProductOverlapUpperBoundFromAtomCorrelation
    (α ρ r : ℝ) : Prop where
  bound :
    ∀ {ε : ℝ}, 0 < ε →
      ∃ L : ℕ, ∃ κ : ℝ, 0 < κ ∧
        ∀ {X Y : Type} [Fintype X] [Fintype Y] {m : ℕ}
          (PXY : ℕ → FiniteProbabilityMass (X × Y))
          (EX : ∀ i : ℕ,
            CompleteFiniteOrthonormalEnsemble
              (paperLeftMarginalSeq PXY i) m)
          (EY : ∀ i : ℕ,
            CompleteFiniteOrthonormalEnsemble
              (paperRightMarginalSeq PXY i) m),
          (∀ i : ℕ, FiniteProbabilityMass.nonzeroAtomMassAtLeast (PXY i) α) →
          (∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ) →
          ∀ (N : ℕ)
            (f : NonemptyTensorPowerType X N → ℝ)
            (g : NonemptyTensorPowerType Y N → ℝ),
            PairFunctionsMemIccLeftRight f g →
            mistPaperBlockProductOverlap PXY EX EY N L f g ≤ κ →
            FiniteProbabilityMass.pairAvg (mistPaperPairSource PXY N) f g
              ≤
            stabThrMax₂ r
              ((FiniteProbabilityMass.marginalLeft
                (mistPaperPairSource PXY N)).avg f)
              ((FiniteProbabilityMass.marginalRight
                (mistPaperPairSource PXY N)).avg g) + ε

end CompleteFiniteOrthonormalEnsemble

namespace ProjectionPaddedNoCommonEndpoint

/--
`UniformProductOverlapUpperBoundFromAtomCorrelation`, at the uniform atom lower bound and
correlation bound of the common-padded projection blocks, implies
`CommonPaddedProductOverlapUpperBound`.
-/
theorem commonPaddedProductOverlapUpperBound_of_uniformAtomCorrelation
    {q D : ℕ} [NeZero q] {ρ r : ℝ}
    (H :
      CompleteFiniteOrthonormalEnsemble.UniformProductOverlapUpperBoundFromAtomCorrelation
        (projectionBlockCommonSquarePadUniformAtomLower q D ρ)
        (projectionBlockMistCorrelationBound q D ρ)
        r) :
    CommonPaddedProductOverlapUpperBound q D ρ r := by
  constructor
  intro ε hε
  ·
    rcases H.bound hε with ⟨Lblock, κ, hκ_pos, Hbound⟩
    refine ⟨Lblock, κ, hκ_pos, ?_⟩
    intro RL N hρ0 hρ1 π hmult f g hfg hoverlap
    let PXY :
        ℕ → FiniteProbabilityMass (CommonPaddedLeft q D × CommonPaddedRight q D) :=
      ProjectionPaddedNoCommonEndpoint.commonPaddedPXY
        q D ρ hρ0 hρ1 π hmult
    let EX :
        ∀ i : ℕ,
          CompleteFiniteOrthonormalEnsemble
            (CompleteFiniteOrthonormalEnsemble.paperLeftMarginalSeq PXY i)
            (CompleteFiniteOrthonormalEnsemble.projectionBlockCommonSquarePadBasisDim q D) :=
      ProjectionPaddedNoCommonEndpoint.commonPaddedLeftBasisSeq
        (q := q) (D := D) (ρ := ρ) (RL := RL) (N := N)
        hρ0 hρ1 π hmult
    let EY :
        ∀ i : ℕ,
          CompleteFiniteOrthonormalEnsemble
            (CompleteFiniteOrthonormalEnsemble.paperRightMarginalSeq PXY i)
            (CompleteFiniteOrthonormalEnsemble.projectionBlockCommonSquarePadBasisDim q D) :=
      ProjectionPaddedNoCommonEndpoint.commonPaddedRightBasisSeq
        (q := q) (D := D) (ρ := ρ) (RL := RL) (N := N)
        hρ0 hρ1 π hmult
    have hatom : ∀ i : ℕ,
        FiniteProbabilityMass.nonzeroAtomMassAtLeast (PXY i)
          (projectionBlockCommonSquarePadUniformAtomLower q D ρ) := by
      intro i
      exact projectionFiberCommonPaddedPXY_uniformAtomLower
        (q := q) (RL := RL) (N := N) (D := D) hρ0 hρ1 π hmult i
    have hcorr : ∀ i : ℕ,
        FiniteProbabilityMass.maxCorrelationAtMost (PXY i)
          (projectionBlockMistCorrelationBound q D ρ) := by
      intro i
      exact projectionFiberCommonPaddedPXY_maxCorrelationAtMost
        (q := q) (RL := RL) (N := N) (D := D) hρ0 hρ1 π hmult i
    change
      CompleteFiniteOrthonormalEnsemble.mistPaperBlockProductOverlap
        PXY EX EY N Lblock f g ≤ κ at hoverlap
    change
      FiniteProbabilityMass.pairAvg
          (CompleteFiniteOrthonormalEnsemble.mistPaperPairSource PXY N) f g
        ≤
      stabThrMax₂ r
        ((FiniteProbabilityMass.marginalLeft
          (CompleteFiniteOrthonormalEnsemble.mistPaperPairSource PXY N)).avg f)
        ((FiniteProbabilityMass.marginalRight
          (CompleteFiniteOrthonormalEnsemble.mistPaperPairSource PXY N)).avg g) + ε
    have Hsource := Hbound PXY EX EY hatom hcorr N f g
    exact Hsource hfg hoverlap

/--
No-common-influence bound for a projection edge with right label set `Fin (N + 1)`, assuming the
uniform product-overlap MIST hypothesis and `CommonPaddedBlockInfluenceComparison`: there are
`Lcoord` and `θ > 0` such that for `π` with fibers of size at most `D` and `[0,1]`-valued `f, g` of
mean `1/q` with no coordinate `i` having both `f`-influence at `i` and `g`-influence at `π i` above
`θ`, the projection inner product of `f` and `g` is at most `(Γ_q(r) + ε) / q`.
-/
theorem exists_twoFunctionProjectionMarginalNoCommon_nonempty_of_uniformAtomCorrelation
    {q D : ℕ} [NeZero q] {ρ r ε : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hD_pos : 0 < D) (hε : 0 < ε)
    (Hprod :
      CompleteFiniteOrthonormalEnsemble.UniformProductOverlapUpperBoundFromAtomCorrelation
        (projectionBlockCommonSquarePadUniformAtomLower q D ρ)
        (projectionBlockMistCorrelationBound q D ρ)
        r)
    (Hcomp : CommonPaddedBlockInfluenceComparison q D ρ) :
    ∃ Lcoord : ℕ, ∃ θ : ℝ, 0 < θ ∧
      ∀ {RL N : ℕ}
        (π : Fin RL → Fin (N + 1))
        (_ :
          ∀ j : Fin (N + 1),
            (Finset.univ.filter fun i : Fin RL => π i = j).card ≤ D)
        (f : LongCodeRealFunc q RL) (g : LongCodeRealFunc q (N + 1)),
        (∀ x : LongCodePoint q RL, 0 ≤ f x) →
        (∀ x : LongCodePoint q RL, f x ≤ 1) →
        (∀ y : LongCodePoint q (N + 1), 0 ≤ g y) →
        (∀ y : LongCodePoint q (N + 1), g y ≤ 1) →
        (FiniteProbabilityMass.marginalLeft
          (FiniteProbabilityMass.projectionLRJointMass
            q RL (N + 1) ρ ⟨hρ0, le_of_lt hρ1⟩ π)).avg f = 1 / q →
        (FiniteProbabilityMass.marginalRight
          (FiniteProbabilityMass.projectionLRJointMass
            q RL (N + 1) ρ ⟨hρ0, le_of_lt hρ1⟩ π)).avg g = 1 / q →
        (∀ i : Fin RL,
          min
            (longCodeLowDegreeInfluence (q := q) (R := RL) Lcoord f i)
            (longCodeLowDegreeInfluence (q := q) (R := N + 1) Lcoord g (π i))
            ≤ θ) →
        longCodeProjectionInnerLR
            (q := q) (RL := RL) (RR := N + 1) ρ π f g
          ≤
        (qaryGaussianBenchmark q r + ε) / q := by
  exact exists_twoFunctionProjectionMarginalNoCommon_nonempty_of_commonPaddedProductOverlap
    hρ0 hρ1 hD_pos hε
    (commonPaddedProductOverlapUpperBound_of_uniformAtomCorrelation Hprod)
    Hcomp

end ProjectionPaddedNoCommonEndpoint

end

end Invariance.Mossel
