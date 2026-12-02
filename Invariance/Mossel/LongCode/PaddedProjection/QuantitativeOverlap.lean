import Invariance.Mossel.LongCode.PaddedProjection.MixtureOverlap

/-!
# Explicit degree and overlap witnesses for the product-overlap MIST hypotheses

The hypotheses `UniformProductOverlapUpperBoundFromAtomCorrelation` and
`CommonPaddedProductOverlapUpperBound` assert, for each `ε > 0`, the existence of a degree `L` and
an overlap threshold `κ > 0`. This file packages such a pair, with its bound, as a witness structure
(`UniformProductOverlapWitness`, `CommonPaddedProductOverlapWitness`), shows how to pass between
the existential and the witness forms, and transfers witnesses from general product sources to the
common-padded projection sources. `UniformProductOverlapGrowthBounds` records an upper bound on `L`
and a lower bound on `κ` as functions of `ε`; no such bounds are proved here.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability.FiniteProbabilityMass
open scoped BigOperators
open Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

/--
A witness for the uniform product-overlap MIST bound at a fixed error `ε`: a degree `L` and
`kappa > 0` such that for every product source with atoms of mass at least `α` and maximal
correlation at most `ρ`, and all `[0,1]`-valued `f, g` with block product overlap at most `kappa`,
`E[f g] ≤ J_r(E f, E g) + ε`.
-/
structure UniformProductOverlapWitness
    (α ρ r ε : ℝ) where
  L : ℕ
  kappa : ℝ
  kappa_pos : 0 < kappa
  bound :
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
        mistPaperBlockProductOverlap PXY EX EY N L f g ≤ kappa →
        FiniteProbabilityMass.pairAvg (mistPaperPairSource PXY N) f g
          ≤
        stabThrMax₂ r
          ((FiniteProbabilityMass.marginalLeft
            (mistPaperPairSource PXY N)).avg f)
          ((FiniteProbabilityMass.marginalRight
            (mistPaperPairSource PXY N)).avg g) + ε

namespace UniformProductOverlapUpperBoundFromAtomCorrelation

/--
A witness at error `ε`, chosen from the existential statement by `Classical.choose`; it carries no
information on the size of `L` or `κ`.
-/
def witness
    {α ρ r ε : ℝ}
    (H : UniformProductOverlapUpperBoundFromAtomCorrelation α ρ r)
    (hε : 0 < ε) :
    UniformProductOverlapWitness α ρ r ε := by
  classical
  let hpack := H.bound hε
  let L : ℕ := Classical.choose hpack
  let hpackκ := Classical.choose_spec hpack
  let κ : ℝ := Classical.choose hpackκ
  have hκ_data := Classical.choose_spec hpackκ
  exact
    { L := L
      kappa := κ
      kappa_pos := hκ_data.1
      bound := hκ_data.2 }

end UniformProductOverlapUpperBoundFromAtomCorrelation

/--
The uniform product-overlap MIST bound with a witness for every `ε > 0`, in place of an
existential in `ε`.
-/
structure QuantitativeUniformProductOverlapUpperBoundFromAtomCorrelation
    (α ρ r : ℝ) where
  witness :
    ∀ {ε : ℝ}, 0 < ε → UniformProductOverlapWitness α ρ r ε

namespace QuantitativeUniformProductOverlapUpperBoundFromAtomCorrelation

/-- A witness function gives the existential statement. -/
theorem toExistential
    {α ρ r : ℝ}
    (H : QuantitativeUniformProductOverlapUpperBoundFromAtomCorrelation α ρ r) :
    UniformProductOverlapUpperBoundFromAtomCorrelation α ρ r where
  bound := by
    intro ε hε
    let W := H.witness hε
    exact ⟨W.L, W.kappa, W.kappa_pos, W.bound⟩

/--
A witness function chosen from the existential statement by `Classical.choose`; it carries no
information on the size of the witnesses.
-/
def ofExistentialChoice
    {α ρ r : ℝ}
    (H : UniformProductOverlapUpperBoundFromAtomCorrelation α ρ r) :
    QuantitativeUniformProductOverlapUpperBoundFromAtomCorrelation α ρ r where
  witness hε := H.witness hε

end QuantitativeUniformProductOverlapUpperBoundFromAtomCorrelation

/--
Growth bounds for the product-overlap witnesses: a witness function together with functions
`LBound` and `kappaLower > 0` of `ε` such that the witness at `ε` has `L ≤ LBound ε` and
`kappaLower ε ≤ κ`.
-/
structure UniformProductOverlapGrowthBounds
    (α ρ r : ℝ) where
  quantitative :
    QuantitativeUniformProductOverlapUpperBoundFromAtomCorrelation α ρ r
  LBound : ℝ → ℕ
  kappaLower : ℝ → ℝ
  kappaLower_pos : ∀ {ε : ℝ}, 0 < ε → 0 < kappaLower ε
  L_le :
    ∀ {ε : ℝ} (hε : 0 < ε),
      (quantitative.witness hε).L ≤ LBound ε
  kappaLower_le :
    ∀ {ε : ℝ} (hε : 0 < ε),
      kappaLower ε ≤ (quantitative.witness hε).kappa

/--
If `0 < LBound`, `L ≤ LBound` and `0 < κLower ≤ κ`, then
`min 1 (κLower / (2 LBound)) ≤ productOverlapNoCommonThreshold L κ`.
-/
theorem min_one_kappaLower_div_two_LBound_le_productOverlapNoCommonThreshold
    {L LBound : ℕ} {κ κLower : ℝ}
    (hLBound_pos : 0 < LBound)
    (hL : L ≤ LBound)
    (hκLower_pos : 0 < κLower)
    (hκLower_le : κLower ≤ κ) :
    min 1 (κLower / (2 * (LBound : ℝ)))
      ≤ productOverlapNoCommonThreshold L κ := by
  by_cases hL0 : L = 0
  · simp [productOverlapNoCommonThreshold, hL0]
  · have hL_pos_nat : 0 < L := Nat.pos_of_ne_zero hL0
    have hL_pos : 0 < (L : ℝ) := by exact_mod_cast hL_pos_nat
    have hLBound_pos_real : 0 < (LBound : ℝ) := by exact_mod_cast hLBound_pos
    have hdenL_pos : 0 < 2 * (L : ℝ) := mul_pos (by norm_num) hL_pos
    have hdenBound_pos : 0 < 2 * (LBound : ℝ) :=
      mul_pos (by norm_num) hLBound_pos_real
    have hκ_pos : 0 < κ := lt_of_lt_of_le hκLower_pos hκLower_le
    have hdenL_le_bound : 2 * (L : ℝ) ≤ 2 * (LBound : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left 2 hL)
    have hfrac :
        κLower / (2 * (LBound : ℝ)) ≤ κ / (2 * (L : ℝ)) := by
      rw [div_le_div_iff₀ hdenBound_pos hdenL_pos]
      nlinarith [hκLower_le, hκLower_pos.le, hκ_pos.le, hdenL_le_bound]
    calc
      min 1 (κLower / (2 * (LBound : ℝ)))
          ≤ κLower / (2 * (LBound : ℝ)) := min_le_right _ _
      _ ≤ κ / (2 * (L : ℝ)) := hfrac
      _ = productOverlapNoCommonThreshold L κ := by
          simp [productOverlapNoCommonThreshold, hL0]

end CompleteFiniteOrthonormalEnsemble

namespace ProjectionPaddedNoCommonEndpoint

/--
A witness for `CommonPaddedProductOverlapUpperBound` at a fixed error `ε`: a block degree `Lblock`
and `kappa > 0` such that for every projection edge with fibers of size at most `D` and all
`[0,1]`-valued `f, g` on the common-padded source with block product overlap at most `kappa`,
`E[f g] ≤ J_r(E f, E g) + ε`.
-/
structure CommonPaddedProductOverlapWitness
    (q D : ℕ) [NeZero q] (ρ r ε : ℝ) where
  Lblock : ℕ
  kappa : ℝ
  kappa_pos : 0 < kappa
  bound :
    ∀ {RL N : ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
      (π : Fin RL → Fin (N + 1))
      (hmult :
        ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
      (f : NonemptyTensorPowerType (CommonPaddedLeft q D) N → ℝ)
      (g : NonemptyTensorPowerType (CommonPaddedRight q D) N → ℝ),
      CompleteFiniteOrthonormalEnsemble.PairFunctionsMemIccLeftRight f g →
      commonPaddedBlockProductOverlap hρ0 hρ1 π hmult Lblock f g ≤ kappa →
      commonPaddedPairAvg hρ0 hρ1 π hmult f g ≤
      stabThrMax₂ r
        (commonPaddedLeftAvg hρ0 hρ1 π hmult f)
        (commonPaddedRightAvg hρ0 hρ1 π hmult g) + ε

namespace CommonPaddedProductOverlapUpperBound

/--
A witness at error `ε` for `CommonPaddedProductOverlapUpperBound`, chosen by `Classical.choose`.
-/
def witness
    {q D : ℕ} [NeZero q] {ρ r ε : ℝ}
    (H : CommonPaddedProductOverlapUpperBound q D ρ r)
    (hε : 0 < ε) :
    CommonPaddedProductOverlapWitness q D ρ r ε := by
  classical
  let hpack := H.bound hε
  let Lblock : ℕ := Classical.choose hpack
  let hpackκ := Classical.choose_spec hpack
  let κ : ℝ := Classical.choose hpackκ
  have hκ_data := Classical.choose_spec hpackκ
  exact
    { Lblock := Lblock
      kappa := κ
      kappa_pos := hκ_data.1
      bound := hκ_data.2 }

end CommonPaddedProductOverlapUpperBound

/-- A witness for every `ε > 0` gives `CommonPaddedProductOverlapUpperBound`. -/
theorem commonPaddedProductOverlapUpperBound_of_witnesses
    {q D : ℕ} [NeZero q] {ρ r : ℝ}
    (W :
      ∀ {ε : ℝ}, 0 < ε →
        CommonPaddedProductOverlapWitness q D ρ r ε) :
    CommonPaddedProductOverlapUpperBound q D ρ r where
  bound := by
    intro ε hε
    let Wε := W hε
    exact ⟨Wε.Lblock, Wε.kappa, Wε.kappa_pos, Wε.bound⟩

/--
A uniform product-overlap witness at the common-padded atom lower bound and the Cheeger-type
correlation bound `projectionBlockMistCorrelationBound q D ρ` gives a common-padded witness with
the same `L` and `κ`.
-/
def commonPaddedProductOverlapWitness_of_uniformAtomCorrelation
    {q D : ℕ} [NeZero q] {ρ r ε : ℝ}
    (W :
      CompleteFiniteOrthonormalEnsemble.UniformProductOverlapWitness
        (projectionBlockCommonSquarePadUniformAtomLower q D ρ)
        (projectionBlockMistCorrelationBound q D ρ)
        r ε) :
    CommonPaddedProductOverlapWitness q D ρ r ε := by
  refine
    { Lblock := W.L
      kappa := W.kappa
      kappa_pos := W.kappa_pos
      bound := ?_ }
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
      PXY EX EY N W.L f g ≤ W.kappa at hoverlap
  change
    FiniteProbabilityMass.pairAvg
        (CompleteFiniteOrthonormalEnsemble.mistPaperPairSource PXY N) f g
      ≤
    stabThrMax₂ r
      ((FiniteProbabilityMass.marginalLeft
        (CompleteFiniteOrthonormalEnsemble.mistPaperPairSource PXY N)).avg f)
      ((FiniteProbabilityMass.marginalRight
        (CompleteFiniteOrthonormalEnsemble.mistPaperPairSource PXY N)).avg g) + ε
  exact W.bound PXY EX EY hatom hcorr N f g hfg hoverlap

/--
A uniform product-overlap witness at the common-padded atom lower bound and the mixture
correlation bound `sqrt (1 - (1 - ρ)^D)` gives a common-padded witness with the same `L` and `κ`.
-/
def commonPaddedProductOverlapWitness_of_uniformAtomMixtureCorrelation
    {q D : ℕ} [NeZero q] {ρ r ε : ℝ}
    (W :
      CompleteFiniteOrthonormalEnsemble.UniformProductOverlapWitness
        (FiniteProbabilityMass.projectionBlockCommonSquarePadUniformAtomLower q D ρ)
        (FiniteProbabilityMass.projectionBlockMixtureCorrelationBound D ρ)
        r ε) :
    CommonPaddedProductOverlapWitness q D ρ r ε := by
  refine
    { Lblock := W.L
      kappa := W.kappa
      kappa_pos := W.kappa_pos
      bound := ?_ }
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
        (FiniteProbabilityMass.projectionBlockCommonSquarePadUniformAtomLower q D ρ) := by
    intro i
    exact FiniteProbabilityMass.projectionFiberCommonPaddedPXY_uniformAtomLower
      (q := q) (RL := RL) (N := N) (D := D) hρ0 hρ1 π hmult i
  have hcorr : ∀ i : ℕ,
      FiniteProbabilityMass.maxCorrelationAtMost (PXY i)
        (FiniteProbabilityMass.projectionBlockMixtureCorrelationBound D ρ) := by
    intro i
    exact FiniteProbabilityMass.projectionFiberCommonPaddedPXY_mixture_maxCorrelationAtMost
      (q := q) (RL := RL) (N := N) (D := D) hρ0 hρ1 π hmult i
  change
    CompleteFiniteOrthonormalEnsemble.mistPaperBlockProductOverlap
      PXY EX EY N W.L f g ≤ W.kappa at hoverlap
  change
    FiniteProbabilityMass.pairAvg
        (CompleteFiniteOrthonormalEnsemble.mistPaperPairSource PXY N) f g
      ≤
    stabThrMax₂ r
      ((FiniteProbabilityMass.marginalLeft
        (CompleteFiniteOrthonormalEnsemble.mistPaperPairSource PXY N)).avg f)
      ((FiniteProbabilityMass.marginalRight
        (CompleteFiniteOrthonormalEnsemble.mistPaperPairSource PXY N)).avg g) + ε
  exact W.bound PXY EX EY hatom hcorr N f g hfg hoverlap

end ProjectionPaddedNoCommonEndpoint

end

end Invariance.Mossel
