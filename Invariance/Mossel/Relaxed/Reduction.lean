import Invariance.Mossel.Relaxed.Contract
import Invariance.Mossel.Relaxed.AverageIteration
import Invariance.Mossel.Relaxed.PaperSelection
import Invariance.Mossel.MIST.Zeta.Variance
import Invariance.Mossel.MIST.Pair.BonamiMean
import Invariance.Mossel.MIST.QuantitativeSmoothing

/-!
# Averaging reduction for the quantitative relaxed Majority Is Stablest bound

This file proves the reduction at the heart of the proof of Mossel's Proposition 1.15 (relaxed
Majority Is Stablest, MIST) for products of at least two coordinates. The functions are first
smoothed by a noise operator; the coordinates where either smoothed function has large
low-degree influence are then averaged out. On those coordinates one of the two functions has
small ordinary influence, so averaging costs little, and afterwards all low-degree influences
are small, so a quantitative all-low MIST bound applies. The smoothing and averaging losses are
added to its error.

The main results are `pairAvg_le_stab_add_of_relaxedMIST_positivePrefix` (explicit parameter
hypotheses) and `pairAvg_le_stab_add_of_relaxedMIST_positivePrefix_chosen` (parameters from a
`RelaxedMISTPositivePrefixScalarBudget`, which exists for every `ε > 0` by
`RelaxedMISTPositivePrefixScalarBudget.exists_of_pos`).
-/

namespace Invariance.Mossel


open Mossel.FiniteProbabilityMass
open scoped BigOperators
open Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {α ρ r : ℝ}
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {m n : ℕ}

/-- The setting of the quantitative MIST bounds: a sequence of finite correlated spaces `PXY t`
on `X × Y`, complete orthonormal ensembles `EX t`, `EY t` for its marginals, nonzero atoms of
mass at least `α`, and maximal correlation at most `ρ`. -/
structure QuantitativeMISTProductSource (α ρ : ℝ) where
  PXY : ℕ → FiniteProbabilityMass (X × Y)
  EX : ∀ t : ℕ,
    CompleteFiniteOrthonormalEnsemble
      (paperLeftMarginalSeq PXY t) m
  EY : ∀ t : ℕ,
    CompleteFiniteOrthonormalEnsemble
      (paperRightMarginalSeq PXY t) m
  atom : ∀ t : ℕ, FiniteProbabilityMass.nonzeroAtomMassAtLeast (PXY t) α
  corr : ∀ t : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY t) ρ

/-- At every selected coordinate `i ∈ coords`, the smaller of the two ordinary influences of
`f` and `g` is at most `η`. -/
def CoordinateAverageListSelectedSmall
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ t : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY t) m)
    (EY : ∀ t : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY t) m)
    (coords : List (Fin ((n + 1) + 1)))
    (f : NonemptyTensorPowerType X (n + 1) → ℝ)
    (g : NonemptyTensorPowerType Y (n + 1) → ℝ)
    (η : ℝ) : Prop :=
  ∀ i ∈ coords,
    min
        ((pairLeftSourceModel EX (n + 1) f).influence i)
        ((pairRightSourceModel EY (n + 1) g).influence i)
      ≤ η

/-- At every coordinate outside `coords`, both degree-`L` influences of `f` and `g` are at
most `Θ`. -/
def CoordinateAverageListOutsideAllLow
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ t : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY t) m)
    (EY : ∀ t : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY t) m)
    (coords : List (Fin ((n + 1) + 1)))
    (L : ℕ) (Θ : ℝ)
    (f : NonemptyTensorPowerType X (n + 1) → ℝ)
    (g : NonemptyTensorPowerType Y (n + 1) → ℝ) : Prop :=
  ∀ i : Fin ((n + 1) + 1), i ∉ coords →
    max
        (mistPaperLeftBlockInfluence PXY EX (n + 1) L f i)
        (mistPaperRightBlockInfluence PXY EY (n + 1) L g i)
      ≤ Θ

/-- The two-function bound `E[f g] ≤ stabThrMax₂ r (E f) (E g) + err` on the product of the
first `N + 1` spaces of `PXY`, with the means of `f` and `g` themselves. -/
def MistPaperPairAvgStabUpper
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (N : ℕ) (r err : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) : Prop :=
  FiniteProbabilityMass.pairAvg (mistPaperPairSource PXY N) f g
    ≤
  stabThrMax₂ r
      ((FiniteProbabilityMass.marginalLeft
        (mistPaperPairSource PXY N)).avg f)
      ((FiniteProbabilityMass.marginalRight
        (mistPaperPairSource PXY N)).avg g) +
    err

/-- `CoordinateAverageListSelectedSmall` for the spaces and ensembles of `D`. -/
def CoordinateAverageListSelectedSmallCtx
    (D : QuantitativeMISTProductSource (X := X) (Y := Y) (m := m) α ρ)
    (coords : List (Fin ((n + 1) + 1)))
    (f : NonemptyTensorPowerType X (n + 1) → ℝ)
    (g : NonemptyTensorPowerType Y (n + 1) → ℝ)
    (η : ℝ) : Prop :=
  CoordinateAverageListSelectedSmall D.PXY D.EX D.EY coords f g η

/-- `CoordinateAverageListOutsideAllLow` for the spaces and ensembles of `D`. -/
def CoordinateAverageListOutsideAllLowCtx
    (D : QuantitativeMISTProductSource (X := X) (Y := Y) (m := m) α ρ)
    (coords : List (Fin ((n + 1) + 1)))
    (L : ℕ) (Θ : ℝ)
    (f : NonemptyTensorPowerType X (n + 1) → ℝ)
    (g : NonemptyTensorPowerType Y (n + 1) → ℝ) : Prop :=
  CoordinateAverageListOutsideAllLow D.PXY D.EX D.EY coords L Θ f g

/-- `MistPaperPairAvgStabUpper` for the spaces of `D`. -/
def MistPaperPairAvgStabUpperCtx
    (D : QuantitativeMISTProductSource (X := X) (Y := Y) (m := m) α ρ)
    (N : ℕ) (r err : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) : Prop :=
  MistPaperPairAvgStabUpper D.PXY N r err f g

/-- The data of one selected-coordinate averaging reduction: a list of coordinates and
`[0,1]`-valued `f, g` such that at the selected coordinates the smaller ordinary influence is at
most `η`, outside them both degree-`L` influences are at most `Θ`, and `|coords| * √η ≤ δ`. -/
structure CoordinateAverageReductionProblem
    (D : QuantitativeMISTProductSource (X := X) (Y := Y) (m := m) α ρ)
    (L : ℕ) (Θ η δ : ℝ) where
  coords : List (Fin ((n + 1) + 1))
  f : NonemptyTensorPowerType X (n + 1) → ℝ
  g : NonemptyTensorPowerType Y (n + 1) → ℝ
  memIcc : PairFunctionsMemIccLeftRight f g
  selected : CoordinateAverageListSelectedSmallCtx D coords f g η
  outside : CoordinateAverageListOutsideAllLowCtx D coords L Θ f g
  delta : (coords.length : ℝ) * Real.sqrt η ≤ δ

/-- The left function smoothed by the noise operator `T_{1-γ}` (`pairBonamiSmoothedLeft`). -/
def mistPaperLeftBonamiSmoothed
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (N : ℕ) (γ : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ) :
    NonemptyTensorPowerType X N → ℝ :=
  pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f

/-- The right function smoothed by the noise operator `T_{1-γ}` (`pairBonamiSmoothedRight`). -/
def mistPaperRightBonamiSmoothed
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (N : ℕ) (γ : ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) :
    NonemptyTensorPowerType Y N → ℝ :=
  pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g

/-- Replacing `f, g` by their `T_{1-γ}`-smoothed versions changes `E[f g]` by at most `β`. -/
def MistPaperBonamiPairAvgErrorCtx
    (D : QuantitativeMISTProductSource (X := X) (Y := Y) (m := m) α ρ)
    (N : ℕ) (γ β : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) : Prop :=
  |FiniteProbabilityMass.pairAvg (mistPaperPairSource D.PXY N) f g -
    FiniteProbabilityMass.pairAvg (mistPaperPairSource D.PXY N)
      (mistPaperLeftBonamiSmoothed D.PXY N γ f)
      (mistPaperRightBonamiSmoothed D.PXY N γ g)| ≤ β

/-- The union of the left and right sets of coordinates with degree-`L` influence above `τ`,
as a list; these coordinates are averaged out. -/
def mistPaperHighBlockInfluenceUnionList
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N L : ℕ) (τ : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) :
    List (Fin (N + 1)) :=
  (mistPaperHighBlockInfluenceUnion PXY EX EY N L τ f g).toList

theorem pairLeftSourceModel_mistPaperLeftBonamiSmoothed
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (N : ℕ) (γ : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ) :
    pairLeftSourceModel EX N (mistPaperLeftBonamiSmoothed PXY N γ f)
      =
    (pairLeftSourceModel EX N f).noise (1 - γ) := by
  simpa [mistPaperLeftBonamiSmoothed, pairLeftSourceModel] using
    prefixCoefficientModel_pairBonamiSmoothed_eq_noise EX N γ f

theorem pairRightSourceModel_mistPaperRightBonamiSmoothed
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N : ℕ) (γ : ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) :
    pairRightSourceModel EY N (mistPaperRightBonamiSmoothed PXY N γ g)
      =
    (pairRightSourceModel EY N g).noise (1 - γ) := by
  simpa [mistPaperRightBonamiSmoothed, pairRightSourceModel,
    pairBonamiSmoothedRight, pairBonamiSmoothedLeft] using
    prefixCoefficientModel_pairBonamiSmoothed_eq_noise EY N γ g

theorem mistPaperLeftBlockInfluence_mistPaperLeftBonamiSmoothed_le
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (N L : ℕ) {γ : ℝ}
    (hη0 : 0 ≤ 1 - γ) (hη1 : 1 - γ ≤ 1)
    (f : NonemptyTensorPowerType X N → ℝ) (i : Fin (N + 1)) :
    mistPaperLeftBlockInfluence PXY EX N L
        (mistPaperLeftBonamiSmoothed PXY N γ f) i
      ≤
    mistPaperLeftBlockInfluence PXY EX N L f i := by
  rw [mistPaperLeftBlockInfluence,
    pairLeftSourceModel_mistPaperLeftBonamiSmoothed PXY EX N γ f]
  exact (pairLeftSourceModel EX N f).lowDegreeInfluence_noise_le hη0 hη1 L i

theorem mistPaperRightBlockInfluence_mistPaperRightBonamiSmoothed_le
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N L : ℕ) {γ : ℝ}
    (hη0 : 0 ≤ 1 - γ) (hη1 : 1 - γ ≤ 1)
    (g : NonemptyTensorPowerType Y N → ℝ) (i : Fin (N + 1)) :
    mistPaperRightBlockInfluence PXY EY N L
        (mistPaperRightBonamiSmoothed PXY N γ g) i
      ≤
    mistPaperRightBlockInfluence PXY EY N L g i := by
  rw [mistPaperRightBlockInfluence,
    pairRightSourceModel_mistPaperRightBonamiSmoothed PXY EY N γ g]
  exact (pairRightSourceModel EY N g).lowDegreeInfluence_noise_le hη0 hη1 L i

theorem mistPaperBonamiSmoothed_mem_Icc
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (N : ℕ) {γ : ℝ}
    (hη0 : 0 ≤ 1 - γ) (hη1 : 1 - γ ≤ 1)
    {f : NonemptyTensorPowerType X N → ℝ}
    {g : NonemptyTensorPowerType Y N → ℝ}
    (hfg : PairFunctionsMemIccLeftRight f g) :
    PairFunctionsMemIccLeftRight
      (mistPaperLeftBonamiSmoothed PXY N γ f)
      (mistPaperRightBonamiSmoothed PXY N γ g) := by
  constructor
  · intro x
    simpa [mistPaperLeftBonamiSmoothed, pairBonamiSmoothedLeft] using
      FiniteProbabilityMass.tensorPrefixOp_bonamiNoiseOperator_mem_Icc
        hη0 hη1 N (paperLeftMarginalSeq PXY) f hfg.1 x
  · intro y
    simpa [mistPaperRightBonamiSmoothed, pairBonamiSmoothedRight] using
      FiniteProbabilityMass.tensorPrefixOp_bonamiNoiseOperator_mem_Icc
        hη0 hη1 N (paperRightMarginalSeq PXY) g hfg.2 y

theorem coordinateAverageSelectedSmall_smoothedHighUnion
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {d e : ℕ} (hde : d ≤ e)
    {τ τ' γ ξ : ℝ}
    (hτ : τ' ≤ τ)
    (hη0 : 0 ≤ 1 - γ) (hη1 : 1 - γ ≤ 1)
    (hξ : τ' + (1 - γ) ^ (2 * e) ≤ ξ)
    (f : NonemptyTensorPowerType X (n + 1) → ℝ)
    (g : NonemptyTensorPowerType Y (n + 1) → ℝ)
    (hfg : PairFunctionsMemIccLeftRight f g)
    (hnoCommon : MistPaperBlockNoCommon PXY EX EY (n + 1) e f g τ') :
    CoordinateAverageListSelectedSmall PXY EX EY
      (mistPaperHighBlockInfluenceUnionList PXY EX EY (n + 1) d τ f g)
      (mistPaperLeftBonamiSmoothed PXY (n + 1) γ f)
      (mistPaperRightBonamiSmoothed PXY (n + 1) γ g)
      ξ := by
  intro i hi
  have hiUnion :
      i ∈ mistPaperHighBlockInfluenceUnion PXY EX EY (n + 1) d τ f g := by
    simpa [mistPaperHighBlockInfluenceUnionList] using hi
  have hsel :=
    mistPaperHighBlockInfluenceUnion_smoothed_noCommon_of_noCommon_higherDegree
      PXY EX EY (n + 1) hde hτ hη0 hη1 f g hfg hnoCommon i hiUnion
  have hleft :=
    pairLeftSourceModel_mistPaperLeftBonamiSmoothed PXY EX (n + 1) γ f
  have hright :=
    pairRightSourceModel_mistPaperRightBonamiSmoothed PXY EY (n + 1) γ g
  have hsel' :
      min
          ((pairLeftSourceModel EX (n + 1)
            (mistPaperLeftBonamiSmoothed PXY (n + 1) γ f)).influence i)
          ((pairRightSourceModel EY (n + 1)
            (mistPaperRightBonamiSmoothed PXY (n + 1) γ g)).influence i)
        ≤ τ' + (1 - γ) ^ (2 * e) := by
    simpa [hleft, hright] using hsel
  exact hsel'.trans hξ

theorem coordinateAverageOutsideAllLow_smoothedHighUnion
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (L : ℕ) {τ γ : ℝ}
    (hη0 : 0 ≤ 1 - γ) (hη1 : 1 - γ ≤ 1)
    (f : NonemptyTensorPowerType X (n + 1) → ℝ)
    (g : NonemptyTensorPowerType Y (n + 1) → ℝ) :
    CoordinateAverageListOutsideAllLow PXY EX EY
      (mistPaperHighBlockInfluenceUnionList PXY EX EY (n + 1) L τ f g)
      L τ
      (mistPaperLeftBonamiSmoothed PXY (n + 1) γ f)
      (mistPaperRightBonamiSmoothed PXY (n + 1) γ g) := by
  intro i hiList
  have hiUnion :
      i ∉ mistPaperHighBlockInfluenceUnion PXY EX EY (n + 1) L τ f g := by
    intro hi
    exact hiList (by simpa [mistPaperHighBlockInfluenceUnionList] using hi)
  have hnotLeft :
      i ∉ mistPaperLeftHighBlockInfluenceSet PXY EX (n + 1) L τ f := by
    intro hi
    exact hiUnion (by
      simp [mistPaperHighBlockInfluenceUnion, hi])
  have hnotRight :
      i ∉ mistPaperRightHighBlockInfluenceSet PXY EY (n + 1) L τ g := by
    intro hi
    exact hiUnion (by
      simp [mistPaperHighBlockInfluenceUnion, hi])
  have hleftOrig :
      mistPaperLeftBlockInfluence PXY EX (n + 1) L f i ≤ τ := by
    have hnot :
        ¬ τ < mistPaperLeftBlockInfluence PXY EX (n + 1) L f i := by
      intro hlt
      exact hnotLeft
        ((mem_mistPaperLeftHighBlockInfluenceSet_iff PXY EX (n + 1) L τ f i).mpr hlt)
    exact le_of_not_gt hnot
  have hrightOrig :
      mistPaperRightBlockInfluence PXY EY (n + 1) L g i ≤ τ := by
    have hnot :
        ¬ τ < mistPaperRightBlockInfluence PXY EY (n + 1) L g i := by
      intro hlt
      exact hnotRight
        ((mem_mistPaperRightHighBlockInfluenceSet_iff PXY EY (n + 1) L τ g i).mpr hlt)
    exact le_of_not_gt hnot
  have hleftSmooth :=
    mistPaperLeftBlockInfluence_mistPaperLeftBonamiSmoothed_le
      PXY EX (n + 1) L hη0 hη1 f i
  have hrightSmooth :=
    mistPaperRightBlockInfluence_mistPaperRightBonamiSmoothed_le
      PXY EY (n + 1) L hη0 hη1 g i
  exact max_le (hleftSmooth.trans hleftOrig) (hrightSmooth.trans hrightOrig)

/--
The high-influence union of the smoothed functions as a `CoordinateAverageReductionProblem`.
If `d ≤ e`, `τ' ≤ τ`, `0 ≤ 1 - γ ≤ 1`, `τ' + (1 - γ)^(2e) ≤ ξ`, the `[0,1]`-valued `f, g`
satisfy the degree-`e` no-common condition with threshold `τ'`, and the union `U` of the
degree-`d` high-influence sets at threshold `τ` satisfies `|U| * √ξ ≤ δ`, then `U` and the
`T_{1-γ}`-smoothed functions form a reduction problem with degree `d`, threshold `τ` and `η = ξ`.
-/
def CoordinateAverageReductionProblem.of_smoothedHighUnion
    {D : QuantitativeMISTProductSource (X := X) (Y := Y) (m := m) α ρ}
    {d e : ℕ} (hde : d ≤ e)
    {τ τ' γ ξ δ : ℝ}
    (hτ : τ' ≤ τ)
    (hη0 : 0 ≤ 1 - γ) (hη1 : 1 - γ ≤ 1)
    (hξ : τ' + (1 - γ) ^ (2 * e) ≤ ξ)
    {f : NonemptyTensorPowerType X (n + 1) → ℝ}
    {g : NonemptyTensorPowerType Y (n + 1) → ℝ}
    (hfg : PairFunctionsMemIccLeftRight f g)
    (hnoCommon :
      MistPaperBlockNoCommon D.PXY D.EX D.EY (n + 1) e f g τ')
    (hδ :
      ((mistPaperHighBlockInfluenceUnion D.PXY D.EX D.EY
        (n + 1) d τ f g).card : ℝ) * Real.sqrt ξ ≤ δ) :
    CoordinateAverageReductionProblem
      (X := X) (Y := Y) (m := m) (n := n)
      D d τ ξ δ where
  coords := mistPaperHighBlockInfluenceUnionList D.PXY D.EX D.EY (n + 1) d τ f g
  f := mistPaperLeftBonamiSmoothed D.PXY (n + 1) γ f
  g := mistPaperRightBonamiSmoothed D.PXY (n + 1) γ g
  memIcc := mistPaperBonamiSmoothed_mem_Icc D.PXY (n + 1) hη0 hη1 hfg
  selected :=
    coordinateAverageSelectedSmall_smoothedHighUnion
      D.PXY D.EX D.EY hde hτ hη0 hη1 hξ f g hfg hnoCommon
  outside :=
    coordinateAverageOutsideAllLow_smoothedHighUnion
      D.PXY D.EX D.EY d hη0 hη1 f g
  delta := by
    simpa [mistPaperHighBlockInfluenceUnionList] using hδ

/-- After averaging out the selected coordinates, both degree-`L` influences are at most
`Θ ≥ 0` at every coordinate. -/
theorem CoordinateAverageReductionProblem.averaged_allLow
    {D : QuantitativeMISTProductSource (X := X) (Y := Y) (m := m) α ρ}
    {L : ℕ} {Θ η δ : ℝ}
    (R :
      CoordinateAverageReductionProblem
        (X := X) (Y := Y) (m := m) (n := n)
        D L Θ η δ)
    (hΘ : 0 ≤ Θ) :
    ∀ i : Fin ((n + 1) + 1),
      max
          (mistPaperLeftBlockInfluence D.PXY D.EX (n + 1) L
            (mistPaperLeftCoordinateAverageList D.PXY R.coords R.f) i)
          (mistPaperRightBlockInfluence D.PXY D.EY (n + 1) L
            (mistPaperRightCoordinateAverageList D.PXY R.coords R.g) i)
        ≤ Θ := by
  exact
    mistPaperCoordinateAverageList_allLow_of_outside
      D.PXY R.coords D.EX D.EY L R.f R.g hΘ
      (by
        simpa [CoordinateAverageListOutsideAllLowCtx,
          CoordinateAverageListOutsideAllLow] using R.outside)

/--
If the functions obtained by averaging out the selected coordinates satisfy the two-function
bound with error `err`, then `R.f, R.g` satisfy it with error `err + δ`: averaging preserves the
means and changes `E[f g]` by at most `|coords| * √η ≤ δ`.

The all-low hypothesis needed to obtain the bound for the averaged functions from a
quantitative all-low MIST bound is `CoordinateAverageReductionProblem.averaged_allLow`.
-/
theorem pairAvg_le_stab_add_of_coordinateAverageList_bound
    {D : QuantitativeMISTProductSource (X := X) (Y := Y) (m := m) α ρ}
    {L : ℕ} {Θ δ η : ℝ}
    (R :
      CoordinateAverageReductionProblem
        (X := X) (Y := Y) (m := m) (n := n)
        D L Θ η δ)
    {err : ℝ}
    (hAvgBound :
      MistPaperPairAvgStabUpperCtx D (n + 1) r err
        (mistPaperLeftCoordinateAverageList D.PXY R.coords R.f)
        (mistPaperRightCoordinateAverageList D.PXY R.coords R.g)) :
    MistPaperPairAvgStabUpperCtx D (n + 1) r (err + δ) R.f R.g := by
  let fAvg := mistPaperLeftCoordinateAverageList D.PXY R.coords R.f
  let gAvg := mistPaperRightCoordinateAverageList D.PXY R.coords R.g
  have hmeanLeft :
      ((FiniteProbabilityMass.marginalLeft
          (mistPaperPairSource D.PXY (n + 1))).avg fAvg)
        =
      ((FiniteProbabilityMass.marginalLeft
          (mistPaperPairSource D.PXY (n + 1))).avg R.f) := by
    have hleft :=
      mistPaperPairSource_leftAvg_coordinateAverageList D.PXY R.coords R.f
    unfold Probability.FiniteProbabilityMass.leftAvg at hleft
    rw [← marginalLeft_avg, ← marginalLeft_avg] at hleft
    exact hleft
  have hmeanRight :
      ((FiniteProbabilityMass.marginalRight
          (mistPaperPairSource D.PXY (n + 1))).avg gAvg)
        =
      ((FiniteProbabilityMass.marginalRight
          (mistPaperPairSource D.PXY (n + 1))).avg R.g) := by
    have hright :=
      mistPaperPairSource_rightAvg_coordinateAverageList D.PXY R.coords R.g
    unfold Probability.FiniteProbabilityMass.rightAvg at hright
    rw [← marginalRight_avg, ← marginalRight_avg] at hright
    exact hright
  have hAvgBound' :
      FiniteProbabilityMass.pairAvg (mistPaperPairSource D.PXY (n + 1))
          fAvg gAvg
        ≤
      stabThrMax₂ r
          ((FiniteProbabilityMass.marginalLeft
            (mistPaperPairSource D.PXY (n + 1))).avg R.f)
          ((FiniteProbabilityMass.marginalRight
            (mistPaperPairSource D.PXY (n + 1))).avg R.g) +
        err := by
    have hAvgBoundUnfolded :
        FiniteProbabilityMass.pairAvg (mistPaperPairSource D.PXY (n + 1))
            fAvg gAvg
          ≤
        stabThrMax₂ r
            ((FiniteProbabilityMass.marginalLeft
              (mistPaperPairSource D.PXY (n + 1))).avg fAvg)
            ((FiniteProbabilityMass.marginalRight
              (mistPaperPairSource D.PXY (n + 1))).avg gAvg) +
          err := by
      simpa [MistPaperPairAvgStabUpperCtx, MistPaperPairAvgStabUpper,
        fAvg, gAvg] using hAvgBound
    rwa [hmeanLeft, hmeanRight] at hAvgBoundUnfolded
  have hiter :=
    abs_pairAvg_sub_coordinateAverageList_le_length_mul_sqrt
      D.PXY R.coords D.EX D.EY R.f R.g R.memIcc
      (by
        simpa [CoordinateAverageListSelectedSmallCtx,
          CoordinateAverageListSelectedSmall] using R.selected)
  have hraw_le_avg :
      FiniteProbabilityMass.pairAvg (mistPaperPairSource D.PXY (n + 1)) R.f R.g
        ≤
      FiniteProbabilityMass.pairAvg (mistPaperPairSource D.PXY (n + 1))
          fAvg gAvg + δ := by
    have hdiff :
        FiniteProbabilityMass.pairAvg (mistPaperPairSource D.PXY (n + 1)) R.f R.g -
          FiniteProbabilityMass.pairAvg (mistPaperPairSource D.PXY (n + 1))
            fAvg gAvg
          ≤ (R.coords.length : ℝ) * Real.sqrt η := by
      exact (le_abs_self _).trans (by simpa [fAvg, gAvg] using hiter)
    linarith [hdiff, R.delta]
  exact show
    FiniteProbabilityMass.pairAvg (mistPaperPairSource D.PXY (n + 1)) R.f R.g
      ≤
    stabThrMax₂ r
        ((FiniteProbabilityMass.marginalLeft
          (mistPaperPairSource D.PXY (n + 1))).avg R.f)
        ((FiniteProbabilityMass.marginalRight
          (mistPaperPairSource D.PXY (n + 1))).avg R.g) +
      (err + δ) by
    linarith [hraw_le_avg, hAvgBound']

theorem pairAvg_le_stab_add_of_smoothedHighUnion_average_bound
    {D : QuantitativeMISTProductSource (X := X) (Y := Y) (m := m) α ρ}
    {d e : ℕ} (hde : d ≤ e)
    {τ τ' γ ξ δ err : ℝ}
    (hτ : τ' ≤ τ)
    (hη0 : 0 ≤ 1 - γ) (hη1 : 1 - γ ≤ 1)
    (hξ : τ' + (1 - γ) ^ (2 * e) ≤ ξ)
    {f : NonemptyTensorPowerType X (n + 1) → ℝ}
    {g : NonemptyTensorPowerType Y (n + 1) → ℝ}
    (hfg : PairFunctionsMemIccLeftRight f g)
    (hnoCommon :
      MistPaperBlockNoCommon D.PXY D.EX D.EY (n + 1) e f g τ')
    (hδ :
      ((mistPaperHighBlockInfluenceUnion D.PXY D.EX D.EY
        (n + 1) d τ f g).card : ℝ) * Real.sqrt ξ ≤ δ)
    (hAvgBound :
      MistPaperPairAvgStabUpperCtx D (n + 1) r err
        (mistPaperLeftCoordinateAverageList D.PXY
          (mistPaperHighBlockInfluenceUnionList D.PXY D.EX D.EY
            (n + 1) d τ f g)
          (mistPaperLeftBonamiSmoothed D.PXY (n + 1) γ f))
        (mistPaperRightCoordinateAverageList D.PXY
          (mistPaperHighBlockInfluenceUnionList D.PXY D.EX D.EY
            (n + 1) d τ f g)
          (mistPaperRightBonamiSmoothed D.PXY (n + 1) γ g))) :
    MistPaperPairAvgStabUpperCtx D (n + 1) r (err + δ)
      (mistPaperLeftBonamiSmoothed D.PXY (n + 1) γ f)
      (mistPaperRightBonamiSmoothed D.PXY (n + 1) γ g) := by
  let R :=
    CoordinateAverageReductionProblem.of_smoothedHighUnion
      (D := D) (n := n) hde hτ hη0 hη1 hξ hfg hnoCommon hδ
  exact pairAvg_le_stab_add_of_coordinateAverageList_bound (R := R) hAvgBound

/-- With a quantitative all-low MIST bound `H`, a reduction problem with degree `H.LBound ε`
and threshold `H.theta ε` satisfies the two-function bound with error `ε + δ`. -/
theorem pairAvg_le_stab_add_of_coordinateAverageReduction_allLowMIST
    (H : QuantitativeAllLowMISTBound α ρ r)
    {D : QuantitativeMISTProductSource (X := X) (Y := Y) (m := m) α ρ}
    {ε η δ : ℝ} (hε : 0 < ε)
    (R :
      CoordinateAverageReductionProblem
        (X := X) (Y := Y) (m := m) (n := n)
        D (H.LBound ε) (H.theta ε) η δ) :
    MistPaperPairAvgStabUpperCtx D (n + 1) r (ε + δ)
      R.f R.g := by
  let fAvg := mistPaperLeftCoordinateAverageList D.PXY R.coords R.f
  let gAvg := mistPaperRightCoordinateAverageList D.PXY R.coords R.g
  have hRallLow := R.averaged_allLow (le_of_lt (H.theta_pos hε))
  have hAvgMem :
      PairFunctionsMemIccLeftRight fAvg gAvg := by
    have hsmMem : PairFunctionsMemIccLeftRight R.f R.g := R.memIcc
    exact
      ⟨mistPaperLeftCoordinateAverageList_mem_Icc D.PXY R.coords R.f hsmMem.1,
        mistPaperRightCoordinateAverageList_mem_Icc D.PXY R.coords R.g hsmMem.2⟩
  have hAllLowBound :
      MistPaperPairAvgStabUpperCtx D (n + 1) r ε fAvg gAvg := by
    have hbound :=
      H.bound (ε := ε) hε (X := X) (Y := Y) (m := m)
        D.PXY D.EX D.EY D.atom D.corr
        (n + 1) fAvg gAvg hAvgMem hRallLow
    simpa [MistPaperPairAvgStabUpperCtx, MistPaperPairAvgStabUpper,
      fAvg, gAvg] using hbound
  exact pairAvg_le_stab_add_of_coordinateAverageList_bound (R := R) hAllLowBound

/-- If smoothing by `T_{1-γ}` changes `E[f g]` by at most `β` and the smoothed functions satisfy
the two-function bound with error `err`, then `f, g` satisfy it with error `err + β`. -/
theorem pairAvg_le_stab_add_of_bonamiSmoothing_bound
    {D : QuantitativeMISTProductSource (X := X) (Y := Y) (m := m) α ρ}
    {γ β err : ℝ}
    {f : NonemptyTensorPowerType X (n + 1) → ℝ}
    {g : NonemptyTensorPowerType Y (n + 1) → ℝ}
    (hSmooth : MistPaperBonamiPairAvgErrorCtx D (n + 1) γ β f g)
    (hSmoothed :
      MistPaperPairAvgStabUpperCtx D (n + 1) r err
        (mistPaperLeftBonamiSmoothed D.PXY (n + 1) γ f)
        (mistPaperRightBonamiSmoothed D.PXY (n + 1) γ g)) :
    MistPaperPairAvgStabUpperCtx D (n + 1) r (err + β) f g := by
  let smF := mistPaperLeftBonamiSmoothed D.PXY (n + 1) γ f
  let smG := mistPaperRightBonamiSmoothed D.PXY (n + 1) γ g
  have hmeanLeft :
      ((FiniteProbabilityMass.marginalLeft
          (mistPaperPairSource D.PXY (n + 1))).avg smF)
        =
      ((FiniteProbabilityMass.marginalLeft
          (mistPaperPairSource D.PXY (n + 1))).avg f) := by
    change
      ((FiniteProbabilityMass.marginalLeft
          (mistPaperPairSource D.PXY (n + 1))).avg
        (pairBonamiSmoothedLeft
          (fun i : ℕ => FiniteProbabilityMass.marginalLeft (D.PXY i))
          (n + 1) γ f))
        =
      ((FiniteProbabilityMass.marginalLeft
          (mistPaperPairSource D.PXY (n + 1))).avg f)
    simpa [mistPaperPairSource] using
      FiniteProbabilityMass.avg_pairBonamiSmoothedLeft_eq_marginalLeft_avg
        D.PXY (n + 1) γ f
  have hmeanRight :
      ((FiniteProbabilityMass.marginalRight
          (mistPaperPairSource D.PXY (n + 1))).avg smG)
        =
      ((FiniteProbabilityMass.marginalRight
          (mistPaperPairSource D.PXY (n + 1))).avg g) := by
    change
      ((FiniteProbabilityMass.marginalRight
          (mistPaperPairSource D.PXY (n + 1))).avg
        (pairBonamiSmoothedRight
          (fun i : ℕ => FiniteProbabilityMass.marginalRight (D.PXY i))
          (n + 1) γ g))
        =
      ((FiniteProbabilityMass.marginalRight
          (mistPaperPairSource D.PXY (n + 1))).avg g)
    simpa [mistPaperPairSource] using
      FiniteProbabilityMass.avg_pairBonamiSmoothedRight_eq_marginalRight_avg
        D.PXY (n + 1) γ g
  have hSmoothed' :
      FiniteProbabilityMass.pairAvg (mistPaperPairSource D.PXY (n + 1))
          smF smG
        ≤
      stabThrMax₂ r
          ((FiniteProbabilityMass.marginalLeft
            (mistPaperPairSource D.PXY (n + 1))).avg f)
          ((FiniteProbabilityMass.marginalRight
            (mistPaperPairSource D.PXY (n + 1))).avg g) +
        err := by
    have hUnfolded :
        FiniteProbabilityMass.pairAvg (mistPaperPairSource D.PXY (n + 1))
            smF smG
          ≤
        stabThrMax₂ r
            ((FiniteProbabilityMass.marginalLeft
              (mistPaperPairSource D.PXY (n + 1))).avg smF)
            ((FiniteProbabilityMass.marginalRight
              (mistPaperPairSource D.PXY (n + 1))).avg smG) +
          err := by
      simpa [MistPaperPairAvgStabUpperCtx, MistPaperPairAvgStabUpper,
        smF, smG] using hSmoothed
    rwa [hmeanLeft, hmeanRight] at hUnfolded
  have hraw_le_smoothed :
      FiniteProbabilityMass.pairAvg (mistPaperPairSource D.PXY (n + 1)) f g
        ≤
      FiniteProbabilityMass.pairAvg (mistPaperPairSource D.PXY (n + 1))
        smF smG + β := by
    have hdiff :
        FiniteProbabilityMass.pairAvg (mistPaperPairSource D.PXY (n + 1)) f g -
          FiniteProbabilityMass.pairAvg (mistPaperPairSource D.PXY (n + 1))
            smF smG
          ≤ β := by
      exact
        (le_abs_self _).trans
          (by
            simpa [MistPaperBonamiPairAvgErrorCtx, smF, smG] using hSmooth)
    linarith
  exact show
    FiniteProbabilityMass.pairAvg (mistPaperPairSource D.PXY (n + 1)) f g
      ≤
    stabThrMax₂ r
        ((FiniteProbabilityMass.marginalLeft
          (mistPaperPairSource D.PXY (n + 1))).avg f)
        ((FiniteProbabilityMass.marginalRight
          (mistPaperPairSource D.PXY (n + 1))).avg g) +
      (err + β) by
    linarith [hraw_le_smoothed, hSmoothed']

theorem mistPaperBonamiPairAvgErrorCtx_of_pairBonamiProductSmoothingError
    {D : QuantitativeMISTProductSource (X := X) (Y := Y) (m := m) α ρ}
    {N : ℕ} {γ σ β : ℝ}
    {f : NonemptyTensorPowerType X N → ℝ}
    {g : NonemptyTensorPowerType Y N → ℝ}
    (hSmooth :
      PairBonamiProductSmoothingError D.PXY
        (paperLeftMarginalSeq D.PXY) (paperRightMarginalSeq D.PXY)
        N γ σ f g)
    (hβ : σ / 2 ≤ β) :
    MistPaperBonamiPairAvgErrorCtx D N γ β f g := by
  have h :=
    hSmooth.trans hβ
  simpa [MistPaperBonamiPairAvgErrorCtx, PairBonamiProductSmoothingError,
    mistPaperLeftBonamiSmoothed, mistPaperRightBonamiSmoothed,
    pairBonamiRawProductAvg, pairBonamiSmoothedProductAvg, mistPaperPairSource] using h

/--
Relaxed MIST for products of at least two coordinates, with explicit parameter hypotheses.

Let `H` be a quantitative all-low MIST bound and `εAll > 0`. Suppose `H.LBound εAll ≤ e`,
`τ' ≤ H.theta εAll`, `0 ≤ 1 - γ ≤ 1`, `τ' + (1 - γ)^(2e) ≤ ξ`, and
`(2 H.LBound εAll / H.theta εAll) * √ξ ≤ δ`. If the `[0,1]`-valued `f, g` satisfy the
degree-`e` no-common condition with threshold `τ'`, and smoothing by `T_{1-γ}` changes `E[f g]`
by at most `β`, then `E[f g] ≤ stabThrMax₂ r (E f) (E g) + εAll + δ + β`.

The proof follows Mossel's: the smoothed functions have small influence on one side at every
coordinate of the high-influence union, averaging out that union costs at most `δ`, and the
all-low bound applies to the averaged functions.
-/
theorem pairAvg_le_stab_add_of_relaxedMIST_positivePrefix
    (H : QuantitativeAllLowMISTBound α ρ r)
    {D : QuantitativeMISTProductSource (X := X) (Y := Y) (m := m) α ρ}
    {εAll β δ τ' γ ξ : ℝ} (hεAll : 0 < εAll)
    {e : ℕ} (hde : H.LBound εAll ≤ e)
    (hτ : τ' ≤ H.theta εAll)
    (hη0 : 0 ≤ 1 - γ) (hη1 : 1 - γ ≤ 1)
    (hξ : τ' + (1 - γ) ^ (2 * e) ≤ ξ)
    (hAvgBudget :
      (2 * (H.LBound εAll : ℝ) / H.theta εAll) * Real.sqrt ξ ≤ δ)
    {f : NonemptyTensorPowerType X (n + 1) → ℝ}
    {g : NonemptyTensorPowerType Y (n + 1) → ℝ}
    (hfg : PairFunctionsMemIccLeftRight f g)
    (hnoCommon :
      MistPaperBlockNoCommon D.PXY D.EX D.EY (n + 1) e f g τ')
    (hSmooth : MistPaperBonamiPairAvgErrorCtx D (n + 1) γ β f g) :
    MistPaperPairAvgStabUpperCtx D (n + 1) r (εAll + δ + β) f g := by
  have hθpos : 0 < H.theta εAll := H.theta_pos hεAll
  have hcard :
      ((mistPaperHighBlockInfluenceUnion D.PXY D.EX D.EY
        (n + 1) (H.LBound εAll) (H.theta εAll) f g).card : ℝ)
        ≤ 2 * (H.LBound εAll : ℝ) / H.theta εAll :=
    mistPaperHighBlockInfluenceUnion_card_le_two_mul_degree_div
      D.PXY D.EX D.EY (n + 1) (H.LBound εAll) f g hθpos hfg
  have hδ :
      ((mistPaperHighBlockInfluenceUnion D.PXY D.EX D.EY
        (n + 1) (H.LBound εAll) (H.theta εAll) f g).card : ℝ) *
          Real.sqrt ξ ≤ δ := by
    have hsqrt : 0 ≤ Real.sqrt ξ := Real.sqrt_nonneg ξ
    calc
      ((mistPaperHighBlockInfluenceUnion D.PXY D.EX D.EY
        (n + 1) (H.LBound εAll) (H.theta εAll) f g).card : ℝ) *
          Real.sqrt ξ
          ≤ (2 * (H.LBound εAll : ℝ) / H.theta εAll) * Real.sqrt ξ :=
            mul_le_mul_of_nonneg_right hcard hsqrt
      _ ≤ δ := hAvgBudget
  let R :=
    CoordinateAverageReductionProblem.of_smoothedHighUnion
      (D := D) (n := n) hde hτ hη0 hη1 hξ hfg hnoCommon hδ
  have hSmoothed :
      MistPaperPairAvgStabUpperCtx D (n + 1) r (εAll + δ)
        (mistPaperLeftBonamiSmoothed D.PXY (n + 1) γ f)
        (mistPaperRightBonamiSmoothed D.PXY (n + 1) γ g) := by
    change MistPaperPairAvgStabUpperCtx D (n + 1) r (εAll + δ) R.f R.g
    exact
      pairAvg_le_stab_add_of_coordinateAverageReduction_allLowMIST
        (H := H) hεAll R
  have hFinal :=
    pairAvg_le_stab_add_of_bonamiSmoothing_bound
      (D := D) (n := n) (r := r) hSmooth hSmoothed
  simpa [add_assoc] using hFinal

/--
`pairAvg_le_stab_add_of_relaxedMIST_positivePrefix` with the smoothing parameter
`γ = quantitativeSmoothingGamma r (εSmooth / 4)` of Mossel's Lemma 6.1, for `ρ ≤ r`,
`0 < r < 1` and `0 < εSmooth ≤ 1`. The smoothing error `εSmooth / 2` comes from
`forall_prefix_pairBonamiProductSmoothingError_of_finiteSVD_quantitative`, so the bound is
`E[f g] ≤ stabThrMax₂ r (E f) (E g) + εAll + δ + εSmooth / 2`.
-/
theorem pairAvg_le_stab_add_of_relaxedMIST_positivePrefix_quantitativeSmoothing
    (H : QuantitativeAllLowMISTBound α ρ r)
    {D : QuantitativeMISTProductSource (X := X) (Y := Y) (m := m) α ρ}
    {εAll εSmooth δ τ' ξ : ℝ}
    (hεAll : 0 < εAll)
    (hεSmooth0 : 0 < εSmooth) (hεSmooth1 : εSmooth ≤ 1)
    {e : ℕ} (hde : H.LBound εAll ≤ e)
    (hρr : ρ ≤ r) (hr0 : 0 < r) (hr1 : r < 1)
    (hτ : τ' ≤ H.theta εAll)
    (hξ : τ' +
        (1 -
          MultilinearCoefficientModel.quantitativeSmoothingGamma r
            (εSmooth / 4)) ^ (2 * e) ≤ ξ)
    (hAvgBudget :
      (2 * (H.LBound εAll : ℝ) / H.theta εAll) * Real.sqrt ξ ≤ δ)
    {f : NonemptyTensorPowerType X (n + 1) → ℝ}
    {g : NonemptyTensorPowerType Y (n + 1) → ℝ}
    (hfg : PairFunctionsMemIccLeftRight f g)
    (hnoCommon :
      MistPaperBlockNoCommon D.PXY D.EX D.EY (n + 1) e f g τ') :
    MistPaperPairAvgStabUpperCtx D (n + 1) r
      (εAll + δ + εSmooth / 2) f g := by
  let γ : ℝ :=
    MultilinearCoefficientModel.quantitativeSmoothingGamma r (εSmooth / 4)
  have hγpack :
      0 < γ ∧ γ < 1 ∧
        ∀ (N : ℕ) (f : NonemptyTensorPowerType X N → ℝ)
          (g : NonemptyTensorPowerType Y N → ℝ),
          PairFunctionsMemIccLeftRight f g →
            PairBonamiProductSmoothingError D.PXY
              (fun i : ℕ => FiniteProbabilityMass.marginalLeft (D.PXY i))
              (fun i : ℕ => FiniteProbabilityMass.marginalRight (D.PXY i))
              N γ εSmooth f g := by
    have hcorr_r :
        ∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (D.PXY i) r := by
      intro i
      exact FiniteProbabilityMass.maxCorrelationAtMost_mono (D.corr i) hρr
    simpa [γ] using
      forall_prefix_pairBonamiProductSmoothingError_of_finiteSVD_quantitative
        D.PXY D.EX D.EY hr0 hr1 hcorr_r hεSmooth0 hεSmooth1
  have hη0 : 0 ≤ 1 - γ := by
    linarith [hγpack.2.1]
  have hη1 : 1 - γ ≤ 1 := by
    linarith [hγpack.1]
  have hSmoothRaw :
      PairBonamiProductSmoothingError D.PXY
        (paperLeftMarginalSeq D.PXY) (paperRightMarginalSeq D.PXY)
        (n + 1) γ εSmooth f g := by
    change PairBonamiProductSmoothingError D.PXY
      (fun i : ℕ => FiniteProbabilityMass.marginalLeft (D.PXY i))
      (fun i : ℕ => FiniteProbabilityMass.marginalRight (D.PXY i))
      (n + 1) γ εSmooth f g
    exact hγpack.2.2 (n + 1) f g hfg
  have hSmooth :
      MistPaperBonamiPairAvgErrorCtx D (n + 1) γ (εSmooth / 2) f g :=
    mistPaperBonamiPairAvgErrorCtx_of_pairBonamiProductSmoothingError
      hSmoothRaw le_rfl
  simpa [γ] using
    pairAvg_le_stab_add_of_relaxedMIST_positivePrefix
      (H := H) (D := D) (n := n) (r := r)
      hεAll hde hτ hη0 hη1 hξ hAvgBudget hfg hnoCommon hSmooth

/-- The error share `min ε (1/2) / 4` used for each of `εAll`, `δ` and `εSmooth` in
`RelaxedMISTPositivePrefixScalarBudget.exists_of_pos`. -/
def relaxedMISTErrorPart (ε : ℝ) : ℝ :=
  quantitativeMISTSmallError ε / 4

theorem relaxedMISTErrorPart_pos {ε : ℝ} (hε : 0 < ε) :
    0 < relaxedMISTErrorPart ε := by
  unfold relaxedMISTErrorPart
  exact div_pos (quantitativeMISTSmallError_pos hε) (by norm_num)

theorem relaxedMISTErrorPart_le_one {ε : ℝ} :
    relaxedMISTErrorPart ε ≤ 1 := by
  unfold relaxedMISTErrorPart
  have hsmall : quantitativeMISTSmallError ε ≤ 1 / 2 :=
    quantitativeMISTSmallError_le_half ε
  linarith

theorem relaxedMISTErrorPart_total_le {ε : ℝ} (hε : 0 < ε) :
    relaxedMISTErrorPart ε + relaxedMISTErrorPart ε +
        relaxedMISTErrorPart ε / 2 ≤ ε := by
  unfold relaxedMISTErrorPart
  have hsmall_le : quantitativeMISTSmallError ε ≤ ε :=
    quantitativeMISTSmallError_le_self ε
  have hsmall_pos : 0 < quantitativeMISTSmallError ε :=
    quantitativeMISTSmallError_pos hε
  nlinarith

/--
A choice of parameters for
`pairAvg_le_stab_add_of_relaxedMIST_positivePrefix_quantitativeSmoothing` at total error `ε`:
the all-low error `epsilonAll`, the smoothing error `epsilonSmooth`, the averaging loss `delta`,
the no-common threshold `tau`, the influence bound `xi` on the selected coordinates, and the
no-common degree `e`, subject to that theorem's hypotheses and to
`epsilonAll + delta + epsilonSmooth / 2 ≤ ε`.
-/
structure RelaxedMISTPositivePrefixScalarBudget
    (H : QuantitativeAllLowMISTBound α ρ r) (ε : ℝ) where
  epsilonAll : ℝ
  epsilonSmooth : ℝ
  delta : ℝ
  tau : ℝ
  xi : ℝ
  e : ℕ
  epsilonAll_pos : 0 < epsilonAll
  epsilonSmooth_pos : 0 < epsilonSmooth
  epsilonSmooth_le_one : epsilonSmooth ≤ 1
  tau_pos : 0 < tau
  degree_allLow_le : H.LBound epsilonAll ≤ e
  tau_le_allLow : tau ≤ H.theta epsilonAll
  tail_budget :
    tau +
        (1 -
          MultilinearCoefficientModel.quantitativeSmoothingGamma r
            (epsilonSmooth / 4)) ^ (2 * e) ≤ xi
  averaging_budget :
    (2 * (H.LBound epsilonAll : ℝ) / H.theta epsilonAll) *
        Real.sqrt xi ≤ delta
  total_error : epsilonAll + delta + epsilonSmooth / 2 ≤ ε

namespace RelaxedMISTPositivePrefixScalarBudget

variable (H : QuantitativeAllLowMISTBound α ρ r)

/-- For every `ε > 0` and `0 < r < 1`, a `RelaxedMISTPositivePrefixScalarBudget` exists. -/
theorem exists_of_pos
    {ε : ℝ} (hε : 0 < ε) (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ _ : RelaxedMISTPositivePrefixScalarBudget H ε, True := by
  classical
  let ε₀ : ℝ := relaxedMISTErrorPart ε
  have hε₀_pos : 0 < ε₀ := by
    simpa [ε₀] using relaxedMISTErrorPart_pos hε
  have hε₀_le_one : ε₀ ≤ 1 := by
    simpa [ε₀] using relaxedMISTErrorPart_le_one (ε := ε)
  let Θ : ℝ := H.theta ε₀
  have hΘ_pos : 0 < Θ := by
    simpa [Θ] using H.theta_pos hε₀_pos
  let A : ℝ := 2 * (H.LBound ε₀ : ℝ) / Θ
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    positivity
  let ξ : ℝ := (ε₀ / (A + 1)) ^ (2 : ℕ)
  have hAden_pos : 0 < A + 1 := by
    linarith
  have hξ_pos : 0 < ξ := by
    dsimp [ξ]
    exact sq_pos_of_ne_zero (by positivity)
  have hξ_nonneg : 0 ≤ ξ := le_of_lt hξ_pos
  have hξ_sqrt :
      Real.sqrt ξ = ε₀ / (A + 1) := by
    dsimp [ξ]
    rw [Real.sqrt_sq_eq_abs]
    exact abs_of_nonneg (div_nonneg hε₀_pos.le hAden_pos.le)
  let τ : ℝ := min (Θ / 2) (ξ / 4)
  have hτ_pos : 0 < τ := by
    dsimp [τ]
    exact lt_min (by positivity) (by positivity)
  have hτ_le_Θ : τ ≤ Θ := by
    dsimp [τ]
    exact (min_le_left _ _).trans (by linarith)
  have hτ_le_ξ_quarter : τ ≤ ξ / 4 := by
    dsimp [τ]
    exact min_le_right _ _
  let γ : ℝ :=
    MultilinearCoefficientModel.quantitativeSmoothingGamma r (ε₀ / 4)
  have hγ_pos : 0 < γ := by
    dsimp [γ]
    exact MultilinearCoefficientModel.quantitativeSmoothingGamma_pos
      (by positivity)
  have hγ_lt_one : γ < 1 := by
    dsimp [γ]
    exact MultilinearCoefficientModel.quantitativeSmoothingGamma_lt_one
      (by positivity : 0 ≤ ε₀ / 4) (by linarith)
  let base : ℝ := 1 - γ
  have hbase_nonneg : 0 ≤ base := by
    dsimp [base]
    linarith
  have hbase_le_one : base ≤ 1 := by
    dsimp [base]
    linarith
  have hbase_lt_one : base < 1 := by
    dsimp [base]
    linarith
  rcases
    MultilinearCoefficientModel.exists_nat_pow_le_of_lt_one
      hbase_nonneg hbase_lt_one (by positivity : 0 < ξ / 4) with
    ⟨D, hD_pos, hD_tail⟩
  let e : ℕ := max (H.LBound ε₀) D
  have hde : H.LBound ε₀ ≤ e := by
    dsimp [e]
    exact Nat.le_max_left _ _
  have hDle2e : D ≤ 2 * e := by
    have hDle : D ≤ e := by
      dsimp [e]
      exact Nat.le_max_right _ _
    omega
  have htail_le :
      base ^ (2 * e) ≤ ξ / 4 := by
    exact
      (pow_le_pow_of_le_one hbase_nonneg hbase_le_one hDle2e).trans
        hD_tail
  have htail_budget :
      τ + base ^ (2 * e) ≤ ξ := by
    nlinarith [hτ_le_ξ_quarter, htail_le, hξ_nonneg]
  have havg_budget : A * Real.sqrt ξ ≤ ε₀ := by
    rw [hξ_sqrt]
    have hratio : A / (A + 1) ≤ 1 := by
      rw [div_le_iff₀ hAden_pos]
      nlinarith
    calc
      A * (ε₀ / (A + 1)) = ε₀ * (A / (A + 1)) := by ring
      _ ≤ ε₀ * 1 := mul_le_mul_of_nonneg_left hratio hε₀_pos.le
      _ = ε₀ := by ring
  refine
    ⟨{ epsilonAll := ε₀
       epsilonSmooth := ε₀
       delta := ε₀
       tau := τ
       xi := ξ
       e := e
       epsilonAll_pos := hε₀_pos
       epsilonSmooth_pos := hε₀_pos
       epsilonSmooth_le_one := hε₀_le_one
       tau_pos := hτ_pos
       degree_allLow_le := hde
       tau_le_allLow := hτ_le_Θ
       tail_budget := ?_
       averaging_budget := ?_
       total_error := ?_ }, trivial⟩
  · simpa [base, γ, ε₀] using htail_budget
  · simpa [A, Θ] using havg_budget
  · simpa [ε₀] using relaxedMISTErrorPart_total_le hε

end RelaxedMISTPositivePrefixScalarBudget

/--
Relaxed MIST for products of at least two coordinates, Mossel's Proposition 1.15 in this case:
with parameters `B` for error `ε`, if `ρ ≤ r`, `0 < r < 1`, and the `[0,1]`-valued `f, g`
satisfy the degree-`B.e` no-common condition with threshold `B.tau`, then
`E[f g] ≤ stabThrMax₂ r (E f) (E g) + ε`. The only analytic input is the quantitative all-low
MIST bound `H`.
-/
theorem pairAvg_le_stab_add_of_relaxedMIST_positivePrefix_chosen
    (H : QuantitativeAllLowMISTBound α ρ r)
    {D : QuantitativeMISTProductSource (X := X) (Y := Y) (m := m) α ρ}
    {ε : ℝ}
    (hρr : ρ ≤ r) (hr0 : 0 < r) (hr1 : r < 1)
    (B : RelaxedMISTPositivePrefixScalarBudget H ε)
    {f : NonemptyTensorPowerType X (n + 1) → ℝ}
    {g : NonemptyTensorPowerType Y (n + 1) → ℝ}
    (hfg : PairFunctionsMemIccLeftRight f g)
    (hnoCommon :
      MistPaperBlockNoCommon D.PXY D.EX D.EY (n + 1) B.e f g B.tau) :
    MistPaperPairAvgStabUpperCtx D (n + 1) r ε f g := by
  have hraw :
      MistPaperPairAvgStabUpperCtx D (n + 1) r
        (B.epsilonAll + B.delta + B.epsilonSmooth / 2) f g :=
    pairAvg_le_stab_add_of_relaxedMIST_positivePrefix_quantitativeSmoothing
      (H := H) (D := D) (n := n) (r := r)
      B.epsilonAll_pos B.epsilonSmooth_pos B.epsilonSmooth_le_one
      B.degree_allLow_le hρr hr0 hr1 B.tau_le_allLow
      B.tail_budget B.averaging_budget hfg hnoCommon
  exact hraw.trans (by
    simpa [MistPaperPairAvgStabUpperCtx, MistPaperPairAvgStabUpper] using
      add_le_add_left B.total_error
        (stabThrMax₂ r
          ((FiniteProbabilityMass.marginalLeft
            (mistPaperPairSource D.PXY (n + 1))).avg f)
          ((FiniteProbabilityMass.marginalRight
            (mistPaperPairSource D.PXY (n + 1))).avg g)))

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
